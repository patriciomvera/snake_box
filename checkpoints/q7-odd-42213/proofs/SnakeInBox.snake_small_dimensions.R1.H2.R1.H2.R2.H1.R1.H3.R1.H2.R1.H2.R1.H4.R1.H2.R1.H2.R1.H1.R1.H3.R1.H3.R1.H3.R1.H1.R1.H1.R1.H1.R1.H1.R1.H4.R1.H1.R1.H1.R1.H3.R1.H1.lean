import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (lf 12685025453) (lf 7315496973) (lf 1153054011731607728)) (node (node (lf 42333143932933) (lf 14362001436) (lf 42333143932933) (lf 42333143932933)) (lf 12550856883) (lf 1761367) (lf 208915598884924)) (node (node (lf 7896026202252887867526) (lf 125356405981236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33538661785629) (lf 17114587351) (lf 3383707)) (node (node (lf 10773132750418740527108) (lf 138552693194836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1153027620096835744) (lf 68727060930637) (lf 3473729))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 4228243471) (lf 7449862223) (lf 2023635)) (node (node (lf 6493974569610265067656) (lf 12885426211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1098981675319574676) (lf 1761433) (lf 1720444884026638398)) (node (node (lf 1270064576834265106) (lf 12214689846) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1135011022429913260) (lf 59930162520133) (lf 3277083)) (node (node (lf 56628540203047) (lf 16644833376) (lf 56628540203047) (lf 56628540203047)) (lf 15369674949) (lf 9298226494919463764140) (lf 3342667))) (node (node (node (lf 1543577607) (lf 15771762704) (lf 1543577607) (lf 1543577607)) (lf 62125695688721) (lf 16174948559) (lf 16443547829)) (node (node (lf 14161240211) (lf 1925283) (lf 14161240211) (lf 14161240211)) (lf 1107989974220161190) (lf 12765696389844703002650) (lf 141304358969537)) (node (node (lf 999903581216882830) (lf 16644571200) (lf 999903581216882830) (lf 999903581216882830)) (lf 106115691372719) (lf 61029942616135) (lf 3162411)) (node (node (lf 97318121824421) (lf 16107044971) (lf 97318121824421) (lf 97318121824421)) (lf 15503777927) (lf 132507191861423) (lf 3359067))) (node (node (node (lf 1188959098322862084) (lf 125354526933016) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132503030833297) (lf 14698602707) (lf 8389615675)) (node (node (lf 47832447000599) (lf 15033761888) (lf 47832447000599) (lf 47832447000599)) (lf 12550824091) (lf 69825498701903) (lf 9482770506746634698944)) (node (node (lf 15101075617) (lf 16107044931) (lf 15101075617) (lf 15101075617)) (lf 35738356260897) (lf 62129454243941) (lf 3522869)) (node (lf 1433763) (lf 1695949) (lf 13577312605488510992464) (lf 3359079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611185293) (lf 14832738501) (lf 1007667)) (node (node (lf 112161729912964) (lf 876572) (lf 112161729912964) (lf 112161729912964)) (lf 1482805) (lf 1540282755446358038) (lf 141304224768189)) (node (node (lf 153933305790472) (lf 131953475846196) (lf 153933305790472) (lf 153933305790472)) (lf 95507501207548606221221916) (lf 53332689952801) (lf 3178765)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 1614019) (lf 110016382146554406048989228) (lf 3178821))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (lf 12819243183) (lf 14966972615) (lf 1859795)) (node (node (lf 7674638256168252850312) (lf 1597603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 2040021) (lf 9445881521099734106334)) (node (node (lf 10478020867438799962124) (lf 138550679928886) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 69823350956091) (lf 13134568226422340206660) (lf 3391773)) (node (node (lf 10847144912192639614982) (lf 15301697636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 125908377182341) (lf 62129856897071) (lf 3375445))) (node (node (node (lf 4764917767) (lf 10200776728) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 132506252353741) (lf 16712130775)) (node (node (lf 99516071190661) (lf 2031779) (lf 99516071190661) (lf 99516071190661)) (lf 9076653868811560468630) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 53328528777241) (lf 14228676692) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117039) (lf 61029808136231) (lf 3309867)) (node (node (lf 92919873962120) (lf 16912449643) (lf 92919873962120) (lf 92919873962120)) (lf 1630405) (lf 8855513644349823500462) (lf 3375457))) (node (node (node (lf 84122371432581) (lf 131951596797976) (lf 84122371432581) (lf 84122371432581)) (lf 132504104607889) (lf 1744981) (lf 114248139091603012690067514)) (node (node (lf 10268893331) (lf 1925288) (lf 10268893331) (lf 10268893331)) (lf 35738222026805) (lf 12913288357382577635406) (lf 3195139)) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (lf 11806208975238779502624) (lf 893035) (lf 3506487)) (node (lf 1925307) (lf 1695939) (lf 13577312604388730732592) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3309947) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 15906480269) (lf 1666398938913718322)) (node (node (lf 11745222791) (lf 16912449564) (lf 11745222791) (lf 11745222791)) (lf 169328817643570) (lf 14967038151) (lf 9445872513900345000124)) (node (node (lf 10268893333) (lf 105565330604086) (lf 10268893333) (lf 10268893333)) (lf 139100906021045) (lf 1585320401457250336) (lf 3277079)) (node (node (lf 125906229502117) (lf 16644751446) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 139104396091597) (lf 3227975))) (node (node (node (lf 11074084997) (lf 9663905808) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 1712209) (lf 16980582645)) (node (node (lf 10109185075051814371347) (lf 14362632278) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1396149973036711974) (lf 1843353) (lf 9445881518900173848766)) (node (node (lf 1279055281669775372) (lf 116561118134336) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 69823216705591) (lf 1099008066820260036) (lf 3178789)) (node (node (lf 100616656707719) (lf 138553766936676) (lf 100616656707719) (lf 100616656707719)) (lf 56630687883271) (lf 69826438291503) (lf 3490133))) (node (node (node (lf 11208351879) (lf 98966247473176) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 8855446076609906966672) (lf 17114783927)) (node (node (lf 954846693886673028) (lf 17046986878) (lf 954846693886673028) (lf 954846693886673028)) (lf 8254906427) (lf 139103053717709) (lf 141304224686273)) (node (node (lf 35736342700049) (lf 15033983072) (lf 35736342700049) (lf 35736342700049)) (lf 17114325179) (lf 13208364209916567142438) (lf 3178801)) (node (node (lf 368675) (lf 16644964464) (lf 368675) (lf 368675)) (lf 1712325) (lf 62129856946257) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 286748) (lf 92919001391241) (lf 92919001391241)) (lf 3959857203) (lf 186922681647172) (lf 17114816731)) (node (node (lf 100615582834823) (lf 17047027838) (lf 100615582834823) (lf 100615582834823)) (lf 68723570860085) (lf 140202833862863) (lf 3293443)) (node (node (lf 1351843) (lf 117661971955796) (lf 1351843) (lf 1351843)) (lf 141300197744817) (lf 1941739) (lf 3211583)) (node (lf 4094042157) (lf 1925339) (lf 141303419347153) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 7449747535) (lf 2007251)) (node (node (lf 44531361882121) (lf 12080021539) (lf 44531361882121) (lf 44531361882121)) (lf 103915996995733) (lf 16711868629) (lf 2089087)) (node (node (lf 720660063086346376) (lf 117659958689846) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971885) (lf 6913040483) (lf 3490073)) (node (node (lf 8412490009117514285188) (lf 126458870415456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11953868503918561476612) (lf 139104127590573) (lf 3195211))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 53331750395921) (lf 16980549861)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 1794139) (lf 141304359002337)) (node (node (lf 999887088542466190) (lf 126456722931776) (lf 999887088542466190) (lf 999887088542466190)) (lf 11732696719070832541742) (lf 9003074083391570215076) (lf 3326245)) (node (node (lf 127005875298439) (lf 131956831289446) (lf 127005875298439) (lf 127005875298439)) (lf 15503843527) (lf 132507192058063) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 13087473688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318390276241) (lf 6107619411) (lf 140754200477940)) (node (node (lf 30238247673875) (lf 1376323) (lf 30238247673875) (lf 30238247673875)) (lf 12685107355) (lf 53332690034775) (lf 141303956119745)) (node (node (lf 10805780625) (lf 15436636262) (lf 10805780625) (lf 10805780625)) (lf 17114325167) (lf 1108016365720846502) (lf 3391797)) (node (node (lf 1433773) (lf 17047683198) (lf 1433773) (lf 1433773)) (lf 647245) (lf 62129722695761) (lf 3391845))) (node (node (node (lf 1155085) (lf 12214255644) (lf 1155085) (lf 1155085)) (lf 92484965266054652776169490) (lf 14832803989) (lf 2072701)) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (lf 68723839311925) (lf 14967070935) (lf 3416479)) (node (node (lf 1351717) (lf 14227955796) (lf 1351717) (lf 1351717)) (lf 1153027620231151792) (lf 1941613) (lf 3350935)) (node (lf 3020201997) (lf 7315529805) (lf 1153054011731837136) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 11879686285) (lf 14027432133) (lf 1153054011597390000)) (node (node (lf 9887797121270329483268) (lf 15033171996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388627) (lf 52232641470535) (lf 1711436586065690684)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 17114587343) (lf 3178761)) (node (node (lf 10773348923200854310916) (lf 139652204838996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 565315) (lf 68727060930605) (lf 3506497))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 14027448519) (lf 2023603)) (node (node (lf 7674566190327676371080) (lf 12886237248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1098977826827436180) (lf 16711868569) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 15772074038) (lf 12550627475) (lf 12550627475)) (lf 1135012671898681516) (lf 59930162520101) (lf 3293467)) (node (node (lf 56628540137479) (lf 138553498501216) (lf 56628540137479) (lf 56628540137479)) (lf 14295801989) (lf 1957999) (lf 3178833))) (node (node (node (lf 2617319431) (lf 16644177936) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 132506252353743) (lf 16443416757)) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220161174) (lf 14967087323) (lf 141304358904033)) (node (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (lf 12953575607) (lf 61029942616103) (lf 3195179)) (node (node (lf 792726454291169416) (lf 16108052592) (lf 792726454291169416) (lf 792726454291169416)) (lf 127008023109831) (lf 140203773452495) (lf 3162463))) (node (node (node (lf 92918464454791) (lf 126454038577176) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 14430134419) (lf 8523833435)) (node (node (lf 47832446984211) (lf 15302197348) (lf 47832446984211) (lf 47832446984211)) (lf 16845856923) (lf 69825364451415) (lf 9482761497348356702400)) (node (node (lf 123708011454609) (lf 16107724912) (lf 123708011454609) (lf 123708011454609)) (lf 11806208975238779502624) (lf 197919140266084) (lf 3359031)) (node (lf 1532079) (lf 1679555) (lf 13577312605488510992432) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 15906218149) (lf 15906480325) (lf 811091)) (node (node (lf 9731956871) (lf 1925148) (lf 9731956871) (lf 9731956871)) (lf 33538661834789) (lf 1540278906820018198) (lf 141304224653501)) (node (node (lf 1261025489527685128) (lf 16644472884) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 95509714830349899919622172) (lf 193520556818512) (lf 3244301)) (node (node (lf 99517145063557) (lf 14362173526) (lf 99517145063557) (lf 99517145063557)) (lf 1630403) (lf 139104396091621) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (lf 11879702671) (lf 16040714439) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 14227767331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307680295) (lf 1745049) (lf 9445881521099734106302)) (node (node (lf 1279039888305635340) (lf 139650191573046) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 35738356211759) (lf 13134568226422340206628) (lf 3440925)) (node (node (lf 100617059377319) (lf 15772450916) (lf 100617059377319) (lf 100617059377319)) (lf 8412670172895966150788) (lf 69826572574799) (lf 3391829))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 16175079633) (lf 16712130743)) (node (node (lf 117110136316053) (lf 16912449571) (lf 117110136316053) (lf 117110136316053)) (lf 4228358203) (lf 139103053766869) (lf 141304224751841)) (node (node (lf 35736342732817) (lf 14362001475) (lf 35736342732817) (lf 35736342732817)) (lf 17114341567) (lf 13208364209916567371846) (lf 3326251)) (node (node (lf 96768366002312) (lf 16913358972) (lf 96768366002312) (lf 96768366002312)) (lf 13356277897) (lf 9372026984762365821102) (lf 3408225))) (node (node (node (lf 9731907717) (lf 16644243480) (lf 9731907717) (lf 9731907717)) (lf 8855301943827497320592) (lf 186922681647172) (lf 17114833147)) (node (node (lf 100615582834835) (lf 16107503728) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026781) (lf 140202833862875) (lf 3227907)) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (lf 1441187619047604256) (lf 909419) (lf 3522871)) (node (lf 1053944579064430754) (lf 1794255) (lf 141303419363565) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1695823) (lf 2023669)) (node (node (lf 13892706439) (lf 17046683676) (lf 13892706439) (lf 13892706439)) (lf 169328347856932) (lf 14430036119) (lf 9445872513899808129212)) (node (node (lf 10268893321) (lf 12214362166) (lf 10268893321) (lf 10268893321)) (lf 106115557138605) (lf 193520556703776) (lf 3375385)) (node (node (lf 125905692565637) (lf 138552827412566) (lf 125905692565637) (lf 125905692565637)) (lf 55531042086981) (lf 139104396091565) (lf 3293511))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 62128917192783) (lf 16712114405)) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (lf 1396149973036711958) (lf 16711950489) (lf 9408965512754617893054)) (node (node (lf 10805797015) (lf 117660629778496) (lf 10805797015) (lf 10805797015)) (lf 69823216672815) (lf 1099008066820260004) (lf 3195173)) (node (node (lf 127005875314855) (lf 139653278580836) (lf 127005875314855) (lf 127005875314855)) (lf 12027664488512300269574) (lf 69826438094895) (lf 3539285))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 132504104607919) (lf 5839167571) (lf 16577781975)) (node (node (lf 954862087250813074) (lf 12080971828) (lf 954862087250813074) (lf 954862087250813074)) (lf 8254873627) (lf 1008927827197329612) (lf 141304224555201)) (node (node (lf 53328528744465) (lf 15301640259) (lf 53328528744465) (lf 53328528744465)) (lf 12819292335) (lf 127008828350631) (lf 3309873)) (node (node (lf 483373) (lf 138554572243056) (lf 483373) (lf 483373)) (lf 1613961) (lf 62129856946225) (lf 3514795))) (node (node (node (lf 10268844169) (lf 1335324) (lf 10268844169) (lf 10268844169)) (lf 3557187603) (lf 22817710148) (lf 17114816699)) (node (node (lf 12282159251) (lf 100067638165556) (lf 12282159251) (lf 12282159251)) (lf 68723570860061) (lf 15101321423) (lf 3318163)) (node (node (lf 1368227) (lf 123159530176596) (lf 1368227) (lf 1368227)) (lf 141300197728433) (lf 1958123) (lf 3244351)) (node (lf 3288702989) (lf 1053962173398220994) (lf 141303419347121) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 6375989319) (lf 2007219)) (node (node (lf 44533509398541) (lf 12080930868) (lf 44533509398541) (lf 44533509398541)) (lf 103915996881045) (lf 1843415) (lf 1720444884832075870)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (lf 864795044787683500) (lf 15504023779) (lf 3522841)) (node (node (lf 8412526040113556504708) (lf 15033262176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11953940561512599404548) (lf 130307497500845) (lf 3244363))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 62128917192721) (lf 16980549845)) (node (node (lf 12013723795) (lf 876579) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 6376087635) (lf 141304359002305)) (node (node (lf 999903581619568790) (lf 12885778496) (lf 999903581619568790) (lf 999903581619568790)) (lf 106115691405495) (lf 1099008066820014244) (lf 3211559)) (node (node (lf 6715398561535624495238) (lf 16644882534) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13893165191) (lf 132507192058031) (lf 3473751))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 5839151123) (lf 2056315)) (node (node (lf 47830433718291) (lf 1597608) (lf 47830433718291) (lf 47830433718291)) (lf 16845873339) (lf 69825498701915) (lf 141303419248833)) (node (node (lf 12953329817) (lf 1925187) (lf 12953329817) (lf 12953329817)) (lf 9371810785588751548590) (lf 1071983720075411622) (lf 3424565)) (node (node (lf 1417379) (lf 139654889193596) (lf 1417379) (lf 1417379)) (lf 745549) (lf 62129722695729) (lf 3424613))) (node (node (node (lf 15944059559941) (lf 12885426204) (lf 15944059559941) (lf 15944059559941)) (lf 12282405043) (lf 14295802005) (lf 68727732019261)) (node (node (lf 14429642887) (lf 116560312827956) (lf 14429642887) (lf 14429642887)) (lf 35738221912093) (lf 17114587355) (lf 3449251)) (node (node (lf 29140078338053) (lf 15772319828) (lf 29140078338053) (lf 29140078338053)) (lf 1153027620231151776) (lf 68727060930661) (lf 3375425)) (node (lf 7315365933) (lf 5436448781) (lf 1153054011731837104) (lf 3441009))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 155655) (lf 155655)) (lf 15906250925) (lf 14832771277) (lf 1007715)) (node (node (lf 95117487743109) (lf 15301640220) (lf 95117487743109) (lf 95117487743109)) (lf 12550824083) (lf 52232641372183) (lf 208915598770236)) (node (node (lf 1261025489527685128) (lf 12080472116) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570810909) (lf 9371954918371161194702) (lf 3211529)) (node (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (lf 581699) (lf 68726792429645) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (lf 91277957943850287122137102) (lf 14966989007) (lf 2056419)) (node (node (lf 7674638247921714299016) (lf 548899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857884217955877012) (lf 1843413) (lf 141304358985919)) (node (node (lf 14698373275) (lf 131953610063926) (lf 14698373275) (lf 14698373275)) (lf 1564735) (lf 59930430971973) (lf 3326235)) (node (node (lf 10846928735012479320070) (lf 139653010145376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 15369543813) (lf 69826572574823) (lf 3211601))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 62126769446957) (lf 16174948557) (lf 17114800375)) (node (node (lf 99516071190675) (lf 16107462768) (lf 99516071190675) (lf 99516071190675)) (lf 1107986125593821334) (lf 14832853147) (lf 141304358904001)) (node (node (lf 18143888220177) (lf 139650862661696) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117047) (lf 57731273252903) (lf 3244331)) (node (node (lf 96768366002340) (lf 2031723) (lf 96768366002340) (lf 96768366002340)) (lf 127008023044231) (lf 140203773452463) (lf 3211615))) (node (node (node (lf 92919001325703) (lf 10201423896) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607913) (lf 14698569875) (lf 8523833403)) (node (node (lf 47832446984199) (lf 15436415078) (lf 47832446984199) (lf 47832446984199)) (lf 9224227824150620029082) (lf 69825364418639) (lf 3162371)) (node (node (lf 1008911880453030032) (lf 2031683) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1441187619047702576) (lf 197919610052710) (lf 3408183)) (node (lf 1925295) (lf 1794253) (lf 13577312605488510795824) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 12684992653) (lf 15906611405) (lf 811059)) (node (node (lf 11745239183) (lf 16107044892) (lf 11745239183) (lf 11745239183)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 9445872513900345131228)) (node (node (lf 153933775577096) (lf 138550545711156) (lf 153933775577096) (lf 153933775577096)) (lf 106115557187765) (lf 1585320401457250336) (lf 3326221)) (node (node (lf 125906229469349) (lf 15772336214) (lf 125906229469349) (lf 125906229469349)) (lf 1728707) (lf 132507057823949) (lf 3342661))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 16040845519) (lf 1728691)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (lf 34638307680279) (lf 16711852185) (lf 9445881521099733975230)) (node (node (lf 1279055281669775386) (lf 12885450816) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 69823350956087) (lf 13134550210374361710628) (lf 3490077)) (node (node (lf 96218610196615) (lf 131956697071716) (lf 96218610196615) (lf 96218610196615)) (lf 1630279) (lf 69826572574767) (lf 3424597))) (node (node (node (lf 10134560903) (lf 10939990040) (lf 10134560903) (lf 10134560903)) (lf 97318524493969) (lf 15101206673) (lf 17114783975)) (node (node (lf 117110136283269) (lf 16912769148) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 139103322218709) (lf 141304224751809)) (node (node (lf 53328528777233) (lf 14362894422) (lf 53328528777233) (lf 53328528777233)) (lf 12819325111) (lf 13208364209916567371814) (lf 3457327)) (node (node (lf 96768365985928) (lf 17046683755) (lf 96768365985928) (lf 96768365985928)) (lf 1712327) (lf 9372022478413690945710) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 138548666662936) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 22817710162) (lf 16980599003)) (node (node (lf 10268893319) (lf 2031784) (lf 10268893319) (lf 10268893319)) (lf 68723839311931) (lf 15101321435) (lf 3252619)) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (lf 1441187618913386528) (lf 876643) (lf 3178813)) (node (lf 1417261) (lf 1925327) (lf 132507192107217) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 5436465223) (lf 2056437)) (node (node (lf 1187857) (lf 1376291) (lf 1187857) (lf 1187857)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 9335178535360133824700)) (node (node (lf 88520954912905) (lf 13087719478) (lf 88520954912905) (lf 88520954912905)) (lf 139101174472885) (lf 9445746397716005126304) (lf 3408153)) (node (node (lf 125906229436549) (lf 139652339056726) (lf 125906229436549) (lf 125906229436549)) (lf 46734412128261) (lf 132507057627309) (lf 3342663))) (node (node (node (lf 10000375941) (lf 11275468816) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 53331750412305) (lf 16712114389)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (lf 1396146124410372118) (lf 2039961) (lf 141304359002361)) (node (node (lf 14966595735) (lf 123158187999296) (lf 14966595735) (lf 14966595735)) (lf 11732417495893935570990) (lf 1062975421309026468) (lf 3227941)) (node (node (lf 127004935774343) (lf 15435915366) (lf 127004935774343) (lf 127004935774343)) (lf 12027736546106338197510) (lf 110620845065368920025317422) (lf 3359063))) (node (node (node (lf 13355901063) (lf 105563317338136) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 6107603027) (lf 16577781943)) (node (node (lf 954862087250813060) (lf 12215189558) (lf 954862087250813060) (lf 954862087250813060)) (lf 12819341499) (lf 1135030266232520908) (lf 141303956250849)) (node (node (lf 53330676293657) (lf 15302418532) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833775) (lf 131407143297191) (lf 3227955)) (node (node (lf 483375) (lf 139654083887216) (lf 483375) (lf 483375)) (lf 1712265) (lf 62129856913489) (lf 3539297))) (node (node (node (lf 11342585993) (lf 1376284) (lf 11342585993) (lf 11342585993)) (lf 3959873587) (lf 14295916693) (lf 16846119099)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 17114603743) (lf 3326211)) (node (node (lf 1466531) (lf 125358553464916) (lf 1466531) (lf 1466531)) (lf 141300197728417) (lf 1925347) (lf 3277119)) (node (lf 7315267629) (lf 1679437) (lf 132507057660081) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 7449731143) (lf 2056439)) (node (node (lf 44532435656713) (lf 12214255651) (lf 44532435656713) (lf 44532435656713)) (lf 846776247694688404) (lf 16711950551) (lf 1720444884832075838)) (node (node (lf 1270046982634954770) (lf 125356540198966) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1135012671898730676) (lf 8634112179769926238370) (lf 3195163)) (node (node (lf 1368103) (lf 15772418144) (lf 1368103) (lf 1368103)) (lf 15369609413) (lf 8855504637150434525356) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 117657408552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622097) (lf 12396644407632502292496) (lf 16980549813)) (node (node (lf 14161207443) (lf 1925155) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 6376087579) (lf 141304358969585)) (node (node (lf 999903581619568782) (lf 15772155968) (lf 999903581619568782) (lf 999903581619568782)) (lf 12953575611) (lf 1892455) (lf 3227943)) (node (node (lf 8486285992611741450374) (lf 138553901154406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15503909063) (lf 140203907735759) (lf 3490135))) (node (node (node (lf 13745036271623) (lf 117657945423896) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 14698586323) (lf 8523849851)) (node (node (lf 30238247673863) (lf 14228455508) (lf 30238247673863) (lf 30238247673863)) (lf 12819325083) (lf 53332690001999) (lf 9482770506747171700960)) (node (node (lf 12953329809) (lf 1597547) (lf 12953329809) (lf 12953329809)) (lf 1581121) (lf 1108012517094375590) (lf 3473717)) (node (lf 1532077) (lf 745551) (lf 62129722499121) (lf 3457381))) (node (node (node (lf 24740957921293) (lf 1597468) (lf 24740957921293) (lf 24740957921293)) (lf 12550840499) (lf 121510330671253) (lf 208915598884972)) (node (node (lf 14429905047) (lf 117659824472116) (lf 14429905047) (lf 14429905047)) (lf 68723839311917) (lf 140202699579599) (lf 3514795)) (node (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595480224) (lf 62129722662989) (lf 3408193)) (node (lf 7315234829) (lf 7315497029) (lf 1085498367919390896) (lf 3457393))))) (node (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (lf 12684992677) (lf 15906513101) (lf 1007699)) (node (node (lf 112161729937549) (lf 15435874332) (lf 112161729937549) (lf 112161729937549)) (lf 6863008549520194945170) (lf 1540282755446358086) (lf 141304224768221)) (node (node (lf 153933775577110) (lf 15772057652) (lf 153933775577110) (lf 153933775577110)) (lf 68723570745373) (lf 1843297) (lf 3326217)) (node (node (lf 95119098552453) (lf 125358687682646) (lf 95119098552453) (lf 95119098552453)) (lf 680003) (lf 68726792429613) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (lf 11879702695) (lf 16040730831) (lf 2056371)) (node (node (lf 7674638256168252850316) (lf 1597475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319459988) (lf 16711950549) (lf 141304358887615)) (node (node (lf 119859250946194) (lf 16644489270) (lf 119859250946194) (lf 119859250946194)) (lf 35738356244535) (lf 57731139018789) (lf 3375389)) (node (node (lf 10847144907794593103878) (lf 126459138850916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125908377247941) (lf 62129856897103) (lf 3342673))) (node (node (node (lf 2617434119) (lf 139647641436176) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 14027432081) (lf 16712130791)) (node (node (lf 117110136283283) (lf 2031651) (lf 117110136283283) (lf 117110136283283)) (lf 1107989974220062870) (lf 14698569883) (lf 141304358772929)) (node (node (lf 35736342732825) (lf 14227767363) (lf 35736342732825) (lf 35736342732825)) (lf 12953575599) (lf 61029808365639) (lf 3260715)) (node (node (lf 792726454291169416) (lf 2031851) (lf 792726454291169416) (lf 792726454291169416)) (lf 8486466157489704943750) (lf 131407143362735) (lf 3318163))) (node (node (node (lf 11342520455) (lf 15771828248) (lf 11342520455) (lf 11342520455)) (lf 132503030800529) (lf 8043744303020015894674) (lf 8255135803)) (node (node (lf 10256777044238822162438) (lf 1376363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1548349) (lf 12913288357932669026382) (lf 3187075)) (node (node (lf 1335331) (lf 2031811) (lf 1335331) (lf 1335331)) (lf 1441187619047702560) (lf 1925227) (lf 3424567)) (node (lf 1532067) (lf 1925325) (lf 13577312605488242360368) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 14832738445) (lf 679987)) (node (node (lf 13892722831) (lf 2031644) (lf 13892722831) (lf 13892722831)) (lf 1387141674136125476) (lf 14430134423) (lf 9445872513900345131196)) (node (node (lf 84122774184073) (lf 139650057355316) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472891) (lf 193520556818464) (lf 3522835)) (node (node (lf 125905424130181) (lf 131955757547606) (lf 125905424130181) (lf 125905424130181)) (lf 1859779) (lf 132507057823917) (lf 3211591))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 16040714383) (lf 9224480056518695862450)) (node (node (lf 1812127763) (lf 14362001443) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 2040033) (lf 9445881521099197104318)) (node (node (lf 1279055281468424204) (lf 13087801408) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 69823350956079) (lf 13134568224772871192612) (lf 3522845)) (node (node (lf 127005338443943) (lf 16644866148) (lf 127005338443943) (lf 127005338443943)) (lf 56630687948871) (lf 69826438291535) (lf 3473749))) (node (node (node (lf 11208302727) (lf 11275534360) (lf 11208302727) (lf 11208302727)) (lf 132503030849705) (lf 16174948497) (lf 17114783959)) (node (node (lf 810731505810817156) (lf 17046683683) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228341787) (lf 139103322218701) (lf 141304224686305)) (node (node (lf 53330676293661) (lf 15033172035) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866551) (lf 13208337187768711561254) (lf 3522863)) (node (node (lf 385069) (lf 17047576702) (lf 385069) (lf 385069)) (lf 1630345) (lf 1974385) (lf 3473761))) (node (node (node (lf 11342520453) (lf 139648178307096) (lf 11342520453) (lf 11342520453)) (lf 3691421747) (lf 186922681647172) (lf 16980598971)) (node (node (lf 12282175639) (lf 16912810108) (lf 12282175639) (lf 12282175639)) (lf 33539064504349) (lf 140202833862871) (lf 3260675)) (node (node (lf 811043) (lf 17047249022) (lf 811043) (lf 811043)) (lf 106115691421873) (lf 1007723) (lf 3277117)) (node (lf 3288703013) (lf 1794243) (lf 141303419363505) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 6376005711) (lf 2007267)) (node (node (lf 26939175837705) (lf 1376419) (lf 26939175837705) (lf 26939175837705)) (lf 169328817643556) (lf 1761493) (lf 9445872510601273245884)) (node (node (lf 10805780629) (lf 116560447045686) (lf 10805780629) (lf 10805780629)) (lf 139101174472877) (lf 1859683) (lf 3424537)) (node (node (lf 6641602578041397330052) (lf 125359358771296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042021381) (lf 139104127590605) (lf 3162443))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 62128917192781) (lf 16712114357)) (node (node (lf 14161191059) (lf 15302156388) (lf 14161191059) (lf 14161191059)) (lf 1396149973036613654) (lf 1117015867253227672) (lf 141304359002353)) (node (node (lf 855771900466610318) (lf 125357211287616) (lf 855771900466610318) (lf 855771900466610318)) (lf 11732696719620923932718) (lf 1099004218327990436) (lf 3309861)) (node (node (lf 127005875364007) (lf 15772467302) (lf 127005875364007) (lf 127005875364007)) (lf 14430101703) (lf 140203907735783) (lf 3408215))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 13356032135) (lf 13356032135)) (lf 106114751766697) (lf 5704933395) (lf 16577650871)) (node (node (lf 1237015) (lf 12886278208) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 1826911) (lf 141303956250817)) (node (node (lf 53330676293649) (lf 15435874371) (lf 53330676293649) (lf 53330676293649)) (lf 17114325175) (lf 1108016365720846534) (lf 3375413)) (node (node (lf 10994736881380318609442) (lf 16913465468) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 114362498449544) (lf 62129856716849) (lf 3375461))) (node (node (node (lf 11342651529) (lf 12080021532) (lf 11342651529) (lf 11342651529)) (lf 3691405331) (lf 14832804037) (lf 9372081034554964132026)) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (lf 35738221977629) (lf 140202699612375) (lf 3350935)) (node (node (lf 1859747) (lf 126458065109076) (lf 1859747) (lf 1859747)) (lf 869299194305052832) (lf 2056427) (lf 3309887)) (node (lf 4094009381) (lf 5436448837) (lf 141303419117745) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 5302181903) (lf 2023651)) (node (node (lf 44533509398537) (lf 12215148598) (lf 44533509398537) (lf 44533509398537)) (lf 1098981675319574692) (lf 2040023) (lf 1720444884831944766)) (node (node (lf 1270064576834273307) (lf 126456051843126) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1135012671898730668) (lf 1876069) (lf 3244315)) (node (node (lf 30239724199943) (lf 131956428636256) (lf 30239724199943) (lf 30239724199943)) (lf 13758931077) (lf 9298240007368015970476) (lf 3293515))) (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 12396716465226540220432) (lf 16443547861)) (node (node (lf 12013756563) (lf 1335403) (lf 12013756563) (lf 12013756563)) (lf 855784546461073558) (lf 8255135771) (lf 141304358969569)) (node (node (lf 999903581619536014) (lf 131954281152576) (lf 999903581619536014) (lf 999903581619536014)) (lf 140200686117051) (lf 57731273482279) (lf 3309863)) (node (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14430036103) (lf 140203907735727) (lf 3539287))) (node (node (node (lf 13745036271621) (lf 123155503644696) (lf 13745036271621) (lf 13745036271621)) (lf 132504104607917) (lf 14295916691) (lf 8389615707)) (node (node (lf 47830433718279) (lf 14362673238) (lf 47830433718279) (lf 47830433718279)) (lf 16845889723) (lf 69825498701911) (lf 9482770506747171569856)) (node (node (lf 15100813457) (lf 1925315) (lf 15100813457) (lf 15100813457)) (lf 35738356260913) (lf 1108016365720617126) (lf 3506485)) (node (lf 1925293) (lf 12175328519692063703106) (lf 62129454063665) (lf 3539301))) (node (node (node (lf 42333143965709) (lf 14227767324) (lf 42333143965709) (lf 42333143965709)) (lf 12148170899) (lf 9003002017000365523092) (lf 1711436586065690684)) (node (node (lf 118209782145159) (lf 123157382692916) (lf 118209782145159) (lf 118209782145159)) (lf 68723839311901) (lf 14967038159) (lf 3547567)) (node (node (lf 55528894275589) (lf 16644735060) (lf 55528894275589) (lf 55528894275589)) (lf 1153027620231053472) (lf 62129722662957) (lf 3440961)) (node (lf 11879686309) (lf 5167947789) (lf 9445818464107209818288) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x121a334c56f0cd1 0x224eec3af09ba 0xf7a4efc0e301ca 0x144c287843709b2) (w 0x278e17b888e93c3 0xafe15f8623058d 0xb1e38b880b0f99 0xa7614e861b054d)) (q (w 0x1a7a153c27b0585 0x114c24449e58cba 0x19f4303846a93cf 0xcfc1a481ea93d3) (w 0x27ae303869e867f 0x1fe43ecc8170fb1 0x1c043da848c93db 0x185434949ef8e26))) (q (q (w 0x9bc14846938d2e 0x27c641187b48d2f 0x1c4c4f9c8230ec5 0x41c4fbc2b313eb) (w 0x205c40a49f984de 0x19f44fec7cb13f7 0x28062c289ff8a1e 0x14d629a86170a75)) (q (w 0x1b9437387310305 0x18ac2ac453b8012 0x3840834a038c46 0x281e2d2869c940b) (w 0xaca504c9f10e25 0x1da4505c69f0c12 0x1ef437d86fd104e 0x183c2444a0d8f72)))) (q (q (q (w 0x284613782b2941f 0x284e31d866b0d19 0x208250ac45308d9 0x28664098a179046) (w 0x178433e89fb0ff1 0x287617b82909437 0x18f44eb4a1f8c1e 0x1b2c49a4a218c6e)) (q (w 0x1b644a14a238d9a 0x7aa512ca231346 0x152a1a3c33d068e 0x12a447d4a278a32) (w 0x12a44984a299216 0x25fa516c9411457 0x216a517c4b50956 0x28ce4358a318952))) (q (q (w 0x12c44d04a35945e 0x217a51cc4b5146f 0x28e451dc86b095e 0x1ca640b8728947b) (w 0x1aec3484a3f8f96 0x5844a04a418cd6 0x202c3954a439342 0x291e0988a458eb6)) (q (w 0x2926180828d851a 0x292e38088030c21 0x205c3be4a4d8f52 0x1b0435a8942949f) (w 0x276c366894494a3 0x203c3cc4a5394a2 0x295e335869094ab 0x296618a863d1481))))) (q (q (q (q (w 0x208452dc8230f91 0x1d6a52fc51114bb 0x1f442884a619016 0x29963c18a638dfa) (w 0xd2c3564a6786c6 0x276435d894094d3 0x1eea535ca5313ae 0x1e72536c7e70ffe)) (q (w 0x29be1ef87210fe6 0x24aa538c9f30ead 0xafa539c34b0686 0xd5c1614a7586ae) (w 0x205c3d54a778ca2 0xa4a53dc7cb14f3 0x21ba53ec6f90eb2 0x296c3da4a7f94ee))) (q (q (w 0x1be43e5851294b7 0x2a0e3b182b09503 0x121a540ca810f55 0xef42ae4a8594b6) (w 0x1f463e987d0950f 0x293c3ac4a898f06 0x12fc16981209517 0x2a3632b82c2897f)) (q (w 0x244253fca7f10a5 0x1a6a547c94514ee 0x202c3d64a918cba 0x4c4238872b1527) (w 0x1bf43af8292952b 0x181c34d4a978f62 0x2a0e3808a829533 0x2a6e12b81850399)))) (q (q (q (w 0x1a3a54ec65d0d39 0x9ec53b4a9f8cd6 0x2996532836c9543 0x6140c689ab03d5) (w 0xcb434f4aa382e2 0x1dea553c65d154b 0x203c38e4aa99046 0x2aae3bd836a8e3b)) (q (w 0x1a74556c8210e02 0x2ac64118812955f 0xac4559c9f30ef5 0x298414b4ab586d6) (w 0x2ae60c281ea956f 0x223a55dc6230541 0x95c0f54abd896a 0x2b0625a890a957f))) (q (q (w 0x876110821d0561 0xa4a110c2650701 0x19244ca4ac384de 0x32c4694ac58c8a) (w 0x208c3fb4ac791ba 0x18dc318890c9593 0x242c065897e9597 0x186c313868e959b)) (q (w 0x2b46559836a959f 0x25fa396c6fd0e59 0x17ea569c6310c76 0x63414f4ad584ca) (w 0x1d243e3879e95af 0x7aa56cc1d707be 0x2b762b98adb8b7e 0x2b7e31e86311215)))))) (q (q (q (q (q (w 0xa82570c1b10589 0xde2571c0c704fe 0xefc00e4ae584ca 0x2ba619282c295cf) (w 0x2ade0948ab70e55 0x1d2e0eb86f70e95 0x121a575c6510585 0x6c415f4aed93d6)) (q (w 0x2bc61a5813e95df 0xc540c2833f06f1 0x2bd614182c295e7 0x1a8257bc66f03d5) (w 0x186c1624af98b4a 0x2bf613d82a095f7 0x1d6257fc1ff03d5 0x259c00e4b01902e))) (q (q (w 0x1f4c3af49679192 0x11ba582c7b11607 0x2642583c26f152e 0x1eba584c4a1096a) (w 0x11bc585c7dd0ffe 0x157a587c52d161b 0xafa588c1b30caa 0xd3c0f54b138356)) (q (w 0x2c5e2bd8860962b 0x1a82554caa91041 0x158450d4aad955a 0x2c6632e857b0b4a) (w 0x1ec258dca8108e5 0x1ad432c4b1d8fa6 0xd0c1614b1f8c8a 0x2b9e1c58ae69643)))) (q (q (q (w 0x722591c2650399 0x1f82592c17102e6 0x198c34f4b279046 0x188431682c49653) (w 0x2cb632882c49657 0x75a597c60f08dd 0x2b244104b318e92 0x72a599c69d1593)) (q (w 0x186c3464b35836a 0x2ce62d186a0966f 0x180a59dc25b0399 0x2bc259ec59304b6) (w 0x1222578c16109ea 0x195c1624b3f93d6 0x73410585fa9683 0x2d1613281ca9687))) (q (q (w 0x2062559cab306cd 0x1a041488b4794c2 0x202c40c4b49860a 0x2d360d988de9697) (w 0x1af44344b4f9232 0xcb41584b5190de 0x2d563bd836696a7 0x2d5e49886c11305)) (q (w 0x2ace1968ab30561 0xd9c5acca4f1029 0x2d760d988dc96b7 0x14da5afc40b0b3d) (w 0x19d43174b618742 0x2d96307829096c7 0x16d41ef8a550fe1 0x209c3de8aec8fe3))))) (q (q (q (q (w 0x1d9c3b486fb0dfa 0x2bb619684df0562 0x209c5b3c80b0f71 0x18243078aa5090e) (w 0x1aa2576c4df15da 0x202c3b34b698cd6 0xac45b5c8270ecf 0x20243754b6d8d3e)) (q (w 0x2dc6004874516df 0x167a58bc531162d 0x2dce29885370416 0x167c102820b0399) (w 0xc4418c81ea96eb 0x2dbe5b7879a96ef 0x19f25bcc3df0012 0x1aca5bdc7011026))) (q (q (w 0x214c53f83570c4e 0x21bc42b884b13be 0x1a9416149df81ae 0x1a02352c2830c5e) (w 0x1a0253fc6f9102a 0x2dfe2898b7d93fa 0x213a55ccab90545 0x1e6a5c0c8530366)) (q (w 0x2dbc1ef4b839012 0x121c24584d913be 0xa8a4efc85710ca 0x15ec5a84b6f84f6) (w 0x2d4634086850cba 0x14c25c2c4df090d 0xcb41b54b878b2e 0xa14337862e9713)))) (q (q (q (w 0x2e3613782b09717 0x1bd25c7ca5d0d3d 0x9fc06146f58dee 0x8142f98b5e8def) (w 0x63429981cd0a6e 0xd3410381ea96bf 0x9ec15382a30542 0x2e4e17f88489723)) (q (w 0x142a5cac2810c5d 0x27c44094b978fa2 0x137c5a884871733 0x1af442a886f05f2) (w 0x13744ef4b9b8dae 0x11ac1c98397090e 0x1c0437d87b50f5a 0x1a645a888131032))) (q (q (w 0x141c42a86e105f2 0x214431988611736 0x114c318886d0c6e 0x121c5cc867c93bf) (w 0x1b0443784df0cba 0x2e6c434857b13be 0x18cc436885110c2 0x277e22986310c6e)) (q (w 0x142c33e85d10d35 0x1bec3e48813104e 0x121c3da87b90e02 0x21bc43684df0cba) (w 0x2d4622986c10d9a 0x1ef258bc579162d 0x2e6e3b48b998fa6 0x11b25cecb930d09))))))) (q (q (q (q (q (q (w 0x20645cfc6fb0f5a 0x216c5d1c4531743 0x2e961de885d0952 0x2e945ce83c9162d) (w 0x15544ef855310da 0x21a45a888550c8e 0x12a442d83bd10ba 0xeb457649df875a)) (q (w 0x2e9614081ea962f 0x1ad44378b171701 0x21a45a8885513be 0x216c1de885d033a) (w 0x27924efc3ad0952 0x209c287868106c2 0x1c0437d87c91026 0x1ee624387b50f72))) (q (q (w 0x21bc43684df0cba 0x1b5c35e86c910aa 0xef442e845313be 0x277e254885b075a) (w 0x1ee632e84530f71 0x1ee458bc3bd10b9 0x1b2442a886f10da 0x216c1d686d70d7a)) (q (w 0x2e064ef84d70952 0x21225d3c32d1719 0x1c043e4850f029e 0x277c26b84870f6a) (w 0x21745a8885508a6 0x216c5c08869077a 0x11b24efc3ad0952 0x2d463da87010f52)))) (q (q (q (w 0xeb45c0c4df090e 0x2ea6254885b08a6 0x1a025d5c6370cb1 0x27f42894bad8cba) (w 0x21bc5d48b1693fb 0x185428086a8962f 0x114c42e86591753 0x2ec63238658975f)) (q (w 0x1da45c64bb393be 0xc9424387bd0dfa 0x2ed45d4885c976b 0x6741d681b310a6) (w 0x2144254885b175e 0x1aa435584d70c6e 0x2c5c3238bb30c2a 0x277e427855513be))) (q (q (w 0x143a58bc6310cb1 0x1da415b4a85950a 0x38424387bd0dfa 0x135c1d688fd08a6) (w 0x18dc4798501064a 0x2ea60ce86470cb2 0x2e325d7ca7b0a1d 0x1ea43808763064a)) (q (w 0x2ed60aa850e9767 0x1f2c5d9834b1222 0x7325d9c7ab0df2 0x24cc19f8257079e) (w 0x1a5c14982f902f2 0xac43b187010eae 0x183c229898d1232 0xc9426b8bb308da))))) (q (q (q (q (w 0x8bc0dd8ba90a02 0x2ea602b819d02e6 0x24925d9c2e706f9 0x121a5dbc91d0af6) (w 0x185432c4bb988a6 0x191c5d486ab1777 0x1a025d4c9df0aaa 0x2a2c1b34b5b96b6)) (q (w 0x2e325dec2911517 0x2efe40987010ec6 0xfca5e0c3bd11f9 0x18042fd84230b2a) (w 0x2eec35444238716 0x2ea62aa86471752 0x143a5ddcb7d0a1d 0xd5c3554bc394b6))) (q (q (w 0x191c5d486590c2a 0x12443544ba98aaa 0x25c2248c6590c2a 0x2f1e2488bc58952) (w 0x3845c68b9b0919 0x135c1928357122e 0x18d435486ab11f6 0xeb45d886150c6e)) (q (w 0x191c2aa8bc7033a 0x2f265ae8916978f 0x2ea64ef8ba9178d 0x19fa5e3c67303d5) (w 0x2f2e17c836d16b2 0x9bc0aa82f91565 0x2f3e5cd82b4979b 0x2f46070826f091a)))) (q (q (q (w 0x12a446e4bd389be 0x2f5e254891697ab 0x1c6a5ecc4a91305 0x2d2443f471b8dfe) (w 0x19740d9891704de 0x2f7621d851097b7 0x18dc47d8bdb11b9 0x260c32386590c6a)) (q (w 0x2ea432386590c6a 0x114c1de891897b7 0x2b545db4bdf88da 0x15ec56a890897c3) (w 0x114c5e04be38af2 0x5545c44bc188da 0x15ec2fd890897cb 0x8ec5f24be78af2))) (q (q (w 0x19f45f18be711ea 0x2f8e32e877f1032 0x2f8c37d87ad1781 0x155431b88f3121e) (w 0x10c42894bc18366 0x191c5e0865897c7 0x2f9631986589783 0x2f065e086471202)) (q (w 0x11cc5f3ca931031 0x15e41c88be98cfa 0x11b25f5c5330a6e 0x2fbe3408bed8c0e) (w 0x1bec37e88190f62 0x1a5c5f8c75b0ebe 0x2f7a5f9c94505f2 0x2f34340881d163a)))))) (q (q (q (q (q (w 0x262a5e6c65d05f2 0x1bb43a281d7077a 0xccc06e80090dd6 0xac5ef8bbf056a) (w 0xa4c18182f102d2 0x183c22984570522 0x1eb4239846d0706 0x1c0437d87630eb6)) (q (w 0x22025efc8131032 0x2fd62368453077a 0x1bae37686eb0011 0x75c3088745070e) (w 0x3740b4852302fe 0xad4149833301b2 0x1d8c401875f0562 0x1ea43d887010dfa))) (q (q (w 0xc0c137888517ea 0x15a4340830505e2 0x6740d98bdf0cfa 0x2f8448845238cba) (w 0x2f7c33e85790a46 0x15540ce865d179a 0x2b544ea45238366 0x1a5a376c5790af6)) (q (w 0xc943ad837905ce 0x1d6e40c8bbf0df6 0xde43d483251505 0x1a1430382e708da) (w 0x1bb4137875b0cfa 0x28144ca46ed9366 0x1f3437d8717077a 0x27540a9843b0a26)))) (q (q (q (w 0x1bb41318265108e 0x6cc4958555033a 0x191c5d58bc10a46 0x24ac5f98bb10c66) (w 0x2f045d886330a46 0x148e32381b31756 0xa4440c860f173d 0x14c2376cbf10d02)) (q (w 0x148c478475b8c66 0x1f365ed89df1752 0x15e42bd875b130d 0x2a0e2298b809007) (w 0x2b56117822706f1 0x237a5c0c4310bf1 0xeb43e68a83077a 0x277c5d48bdb0a46))) (q (q (w 0x180420385a08a47 0xb9c34047cd8bf6 0x200e401898e973f 0x1bb25d4c46116c5) (w 0x15e42fe4bbf85f2 0x144c33e84311783 0xdaa5e6c7c91026 0x2f363bd8bcd0476)) (q (w 0x5cc0db8ba50585 0x2f860c688d497b7 0x18ba5f9c27b053d 0x1bfc3b54bf585be) (w 0x2fde0d781ea8ed7 0x23d42bd86d71211 0xc9434e4bf99202 0x1bfe37f876097f7))))) (q (q (q (q (w 0x15ec3b0cbdf0cf9 0x2dc65b881d697bf 0xa425fec5790cf9 0x30063048bff97e2) (w 0x234c5dfcbbf05f2 0x23c43608c0391ae 0x1d163a281d6980b 0x196c15883250d65)) (q (w 0x1d8c40c867d0c12 0x1ea43d687010df6 0x30265d0867c980f 0x204c23686070cf9) (w 0x183c6044c0b8f52 0x6cc4954c0d8c12 0x18142944c0f91e2 0x1e6e3cd83de9823))) (q (q (w 0x1a12609c30d03d5 0xb6c55c4c1596b2 0x1a0255cc5770c4e 0x1eac40a846b0c0e) (w 0x1ffc3fe4c178df2 0x17a460cc7cf0ffb 0x1ad44d94c1b8a26 0x1af44e94c1d9362)) (q (w 0x1b244ea4c1f8d6a 0x7aa60fcc1f13b6 0x205c38a4c2184b2 0xdc1504c238eb2) (w 0x309e10382a0984b 0x2b461968ad116a5 0x2a9205fc0bf050d 0x1dfc1b542878c12)))) (q (q (q (w 0x30a62cc8532954b 0x30ae0aa814910f5 0x1c52616c6090d3d 0x1b940044c2f94f2) (w 0x6cc47746e58dce 0x1be43d5846c9863 0x41c0a488909867 0x122c3da87010e26)) (q (w 0x114c1d6892901c2 0x30de05e862e986b 0x264c4ef8c311869 0x27c43ab4c31877a) (w 0x2814504848a986b 0xdda504c45301c2 0x143a61cc23b05ce 0x2f3c2454c3b8292))) (q (q (w 0x30fe070826f187b 0x3012620c3450d55 0x1ee2621c6371506 0x35c24647b989be) (w 0x6cc1d68c42988b 0x2f7a621c1b311be 0x1b5c4ca898f0cba 0x261c5df89330d82)) (q (w 0x18cc31b819d11fa 0x1b044954bdf9886 0x2efc61f8a831222 0x1af44874c4788a6) (w 0x2fe42bd8aed1212 0x1da415a86090cfa 0x1ef438086fd1026 0x2404070848b0f6a)))))))) (q (q (q (q (q (q (q (w 0x2f7c2298c4711e6 0xeb431b86331886 0x7ec56c4bdf833a 0xcac33e86810ad2) (w 0xfdc0b6860904ea 0xadc1c184dd09b2 0x11ac2878513056a 0x1ea43e488130ed2)) (q (w 0x1ed43de87010dfa 0x55422980e10916 0x2edc5f085328f7b 0xbfc43c4be18af2) (w 0x2f845d186851887 0x6743de855311e6 0x1a925f0c6bd075a 0xdc00e80b70166))) (q (q (w 0x1a9613d8bf30542 0x312606b8325054d 0x1c543be810706ce 0x312e23687ab0df2) (w 0x312a5e3c577178d 0x234c0b986a505ce 0x191c1c58be10366 0x114c5ef855300ae)) (q (w 0xbfc62546a582aa 0x1a94487892b1126 0x191c1d681550f7a 0x41a352c453033a) (w 0x35c3dec46d185e 0xa9c625c14917c3 0x251448783431126 0x313e617846c989b)))) (q (q (q (w 0x9ec5478c4b10f5 0xaa462686c111ea 0x2d442454c4b8c8e 0x2444628c0e1189b) (w 0x315622986c118a7 0x312c62a8c511255 0x2a0c1d684530d4a 0x13ec35946a5875a)) (q (w 0x6cc6024c4b8ce2 0x1a941448c471506 0x2d34352c19d075a 0x30164ef83bd0a46) (w 0x30141e488030ec1 0x1b0436b89950cba 0x154c0ce8bbf1266 0x277c1de85230d4a))) (q (q (w 0x57421d883c8ec3 0xd1c3e583770a26 0x205414f86f90382 0x19f40a4830d04fa) (w 0x200c44081eb0cba 0x1b5c54d8995131e 0x30164c681730d82 0xcb45a989f31799)) (q (w 0x24cc28389950dc2 0x1f0c4068702979b 0x115401284e900c2 0x11b423984170876) (w 0x374086850f0a26 0xad438a87cb0f5a 0x20643b186f90df6 0x302c33e8701102a))))) (q (q (q (q (w 0x1a6435e898f1006 0x1bee4998155179a 0x301c3d6c4d70a1d 0x1af437c88030f96) (w 0x197423689950f56 0x1df45c447c38c0e 0x1af437c823b132a 0x15e440187ab0bfa)) (q (w 0x1bec3078c0d08da 0x301449981550f86 0x6bc1e483cd079e 0x154c2aa819d0c8e) (w 0x1a943b088fd17be 0x277c1de8c310a46 0x148c352891911be 0x2d344ef83bd1862))) (q (q (w 0xef461885230d4a 0xe4423543cd93be 0x1bee0ae83768d4b 0x1d8622983ad18a5) (w 0x277a3e1c1b311ad 0x1b341de89330ec2 0xf3436687c3079a 0x1b9c38180608ec3)) (q (w 0x1c5e40587168dcf 0x200e08387c38efe 0x2e125e6c28105c9 0x1ef25efc4df1786) (w 0x2f7c6074c0588a6 0x5541d684531412 0x277c1e686b50ec2 0x2d361de8b4d180f)))) (q (q (q (w 0x1f2c1b585d70a25 0x1a743d586f90efa 0xcb45a9860908da 0x5540ce8b4d1232) (w 0x263c35a89950ec2 0xf3436483bd180e 0x2d36410876313be 0x2d343078b53169d)) (q (w 0x1ad44ca8761033a 0x1d8c1e683bd180e 0xf7c3738796969b 0x136c21b843b0dcf) (w 0x144c020802509c2 0x41c08684730a1e 0x1c0438987a90f92 0x277c3b08155169a))) (q (q (w 0x1ad44ca898b1296 0x1b241de8c07131e 0x19ac3554761879a 0x2d3e2298b84969b) (w 0xdb4527ca4f0f55 0x191c3b08658980f 0x2c5a1e6c3cd0c62 0xef45e247618c8e)) (q (w 0x30361de8970978b 0x6741d6891715da 0x1b3449886b51306 0xf345ae83cd0ec2) (w 0x123462489ea8ec3 0x137c3da8821170a 0x1d8625487609043 0xad2576c7c90a1d)))))) (q (q (q (q (q (w 0x14da5aec48b0c1e 0x183c2454c0f8752 0x1d8c3da8b5c9863 0x2d6a5aec0e10ec7) (w 0x2f12623c65d065a 0xeb43bd870116ba 0x2d761e689df033a 0x144c287841713c1)) (q (w 0x3843b187010f92 0x1bf637e881c93c3 0x1bcc3cf89e11789 0x8fc19381d70e92) (w 0x2d741b68367048a 0x311c4c186bd12fa 0xbfc46e81b3122e 0x251c455819d075a))) (q (q (w 0x12a44c0852312f2 0x277c0aa8761079a 0x1bce1e684a910fe 0x12a41e681af11b9) (w 0x27860a48aec8e93 0xeb4410887f0e02 0x2d5c26f89df0c8e 0x12a44c085230de6)) (q (w 0x2f12410c3cd0ec2 0x15ec5bd4b5d879a 0x2d7c24689750f6a 0x245c0dd83cf01c2) (w 0x1d245ae84df1042 0x2d5c36b865d12fa 0x260429186f31262 0xeb431b84a912f6)))) (q (q (q (w 0x277c2a9805702e6 0x14ca0ddc761079a 0x5e44ba86f38c66 0x19fc14785790af6) (w 0xbe43ab881312fa 0x260c5ab87010d7a 0x3845e986070ec6 0x1aca380c26f187e)) (q (w 0x186c161474986ae 0xeb43808bc88ec7 0x23ec4ef8553033a 0xf344c085230376) (w 0x6ee1e68c0d0ec2 0xf3614886090d01 0x148e37c8759102a 0x154e38c8b030521))) (q (q (w 0x287c44846f9820e 0x123452d85108e03 0x237c26f88f08eb3 0x117c141862e8ec3) (w 0x20561a886b28f6b 0xf3640e875f0799 0x144a0ddc4a90375 0x12d40dd48219512)) (q (w 0x277e540846c8377 0xc145ff4a1f88a6 0x2a2e545828e9503 0x2c0e2958b0b08d9) (w 0x237a5aec57b0cf9 0xb8431744a38946 0x29543e24b7b85c6 0x2052274c4e907be))))) (q (q (q (q (w 0x53c41848158ce6 0x2e6c2454a5582ae 0x2f1640e8b5c9737 0x304a5e4c2ff10ed) (w 0x81c18f4bd38626 0x303605e846697ff 0xc7618e81dd0645 0x1aa2191c4af11c1)) (q (w 0x6cc4704c1389ea 0x30fc5e8891a987f 0x12bc51e898511fe 0x185431b86a909ae) (w 0x191c0ce86590922 0x12460dd8555075a 0x6ec24884af1349 0x2f460a38a088923))) (q (q (w 0x23c40d9892b1126 0x127425389951306 0x25141d684b310de 0x12440dd89a50db2) (w 0x3126401836c987f 0x314617f814706d9 0x12a44b98bd11105 0x246c3608935075a)) (q (w 0x1afc0dd88e10366 0x6ec51e8491187e 0x124461f86bf130a 0xb0a248c3bd0376) (w 0xc143764bd181de 0x28545f38680987f 0x101c2fd4c53860a 0x2ccc2f14c558c02)))) (q (q (q (w 0x257c606862e9667 0x30362bb83f10aea 0x122c62bc60b0a95 0xdec1288bd298b3) (w 0x97419f4c5b86fe 0xa7a62ec37b0702 0x814347862703fe 0x318604680a898bf)) (q (w 0x179a631c5a50d35 0x202c4134ac99592 0x191c28d855c98cb 0x2d2e5a587da98cf) (w 0xdc5f982d5063d 0x9ec6128bf298d3 0x31ae07b8966984b 0x2f4a5a8cb5113cd))) (q (q (w 0x1ab2636c3151396 0x313c0824c6f89ea 0x19fc55887e098e3 0x1f8628c857b0a9a) (w 0x1974558cba10d01 0x31d606b8a8e98e7 0x77413e8199053d 0x31e640b87e298ef)) (q (w 0x31ee02a80570589 0x2fcc059803712cd 0x172a63ec27b0542 0x16c456c4c7f8856) (w 0x146c2ac4c818b5e 0x178c40587fa9907 0x1f823fdc54d0fca 0x178a3f0c65d0b4a))))))) (q (q (q (q (q (q (w 0x94c1bf49ed93da 0x321e302854a990b 0x11c45f3cbe70d05 0x32261c9858508e3) (w 0x14a23edc80b0fb5 0x31943f24c8b9616 0xe0412f834698cb 0x1ffc3f34c8d86f6)) (q (w 0x153c63c87aa8fcf 0x31e62bd867e8f57 0x2ffa3eec7ff0fb9 0x2ffe15182a105aa) (w 0x2f4c1a3822706fd 0x9741a34c8f8626 0x8e2648c37b0702 0x323c1a38251011a))) (q (q (w 0x8e6648831317a6 0x323e19280d70585 0xcec1a0825f03d5 0x1572649c37b0702) (w 0xb0264ac19d075a 0xd141604c97836e 0xc414e4c998ca2 0x162c3474c9b805e)) (q (w 0x25f42d28976993b 0x328610480aa993f 0x14da57fc22915fd 0xdcc6304ca38066) (w 0x329e31286aa994b 0x32a630b862b053d 0x18ac1514cab8a66 0x112c3004cad8c2e)))) (q (q (q (w 0x1bd637a8008995f 0xdea658c64d0ab1 0x2f4a659c2e7064a 0x184c6204cb584a6) (w 0xd045e94c418c2a 0x2a265bc38106fe 0xd5458a4cb98116 0x32ee2258602962b)) (q (w 0xa8a65ec1e3063d 0xb0265fc641032a 0x8bc1624cc18466 0x7ac661c27b054e) (w 0x1532662c61d0cde 0x195464b4cc78a32 0x332e32a82a69993 0xafa613cc270545))) (q (q (w 0x1a84666c19d064a 0x1e163c38784999f 0xa9a668c3250581 0x330c5c84cd3962a) (w 0x334e3288cd29723 0x33561a28651054d 0x18ba66bc45318e5 0xd1c1bf4cd9816e)) (q (w 0x2c0684cdb82c2 0x14c1604cdd8026 0x338663286a099bf 0x14c23f2c80b0fc9) (w 0x2f1a405c58d073a 0xc3c0f54ce3845a 0x78c1904ce5862e 0x189c355432183b2))))) (q (q (q (q (w 0x33a62298b5099cf 0x1a12675c343057d 0x24a237ec7b10dfa 0x16fc5e347b19886) (w 0x221a621c6b10d5a 0x1ab2676c9bd05fe 0x182432d82b3064a 0xf7c5c1878a99df)) (q (w 0x3bc53b478b8736 0x32d46494b8384f6 0x97c1c04c93996e 0xd443564cb58626) (w 0x1ac265bcbc703d6 0x19da357c6af0c3a 0x15cc2e646778aee 0xf1e1c583c68b9b))) (q (q (w 0x14722e4c5730b91 0xe34233451d871e 0xeae1c483aa88cf 0x6f20dfc173037d) (w 0x15cc2e541bd82e6 0x16762b8859c8b97 0x16822cfc5710b3d 0x5c40cc45a18ae2)) (q (w 0x65e0b881968333 0x2fca0cdc1710335 0x192c15346b18c6e 0x2dbe31b8b6e99e3) (w 0x2eaa05fc2e1017d 0x5c457f42e18c96 0x31fe2b98c7e95ff 0x6a22c4c5690b11)))) (q (q (q (w 0x5ac0d241a982d6 0x69e0b581a6834b 0xe6a13cc16d04f1 0xe141d9439b8706) (w 0xed61c283b48767 0xe620c0c1690301 0x15ac2da43998706 0x60e0b481828b6b)) (q (w 0x2d8259ac0671669 0x18e46144b618c7e 0x2f463258bd09853 0x1d8a607c63f181d) (w 0xc6462f47638c96 0x2d0e12d8b4298bf 0x108a5edc65517b5 0x185455c442383be))) (q (q (w 0x2dd62b88b749573 0x31da63ac0e118e9 0x5746484c7783ce 0x1f862b087e09923) (w 0x8e2640c56b1901 0x5c4579423982ba 0x2d7e31b8b5e95e7 0x2229dc1690a75)) (q (w 0x1ba400446f18de2 0x2637780088dd3 0x75a058c70f0161 0x1d0c0eb46ef8e82) (w 0x75e3a381d68e1f 0x8923a0c74d0449 0x1d5413c42258e9e 0x1d0e3cb83de84f3)))))) (q (q (q (q (q (w 0xf7a3a3c79907bd 0x1e7c1ef474d8f3a 0xf7e3d083de8e9f 0x1842260c7c10981) (w 0x201c3084755900a 0x19a640886688c23 0x1d52260c8230981 0x1ffc3a04755902e)) (q (w 0x1c663e987188e83 0x2c2397c7870e5d 0x1e1c11240b18f0e 0x1bbe40686ee844b) (w 0x1cca3a1c80d0e85 0x203c3744733901e 0x1c3e407870e8dd3 0x1cd23a3c80f0e8d))) (q (q (w 0x202439e47359012 0x1e1e40487908e7b 0x9e23c8c8090fd9 0x1fcc00442799012) (w 0x75e3f981d68013 0x1c8a3a6c7f30e99 0x1f1c3c947238f8e 0x1bc63e386f08f27)) (q (w 0x1ce23a7c7c70e9d 0x1de439247398ef2 0x1c1e3bc87068e4b 0x72386c7790e19) (w 0xfa400e477992be 0xe361c6801c87d3 0x721c4c3890039 0x257400e4797914e)))) (q (q (q (w 0xe2e1c5801c8f33 0x721c7c38f0039 0xfbc00e43e387c6 0x1e7646d801c87df) (w 0x723cfc9550039 0x24bc00e47a19292 0x1f1e4b5801c8f83 0x723e9c96f0039)) (q (w 0x253400e47ed92c6 0x1ffe48a801c8fe7 0x72402c9590039 0x254400e480790b2) (w 0x203647c801c9013 0x72407c8390039 0x6c1f9401d90fa 0x204645483f28037))) (q (q (w 0xfca008c01107e5 0x23044084017802e 0x1de6460877887e7 0x2fa28ec1770a39) (w 0x59c3cb40bf82ea 0x1e6645f87988f2f 0x30921c7c177071d 0x225c3ce48118c6e)) (q (w 0x1e7e45b879e8f3b 0x1f023d0c8ad0f41 0x23343e347c19146 0x1f4e46887d28f8f) (w 0x1fca3f6c8c50fd9 0x227c3ff47f39162 0x201645c88048fff 0x2022403c84d100d))))) (q (q (q (q (w 0x226c4064809916a 0x203e419880e901b 0x317a00ec8730039 0x2f6c15f48178c7a) (w 0x3c407587c09047 0x9cc1388b709067 0x5c00d89669073 0x157242cc9c70022)) (q (w 0xaca439c1b30caa 0x229e416887d8ed6 0x180c337825b0635 0x18e42c586930d1a) (w 0x22de5ff82c09153 0x22fe2d28ccf198d 0x23062ce820f0d21 0x19cc613831f0541))) (q (q (w 0x9fc15148db8c4e 0x2c5457548f9831a 0x24242d28902922b 0x9ec0c582a2925f) (w 0x185446d49498c7a 0x253617c8bc891b7 0x254659581b10719 0x2a52460c8c10d19)) (q (w 0x279a4aac39700f6 0x6cc2ac4959941a 0x338a4afc5b712bb 0x1ab435789638402) (w 0x14041a5837f06f6 0x1f74295496b8c9e 0xdfa3aec75d12df 0xdc14f4b2b8682)))) (q (q (q (w 0x2f2663b827d16e3 0x19f25edc7890731 0x1f644fd852b0c0a 0x115c22a8b78984b) (w 0x31de617847298bf 0x11ca667c20b0b39 0x10346674ce394f2 0x188c3478691053e)) (q (w 0x2cbc1484ccf8c3a 0x2bda597cb0114f2 0x2bde3498691040a 0x1ab2376cc010dd9) (w 0x2f241504c018cd6 0x9440f54bc984fa 0x3643754cf384ba 0x33de192837699eb))) (q (q (w 0xf7a594c4db1651 0x178267cc433086e 0xe40684cfb8afa 0x118c07a80c299fb) (w 0x271c67988428187 0x243884cff9192 0x297428740e781ce 0x340626d8b290e23)) (q (w 0x340e06c82770565 0x9ec682c0fd1641 0x143a683c9270cae 0x193c6004d0989b6) (w 0x285c4f5846c9a17 0x143c3e587c914f2 0x343e2d185e69a1b 0x342a688c08b027d))))))))) (q (q (q (q (q (q (q (q (w 0x344e35d85010696 0x216268ac40d0d21 0x2a7c348840d0996 0x13e442c4d178cd6) (w 0x16942a544f989fe 0x6c3e044ff8a32 0xac268cc011002e 0x1ac0554d1b8c12)) (q (w 0x347635d8c0080d7 0x33d268fc4370a25 0xd2c6004cf581ba 0x285c5054d218d76) (w 0x282e3ea87c90ed6 0xc22691c65d18f1 0x15ec61243098eda 0x144c25e8cf88edb))) (q (q (w 0x1dd2692c12d0a1e 0xcde165833703ae 0x19f21bec32506f9 0x17742894d278ade) (w 0x34ae33086809a53 0x3ec4b34d2d85e6 0x3fc6354d2f81ea 0x85c10c869c98d7)) (q (w 0xe1c1c1846a9a63 0x85c10c86a09a67 0x34de35d8a9e9a6b 0x85c10a8d1b1a61) (w 0x10fc3a187a29a37 0x34e635b8b688f47 0x14aa69dc3571801 0x9e43a24d3d8ada)))) (q (q (q (w 0x3dc3e34279859a 0x85415b42cd81fe 0x15a46934d3f842e 0x7c60f886849a4f) (w 0x153a6a0c2ed1a55 0x8546634d438092 0xe4c62f4d458432 0x34ce699846d08e6)) (q (w 0x108620d84210a95 0x351e31e831515f9 0x14a2023c0471a85 0xc545f94d438a32) (w 0xd141bc4d498c7a 0x15bc2b5869a9a97 0x353e1de85569a9b 0x106434d4d518b6e))) (q (q (w 0x34f26a9c4e10a22 0xca41b34d3d8ad2 0x355e01d83889aab 0x1e7a6acc5191495) (w 0x356e008801b002e 0x1b8a0f8c1f503e1 0x357635686b30b6e 0x31b26afc719020d)) (q (w 0x355a636c315119a 0x24f468c4d5782e2 0x10fc38687a69a33 0x1a726b0c3fb0106) (w 0x164c54f4d638cca 0x2fea6b2c63d0632 0x1adc52b4bfb8b46 0x6c1c54a578c7a))))) (q (q (q (q (w 0x1d3c3f785889acf 0x16d63fa85b48b13 0x15623f7c2ed1aa9 0x35923fac5bb036e) (w 0x5c3f94d558d6e 0x35a64c6801b0022 0xce26b5c34306f1 0x2d643f743398eea)) (q (w 0x18943594b599a82 0x168c2bc8b809adb 0x1c5c3bf83669703 0x35c61fd812a9adf) (w 0xaca3e1c7c30219 0xa1e4f98a17050e 0x35ce362833f1885 0x14a26bac34b0d5d))) (q (q (w 0x16141fb867d1696 0xb9c19283789aef 0x110422288589af3 0x35f6337868e9af7) (w 0x2792292c5250cf9 0x105c28747118e22 0x2da411a8cb69aff 0x1a3a685cd651a16)) (q (w 0x36060f58b770b26 0x355a6c1c65d1775 0x18942ac4d85802e 0x1af42db86a91b0f) (w 0x1aa431285569b13 0x1af46c485b70376 0x362e1ac8c429b13 0x1d3a5adc2ff16b5)))) (q (q (q (w 0x1e6a6c6c4e109b6 0x143a6c7c4e109b6 0x3f453b4d919512 0x365635a8a9e9b27) (w 0x8e462d823517a5 0x144a11cc15d1922 0x94c0f54d978872 0x5c414f4d9984be)) (q (w 0x359419f4d9b82ea 0x43416385109acb 0x1254314855c9b3b 0x3686066801c9b3f) (w 0x359e1db83bf1acd 0x1fb26d1c20b0b41 0x36964e1801b002e 0x369e3bd89f30565))) (q (q (w 0xdb26d4c0c70715 0x36ae17e8583182a 0xa1a6d0c0c71b41 0x1c5c5524287865a) (w 0x14762ba851c954b 0x2aae19682871555 0x11b26d6c2e70d09 0x36c62878daf94f6)) (q (w 0x36525b8cb710541 0x168c6634db39a2a 0x143c52e869a9b6b 0x36de13d8d9294bb) (w 0x36e62c884d11425 0x36ee2df83590d55 0x14b264bc353192d 0x35141b54dbd8302)))))) (q (q (q (q (q (w 0x36fe39a81809a8b 0x205412d824f03d5 0x14043594dc18bfa 0x108621085109b87) (w 0xeca6e0c5b71b81 0x181c58643b38096 0x16146bb8b0d8a52 0xe4c4f44dc587ee)) (q (w 0x27a64fd8a790b0a 0xad26bfcd7f0a25 0x1d143788cf50346 0x10542a54dc79662) (w 0x108621084198832 0x3726054802d014d 0xb026e5c24306d9 0x62c0e64dcd8356))) (q (q (w 0x35463278d509b9f 0x15326e8c39708e5 0x18143598dd38b46 0x15626eac6810cb6) (w 0x191434c85570922 0x375e17c867e8923 0x27fa6ecc0bd08cd 0xb40444ddb8292)) (q (w 0x143a016c0a70152 0x197450d4ddd829e 0x17243554ddf8b4a 0xd420780889bc3) (w 0xd605180a90406 0x2cca051c429078d 0x2d32101c57b0cba 0x162c34644298ca2)))) (q (q (q (w 0x181430584709667 0x11c4586868288e3 0x1a0e16c812688e3 0x1222586c58d0c05) (w 0x12226f1c7c913e2 0x378c2874de58c0e 0x197453f88249bc7 0x379e3038bba94ff)) (q (w 0x1f2c53c846d060a 0x15540de4de98a1e 0x2d322aac0570466 0x27c44f34deb8d76) (w 0x37be3868cf89bdb 0x306a6f8c70d0105 0x23c26f9c2470876 0x30642894df58c8a))) (q (q (w 0x32d419f837a9bef 0x37ee3038de29bf3 0x32b429b4dfd9776 0x380621883d69bff) (w 0xe6e37287890735 0x6623c4c9fd0d09 0x14ca0ccc2a3184e 0x2a24fec58f0322)) (q (w 0x287a701c08d0862 0x6ec2ac4e05829e 0x1af432c41bb8aae 0x382628d875a9c0f) (w 0x8d46604e0b8af2 0x334063879c9983 0x383e0dc8c669c1b 0x9ec3258cdf19e1))))) (q (q (q (q (w 0x3846364865899bf 0x17fa709c42d0b91 0x326270ac5790862 0x339e0db85c519ce) (w 0x1e7270bc0530379 0xb0c16080b300a6 0x2e3e5c7850e9c33 0x386e323851b0375)) (q (w 0xde270ec5ab0d35 0x1b3458b4e1f840a 0x60439a879a962f 0x388e3228c009c43) (w 0xdda5f1cbe307ad 0x4b2679c15d19e6 0x1b043564e258236 0x27c45938c589c4f))) (q (q (w 0x37b66f6871298b3 0x14aa645cc8b08dd 0x378a714c5190ac2 0xdb2715c4d908b2) (w 0x38b617e81f183e2 0x122a25dc4bb08d9 0x146c3174e2f81c2 0x31dc0834e318c66)) (q (w 0x144a719c14918ef 0x5540834e358292 0x137c1968a0c9c6f 0x251e23989469c73) (w 0x38ee1c383851c5d 0xa4271ec4df1bb9 0x16fc3574e3f960a 0x390e11b813e9c83)))) (q (q (q (w 0xee42ab4e458d5e 0xa72723c64d0b86 0x16dc3544e49831a 0x194c6a74e4b8c9a) (w 0x37063268dc09c9b 0x65a47cc64111f1 0x152c4ab4e4f8416 0x394e27a86ae9ca3)) (q (w 0x39562de85030d5d 0x18e433583170d1d 0x1cd40c14e578b32 0x21f643e87be9cb3) (w 0xdea72dc66b1b75 0x1d5c1484e5d82b6 0x462730ca4b1cbf 0x388a038c15900e2))) (q (q (w 0x338c3be4e238d6a 0x369e6d383669cc7 0x381a732c6370541 0xb743564e678c66) (w 0x192432c42dd85c6 0x39a607d849485c7 0x2ec2735c58b0a65 0x99c3004e6d8c6e)) (q (w 0x39c626f8aa69cdf 0x2f72739c4b510ad 0xd1c1bb4e7582a6 0x2cce31c8b329cef) (w 0xd9a73cc26f0ea9 0x3b408c4e7b828e 0x35f62c58d7c9cfb 0x167a73fc2290bfd))))))) (q (q (q (q (q (q (w 0x146c29b42118422 0x327631c8c9c9d03 0xaca741ce3f08dd 0x384742c26f065a) (w 0x3a26192813a9d0f 0x251a52fca5f0d41 0x38ec3db8a790952 0x127c4a589130706)) (q (w 0x110430049139ce6 0x180c21385fa928f 0x396e35b8e5a9c77 0x712685c6b71a15) (w 0x244c4b24e73833a 0x17062e085fa9227 0x722745c14f06cd 0x393c2984e8d836a))) (q (q (w 0x186630c86290a6e 0x722747c2f706cd 0x1adc3464e918366 0x3a4e31c866b0b16) (w 0x38423a4c6510e91 0x6cc1624e118c62 0x3a5e13682909d2b 0xa8a70fce1f153d)) (q (w 0x259274cc27b0c82 0x3141514e9b896a 0xb9274ec641031a 0x63474c4e9f8246) (w 0x3a8e23d85369d43 0xd9a752c06f0391 0x283c15a4ea785f2 0x4400d87a09d53)))) (q (q (q (w 0x1e82755c97b002e 0x172a756c0c50192 0x9f414f4eaf845a 0x92c55f4eb1831a) (w 0x3ace32a82c0957f 0x11f601c847d0755 0x2e5275ac64d0aad 0xccc56c4b958caa)) (q (w 0x19744ff4eb78662 0x3aee01d81969d73 0x152c2a7821f0349 0x3afe28d88729d7b) (w 0x127c51684531265 0x197452e4ec19282 0x3b1631b82e29d87 0x3b1e363816112d5))) (q (q (w 0x4400b801b100d 0x31c37b4ec990ce 0x2c5421446f788be 0x38450782b28853) (w 0x7aa765c9f113e6 0x1a44346820f05aa 0x270c0088da49d9b 0xdc01781c29b4b)) (q (w 0x20e641c82909d9f 0x1974768c3050d01 0x3b5603981189da7 0x3b5e11b842f0b91) (w 0x2cfa76cc4150769 0x279a59fc32d09be 0x114c26f86111732 0x33a2308c16f02da))))) (q (q (q (q (w 0x127c4574edb89be 0x22840aa8d0c9dbb 0x35c67883250686 0x12a426f88ab1db6) (w 0xbfc5dd4edf9dba 0x3b8e0d982c09dc3 0x1e5a772c3ad0919 0x2ddc40882a10166)) (q (w 0x33c466f82c10356 0x18dc13d88bd02ce 0x3e43cb4ee78c96 0x18dc13d82a10166) (w 0xd4c5bb8ee99022 0x3362775c167117a 0x1e5c28e8cd985be 0x6140d881b303d6))) (q (q (w 0x18dc13d88bd02ce 0xb1444a8eed8c96 0xa84408864b1dd6 0x22f41a98b77053e) (w 0x3bae13d863702ce 0xa7c775818d1129 0x22f40b3835316ee 0x2252775c63704f6)) (q (w 0x21c2773ceeb1dce 0x35bc0834eeb828e 0xbfc77580d71adf 0xc9477388cb10e2) (w 0x8040e14eef99be 0x3bce1008ece9de3 0x37c2634c2bd18d2 0x3494289809507f6)))) (q (q (q (w 0x1f2c461826b0262 0x1ecc53c86bd0e5e 0x114c76f846d119e 0x127c25788af1166) (w 0x6ac32c81cd0402 0x7440018c690582 0x18dc13d88bb114a 0xbfc775835d0c96)) (q (w 0x22ac01780371022 0x2cc7778797019a 0x22544388ee71196 0x1c5c02d810c83a3) (w 0xd9c57f877f0396 0x22f4160832505aa 0x31a6173864b04f6 0x1e5c55c851d186d))) (q (q (w 0x31a402981ab0366 0x59c44a8ea10316 0x12bc45981550c96 0x7445b786370542) (w 0xd046e641d184f6 0x22547748bd3186f 0x22f40b381d11142 0x22ba0e8c64b04f6)) (q (w 0x1afc24e88cf19ae 0x3b7c53b88ce98d3 0x31a445981d104f6 0x232c06388ab0cb2) (w 0x2f4c6788bff05ce 0x18dc0b38cc3117a 0x192c13d81d11dce 0x1e5c01781cc98d3)))))) (q (q (q (q (q (w 0x2ffc16281b118d2 0x3b9c31b8bd304f6 0xb540f582070402 0x744661816719e2) (w 0x59e44a88bd0c96 0xa7c44a818d1dd9 0xb140b388110542 0x9ec0e88cf11986)) (q (w 0x212a0b3c64b0c6e 0x59e0b381d1896a 0x325a3cbc0ff15c1 0xbc0e448958caa) (w 0xd0458948bd8316 0x59e0b388c695c3 0x1222634c1b71905 0x146c6a84a999532))) (q (q (w 0x133c2ce868e9907 0x349625788c6992f 0x12226a8c0e10569 0x114c26f8bcf979e) (w 0x191445580e1119e 0x3b145d584a9115e 0x59c44e816d02d6 0x3b7e0e88d251166)) (q (w 0x3b9e2db864d1699 0x32aa76fcedf118d 0x1ad44634cab831a 0x353e28d8d4e9dd3) (w 0x212a775c6cd118d 0x22bc25a8b3f01c2 0x2e6469288b3093e 0x2d4c3b5882d0ed2)))) (q (q (q (w 0x59c44e816b02da 0x3b7a59fc8cf118e 0x3ba459f4d259dd6 0x2cfe76f8d251142) (w 0x1a72670cce10a99 0x120476e4d2596d6 0x5b422987549dbf 0x137c6314ee982de)) (q (w 0x5ac6a84eeb8cba 0x3bb60e88d5182da 0x1a6a777c4a91155 0x2eaa77ac65d09be) (w 0x18447774ef78d82 0x12d442580e10cba 0x2cfc4658167113a 0x12bc4598edf115e))) (q (q (w 0x3ba43b28eec8c23 0x59c44e84a91156 0x380259fcedf115e 0x42c289839100b6) (w 0x1c643e883ad08d6 0x1d943b48c3d14f2 0x5ac0708d5102aa 0x22ac30381d102da)) (q (w 0x3bdc45084a9167e 0x227430888cf0c8a 0x22cc76f88af02ce 0x102c5ba4167895e) (w 0x39da0b5c5330a6e 0xc34758461182b6 0x51408648ab8c82 0x2f4c19f8c84915f))))) (q (q (q (q (w 0x231a59fcdf9196a 0xe8423f416782ce 0x16f44a34c858c7e 0x37e677788c6928f) (w 0x21c273bc5b70921 0x59c44c8df91502 0x98c0e5487182da 0x2b0c5388d509bf3)) (q (w 0x35460b3889902d2 0x74276fc0770231 0x19620e8c8c71aa2 0x74444e8d518c96) (w 0x21c446588c70c62 0x1843838cf883a3 0x198c0868bdd0a22 0x1d7c52587190fa2))) (q (q (w 0x212c0aa82930eae 0x5a4003800302da 0x114c45d88a502de 0x137c46181671132) (w 0x22cc36688a1119e 0x232c35a86c90d96 0x12d446381d110e2 0x3182001ceef118e)) (q (w 0x137c2874007849a 0xe00188c682cf 0x37aa0b4c65518d1 0x12420b6c651068a) (w 0x1af42db86590c2e 0x746582846c82df 0x1732001c0031db9 0x1c1e2fd8603084e)))) (q (q (q (w 0x231a425cc6518c5 0x3a6c42b40038006 0x846208821090af 0x3652204c40908f9) (w 0x1aec72b447d8c62 0x226635b8ee690e3 0x3bda44ec0cb1d59 0x19340b748a18c8a)) (q (w 0x22963268d8882df 0x257a0ddc6470375 0x191471348b38c9a 0x230e31c8d7c9177) (w 0x1e5a463c6471c61 0x190475847978cae 0x233e3098aba9197 0x236a27fc56109fd))) (q (q (w 0x19ac6d948db8cd6 0x2aee3208caa92bf 0x333a579c6bb15e5 0x18ec68b4c618c26) (w 0x2d6e0a78b5a98cb 0x359259fc6c5167d 0x19546734c698d8a 0x2c6e0a48b1a9957)) (q (w 0x36aa667c63d1b01 0x19346ae4ce7848a 0x35760a48d0c9a2f 0x34e069800d01a9) (w 0x3562ad861f0abd 0x3a722adc6451ccd 0x1ad44af455f84fe 0x32ae1aa8caa92bf)))))))) (q (q (q (q (q (q (q (w 0x210a685c64f1a15 0x259a6b2c8ed00ea 0x35226bec8ed00ce 0x6c6c24d81830a) (w 0x36260bf82929b0b 0x2da21cdc0030735 0x396c65b4d958d72 0x137c4a286451aaa)) (q (w 0x36ae49e88a309ae 0x21546d9c0e119d1 0x12bc49a8dab1222 0x127c49982e1096a) (w 0x27c47544dab945a 0x1b246d54e2793e6 0x38c622585149b57 0x34ea72bc3570d59))) (q (q (w 0x37b40834d3b8ca2 0x399e06488329bdb 0x3a6e304860f1561 0x7240e682271841) (w 0x356a610c18d1196 0x2e0c4ed4d5b9356 0x3a76486886d1252 0x722754c0db0911)) (q (w 0x2de2756c0650362 0x279c24380db075e 0x1f142734b798006 0x3346d444e78e8e) (w 0x1f141e4847e8f8b 0x3ac609381409b53 0x11dc01e840f010d 0x103e2e286b2810f)))) (q (q (q (w 0x203a23bc1ad0385 0x210400b80110036 0x3b9e35a8b689dbb 0x296e2858a5b13cd) (w 0x3ba610a821f0bcd 0x326270ec6071c39 0xbf43404eed8366 0x372e0a88dca9ddf)) (q (w 0x2b62564cac90d41 0x14b429583fd0afe 0x138c34d43fd8006 0x57c09c4ef78cc6) (w 0x1e563ca83b48273 0xc27184e515b1 0x3bee13882909df3 0x11fa77ec6b91a75))) (q (q (w 0x320277fc6170c52 0xc3724c818006 0x2600180088dcb 0x317a374c0030dd1) (w 0xc37a4c5f8006 0x1bae00186ea8deb 0x2cc2378c0030de1 0xc3a54b318006)) (q (w 0x1d1600187448e97 0x1c3a377c0030ddd 0xc0eb470f8006 0x34ce0018d3283af) (w 0x2b62073c00301cd 0xc13c4ad98006 0xcde001833684f3 0x371a67ac00319e9))))) (q (q (q (q (w 0xc75b4dc78006 0xe00188389d6f 0x20e6378873f034d 0x3842780c6f11661) (w 0x280c1624f038c96 0x257628d895c9e0b 0xd9a783c5cd0bf9 0x3382784c82d0f0a)) (q (w 0x3c2e28c85a50ac2 0x3c3603086e50e05 0x19144954f0f9b12 0x692788cd510cb2) (w 0x3b9a789c7450e7a 0x13943504ee78c8a 0x3c5e26f8d0c9e2b 0x36c278cca791a65))) (q (q (w 0x137c3504f1b89b2 0x191432389be9e3b 0x3c860708dec9e3f 0x6c00880171011) (w 0x11142fc4f23933a 0x30cc4124f258b22 0x3ca62298ef51e4f 0x3c9a795c6f507bd)) (q (w 0x9fc4034f2d88a6 0x213a64dc29f1936 0x162c3014f2f95ca 0x712799c44b1e63) (w 0x2cda79ac1cb0062 0x5cc5fb4b378c4e 0x304263812697ef 0x64e0c985349e6f)))) (q (q (q (w 0x3ce60ec81e30635 0x3cee26e84d90f35 0xb0c5d2c1ab1749 0x245279ec64b057e) (w 0x32fa5d2c2bf174a 0x2c543594f3f8192 0x3a5632a8e949e83 0x3d0e32180cd08fd)) (q (w 0x3d1613780e10565 0x3d1e2ba85730375 0x3d1c7a4c4af1339 0x270c13288e89e8f) (w 0x3d361a589ce9e97 0x1de27a7c65512b9 0x2dc4150862f016e 0xed23bcc5750aee))) (q (q (w 0x69a7a8c79b0f0e 0x3d1c4e34f53843e 0x3d5e25a89c69eab 0x1a727acc6310d1d) (w 0x19745034f5b9902 0x3d342d282029ebb 0x3d544db83250476 0x15c42bb8f588407)) (q (w 0x272c1018f4a9e9b 0xdc41b789c71e9a 0x80c2b08f4a8407 0x3d12101cf55136e) (w 0x263432e85a51a4a 0x19143248907139e 0x14cc32c89231546 0x7941328d511386)))))) (q (q (q (q (q (w 0xc942ba857103d2 0xfb41f88f571d92 0x272c7aa89b707ce 0x18cc1b8836f1e9a) (w 0x23a44e382031356 0x27ec5cf837a8407 0x3bd476188250286 0xdbe4c6865d09be)) (q (w 0x20025cfc58315b1 0x19143554801972e 0xeb47004b978d82 0xb0470b82c29a4b) (w 0x15dc5cb89c69c03 0x134a70bc2030ae6 0xfc41f384af0952 0x18c43668f4b8d1a))) (q (q (w 0x15c42bb89cb138e 0x127c1b78f229e9b 0xfc41f683e7095e 0x385c4e789c70b4a) (w 0x80c47482651386 0x54c52e42039e9a 0x1b644c68f2309be 0xfb41f389c7093e)) (q (w 0x270c32e85a507e2 0x80c7ab8ec9139e 0x99476e8e171e9a 0xfb41f388e904c6) (w 0x3d1c4db420387e2 0x38471342038406 0xf9e070848c86df 0x31121f6c6f50f29)))) (q (q (q (w 0x38ba3cac2c9075a 0x271a622c2b50c1e 0x3aec29842038406 0x19346f54e178a66) (w 0x14c0288eb09bd7 0x2eb46364ebb8026 0x3845554c6d85ce 0x1232555c4df02aa)) (q (w 0x222a76ec4df1c72 0x2a8c2994f47829e 0x15c40f481e51356 0xbfc4454aa38aea) (w 0x3d6625789c69e9b 0x273a2fbc5f707ad 0xb026e1c32d1b86 0x19045514f5f84f6))) (q (q (w 0x5e40e44f619356 0x15dc1928dc29ec7 0x7ec2954dc38ae6 0x54421e4f6583ee) (w 0x3da632789ce9ecf 0x3da27b5c27f053d 0xc6a6e1cdc3065a 0x77c23e86b51756)) (q (w 0x1914101857103d2 0x135c6ee888a8637 0xbe41b287830fa2 0x1aac3548907064a) (w 0x8ec2b985771756 0x272c101893d0c8a 0x88c56c447d8636 0x178c6a084d91ed3))))) (q (q (q (q (w 0x1fe440d836b0a1e 0x1db43ee877d0f96 0x26340e481790a56 0x3714219849f00ea) (w 0x14642b0857b1836 0x5544838ce71ec2 0x8ec4ad8567177e 0x270c49e8f55136e)) (q (w 0x80c23e86bd04d6 0x12a44bd81df03ca 0x11f64e3831b1396 0x11f43b6c4b510cd) (w 0x1afc609447d938e 0x15cc2bb847d133a 0xb1223ec9c70c8a 0x192c31b827b181a))) (q (q (w 0x3db624f898c9827 0x8ec25a88671556 0x2aae101893d133a 0x3dbe17482f50e95) (w 0x35c15f83251a19 0x127c4c684df1bda 0x80c49e899d02aa 0x3d64555892312f6)) (q (w 0x1db44e3847d139e 0x11f64e384a9138e 0xbfc2368e9b1499 0x293630d82c08edb) (w 0x2aae19280d70591 0xdaa23ec47d11d1 0x188c14f4f7182aa 0x70429a4f738c26)))) (q (q (q (w 0x3d867b088e89eeb 0x142a7bbc5a915b1 0x127c2334f799e76 0x2dbc3178475016e) (w 0x15dc0df864b04f6 0x3d542ba83f103ca 0x11f44e386370382 0x343426b8eba88eb)) (q (w 0xc6c4e7835b065a 0x24f41f881e903ca 0x6c449189c70406 0x77c18f847d08ea) (w 0x31220efc20303d2 0x12b44c6886701c2 0x8ec0ef897b0932 0x248c4e38203127a))) (q (q (w 0xb9c23e84750362 0x77e101893d1e8e 0x248c0ce823b1569 0x24f47a384750362) (w 0x18dc14f826d0406 0x7047ac899d03be 0x25ea0f4c9c708fa 0x135c43384a91e42)) (q (w 0x273c4c686b31eae 0x7a4192832d1b86 0x15dc7a381df1ee6 0x248c101893d0ae6) (w 0x3d644ce84750362 0x7064e3847d0382 0x271a0efcbbf12f5 0x59c4e741e9893e))))))) (q (q (q (q (q (q (w 0x272c53c831b0f96 0x5544e38bbf08da 0x7044838203127a 0x26342298f5710ce) (w 0x12a44bd41c183d2 0x3d244e381c103d3 0x1bca0e0c8e9138e 0x3d2a101c5750ae2)) (q (w 0x15c42bb89cb0c62 0x2d9c4f381e88637 0x137c0708ef5104e 0x19244e7898d0b4a) (w 0x2a04445435b8c8a 0x241c31a826f12f6 0x26dc1ad8bab0cb2 0x17ec4e185750376))) (q (q (w 0xc6c2b885730382 0xc6e7a484b510ce 0x10647ae821b15b1 0xc0c178854d086e) (w 0x377c5938a1708aa 0x1bb42b085190b4a 0x6ec4db8c0b1812 0x15ec4ad85750ace)) (q (w 0x17ec4e186331356 0x273c32e85710382 0x18c44e585731882 0x18d44bd82e1120e) (w 0xc6c491864b0cb2 0x2efc49e435b9e92 0x25ec170890706b6 0x196431889cb0c6a)))) (q (q (q (w 0xc6e18d89230c96 0x29e42548a1512f5 0x1b344e58ef5104a 0x26740dd89b70b4a) (w 0x270c2ba85730db2 0xc6c36089cf0dae 0x229c350435b9eda 0x3841968e39141e)) (q (w 0x3c2c551441989be 0x33c40098325037a 0x18bc606819d08ce 0x7942bb827b1826) (w 0x1ad44e7863107e2 0x6ec4db86c91386 0x15cc18d86cb133a 0x3c3a0dec64b0aea))) (q (q (w 0x1bfc3e8810d17ba 0x18243f587e90e36 0x3cb42b08c63117e 0x36c06f80d712b6) (w 0x318a0f2c4df1bda 0x1bfc50b82930c12 0x5e423787b30f52 0x26ac3ad82030722)) (q (w 0x114c0de890703ca 0x106449184a912f6 0x16942b8848109be 0x15d42b981bb136e) (w 0x1ad44e786c91386 0x24f425a886702aa 0xc6c365899d06b6 0x5e40e241bd9eda))))) (q (q (q (q (w 0xfc617c869683cb 0xcb47ae882d0dfe 0x1d40bc81cc88eb 0x10ec3ed88411c52) (w 0x23a434287891032 0x6f44e581c10af6 0x15d42b98491136e 0x26740aa86bd1386)) (q (w 0xd6c49e831b0d7e 0x3d347b084b510ce 0xd6c49e81bd1396 0x7a65df81e888fb) (w 0xd6c49e847d120e 0x3d6a23ec1bd1396 0x337c3bc45679a02 0xc94196892304f6))) (q (q (w 0x2eb471682e70ace 0x1e144fd89e9142e 0x144c3ea87cb0f92 0x26dc5ac85fd0862) (w 0x141c0dd81550dc2 0x256c2ba85710ae6 0xd6c49e831b0382 0x273c32e84b510ce)) (q (w 0x12a44bd81bd1396 0x159e7b08f4908fa 0x24f40de81e91395 0x7a62b3890706b6) (w 0x3b74507854916d9 0xcb420c84df1c72 0x794295441981c2 0x14642bd856111d2)))) (q (q (q (w 0x281c41287d90382 0x63410141c18cba 0x11d44d5890711d2 0x1dac15b819d0382) (w 0x1b544e18a07105a 0xcb40708419133a 0x19244db8923131a 0x19740f486470c96)) (q (w 0x24f418d847d139e 0x219c0de89cb06b6 0x77c48341c1896a 0x24f40e086370c6a) (w 0x6f60de89cb06b6 0xdb20e0c179052d 0x15f456c41df9b22 0x283c45341e58afe))) (q (q (w 0x38455381e9941a 0xd0c1bf4203865a 0xd6e17382908637 0x1a6a1f3c4df07cd) (w 0x121a23ac4e10b5e 0x1bd220ac4151c3a 0x318a23ec0db01be 0x55475345678cba)) (q (w 0x1e603c80aa8ae3 0x38402280431889 0x15d622685148ae7 0x15de0d3870f0e75) (w 0x192619783291661 0x15321e5c3cb0a69 0x169463186f38c0a 0x210607286ea8ef3)))))) (q (q (q (q (q (w 0x219e10d82230a99 0x29e450e860f08d9 0x56c76f488b8dfe 0x6f60de89c6914f) (w 0x1a0245fc4f51df9 0x16042f448e985fe 0x241e1c9846a8bd3 0x1394243841d1521)) (q (w 0x24f676c84869247 0x3424adc343054d 0x25ee6a38d49006e 0x243a4c6c32d0d39) (w 0xbdc14b499d94ee 0xc2c0eb876e9357 0x270e2a486a0936f 0x271e17a817d052d))) (q (q (w 0x272e18a86d30701 0x273e3bc8ccd15f1 0x1572506c1bd1989 0x5cc0f54aa38372) (w 0xb0c162833b0682 0x15b45254ab5837a 0x198c1ef4b598ade 0x2db6350869f083a)) (q (w 0x1a7a5eec08b00b1 0x2c52606c6650596 0x304e0de83451146 0x292a622c58b0a69) (w 0x2b6a333c7450cce 0x187c6218b6905aa 0x31142988171040e 0x19ac64e858b0c72)))) (q (q (q (w 0xd1468e4adb837a 0xa2c5254b698ca2 0x5d40b982c08517 0x19441a286ac998b) (w 0x34763128530999b 0x352632685c51b29 0xcfa6c8c51b0a61 0x6f40f5433f837a)) (q (w 0xd1e0de834683d7 0x208a579c1bd15e5 0x6f45c84823837a 0x2d7e0de8b5e9723) (w 0x2dca3e6c1bd0f99 0x6f45e94b73837a 0x32360de8c8c97a7 0x2bfa649c1bd1925))) (q (q (w 0x6f458a4aff837a 0x32460de8c90962b 0x339266dc1bd19b5 0x6f45bb4ce5837a) (w 0x32de0de8cb696ef 0x316a669c1bd19a5 0x6f448a4c5b837a 0x460de8010922b)) (q (w 0x2bda62ec1bd18b9 0x6f400b4af7837a 0x6e0de801a802f 0x333a685c1bd1a15) (w 0x6f46b94ccf837a 0x36560de8dc09ae7 0x366211cc1bd0471 0x6f459f4d99837a))))) (q (q (q (q (w 0x31a60de8c68967f 0x33ca6b3c1bd1acd 0x6f47664cf3837a 0x10a60de84289b83) (w 0x308255fc1bd157d 0x6f43084c21837a 0x36160de8d848c23 0x3d026e1c1bd1e79)) (q (w 0x6f45fb4ddf837a 0x6f60de8ba497ef 0x292a5d2c2751495 0x19845d24e1d8556) (w 0x3a9e008880c974b 0x139a75dc0f9057d 0xcac59844e78836 0xc2637783089d9b))) (q (q (w 0x3b66008801b0ffd 0x3aca76ec5bf17a5 0xc3455f4efd86ae 0xd2c363837f06f6) (w 0x99465a8cda9e1f 0x3b741bc4f3d8db6 0x3d06189833e9dbb 0xdea7a3c37f0702)) (q (w 0x92c12b8bd3067e 0x5844414f479e8e 0x32be2df8cae9e93 0x2f4a7a5c05b18e1) (w 0x5c7534f4d8356 0x95c19f4ea78036 0x14ca7aac37b0702 0x14d27abc1890b1e)))) (q (q (q (w 0x3d860c48f598b1e 0x3bc7b6c3570379 0x29dc31386ac9ef7 0x3df632880ef06ae) (w 0xa84579827d157d 0x18f418a8d9b053a 0x31a66348ae495e7 0x3dfe008801b0f39)) (q (w 0xcfc7c0cabf06fd 0x1aec7aa8317061e 0x366c35d8c689f07 0x1672634c63d062a) (w 0x103408a8c691536 0x2bcc6cd8d371eaa 0x1aec31e831514b2 0x2afc19f8378822b))) (q (q (w 0x4544558d9b10e2 0x45635d863d062a 0x21c630881890399 0x2bdc455866f192d) (w 0x8841258817157e 0x205e31e83151396 0xe041bd833b157d 0x339455f8b2a9397)) (q (w 0x32da4e5c9cb061e 0xd647204a599b76 0xa8457bcb7715e7 0x19ac6aa8a590c46) (w 0xd640f54b2b8c7a 0x167472d8cb6992f 0x1a443118185081a 0x3924150829d153e)))))))))) (q (q (q (q (q (q (w 0x1aca2cec63d0cd6 0x34de313827d15ba 0x7ac140813305c9 0x11c75e4133837a) (w 0x6f617c8684808f 0xa3a6ddc0450915 0xbd45984e5b8c12 0xbfc43a4ebd85d2)) (q (w 0x396e72d86809f0b 0xa8a7c3c5bf16ed 0x14b27c4c17502e2 0xd646004f8b8a32) (w 0x39241518b770c46 0x39260c6863d1f12 0x4fa7c6c1ad0391 0x19341a886af1dae))) (q (q (w 0x39127c7ccb703d6 0x6346ff4e4586b2 0x2b6e35b8ada9bff 0x103e3268359081d) (w 0x343a722ce451f1d 0x3cd406a84310476 0x732687c1b307ae 0x2bdc52b4f8f8476)) (q (w 0x99c0e54af78d6e 0x3e460c68e8084cf 0x122a7c9c0d714ed 0x3c457744e789ce) (w 0x93c12d81ea95df 0x11bc1cb8f189f2b 0xfac7584f1994f2 0x3e0a758ced70b92)))) (q (q (q (w 0x6345f94f9782b6 0x61455a4f998c82 0x7aa7cdc29d119e 0xd8a7cec353069a) (w 0x95c0994f9f8476 0x4ce1a283790496 0x1a3c301822d16ed 0x18f42c884451e4a)) (q (w 0x3e542df85fe9f43 0x1a3c202831116ee 0x18f433585910d1a 0x3e8e1a882e48bff) (w 0x1627d2c18517e5 0x378202cc1ad0122 0x3df431381b30a06 0x19441ab8a7714ea))) (q (q (w 0x2dd420383d69bc3 0x3e9e5cc84869efb 0x3ea64cc8ebf132d 0x3eae17a817d051d) (w 0x3a527d6c23f06c9 0x96c2fd4faf8506 0x5c7bf4fb18b6e 0x3b6600b8ed89eff)) (q (w 0x3ece01582f50a75 0x3caa7dac33b03d5 0x9ec74a4fb7872e 0x3a5431588729f73) (w 0x69e10d81a69f77 0x3ef657c82af0ef1 0x3aca7dfc8731009 0x58448d4fc18366))))) (q (q (q (q (w 0x205e36988169f87 0x14aa7e2c1b11d75 0x15e45814b0b9616 0x3f1e17281ea9607) (w 0x3f265bb8f9d1625 0x3e540e54fcb8632 0x1b4c0b089ca9f9b 0x22ac55f81cc9f9f)) (q (w 0x19473e4fd1831a 0xe0412b83469cfb 0x2afc66d4e5d9cba 0x3ed27e9c317061e) (w 0x3e44044fb58682 0x161c0c04fd581e6 0x3efe1c78fbe9faf 0x2572483ca79120d))) (q (q (w 0x257632a8ebf18fe 0x3a541e782811f99 0x14527e6c1b31f76 0xd9228ac6cf0886) (w 0x16b42f14fd99a62 0x31fc1a98e429fb7 0x22e2721c8730ab2 0x34727eec1751d2a)) (q (w 0x3476599858b0c72 0x3f7e38787710669 0x3f8679a819b0389 0xde21a6c34d15fd) (w 0x7dc0c14fe38da2 0x2e347a986a09fcb 0x11b41828be69ea7 0x22de13d88b697cf)))) (q (q (q (w 0x5c444d8b6f1191 0x3e407989669fcf 0x3fae63f85589fd3 0x17227f6c39107ad) (w 0x18bc359846707d6 0x14d4108803c9fdf 0x8b40ff81ea807b 0xaec0378f350392)) (q (w 0x3fc6141880d0502 0xb040e182011629 0x12d44284ff38ca2 0xafc11a8c7e9feb) (w 0x6cc7dd8e951406 0x18bc05e838c9f77 0x35c4ce4ff78a3a 0x143c3e489f113ce))) (q (q (w 0x3d343e04ff98c36 0x3e47ce80f30582 0x7ec1844f4d84f6 0x19f4165822303f7) (w 0x19744f28a910d02 0x30de61b8bd28613 0x36be2298daf1c79 0xa744eb82e718e5)) (q (w 0x1db24a4c18b1292 0x309c7e4476d8cba 0x1db451089d70542 0x3fa47dc89bb0a32) (w 0x3a844d788c904f6 0x1db644784531292 0x3e740c28ef11ee5 0x19457781b1058a)))))) (q (q (q (w 0x3bc06480c512ce 0x2ac24a4c8c904f6 0x2a52558c65d05fe 0x22f2778c39300fe) (w 0x3fa45b88b770356 0x275c51088c904f6 0x3f1a7e4c4531562 0x2d47ce8a0d1626)) (q (w 0x2dc45f980d1030a 0x9ec2348fc91f96 0x275c51089491192 0x1db4229888f1562) (w 0x2c9c6da86b28edb 0x11b467487a909ae 0xd5c160819d1293 0x26bc328827b08a6))) (q (q (w 0x36d64dd80d71d42 0x2c540c28f4b1fe5 0x35c6da81b31d66 0x29dc464827b08a6) (w 0x3b8c6da4f4b84f6 0xa740c28cd3162a 0xd7413d88db1e96 0x223c0a386511192)) (w 0x19a7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6247244621162532862840330510188548),(3,7674633757517434462344),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(22,62871669684270893737582734),(26,66800826099900788803485832),(30,623994323798500117755466940549),(35,886453928013460644046087569431),(44,7305698876042572267655),(53,7674638256168252833925),(56,761192459732680849),(60,7674638256168252801037),(67,547233879010451193577465774213),(81,1035950524204638342),(88,15975249690491451785235),(95,100067639189659),(97,968371786755506323),(105,116560313385109),(106,130857387475110),(115,25994340335139282386731012),(138,9408978994412616229017),(153,5192928283519848188374816790954145),(156,8302034716959037333646),(179,1585336894333050912),(180,1071983720276615343),(181,623995533130296754880224985224),(182,1148557009173881015),(183,140204444623079),(192,1315079681447600132),(193,1315106069726666756),(201,1062975419295572101),(203,810742502202318980),(204,73752887527039391577047172),(205,1026919682631049348),(210,1324087980348203014),(211,1324114369768120326),(212,1324114369164140550),(221,1121527164602957921),(222,1711436585125814325),(223,1035927981531652230),(224,169335864131637),(232,20737335378),(235,1806001728584532012),(239,3579091724402780667936),(242,2292182188181463838263381710028846),(244,115759333124481663594061846),(245,102266259734690),(248,114859759342582637286236192),(253,269902967459890680502558244892),(257,38388006882169101775986713),(264,138554573168781),(270,1396146124410445839),(272,9445818439364976648352),(274,130870278536229392593764366),(284,1153027619626958993),(307,1085460430070096008),(316,262462330902642123870004674578),(323,15237582613718174720022),(325,124826092322162294972129317),(326,18135842874291025558609932),(334,103366241058964),(339,1107989974220185750),(351,104465886920854),(355,2892057),(358,9298127387684947132540),(366,9445881518899099820187),(368,140754199961781),(369,140754200461527),(388,7748821341412801927172918853664796),(397,1153027619761291424),(398,138551351550132),(400,138551150149807),(401,16711483488),(411,38085074315869460290191404),(412,14757962747159199006766),(415,1148524020670759074),(419,106115691282594),(422,105015642824869),(429,169337474687026),(439,15237433991081509568537),(446,9445602263833278414911),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(460,1459212463857246212),(461,30225949706249592599789572),(469,1026937276964839556),(473,1468220762757849127),(474,1468229558850871302),(483,1035945575865442438),(485,1062975419496824969),(486,235303877443637),(495,15053020595190753755202),(497,923326993851793540),(499,103367843486942513972305945),(500,932334193106534532),(502,30830486412040401280090116),(503,986377388634980484),(504,1387177409069375541),(505,119860593524899),(510,3969686470582679748221268326546125840978395172),(516,125359158239381),(519,1148555359436914863),(522,945889557857589533980372901967),(524,314473646016451012195346997273),(528,886471457437845056170932953120),(529,77380144857956366622785709),(532,77380661434355418943291554),(563,981902380739747986),(568,940872212773717115898595672124),(570,14093884496543895789647),(571,6494042136800291520647),(574,15089828501747556081668),(584,1148554810150936802),(593,136900473200726),(605,186923352809557),(607,155039394127890),(608,15237560095721782919194),(627,465527215438950561632823577518010874216470),(628,311992929939422362203222278210),(636,136354408882380),(639,13208440776058035019846),(650,76473450434700800018735264),(654,15436906723),(657,229256563490869),(658,14020088513049937092677),(666,129757741613220),(669,30225580658762184805892100),(681,154485410668594),(682,131404995559591),(685,140204444623077),(687,1031423831812808851),(691,14093884498193834369118),(696,96718677692073663508422681),(697,103374594950219900188172295),(698,9445746397716004733073),(699,32040297616812779986280454),(708,2271899778577775274351287710793772),(718,5192928284427612464240964314349716),(719,1135039063399170220),(720,1135037413527748780),(730,15053047628335000698926),(736,9445818463005751771311),(740,1080995317645164718),(741,1144046262788145326),(742,1144045712428351662),(756,111225787599528249327722544),(763,9482711930261711757448),(767,633902378470253114877558464674),(776,7121289985950399873177),(780,8449559153044570308740),(804,14905541226988472623148),(819,8377615646859404097766704512614444),(820,14905536733288342437946),(827,1144052860663316666),(833,119859452272786),(841,1153060608667254972),(843,169328817659957),(850,186930197864530),(855,1153061708313116862),(856,1121499673590669476),(882,1751936540138848260),(883,2150158270771006118218735340797956),(884,1769950938648330244),(885,1787965337157812228),(886,68725181481013),(887,1751958533056086060),(888,1823994134176776196),(889,13208422760010325221414),(890,1842008532686258180),(891,959366236768223379),(892,2213848007115335213078),(893,869299194305052817),(894,187475122028604),(895,3547445),(896,11364329324686472650805),(899,77380624486822979638263982),(902,3350797),(903,1769972931565568044),(904,4686035998008270110752),(907,3449113),(908,3514649),(909,3547417),(910,3219739),(913,3318043),(914,3350811),(916,3416349),(918,3514653),(919,3547421),(921,3219749),(922,3252517),(924,3350821),(926,3252519),(928,128452426897000134244352014),(929,14352044320389790793794),(930,1783483730447679532),(931,14499618272979467206722),(932,1148555359906676919),(933,1842030525603495980),(934,14794766178158820032578),(935,14942340130748496445506),(938,1878068121400131634),(940,29319919505397767626555414),(941,1121526064957112516),(942,11400574283493642354724),(944,1144031964371361887),(945,1121531010141839510),(947,3449143),(949,3547447),(950,614073574520278518479419252801),(956,945894393560867997995703713830),(962,3547457),(963,3252551),(964,4612172460518827065376),(965,262473514794756239832709087236),(968,3252585),(969,3318087),(970,6937193211099269804917620864696407),(971,968374537145360519),(972,80273342496875),(973,14610298737421724516418),(974,92368775725188),(975,1026900988382969956),(976,954843394345042004),(977,277330608654923736974124138512),(981,12581147889262586806310),(982,193529012559904),(984,1135007166018068534),(986,75566940623001156706558099),(988,38388006895679902000398401),(990,382851050450919446),(992,864771401797632064),(993,176473763946504),(994,7859209291242790887558),(995,1134987379439861884),(998,77380550699847784177467564),(1000,3514721),(1001,1143994578694602878),(1004,3416421),(1005,3449189),(1006,3481957),(1008,38388006967746293205008422),(1010,3449191),(1011,3481959),(1014,1080944183911415920),(1015,11806488233050628382752),(1016,2271904730338006202848682145497134),(1017,963850593599782998),(1018,9076883578784056795311),(1021,279807698323500495343442067494),(1022,3481969),(1023,819735405523927094),(1024,202866405654608),(1025,176473763946518),(1026,1035908187637710950),(1027,684627416702812184),(1028,1008886589873487968),(1029,1099010815599329485),(1030,810728206269186100),(1031,657604719426961424),(1032,1121499673590669445),(1034,1148553160883421371),(1035,76472859994752709825937568),(1040,176478126473248),(1041,1040435979809554582),(1049,7084373967159050666048),(1052,30830043577577798159613956),(1056,119989097627488584571437060),(1061,13245334269153927553118),(1067,548888),(1068,136354073264332),(1075,13208337187768711503919),(1080,567034875600269069930292519048),(1081,1040455772025577641),(1086,1544768760739938326),(1093,15976758415610691887133),(1098,127005875388591),(1100,1148557009375518910),(1102,815235655193903188),(1104,140204444229813),(1106,9408961006405741690977),(1107,869287647083937940),(1108,5192923329040936262423042153939113),(1109,1031430430090764457),(1111,1261023840260202504),(1113,9408924972110828724393),(1115,623996137740613857959581368468),(1117,9408965514402811355326),(1118,815244452427899013),(1119,140204712927415),(1120,633901773896676373164203933900),(1121,9445872508951535780027),(1123,9224493560170953719986),(1125,1031427681311695017),(1127,135802303979668),(1133,1148555906575147156),(1140,1711436586065338397),(1148,1031423831812767891),(1155,1878056575655624781),(1161,1491011),(1162,9408663734191759048854),(1169,115465033918169381509677135),(1175,8855473082259450224692),(1182,846849518089057877544720277510),(1187,1153061708514320560),(1188,2843685336057190174742786101391051613513498646),(1190,98964435640381),(1192,63777589254200074196631684),(1194,250089580634849888059726635013),(1196,38386863152510234679238678),(1197,1107991623487627414),(1198,76775645023141753464930473),(1199,9408979025203169960124),(1201,9408970012502665863330),(1203,136349240836228),(1205,9445881501854723227808),(1207,15680218908594258329636),(1213,76472380379407893694447762),(1222,14093884496544365289527),(1230,6752319076777224814644),(1237,1387144422915080221),(1243,307041168638452088749129302044),(1249,115457101710114251841454119),(1251,1387164214929825837),(1253,77380587377132908953485472),(1255,7748766888976957276835357435682910),(1262,12618036870511105556559),(1263,436895898602700832),(1264,1855536379099062297),(1265,136343804420149),(1266,1720444885033271358),(1267,1540282755446382614),(1268,1878069770868924493),(1269,1720444882952806462),(1270,13171484235866900856880),(1271,1265563178176659478),(1272,3383639),(1273,3383607),(1274,2547993),(1275,1265545583842967574),(1276,2287643992258695602198),(1277,3416445),(1278,9003096601389706944685),(1279,4612235516962065334304),(1280,37783433323428041827393568),(1281,130857387319462),(1282,1261055728110796825),(1283,14093884496544566927422),(1284,3210116313280386695193),(1285,13023973324872827199510),(1286,76473819180408546650243222),(1287,1540282755446104086),(1288,1396149973036736534),(1289,9445881522748330311893),(1290,22817726549),(1291,3383679),(1292,3137917),(1293,37783433377478385121165392),(1294,1387144422915194909),(1295,436896998315655200),(1296,16443154556),(1297,1157564209166024768),(1298,1157562001754161216),(1299,13208364209916567396422),(1300,12080283700),(1301,136902083248192),(1302,12885590080),(1303,1253460),(1304,136899398893592),(1305,10201235480),(1306,688152),(1307,16644251744),(1308,1253472),(1309,10201333784),(1310,786456),(1311,2892061),(1312,9408979022452780179644),(1313,136350247157824),(1314,2531613),(1315,1391645272354037772),(1316,16020111986982984108711948),(1317,1860053722890649650),(1318,1108020211259728038),(1319,2793793),(1320,1157565308677881920),(1321,1157562001888608320),(1322,79171347292193),(1323,9408979020803512697013),(1324,633902378359595188227398795426),(1325,3579091736499086557206),(1326,4686022494356415168544),(1327,38387453493361538668937248),(1328,3449141),(1329,1932097572764778528),(1330,29319919473864323226796064),(1331,240188780329896536974230421536),(1332,9445881521099733975233),(1333,141295700901952),(1334,2941271),(1335,10441334576763365851202),(1336,2548021),(1337,106115690905654),(1338,140200014823574),(1339,140200014921878),(1340,3416405),(1341,2892117),(1342,229251731570724),(1343,210565000568892),(1344,562996686222671901),(1345,572010484829167686),(1346,3579091736498885148704),(1347,1108012517094514854),(1348,2892097),(1349,19647332235247982129479712),(1350,968378385771675798),(1351,7084351447509968093238),(1352,1720444885033402462),(1353,3449173),(1354,25692699239116720486719500),(1355,187470289715236),(1356,115465033918161135642271766),(1357,869294245496037512),(1358,1720444885033402430),(1359,9445881522748867313852),(1360,140200014946454),(1361,9076838540037124972679),(1362,1265547233580154912),(1363,14093884498192558989367),(1364,3137857),(1365,9076622340864583655447),(1366,38387453479834795660148768),(1367,38387896273750158727315488),(1368,4686035991410395062301),(1369,38385793119740276106379296),(1370,9076667379610442629270),(1371,18135842811238431550816268),(1372,75867068865325044331724948),(1373,1062975418758766761),(1374,1253404),(1375,869296994543542434),(1376,12080848948),(1377,169328482099236),(1378,136905774579798),(1379,756688860037677108),(1380,314470926191642825358326612016),(1381,136905640345652),(1382,1116976830227316788),(1383,1153060608666992819),(1384,38385793097219529056239648),(1385,16980549716),(1386,1153027620096827559),(1387,9003042535651170205865),(1388,262470492037476332793191841836),(1389,9408979020804116955332),(1390,9408924976506190790818),(1391,16980549684),(1392,869295345141883030),(1393,1098995419684708499),(1394,9445818439365111021737),(1395,968383332164452484),(1396,1107986125593690175),(1397,1148522370866495638),(1398,226505905651744),(1399,855784545856987271),(1400,1148541612990840974),(1401,1153061708514443439),(1402,1107989974219931795),(1403,77078356138423477673042082),(1404,14093884491596093440062),(1405,1108020210789826710),(1406,1098981675453816980),(1407,105015844151461),(1408,3416373),(1409,71632692189851554327183396),(1410,2793781),(1411,3136315825087154921508),(1412,1253462),(1413,12581165904211053658148),(1414,9445818459157528420528),(1415,31435797993682746101760036),(1416,1071983718196240553),(1417,855784546259771542),(1418,1148522920622260386),(1419,139104933036225),(1420,4686036006804967432272),(1421,3579051200253008257049),(1422,3514709),(1423,140204713124084),(1424,1107991623487602838),(1425,1085473624411111560),(1426,11342733448),(1427,3383655),(1428,1720444883154198590),(1429,633902378470253124223407243412),(1430,1148518522240155798),(1431,1878047778421571637),(1432,1819512527466643500),(1433,9445872513900143747292),(1434,127005405552775),(1435,1153060608667254963),(1436,1720506457818644542),(1437,1085462629294833800),(1438,9445872508950126370985),(1439,9408924951217087725728),(1440,968374537145335958),(1441,9445818464102981640328),(1442,1085473624411127944),(1443,3121461),(1444,563017027187785757),(1445,3121509),(1446,9445881522749001547966),(1447,12618144956902162473030),(1448,423386199433560086),(1449,11437553318590417354790),(1450,1855518784765788192),(1451,9482747966750613733440),(1452,227056332455986),(1453,4612235510912603635741),(1454,1711436586065731685),(1455,636377351706831180215142916232),(1456,125909249728676),(1457,74357940935341590908985522),(1458,169330361204789),(1459,3449175),(1460,1148557008100139191),(1461,3137847),(1462,8276168942867201469388755357417534),(1463,1121496924677243028),(1464,1098981675319574661),(1465,76171329727819428086251716),(1466,9298240007366002417800),(1467,1139514621721690274),(1468,31240779577655527425639675988981227375052806209540),(1469,9076897086833086128283),(1470,194072191909948),(1471,4612235510913610252320),(1472,1153054003207970897),(1473,140200014946457),(1474,12618144956902162448454),(1475,9335151505515361181892),(1476,11806488200064608370720),(1477,76473634987712128386293907),(1478,1396149973036736550),(1479,4686022487209387999264),(1480,74357940741665912989597844),(1481,684615867199627288),(1482,75566866777478066511241399),(1483,9408965514403885097150),(1484,3514711),(1485,1400667318371532822),(1486,14020210111889344569368),(1487,20771479616327491572077834781940203566),(1488,25569173586),(1489,25569189973),(1490,15237573608719084118071),(1491,11437553318590417379366),(1492,74357940935341591244529842),(1493,140754200477877),(1494,208915733127228),(1495,187473242865696),(1496,140754200461543),(1497,9445602264932790042685),(1498,1585320401457127449),(1499,8855464076159572877366),(1500,1540282755446382662),(1501,4612235510914549776416),(1502,2398355985748044693536),(1503,68725181521973),(1504,1085498366040080493),(1505,188572754493472),(1506,1927609368179515493),(1507,1148555905367113890),(1508,9003038032051945513128),(1509,37783433354935644281241632),(1510,9224227824150620070042),(1511,28412966863738020437475350),(1512,1121500773102272665),(1513,869298644079460514),(1514,16711483476),(1515,136901412159542),(1516,139654687866964),(1517,1747442840008957956),(1518,7305658333200229924999),(1519,4685909891720340357152),(1520,680090278480314393),(1521,12987399648379010818080),(1522,140754200477925),(1523,37783433354946641343717405),(1524,563017030879060036),(1525,73752924623181822760534101),(1526,22818021461),(1527,1711554783766814780),(1528,169882935795772),(1529,1098981675453816996),(1530,74357940935336641831592114),(1531,1040433780048076967),(1532,636376444237482486235549663284),(1533,1720506462113882234),(1534,208923115102330),(1535,76171329511625752231428244),(1536,9445881522749001416894),(1537,864790095776948309),(1538,391859898973102102),(1539,1535763211088166944),(1540,563017030879060050),(1541,226507784814677),(1542,1720444882952626235),(1543,1031448573777313925),(1544,13134635782615975370820),(1545,1148522920622260288),(1546,176480005750844),(1547,1878069769795043388),(1548,3023201),(1549,34156139369260888378179616),(1550,9482747975546707083364),(1551,1157562001888608368),(1552,69217939963953687202766984),(1553,2531609),(1554,15385147566807795408932),(1555,1098977826827509908),(1556,1139536614974136484),(1557,105559626096665),(1558,1720444882952634419),(1559,2793753),(1560,1540278906014556182),(1561,27985092690),(1562,2810165),(1563,609124836972897019219817078946),(1564,869299192425062449),(1565,1585320401456832537),(1566,26297162157928486757777430),(1567,563017029335293981),(1568,9445881518350417797303),(1569,633902378211998707192077582498),(1570,1139543212245418148),(1571,4686035980413802307616),(1572,2398346971950310694934),(1573,1148553160883396798),(1574,391859902328913942),(1575,18858287186),(1576,11806479192864883712025),(1577,4612235505416387600413),(1578,1153054011731583152),(1579,13208364209916567248966),(1580,124825649627337670324174870),(1581,77378373754332164943773841),(1582,77380661164111952100982929),(1583,262468981064678267941168398340),(1584,77380587620358628872519861),(1585,14093884496544566927454),(1586,77380661434360918514974908),(1587,1121523316177813670),(1588,9408979020801700700329),(1589,1117010917370028164),(1590,14020394794663338688639),(1591,9445881521099733999806),(1592,3136315805293932101640),(1593,572025877857714236),(1594,58035006949893827085934615),(1595,382843353869525014),(1596,14020088513050473963580),(1597,1107994922022486151),(1598,74962403673992326500507782),(1599,1144046262788087982),(1600,314470321470415540720478142508),(1601,1148550411634647255),(1602,1031445275242807444),(1603,13208422760010325221446),(1604,37783433323421443952320572),(1605,32644834507279763442909252),(1606,9445818439364976591008),(1607,1107986125592977431),(1608,1153027620096721041),(1609,77380144655275140729553056),(1610,1108012517093335079),(1611,1148522920823586978),(1612,1148524020133937318),(1613,604171565363247490315808981016),(1614,9445872513900143747260),(1615,8855473099851636269140),(1616,62870636653088118829883528),(1617,9003042556540749947013),(1618,636364051456599911014700556424),(1619,9445881518900173889726),(1620,124807187701924),(1621,9445881510650816422063),(1622,124806717800596),(1623,9445881516150521987247),(1624,1148548762367180966),(1625,1153027618216861757),(1626,9445818439364506919072),(1627,77380661402821424854696098),(1628,7674638256168252801159),(1629,1153054011597529264),(1630,1135012671898640556),(1631,1031423832416747653),(1632,1108016912255041711),(1633,1107986125795221654),(1634,135252682399907),(1635,13208364209916567396390),(1636,1040435979809603759),(1637,1040435979809628310),(1638,9445881521098123124919),(1639,633901773896662832675353378978),(1640,1107986125593821247),(1641,347129224039355707969755696227229100417049),(1642,1148524020133961878),(1643,572025877991956540),(1644,609140252142192199291855085715),(1645,9445746381770133438626),(1646,116558434312327),(1647,1121500773102297223),(1648,314470019275912684102266372134),(1649,27985092676),(1650,1139516821281816738),(1651,563012080190726176),(1652,51682885672982),(1653,106115154362518),(1654,1135033556780195901),(1655,767600205018338591858888204310),(1656,1121500773102297238),(1657,7121298999747663904913),(1658,14647012062339038109700),(1659,869298093987987519),(1660,123314603042287727034376258),(1661,111225344864159682825683021),(1662,954871433099649170),(1663,1116998822943662096),(1664,572010485097414688),(1665,1396149973036507155),(1666,1108003718786638002),(1667,1117010918041362486),(1668,1585336894333083680),(1669,77078356138423477337497762),(1670,4685909895568832315424),(1671,61149173533008073363884276367995314280),(1672,8191210140627239051399),(1673,140204712845505),(1674,77380587633871627382005948),(1675,5172638446277990141194655717916862),(1676,981897982156210240),(1677,14094708658021262041135),(1678,9445872508951536042180),(1679,1585329197751574560),(1680,1148557009710989505),(1681,14020097521898996146236),(1682,107761266991175),(1683,25502392427),(1684,12987016794579310878752),(1685,208915598377019),(1686,208915598368797),(1687,136353871487108),(1688,1720444884831576111),(1689,102762605831897403118108676),(1690,1720444882952527919),(1691,5172623588276476207135381280620706),(1692,9408979023553701462238),(1693,1153061709319749815),(1694,1603340298196131876),(1695,1396146124343336982),(1696,208915598417979),(1697,13134568226422474448964),(1698,7261894951168312449307894763348000),(1699,1139516820879220884),(1700,9408979015306290380975),(1701,9445881489759759950000),(1702,210015244607582),(1703,1108016365720871127),(1704,140754200461495),(1705,115465402853049207104331808),(1706,1148557009375109293),(1707,108312969494662),(1708,15237560100670256332850),(1709,1026940575633997924),(1710,38386973864499874327928857),(1711,235847391846422),(1712,33852911673054519103692804),(1713,1720444884026376251),(1714,16644120592),(1715,8043748802220791185540),(1716,981902380337037398),(1717,1153027620096893104),(1718,9408947493957323702462),(1719,2398355985746635202582),(1720,10478115467770187718682),(1721,77078097884006443927306402),(1722,1153061708313116865),(1723,37783433336941040001228877),(1724,1153027619290603581),(1725,136355616866513),(1726,136349240860804),(1727,193520556695584),(1728,9334921796642577686697),(1729,4686035998008270094368),(1730,981897982156251301),(1731,1130538762374013094),(1732,1387164214124494853),(1733,633902378211998707191070949538),(1734,122408425186410819356295234),(1735,119688342092277903713206338),(1736,1099008066954502340),(1737,140202162446514),(1738,631422266524079377970911060130),(1739,1585320400316006417),(1740,1085473625552068770),(1741,134153036538019),(1742,3579091732647238639624),(1743,74357461301979076122427542),(1744,959366236432547868),(1745,1135037413527748773),(1746,1080983771162443888),(1747,19647332235249081641074710),(1748,604181237950603219490953248902),(1749,9335174030108285902912),(1750,208919893876844),(1751,4685909891720541642781),(1752,436900846606368800),(1753,423386199433338905),(1755,140202162446517),(1756,9445881522748665798861),(1757,12617964804666367746055),(1758,7221260807318735326679160785829892),(1759,1787957642321502212),(1760,633901773896676362166604251298),(1761,75262642858011976906588310),(1762,37782769240641937435402317),(1763,3456759802610970293228846808983953707041439748),(1764,7674638256168252850309),(1765,11806208974138261053457),(1766,9076653868811560542377),(1767,815248300919816325),(1768,186923755413509),(1769,13208945174268498165798),(1770,517288685845261421982539528231098438352934),(1771,14020088513050138124341),(1772,981902380739747991),(1773,37783433354953239218593817),(1774,1585320401457127453),(1775,631424986976139917556459077794),(1776,633902377990376543139486965910),(1777,3579091736498884837398),(1778,1540298698834763798),(1779,4612122919273859874848),(1780,37782510954692559136620573),(1781,9408979019154983493822),(1782,3468379745756368805910),(1783,81304430810679363213336642),(1784,15089778950056423038980),(1785,34156139369260887371415569),(1786,136905774923902),(1787,202866405539872),(1788,869287647956312200),(1789,4538335942979289874454),(1790,37782510954693659118010390),(1791,9003042540049216643220),(1792,74357424264358147099312296),(1793,6494042131851214127185),(1794,3579060210201847668765),(1795,1148554810687914225),(1796,1121526065091354820),(1797,1121523316177797229),(1798,959366237707739270),(1799,9187519006128649724039),(1800,139104933036273),(1801,1080995317645303982),(1802,9445818464103182475345),(1803,73753182891143742128226472),(1804,74355948493304303493226628),(1805,1121527164602982497),(1806,124826092322162295106363431),(1807,633902378470266619079974944941),(1808,2150158270771006118238528899162116),(1809,1148557009912316094),(1810,1279107510351167517),(1811,15237433991081509568534),(1812,13134590746619634556964),(1813,436899197472735254),(1814,14020966716623856967712),(1815,12617964804669589348377),(1816,9445818456959444811936),(1817,3579051193653321211926),(1818,1585320400517308441),(1819,1261061226339966998),(1820,103670074941846170930438166),(1821,1153054011597381808),(1822,12987079838376353341469),(1823,187470759501874),(1824,9445881516150320775343),(1825,345767763420894166528931127499050922016918),(1826,633902377990552182424973082774),(1827,140203236540623),(1828,633902378470199081027878854804),(1829,9445881521099398504670),(1830,130857387704535),(1831,1067452079008948356),(1832,108207346853236357722587203),(1833,1153061708313141438),(1834,1153061708514320574),(1835,9445881521099733975223),(1836,1787984030600568836),(1837,14020912673427993042980),(1838,77378373745318368619266201),(1839,226503422287922),(1840,4501446951832616607794),(1841,21542641732),(1842,1121499673456427156),(1843,58035191665068833410031680),(1844,9076798001593970114695),(1845,9335151512112632447140),(1846,140754200354997),(1847,9445818464105330450577),(1848,115457101809195093984813111),(1849,96768365985831),(1850,12987016787982039588881),(1851,1148554810352263394),(1852,15385134050509878386741),(1853,11806208975238779346969),(1854,761196308224704647),(1855,77380144857966262831538351),(1856,1099005318040944804),(1857,3136315825087490465842),(1858,11437553318590417379350),(1859,93696436884977388666396697),(1860,999887088542466111),(1861,11806353092076257116189),(1862,1040424433662099591),(1863,11806208975238309609501),(1864,1040432130579267720),(1865,1148557009375502556),(1866,1040432131183288470),(1867,169336803655733),(1868,1031424932129833108),(1869,68725181481011),(1870,9297726534876007923736),(1871,9224227824150620029075),(1872,1031424932129874068),(1873,9003042556544038502549),(1874,92919873962117),(1875,981897982156111924),(1876,12617996332616565071891),(1877,981901280825409620),(1878,824251651548455047),(1879,1144046262788145329),(1880,4868370109736605151514842136494226),(1881,1040435979809603750),(1882,1148548762367180998),(1883,2576128490155799620174094440783916),(1884,4686036004055785652256),(1885,104465886920839),(1886,14905446628856040955950),(1887,1040457421293019305),(1888,12885581888),(1889,4686036005155297280032),(1890,140754200223925),(1891,1148541614467588258),(1892,981897982155882520),(1893,15237433991081979469849),(1894,122105418783589787358388268),(1895,792726454291046533),(1896,1711436586065240093),(1897,1711437685778194461),(1898,720660063086346385),(1899,131957436235919),(1900,981897982156128310),(1901,572010484829167638),(1902,5192928280801462217218529659584674),(1903,761196308224721044),(1904,37783433305411992103944221),(1906,1540340480276619286),(1907,1148557009912447198),(1908,13577312602188096593959),(1909,115457101809203891151839319),(1910,9408879915220948369577),(1911,1711436586065338413),(1912,250089580634926464646756147217),(1913,6973648475517619445893),(1914,14093884498193632993367),(1915,1720444884026613847),(1916,2576128491667288936085707345477676),(1917,169328817692725),(1918,1148544910854865062),(1919,1022438075987951764),(1920,262463237744553761983627837444),(1921,139104932995255),(1922,9076870067982288863382),(1923,628946386445504106124769886382),(1924,1724914395572043808),(1925,38387564200851427920691238),(1926,2435051291319650533380),(1927,77077322904560024413290656),(1928,1153058410180100150),(1929,32038674285319895036256262),(1930,14093884489945752133694),(1931,4685909891720541618208),(1932,126034427859479015000227846),(1933,3579078225700204462112),(1934,14093884489946423287870),(1935,136905774579814),(1936,3468379745757912367129),(1937,1008926177124515936),(1938,1153060609002946765),(1939,25703391314),(1940,4686036005155297222741),(1941,262470492037476332790507159556),(1942,25703407701),(1943,77380144655278989489930264),(1944,9445872508951535943856),(1945,9445872508951536083120),(1946,96768366002309),(1947,14161494171),(1948,105565801316527),(1949,119687567288493311217205314),(1950,72846082535908822301819040),(1951,1031423832416788613),(1952,9408708777335999340706),(1953,8117526774614708363397),(1954,11437373172956055117849),(1955,77380661164108104280064160),(1956,106113677393948),(1958,40877594698942017875730094481036312640),(1959,1071983720276615337),(1960,262474119257666047147430658054),(1961,63476925073653995207123740383540322310),(1962,77380661164111952570761376),(1963,9003096601389706879145),(1964,1085493417432424612),(1965,63473212966837899439544735333379162156),(1966,14093884498193834369086),(1967,1107989974220185766),(1968,1085493417432424617),(1969,92919873732645),(1970,13134550210374361653293),(1971,831924723608170158330090889241),(1972,2251609936497372893390938420232236),(1973,1098981675319459987),(1974,9408663730893022838934),(1975,15089914069593136472110),(1976,11806353092076257017881),(1977,135802303979684),(1978,8707894634869595381927),(1979,18777597050402363529304283675741339692),(1980,980554900497293905711885549634),(1981,9408663730893022838937),(1982,76171182140338995083944072),(1983,119860593524904),(1984,77378373754334914192621728),(1985,9408978994411810865312),(1986,92367365873725),(1987,77078356138432821441503394),(1988,134152566628500),(1989,13134550211474074664996),(1990,788222854529351815),(1991,92919739514929),(1992,9003051565391419973801),(1993,140200014921751),(1994,1085469776657326242),(1995,9408978994411810865305),(1996,1031427681043259561),(1997,477901681430002254060400590996),(1998,105015642783906),(1999,11806713380046446755872),(2000,77380587633869975966884002),(2001,9408965480865357775002),(2002,9002857885317668905129),(2003,1932095923027591238),(2004,67707151633324070153257056),(2005,11363649248705133297709),(2006,11806425149670295044143),(2007,1040432130579153043),(2008,77380661380311127124451497),(2009,2028411816040262799992341643018246),(2010,869299743725289634),(2011,17614319690375003757757909580850020358),(2012,1040432131384615062),(2013,9372026980360896454806),(2014,7748766872050630639580804823834647),(2015,59848580340443732211957862),(2016,1040435979809603753),(2017,869294794445946934),(2018,104465886945415),(2021,76471531784143406464516246),(2022,8892371075658583130262),(2023,9335065917328345866402),(2024,8449478080004202184840),(2025,77380587521253595929714850),(2026,1008906931979452512),(2027,88256197008834245352005636),(2028,945882908765622169971961856047),(2029,111225861386506744799559727),(2030,824251651481321574),(2031,32038895686787773938122796),(2032,8412526042313049579686),(2033,9335137974922853712048),(2034,1315106070867517444),(2035,100616253898804),(2036,136351724003460),(2037,628947897750357090495676924070),(2038,114362497957957),(2039,190836492476329795249656894056499811574609531815444626),(2040,4847949035735394258738114620080180),(2041,5172482445580949881309593787973768),(2042,136901277679640),(2043,41543364945225380157578704401699225732),(2044,40711319497567015748513169849845186592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c593881d1ba9 0x11b467487a9163a 0x114c1738b7713ae 0x18544a44db59192) (w 0x36d47cc8b71135e 0x6740d581b31376 0x2cc06883570582 0x9ec229846901ae)) (q (w 0x334c53b89498ca2 0x1db44ec8b8310d6 0x55478b476d84f6 0x72c1e780d499a7) (w 0x9ec6138f9c9b6b 0x3fda6eac76d0c6e 0x2ae60d581b31572 0x62c6ea8cdf0582))) (q (q (w 0x9ec7508b6f0542 0x37563b686370c96 0x3b8e15e8ef31f39 0x35441e385f70399) (w 0x1f846ec888d07d6 0x120428e88850c5e 0x1fea779c8870c96 0x17cc28b888d0b4a)) (q (w 0x73429b85790476 0x17ce31b853505c2 0xb6c4468b3b063d 0x17cc4428ef30fc2) (w 0x114c2348ab1110e 0xb9c31b835d04f6 0x1f8625789a28be7 0x17cc3fdc8911b5e)))) (q (q (q (w 0x6740d581b316ee 0xbc01c8ee30582 0x34400588110316 0x11a46ea80b30222) (w 0x17ce3b6864b04f6 0x3c7c480ef01a1 0x18dc23485f30032 0x12cc79145f38eda)) (q (w 0xfbc1f183e91b5e 0x12ce06480c5003a 0x212466984af1105 0x1fee3fd84531562) (w 0x147405b8a0d0c5d 0x1ac47cc80d1030a 0x12cc3fd8b771022 0xc940b981b11722))) (q (q (w 0x3ee46788cc3058a 0x192c13d84690be6 0xb82259c76d0c6e 0x9ec28e862f0d12) (w 0x2f46da86370c96 0x2ddc57f87d31982 0xb0445b82d5162a 0x9ec61382a11d42)) (q (w 0x192c31b8b6f0316 0xa84750864b1572 0x2dbc0c5827b0c6e 0xb5457f81ca8be7) (w 0x17cc66f81b1009a 0x9ec7f38b6f0542 0x3fcc3e945f38c6e 0x2cc13d80c9021e))))) (q (q (q (q (w 0x3b8c068410f8536 0x2c52087c0b3021e 0x204435887d3030a 0x192c13d82c1021e) (w 0x12d4068410f8166 0xeb42fb468988d2 0x122c78881cd0dc2 0x11b43d489f1095e)) (q (w 0x7f46f845f788a6 0x347c289868519f2 0x1cbc3e5881d0262 0x3c6c3d98a79163a) (w 0x26644dc814708da 0x114c4ab8863110e 0x2c9c28b8dd28ff7 0x135c3d48fef102a))) (q (q (w 0x33a24abc46d116f 0x2543fd846d116e 0x80413581eb178e 0x12bc78881cd0d7a) (w 0xd74229848108d2 0x2f1c4ab409585ce 0x1af41008de303d6 0x12bc78881cd1346)) (q (w 0x3a7444889bd028e 0xbc01c85f7012a 0x2ddc344801f0192 0x9ec15484530536) (w 0x2cc06b86370c96 0xaf40d981ab033a 0x12cc1ae85f3021e 0x25623484810eda)))) (q (q (q (w 0x254087c8110d11 0x1db425985f30166 0x3c4068409586ba 0x342078c0b30016) (w 0x25400786898222 0x11a42f980b301e2 0x256259876d06ba 0x17ce1508b7717fd)) (q (w 0x1c842a6821903ad 0x1a046a084bf0c0a 0x2c9c40e8369025a 0x1ea458e87850e5e) (w 0x26fc0a3846d0f66 0x114c437889313b6 0x73210cc1ed064a 0x8623fdc53507a6))) (q (q (w 0x22de05680c506ae 0x3a6c3d4865b1ab1 0x11b429c862f1ab6 0xfa41c488050f8e) (w 0x25441c783ef07c6 0xb140d8817308a6 0x86406d85f692a3 0xe41ab835d10de)) (q (w 0x22dc4a880c9005e 0xb545bb81eb041e 0x3ee415482e70536 0xb140b985f3033a) (w 0x18dc678864b1986 0x1f4a10cc27b06ba 0x14747b681eb19b2 0x20443588f99030a)))))) (q (q (q (q (q (w 0x5cc0d885f30432 0x3ee46788cc3058a 0x192c31b84b3012a 0x25613d835d0eda) (w 0x276210cc27b1f35 0x1a040d5865d1932 0x232413d82e717a6 0xb9405c82188967)) (q (w 0x6ac0d881eb12ce 0x6140c58fb50582 0x2bf414e88cf0c2a 0x11b458e881d0966) (w 0x232413d8d4713ae 0x27445ae89ae8173 0x290c2598f3d1f32 0x2c7426f881d1342))) (q (q (w 0x275c32e846d19d2 0x3244a4897b13b2 0x35c05980f112ce 0x250405c88c908d2) (w 0x3ed4589421988a6 0x256a259c31317a6 0x2d44b345f78c26 0xafc0f581b105ca)) (q (w 0x2ad47da861d1626 0x17dc5b88bf3030a 0x250405c82190966 0x2e613d84531192) (w 0xa84613818b1e99 0x18dc325827b16de 0xeb46158be28433 0x1f2c257848b126a)))) (q (q (q (w 0x11b43d48a7913e2 0x2154068802f0072 0x11a410c8e670166 0x86606b80b908a6) (w 0x309c5e98fb51b99 0x18dc325827b1cca 0x17de13d8c368967 0x86425980b3021e)) (q (w 0x3e22087c0b90c96 0x43c00c800f0d12 0x43e05c863708d2 0x2074340865d151d) (w 0x2ddc4a1846d163a 0x7aa10cc45305ce 0x61428e80b717ea 0x20443588f990f82))) (q (q (w 0x18dc15485f30432 0x5cc6618cf11f72 0x2e432582c50362 0x614358421984f6) (w 0x5cc10c85f7156a 0x2e4325810f058a 0x23fa04ac27b012a 0x61c75240b9895e)) (q (w 0x122c6928512821f 0x31fa10cc9f10f96 0x280c43982351f9a 0x192c162862b057e) (w 0x17ce087880c8967 0x1a26302851717d5 0x395a3b6cdaf0171 0x23fc7fc88b789ae))))) (q (q (q (q (w 0x2b0442884af028e 0x1a142bd89090d7a 0x25342368b1d103a 0x18543198acb1202) (w 0x1db4487864b08a6 0xda24a4c90b10ee 0x2b642ee860510ce 0x3504340868503fa)) (q (w 0x4c44ee85131a3e 0x27c459387cb103a 0x29e458e87850e5e 0x11b44a687b30f52) (w 0x51c48689091e36 0x214447f86b50d7a 0x240c25a84af1aa2 0x1db448788f708a6))) (q (q (w 0x2544a4890b10ee 0xb047e28ff08bbb 0x24041ab8a751c36 0x2c7440e86850af6) (w 0x23fc486894d08da 0x354425789090d6a 0x25242ee816f0366 0x114c43b876d121e)) (q (w 0x254485864b1136 0x285c40e83088bbb 0xc2623687a9163a 0x24343b6c6cd1aa1) (w 0xde45fd85fa9293 0x1a0448482e704ca 0x20742bc8bf90af6 0x1ea458e8c09142e)))) (q (q (q (w 0x2b2c480846d0cba 0x35424a6c8f50c66 0x1b5c6a849518db2 0x23fc77a892f12af) (w 0x11b43d48a1712a2 0x24be485894908a6 0x35c36c8edb11fd 0x24bc0d984b31aa2)) (q (w 0x242c2298699129a 0x33a2497c8f51136 0x2bac4a4c4d701ae 0xd1430a861b1176) (w 0x24bc48786c11aa2 0x25448585dd11ea 0x35f405982be812b 0x22f40e281c90452))) (q (q (w 0x17760d5818d1d42 0xf5a497cc1d05c1 0x167c1f08447078e 0x3dd45bb820104d6) (w 0xe40d581b3039a 0x34400788bd00de 0x307c08885cf01e2 0x6347cc82e10166)) (q (w 0x1fea078c92f1d42 0x2ddc18f8201041e 0x24bc0c68f9905aa 0x33c466182c502e6) (w 0x3c6325827b01e2 0x26bc7cc85dd16ed 0x30a2088c8c913ae 0x1d413345dd8312))))))) (q (q (q (q (q (q (w 0x24be558888e84cf 0x253607480ed12cd 0x3022497c453125d 0x3cf44e889518af6) (w 0x24bc4a08a4312b7 0x114c06b8edb1342 0x15624bdc65d1192 0x5844ad45bb8b76)) (q (w 0x99467b495b9192 0x1644e889e518da 0xeb42bd8a17103a 0x30244b387a9163a) (w 0x314064846d1506 0x21ac0ad80771dbe 0x268426f8edb01c2 0x25ec497894112b6))) (q (q (w 0x25449384530cba 0x103c2e28d8692b7 0x28124bdc1af0c9a 0x114c23789b9985e) (w 0x93c0d681ca951f 0x2ae62838a3c956b 0x26e25f1c1470f79 0x21ac4dcc46d028e)) (q (w 0x12c45fac88f08a6 0x25045218f0e97f3 0x2324493850717f2 0x2fe64ad89d9012a) (w 0x122c23583ad1fd9 0x206421889f11526 0xbfc34287891026 0x36f25fdc14f08a6)))) (q (q (q (w 0x1e8c34089550c0a 0x2c7428987dd103a 0x338c23587cb0f5e 0xda25ffc2ff029e) (w 0x2b641958c2f847a 0x1f543e48785174a 0x10c422785131086 0x153c0d08ad8986f)) (q (w 0x1eec4fd87e71a5a 0x26ec1d6848b0f6e 0x148461b8d9507ae 0x3cec39a8bff0722) (w 0x15ec2c3858513a2 0x135c26e8bfb0af2 0x23242298de31c56 0x268403b82ff029e))) (q (q (w 0x256c4ec888f17f2 0x2544938bf51226 0x1bac1cb8bfe8f77 0x161c2c28f3b0e6a) (w 0x1f9e26e84d908a6 0x1f9c5d0cba10d09 0x173c6d882ff08a6 0x2fe44d0814f08a6)) (q (w 0x3940718913111e 0x1eee04a89270f76 0x2e823f3c1591da9 0x114c3dd89d10af6) (w 0x2223ddc88f05fe 0x28405484471b9e 0xddc5e98313011a 0x5344218d6504c6))))) (q (q (q (q (w 0xd2c44788c90286 0x99476e86ae8113 0x2345e940a18d8a 0x210c13183770152) (w 0x2e8646484310876 0x2e843c48c391835 0x15ec25b815b00ee 0x378c26b80a113a2)) (q (w 0x114c24084690112 0x2861a589a11192 0x1f2c5d080890a25 0x11b44b38a7900ca) (w 0x3b7c4e880c50192 0x384435815b167e 0x114c1a580a101ae 0x1eec4a089a11192))) (q (q (w 0x249c4ad89d917f2 0x12c44354089812a 0x145627985148143 0x1eee14e818b1299) (w 0x11dc4b3495b80e2 0x46406280c90536 0x2fe65f1888e88ef 0x21ac0708bfb90d6)) (q (w 0x249c2298a3717ff 0x29e40328218986f 0x102423689670f52 0x2bdc59580c50192) (w 0x276426b88c90d6e 0x8662298de309be 0x1e1456c832706d1 0x306c3ea857f0afa)))) (q (q (q (w 0x102621d82470a26 0x93409f8dcf1299 0xd642048843011a 0x23241738b770426) (w 0x2a2595c07713a2 0xd4421881eb04b2 0x1f2c09f851306b2 0x259c4a68a790116)) (q (w 0x256c06280c908da 0x1a542bc8df31086 0x1dc33588c91656 0x84c204495b93a2) (w 0x15e434a82e716ee 0x256c0ac88431be6 0x256e4e8866b1192 0x84c0ac84091085))) (q (q (w 0x23241738b771656 0x1eec76f440993a2 0x210c04580348f77 0x1f2c28984310876) (w 0x324236896714f2 0xd622987bb018a 0x564421843b13bd 0x256c204803513bf)) (q (w 0x276410c89d100ee 0x135c26f84d909ba 0x53c28f84531bc6 0x1944b34219911e) (w 0x3b7c23b80c50192 0x1f2c4838b6c8813 0x38f426f8f2d17be 0x241e0a78453065a)))))) (q (q (q (q (q (w 0x251c595c4fb10b1 0x276435b8af70bfe 0x210c4aa86f5120e 0x2ddc127840902b2) (w 0x53c464845305ce 0x13ec3574907911e 0x241c1ac85bf09a6 0x1adc46485ff16ee)) (q (w 0x141c4478daf13b2 0x1464585490788d2 0x3dcc4dd817908da 0x15e427d8a591c96) (w 0x241c52b8a9f09a6 0x114c35b8d550bfe 0x276433580d71192 0x86407180e51b5e))) (q (q (w 0x241e2348507111e 0x4fc09b84fb024d 0x3b7c23b80c50456 0xc9c533413786b2) (w 0x1bc43758b311e76 0x37cc4aa857f0afa 0x564421843b048e 0x2ddc1888213026e)) (q (w 0x53c03b88c905ce 0x256a09bc453111e 0x1f2c28784d709ba 0xd42368f1b14f2) (w 0x223c0a789d100ee 0x274409b89df08a6 0x3946d789d9120e 0x53c10c80d701c6)))) (q (q (q (w 0x279a01ac453111e 0x2fea09bc4df1c72 0xd45ff421988a6 0x249c4898453186e) (w 0x205a01ac9d71442 0x250446489a11486 0x137c0a18de28457 0x31a436889d90442)) (q (w 0x276223bc31508a6 0x45667484df022a 0x29ac3358c6114d1 0x33a426b84df13b2) (w 0x250418a851f08ee 0x32e223bc9d70456 0x10c45d0884306e2 0x1f2c287850b029a))) (q (q (w 0x259c4e88a7900ca 0x32436884df08da 0x397444789d9018a 0x21ac0ad8f830f76) (w 0xc54115847701c2 0x2244eb80351282 0x254464892708a6 0x8cc11681c2806b)) (q (w 0xd644b386b300da 0x29e450a40899cfa 0x14ca1b8c7650457 0x32b413e831f041e) (w 0x19e40c686410546 0x46403689668f77 0x1eec14e48179cfa 0xcac7cf47bb831a))))) (q (q (q (q (w 0x10040fe8ad9039a 0x20740988d2d0d0a 0x2c7403287850e5e 0x32423689670f66) (w 0x38ac6f184dd0f76 0x157c44782ff029e 0x2fd4229835d031a 0x241e1c88c168f77)) (q (w 0x100425f84dd14dd 0x4b46ee86810d0a 0x1cbc3e5881d0262 0x3c6c3d98a79163a) (w 0x223c17f814f08da 0x114c61b87bb01c6 0x26bc04a89271226 0x2e8452d47bb806a))) (q (q (w 0x27444a684d700da 0x56c59f8edf0112 0x189c1a489a11192 0x25340648cbf0c46) (w 0xd2c1bb8bd30812 0x268476d89d902b6 0x2afc0c6855f0962 0x33f2044c8c91156)) (q (w 0x32a414f853904fe 0x1a042bc82e7053a 0x102632084691812 0x256e638805b1fa1) (w 0x19744ec8f0f0286 0x11b458e881d0812 0x26bc0c688c908a6 0x5244ad49df90d6)))) (q (q (q (w 0x21ac4ef89a1111e 0x26bc46484530112 0x2263dd8941006a 0x3244b380651fa1) (w 0x21ac0ad855f102e 0x250404480d701c2 0x25446489270f76 0x2cca044c035135e)) (q (w 0x169464347bb8d9e 0x3b3c11781ea902f 0x9fc34780d10b32 0xa7414f83790c4e) (w 0xc5445586d3157e 0x11a425882191282 0x26bc0c686411192 0x1a2c299495b93ae))) (q (q (w 0x190414e8cad1c92 0x16640f549df831a 0x1645bb8abb1196 0x1944f8848b075a) (w 0x11b44b3894d0f52 0x157c46484530192 0x137c4ef89d894af 0x25040a78de309ae)) (q (w 0x114c4478a57022a 0x137c69089d8822b 0xc547b98ce909ae 0x268408a82191282) (w 0x275c4d7818d12b6 0x14e453c86a4822b 0x37cc28985790f96 0x39ac42189d10876)))))))) (q (q (q (q (q (q (q (w 0x53c3208cad00e2 0x7aa038c18d111e 0x145c46582199852 0x6740d6854f16ee) (w 0x143c4dd84850392 0x19459387cb1d1a 0x11b44b387a914f2 0x114c0a780710192)) (q (w 0x12c44d0855f1192 0x1960c6888f01ae 0x2afc6548c290c21 0x1944a083151156) (w 0x275c08a80e110d6 0xd44d7818d0112 0xd604a88c9124e 0x2ddc4658ca90431))) (q (q (w 0x1960e481cd044e 0x35ba038c18d00ee 0x3e32044c147065a 0xe41c481eb1afa) (w 0xa7c29b8c2904fe 0x2324465829d1952 0x30445ae4115831a 0x14e63758f3a8433)) (q (w 0x1922afc4b50069 0x2c2032c18d164a 0x5e473940b1823e 0x1a962578034823f) (w 0x20941f6839719c5 0x137c3dc8aa7083a 0x292c15689e49157 0x21a45ae8813142e)))) (q (q (q (w 0x145c45588550dae 0x114c4318bb10376 0x38c32e84df0c6e 0xab679485a301ca) (w 0x2a6a455cf27154d 0x9943e6860107aa 0x21a445588550dae 0x3ca42d182ad0b4a)) (q (w 0x244c2298edb09be 0x218404a8853006a 0x1a942af885f10da 0x22ae0338e8c855b) (w 0x11b458e881d1739 0x15ec450885508a6 0x18dc3228e0710d2 0xd443682ad10de))) (q (q (w 0x2122156c55f10c2 0x50c68648cb9b5e 0x31847978221064a 0x215418a86cd1756) (w 0x2eaa4adc4df1196 0x21bc4efc6450d6a 0x157c42f82ad12b6 0x3022156c6a5006a)) (q (w 0x256e32e8453176e 0x114c52bc1551b61 0x292a533c4df14b7 0x161c761822304f2) (w 0x5246ae87a901b6 0xc242368ce91812 0x1b5c5d8891f0a32 0x137c4ad8a671222))))) (q (q (q (q (w 0x24a448e891b0cba 0x7aa13cc63708a6 0xa8414e827d030a 0x256e55888828613) (w 0x38409b8a6988a6 0x29be07081371346 0x285c5d28eb71eb5 0x139427185870b0a)) (q (w 0x11b46748c090f52 0x1b5c5d889990a32 0x267a553c65d08a6 0x24d432e8aa712a2) (w 0x18dc22989a3132e 0x38476d8a6f01c2 0xd404a891304f2 0x220a13cc2ad0d4a))) (q (q (w 0x228449a8a6f97c6 0x114c48d89a501c2 0x3cec17e8dbe954f 0x143c68f8685072e) (w 0x1f2c40e8c8b0a56 0x29e458e86050fba 0x5542368c090f5e 0x1b044928bb71222)) (q (w 0x2474788892b0d7a 0x18dc48984531252 0x1a941568279154e 0x42a55dc095006a) (w 0xebc3ac45738ae6 0x2cfe26e84331617 0x114c5cec1550f79 0x1a9413c8aa71743)))) (q (q (q (w 0x2aec0708095006a 0x1b044df4bff855a 0x10dc7a84c119272 0x31c428989d5008a) (w 0x224c5d581490dae 0x11b453c87cb1e3e 0x8c7eb4c17928a 0xe4439a8b0f1916)) (q (w 0x10c46e283d70f36 0x524638851300b6 0x26cc60b85191126 0x38467484d909ba) (w 0x38bc1d68a790f96 0x2ffc23687a913e2 0xd413c86a5154e 0x2aec15680951226))) (q (q (w 0xe5c7104c1788a6 0x3d94294852b0726 0x15ec5ae86850c0a 0x22847038937127e) (w 0x1f7440e8c170c8a 0x137426c87af163a 0x18dc2298ce908da 0x2a9c55d8bff01c2)) (q (w 0xd415682790d4a 0x276a553c0951226 0x2ffc55389431142 0x4da13cc03504f2) (w 0x51c4414aa781c2 0x246c0708a6e9577 0x36bc43c4bff88a6 0x2ffc26f81551e42)))))) (q (q (q (q (q (w 0x26940708b9c982f 0x277c2298c171256 0x1a3c0bc8b02982f 0x266430e8f730a32) (w 0x24d45d88659062a 0x2c0e31b89971446 0xde40a183251e2d 0x196463082650442)) (q (w 0x18dc48883150d9a 0xde261bc4df1b66 0x3dcc1328185068e 0x29ac18a865918c2) (w 0x2c0c61b88d1128a 0x9e433c89df182e 0x25422986a5055a 0x279213cc0350c6e))) (q (q (w 0x114c19684df1e4e 0x1a961e98b5e855b 0x2c0e31b851b1f22 0x305e2d481a10a99) (w 0x21b25cfc581173d 0x197c5cf4b939726 0x2e4c4ee86850d02 0x20745818863182e)) (q (w 0x2c744f88b27174a 0x21a4344846d0f52 0x21bc322855b1756 0x214c436885f055a) (w 0x63431b891308a6 0x17442a64b93895e 0x724173819d0d0a 0x10ec41b80751842)))) (q (q (q (w 0x20745818513123e 0x2c744928b270f96 0x11b42ad87a914f2 0x299c4958f110d12) (w 0x554229889f1252 0x18dc0c684af17fe 0x308607087bc94cf 0x2e4c5ff815514ce)) (q (w 0x1022533c4af08a6 0x21bc58e865d103a 0x21b442a88a108da 0x5146384409831a) (w 0x16c03a883f1106 0x22d449a80e11fa2 0x143a5c9c4531236 0x20dc26f87cb02a6))) (q (q (w 0x11b403a892b14f2 0x227c4888fd11142 0x2ffe2578b9308a6 0x211a61bc0e11db5) (w 0x16c03a8c7102a6 0x30e646889451fa2 0xb9c65486a50a6d 0x207460b8b9f0d0a)) (q (w 0x137426c8b27174a 0x11b467487a9163a 0x250c58186891272 0x156c4508bab127e) (w 0x38461b8c390c8a 0x299c2048b9317fe 0x2544898453095e 0x63401a855f0c6e))))) (q (q (q (q (w 0x36bc42f440984f2 0x326c18a884910aa 0x24d2344c18d10de 0xb9c18a88830112) (w 0x2024070827f053e 0x2260c6891b134a 0x3e246ff88f90711 0x38409b88928d4b)) (q (w 0x1ec1cd48f990f2 0x29e4098847300fe 0x1f543e580df0e5e 0x20dc26f8e3d1bc6) (w 0x55448984531256 0x35bc26b8e8880ff 0xb9c03f80e11bc6 0x9fc05a80b3053e))) (q (q (w 0x23e40688165015a 0x114c234835d02aa 0x2b618a8f6a80ff 0x20c20b2c9110ffe) (w 0x1f4a47cc14902a6 0x378c26f8945015a 0x1fc0b280e111f2 0x12bc34480890d4a)) (q (w 0x277c033806f00ea 0x147c0c6840900ca 0x18dc04a845304f2 0x2f1201ac55f006a) (w 0x11ac6458b1d0c0a 0xd4560407f8af6 0xd4257890a8113 0x5961a588ba815b)))) (q (q (q (w 0x27c44f3827989ae 0x196430a846d0f52 0x102622986450d82 0x243c2048b9d11e9) (w 0x38405688ff1db6 0x242c229808910a2 0xd604a803511e6 0x242a044c631163d)) (q (w 0x207433e40959fea 0x11ac6458b1d0c0a 0x11ba056c5850726 0x2162204c109004a) (w 0x8fc1b5446b8b7a 0x1a263358c6e8abf 0x14d2352cd8b196d 0x216247cc58d073a))) (q (q (w 0x2caa533c4eb09e2 0x8bc3574b1f8a06 0x2ddc7ca85bf0396 0x4ea2cec59d0622) (w 0x16408b8ccf06a2 0x259c26983ad098a 0x31457b848b129a 0x1ea42ce89f10192)) (q (w 0x11a4674846d09ae 0x23242ff850708a6 0x1664e880770cd6 0x1ef2595c3511f29) (w 0x19147034b93828a 0x88408b88ce974b 0x45e7088dab062a 0x366c110c593068d))))))) (q (q (q (q (q (q (w 0x187418a83790d1e 0x18dc7088dab04ca 0xdec2cc8346919f 0x5847e98bc58d1e) (w 0x30e60bf8b0697ff 0x5fc001832f1fb1 0x1ecc37f8297138e 0x11bc597877d104a)) (q (w 0x197461f888e98db 0x2efc01a4c6f93b2 0x326e11f8fda990f 0x29c634b8a711e89) (w 0x6cc43988951fd5 0x32fe2d180d49973 0x1ea2669c1b30965 0xa2e2378b0f0516))) (q (q (w 0x2cea587c3711e89 0x2cee7b0818907a6 0x33660c783a50a69 0x33f601a8bbf13ad) (w 0x60a507ca0f0521 0x2c7450a47378e6e 0x349634b8d218ebe 0x4226a3ca81111d)) (q (w 0xac0118b2f0e2a 0x361e7ce8dc29ab3 0x3c4a6c5c4af19f9 0x187c29b4d95865e) (w 0x3a43e94dab8c26 0x2a044464db581da 0x1eaa6dec92504de 0x12d467e47ab833a)))) (q (q (q (w 0xafc3538a029b7f 0x3de26e6c1b31d2a 0x31ec1c54dcf99f2 0x11b45828a1c9ba7) (w 0x22446f9c26f1bab 0x114c5f04dff9252 0x36fc43681551c43 0x38f66c58c871346)) (q (w 0x276c724c4df1b61 0x399e0aa84531ccb 0x321c4d18dbf10da 0x12142a74e739b16) (w 0x1f2c53a850f033a 0x11b43d48a79164e 0x37344de85190f7a 0x26c42298e3d1ce6))) (q (q (w 0x268c6df886d02aa 0x2b6271ecd8b190e 0xc9c1958b01138e 0x3a2661089289ce7) (w 0x21b40aa84531c7a 0x362c64389a31b7e 0x1b8459d8d869c7b 0x1eac2374b3b86ba)) (q (w 0x18ac28b8391058a 0xa423d5c5330a6a 0x89c0df4e8d9a42 0x3a860e681c91d3b) (w 0x1f1a767c19d0569 0x2cea76ec0f301f2 0xe943e34b3b919a 0x3f1431582830a6e))))) (q (q (q (q (w 0x3db40c4835714ee 0x5547108b3b119a 0x38f43198dbf10da 0x362c64389a319fa) (w 0x321c22980351bfe 0x25043638c6e9677 0x2542637cb3b006a 0x30fc43d4cfd88a6)) (q (w 0x1b6435f89450cba 0x1b6659d803518de 0x220a637cbe71105 0x1b044d2865d187e) (w 0xd436c89a1126a 0xc1463946d99676 0x31ce32e8cfc987f 0x275a61fcc3f1105))) (q (q (w 0x1b6659d86d9144a 0x223a67bc2e719ed 0x362e4eb8cfd860a 0xad46dfc21b066d) (w 0x362c3764dff9e8a 0x1bd46e74d8b93ae 0x2d741cb865f0dd6 0x373e229807f015a)) (q (w 0xcda6c5cd8b0069 0xad428483031dd2 0x9bc7a28a050d2e 0x388625a8854866f) (w 0x168c218825b0bf9 0x244477a850b1b0e 0x35c0708a170f96 0x33a43d48a790af2)))) (q (q (q (w 0x137c710846d1812 0x114c37089450cba 0x250c4518d8b0a0e 0x362a71ec6d91676) (w 0x3b8e59d8edf9c42 0x1acc10984270b91 0xc0c1eb8d0f0e96 0xe441ef865b0cc2)) (q (w 0x1fc0568b5d0d0a 0x3df203fc06f0af6 0x1fc49b8cd9074a 0x3cc1ab87c100de) (w 0x24fc322892d01f2 0x1ebc3fe8d8b0d7a 0x250c2368b1d103a 0x2b601a84531676))) (q (q (w 0x2b419bc3371221 0x135c26e84d9075a 0x1a6406b89e70916 0x362c71e86bd127e) (w 0x1ecc37f871b0ed6 0x1ebc3fe87a913e2 0x250c01a845308da 0x2b659d8ee30db2)) (q (w 0x1bc03f816b126d 0x122c26b84d9075a 0x24fc322892d13ce 0x20743d787fd0d7a) (w 0x27743158763163a 0x27c434c8dcd1822 0xa0c3e081870f52 0x11b41ab8fc514ee)))))) (q (q (q (q (q (w 0x1b644a1803508a6 0x362c59d88a31eda 0x5aa03fc0ad1c7a 0x373c49b853707a6) (w 0x61c03f80db01be 0x3f1431582830f82 0x3db41ab8a770ec6 0x1af449f88a3125a)) (q (w 0x2c7440e8d8b1c7a 0x114c2368a790f96 0x2cec77186d91286 0xcdc4f3407f815a) (w 0x1ff403f891101c2 0x1dac38d86ff13e2 0x11b43d987a90f5e 0x1a6435e893f1dc6))) (q (q (w 0xd422989431c7a 0x1fe6c586d91676 0x275432e8c531119 0xd436b86c1015b) (w 0x3bc76d886e82d7 0x12d4437433781ae 0x1d8e36084df084f 0x197477a85d11811)) (q (w 0x12d46c54d0f88a6 0x38f67938c629b9f 0x21bc669865d10c6 0xcdc3b18dcf109a) (w 0x1fc360845302d6 0x142a0b5c6d91b16 0x29e450b87cb1a1e 0xcde229846d0f52)))) (q (q (q (w 0xcda3b1c3911c15 0x373c437833789be 0x1b6401a816b1b7a 0x362c03f86d70d82) (w 0x343e25a886c82d7 0x22320b5cd8b02d6 0x144a6e7c9d51da6 0x14d2705c1530876)) (q (w 0x5e43fd4ee387a6 0x15ec30489b3052a 0xb9c34286810af2 0x1fee1548a7306ee) (w 0x24ac7a28cf70d2d 0x211c131815d0ff6 0x207405683371c16 0x2c743b586ff0f96))) (q (q (w 0x114c23687b314f2 0x11b40a48bae815b 0x137c67bc8910ff7 0x5ac056845314d6) (w 0x362c03f86c10dae 0x1fe01a8b3b0db2 0x37820b5ca3710d5 0x39c236ccf6d03b2)) (q (w 0x223a51bcbad1432 0x37864938b3b9be6 0xb2249ec93d0a15 0x6cc4ae835386a6) (w 0xc6e0ad831a9ce3 0x29ee2368a7b0a15 0x223c21d814d143d 0x3852779c2631086))))) (q (q (q (q (w 0x3bd433e850b0b46 0x180a70ac65d09be 0x90c77c4f0f888a 0x31246f68329065e) (w 0x12bc6c542439ade 0x3cbe3198d509e2f 0x6744f38a6d198d 0xb0406b84d70b46)) (q (w 0xd5c53b86ad0d56 0x218279ec61b0c2a 0xd3c57f4f4b896a 0x30245c0850a869f) (w 0x114c32e84df1dea 0x3d6e79e89449e9b 0x19747a68b5d127d 0x24dc3258d511eb6))) (q (q (w 0x1f2c3d48a171e5e 0x11b458e881d14f2 0x25127a6c453126a 0x3bd474881cb069e) (w 0x21cc16085a3079e 0x2ec430b861b0376 0x285c7a689390366 0x321c49a846d0f52)) (q (w 0x362c03f84530c96 0x12d442f4f4d9e2e 0x3dae3198bb09eb7 0x36fa76fcc871dbd) (w 0x3d147bac2b50606 0x137c3b58f79879a 0x11b467487b3163a 0x24d41378edf01c2)))) (q (q (q (w 0x114c7a68c871222 0x362a643cf17006a 0x3d366438edf9a1e 0x399a724c4531c91) (w 0x3d3478b89a31e7a 0x1fc6a8864b1286 0x72a733cd8b190e 0xb041e78e91069a)) (q (w 0x399c4de81b310e6 0x192c6a886170c36 0xd366c58c8700fe 0xe4c20d84d91ce5) (w 0x282479089f90e2a 0x24a40708a05151e 0x55401a8969069a 0x321c4d189431e9a))) (q (q (w 0x3cbc744434d9e2e 0x3d340aa834d1362 0x3c5c64389a31286 0xd366c5807f08a6) (w 0x25a648f816f1255 0x1bf239ec73d1e75 0x212437ec46d060a 0x5bc547c8690af6)) (q (w 0x6ec2d18f2910de 0x12d44318bb10c2e 0xf545a14c8788a6 0xb0a3e6c6010f9a) (w 0x25261a28ccd1292 0x2c9c14a811f198d 0xc143d987a90dfe 0x214c137884908da))))))))) (q (q (q (q (q (q (q (q (w 0x381c30a861b1292 0x168c794886f0c8a 0x147c22982650f9a 0xd451e84b5190e) (w 0x47e6c5807f069a 0x333462081ab1c25 0x321e30d86151932 0x114c25a811f151d)) (q (w 0x71208fcd8b006a 0x1a5a547c17102e6 0x9bc0708f451eea 0x381e3d986ff0ed6) (w 0x6cc43983cf0395 0x3a0c2908e609c27 0x9bc441830517ce 0x269432e8e131236))) (q (q (w 0x114c5d8816f0c2e 0x31ba290c4af04ca 0x173422086030af2 0x99422986990cba) (w 0x2f9c4a489a497cf 0x354430a861b1982 0x9943e685210c96 0xe025f3c4af0a3e)) (q (w 0x1c4c1738a050286 0x9bc2298a4b1cc2 0x3986703846c98df 0x2f9c48d8c6f0cba) (w 0x12bc29089990a32 0xd7403f845304ca 0xd408f8d8b069a 0x2f9e2298c3e8a43)))) (q (q (q (w 0x269461fceed190d 0x2f9e6a8861b17ce 0x246c7308c73133d 0x114c29084af17ce) (w 0x362c1a6835d00fe 0x712290c035023e 0x11040ce86031b46 0x173428c854d07c2)) (q (w 0x99428f8949137e 0x2c9c7098cc10b46 0x1f34229846d0f52 0x180a5f3c51f04ca) (w 0x72c0cd83d50416 0x15340ce81c51e6a 0x168c5f389690a32 0x185430b861b0f9a))) (q (q (w 0x38547038f110c26 0xd7403f828904ca 0x2c9c28f8d8b069a 0x29e43e587a9142e) (w 0x14842368b1d103a 0x1f3601a8453023e 0x30fa4b4c6990159 0x21e261fcd510c36)) (q (w 0x30fc7038bb70dfa 0x11b43e68969015a 0x114c28f811f0a42 0xd341ae807f006a) (w 0x5e414a40ad9b16 0x3cbc18d8860823f 0x9bc54088488637 0x99418d84b510a6))))) (q (q (q (q (w 0x362c1a6807f006a 0xcdc6de431b815a 0x1fc01a8f4b1e5e 0x28f418d80ad1b16) (w 0x196432284268637 0x1fc18d8f4b0c66 0xdea18dc0ad1b16 0xc147a283251e92)) (q (w 0x265a290c37105ce 0x12bc48d46fd895e 0x1f342908d248f9b 0xd3403f86fd1e5e) (w 0xd418d80ad1b16 0x25a41328e148a43 0x29e43e587a9142e 0x114c2368b1d103a))) (q (q (w 0x26cc4a4891c8dfb 0x184c30a861b0c66 0x11b437e8e071e22 0x114c056831b0a42) (w 0xd341ae807f006a 0xc6e76f80ad9b16 0x14862d0820f1ad5 0x268c26f845319ed)) (q (w 0xc6e056831b1e2e 0x2f944d88be7187d 0x196430d86170c2a 0x36ca37ec9db0c8a) (w 0x185437e892904f2 0x191425a886d0cb2 0xd34056831b13b6 0x3caa03fcd8b00fe)))) (q (q (q (w 0x32fa056c3b1075e 0x8d415f431b875a 0xd360d98f4f12ba 0x268437ecdaf111d) (w 0x8240e649498962 0x2ac0038ce50c22 0x534218884304c6 0x29e43e5850f0a16)) (q (w 0x114c0ad888f08da 0x137c03b88c900fe 0x12c44a489411342 0xd40778de0800f) (w 0xb4c334496988a6 0x1cbc525874f025a 0x1ecc3d484370866 0x11b4702814f1e36))) (q (q (w 0x26ec28c888f05ee 0x29d453b81b304da 0xd44ec896508a6 0x268435b89d112d2) (w 0x19e453589d90d72 0x3c62169c00700fe 0xdaa334c4dd08a6 0x2b25f3c157048e)) (q (w 0x7946458393072e 0x3782639c51908a6 0x29ac01a845305a6 0xb4e03f80070cf2) (w 0x624299862b14ed 0x18e44648f6d0b32 0x25a416989af1bc2 0x19e40038a6b13b2)))))) (q (q (q (q (q (w 0x21ac229803500fe 0xb4e1c98fb6800f 0xacc4b4cc330ec9 0x322e4f18e82990f) (w 0x7aa61cc3971871 0x279a126c259049a 0x684333487d90fa 0xac47d5893d0a32)) (q (w 0x1dac37f89f10f96 0x9bc3d987a914f2 0x1a842a48f528ccf 0x24f64f88a17169e) (w 0x24f25a7c4531675 0x1dac3748ba70e76 0x2c1c3d987a902fe 0x394196845308de))) (q (q (w 0x11b249ec13701c6 0x5fc78046678cce 0x1b4c26f89a0960f 0x32fe33c894114d6) (w 0x1c1438e80b10dd1 0xba437f8d8900c2 0x2c62378e830f66 0x2c41c983970dcd)) (q (w 0x41c084814702a2 0x31b2058cc330e2a 0xa2e30686090516 0x326a373c27305a6) (w 0x1bac1ef87450afa 0xba437f8d890dea 0x11bc74187b305ea 0x1fe406d82d385a6)))) (q (q (q (w 0x114c3738c330162 0x36ec08440b1806a 0x31b606f87150f6e 0x114c0588c9b9866) (w 0x27440038cbf12ca 0x276427184e50d9e 0x33de03f89a10d72 0x60c382c7330e09)) (q (w 0x4240a8802300c2 0xa4c17a8c4f020e 0x1cce69084530522 0x32fc5fcc45317f1) (w 0x1922692c07f000e 0x3ecc1494d6b8de2 0x322c0e88d8b8522 0xd465f896508a6))) (q (q (w 0x349406d8cf700fe 0x195473841d1800e 0x152c61987e29917 0x183464589bb0b4a) (w 0x121449381d104da 0x114c69280d701c2 0x276436789d1000e 0x26bc03f89a10d72)) (q (w 0x1c2298c9b19ee 0x11b40118a9683a3 0x43468f8f3b0dd6 0x114c61987150f96) (w 0x9b453b4a97806a 0x36c06f8927152e 0x274469280d701c2 0x137c0aa89d90d6e))))) (q (q (q (q (w 0x259403f8cbf03a2 0x1fe416941d1800e 0x179a169c6e71866 0xa4420a8f1506be) (w 0x1bfc4f88a170ffa 0x28543d987a90f5e 0x36c06f82d30b56 0x179e229803519d2)) (q (w 0x107c0d4823f0449 0x121c5bc8b310c92 0x1bfc5b3873b138e 0x20b441386e90de2) (w 0x9c4145869b072e 0xf642d585e70c12 0x38401a845305a6 0x6a667480df01b6))) (q (q (w 0x271c6c48d6b0d3d 0x1ecc3d486ff142e 0x198c06f80db142a 0x2ab47b38ac8844b) (w 0x2cc4324823f0b5a 0x5f42bf875c883f 0x1bc43d3841f138e 0x9c4145839708fa)) (q (w 0xf741ed82250c1a 0x33a406d80df0352 0x1de20d4c03508a6 0x3afc4dd8af91b2a) (w 0x2c9c50b8487075a 0xbd417487a913e2 0x114c6c5829108de 0x27440d489af006a)))) (q (q (q (w 0x276436989410d9e 0x74403f89a10d72 0x249c06f80db12ca 0x26ea112c00701c2) (w 0x9b43048c8b1c7a 0x3844938d21044a 0x26bc2298ce901ae 0x250436789d10352)) (q (w 0x268435c89d90da6 0x259400381d100fe 0xa2e5d78a14844b 0x114c20fc7fb111d) (w 0x120428384b68bcf 0x892306c4690206 0x114c00381d1083e 0x114c1968c86800f))) (q (q (w 0xec461e41d184de 0x2d3c49342258346 0x1fc26f89d91a76 0x107e01a84d7000e) (w 0x21ac4648f971281 0x28f426f89d9083e 0x1bf44ec441f80fe 0x107e20f8ce88dcf)) (q (w 0x223a3aec3271d99 0x1b6459e84311c0a 0x232403f89271eda 0xd42298b3b000e) (w 0x3e0236cc6e701ae 0xc5c18786e7868e 0x25043bcc15b1cba 0x1fc0b5841f0db2))))))) (q (q (q (q (q (q (w 0x107e43580071192 0x18e43dd86251cd5 0x1e9e6ea888e8db3 0x3bec3248c2f0e95) (w 0x1c645808783138e 0x2a5e0a382f70e2a 0x41c086805f08f9 0x3bc41ef874f152e)) (q (w 0x13940a382f708a6 0x389409c4a9789c6 0x35c3d9808f0e5e 0x133c5fd846d10b2) (w 0x210c0af85750992 0x259422984d7152e 0x223c0a382f70206 0x19540d982c88273))) (q (q (w 0x3c9459e85cd1f3a 0x16443498b371e72 0x145427688590892 0x13b645f88c91c62) (w 0x46c09d8b3d1f39 0x13cc221872f025a 0x133c23688590f66 0x232422984ed0992)) (q (w 0x19241b1413b911e 0x4344e38131012e 0x1e1438d86ff0e5e 0x11b44aa87b30de2) (w 0x57c421814705ee 0x37c4e8813b8276 0x37b40d480d701b6 0x114c45f89d90272)))) (q (q (q (w 0x1c4b2807f0512 0xd417b89a106ba 0x13b620f888f028e 0x276469d84d70ff5) (w 0x1fc229888f1b5e 0x107c49384ed000e 0x110c2248d8489db 0x1b644548d1d0cda)) (q (w 0x30cc3be44438f76 0x1c7a279c36d0893 0x4b401081210dd6 0x1c6c397810d0262) (w 0x1e9c23682710f66 0x138c5fc80db01be 0xd417b896508a6 0x276420f888f028e))) (q (q (w 0x249c4d0807f117e 0x8c0fc853a8a2b 0x1cbc08682970262 0x11b43d9871b0dfe) (w 0x14546f680db01be 0xbdc276896508a6 0x107c4478147006a 0x137c69d89d889db)) (q (w 0x1834276451589ae 0x1bfc34b44ed883e 0x279c43e83610f7e 0x15d6070826f1e42) (w 0x51c50e8c231409 0x1b66447869384de 0x13b601a841f09da 0x25044648fcf00fd))))) (q (q (q (q (w 0xc945d947a789da 0x210c7a2869704c6 0x1ecc0a2876b0dfe 0x5843de846d111e) (w 0x1eee07089a108a6 0x21f616581f7136d 0x26843d387bb124d 0x250401a841f000e)) (q (w 0x19ac099400789da 0x5243de41339396 0x1a454c88f0f4f 0x3c32003c41f0c1a) (w 0xa4414b82731ab2 0x29e463686ff129e 0x217c3d9871b0212 0x1b2c01a84b508da))) (q (q (w 0x107e229800700fe 0x3ea43998609140d 0xeb420f83610162 0x27c450b8c6d0916) (w 0x114c23687a914f2 0x54427184e5129e 0x267c4d284b510be 0x1ad433c8a250d92)) (q (w 0x1c03f86cb006a 0xd8603a81cc8163 0xb4c12c89970312 0x35c06d80df1b0e) (w 0x114c0a8883f0162 0x138c272894f116a 0x267c4d284b510be 0x289436586b50d92)))) (q (q (q (w 0xd403f8679000e 0x6242cc87aa8163 0xb4c4cc8997083f 0x37c2428cd31b0e) (w 0x22d422980d701b6 0x192c27184e5129e 0x267c4d284b510be 0x1b2c31886b50d92)) (q (w 0x1fc33c8007144a 0x2c43de42d3806a 0x1b2c25a885f08a6 0x2c6169807f000e) (w 0x1c03f86cb1eb5 0x1cce07081d085a7 0xd4058891b05a6 0x1ad44d28679144a))) (q (q (w 0x2c6003807f0d96 0xb14192819d19c1 0x30a431585170586 0x361c4cc81890b4a) (w 0x265c67480d719a6 0x192c25a885f0352 0x253c45a8679144a 0x1ad44d286c9133e)) (q (w 0x2c4003807f0d96 0x246c2ba8f5a8353 0xd451280b10352 0x1fc00386cb0cf2) (w 0x137c35a84268163 0x114c3d388928353 0x137c03f86b50352 0x1cf2169c0070162)))))) (q (q (q (q (q (w 0x1f2c3f180471a3e 0x25b460f86690a32 0x37c33c8a5302aa 0x334c4df84850352) (w 0x24ac46882d301ae 0x1fc35a80b109be 0x107c60e4047800e 0x334c6c389bf008e)) (q (w 0x114c16980d7090a 0x192c46886790c62 0x2c426f86b51256 0x224a023c07f000e) (w 0x19e452980471be6 0x2c426f8453006a 0x11e003807f0d6a 0x36bc42484b5000d))) (q (q (w 0x1c3668e210162 0x1fc35a842700fe 0x3c9c57c41a9800e 0x2ce2169c32d08a6) (w 0x21846198e1b104a 0x11c52d81a8883f 0x1fec43d46698162 0x11c0d484530e7b)) (q (w 0x19a403f86cd0162 0x18c46a84047800e 0x6a625a88488163 0x19a64898f0312c1) (w 0x3c0c3d5c4af133d 0x28f439987cd136f 0x281e03f8007006a 0x21e250ec4b510a5)))) (q (q (q (w 0x1fc0038daf1e06 0x35444924a25940e 0x1fc0038631144a 0x12d44314a25808e) (w 0x18c459bcbb11593 0xf7a59cc4df0aea 0x1bac1c9878f0cce 0x30e449e86e90dea)) (q (w 0x39419684df08a6 0x2ee2333c13701c6 0x1edc4128ba71386 0xcb426f822b0eca) (w 0x2ce45128035140e 0x1c01a8a07144a 0x1a4e1c04700fe 0x1f34023807f0162))) (q (q (w 0x354450e4a07800e 0x1fc0038a258c62 0x281c26f8a57008e 0x38451e4a0788a6) (w 0x281c01a81d11673 0x15d41698b3683a3 0x270c50381d109be 0x1fc0038631006a)) (q (w 0x2c43e641d1808e 0x13ec2818ed88163 0x18c40238f1085a7 0x270e0e8807f000e) (w 0x17862f08c190a21 0x1c2298df30351 0x224a503c0351386 0x3845d046938d26))))) (q (q (q (q (w 0xc944b48f44966f 0x1a4c3228c0112d3 0x270c503857509ae 0x1fc01a845303a2) (w 0x289203fc047000e 0x39ac46241d1808e 0xb9c08f457582e2 0x187c30e8c9d1cd6)) (q (w 0x47c7de8868823f 0x1ea437f8b27142e 0x114c2368ce90f66 0x339208fc4df04de) (w 0xe041bf8601046a 0x36c428581430862 0x305c639469384ca 0x198c332869310d2))) (q (q (w 0x38c5938a4b0f96 0x33a43d48a79075e 0x11c229846d1506 0x213401a826f10ae) (w 0x47c7a5851909be 0x2154044865910de 0x2ec401a8ac9096a 0x28f40e88631008e)) (q (w 0x67402d8f62823f 0x1bfc15a81091586 0x12243df876b0e36 0x3840e8c26f08a6) (w 0x270e04488928d27 0x3843d3869309be 0x114c3fd469388a6 0x21e2512c4df140f)))) (q (q (q (w 0x28963188a251aa2 0x28925a7cd511221 0x1a4c7888a258d26 0x25a43564b798c62) (w 0x19ac3228ce909ae 0xb9c648496988a6 0x51437f883f0d2e 0x22d423687bd0f66)) (q (w 0x12bc07084531106 0x2ebe01a8047174f 0x2de45d784af1269 0x2ebe01a8047023e) (w 0x246a5d9c4af1331 0x2ebc2578bb99aa2 0x18c408f803516f2 0x12d4427411f808e))) (q (q (w 0x8960728224975f 0x273a60cc11f175d 0x2c9c50b848901ae 0x10b460049cf93e2) (w 0x21da60ec66b0d56 0x1fec43a4c2f8f4e 0x306408f845309be 0x31ce17382969833)) (q (w 0x306608f8c190645 0x2f12643cc3711a9 0x3844b44bc58286 0x47c6fa8b1692d3) (w 0x168c0dd4c199832 0x47c60c88d69917 0x21945bc88e6823f 0x30665d5890496f3)))))))) (q (q (q (q (w 0x24ec36684b516f1 0x24ec3668c19023e 0x12bc4cd4b79823e 0x2de608f8b791833) (w 0x12242a682af0d45 0x30cc3db87e3104a 0x15ac2b7845309be 0x26d432289cd0ada)) (q (w 0x306432589210c8e 0x388208fc11f16f2 0x137c39e4b79962e 0x1cf65bc8b1708a6) (w 0x2d3a60ccc2b1bc5 0x23d24b4c63112d2 0x294c4a289691756 0x19e458b8b790e7a))) (q (q (w 0x1cf451186588e7b 0x1de4472473d8c62 0x1b3432388631172 0x1a3c110837892d3) (w 0x84c0be8b068443 0x8841738ce5052a 0x122433283b101c6 0x1bfc4f88a4b170a)) (q (w 0x99450a87b30f52 0x2134437886909be 0x18c422984b504de 0x146448986450c3a) (w 0x25a45d78a1d0ac2 0x1cf432586cd023e 0x21a446788509447 0xc5408b8c6094a7)))) (q (q (q (w 0x2ebc5118a531582 0x1cf408f89690ac2 0x45e51e851f0d9a 0x5341bf8263105d) (w 0x21241a38db10286 0x21bc43084df0bba 0x191430f8453109a 0x1cf45d784b50d9a)) (q (w 0x318208bca3d022e 0x321c4784969919e 0x24aa511c64b0c8a 0x192c3228a250d26) (w 0x3842298c2e8d27 0x1b3418a8968944b 0x289651288f292d3 0x192c511869312d2))) (q (q (w 0x1cf408b851f0d9a 0x294e3668ba69447 0x1f3452989690171 0x192c28f8a230646) (w 0x3c7a511c1170e7a 0x191c325891f186e 0x26645ff88e494a7 0x18c445c89a714a6)) (q (w 0x294e36686470c3a 0x15141bd81431411 0x3d1415a82e7064a 0x9bc1b88d210522) (w 0xa0981c2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6247244621162532862840330510188548),(3,9150346227178059522133),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(22,62871669684270893737582734),(26,6235476935654773530676),(30,623994323798500117755466940549),(35,9482387620504831451221),(44,2854842515468044971814351658241128517681717270),(50,1139536611954204808),(53,7674638256168252833925),(56,9335083925128846000281),(60,7674638256168252801037),(63,6235476935654773530689),(67,547233879010451193577465774213),(68,17114833145),(74,12080021528),(80,16644841496),(81,1035950524204638342),(86,2150190460839210870385628521054212),(88,1153060609538654262),(92,136901278040116),(95,100067639189659),(97,968371786755506323),(105,116560313385109),(106,130857387475110),(115,25994340335139282386731012),(120,41376562329405299850268033648054730852),(135,95119098560645),(136,9150409318808891129956),(138,76473708774690071015497897),(139,626472922631594071611931099160),(143,9335173954784692183104),(153,633902378470036932749730062498),(155,38386973832974677137874966),(156,23386847579159555914167261587387911440982069387289),(157,2136244751809615150460298574186467114358225214786072176499949006644789774849892322200668443131910),(178,1148555360644874433),(179,1585336894333050912),(180,1071983720276615343),(181,16643784728),(182,1148557009173881015),(183,140204444623079),(192,1315079681447600132),(193,1315106069726666756),(201,1062975419295572101),(203,810742502202318980),(204,73752887527039391577047172),(205,1026919682631049348),(210,1324087980348203014),(211,1324114369768120326),(212,16710336536),(221,1121527164602957921),(222,1711436585125814325),(223,1035927981531652230),(224,169335864131637),(232,418452146245335781735424794646),(235,1806001728584532012),(239,3579091724402780667936),(242,2292182188181463838263381710028846),(244,115759333124481663594061846),(245,102266259734690),(248,114859759342582637286236192),(253,269902967459890680502558244892),(257,38388006882169101775986713),(264,138554573168781),(268,940942028867029695485772079172),(270,1396146124410445839),(272,5192923331761572853445514652680354),(274,3800421137435417001991),(277,27985109077),(284,1153027619626958993),(289,1416241614287347694560132736710065642056892433),(294,837766848812695697),(307,132502493905041),(316,1148555360644636767),(323,15237582613718174720022),(325,436900846740611104),(326,18135842874291025558609932),(334,103366241058964),(339,1107989974220185750),(342,38388006895679902000357431),(351,104465886920854),(355,2892057),(358,9298127387684947132540),(361,1148540514217672758),(366,9445881518899099820187),(368,140754199961781),(369,140754200461527),(388,73751411787511295856885908),(397,127004733988935),(398,138551351550132),(400,138551150149807),(401,16711483488),(411,4686036006804564664405),(412,14757962747159199006766),(415,1148524020670759074),(419,106115691282594),(422,76775645023141753464889494),(423,1148522920622301349),(425,9076622340865188479126),(429,169337474687026),(432,96768365985937),(439,15237433991081509568537),(440,20871569493),(446,9445602263833278414911),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(460,1459212463857246212),(461,30225949706249592599789572),(469,1026937276964839556),(473,1468220762757849127),(474,1468229558850871302),(483,1035945575865442438),(485,1062975419496824969),(486,235303877443637),(495,15053020595190753755202),(497,923326993851793540),(499,103367843486942513972305945),(500,932334193106534532),(502,30830486412040401280090116),(503,986377388634980484),(504,1387177409069375541),(505,119860593524899),(510,3969686470582679748221268326546125840978395172),(516,102769025226775807180062725),(519,1148555359436914863),(522,945889557857589533980372901967),(524,314473646016451012195346997273),(527,338959621994873725807108179561842047696920),(528,886471457437845056170932953120),(529,77380144857956366622785709),(531,139654687866904),(532,77380661434355418943291554),(545,5192923329040936284947637360558249),(548,21542641746),(563,981902380739747986),(565,9408956502806651158732),(568,940872212773717115898595672124),(570,14093884496543895789647),(571,5030485767081526698958191227043862),(574,15089828501747556081668),(584,1148554810150936802),(593,136900473200726),(601,628948804112464204020376158358),(605,186923352809557),(607,155039394127890),(608,15237560095721782919194),(627,465527215438950561632823577518010874216470),(628,311992929939422362203222278210),(630,74959636293042663605313601),(633,3136315823438222983200),(636,136354408882380),(639,13208440776058035019846),(650,77380587624830883626475607),(654,15436906723),(656,633901471185534046202865574064),(657,229256563490869),(658,14020088513049937092677),(666,129757741613220),(668,2150175607069896720337864199553028),(669,30225580658762184805892100),(681,154485410668594),(682,131404995559591),(685,140204444623077),(687,11806425149670294937632),(691,14093884498193834369118),(696,96718677692073663508422681),(697,6937351691901245574968838457573383),(698,9335151505515360837744),(699,32040297616812779986280454),(708,2271899778577775274351287710793772),(718,42540468506036744959083746163982237832),(719,1135039063399170220),(720,1135037413527748780),(730,15053047628335000698926),(733,9076883578784056729766),(736,9445818463005751771311),(740,1080995317645164718),(741,1144046262788145326),(742,1144045712428351662),(750,1139536614974136489),(752,279807698323500492044639010848),(755,9150021961406678212633),(756,111225787599528249327722544),(761,54408045217307422656348212),(763,74356059200793093166407842),(767,633902378470253114877558464674),(774,1116946039740997657),(776,7121289985950399873177),(780,8449559153044570308740),(804,14905541226988472623148),(819,172881056715544446208423227038664130748469),(820,139104931938371),(827,1144052860663316666),(833,119859452272786),(836,9445881522749001441470),(841,42540427931315828774456058746992238617),(843,169328817659957),(850,77380661402831873436385442),(855,1153061708313116862),(856,1121499673590669476),(876,9149976909465338159129),(882,1751936540138848260),(883,77378373736312819101745312),(884,1769950938648330244),(885,1787965337157812228),(886,68725181481013),(887,1751958533056086060),(888,1823994134176776196),(889,13208422760010325221414),(890,1842008532686258180),(891,959366236768223379),(892,2213848007115335213078),(893,869299194305052817),(894,9150157071044766769217),(895,3547445),(896,11364329324686472650805),(898,2400521),(899,77380624486822979638263982),(902,3350797),(903,1769972931565568044),(904,4686035998008270110752),(907,3449113),(908,3514649),(909,3547417),(910,3219739),(913,3318043),(914,3350811),(916,3416349),(918,3514653),(919,3547421),(921,38386604889075007904718873),(922,3252517),(923,1819509227992162308),(924,3350821),(926,9335174032850017755200),(928,128452426897000134244352014),(929,14352044320389790793794),(930,1783483730447679532),(931,14499618272979467206722),(932,1148555359906676919),(933,1842030525603495980),(934,14794766178158820032578),(935,14942340130748496445506),(938,1878068121400131634),(940,29319919505397767626555414),(941,1121526064957112516),(942,14905446628856175190060),(944,1144031964371361887),(945,1121523316177084485),(947,3449143),(949,3547447),(950,1139547611298537655),(956,9445872482559229968537),(962,3547457),(963,3252551),(964,4612172460518827065376),(965,262473514794756239832709087236),(968,3252585),(969,3318087),(970,6937193211099269804917620864696407),(971,968374537145360519),(972,80273342496875),(973,14610298737421724516418),(974,92368775725188),(975,1026900988382969956),(976,954843394345042004),(977,277330608654923736974124138512),(979,3579051201349902606358),(981,136905304703072),(982,193529012559904),(984,1135007166018068534),(986,75566940623001156706558099),(988,38388006895679902000398401),(989,42540326380594949369389191093733990425),(990,382851050450919446),(992,864771401797632064),(993,176473763946504),(994,7859209291242790887558),(995,1134987379439861884),(998,136901412257846),(1000,3514721),(1001,1143994578694602878),(1004,3416421),(1005,3449189),(1006,3481957),(1008,138555176222816),(1010,3449191),(1011,84122707067025),(1014,1080944183911415920),(1015,11806488233050628382752),(1016,2271904730338006202848682145497134),(1017,963850593599782998),(1018,9076883578784056795311),(1021,3579091735399373185049),(1022,3481969),(1023,819735405523927094),(1024,202866405654608),(1025,176473763946518),(1026,1035908187637710950),(1027,684627416702812184),(1028,1008886589873487968),(1029,1099010815599329485),(1030,810728206269186100),(1031,657604719426961424),(1032,1121499673590669445),(1034,1148553160883421371),(1035,108203546882508916916019270),(1040,176478126473248),(1041,1040435979809554582),(1049,7084373967159050666048),(1052,30830043577577798159613956),(1056,119989097627488584571437060),(1061,13245334269153927553118),(1067,548888),(1068,136354073264332),(1075,13208337187768711503919),(1080,567034875600269069930292519048),(1081,1040455772025577641),(1086,307041168638461097597651427356),(1093,15976758415610691887133),(1098,127005875388591),(1100,1148557009375518910),(1102,815235655193903188),(1104,140204444229813),(1106,9408961006405741690977),(1107,869287647083937940),(1108,9150021956458539851798),(1109,127004935749767),(1111,1261023840260202504),(1113,9408924972110828724393),(1115,9445881521099733655647),(1117,9408965514402811355326),(1118,815244452427899013),(1119,140204712927415),(1120,633901773896676373164203933900),(1121,9445872508951535780027),(1123,9224493560170953719986),(1125,45943867055247629180477464),(1127,77380587629366374728802368),(1133,1148555906575147156),(1140,1711436586065338397),(1148,132506520756388),(1155,1878109354898137148),(1161,1491011),(1162,9408663734191759048854),(1169,115465033918169381509677135),(1175,9150157086437929558081),(1182,172880225866910014581160223145816781938741),(1187,1153061708514320560),(1188,9150274181127752818753),(1190,136349710737540),(1192,4612235519711112765522),(1194,250089580634849888059726635013),(1195,1121530463808659639),(1196,38386863152510234679238678),(1197,67704531934416691694026817),(1198,76775645023141753464930473),(1199,9408979025203169960124),(1201,9408970012502665863330),(1203,136349240836228),(1204,626472924624391929007661457472),(1205,9445881501854723227808),(1207,15680218908594258329636),(1213,1148544913472086185),(1222,14093884496544365289527),(1230,6752319076777224814644),(1237,1387144422915080221),(1243,1139547607204233312),(1244,26297272892441622437142553),(1249,139104932053020),(1251,1387164214929825837),(1253,77380587377132908953485472),(1255,8377088290750082539626954920484946),(1262,12618036870511105556559),(1263,140204713124021),(1264,1855536379099062297),(1265,136343804420149),(1266,1720444885033271358),(1267,1540282755446382614),(1268,1878069770868924493),(1269,1720444882952806462),(1270,13171484235866900856880),(1271,1265563178176659478),(1272,3383639),(1273,3383607),(1274,2547993),(1275,1265545583842967574),(1276,2287643992258695602198),(1277,3416445),(1278,9003096601389706944685),(1279,4612235516962065334304),(1280,37783433323428041827393568),(1281,130857387319462),(1282,1261055728110796825),(1283,3579091736499086139417),(1284,5192774735128094971339707911675929),(1285,13023973324872827199510),(1286,76473819180408546650243222),(1287,103374521194786397276774422),(1288,1396149973036736534),(1289,9445881522748330311893),(1290,22817726549),(1291,3383679),(1292,3137917),(1293,37783433377478385121165392),(1294,136901411913752),(1295,436896998315655200),(1296,16443154556),(1297,626472922631594079308646883392),(1298,55012766057229161203138585),(1299,13208364209916567396422),(1300,12080283700),(1301,136902083248192),(1302,12885590080),(1303,1253460),(1304,136899398893592),(1305,10201235480),(1306,688152),(1307,38388006895679900658139191),(1308,1253472),(1309,10201333784),(1310,786456),(1311,2892061),(1312,9408979022452780179644),(1313,136350247157824),(1314,2531613),(1315,1391645272354037772),(1316,16020111986982984108711948),(1317,1860053722890649650),(1318,1108020211259728038),(1319,2793793),(1320,1157565308677881920),(1321,5132066198521727000473501176602649),(1322,79171347292193),(1323,3579091735399373479961),(1324,633902378359595188227398795426),(1325,3579091736499086434329),(1326,4686022494356415168544),(1327,38387453493361538668937248),(1328,3449141),(1329,1932097572764778528),(1330,29319919473864323226796064),(1331,1148554259522642124),(1332,67704531934416691828269121),(1333,141295700901952),(1334,2941271),(1335,67703388056132438682968086),(1336,3210012724991399206937),(1337,106115690905654),(1338,140200014823574),(1339,140200014921878),(1340,3416405),(1341,436900846606368848),(1342,229251731570724),(1343,210565000568892),(1344,562996686222671901),(1345,572010484829167686),(1346,3579091736498885148704),(1347,1108012517094514854),(1348,2892097),(1349,19647332235247982129479712),(1350,968378385771675798),(1351,11812544675),(1352,1720444885033402462),(1353,3449173),(1354,25692699239116720486719500),(1355,1416241616613699538520195329833520697117450257),(1356,115465033918161135642271766),(1357,869294245496037512),(1358,1720444885033402430),(1359,9445881522748867313852),(1360,140200014946454),(1361,9076838540037124972679),(1362,1265547233580154912),(1363,38386973832974677137874969),(1364,3137857),(1365,9076622340864583655447),(1366,38387453479834795660148768),(1367,38387896273750158727315488),(1368,4686035991410395062301),(1369,38385793119740276106379296),(1370,1085463728806232199),(1371,18135842811238431550816268),(1372,1843224),(1373,1008859097451470873),(1374,1253404),(1375,869296994543542434),(1376,12080848948),(1377,169328482099236),(1378,136905774579798),(1379,756688860037677108),(1380,136904633532440),(1381,136905640345652),(1382,1116976830227316788),(1383,1153060608666992819),(1384,38385793097219529056239648),(1385,16980549716),(1386,1153027620096827559),(1387,9003042535651170205865),(1388,262470492037476332793191841836),(1389,9408979020804116955332),(1390,9408924976506190790818),(1391,16980549684),(1392,869295345141883030),(1393,1098995419684708499),(1394,9445818439365111021737),(1395,968383332164452484),(1396,1107986125593690175),(1397,1148522370866495638),(1398,226505905651744),(1399,855784545856987271),(1400,1148541612990840974),(1401,1153061708514443439),(1402,1107989974219931795),(1403,77078356138423477673042082),(1404,14093884491596093440062),(1405,1108020210789826710),(1406,1098981675453816980),(1407,105015844151461),(1408,3416373),(1409,77682782190776390266560681),(1410,2793781),(1412,1253462),(1413,255044968012293734397450125334),(1414,9445818459157528420528),(1415,3210116308882340356121),(1416,1071983718196240553),(1417,855784546259771542),(1418,1148522920622260386),(1419,139104933036225),(1420,4686036006804967432272),(1421,3579051200253008257049),(1422,3514709),(1423,140204377366732),(1424,1107991623487602838),(1425,1085473624411111560),(1426,11342733448),(1427,3383655),(1428,1720444883154198590),(1429,9408924950117307719842),(1430,1148518522240155798),(1431,1878047778421571637),(1432,1819512527466643500),(1433,9445872513900143747292),(1434,127005405552775),(1435,3579060210200840953881),(1436,52782397054999),(1437,9149967911612603359285),(1438,9445872508950126370985),(1439,34155954870289456265691158),(1440,968374537145335958),(1441,9445818464102981640328),(1442,1085473624411127944),(1443,3121461),(1444,563017027187785757),(1445,3121509),(1446,9445881522749001547966),(1448,423386199433560086),(1449,11437553318590417354790),(1450,1855518784765788192),(1451,9482747966750613733440),(1452,227056332455986),(1453,4612235510912603635741),(1454,1711436586065731685),(1455,636377351706831180215142916232),(1456,125909249728676),(1457,74357940935341590908985522),(1458,169330361204789),(1459,3449175),(1460,1148557008100139191),(1461,3137847),(1462,8276168942867201469388755357417534),(1463,1121496924677243028),(1464,1098981675319574661),(1465,76171329727819428086251716),(1466,9298240007366002417800),(1467,1139514621721690274),(1469,9076897086833086128283),(1470,194072191909948),(1471,4612235510913610252320),(1472,1153054003207970897),(1473,140200014946457),(1474,12618144956902162448454),(1475,9335151505515361181892),(1476,11806488200064608370720),(1477,76473634987712128386293907),(1478,1396149973036736550),(1479,4686022487209387999264),(1480,74357940741665912989597844),(1481,3136315803644664659985),(1482,75566866777478066511241399),(1483,9408965514403885097150),(1484,3514711),(1485,1400667318371532822),(1486,3579051201352318525462),(1487,2535581007852476998544656895000622),(1488,3579060210200840708118),(1489,25569189973),(1490,140204444647665),(1492,74357940935341591244529842),(1493,140754200477877),(1494,208915733127228),(1495,16711483416),(1496,140754200461543),(1497,136904633532512),(1498,1585320401457127449),(1499,8855464076159572877366),(1500,9445854496201957441590),(1501,4612235510914549776416),(1502,2398355985748044693536),(1503,68725181521973),(1504,1085498366040080493),(1505,188572754493472),(1506,5192923331761572799402319124119585),(1507,1148555905367113890),(1508,9003038032051945513128),(1509,37783433354935644281241632),(1510,9224227824150620070042),(1511,28412966863738020437475350),(1512,1121500773102272665),(1513,869298644079460514),(1514,16711483476),(1515,136901412159542),(1516,139654687866964),(1517,1747442840008957956),(1518,7305658333200229924999),(1519,4685909891720340357152),(1520,680090278480314393),(1521,3136315823436142419990),(1522,140754200477925),(1523,11806425167262682431505),(1524,563017030879060036),(1525,73752924623181822760534101),(1526,22818021461),(1527,1711554783766814780),(1528,169882935795772),(1529,1098981675453816996),(1530,9150269655537758511159),(1531,1040433780048076967),(1532,9149976920461125296150),(1533,9150269654438045556758),(1534,208923115102330),(1536,9445881522749001416894),(1537,864790095776948309),(1538,391859898973102102),(1539,1535763211088166944),(1540,563017030879060050),(1541,226507784814677),(1542,1720444882952626235),(1543,1031448573777313925),(1544,9482747976646218530880),(1545,1148522920622260288),(1546,176480005750844),(1547,108203030288100962167349295),(1548,58032018433238699270676502),(1549,34156139369260888378179616),(1550,9445881522749001294014),(1551,1157562001888608368),(1552,3210116319877456461849),(1553,2531609),(1554,15385147566807795408932),(1555,1098977826827509908),(1556,1139536614974136484),(1557,105559626096665),(1558,1720444882952634419),(1560,1540278906014556182),(1561,27985092690),(1562,2810165),(1563,4685909891720541560857),(1564,3726625153941324079109),(1565,1585320401456832537),(1566,26297162157928486757777430),(1567,77380661416342120616616105),(1568,9445881518350417797303),(1569,633902378211998707192077582498),(1570,1139543212245418148),(1571,4686035980413802307616),(1572,2398346971950310694934),(1573,1148553160883396798),(1574,391859902328913942),(1575,18858287186),(1576,11806479192864883712025),(1577,4612235505416387600413),(1578,1153054011731583152),(1579,13208364209916567248966),(1580,124825649627337670324174870),(1581,77378373754332164943773841),(1582,77380661164111952100982929),(1583,262468981064678267941168398340),(1584,77380587620358628872519861),(1585,14093884496544566927454),(1586,77380661434360918514974908),(1587,1121523316177813670),(1588,9408979020801700700329),(1589,1117010917370028164),(1590,1873545279245066247),(1591,42539210805962582387219449050378444825),(1592,3136315805293932101640),(1593,169337474687012),(1594,58035006949893827085934615),(1595,382843353869525014),(1596,14020088513050473963580),(1597,1107994922022486151),(1598,74962403673992326500507782),(1599,1144046262788087982),(1600,314470321470415540720478142508),(1601,1148550411634647255),(1602,1031445275242807444),(1604,37783433323421443952320572),(1605,1121523315975774305),(1606,9445818439364976591008),(1607,1107986125592977431),(1608,1153027620096721041),(1609,77380144655275140729553056),(1610,1108012517093335079),(1611,1148522920823586978),(1612,1148524020133937318),(1614,9445872513900143747260),(1615,8855473099851636269140),(1616,62870636653088118829883528),(1617,9003042556540749947013),(1618,636364051456599911014700556424),(1619,9445881518900173889726),(1620,124807187701924),(1621,9445881510650816422063),(1622,124806717800596),(1623,9445881516150521987247),(1624,1148548762367180966),(1625,1153027618216861757),(1626,9445818439364506919072),(1627,77380661402821424854696098),(1628,628947897750357090494603215017),(1629,1153054011597529264),(1630,1135012671898640556),(1631,9482766000938252165184),(1632,1108016912255041711),(1633,1107986125795221654),(1634,135252682399907),(1635,13208364209916567396390),(1636,1040435979809603759),(1637,1040435979809628310),(1638,9445881521098123124919),(1639,633901773896662832675353378978),(1640,1107986125593821247),(1641,76775977064509790529798294),(1642,1148524020133961878),(1643,572025877991956540),(1644,129757741392005),(1645,9445746381770133438626),(1646,116558434312327),(1647,1121500773102297223),(1649,27985092676),(1650,1139516821281816738),(1651,563012080190726176),(1652,51682885672982),(1653,106115154362518),(1654,1135033556780195901),(1655,767600205018338591858888204310),(1656,1121500773102297238),(1657,7121298999747663904913),(1658,14647012062339038109700),(1660,123314603042287727034376258),(1661,111225344864159682825683021),(1662,136347830951989),(1663,1116998822943662096),(1664,572010485097414688),(1665,1396149973036507155),(1666,1108003718786638002),(1667,1117010918041362486),(1668,1585336894333083680),(1669,77078356138423477337497762),(1670,4685909895568832315424),(1671,138555176222744),(1672,8191210140627239051399),(1673,140204712845505),(1674,77380587633871627382005948),(1675,5172638446277990141194655717916862),(1676,981897982156210240),(1677,14094708658021262041135),(1678,9445872508951536042180),(1679,1585329197751574560),(1681,14020097521898996146236),(1683,25502392427),(1684,12987016794579310878752),(1685,208915598377019),(1686,208915598368797),(1687,136353871487108),(1688,1720444884831576111),(1689,102762605831897403118108676),(1690,1720444882952527919),(1691,5172623588276476207135381280620706),(1692,9408979023553701462238),(1693,1153061709319749815),(1694,1603340298196131876),(1695,1396146124343336982),(1696,208915598417979),(1697,13134568226422474448964),(1698,7261894951168312449307894763348000),(1699,1116961432769306674),(1700,9408979015306290380975),(1701,9445881489759759950000),(1702,210015244607582),(1703,1108016365720871127),(1704,140754200461495),(1705,115465402853049207104331808),(1706,1148557009375109293),(1707,108312969494662),(1709,1026940575633997924),(1710,38386973864499874327928857),(1711,235847391846422),(1712,33852911673054519103692804),(1713,1720444884026376251),(1714,16644120592),(1715,8043748802220791185540),(1716,981902380337037398),(1718,9408947493957323702462),(1719,2398355985746635202582),(1720,10478115467770187718682),(1721,77078097884006443927306402),(1722,1153061708313116865),(1723,37783433336941040001228877),(1724,1153027619290603581),(1725,136355616866513),(1726,136349240860804),(1727,193520556695584),(1728,9334921796642577686697),(1729,4686035998008270094368),(1730,981897982156251301),(1731,9187302802008508219542),(1732,1387164214124494853),(1734,122408425186410819356295234),(1735,119688342092277903713206338),(1736,1099008066954502340),(1737,140202162446514),(1739,1585320400316006417),(1740,1085473625552068770),(1741,134153036538019),(1742,3579091732647238639624),(1743,74357461301979076122427542),(1744,959366236432547868),(1746,1080983771162443888),(1747,19647332235249081641074710),(1748,604181237950603219490953248902),(1749,135805055565988),(1750,208919893876844),(1751,4685909891720541642781),(1752,436900846606368800),(1753,423386199433338905),(1754,1143998428126150782),(1755,140202162446517),(1756,9445881522748665798861),(1759,38085074315869460290175015),(1760,633901773896676362166604251298),(1761,75262642858011976906588310),(1762,37782769240641937435402317),(1763,3456759802610970293228846808983953707041439748),(1764,7674638256168252850309),(1765,11806208974138261053457),(1766,9482774998797564321942),(1767,14020669542274396192821),(1768,186923755413509),(1769,74356280534697629862477956),(1771,14020088513050138124341),(1772,981902380739747991),(1773,37783433354953239218593817),(1774,1585320401457127453),(1775,631424986976139917556459077794),(1777,3579091736498884837398),(1778,1540298698834763798),(1779,4612122919273859874848),(1780,37782510954692559136620573),(1781,9408979019154983493822),(1782,3468379745756368805910),(1783,81304430810679363213336642),(1784,15089778950056423038980),(1785,3136315823437887479837),(1787,202866405539872),(1788,869287647956312200),(1789,4538335942979289874454),(1790,37782510954693659118010390),(1791,3456787025699210412184038061023333265229160470),(1792,74357424264358147099312296),(1793,6494042131851214127185),(1796,1121526065091354820),(1797,1585329197751148561),(1798,959366237707739270),(1799,9187519006128649724039),(1800,139104933036273),(1801,1040455771018887337),(1803,73753182891143742128226472),(1804,74355948493304303493226628),(1805,1121527164602982497),(1806,124826092322162295106363431),(1807,633902378470266619079974944941),(1808,136902083084312),(1809,1148557009912316094),(1811,15237433991081509568534),(1812,13134590746619634556964),(1813,436899197472735254),(1814,14020966716623856967712),(1815,12617964804669589348377),(1817,3579051193653321211926),(1818,1585320400517308441),(1819,1261061226339966998),(1820,103670074941846170930438166),(1821,1153054011597381808),(1823,187470759501874),(1824,9445881516150320775343),(1825,345767763420894166528931127499050922016918),(1826,633902377990552182424973082774),(1827,140203236540623),(1828,572010484829167648),(1829,9445881521099398504670),(1830,130857387704535),(1831,1067452079008948356),(1832,108207346853236357722587203),(1833,1153061708313141438),(1834,1153061708514320574),(1835,9445881521099733975223),(1836,1787984030600568836),(1837,14020912673427993042980),(1839,226503422287922),(1840,20937876497282467058431013957122039833),(1841,21542641732),(1842,628949706858838328565046067232),(1844,9076798001593970114695),(1845,9335151512112632447140),(1846,140754200354997),(1847,9445818464105330450577),(1850,12987016787982039588881),(1851,1148554810352263394),(1852,15385134050509878386741),(1853,11806208975238779346969),(1854,761196308224704647),(1855,77380144857966262831538351),(1856,1099005318040944804),(1858,11437553318590417379350),(1859,93696436884977388666396697),(1861,11806353092076257116189),(1862,391859900852379698),(1863,11806208975238309609501),(1864,1040432130579267720),(1865,1148557009375502556),(1866,1040432131183288470),(1867,169336803655733),(1868,1031424932129833108),(1869,68725181481011),(1870,1035927981732978822),(1871,9224227824150620029075),(1872,8486322021958314688646),(1873,9003042556544038502549),(1874,92919873962117),(1875,981897982156111924),(1876,12617996332616565071891),(1877,981901280825409620),(1878,824251651548455047),(1879,1144046262788145329),(1880,4868370109736605151514842136494226),(1881,1040435979809603750),(1882,1148548762367180998),(1883,2576128490155799620174094440783916),(1884,4686036004055785652256),(1885,104465886920839),(1886,14905446628856040955950),(1887,1040457421293019305),(1888,12885581888),(1889,4686036005155297280032),(1890,140754200223925),(1891,1148541614467588258),(1892,981897982155882520),(1893,15237433991081979469849),(1895,1396207697397170198),(1896,1711436586065240093),(1897,1711437685778194461),(1898,720660063086346385),(1899,131957436235919),(1901,572010484829167638),(1902,1135007721545826428),(1904,37783433305411992103944221),(1905,129757741351049),(1906,1540340480276619286),(1907,1148557009912447198),(1908,13577312602188096593959),(1909,115457101809203891151839319),(1911,1711436586065338413),(1913,614076596687253594766769315925),(1914,14093884498193632993367),(1915,1720444884026613847),(1916,2576128491667288936085707345477676),(1918,1148544910854865062),(1919,1022438075987951764),(1921,139104932995255),(1922,9076870067982288863382),(1923,628946386445504106124769886382),(1924,1724914395572043808),(1925,38387564200851427920691238),(1926,2435051291319650533380),(1927,1153054011597365424),(1928,1153058410180100150),(1929,32038674285319895036256262),(1933,3579078225700204462112),(1934,14093884489946423287870),(1935,136905774579814),(1936,3468379745757912367129),(1937,1008926177124515936),(1940,4686036005155297222741),(1942,25703407701),(1943,140754200338615),(1944,9445872508951535943856),(1945,9445872508951536083120),(1946,96768366002309),(1947,14161494171),(1949,119687567288493311217205314),(1951,1031423832416788613),(1952,9408708777335999340706),(1953,8117526774614708363397),(1954,11437373172956055117849),(1955,77380661164108104280064160),(1956,106113677393948),(1959,1071983720276615337),(1960,262474119257666047147430658054),(1962,77380661164111952570761376),(1963,9003096601389706879145),(1964,1085493417432424612),(1965,136904230830104),(1966,14093884498193834369086),(1967,1107989974220185766),(1968,1085493417432424617),(1970,13134550210374361653293),(1972,2251609936497372893390938420232236),(1973,140754200355045),(1974,9408663730893022838934),(1975,15089914069593136472110),(1976,11806353092076257017881),(1977,135802303979684),(1979,18777597050402363529304283675741339692),(1980,4772781443558411813265804578406124378594156566),(1981,9408663730893022838937),(1983,119860593524904),(1986,92367365873725),(1987,77078356138432821441503394),(1988,134152566628500),(1989,13134550211474074664996),(1991,92919739514929),(1993,140200014921751),(1994,1085469776657326242),(1996,1031427681043259561),(1998,105015642783906),(2000,77380587633869975966884002),(2001,9408965480865357775002),(2002,9002857885317668905129),(2003,1932095923027591238),(2006,11806425149670295044143),(2007,1040432130579153043),(2008,77380661380311127124451497),(2010,869299743725289634),(2012,1040432131384615062),(2013,9372026980360896454806),(2015,59848580340443732211957862),(2016,1040435979809603753),(2017,869294794445946934),(2018,104465886945415),(2021,76471531784143406464516246),(2024,8449478080004202184840),(2025,77380587521253595929714850),(2026,1008906931979452512),(2030,824251651481321574),(2031,32038895686787773938122796),(2032,8412526042313049579686),(2033,9335137974922853712048),(2034,1315106070867517444),(2036,136351724003460),(2037,628947897750357090495676924070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282446a86930f99 0x288c3668a530c96 0x1a4e08f873d022e 0x23843b08bc51e41) (w 0x225c4698315095e 0x1874318848111c6 0x2402504c6cd0c8a 0x137c5a8496992d2)) (q (w 0x114c48784af11fe 0x2b5a529c0e10c8a 0x25a45298ad7862a 0x25a631186311412) (w 0x23544798ad71239 0x45c511869312d2 0x1cf432586230c62 0x24d2349ce21022f))) (q (q (w 0x244434984af186e 0x19143258117128a 0x31bc48241178e7a 0x239c4e088cf04ca) (w 0x21942b6856f0ac2 0x19643258921096a 0x1a4e49d86cd0c62 0x1edc15a85451c5d)) (q (w 0x114c1378e790eca 0x2484349896901c2 0x2ec44da86590c96 0x24ec36684b510ca) (w 0x47c08b856f0ada 0x130c42c41178c62 0x1a4e00388ec823f 0x3bdc7a8473d822e)))) (q (q (q (w 0x142c21b84150baa 0x21ac3bc88ec882b 0x10523bcc1171192 0x1244f88a170f96) (w 0x2a0c67487a914f2 0x274426f845308da 0x215c39e87790da2 0x1de220aca3d022e)) (q (w 0x105633c841514d6 0x14da39ec0771535 0x1a6a467c3a5032a 0x1f24415850b0baa) (w 0x3aca2eac9f11732 0x36124b4cfb50506 0x19b46cc839d1c76 0x39aa4dac5330a62))) (q (q (w 0x2afc0e549c18c72 0x18944da4a09964a 0x162c31c8c9d1186 0x288e2e28dea936b) (w 0x1562529c0771649 0x294c4264a9b8b8a 0xe940c78e8094a7 0x105408b89c495af)) (q (w 0x1a4e4e28692882b 0x21c2583c22d0b91 0x1b444e888c91de6 0x26bc03b86d31342) (w 0x2744349856111da 0x45c43587790da2 0x1cc7014415882a 0x5343e588430a16))))) (q (q (q (q (w 0x26842368db114f2 0x1b4c65f837306ea 0x23244478ce50ef2 0x105408b845310d6) (w 0x1056116816880e7 0x1eea349cfeb0ab9 0x74607081d109be 0x249c3068a431395)) (q (w 0x1cc08b88c903a2 0x1eee45487ba8ef3 0x2764099892701c2 0x1cc22988ed0ef2) (w 0x11da438c1171192 0x1cc33c847781c2 0x3ed475948a9822e 0x272e13d81b31b02))) (q (q (w 0x249c08a88a9135d 0x23b408b88c91396 0x26ec4388adf1216 0xcfc5114871822e) (w 0x35f2454cce5062e 0x282479a892712d2 0x23b45fb8abf03a2 0xc5448588a913b2)) (q (w 0x1cc4388317061e 0x74608b89bb1192 0x1cc36985e71341 0x74408b8871997e) (w 0x25a631c89ae83a3 0x249a4e5cd811f69 0x9941bc89cb08ee 0x4544d7856113a2)))) (q (q (q (w 0x19e43bc8adf1216 0x23b400388c900e6 0x1eea23bc117138a 0x27423bcc0e108a6) (w 0x45463489af0ac2 0x249c3bc8adf1216 0x1c23b89d90266 0x23244e2807311da)) (q (w 0x45c0e88871022e 0x3f4c30689a0800f 0x23b408b88c900e6 0x2682003c117000e) (w 0x1c3698cbf0ff6 0x1cc08b8453111e 0x1ce0708fc2800f 0xde208ac265151d))) (q (q (w 0x50c1be413394e6 0x2b0c7f2869683a3 0x11de73c890486fb 0x3f82306c3431989) (w 0x230c6cc47798356 0x2cbc29382968f77 0x1fee3df87b70dfe 0x3ec2438c0d70281)) (q (w 0x2fdc54d49cb8b26 0x2e1a511c64d03d6 0x1c4a04a9b873a 0x2db45c24007822e) (w 0x2d3e1a881ea822f 0x45a5a8c6551e09 0x1bd43ab89f1142e 0x9bc2298c390526)))))) (q (q (q (q (q (w 0x137c196895901c6 0x8cc11385fa822f 0x2de65548c2c96db 0x2c542de811f0d59) (w 0x1a442c985910852 0x1adc33588c9153e 0x2c7c69d411f8ca2 0xf440ff86028d23)) (q (w 0xf463ad8e170a66 0x21d218dc19d0635 0x2e9e4788b879b5e 0x2d325e2c351192d) (w 0x27b47144b4d8b92 0x235426b8d3a93db 0x36bc6f98db111e2 0x1c2298875029e))) (q (q (w 0x3e744114bf78646 0x1ad45d388e097ff 0x2e9e0038bf70d96 0x3a325fbc45309e5) (w 0x2dac57c4c2f84e6 0x137c52d80069873 0x2e9e5d388d298d3 0x2d32637c4071181)) (q (w 0x31bc3464b4d983a 0xd4e0db835298df 0x5a2643c23f1d79 0x53c6034c978b8a) (w 0x3dda603c46d05ee 0x1b644934c9b8b4e 0x26840038a3d117e 0x29960ab8a64917f)))) (q (q (q (w 0x23b25bccb791779 0x19541a94ba7974e 0x304263846686a7 0x119e318895e8183) (w 0x3cfa263c6531a9d 0x5dc2ba495f84f6 0x233e32088ce8aeb 0x1fd265fc6cf1e65)) (q (w 0xe1c62f47f58caa 0x317e2808d0a870f 0x377a1cdc3830735 0x194c6cf4cc58ca2) (w 0xfb61c283ec99c3 0x30fa2ffc6b70bfd 0x366c1844c3f8d82 0x2e467c48b908613))) (q (q (w 0x1e2a67bc6431b51 0xe147a8478b8706 0x34863118d369a17 0x7925cfc569173d) (w 0xe1405641e58ad2 0x326e2b58c9a815b 0x3c6a043c479010d 0x15844f6447988b2)) (q (w 0xf4631983d093db 0xff265cc6551971 0x18e42ba43fd9a7a 0x34860ba8d208aeb) (w 0x383a692c6471c21 0x2244684c7b98f6 0x34f604488f09a6f 0x35266008d491b81))))) (q (q (q (q (w 0x1c2578b8711c1 0x9ec5e84b879a7a 0x35c5d0886e97a3 0x24ac4d28cd3096a) (w 0x34de00380891a6e 0x34f631886c91e21 0x270c1e98f8f180d 0x361c0c485990a6a)) (q (w 0x5542b089b317c2 0x26944df886f008e 0x23444e6890f1256 0x19e478886b5183e) (w 0x34dc003863108a6 0x141c0584be1896a 0x2e1c5f080b18d96 0x243c6f989c297c3))) (q (q (w 0x1c2298be10112 0x7ac2e38eae97c3 0x3e7475982811406 0x3f547528f35030e) (w 0x301e45a81b31f76 0x63c0c48fd51b0d 0x91c41f8075039a 0x51c17b8bf70476)) (q (w 0x26642b089971106 0x3c0c4db807f180e 0x31a448d899b116a 0x295a5fbc0070d32) (w 0x114c5fb88ff09be 0x1a52bc0070162 0x295c5fbc4b51196 0x2f845c38a57147a)))) (q (q (q (w 0x4dc39980b894af 0x45a69bc00701c2 0x199c49e852707b2 0x39426f82a91226) (w 0x151443140e5826e 0x1edc20f8b8d170a 0x1fc072822b0eca 0x137c196845310ca)) (q (w 0x34dc51e8007096a 0x2545c38be114ae 0x2565f08a571a6e 0x16c7ce81851d21) (w 0x3eec16080d718e2 0x5542b089bf0366 0x2754078864b04f6 0x34f449589a5006a))) (q (q (w 0x11a433c88d1139a 0xa241ae84530902 0x39600380b113be 0x1940c6868b1dc5) (w 0x301c5d940f19f32 0xd407889970ac2 0x2ee44cd8f03136e 0x18c40728c691236)) (q (w 0x2c605889df0512 0x277c21384b51195 0x25400380b1147a 0x1e9c4e140b1970e) (w 0x3844ef84af134a 0x109c04a80b108a6 0x29ba04ac09513be 0x4dc25780e588a6))))))) (q (q (q (q (q (q (w 0x28f2078c0e1000e 0x2c404a80f117ee 0x2c64f18006812b 0x11a425b40f1812a) (w 0x4de04a81178902 0x35c06d80df0275 0x259422981391bda 0x271436c892706ba)) (q (w 0x1b3c44782f7028e 0x242c4358007174e 0xb640a04139812a 0x3fa4217842d1186) (w 0x33642fc8f9510b2 0x162c65f84c9099e 0x3e7409c89af0886 0x112c59e835d1192))) (q (q (w 0x1c36786d9124e 0x242c4358ba7026e 0x22fc4ec4139812a 0x242c09b85070272) (w 0x19547214139812a 0x9cc1f6413b8366 0x254058890a84e7 0x20941cb8b2e8163)) (q (w 0xc9420986a107da 0x168c1a982c90b96 0xeb443980d50c56 0x121c06b80db01be) (w 0x195429e845313ce 0x32840e343ed8366 0x18ac1648f9d04b2 0x210c226815f0276)))) (q (q (q (w 0x25944478a971aca 0x21ac003890b1192 0x6cc32a89d9138a 0x9cc148413b89ae) (w 0x1ecc53c86ff18da 0x3fa4245801f08da 0xfb4272813b01ae 0x13b422980b10ff6)) (q (w 0x14f45d38137138a 0x276439989270272 0x254435890b000e 0xd4c141838a8163) (w 0x2b5c4ae83c11fd2 0x249c05889af1d7e 0x2e9c46489d90e66 0x254485886b000e))) (q (q (w 0x4dc28388bf0272 0xb22058c0951216 0x3a3209dc61d0c4e 0x30cc4128c630c12) (w 0x254003845313c6 0xe540408a9482bf 0xca43248ef90de2 0x13cc1b38245047e)) (q (w 0x30cc3be888f028e 0x27144b2845301be 0x30bc5fc8095000e 0x1c4ec815f01e2) (w 0x26ec45f809513a2 0x21ac09b85070162 0x20604a81391216 0x31fc1a980d71899))))) (q (q (q (q (w 0x6cc4398559075a 0x22fc4ec8733124e 0x13b42b089bb08a6 0x2544e889c5000e) (w 0x185c30d8639135e 0x141c09c80810c26 0x21ac5d3890b026e 0x96c4e84081812a)) (q (w 0x26bc0368561039a 0x17744b389bb02f2 0x18ac14181b3052a 0x29d437f8aef04da) (w 0x1ecc1ab8f7b14ee 0x36bc23682f713b2 0x232422989a1111e 0x271400384ed1216))) (q (q (w 0x2040778ba7012a 0x1aba040c0810962 0x2c62de89471656 0x249c4858b3b000d) (w 0x20622980950102 0x268404a86fd000d 0x23b2078c09513b2 0x51c4474137812a)) (q (w 0x3cd47f4413990d6 0x2ddc7e581ab049e 0xb94667415f9192 0x3445068b13016a) (w 0x57c57e8b7118fa 0x4dc59e8f9d1f8a 0x9ec31e88c908d2 0x1b3c0408095124e)))) (q (q (q (w 0x141c51c80f10896 0x62c65440f181e2 0x225465c8fe916ee 0x13b42b089bb1f72) (w 0x1c46489c5026e 0x2744040892704f6 0x23b2078c09501e2 0x249c04086790222)) (q (w 0x1a078c09501e2 0x3c604a80f117ea 0x2544ec8949000d 0x3e1c21440f181e2) (w 0x1adc31e88c9023e 0x3e8c667411f9aaa 0x2f8c51e415f96ee 0x2ad40af4273911e))) (q (q (w 0x21643118967098a 0x2bdc52c80c50192 0x2c7c03b859d0162 0x1adc33580e110d6) (w 0x17fc08f89271aaa 0x2fea058c8c911da 0x1adc229827300b2 0x3c44e888ed0162)) (q (w 0x16604a80070102 0x41a058cd15153d 0x2ddc7d2411f828e 0x6cc1608355162a) (w 0x194408885611376 0x18f4464867904f6 0x6d41e08bdc8223 0x32421d89671086)))))) (q (q (q (q (q (w 0x2ddc1848513018a 0x135c53c897b0f96 0x53c4dd8db108da 0x1c44d7888f0ac2) (w 0x38459c886b00ee 0x18f4464845301ae 0x1c2768111124e 0x25404080f1138a)) (q (w 0x16409b8ce90223 0x45e283811682bf 0x347c4b3803f1a15 0x1f2c06280c90916) (w 0x29e45bb830913e2 0x26ec236840f0f52 0x26bc4478561029e 0x2324229811700e2))) (q (q (w 0x2714276866b0c7a 0x4dc088808101e2 0x137426b800700b2 0x1c604a815f09b2) (w 0x4440038bf91479 0x2540388059026e 0x1665bc8366800f 0x1c60a781551091)) (q (w 0x2f9a040c6b505c1 0x2560ab843b1042 0x134c11484c30d5d 0x2ccc2c58fa10bf6) (w 0x19ac64e8b770b7e 0x170c24840f18d6e 0x1c5c2b941118a36 0x1dec3bf89f313e2)))) (q (q (q (w 0x91411f874a826f 0x57e19686a082af 0x17e2139cb770611 0x32742258b770b7e) (w 0x162c33586b701e2 0x187c31582c281e3 0xc2619688d485cb 0x1adc44c89cb1629)) (q (w 0x3e542118a2286a7 0xd4c0bb88b2872b 0xb2419286a086a7 0x157406a862b0b46) (w 0x2e1424483ad01ae 0x137c32a89f1142e 0x107e07c87d287db 0x32c2139c63d04e5))) (q (q (w 0x5cc0bb88d10b6e 0x6c008838e8847 0xa045114429802e 0x6cc58a8eb30c56) (w 0x113611a895c8887 0x23b2248cbd913b1 0x143a25bc00717aa 0x33e453144c98faa)) (q (w 0x134e4f78106899f 0x271c14b817f0005 0x13ce257897289db 0x41a2a2c3451839) (w 0x1b345d842c7858e 0x16765398e228ae7 0x17ee417814d1091 0x1aca2ffc8a91481))))) (q (q (q (q (w 0x3a3c48746678b86 0x1b3e1928357128a 0x1b660ba81730589 0xdaa37ec41d1ed1) (w 0x1cce3248367190e 0x1e9e32a86d917fd 0x1322047c08f027d 0x225608388218e36)) (q (w 0x260c7dd84df01ae 0x24c478181550112 0x2266003897f12e6 0x14f46e68fdd0965) (w 0x354428a44b38366 0x199a28ac00715a6 0x66a333c9d90d9e 0x1b3e0e28f350416))) (q (q (w 0xb2413689e30521 0x162454c9410caa 0xd5c4ec84df13c6 0x6cc06b88a9064a) (w 0x1322454c94102aa 0xce2459c9d909be 0x7bc11f81d783ae 0xa5c6248d6f04e2)) (q (w 0x271444782f70522 0xd4c4e8869902aa 0x22a4083871b1166 0x2264254894102aa) (w 0x134442c4339896e 0x8a40f543538996 0x35445da89408453 0x14560038ad30a2a)))) (q (q (q (w 0x223c26b84df0ccd 0x195434383530a1e 0x82c10281c68ccf 0x81c0e346878366) (w 0x7ac34386950402 0x19ac596840f0502 0x132426b84df13b2 0x41c02d80d70cce)) (q (w 0x23244a08155021a 0x1f443be85150952 0x1d7c58086ff0e32 0x6cc0038ad30672) (w 0x26820e3c4b71132 0x12dc44c81c70952 0x2a620e3c0071452 0x3544f88a170b46))) (q (q (w 0x1d6428883ad0f92 0x1c5eb433989be 0x35420e3c1c7124e 0x12944bf440f8d96) (w 0x1c569840f0993 0x145602d87c2881f 0x103c49384a7122d 0x3cd20e3c007038e)) (q (w 0xb047f48281157e 0x6cc32a834319d6 0x1c569876d1192 0x103c2b98926881f) (w 0x12dc0038ad3038e 0x47c5558366838f 0x914324440f828e 0xbdc74b840e896f)))))))) (q (q (q (q (q (q (q (w 0x3545018794881f 0x27ac34d83250b46 0x195426f83ed0c0e 0x21fa1f6ca1713e2) (w 0xe2c4394667899a 0x61c7484687871e 0x3e407986871f3a 0x11362268f4e8d37)) (q (w 0x13b23acc20703d5 0xbec598476d9d7a 0x12dc1b6479585d6 0xc0459844b786ce) (w 0x9429647c385de 0x1ae427a8d488a5b 0x3af235cc66b0c9a 0x12de39984b7039e))) (q (q (w 0xfb2031c06317b9 0x71c51947338366 0x116c41c41c7800e 0x389c18d8a989133) (w 0xd2c60e431b87ce 0x250425389309153 0x38dc08f88829167 0x2262461c0e1117f)) (q (w 0x3b2c71384890666 0x384154891313e2 0x232435c89d89133 0x22b435c89829197) (w 0x47c33388cb094e 0x232a333c00715a6 0x1a22253c4cd094e 0x25fc4c186470d96)))) (q (q (q (w 0x27cc7a28325094e 0x38445986670e26 0x712253c00715a6 0x70611d835f0382) (w 0x13ec791835b08cd 0x269435a8e23183a 0xa5c0f7836c86b7 0x12bc264435f85ea)) (q (w 0x119e0e380071186 0x5540e089e306d9 0x1e0c38a8b011342 0xad40ce8f450e32) (w 0x27cc74284a704de 0x71c07084670e26 0x3a1400384908383 0x1eb4711466781c2))) (q (q (w 0x191c1ad81550cce 0x3a1419284a70382 0x2c044f987d51e8a 0x119c38a87130e36) (w 0x7060e3826f01c2 0x3844f88a170635 0x704516431b89be 0x2ec426441c1800e)) (q (w 0xd6e0038ad30da6 0x41c233c149111d 0xd6c4d084a781c2 0x199c18d87128ccf) (w 0x3d121adc35b1342 0x524192810713ea 0x13341a989a1183a 0x276432685ff111e))))) (q (q (q (q (w 0x23244bf835b14d6 0x19e40e0835d0ae6 0x71c0038ad301c2 0x23b40e0c0071452) (w 0x7040038bd4838f 0x12c24641c1838e 0xd6e0e0886a838f 0x7041ad80071461)) (q (w 0x5c00d83888383 0xd6e1d483a707e6 0xafa022c0451a15 0x71c44c43a780aa) (w 0x71e4f880e11c4e 0x3b9a1d4c4b31aa1 0x168c3a444b38a06 0x17fe22c8488899b))) (q (q (w 0x3ac7d7466789c6 0x18e1d6806281d7 0x15122dac74b0b69 0xc046df45458ca2) (w 0x9c0c14689856a 0x41c61186968d73 0x226652988968da7 0x1be2459c0771689)) (q (w 0x230e13780e10292 0x1c4c58089f1141d 0xb02465c1070e2a 0xa7a310c6210c5a) (w 0xd1c31388d1830a 0xc541328ae50442 0xfcc22e862e8443 0x12ca0bac17502ee)))) (q (q (q (w 0x33c23f44b38b7a 0x6c0088017071a 0x18ec2cb835b07e6 0xbdc2a98e3688ff) (w 0x3b3c2ae455384de 0x5dc73b88b8927b 0x25262818af29173 0x1b4a4aec34b1ca9)) (q (w 0x17040f546d381c2 0x189433785dd1f2a 0x2cc06745c18b16 0x17761f9838c819f) (w 0x252672a8949169d 0x3d0a4bdc14f10e9 0x83401643a38746 0x9540f5402d814e))) (q (q (w 0x29e0ae80a6841b 0x281212acc911069 0xb4419a48358292 0x273a168caf918c6) (w 0x226a4dbcc630c0e 0x9143ae49c39b36 0x289a4e3c36d06ce 0x342a4e5c5a7075e)) (q (w 0x12624384890092 0xd824e7c5a51ded 0xcac2af436184c6 0x1d3c2afc9c70f2a) (w 0x38e071884093d7 0x24f2420c6bb1ae9 0x27aa49ec3ad090a 0x1b4411049ef9a3e)))))) (q (q (q (q (q (w 0x1e4e3c9873e8443 0x26da4fac3a107ad 0x5fc29649b7942e 0x3cc20f452d821a) (w 0x280e5b68b44883f 0x189431d8c730d29 0x5c40bb8b608c77 0x1104222801082ef)) (q (w 0x37c1d8848c8d2b 0x116e22d8ea8941b 0x283e06f83b118b1 0x2c9c62c82af0aa1) (w 0x288e13186fa8aa3 0x289e0d986551ebd 0x28ce36486d11281 0x28e612486ef0ea1))) (q (q (w 0x38420c8e391bc9 0xc24478441989be 0x373457d8f108613 0x127c4c54a538366) (w 0x24ea531c9c514af 0x1a72537c9051bae 0x3f41614a979552 0x11b2555c325153f)) (q (w 0x15ec75c4ab596ca 0x2bce3258b2095df 0x52457dc3051775 0x2c864fd86849627) (w 0x336c595c30d1b31 0x11b2596ccb5191a 0x15c1644b2f9c7e 0x23ec00388fc9673)))) (q (q (q (w 0x29363098a4c9677 0x2cf64c8800715a5 0x237a275c4eb1999 0x2db646e8b4f800e) (w 0x2de66b480071d55 0x1a8627085ab0d41 0x1c6c086802508e5 0x2e163e58a790faa)) (q (w 0x230a5c3c1431ea9 0xf0c75a4ba7860a 0x27c2884bb38b86 0x3b2c38987c90216) (w 0xb1c6cb4bb581c2 0x2ed426e83df1773 0xbf4176823d0e96 0x384715836706d6))) (q (q (w 0x34ca5dac0e11006 0x3744083810d0082 0x2a361a18a8c97bb 0x19be337830f1d3d) (w 0x2f860ca8cad181d 0xc7a5f1c123063d 0x941c342d985b2 0x434239846d0082)) (q (w 0x1c48b4be7820e 0x10dc67d4bf59232 0x2fe636b8c9297ef 0x6dc411823516a1) (w 0xcc5ba482383b2 0xf842018f068067 0x3ab403686868807 0x3ae07581b30392))))) (q (q (q (q (w 0x1954669869914a5 0x14dc727875a94a7 0x19c40ba4bfb8c66 0x2ffe22b846c82eb) (w 0x270a603cb471da5 0x270e44d83150c7a 0x5d61f583e502e9 0x152a60ec3311ac5)) (q (w 0x259a1d9c54d0766 0x153600a800f0032 0x724547807504d5 0x5c40ed85cf112e) (w 0x25ba0edc1e102e6 0x127c3f941e18c0a 0x2a3e325860c92df 0x114c070815318e1))) (q (q (w 0x1d445688b1101e 0x724254849f00b6 0x540078019112e 0x203e2a6817302e2) (w 0x644078a8f0ffd 0x76c2a68015001e 0x30d471741db9132 0x76c25788b48a9b)) (q (w 0x3c00c801512ce 0x91c0a8836c83b7 0xfa424f8858901f 0x225e0ed83e307de) (w 0x172a611c49f12cd 0x30be2ae85570466 0x30d63cd87870765 0xdea626c60716b9)))) (q (q (q (w 0x1abe357837f12c6 0x1eba4b1c63316e5 0x7862368c0903c2 0x3c3262cc4a912cd) (w 0x258c4b34c6981b6 0xe241c785cf1ab6 0xfbc44b8c5916f2 0x31b60ed83e907c6)) (q (w 0x1ffc1738b871409 0x20743608c3f0d0a 0x1ecc58e87d30e36 0x30242368d190cba) (w 0x259c25a8807177e 0x1e742e78c6d0af6 0x1f1c3d08d6908a6 0xfbc44b8c5916f2))) (q (q (w 0x2e1e0ed83e907c6 0x3843608b9d0f81 0x191c5d887ff185e 0x1e7c2b088051f7e) (w 0x201c229803512c6 0x12d43d08b791e46 0x173c31b84a9095e 0xe2c1c48799071e)) (q (w 0xfa41f788971ad2 0x2e1c40681db07c6 0x3ad23ccc79d12ce 0x18943388673072a) (w 0xe563618e4b0b6e 0xc7a3cfc6070915 0x225e16a81d90692 0xf5a4b1c1b10385))))))) (q (q (q (q (q (q (w 0xc41eb4447888e 0x14c41058407032e 0x16ac548403196e6 0x33540298c98970f) (w 0x219c6a2405384f6 0x1c1403048678a32 0x1600280010302 0x1c166d280110f31)) (q (w 0x1536229854d0d2d 0xa565f88e9b0529 0x2e7658089fb1cb5 0xb12597c305165d) (w 0x1b5c5f2441f883e 0x31b65ce87ca97e3 0x14c25f8c64b17e1 0xbe45454c878b1a))) (q (q (w 0x207c3cf867c9517 0x32363ab86ff13e2 0x98c1bf8207068d 0x31e2648c15d1922) (w 0x1bfc40d828f0c12 0x15ec71487df0fba 0x1f7e1a38376851f 0x1a1240dc305052d)) (q (w 0x75a649c3070b06 0x32861b68367042e 0x144c2878417087d 0x32c63198e80887f) (w 0x222e3ea888b0f95 0x25a265cc3ff0735 0xbfc62349698c62 0x333e2ca8f0e997f)))) (q (q (q (w 0x2972669c4df1b05 0xedc0084cdb9bf6 0x177c5564ceb9ace 0x127c48545df94be) (w 0x123259dcb3b155b 0x3844f8836f192a 0x33ee3048da6992b 0x7aa68ac4691451)) (q (w 0x198c6314d19846a 0x1e3c3c387471b1e 0x2cee2348b3a8f1f 0x108668f84211869) (w 0x24365148b3b1219 0x124c4118c7f16a1 0x18041078d189677 0xca5a8c2d50c06))) (q (q (w 0x63c29985370816 0x15ec2b08d428067 0x1aac5838378986b 0x21445038876960f) (w 0x142e5be850a940f 0x2df63228ca70375 0x36c2653c0c116f5 0x13a268cc9ff0c0e)) (q (w 0x186c32c4d378866 0x35c07088f3133a 0x23fc4288149180a 0x1a6447d84af096a) (w 0x21dc48586c10c8a 0x21de68a8aad11fa 0xeca47dc64b1a09 0x2c9c50b878f8f1e))))) (q (q (q (q (w 0x23f426f8a06955b 0x243c5148ac1093e 0x334a43bc90b10ee 0x7a44f24a0785ce) (w 0x2b0626f80e103d3 0x2e648588770171 0x1eea43bc4451619 0x36423ddc25319ca)) (q (w 0xb1c2894b0d8b1a 0x34563288d729a0b 0x23ca69ec6c51c95 0x2ed26a2c0e106ae) (w 0x7fc2214bb582aa 0x382c544880e9a93 0x1eee36887ba9513 0x9440ae808d0059))) (q (q (w 0x18b415d8494805b 0x108668484208577 0x39ba69cc64f1a71 0x13f469c4d4f889e) (w 0x307456c45bd8b7a 0xa0c07b82c49a73 0xeec4fa4d598cae 0x48c06143bb80ce)) (q (w 0x2b6417e83348187 0x1a7c5488223181a 0x48e3a787770cba 0x331234fc6b71b71) (w 0x197457d4add95ba 0x1f5437f8ab495f7 0x172a606c7cb14f2 0x1343d04d5b846a)))) (q (q (q (w 0x8a26b3c0b3005e 0x70c114c2d50402 0x6cc45e8b6e9ad7 0x53c77048bd8316) (w 0x19541e08aa29aeb 0x2d8e2328b629b03 0x6dc0b482350591 0xb5457e41698caa)) (q (w 0x8d405e8cca846b 0x332a05bc641016e 0xb6c16f8afd0166 0x146c32a80b70c5e) (w 0x21fa05bc64104f6 0x2fca11ac93105fe 0x7ac0c88533041e 0x64320851b036e))) (q (q (w 0x2cc16242db816e 0xb6e32a82db04f6 0x644299820f0549 0x3cc0b442df8c82) (w 0x2dc16d82df03d6 0x2de13d851b0032 0xe2a0b4c51b1b01 0x155c0b981b9119e)) (q (w 0x2dc28d86550ab2 0x5a4343879c82e7 0x2de28d88cf016e 0x14cc2f582e11191) (w 0x2dc0b881db118a 0x2de320851b02e6 0xe220b4c64113f9 0x1fb20b9c537181e)))))) (q (q (q (q (q (w 0x5cc0ca82db8f32 0xf1455141738c82 0x76c46242df8caa 0x19dc1f585ca878b) (w 0x8fc12281d68cef 0x2f4c0c88bf28d0f 0x21723cec6411f6a 0x2a023f6c85b000e)) (q (w 0xd6c29849fd9d36 0x264c540888086b7 0x21d2551c97111fa 0x2a0646e88ef1502) (w 0x22344c78453165d 0x275a665c97d13a6 0x351e4bf890b1a8e 0xb6a1adc63f06b5))) (q (q (w 0x1c4c84d838782 0xa0457f4d8592fe 0x1dc74a82bf0396 0x2b6257fc1b301d6) (w 0xd9c342821707f2 0x361e7168d4106da 0x69a0fdc2cb03f5 0x14121dac3b50f26)) (q (w 0x23121f2c3e107ca 0x15d2211c1db0846 0x69c15a41db83b6 0x7d433f41a78566) (w 0x2a420fac2fd06ca 0xada111c9e50446 0xd9622980e11736 0x2cf2282c8b90789)))) (q (q (q (w 0x18c42b945758c62 0x151635d85448ae7 0xf123c9c6c512b9 0x190c5714115822a) (w 0x30e14280c29173 0x2342462c6391535 0x56c73e48d18626 0x2a6e0668be092bb)) (q (w 0x2a32275c67109d5 0xcf43374a8d81fa 0x2b8e3198c868cdf 0x26d23cec3410f39) (w 0x76c2e049b58da2 0x17061548a5283b7 0x2d42529c1711921 0xc144fe4b3d8452))) (q (q (w 0x7ee2b481fa93fb 0x16d21dac04b0769 0xf1472245b58ad6 0x1de60ec877896a3) (w 0x100a596c6db1659 0x353409144038816 0x2e6e0a789ee8247 0x2bfa5f0cd271b0d)) (q (w 0x228c075818f1066 0x20ce4fe887481d7 0x15bc2b684771241 0xe2c05d8eb288ef) (w 0xd340d9844d1b02 0x2ee1e2851b1d7e 0xb6a1a6c83311a5 0x3f022b6c28315ae))))) (q (q (q (q (w 0x15a453748339f6a 0x2bfe1ce8b0c94df 0x372a586cb151885 0x19445864c8785fa) (w 0x2f1c1138558961b 0x32f2648c64d0c4a 0x1b5c5d54cbd83b2 0x362e32f86809b0f)) (q (w 0x7740f185c91989 0x331632e8b5c83c7 0x14da6c8c3050521 0x146c5434d95874a) (w 0x32414e4a878ca6 0xcb4784898c9b37 0x3d5c0f54d9f828e 0xa426d1c62b0502))) (q (q (w 0x32ce13782b31966 0x34080869b1f81 0x5441238b88801b 0x1a6e06b8af28203) (w 0x1d408581531089 0x152454c410b80b6 0x36a634d8ce89b4b 0x36e625789a309be)) (q (w 0x1f1c0d880671411 0x18ac14182810066 0x18cc4c089931b72 0x15844d884a9093e) (w 0x36e661f89db13a6 0x18ac1408abf1c25 0x54c21d8338957f 0x1d403b884510da)))) (q (q (q (w 0x282479a82cd1326 0x3a5419d825701ae 0x6cc55f8fc11066 0x30fc4ed8db9137a) (w 0x12bc4d188cd13a6 0x268c76d89da859b 0x1a6c31a8981095e 0x255c30d849f1326)) (q (w 0x135c6744339859a 0x1a6c19c83451176 0x18d44c0849f1326 0xb344ab86150c36) (w 0x22dc7c98dec859b 0x127c436899302aa 0x186c31a8981096a 0x268c35e8ba50c2a))) (q (q (w 0x275a19cc64b095e 0x63c0e6433b895e 0x111e1ce84469067 0xcec4d18daf1121) (w 0x1af42db8b7c9123 0x19c427d86ac9413 0x36be68789d696fb 0x36ba6dcc4b513ad)) (q (w 0x36ee19d89a31742 0xb9414180330f8d 0x36ec06b82c31b7b 0x1b8432583571f8a) (w 0x250c59b89291aa2 0x275c4d886331346 0x36ee19d8daf11de 0xd5c53b8fc51b79))))))))) (q (q (q (q (q (q (q (q (w 0x29445f24dbd81ae 0x37e2528c35d0c8a 0x3c840a9884500ea 0x67452889db09be) (w 0x9bc0708371056a 0x268c6dd82cd1252 0x36bc47789d70676 0x1bfc6594dbb9362)) (q (w 0x279c79087bf0286 0x3844ed837109be 0x3cbc4a1892914a2 0x26c46dd804700fe) (w 0x275c19d89a31392 0x268a528cdaf11de 0x1a6a6ddc33b1db6 0x3844948d510c36))) (q (q (w 0x36ee6d789d71b76 0x1fec42282e71445 0x25644f38153064a 0xb3449480e11e42) (w 0x272426f8dbb008e 0x29446d7833b1346 0x275a3fdc9d711de 0x18546d9827984f2)) (q (w 0x191461f86591252 0xd743fd89db14d6 0x1fee6d788ef13ae 0xa4c13683571f81) (w 0x1ccc23789db0a4e 0x1c543898b0114f2 0x26f42e080d7020e 0x55459b85611252)))) (q (q (q (w 0x29443fd894300fe 0x114c46689c913a6 0x23bc4eb833b1346 0xce4732407f9b5e) (w 0x114c0aa8b371252 0x36bc4eb833b1346 0x186c6d4433980fe 0xce44a1807f12ae)) (q (w 0x9e44ed446f93ae 0x255c30a846f09be 0x1fc4eb833b1346 0x9e2237c3391286) (w 0x137c4ed8ba50c2a 0x250c03f833b1346 0x211213cc9d70672 0x2f3c0a9819d04ce))) (q (q (w 0x9bc07082791e42 0x36bc03f846f1252 0x23bc19d89a308a6 0x12d46d9886c80ff) (w 0xb344ed892909be 0x243419d89a31142 0x23bc03f803513ae 0x2e844a142799392)) (q (w 0x38419d89a304f2 0x23bc0e581b31252 0xce62298c20859b 0x275c25a8b3710d9) (w 0xcec4d182791286 0x289c1a78e9088df 0x21b4166846f1252 0x24345d886e1096a))))) (q (q (q (q (w 0x275c03f8acb11de 0x2c42166c33b04f2 0x42a1a7ca270d4e 0xd3c49480e1189e) (w 0x1b8422982cd079e 0x2b2c25a886d1762 0x275c477807f121a 0x42e19d89a304f2)) (q (w 0x33640f183e116e9 0xb946f18edd09ae 0x1c466e81bf1b7a 0x12d41148201063e) (w 0x2d7c3128cad1952 0x250c22988cd0dc2 0x2b2c19d89a304f2 0x7340e4822708d2))) (q (q (w 0x26f42b089b1031a 0x275c48689d30216 0x2724477807f006a 0x24a420c89da859b) (w 0x2eac1708d0f0c8a 0x275c486833b1346 0x26f413c894300fe 0xb9c544434f8216)) (q (w 0x21b4422827f053e 0x19c03b80750f32 0x6341a782cd00de 0x42c4de85611362) (w 0x250c4e4803513a6 0xcec4d18acb04f2 0x275c477807f121a 0x9e444889428217)))) (q (q (q (w 0x2b2c0858ba513b6 0x27aa03fc9d700fe 0x3cec287410b8f0a 0x9ec5a042cd8dd6) (w 0xd3e18b8e1e8677 0x144a237c65b1cad 0x149e28784d919f2 0x122399c4df0445)) (q (w 0x1d0c5ed47fb8cbe 0x22460aa8512908b 0x3a9a101c4df0405 0x310c5be825b199e) (w 0x191444d86bd1caa 0xbb413a8da6919b 0x8fc4018f7092b3 0x4da401c15501c2))) (q (q (w 0x30c4159413781c2 0x1baa4d1c9f313e2 0xaac0fa87450812 0x14fc3aa827704ea) (w 0x27ec53c81a30342 0x7d6130820c8347 0x2fe06080bf0c5d 0x243a060c5950bf9)) (q (w 0x192c32288f3154e 0x12bc47f80b911ea 0x214424f88fd1452 0x1504761420d896a) (w 0x2142130c4df0f72 0x2e447a84b514b6 0x23f451484af11fe 0x12143de42ab893e)))))) (q (q (q (q (q (w 0x21440aa84530556 0x28a424f88fd096a 0x2e447a84af11fe 0x1c6c67781a28557) (w 0x1edc1b287850ed6 0xd5c24588f30f7e 0x1af446683251a8a 0x984487820d11ee)) (q (w 0x135c48288d3006a 0x55422982ab150a 0x2e447a84b510a2 0x2434514849f11fa) (w 0x1eda0d1c4af11fe 0xcc406422b8456 0x26741728fc50506 0x122c47980d71a8a))) (q (q (w 0x2404319822b1c5e 0xaac0d189090ac2 0x114c33c8261121e 0x2144469803502aa) (w 0x243405c88f5096a 0x23f451484af11fe 0x23fa019c905093e 0x23f451484af144a)) (q (w 0x68e25a8851093e 0x110c7e280f30be5 0x226c1ab81b30b82 0x243c019890311a6) (w 0x21440aa845317be 0x127c47e8a29096a 0x2e447a84af11fe 0x137c761422b8346)))) (q (q (q (w 0x354416086a7121e 0x2c4430b862b0b46 0xeb40d181b310e6 0x83401989030456) (w 0x23f4428815511a6 0x12bc47f849f096a 0xce48680b911ea 0x242a05cc1fb0d01)) (q (w 0x186c6d140338066 0x3a4410283ca8347 0x3afc2218189038a 0x4ec35941fb8366) (w 0x83636384ea8277 0x8ae0f58bc71729 0x98617f8be10a25 0xaae6a08e2d1941))) (q (q (w 0x153c2d1819d0275 0xb0a09dc6510a96 0x20ca0d1cae10346 0x53c130436580de) (w 0x102602781be8797 0xdfa221cca517a5 0x13ae36b837b1656 0x18f43dd8bc91b31)) (q (w 0xca29fc265062a 0xc54019454197a6 0x5a628d81688a97 0x190c6548ea30539) (w 0x47c0a38aa48a9f 0x3acc0fd844c8b2b 0x205c631444d8366 0x18f646d80328be7))))) (q (q (q (q (w 0xc14236860716fd 0x1a9e28987cb14f2 0x263a3dcc0e905b5 0x3b6c4ea47bb893e) (w 0x22844cf898f12fa 0x18345fc880d8d36 0x192c257849f0952 0x1fc4c0460d84f6)) (q (w 0xd1c27548179326 0x342275c6d7196a 0x640078f890952 0x23aa275c63709d6) (w 0x3b6c4ea86c11e8e 0x263c43480e1078a 0xcc257849f133e 0x2146254897c9067))) (q (q (w 0x183427589251066 0x32ca275c4b50066 0x30fc6e7460d81c2 0x2074475860d124a) (w 0x1ecc58e876b0dfe 0x1c03f845308da 0x127c254898f12fa 0x334c3dd483390d2)) (q (w 0x274c4468149060a 0x20cc36086cd13aa 0x12d443484af133e 0x8bc3ac483389d6) (w 0x2cf41ea8b451646 0x4541bf838105aa 0x142a3acc6d704ca 0x9bc48c489b8cba)))) (q (q (q (w 0xd0c44d84df1546 0x265244dc8170512 0xc941a58a7314e2 0x10c41a383171136) (w 0xdfc1c082e7167a 0xc5e24f86d70952 0x21fc26f815315f5 0xe0637689711076)) (q (w 0x1d7c58e8a1511bd 0x5bc70088d50d2e 0x237447882530c8a 0xc3c16b88170702) (w 0x9a419e837b05ce 0x12a43ac83171b32 0x227a134c49f0dae 0x1dac37f860d151e))) (q (q (w 0x22b44588a150f66 0x1b5c254849f04d2 0xad45ac8dbe84d3 0x3847a283031db6) (w 0x1dac229826f0d2e 0x28543d487b30dfe 0x23541378a8085af 0x20cc13484ea861f)) (q (w 0xc5e67a8d8e84d3 0x213a19ec2e70529 0x20cc25a82690eb2 0x9a43ac832284d3) (w 0x8bc0df42699066 0xdee24f8b4e845f 0xc3e187838197aa 0x237c229869b0f79))))))) (q (q (q (q (q (q (w 0x183c53e44eb91ba 0x183608387bd0e2a 0x13aa34dcc810b69 0x192c32c849f0c36) (w 0x9a436b8143061e 0x30144b9430f8952 0x13ae0a1898500e6 0x334c37f86971231)) (q (w 0xc142758ed3103e 0xb5c7a444eb8286 0x245a3acc87f06ba 0x22043ac87cd1c92) (w 0x1682275c14309d6 0x11141ea85ed1686 0x17341f08520888b 0x1b5c38384450c02))) (q (q (w 0x9943bc86790d32 0x384a290cbf10512 0x354429087598c2e 0x12a413284af09d6) (w 0x2c8a275c6d7093e 0x148600580670336 0x20f43a2807d1491 0x28141988cf51316)) (q (w 0x27cc38c82b1056a 0x9bc14b87570ebe 0x2204003887e8563 0x66c00f82b11067) (w 0x18041ea8b2302f2 0x2b5411982e71a9e 0x67429081bf0426 0xa240a186cf0b26)))) (q (q (q (w 0x127c5fa857304ca 0xac678186d70952 0x180c38383d51405 0x162c158489b84ca) (w 0x205c33485731136 0x12a4134869909d6 0xac636b830f093e 0x22456280071305)) (q (w 0x83c09944eb9c22 0x18042e683e10b42 0x1de47098707088a 0x3c4449586170c66) (w 0x28543d9871b140a 0x99414489951306 0x1b5c24f84a909d6 0x83c09a8dc28267))) (q (q (w 0x6fc6a58345199a 0x102c1eb45cd80ce 0x35cc2d085210146 0x8cc2e68b230416) (w 0x99422286cf0c02 0x191436b849f022a 0x2e9430a816f0ab6 0x66c5be86948147)) (q (w 0xd2c1bc4445867e 0xf545918445040e 0x19142ad80a30c06 0xac427581330147) (w 0xc3c13284a9022a 0xa2436b82690286 0x213414480a28267 0x12a424f87ed04ca))))) (q (q (q (q (w 0x35e45c740a38dae 0x21bc26f865d19a6 0x21743f6807f0146 0x12a424f885f10b6) (w 0x1b5c0a184af04ca 0x9a425a8133109e 0x28f4724886e8147 0x12a4450885d10b6)) (q (w 0x3012099c6d71d8a 0x50c0998e4900e6 0x2372039c6d705c2 0x137c4ff85791136) (w 0x50c32e807312e6 0x18dc5d888a1095e 0x120436b84a9102e 0x260c19c892a80e7))) (q (q (w 0x12a40a1813300e6 0x1ce36b82e11142 0x137c6f18607171d 0x260c4b98325040f) (w 0x2fd4003837901c2 0x1cc4e183150a7e 0x12a425788a105c2 0x50c01981330dae)) (q (w 0x12d413480a30902 0x1c8460e812080e7 0x18043a6812d0b46 0x115c21884390e5e) (w 0x13845bf8a17103e 0x302c33e8c0909b6 0x2b9432e8eb905ce 0xd1c4408817107a)))) (q (q (q (w 0x22c40a182210472 0x9944b8894b1316 0x237c44d88d10af2 0x26144ca89190c46) (w 0x12bc45082e11756 0x2ec40398ec50952 0x1b5c05180330c6e 0x30dc4be407384d2)) (q (w 0x267c45084a913aa 0x12d40398869095e 0x2032051c0730f76 0x9ec257849f0952) (w 0x28e03980a3124a 0x39244ea8c3f11d5 0x1cc13488510286 0x206a099c0730f56))) (q (q (w 0x4cc3dd4221980e 0xb5c4e9413380e6 0x263c254897d000e 0xd74257899f093e) (w 0x28c0198133124a 0x28e25a807310d2 0x16c40d08d1b0e81 0x1ee2099c333043a)) (q (w 0xa740c588a712ba 0x9a66bf8bdc843b 0xb6a158c0771fa1 0xb6a07bc0ff01ee) (w 0x28c4e8430f81e6 0x11162778b0c862b 0xafa12fc25f199d 0xde2290c04f009a)))))) (q (q (q (q (q (w 0x1b042e5425384a6 0x1b345d5453f8dae 0x173624f8bf48b43 0x3bd449546018952) (w 0x24443d486c1142e 0x127c48c8bbf142a 0x245c7b58b030066 0x6ec2d186011252)) (q (w 0x2354254851b0f9a 0x17bc70988ee8c47 0x19a628d81bb1e5e 0x146c79785ef1c25) (w 0x6e41d38e0e8d9f 0xa0c5458d57064a 0x5e405b803304da 0xe9e3238c7a8373))) (q (q (w 0xb0c1928a970ae1 0x6e41d3838901e6 0x14cc01d84910cba 0x18cc32385eb0eb6) (w 0x146c0dd8e770b46 0x2dc0198155177e 0x2dc36783d08077 0x6a0dcc51b0376)) (q (w 0xe941c443a796c6 0x163c2c681eb074e 0x1fd431986470372 0x360428d81bb0b72) (w 0x25c20dcc03b0a36 0x204c22e8a171dea 0x2ea433a8dd70c5e 0x124400881eb0cba)))) (q (q (q (w 0x2fec57185790b1e 0x18cc32381b91c12 0x16e43fa8e770b46 0x2efc28d81bb0d9e) (w 0xf420dcc0b70066 0x6e414081eb0b1e 0x6ec36787f50076 0x22b201dc0b70a36)) (q (w 0xcc5df803b02ee 0x12b4427403b816e 0xe26517885a8373 0x12d44378a7f1de9) (w 0x146c73b81bb0b46 0xf4605b803305f2 0x6ec367803b109d 0xf4425186690a36))) (q (q (w 0x146c0dd86cf0076 0x1194463403b8cd2 0x2f46e143d18ce2 0x166c58a822b032e) (w 0x6c1ce8e091962 0x18cc0888c9707a2 0x44614180b70a36 0x143a0cbc59f1c2d)) (q (w 0x1b847b543d198da 0x4441ae85070076 0xf1428d8d8105b6 0x2efc019403b8076) (w 0x2b5c24f881711ba 0x2dc319803b0952 0xec24f8b6c8077 0x2b5c04480ba8223))))) (q (q (q (q (w 0x2ee01d86330222 0x188a088c5551675 0xec78184a90176 0x1b3c46b403b8c46) (w 0x2fc401d851b0376 0x7ec46b40bb8c46 0x1ea450b8ef5128a 0x250c2548931142a)) (q (w 0x168c05b81030382 0x7ee1e2851b0376 0x7ec42a80eb11ad 0x3ac24f893281d7) (w 0xee01d86230176 0x25c441e81530c19 0x3ac646829281d7 0x205c1e78179014a))) (q (q (w 0x8441d68b3b1962 0x35c2bc840b080e 0x385c0cb8c6704da 0x6dc11b8cc11046) (w 0x18cc32381d9082a 0xcc7b586c10d9a 0x146c0dd84a9016e 0x18bc05e8af2814b)) (q (w 0x191c1d283e90506 0x77433b851b0c66 0xf84707819716e6 0x18cc052853f18fe) (w 0xf1428d81bb016e 0x3dac36086cd0176 0x1132052c03b0c46 0x2bca05ec3c5157e)))) (q (q (q (w 0x19dc31788fb1bb2 0xf841f5819703ba 0x2dc3238cc10a7e 0x6ec05e84a90d82) (w 0x18cc7b586cd0a36 0x36541d6803081d7 0x21744038a83074a 0x146c25a8d8110de)) (q (w 0x2f43608633016e 0x3ac1418f6b0d9a 0x30bc21682ba8063 0xe2401881110aba) (w 0x2f425480a501d6 0x2ec01d8f6b0d82 0x188c28d86470376 0x1c4c240318646))) (q (q (w 0x11346c0856c8077 0xc47a786cf078a 0xc6319851b0c46 0xf3c7578d491d21) (w 0x21cc2ac8e130856 0x2960d983c50c8e 0x22ac05dc0f3071d 0x3e740d9810f03fe)) (q (w 0x2f63158fc1078a 0x2f479a8b350175 0x2ee05283a90366 0x29605d86170149) (w 0x245a05dcbc30919 0x20642548a93142a 0x24742bd87b10d0a 0x244449289290062)))))))) (q (q (q (q (q (q (q (w 0x2943238bab0d82 0x3ae24f8918817b 0x279a05ec0a5017a 0x137c32e80470baa) (w 0x4463608bb0821f 0x245c5df80bd0065 0x29448889290952 0x1d2c2938918817b)) (q (w 0x245c19782450932 0x2efc2b88bcb0fde 0x1e14490891302aa 0x375c40e87d1103e) (w 0x2874488865d0066 0x2f449586e11756 0x24a42bd891b0c8e 0xc4052891d124a))) (q (q (w 0x44430a8164817b 0x135c26f892b02cb 0x6de32e8c08832f 0xfd44f884330ff5) (w 0xb4c6058a7b1812 0x65c0db892b02ca 0x127c48b891908a6 0x24a42bd80bd0952)) (q (w 0xc448e89210a7a 0x2f6052891b124a 0x2f20b2cd8d096d 0x1f3205ec0a50c02) (w 0x29605280bd0a0e 0x2f632f84d913fd 0x1d2a0cbc0a511a9 0xd0466441fb85fa)))) (q (q (q (w 0xaee05288ea8423 0x2f4a169c345069d 0x84613d88110422 0x41a1a0c3431d75) (w 0x7021a7c0d70286 0x9521d4c8df096a 0x23c43e586c11c16 0xcdc6018a7905ce)) (q (w 0x2ebc1448a150dda 0xea447784a911ba 0x2941e2828911be 0x23ba12ac49f0576) (w 0x23c42548b6d15de 0x1ef21d4c8e30ec2 0x213c13d84531f26 0x213c0aa83a917aa))) (q (q (w 0xd0c70c43a991be 0xea446b82110332 0x18dc1e28647096a 0x127c12a803304f6) (w 0xaec0cb80a50062 0x29605284af11c2 0x217c0a88c890485 0xbe432e899b129e)) (q (w 0x25cc41f84b508a6 0x1f840d984a904ce 0x26140b789a51e06 0x265c24f85c101ae) (w 0x22d448d80a50062 0x9943ac419791c2 0x23840cb893512ae 0x3ee20cbc91b014a))))) (q (q (q (q (w 0xcc47088bd1faa 0x65e257891b032e 0x28c4888d7510f1 0x24ac26f865d0b9e) (w 0x2940cb80eb114a 0x12d452d88528333 0x2942e780a31222 0x66426b80eb032e)) (q (w 0xca075c4a9122e 0x180449441999756 0x66a075c0eb0423 0x96c5928e91001a) (w 0x3a5402a83bd079e 0x185c30d855d1c26 0x191c0d98d51096a 0x29407582e10062))) (q (q (w 0x25147948932801b 0x28c46e8031977e 0x3ac17080330b9e 0x6ec2d18e77001a) (w 0x18d440b81970c2e 0x3624f80a50c62 0xc453d8b81036d 0x137c34c848108a6)) (q (w 0x360068bb0836f 0x16d43d48a170e65 0xc437682f1083a 0x27920ddca83142a) (w 0xcc15383251e5a 0x14f43d381ed0376 0x35c60c41bb89be 0x1b5c499819708a6)))) (q (q (q (w 0x24c40dd80a5001a 0x1af407585cf0c8e 0x65c26f86c91286 0x3436b849f1266) (w 0x1b5c71084a9014a 0x237a0ddc0a5001a 0x3cc07c87f3117a 0x6ec0cb8d7509be)) (q (w 0x3ac25488170cba 0x90e052800d0d92 0x1b642e087611ae9 0x1af40cb86470486) (w 0x12a440b865d0376 0x29400686c901d6 0x554686887e8487 0xa9c3b083251092))) (q (q (w 0x1af40cb86d90b82 0x12d432382430376 0x12a4052800d093e 0x3b6c440425581d6) (w 0x90c12a887f01ae 0x90e0cb849f0952 0x2eea12acaa913c9 0x25c41c484df02aa)) (q (w 0x2172133c2f90cba 0x2efc13342bb9612 0x1b240cb849f102e 0xcc0dd80a5001a) (w 0x2f640cbc4a90486 0x6ee052800d0d7a 0xcc13d88bd083d 0x23c40d981bb177e)))))) (q (q (q (q (q (w 0x1af40cb8c1f128a 0x173c075800d0dae 0x112006c647014a 0x1f2c6388e2f1a3e) (w 0x136426e814913e2 0x33a444987a914f2 0x38422989cd142a 0x2ec429e86d7062a)) (q (w 0x2512022c86f001a 0x12bc4d280451742 0x3425a886f01c2 0x2965df82d6808b) (w 0x21bc075c00700fe 0xcc31b8044832f 0x12bc25a89a5032e 0x1fa022c995001a))) (q (q (w 0x361a0cbc007177e 0x362c13041bb8c8e 0x2f6424f80448487 0x9fc06382a4808b) (w 0xe261678ad884cf 0x8621d4c4d90bfd 0x8662bd87d913f6 0x28b4205cc2b1809)) (q (w 0x3de220ec00d01c2 0x107e13780e10ed2 0x69c02587011c5d 0x14f44e4870f0e76) (w 0x2c0408182890382 0x9bc15a89f10e2a 0x27cc7a283270656 0x340708e370e26)))) (q (q (q (w 0x2c043c1835f07e2 0x38471b87150e32 0x69e20e8155001a 0x25f44bc874b0a4d) (w 0xd9c19583270952 0x1e0c0aa82a91226 0x285438d87d50e32 0x38471b871514f2)) (q (w 0xcac40143f1801a 0xaa448985270e96 0x2234444844d82aa 0x5bc1f882ff05da) (w 0x38471b871b0faa 0x91442843f1801a 0x28541f882fd1892 0x38471b871514f2))) (q (q (w 0xfc60b78155001a 0x1c644fd878303e1 0x25620f8c2fd0e2a 0xb1c2264465864e) (w 0x1136070815508ca 0xfc4246c4a9102d 0x10740d3803313be 0x107a0d3c0450902)) (q (w 0xb5c4bc8a050e32 0x52443f43f186ba 0xcc40b82d707e2 0x4442b988a10c6a) (w 0x120402281a706ba 0x27f40d441a7801a 0xb5e4508033146a 0x2f147648f95199d))))) (q (q (q (q (w 0x282427d850306a2 0x14f42828869114a 0x12d44344351896a 0xd461a886bd07e3) (w 0x2ef220ec24714c9 0x179220fc2f904de 0xcdc42d44918476 0x28c224cc0450952)) (q (w 0x12d442d4505896a 0x15567728c668a7f 0x217416b84990145 0x28d42348573102e) (w 0x3d6a16bca3d096a 0x10cc0854499895e 0x2f43c4881f086e 0x2c0c430857b0d0a))) (q (q (w 0xd446f980331756 0x1c417f8a37008a 0x217443684531092 0x12d443288550fda) (w 0x244c32382d70932 0x28d4234800d0552 0xec4b942d7893e 0xb5e16b884e8077)) (q (w 0xd4662e8f4118b5 0x191c3668bab0381 0x163628b8c8a8adb 0x1fb216bc4b505ad) (w 0x2e22cdc4b5093e 0x1f24199867d1876 0x137c18d81e91026 0x2e6070865d0406)))) (q (q (q (w 0x30120f4c2ff19ad 0x442ee45b5828e 0x170619682068b73 0x23ba2eacf8511dd) (w 0x239c46f88eb089a 0x17562ea88d6889b 0x177649982ff1101 0x17022ffc0170e09)) (q (w 0x17fa2e0c0e102aa 0x16ac52f45ff8036 0x18366c7879b0c03 0x188e49880071265) (w 0xcc3238b031755 0x39233ac8e10cd3 0x24d4072c98501c2 0x12bc24f82d7001a))) (q (q (w 0x265a33bc4a909e6 0x1204254803b0cea 0x2284022865d12a2 0x25cc01d827908a6) (w 0x6ec4cf84810952 0x26120ddc0330cee 0x12bc0dd8279893e 0x16e600b85b88377)) (q (w 0xaa44898b9b11d5 0x1c643c188e711ae 0x2d6a33ac71b0faa 0x2204499832d0cba) (w 0x80c4b846779326 0x12a44c0849f0d9f 0x191c0b78e11008a 0x21440dd82d7001a))))))) (w 0x36cc0a3145a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6247244621162532862840330510188548),(2,1918659562391637983241),(3,16979255381),(4,1805979735667294212),(6,16711999542),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(22,7674764375102714142865),(24,628938224572435297047140802613),(25,1474612),(26,6235476935654773530676),(29,1139533865390080096),(30,623994323798500117755466940549),(34,139654688727166),(35,9482387620504831451221),(36,6936846558568276579038940627583052),(41,1148524020133961863),(44,38386863053418398359134240),(49,6235747176925075923015),(50,1139536611954204808),(53,7674638256168252833925),(56,83569393803297),(57,136905372475504),(60,7674638256168252801037),(63,138546787311701),(64,1148557009911996597),(67,66801010621392967697498245),(68,17114833145),(71,8191286718314249896081),(74,508960088569397265),(80,16644841496),(81,16711688304),(82,37782510923167361879416857),(83,7674714826158011170956),(86,262474421489161483201370275844),(88,77380661434362020106969276),(91,127008962437301),(92,571966686156741366903382376473),(93,3579091736498079531030),(94,4612172460519565484064),(95,5071211541165059901782640270147739),(96,8892402614602286104749),(97,118210050556051),(103,810731505945059460),(105,116560313385109),(106,130857387475110),(113,14647106643980540108804),(114,67707741537275079305912345),(115,25994340335139282386731012),(117,3579060210200169848857),(120,77078356138427325426868386),(123,1080982120351064196),(128,96718751551107551914565649),(133,589387837002664151426275704592225465008157),(135,42704877406287992629127591434073579542),(136,1148554810553589953),(138,12953395363),(139,1116976276981866581),(143,1261043631738003478),(145,63473212974262819592171896764212158518),(153,1052364497245899770231578312751),(155,11843201538727830822919),(156,136349642924065),(157,59488125375526724659727937540952178758),(171,15089945617330784911409),(175,14093884489946221781047),(178,435582533445409076593525453312685498605600),(179,1585336894333050912),(180,1085494519158710445),(181,16643784728),(182,1148557009173881015),(183,140204444623079),(185,594280438199043157025853948038),(186,9408947497255321641123),(187,15369674915),(192,1315079681447600132),(193,1315106069726666756),(201,1062975419295572101),(203,47834460594229),(204,140754200477748),(205,1026919682631049348),(209,4990069518815370949518043190149270),(210,1324087980348203014),(211,9187518949497022111769),(212,16710336536),(219,5192893603666888559323205893529653),(220,136903493222424),(221,136904700592180),(222,1711436585125814325),(223,1035927981531652230),(224,1139537711398584407),(227,1022576859608056048777141886980),(232,9445602263833277620257),(235,38085074311363111413989420),(237,77380587638373577205080233),(239,3579091724402780667936),(240,37782916828106975261376548),(241,5172633491494854327308035040927906),(242,279807395833728110513388732462),(244,4686035992510108016669),(245,102266259734690),(248,1265580219130290208),(250,1085469776657268881),(253,123617277219031559224901678),(257,38388006895679900658098201),(259,4685909891718997868566),(262,1148541614736023735),(264,136901412487222),(268,15385147569556574478404),(270,72542670466866449459912852),(272,572025875709853725),(273,1720444885033271343),(274,3800421137435417001991),(276,105016045478050),(277,5172618633494152180603390147264674),(279,1035932929870848134),(282,954868682508107837),(284,1153027619626958993),(289,517287690242321588260422166542354946981917),(294,837766848812695697),(297,9445818439365111021743),(298,1445725307763671102),(303,1153054009516892333),(304,517287690242321588260864942443869596024861),(307,9002970478057132163219),(308,7140250064340820585500926894407705),(313,9334867748498441519252),(316,136904230830166),(323,15237582613718174720022),(325,436900846740611104),(326,18135842874291025558609932),(327,37783101291044111051563044),(330,562996686692458532),(334,103366241058964),(339,1107989974220185750),(341,7708107969098552885772435975487520),(342,38388006895679902000357431),(344,8449478080004202184857),(349,14362001432),(351,104465886920854),(355,194065949990934),(358,58488181990140950046975194948603789316),(360,7748667836847487804650263450927150),(361,77380661434358718149353645),(363,16711999512),(364,1135012671898615963),(365,131951194325124),(366,9445881518899099820187),(367,1040455773166428295),(368,140754199961781),(369,140754200461527),(370,124807321936022),(388,1144014372185055295),(391,1080964526017396868),(394,16107708528),(395,21103644608692608973194863281422131204),(397,124830113842983000930181145),(398,138551351550132),(400,138551150149807),(401,16711483488),(411,4686036006804564664405),(412,391859900516663321),(413,968374537346662550),(414,851249054754447396),(415,1148524020670759074),(416,106115154362503),(419,106115691282594),(422,98967321813077),(423,153942433652761),(424,77380661164108103810285713),(425,1139547059999383758),(429,8707894651365021622478),(431,11807303351597028188192),(432,106114214822033),(434,125905893924997),(439,15237433991081509568537),(440,20871569493),(445,139104932397141),(446,11364509455475548790788),(448,16980582568),(451,32039670540121858879045636),(452,2150158270771006118244576347389979),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(458,77077913371531361771659426),(460,1459212463857246212),(461,3689691126247949647876),(465,990909030104211589),(467,609140252142259762632718696595),(468,1540284404982276118),(469,1026937276964839556),(473,886463599641382996314285588558),(474,459410047710519335),(477,8449568166842706763911),(482,1966243),(483,1035945575865442438),(485,63145470000283397004500115044417675293),(486,235303877443637),(488,37782510954678815241306144),(495,15053020595190753755202),(497,923326993851793540),(498,1144037465621446861),(499,103367843486942513972305945),(500,932334193106534532),(502,124830114095222515898785879),(503,986377388634980484),(504,136905304703000),(505,119860593524899),(510,484580867950477526198262923972349360717860),(513,76775681912113108056670382),(516,1035927981531652233),(517,7083986621302783025174),(519,53175367506875337320618076055888175129),(522,1040457420286337199),(524,38387195238940657437827097),(526,34155733495845923638968337),(527,4611978786491718869024),(528,32705024239316114157085090920425913444605788438560),(529,15503483006),(531,139654687866904),(532,124809201172684),(543,106397868842561389872807952),(545,5213094309532466498055125240782984),(546,633902378027459205012183679138),(547,1031437027898433672),(548,21542641746),(550,5111761496022807821642987834015769),(557,1540282755445891091),(562,4611978784842451255318),(563,136345951674393),(565,9408956502806651158732),(567,9445881518899099787387),(568,940872212773717115898595672124),(570,14093884496543895789647),(571,1878101112252096594),(572,436899197473169440),(574,15089828501747556081668),(575,5132036482521614609740739795910808),(582,138555176960124),(584,13577600837514064396368),(588,16710893592),(593,136900473200726),(595,10331293627317089656857),(601,1148557009912471759),(603,1000352270494138392211066626080),(605,186923352809557),(607,155039394127890),(608,15237560095721782919194),(611,130857387729111),(612,16644841556),(614,1148555358832615535),(615,8702163913194689032935436039241760),(617,3468379737510031597590),(627,465527215438950561632823577518010874216470),(628,311992929939422362203222278210),(629,1139547611097366654),(630,6247244631740855199448113017634822),(633,136903425523796),(636,136354408882380),(639,13208440776058035019846),(642,16710795288),(645,4612235510914549940284),(650,176480810434585),(654,15436906723),(656,104465886683271),(657,229256563490869),(658,14020088513049937092677),(659,1010265461698437987236072407072),(662,7221231096757792477544315527307269),(666,129757741613220),(668,2150175607069896720337864199553028),(669,30225580658762184805892100),(671,136903425425432),(672,869298643609600052),(674,1148557007093506231),(677,139101174472756),(678,26297272838395678129823769),(679,1031441425274151076),(680,1022571721747150195295640870967),(681,29318849450111458238210070),(682,846826251026898296331381170198),(685,140204444623077),(687,1000352269977598010409147957277),(691,14093884498193834369118),(694,9335174024610794635351),(696,96718677692073663508422681),(697,139104932913345),(698,16980549846),(699,32040297616812779986280454),(708,2271899778577775274351287710793772),(710,1121523308258156641),(714,2398355979149364109334),(717,139104932757528),(718,77078356174452272879616054),(719,1135039063399170220),(720,1139547611432755381),(730,3210116310529862737942),(732,981900731069595794),(733,9076883578784056729766),(734,1148557009375387855),(736,4685909891719199383577),(740,1080995317645164718),(741,1144046262788145326),(742,1139547609150963766),(746,138551351377981),(750,963875881762865213),(751,2576145827361974932342054689685536),(752,279807698323500492044639010848),(755,9150021961406678212633),(756,111225787599528249327722544),(761,945894393560867997995703713862),(763,74356059200793093166407842),(765,684626314707345432),(767,131956026753228),(768,314470925711982435748956061728),(774,539028372989374369486206884551102074175520),(776,7121289985950399873177),(780,8449559153044570308740),(784,116011228913830),(785,1139528367697559616),(797,762647537465770515500055830564),(798,1148555906574876724),(804,14905541226988472623148),(819,1540300897656692758),(820,9298280536465791590452),(823,1139516821147631763),(826,5699951367879614256070743099367453),(827,76170222706946139648344119),(833,119859452272786),(835,311995045965322454789477810225),(836,421971072472991200474520751224709707964438),(840,9445881522749135487159),(841,76775866424604137023193254),(842,132505782591621),(843,169328817659957),(845,21103766337811040899765554716277588012),(847,1148557009375371469),(848,14093884491595690663998),(850,77380661402831873436385442),(851,37782510914157413711216669),(855,633902378396380563593334374560),(856,1121499673590669476),(860,1315106069726666765),(871,4340960580146121367639520394534937),(873,3210003715043231006745),(876,1121523308325142580),(882,1751936540138848260),(883,77378373736312819101745312),(884,1769950938648330244),(885,1787965337157812228),(886,68725181481013),(887,1751958533056086060),(888,1823994134176776196),(889,13208422760010325221414),(890,1842008532686258180),(891,959366236768223379),(892,2213848007115335213078),(893,869299194305052817),(894,2251609936497299083896645445173292),(895,3547445),(902,3350797),(904,4686035998008270110752),(907,3449113),(908,3514649),(909,3547417),(910,3219739),(913,3318043),(914,3350811),(916,3416349),(918,3514653),(919,3547421),(922,3252517),(923,1819509227992162308),(924,3350821),(926,869294245496037529),(929,14352044320389790793794),(930,1783483730447679532),(931,14499618272979467206722),(932,1148555359906676919),(933,1842030525603495980),(934,14794766178158820032578),(935,14942340130748496445506),(938,1878068121400131634),(941,1121526064957112516),(942,14905446628856175190060),(944,1144031964371361887),(945,1121523316177084485),(947,3449143),(949,3547447),(950,8194856082979735404887902930714630),(962,3547457),(963,3252551),(964,4612172460518827065376),(965,32040223973969267557703684),(967,285879038751113741322322270426359037289875089757143106),(968,3252585),(969,140203907473601),(970,14905446628856040898589),(971,968374537145360519),(972,80273342496881),(973,14610298737421724516418),(974,8449478085502700003490),(975,1540298698364862486),(976,954843394345042004),(977,277330608654923736974124138512),(982,193529012559904),(984,1135007166018068534),(986,75566940623001156706558099),(989,136905304703062),(990,382851050450919446),(992,864771401797632064),(993,14905446626656480772125),(994,7859209291242790887558),(995,1134987379439861884),(998,136901412257846),(1000,3514721),(1001,1143994578694602878),(1004,3416421),(1005,3449189),(1006,3481957),(1007,7121289985950399873184),(1008,138555176222816),(1010,3449191),(1011,84122707067025),(1014,1139528367697231896),(1016,2271904730338006202848682145497134),(1017,963850593599782998),(1022,3481969),(1023,819735405523927094),(1024,202866405654608),(1026,1035908187637710950),(1027,684627416702812184),(1028,1008886589873487968),(1029,1099010815599329485),(1031,11806425149670160539665),(1032,1121499673590669445),(1034,1148553160883421371),(1035,138552828133500),(1037,1387177408263913501),(1040,154487894032416),(1049,139102583947292),(1050,10330613578273650876441),(1052,30830043577577798159613956),(1056,1148557009174118593),(1058,262470492258846274375257702404),(1061,13245334269153927553118),(1067,548888),(1068,136354073264332),(1075,886461786031288140784654999584),(1080,999903581216817175),(1083,1153054011127603376),(1086,307041168638461097597651427356),(1093,1589817402068475933),(1096,1585320400517603353),(1098,436900843049132054),(1099,1148556456263917743),(1100,1335320),(1102,815235655193903188),(1104,140204444229813),(1107,869287647083937940),(1108,9445881522749001294017),(1111,1261023840260202504),(1113,1085473624411127961),(1115,9445881521099733655647),(1116,117110606307475),(1117,9408965514402811355326),(1119,1261131045328330774),(1120,633901773896676373164203933900),(1121,29319661129369800717606937),(1122,139103590695117),(1125,28412966764657727915630614),(1127,125909249466501),(1133,1148555906575147156),(1140,1711436586065338397),(1148,132506520756388),(1155,1878109354898137148),(1161,1491011),(1162,9408663734191759048854),(1169,115465033918169381509677135),(1175,9150157086437929558081),(1182,6288156113455150677474847945580594),(1187,1153061708514320560),(1188,9445881516149313994914),(1190,136349710737540),(1192,4612235519711112765522),(1194,250089580634849888059726635013),(1197,67704531934416691694026817),(1198,869287647083921543),(1199,1031424932129742981),(1201,6752301057431852613767),(1203,136349240836228),(1204,16980549732),(1205,9445881501854723227808),(1207,1121476580557750358),(1213,92365486825505),(1222,14093884496544365289527),(1233,15237402456538739040278),(1237,1387144422915080221),(1242,9335137994714264338594),(1243,1022593785491953435013056020567),(1244,26297272892441622437142553),(1248,1139543212245663908),(1251,1000352269977598010409483690016),(1253,108203030288100962368938063),(1255,14093884491596093415511),(1262,12618036870511105556559),(1263,140204713124021),(1264,1855536379099062297),(1265,136343804420149),(1266,1720444885033271358),(1267,1540282755446382614),(1268,1878069770868924493),(1269,435580207154399965940830382033066233430045),(1270,34156213174254881670037540),(1271,3925366735148544090211014647609288722236047389),(1272,3383639),(1273,3383607),(1274,1031441426616467592),(1275,1265545583842967574),(1276,2287643992258695602198),(1277,3416445),(1278,68725181423645),(1279,4612235516962065334304),(1280,37783433323428041827393568),(1282,1261055728110796825),(1283,6973441285740873572384),(1285,13023973324872827199510),(1286,12618036868861837647879),(1287,124825649627337670323806215),(1288,1396149973036736534),(1289,9445881522748330311893),(1290,22817726549),(1291,3383679),(1292,3137917),(1293,37783433377478385121165392),(1295,436896998315655200),(1296,16443154556),(1297,869299194304995473),(1301,136902083248192),(1302,12885590080),(1303,1253460),(1304,136899398893592),(1305,141304224686144),(1306,688152),(1307,38388006895679900658139191),(1308,33853833920188962826453008),(1309,10201333784),(1310,786456),(1311,2892061),(1312,9408979022452780179644),(1313,136350247157824),(1314,2531613),(1315,1391645272354037772),(1317,1860053722890649650),(1318,134702926586022),(1319,2793793),(1321,1153027618821677201),(1322,79171347292193),(1323,16710983766),(1324,633902378359595188227398795426),(1326,4686022494356415168544),(1328,3449141),(1329,876630),(1331,1148554259522642124),(1332,67704531934416691828269121),(1333,141295700901952),(1334,2941271),(1335,14020390286112150470763),(1336,3210012724991399206937),(1337,106115690905654),(1338,140200014823574),(1339,140200014921878),(1340,3416405),(1341,436900846606368848),(1345,572010484829167686),(1346,3579091736498885148704),(1347,127008962699430),(1348,4169401045560368242705),(1350,118210453495986),(1352,1720444885033402462),(1353,3449173),(1354,25692699239116720486719500),(1356,115465033918161135642271766),(1357,125908377051269),(1358,1720444885033402430),(1359,1108003718585311410),(1360,140200014946454),(1363,38386973832974677137874969),(1364,3137857),(1365,1108003718115508287),(1366,37726427264749947154101270990001396369246539841602),(1367,38387896273750158727315488),(1368,4686035991410395062301),(1369,38385793119740276106379296),(1370,1531393203801391157),(1371,18135842811238431550816268),(1372,1843224),(1373,1008859097451470873),(1374,1253404),(1376,38388006895679900456771609),(1377,169328482099236),(1378,136905774579798),(1379,756688860037677108),(1380,136904633532440),(1382,1116976830227316788),(1383,1153060608666992819),(1384,38385793097219529056239648),(1385,16980549716),(1388,262470492037476332793191841836),(1389,9408979020804116955332),(1390,631424986791600399434116333730),(1391,16980549684),(1395,968383332164452484),(1396,1107986125593690175),(1397,1148522370866495638),(1398,226505905651744),(1400,1148541612990840974),(1402,1107989974219931795),(1403,77078356138423477673042082),(1404,14093884491596093440062),(1405,38388006895683748143300637),(1406,1098981675453816980),(1407,1099010815733571789),(1408,3416373),(1410,2793781),(1411,42540468498610616544949466179386720444),(1412,1253462),(1413,255044968012293734397450125334),(1414,77380661380303427321823394),(1415,3210116308882340356121),(1417,37783433305411991298613273),(1418,1148522920622260386),(1419,139104933036225),(1420,4686036006804967432272),(1421,3579051200253008257049),(1422,3514709),(1423,140204377366732),(1424,229256563884092),(1425,1085473624411111560),(1427,3383655),(1428,1720444883154198590),(1430,8892344059559182352544),(1431,4612068869479248314397),(1432,1819512527466643500),(1433,9445872513900143747292),(1434,127005405552775),(1436,74356280566225577106915463),(1438,9445818447611515347106),(1439,34155954870289456265691158),(1442,1085473624411127944),(1443,3121461),(1444,563017027187785757),(1445,3121509),(1446,633902378470275652120437309614),(1448,77380661375799826956157078),(1449,11437553318590417354790),(1450,1855518784765788192),(1451,9482747966750613733440),(1453,4612235510912603635741),(1454,1711436586065731685),(1456,125909249728676),(1458,169330361204789),(1459,3449175),(1460,1148557008100139191),(1461,3137847),(1462,139102583947432),(1463,1121496924677243028),(1464,1098981675319574661),(1466,9298240007366002417800),(1467,1139514621721690274),(1468,9335034403677772824780),(1469,9076897086833086128283),(1470,1153061708849963198),(1471,4612235510913610252320),(1473,140200014946457),(1474,1589817399853654021),(1475,14093884498193834295375),(1476,11806488200064608370720),(1477,76473634987712128386293907),(1478,1396149973036736550),(1480,9076897063191639670932),(1481,3136315803644664659985),(1483,9408965514403885097150),(1484,3514711),(1485,479170744036687511012086748975743252226077),(1486,1878069768117198884),(1487,309519165997544756919495245870),(1489,25569189973),(1490,140204444647665),(1491,37782510923150869070585881),(1493,140754200477877),(1494,208915733127228),(1495,16711483416),(1497,1148544913740849359),(1498,20771337609743961784390301034488209425),(1499,8855464076159572877366),(1500,3579015145064824487953),(1501,4612235510914549776416),(1502,2398355985748044693536),(1503,68725181521973),(1504,1085498366040080493),(1506,140200551743650),(1507,1148555905367113890),(1510,9224227824150620070042),(1511,28412966863738020437475350),(1512,1121500773102297241),(1514,16711483476),(1515,136901412159542),(1516,139654687866964),(1518,841883855432596264896902201369),(1520,63144820480368886138476753365068382240),(1521,9298023808193461969043),(1522,140754200477925),(1523,841883855432524203454439358489),(1524,563017030879060036),(1525,73752924623181822760534101),(1526,22818021461),(1527,1711554783766814780),(1529,1098981675453816996),(1530,1139528367697477686),(1531,111225344864159682825822285),(1534,208923115102330),(1535,22817710099),(1536,9445881522749001416894),(1537,864790095776948309),(1540,563017030879060050),(1541,226507784814677),(1542,194069507047477),(1543,1031448573777313925),(1544,9482747976646218530880),(1545,1148522920622260288),(1546,176480005750844),(1547,108203030288100962167349295),(1549,34156139369260888378179616),(1551,1157562001888608368),(1553,118207298977924),(1554,15385147566807795408932),(1555,1098977826827509908),(1556,1139536614974136484),(1557,105559626096665),(1558,1720444882952634419),(1559,76775866424604137023455430),(1561,27985092690),(1562,13134644792563942072388),(1563,4685909891720541560857),(1564,11474446833129337110590),(1565,1585320401456832537),(1566,26297162157928486757777430),(1568,9445881518350417797303),(1570,1139543212245418148),(1571,4686035980413802307616),(1572,2398346971950310694934),(1573,1148553160883396798),(1574,1711436585461653587),(1576,11806479192864883712025),(1577,4612235505416387600413),(1578,1153054011731583152),(1579,13208364209916567248966),(1580,117107787350148),(1581,77378373754332164943773841),(1583,9408979020803177095330),(1584,77380587620358628872519861),(1585,14093884496544566927454),(1586,77380661434360918514974908),(1587,1121523316177813670),(1588,215421515034120604487434420228),(1589,1117010917370028164),(1591,633901773896676373164203933905),(1592,3136315805293932101640),(1593,169337474687012),(1594,58035006949893827085934615),(1595,382843353869525014),(1596,14020088513050473963580),(1598,74962403673992326500507782),(1601,1148550411634647255),(1602,1031445275242807444),(1603,11806479192864682352657),(1607,1107986125592977431),(1608,77078282337941328869294242),(1609,1711436585461194781),(1610,1022612829911044034013405044761),(1612,1148524020133937318),(1613,279808000370424893023302664236),(1614,9445872513900143747260),(1615,8855473099851636269140),(1617,9003042556540749947013),(1619,74357940935338842264133787),(1620,124807187701924),(1621,9445881510650816422063),(1622,124806717800596),(1623,9445881516150521987247),(1624,1121523316177797284),(1627,77380661402821424854696098),(1628,3689659573012676001796),(1629,1153054011597529264),(1630,138551351550127),(1631,4686035980413466574877),(1632,1108016912255041711),(1633,1107986125795221654),(1634,1711437685778686053),(1635,13208364209916567396390),(1637,76171182036763894597722162),(1638,9445881521098123124919),(1639,1153054009516753069),(1640,1107986125593821247),(1641,4686035998007800332320),(1642,1148524020133961878),(1643,572025877991956540),(1645,38387453493361539138453526),(1646,116558434312327),(1647,1121500773102297223),(1648,8523395679381877997718),(1649,27985092676),(1650,1139516821281816738),(1651,563012080190726176),(1652,51682885672982),(1653,981902929958592674),(1654,1135033556780195901),(1656,1121500773102297238),(1657,7121298999747663904913),(1658,14647012062339038109700),(1659,66498779337645340180627590),(1660,123314603042287727034376258),(1661,37176867309135595300978710),(1662,136347830951989),(1663,1116998822943662096),(1664,572010485097414688),(1665,1396149973036507155),(1666,436893146467737622),(1667,1117010918041362486),(1668,1585336894333083680),(1669,32040297760945562395926534),(1670,4685909895568832315424),(1672,8191210140627239051399),(1673,140204712845505),(1674,77077913330981370322059426),(1675,5172638446277990141194655717916862),(1676,4612172460519766794272),(1677,14094708658021262041135),(1678,9445872508951536042180),(1679,1585329197751574560),(1680,77077913330979720920457388),(1681,14020097521898996146236),(1682,139104932995303),(1683,25502392427),(1684,12987016794579310878752),(1685,208915598377019),(1686,208915598368797),(1687,136353871487108),(1688,1720444884831576111),(1689,102762605831897403118108676),(1690,1720444882952527919),(1691,20937633108370245921905885530626293826),(1692,519972560380954584605239971059814409551916),(1693,1153061709319749815),(1694,9408965510005369061569),(1695,1396146124343336982),(1696,208915598417979),(1697,13134568226422474448964),(1699,1135043459767762994),(1702,210015244607582),(1704,140754200461495),(1705,115465402853049207104331808),(1706,1148557009375109293),(1708,118209782268051),(1709,1144046262788145343),(1710,38386973864499874327928857),(1711,235847391846422),(1712,33852911673054519103692804),(1713,1720444884026376251),(1714,16644120592),(1715,954846144130785364),(1716,981902380337037398),(1717,57733181517058012800630920),(1718,9408947493957323702462),(1719,2398355985746635202582),(1720,10478115467770187718682),(1721,77078097884006443927306402),(1722,4612235510914549817373),(1723,37783433336941040001228877),(1725,136355616866513),(1726,136349240860804),(1729,1080990917517787268),(1730,139104865665236),(1732,1387164214124494853),(1733,208915598630972),(1734,122408425186410819356295234),(1735,119688342092277903713206338),(1736,1387177408264028189),(1737,140202162446514),(1738,1099004218327728261),(1739,1585320400316006417),(1741,846776246755074181),(1742,3579091732647238639624),(1743,314473646274561299195126587417),(1744,959366236432547868),(1746,7748727257969004527485739950465046),(1747,19647332235249081641074710),(1749,135805055565988),(1750,208919893876844),(1751,16912449560),(1752,436900846606368800),(1754,1143998428126150782),(1755,140202162446517),(1756,16912687228),(1762,37782769240641937435402317),(1763,3456759802610970293228846808983953707041439748),(1764,7674638256168252850309),(1768,186923755413509),(1769,74356280534697629862477956),(1771,14020088513050138124341),(1772,981902380739747991),(1773,37783433354953239218593817),(1774,1585320401457127453),(1777,3579091736498884837398),(1779,4612122919273859874848),(1780,37782510954692559136620573),(1783,81304430810679363213336642),(1784,15089778950056423038980),(1785,3136315823437887479837),(1787,202866405539872),(1790,37782510954693659118010390),(1791,3456787025699210412184038061023333265229160470),(1797,1585329197751148561),(1798,959366237707739270),(1800,139104933036273),(1805,1121527164602982497),(1806,124826092322162295106363431),(1808,136902083084312),(1809,1148557009912316094),(1812,13134590746619634556964),(1813,436899197472735254),(1815,12617964804669589348377),(1817,3579051193653321211926),(1818,1585320400517308441),(1819,1261061226339966998),(1824,9445881516150320775343),(1827,140203236540623),(1828,572010484829167648),(1830,130857387704535),(1832,108207346853236357722587203),(1833,1153061708313141438),(1834,1153061708514320574),(1836,1787984030600568836),(1839,226503422287922),(1840,20937876497282467058431013957122039833),(1841,21542641732),(1844,9076798001593970114695),(1846,140754200354997),(1850,12987016787982039588881),(1853,11806208975238779346969),(1855,77380144857966262831538351),(1858,11437553318590417379350),(1859,93696436884977388666396697),(1861,11806353092076257116189),(1865,1148557009375502556),(1868,1031424932129833108),(1869,68725181481011),(1870,1035927981732978822),(1872,8486322021958314688646),(1879,1144046262788145329),(1880,4868370109736605151514842136494226),(1881,1040435979809603750),(1883,2576128490155799620174094440783916),(1884,4686036004055785652256),(1886,14905446628856040955950),(1888,12885581888),(1889,4686036005155297280032),(1891,1148541614467588258),(1896,1711436586065240093),(1897,1711437685778194461),(1898,720660063086346385),(1899,131957436235919),(1901,572010484829167638),(1905,129757741351049),(1908,13577312602188096593959),(1909,115457101809203891151839319),(1911,1711436586065338413),(1914,14093884498193632993367),(1915,1720444884026613847),(1916,2576128491667288936085707345477676),(1918,1148544910854865062),(1919,1022438075987951764),(1921,139104932995255),(1925,38387564200851427920691238),(1926,2435051291319650533380),(1929,32038674285319895036256262),(1934,14093884489946423287870),(1935,136905774579814),(1944,9445872508951535943856),(1947,14161494171),(1949,119687567288493311217205314),(1954,11437373172956055117849),(1964,1085493417432424612),(1966,14093884498193834369086),(1968,1085493417432424617),(1970,13134550210374361653293),(1974,9408663730893022838934),(1975,15089914069593136472110),(1977,135802303979684),(1983,119860593524904),(1989,13134550211474074664996),(1994,1085469776657326242),(1996,1031427681043259561),(1998,105015642783906),(2003,1932095923027591238),(2006,11806425149670295044143),(2010,869299743725289634),(2018,104465886945415),(2024,8449478080004202184840),(2026,1008906931979452512),(2031,32038895686787773938122796),(2033,9335137974922853712048),(2036,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eea380c49f11bd 0x1c1636c80071a4a 0x112383c49f102d 0x28c3dd816f0cee) (w 0x127c0dd800d0e0a 0x3455381a682df 0x5bc0dd86d905ae 0x1c1c05c81a682df)) (q (w 0x6ec36c84690e0a 0x28c0b7849f1266 0x235a0b7c00d05ae 0x19de01980451142) (w 0x19dc0aa8ce70899 0x6ec0b786790b9e 0x2e400682d70902 0x2e600682d70376))) (q (q (w 0x2224254810f10fd 0xccc2d58b9e821f 0x81c4ff8a5d0662 0x197408781491c56) (w 0x2e45d581a709be 0xaa4489864701c2 0x5bc01982d7001a 0x6143ef40b98376)) (q (w 0x1d4131815d0886 0x144c41e843106c2 0x52440e87d11c16 0x127c4c38881198a) (w 0x19a405c83c505ae 0xcc5d586990dc2 0x173c0dd85070c8e 0x2f9a087c67902de)))) (q (q (q (w 0x10dc219871b1526 0x1a143c4881f1032 0x262c4c385dd0af6 0x44424f8c2b12e2) (w 0xb5c334810f008a 0x5bc33c80330c6e 0x1c0405c84a90376 0x127c4b840b98172)) (q (w 0x175c69c410f8952 0x2e243508245047e 0xcb46848d1f0a26 0x1df4154891302aa) (w 0x1c1a1e2c8250f96 0xdee05c846906f6 0x363c5f38cf513ed 0x11b430782a91226))) (q (q (w 0x11cc686839309c2 0x1d403289871ba2 0x29e404a883d06f6 0x1ad402283c5065a) (w 0x554006816f14ae 0x191c01985a11266 0x2e42348707000e 0x39b416b81bb093e)) (q (w 0x69c0dd416f8066 0xdee16b816f021e 0x28b21e2c4a91301 0xf141bd85c10ada) (w 0x40c006816f021e 0x2e605c81bb05ae 0x20ca0b7c4a90e0d 0x388c1928bbd05ee))))) (q (q (q (q (w 0x6ee00680b904de 0x135c419888b0a1d 0xb5c0aa80b90376 0x2e414481c11266) (w 0x15cc24f82d70206 0xa240e0810f0952 0x11416b81030172 0xdee25789848377)) (q (w 0x40c05c82890382 0x6ec24f83c585ae 0x11360a482688377 0x15cc50b815f1265) (w 0x32c40bc8ac30eae 0x343238c2f0792 0x135c2d181bb0d32 0x7041e28e1b085a))) (q (q (w 0xb5c081849f0a36 0x2cca0afc0b90512 0x19b4261815f0d92 0x386c0e0842d1ad2) (w 0x127c28d88c5078a 0x2e414482d70206 0x5041a7813c82bf 0x5e4561875f0e32)) (q (w 0x356c1e482371962 0x19b405f8c2f0b96 0x3415486471ad2 0x1a640e084a90c62) (w 0x23141e28e1b0376 0x127c692815f0a36 0x2e414482d70206 0x50c68f8be6817f)))) (q (q (q (w 0xad419280d7027e 0x1c6458e87d1171a 0x9bc3ab875f13e6 0xad41928870846f) (w 0x1d921a7c26f171a 0x7ac653834f19c6 0x5e46588c290722 0x319c0ce82370526)) (q (w 0x104c1dc842f0b8e 0x57c69287bb017e 0x9bc323851b1c36 0x43c52b84a90c62) (w 0xf140e088b1001a 0xa2416b8103093e 0x8f43a240bf8172 0x36406e8cf51e1a))) (q (q (w 0x38dc5c482e9021a 0x7dc2b9893302aa 0x1dec34b82931b12 0x1da44f98b010e32) (w 0x9bc15489130eca 0xa240e08987001a 0x57e16b81030172 0x29e438b87d104d1)) (q (w 0x2e243be877f0f06 0x340c06e8839042a 0x5541968e8516a6 0x14f46c485731266) (w 0x3413782a91226 0x2e414481c1130e 0x15da0fbc2d70206 0xba45c482f51a36)))))) (q (q (q (q (q (w 0x5541968b5306ce 0x15cc499421584de 0x3429e80dd042a 0x2c043be8757142e) (w 0xf1405f815f03ee 0x295c08781bb093e 0x40c05c82890382 0x524419421585ae)) (q (w 0x1d7c38c8215020e 0xf1405f815f03ee 0x295c08781bb093e 0x2e414481c10952) (w 0x17fa05fc2d70206 0xe9a0afc4cb09a2 0x2efc4b841bb850a 0x86c021857683ef))) (q (q (w 0x1dac38d8a110212 0x30f418182f10f7e 0x384229854d0916 0x9bc4c2899b12e6) (w 0x27cc49e8c948087 0x9bc2a686970eae 0x302c0888a2c8213 0x197433d82f9008a)) (q (w 0x1d944f9875514e2 0xed430b85170566 0x12241d6841b0aba 0x9bc323853d0916) (w 0x67405c80bf02de 0x11600682d701c2 0x1a5c0be82f10aed 0x1bfc7a2821b0526)))) (q (q (q (w 0x14f402287bf0ed6 0x2e405f816f04de 0x1d52088c00d05ae 0x69c32e8ef50b1a) (w 0x38bc3db8b991056 0xb5c137853d0086 0x5bc24f84a9095e 0x10e00680b9017e)) (q (w 0x11408884770f6d 0x3415480430096 0x20f2021c0b90512 0x2b0c705817906c2) (w 0x28c37f87cb008b 0x11b449987b314f2 0x26144b888df177e 0x12a425782d7001a))) (q (q (w 0x2e405f816f093e 0x25cc26f81a68097 0xad45e787651866 0x9bc02580e10086) (w 0x12bc16b800d0172 0x1f4402240438952 0x2d7440f881d0dfe 0x237c5df89330146)) (q (w 0xb5c006898512e2 0x127c25484af0172 0x10c30380bf02de 0xb9c511883a808b) (w 0xc940518c791cea 0x2b0451688130f92 0x69c101831b09be 0x114229897311ba))))) (q (q (q (q (w 0xb5c00680430c0e 0x2fc0b784a9095e 0xad40ce85548087 0x20b4413876b16ce) (w 0x69c2d184df1dea 0x9bc4b989751c36 0x5bc25484af0172 0xb5c0708043017e)) (q (w 0x158c0234045801a 0xbc43a28be50f22 0xad410d81090606 0x265c1b88b0f0a36) (w 0x114052899b11c2 0x9bc323853d01c2 0x5bc25782d7001a 0x11602180b9017e))) (q (q (w 0x19f2023c49f1102 0x2c7440f84730ec6 0x5e4149875f0dfe 0x18cc006826f17d6) (w 0x25c402189870a36 0x5bc24f80b90952 0x1144b88bed017e 0x11c6c8875f163a)) (q (w 0x9bc254849f02de 0x3605f800d0172 0xc1433f8b470d2d 0x1161828a708087) (w 0x11e1968c391d0d 0x286c40984371559 0x16942bd856116ba 0x197423a865d0a32)))) (q (q (q (w 0x15fc0be89ec8097 0x2fdc3c740b9848a 0x285c3fe86a1017f 0x8140c94109964e) (w 0x5f60fa8dc88223 0x1ca0c9cc5f0065 0x114c5c941a78b9e 0x12a419b88dc83eb)) (q (w 0x23ac25788e10e02 0xe044774215834e 0x22841a64215842a 0x854478800711de) (w 0x331210ac70117aa 0x2972025c04b1432 0x52466d421b8c0e 0x213a11bc4df01c2))) (q (q (w 0xca11ecac7106a 0x140c047426996e2 0xad661d8874811f 0x48e4f28eb70245) (w 0x175216bcd8b17c1 0x39fc35542e98cf2 0x140435242f58b7e 0x8544bd88d68637)) (q (w 0xd3e2408700869b 0x2bc02080211e19 0x4c40968107021a 0x1d821b8c71b0e5e) (w 0xe0646a80d71542 0x1f4441a81071876 0x237c3bf87830e2e 0x1f5426e8c3a874f))))))) (q (q (q (q (q (q (w 0x38ac38d81f115b2 0x23540708327047a 0xdb4192821719be 0x21d403883a706ce) (w 0xba45638e0d109e 0x85446b88e711b2 0x7c6019846911be 0x38446a864b1721)) (q (w 0xb1c15a43b581ae 0xcc1fa81f1076a 0x85446b81550c6a 0x2bf446a42b591be) (w 0x23ac2e489c7197a 0xc9435986ad0d7a 0x239c2ea88db06ce 0x191410a88d7001a))) (q (q (w 0x236426e874f07c2 0x18d41da8e2b11ce 0x1d8410a88d702aa 0xfd40f882b509ae) (w 0x127c46f803311de 0xed408342b58372 0x1dfc38b81b902aa 0x23bc01981f1056a)) (q (w 0x237c1fa821511ae 0x1baa15ac635093e 0x37c06d8f3b0042 0x41c0868c3b0262) (w 0xf3438a87cb0e5a 0x148c38a42c78a46 0xb1c43a43b985f2 0xfd447388d902aa)))) (q (q (q (w 0xf1610a88d705f2 0x136426e81f30711 0x3774098812d042e 0x1f2c396836706da) (w 0xbe429183cd0efa 0x237c1e281b88713 0xad624f88ef056a 0x41c50283810a1d)) (q (w 0x1ecc38d81551806 0x235c50a8a790f96 0x21d21c0c8df042a 0x1e1446c847904c2) (w 0x277458e881d0f66 0x239422987a913e2 0x285453c87cb001a 0x25ec46f821511ae))) (q (q (w 0x23bc24f82b511ba 0x90a130c21511ae 0x277443a85d5029e 0x1e144f887cb103a) (w 0x1ecc3d48a79163a 0x23bc46c8453142a 0x85446b800d11ca 0x144c1fd81308487)) (q (w 0x148c1e687cb0e5a 0xba443a814f0712 0x239c46c8243158e 0x128c10a88d711de) (w 0xad667880328487 0x235435e86750479 0xd9c1928cf116fa 0xcc0f883a707b2))))) (q (q (q (q (w 0xba446f88d702aa 0x21d425c8645042a 0x207a1c4c38111ba 0x1f2c1e58d9706e2) (w 0x148c1ec83718efa 0x12e443a8389058e 0x235c0aa88e711b2 0xe2610a82e911be)) (q (w 0xb1c29183db06e1 0x236443a837182aa 0xb721e2c41311ce 0x49c11e86750d7a) (w 0xc94678814111aa 0x21d404983a706ce 0x7c470680c707b6 0x104c28183c50066))) (q (q (w 0x235c0aa83891efe 0xe0446e82e911be 0x7c2049c645042a 0xdc4098851307f6) (w 0x235c0aa88e711b2 0xe0446e82e911be 0x1f5438a8729042a 0x7c41ec88750e36)) (q (w 0xe0446e88d70772 0x334c47841f1842a 0x41c06b8093047b 0x55446f82e903e2) (w 0x213c1a7821511ae 0x24e13088ef0486 0x7c621b85810f11 0x90e72a8b7d1efd)))) (q (q (q (w 0x2a1213fc27f0065 0x197c5dd42dd9bce 0x161421c878885d3 0xe0635e8e54869f) (w 0x235c1da85b517a9 0xe2631b88df042a 0x235c1928bd10611 0x9547454309842a)) (q (w 0x235c47887610612 0xe245d74255842a 0x107c46a43098066 0x1af4121832506ae) (w 0x8f410a88d70c8a 0x21d446f88eb0612 0x159c50c8ed2847b 0x148c3e58ddc8487))) (q (q (w 0x8542ea88d70613 0x6e21c4c8ef10ea 0x13744fe88dd06e2 0x235c47388d90712) (w 0x8542ea887511be 0x23720dcc8ef093e 0x13740854371895a 0x11b46d884790f66)) (q (w 0x23541b8845303e2 0x239c46c82551706 0xcc46f821511ae 0x1f5469486848217) (w 0x41c38a871b13f6 0x42c42783b51892 0x8f40dc80330c6e 0x237c1a688750baa)))))) (q (q (q (q (q (w 0x23bc1308093093e 0xca049c21511ae 0x18245de410b9022 0xbdc5ad814f0373) (w 0x8f61ab8b7c842b 0x37406c80210de1 0x271c083810d0262 0x51c3c2871b0e5e)) (q (w 0x1ecc40f8bee84ab 0x8fc16781d684c3 0x339c12a8c5106ce 0x51c397812d0f0a) (w 0x1cbc098425585fe 0x614019434d84c2 0xa7e14f8032830b 0xca151c2a30065))) (q (q (w 0xa8401942a7854e 0xc3618680328543 0xca189c3130065 0xa9401940cb8196) (w 0xa7614e8032854b 0xca062c0c50065 0x32401940c7818e 0x33606680328193)) (q (w 0xca1b8c6370065 0x190401943898c86 0x62e0c58032874f 0xca13dc27b0065) (w 0x9f401942998532 0xc46188803284fb 0xca0c6c18d0065 0x65401941918322)))) (q (q (q (w 0x66e144819a832b 0xca18ec2890639 0xc64019429b8536 0xed651080328633) (w 0xca1e2cbf30065 0x2e4401943d98d62 0x107e5b780328827 0xca170c2e10065)) (q (w 0x2e0c019447799aa 0x12e661380328947 0xca28bcb770065 0x330c019454d98fa) (w 0x158e62d80328aab 0xca2b6cca90065 0xa241904573995a 0x15de68380328643))) (q (q (w 0xca2bfcc610065 0x3684019458d9aaa 0x8e611c80328b43 0xca2e3ccdf0065) (w 0x227401945cb9b6e 0x175e37b80328bab 0xca2ffc2890c31 0x33dc01946199d32)) (q (w 0x18de3e280328c67 0x34a320c8a10065 0x3dcc01940d38512 0x191e4af80328c87) (w 0xca334cd210065 0x17dc019467595ee 0x19de7e880328bef 0xca33dcf990065))))) (q (q (q (q (w 0x277c019406580ca 0x19fe46780328cfb 0xca0e0c2890381 0x9cc01940f181e2) (w 0x11fe144847e84e7 0xca352ca9b0065 0x20401946b1965a 0x33e14480ce8103)) (q (w 0xca35ac8b90065 0xa246a3405380a6 0x1bde3ce80328db3 0xca144c28914dd) (w 0x2dc019417382e6 0xcee19d8032816f 0xca380cd9b0065 0x110c019421d843a))) (q (q (w 0x153e2a780328887 0xca133c2670065 0x1cf401943a38746 0xac615880328e0b) (w 0xca0b4c1690065 0x344bb403386a2 0x146c6ca435192fe 0x1c3e3a787368e0f)) (q (w 0xece28c85a50765 0x1cce07c80f30fe5 0x264c39bc65d1691 0x294c1b0473b8d9a) (w 0xc045c28dc686c3 0x1dac50b813305de 0x1f543e487cf181a 0x43c1b0883d1c16)))) (q (q (q (w 0x1cec0a4894b1316 0x262446f826f1102 0x4ce56280a3001a 0x43c06c84570f79) (w 0xdec44081490266 0x68411f8ad08267 0x129424d8d84847f 0x9f4317436193ae)) (q (w 0x33042e4437b8ce6 0xb601685408e77 0x7ea39ec5730a6d 0x101442c41fb85da) (w 0x2d2c23847418986 0x181c6ba44719a86 0x1d8618a893e8eb3 0x193c33884f70d51))) (q (q (w 0x1d8e2a589b489ef 0x35c203fc00700fd 0x1aec16945098a12 0x2c0453c8ab485a7) (w 0x1e3e38d811e8ef3 0x1c8c09085090a25 0x340c270879515b2 0x1ca44f982871a7e)) (q (w 0xbec17587150e26 0x252c4c58d6f1c6e 0x1e3c4168b290faa 0x1654196888102aa) (w 0x2202143c32d1102 0x63429a450985ee 0x94e36282528b2b 0x3e2a1d5c4030755)))))))) (q (q (q (q (q (q (q (w 0x9fc15044038fba 0x24cc03989908e47 0x584358479d931e 0x21e4182892882c3) (w 0x1e9e18285228d63 0x1354214858b06b5 0xd9406781a286b7 0x3d8425581771f6a)) (q (w 0xeea0d1c2650742 0x16e42ff838d0882 0xd961d0817708be 0xd6a1ddc4a911d9) (w 0x1b1443b435b8996 0x134164442984ca 0x2ce2027c3d7009e 0x64429a405580aa))) (q (q (w 0x36940e341918b1e 0x137c070836f07ce 0x1aca0e3ca1713e2 0xd6a164ca590bd6) (w 0x1adc74985f9085a 0xe842c5869f15b6 0x187c6b6435b894a 0xd921f3c50306df)) (q (w 0xc745e6436588ba 0x130c2628d1515ba 0x13a18ecb150ce2 0x6440bb8f9d00aa) (w 0x2d8431583a11b56 0x80c5e289d8809f 0x1541a3894080ab 0x64425289a102ee)))) (q (q (q (w 0x12a44c889270742 0x1562348a35092e 0x117647680670ced 0x1c52262c4a902ee) (w 0x153c1738e371642 0x131451685350af2 0x28d4027892701c2 0x264425289a108d2)) (q (w 0x13e1d084970952 0x99c16c8fe90bad 0x3fa216cc67912ce 0xa9e37b82a70d4a) (w 0x18ac262c0c70545 0x153c35289668a9f 0x2d84254863f009e 0x21e04383a2809f))) (q (q (w 0x1d043548cd313b1 0x99c06382e71dfe 0x2502133c62512ce 0x1aac4ec820308ba) (w 0x5dc493826700aa 0x125c4c88dab0c7e 0x14d42f885ed0c4a 0x11a451a884302a6)) (q (w 0x21c25284a91342 0x13c227844107aa 0xe840c88b610c52 0x99e4b188ec80ab) (w 0x15413382a705b1 0x113c1ea85f5010e 0x2d8429a8629009e 0x12a431f81771b56))))) (q (q (q (q (w 0x23b2027c3a10322 0x12a40278055831a 0x162c2ca88ec809f 0x12a41d0804f13ae) (w 0x32744d58a32809f 0x143c3ea86ff18e6 0xd6c0a489d909be 0x5e4220888f0c4a)) (q (w 0x162c62283530a62 0x11a451a83a10c7e 0x12a44c884a51342 0xb22043c04f092e) (w 0x15c4287832509ae 0x20744ec87850fa2 0x5540de8cd3103e 0x11aa0c8c57905f2))) (q (q (w 0x1b146b986ab0986 0x2c4c44741bd867e 0x99e4ec865d09be 0x163c0c88941037a) (w 0x23e45b085350c4a 0x28d41d081771b56 0x264425289a108d2 0x12a404389d7092e)) (q (w 0x11449341bd809e 0x1ab4666888f064a 0x251c30f86250e82 0x163c0ff85310c06) (w 0x99c36283a10c7e 0x13c04389d7037a 0x12944d084971322 0x1162548469146a)))) (q (q (q (w 0xc744478ba7124d 0x10a447641ff93ae 0x99c02281ff09aa 0x26842348a3502ee) (w 0x13c24b8991094a 0x116254808713ae 0x207c37f881b111d 0x137426c851317c2)) (q (w 0x2e741e8877d0f96 0x11451682f902aa 0x21c4eb81bd02f2 0x26844b28469146a) (w 0x125c2548991094a 0x1b4c4934045809e 0x28d40aa84971322 0xbe425284a91342))) (q (q (w 0x21e2348a2d009e 0xaaa0decb9d009d 0x88440d86ff103e 0xaa40de877d111e) (w 0x13c4e282f9010e 0x11a451a8a2d02aa 0x21e25284a91342 0x3fa41b3832505c9)) (q (w 0x278c01b877d124e 0x276477f8b010832 0x3a4c298863b1376 0x21c4eb858b0382) (w 0xe8431f8a2d02aa 0x26842348a350956 0x125c2548991094a 0xde0bc8045009e)))))) (q (q (q (q (q (w 0x2762043c6d11a39 0x223c06782211eda 0x1d7c38c84a6819f 0x74408341bd852e) (w 0x1d7c4f987191e8a 0x6f414982e70eae 0x33c49380e104de 0x5dc43b8365190a)) (q (w 0x26842348a350956 0x5e424b8991094a 0x12a4022808713ae 0x63c1d08f61009e) (w 0x99a067c03704ca 0x11a451a80cf0d8a 0x125c4c884a51342 0xdc04389d7009e))) (q (q (w 0x23b425483a1008a 0x119c51a40378952 0x129425489a108d2 0x5dc0c88a2c810f) (w 0x12944d08469146a 0x36ac02784971322 0x18942548c4513ae 0xdc5b085350b1e)) (q (w 0x68c02740cf8742 0x1145b08eff1b56 0x1161dd83a1006e 0x1144938cfd0da5) (w 0x13c2348a35019e 0x31144eb84971322 0x21c1d080370952 0x11625289a0806f)))) (q (q (q (w 0x13e4f88a171531 0x12ac43584670089 0x21ac7058d64810f 0x1f5401b89d10956) (w 0x16c043810d0e36 0x2642067c4ab10d6 0x1bdc15f4191892e 0x33e06780448347)) (q (w 0x33c0bb867711d9 0x1e0c3ea8b9a837b 0x1c6438d84d903a3 0x2cfc08384d3111e) (w 0x21c4e2896501c2 0x6f44a0803713a2 0x12944d084971322 0x36aa0dec4ab10d6))) (q (q (w 0x249c13d8dd300aa 0x2c1e089bb037a 0xeb41d081770026 0x3bfc22f817280ab) (w 0x5dc02a86370c66 0x2dd202ac0370742 0xe842ca8065080e 0xe841eb88ed006e)) (q (w 0x2dd202ac055019e 0x23b42ca8065081a 0x33c01b83a100aa 0x137c2d28ec280ab) (w 0xc140f882c682e7 0x27144358965111e 0xdc04389d713a2 0x11424b899100aa))))) (q (q (q (q (w 0x315c24341bd8956 0x169c1d789f1164e 0x21c41041ff89ba 0xd0c37d4221808a) (w 0xb9c17b894104c6 0x99c523829684cf 0x8c010805f1086 0x884502810d124e)) (q (w 0x154435888f11da 0x4b2110c4ab010e 0xa9e2878267947e 0x2c044f98689052d) (w 0x36ac38a871302f2 0x9bc070883513f2 0x1aec1a589270d5a 0x19ac4e2835d16d2))) (q (q (w 0x1c6c0e842ab93b2 0xa5a0e8c8350e32 0x1ca45808129004e 0x8c0108ab68253) (w 0x46c0948715021a 0x1d241ab8ed70282 0xbdc0e889271fd2 0x7c4e289651282)) (q (w 0xdc1d082ab13a2 0x21ac02a81c1010e 0x136426e84d70956 0x88426f89d90cd6) (w 0x64444781bd008a 0x25040e889268253 0x276433588410e92 0xeb421580bb09be)))) (q (q (q (w 0x27d20e8c9c512ca 0x223c71581d1019e 0x7044dd8b3f06a6 0x1140de84971322) (w 0x12ac435808700aa 0x2a620e8c03713a2 0x3412110c4df0b4a 0x11404381d10862)) (q (w 0x223a0e8c4ab10d6 0x6f402a83a10556 0x21ac02284971322 0xa5a155c0870956) (w 0x347c17b879b1cb2 0xaac4a0835f111e 0x4a44e289650a3e 0x26ec01b89d1167e))) (q (q (w 0x1c643c187151602 0x27c41d4871b0faa 0x11404381070e26 0x6f402a81c101ae) (w 0x125c4c884ab10d6 0x1c4c4f88a170442 0x27440228087020e 0x26440e089bb006e)) (q (w 0x21ac0de8055092e 0x31a2110c0d70956 0x41c086880f01be 0x25944a0888f05ee) (w 0x21ac0948055010e 0x274424b89910956 0xaae389877b006e 0x249c5b4816713b1))))))) (q (q (q (q (q (q (w 0x21ac0de8087140a 0x11424b89910956 0x59e15587c90e26 0x1e6c2f284010255) (w 0x34d44ee872f0ffa 0x181c25f87d50f9e 0x318c28782d119f2 0x276426f85a51dee)) (q (w 0x249c3bb872116d2 0x11f437880090dd6 0x259406f80db01c2 0x13a155c35d138a) (w 0x249a163c4df0b4a 0x29045b482e71186 0xaac0e882c713b2 0x4a4043863f111e))) (q (q (w 0x26ec01b89d1008a 0x21ac0de80550382 0x27c424b89910956 0x1c3a0e8c167142e) (w 0x2c043ea82971a3e 0x312438a871b048a 0xea444782f7023e 0x26ec59f816713e2)) (q (w 0x7444a081bd0382 0x11409484971322 0x21ac4e2808700aa 0xdc4e889650956) (w 0x99c68f42ab8a3e 0x1860308d9c84cf 0xbdc1338f3b054d 0x25044e28965111e)))) (q (q (q (w 0xd5c76b81410236 0xdc4e8866b0e92 0x1540e08045010e 0x1bac0e88221037a) (w 0x4a406d80e1124e 0x264415580df12ca 0x46e255886b092e 0x12dc77b84cf0f05)) (q (w 0x276426f82218b4a 0x36c23e86f10236 0x7444a082ab01be 0x27144b28167142e) (w 0x27440228129010e 0x26440e089bb006e 0x21ac0de8055092e 0x2d944ee411b8956))) (q (q (w 0x2c7c1fa83df13c6 0x14443ea86ff1282 0x4a422d86f519f2 0x1540e089bb141a) (w 0x21ac4e28965037a 0x274424b89910956 0x135c0228087006e 0x107403041678236)) (q (w 0x18421889f480c3 0x116424383ad13c6 0x250411089d902ce 0x27440678087138a) (w 0x1bc437a8a17006e 0x4a422d86e50e06 0x26ec4f88a0d12ca 0x135c0de80550382))))) (q (q (q (q (w 0x11424b89910236 0x284a030c4ab10d6 0x151427d815f08fe 0x288c228415f8d76) (w 0x33941eb88ed084a 0x121c19a83ad0426 0x181c332832501c2 0x16946318f1d009e)) (q (w 0x264428389d907ca 0x285c4f884d713a2 0x57c493416786ba 0x143c3ea871b140a) (w 0x1bac3b9806102ce 0x5dc4f88a0d08b6 0x33c04389650742 0x26ec01b80450252))) (q (q (w 0x21ac0de80550382 0x135c24b89910956 0x46c26b8aed0236 0x28d202ac087008a) (w 0x127c47640618832 0x23b40498322810f 0x21e1dd808716da 0x3a2a049c25504c1)) (q (w 0x46e73180cf865a 0x2f9a094c77d02c9 0x1fa0afc47307ee 0xbe416b4165855a) (w 0x27c1b64167882e 0x114c4dc409d813a 0x5de53c8bdc813f 0x129424d84af1b09)))) (q (q (q (w 0x886125808683a3 0xc6a125c84b09fd 0x100c3d742558c9e 0xa9e6b582c084cf) (w 0x21a0c4c189010d 0x6cc04342ab8cf6 0x13bc1ca80868367 0xb264fe8848855b)) (q (w 0xb4606c80dd0dc9 0xb5e4c180071329 0x144a16cc26f0db1 0x20f218dc43b029a) (w 0x1ef218ec83b000e 0x19f44ca43238c1e 0x27cc19182b3065a 0xace0a3811f0e26))) (q (q (w 0x9344c780950639 0x21c0c681c51f2a 0xc44458819d055e 0x20cc2a586230566) (w 0x9364b88b090fda 0x2acc1b3860f0891 0xabe196815505ce 0x363c3ee83930a5d)) (q (w 0x13846998cf50f5e 0x1f7429742b381ba 0xc766e883970f5e 0x15e418e82b3050d) (w 0xcb4686868f02f2 0x664275861d0c86 0x252c4c585190a12 0x24640aa86c90c62)))))) (q (q (q (q (q (w 0x25c400689891e06 0x2614584885d0952 0x35a2159c2e7095e 0x189433681db1016) (w 0xb9c1598987193a 0x76e04386c90c62 0x4c423980211971 0x3643968b1d021a)) (q (w 0x154c3af871501ba 0x5540cc86970ef2 0x1d6c1c8811a8567 0x2614159861f158a) (w 0x147c4b88b0910ba 0x12bc364858b1102 0x76c2548f031232 0xe4c1cb83168567))) (q (q (w 0xcb408d8d0d1ade 0x1d741b1411b82aa 0x1bc4786809700fa 0x2c7408681311ba2) (w 0x1c5406e80d90e5a 0x1de42a9875f0efa 0x46c4ca867d0d2e 0x5544a5898b1102)) (q (w 0x2c2442e8f031232 0x261c0ed84af130a 0x76e25489710566 0x24ca099c1331231) (w 0x1ce2e781db00e6 0x261a0edc21b1b61 0x246408d82af049a 0x25c425789851aa2)))) (q (q (q (w 0x2174318894b1316 0xb9c04489951612 0x15fc0c686428437 0x24cc10d8880855f) (w 0x1cc0cc82af0a96 0x1cca10dc4a9010e 0xcb448c82b50216 0xc3c15a42af864a)) (q (w 0xc3e7ce82b38b8e 0x24641ec810b030a 0xa1c4ca43179162 0x2243658985062e) (w 0x2c2442e8073010e 0xa1e10d86cd1266 0x9143fc8bf715b1 0x7941fe89ed0fb2))) (q (q (w 0x16945948d630d42 0x20f20f2c5610a32 0x1f9408084ff00c6 0x1f4421040638f0a) (w 0x262c413882b0fca 0x14640aa85a51296 0x14da080c98f0ac2 0x634032856d07a6)) (q (w 0xbc75040658c62 0x9fc25480d10016 0x8fc0f28179053e 0x262c080869d0c12) (w 0xabc0aa85a51296 0x2624584885d0552 0x18a080c98f001a 0x1e644168827035a))))) (q (q (q (q (w 0x5e40c5827f03ca 0x9cc14e82a10426 0x35c03289870202 0x262c1578317050e) (w 0x262431888b11296 0x263c584885d001a 0x21c044899500e6 0x1b2c4c286cd1266)) (q (w 0x2aa40f240638436 0x1552032c32d1cf6 0x19448c864b0e66 0x262c0bc818d130e) (w 0x265400689891296 0x2614584885d1266 0x196440821305ce 0x14cc4c38561017d))) (q (q (w 0x2c9c50b87fd0d42 0x39ec302877b0f02 0x15cc48c832d1b3e 0x16944a5898b083e) (w 0x2c2442e800d1312 0x1960c58064817f 0x39ec3bd81090f01 0x158428c85a5065a)) (q (w 0x93423d85348203 0x40430489871566 0x16944a5898b1b3e 0x21740aa800d1312) (w 0x220403280bf1612 0xb9c34588b10a2e 0x24cc365898500c6 0x2244ca821b0d9a)))) (q (q (q (w 0x18c4039898f010e 0xc3c01782a68203 0x40448c864b0356 0x220403280bf0532) (w 0xb9c34583190a2e 0x1b2c499898500c6 0x18c4458821b0d9a 0x26540438073131e)) (q (w 0x347c09440638112 0x25c4445877903b6 0x16944a5898b0952 0x21740aa800d1312) (w 0x354409940659612 0x217431886cd0cb2 0x220205fc0631612 0x24cc257898500ca))) (q (q (w 0x2244ca8063017e 0x33e2032c073131e 0x142403240739ede 0x18e03180bf1266) (w 0x21a032c18b010d 0x152c15040bf839a 0x614043410195be 0x4a60da80868213)) (q (w 0xa82099c18d010d 0xa8a0c6c6170c56 0x1c020f2c0c504fe 0x3143914195832a) (w 0x70e0e180868437 0x21a0d7c1af010d 0xd2c34282e71446 0xc6c4218b1d103a))))))))) (q (q (q (q (q (q (q (q (w 0x2c2450a8a790f96 0x259c4a68d10847f 0xe9c2a0821b032a 0x15ec5cf89af0426) (w 0x34b418d8843047e 0x29e458e87cb103a 0x135c4b288c9142a 0x56c1a584dd09b2)) (q (w 0xcdc44789d91612 0x656584845314f6 0x5f41f2894d027d 0xc345848481005a) (w 0x158c36e8541011a 0xb62a5815b1192 0xb9c584814d19a5 0x152c4eb888f13b2))) (q (q (w 0xb4218850a829b 0xd1c32e814d1086 0xb9c2a5831313ae 0x2c2426f85071192) (w 0x994308402d93b2 0xa740b88185043a 0xb44d0414d810e 0x21c08a86e6805b)) (q (w 0x56c0a6830d0626 0x5c602a89ae82b7 0xb6c0bec18b0399 0xb2074c0e90226) (w 0x5342588699096a 0xd64e28034805b 0x5340ad837301d1 0x5f2074c8a712ba)))) (q (q (q (w 0x3a43628db500da 0x5340ad8373114e 0x21a016c02d010e 0xa6c30840e98bee) (w 0x1d8438282651646 0x21c03b802d06ba 0xd2089c1031132 0x26ba01acb09096a)) (q (w 0xac401a8561096a 0x44c0818899010e 0xd425a8acc806b 0x1f2c18d4035805a) (w 0x5360da88b28227 0x28f4421843b0329 0x2cd40a6826313a2 0x259c584807f0206))) (q (q (w 0x26ec01680c50192 0xd420a6c087006a 0xb4065814d006a 0x1abc45d402d896a) (w 0x1fc58440358d82 0x56e1828684829b 0x21a0bec1c9010d 0x189469e4185968a)) (q (w 0x358a0c5c4fd1766 0x5245bf41958596 0x7260068988836b 0x128c51d84a300e1) (w 0x220c257888e839b 0x51e0e68155028e 0x76404814f0039 0x7360388abb10bd))))) (q (q (q (q (w 0x295441f814b1105 0x50c064811900d2 0x20fa034c0ef0962 0x3bc441814b0fce) (w 0x7a46dc40c98962 0x4664b9803b130a 0x4640a5c797010d 0x32406580c5003a)) (q (w 0x51c13d89a51106 0x2af200ec0690962 0x52a00ec01d029e 0x6c4043406984f6) (w 0x3267e28086818b 0x4e2065c1090789 0x7600e81cd095e 0xfca058c66b0161))) (q (q (w 0x191434f81750966 0x106425788088233 0x20143ff81190fa6 0x15d4456800d1e06) (w 0x308c3f980071192 0x1f1c16d88991146 0x2162003c087022a 0xf8c1f783e90952)) (q (w 0x127c5bc4115800e 0xfa41f187c707de 0x3042003c115000e 0xa143374115801a) (w 0x51e2d0887e8233 0x1cca0a5c4a90b35 0x194411e417581fa 0x86e2b089ca8363)))) (q (q (q (w 0x94a10ec56f0511 0x335c03f423d8692 0x3c601b80f0847f 0x1fa122c6c30889) (w 0x7a403f424d866e 0x94e1d3873c83d3 0x1fc2139c00d1a2d 0x79c0f142858ad6)) (q (w 0x79e2b4858883c7 0x2b32143c3831089 0xdd4221428988da 0xa6e2b083b28533) (w 0xa8603f865d18a5 0x21a12bc257010d 0x96c043425984b2 0x61e0c3808684b7))) (q (q (w 0x21a131c263010d 0x93c043426584ca 0x1d603a8086849f 0x21a03bc077010d) (w 0x19c043406d80da 0x6ae0d5808680cf 0x21a0d6c1ad010d 0x1bc043418f831e)) (q (w 0x7160e2808680df 0x48a043c1cb010d 0x1c4b341239a9a 0xe9c0998536800f) (w 0xa9e0c48f588397 0xabe32a81b30ab9 0x28da158c4b512cd 0xe2c2ab430d85fe)))))) (q (q (q (q (q (w 0xe3c16d85b70846 0x9941bf430f8fa6 0xc3e326830e8627 0x1f0218bc7990145) (w 0x1e840038317177e 0x1f4a003c96718b2 0x1c1b88ba51c92 0x28c3e0815505b6)) (q (w 0x201c25788090f32 0x31643d042b18562 0x259c4b789670562 0xc5e6988a388563) (w 0x3ed2187c30f0fa5 0xc760be8eb3030e 0x1ae042825900d5 0x24a042c0c50561))) (q (q (w 0x2714447825985fe 0x2ffc378432390d6 0xd6e1e484948693 0x14cc1ce861f09f2) (w 0x184c1ad43638a6a 0xe94697836309f2 0xe6a1b1c535073a 0x1c8409083dd1a66)) (q (w 0x2605780410012 0x74c28684350105 0xffc1c380091b1e 0x1d7c58e847308da) (w 0x1b9437586970e12 0x1c54086804101ce 0x260578c0d0ef2 0x39c0988a450d2d)))) (q (q (q (w 0x1c5408680410012 0x2a52004c0af0ef2 0x94010828d0c1e 0x298455a40af8046) (w 0x24096872b1526 0x1de438a810d015e 0x2f7427086a28013 0x29845c6837d043e)) (q (w 0x1cac4f98a171526 0x70a073c3330e4e 0x74e5c68265033a 0x1bc43e183330ece) (w 0xa360bc82f71282 0x2f9c6c785b30d45 0x74a1b2c47307fe 0x209c1b287b30ed6))) (q (q (w 0x43402d8179051a 0x1bc43e183330dd6 0xd920e9c2f71282 0x1d5c3af8a17163a) (w 0x2c6c1ff860c851b 0x1bd40e989d119f2 0x1f0c199828d0526 0xd920e9c6eb0de2)) (q (w 0x1d943b58a79105a 0x18c436682e2851b 0x344de89391312 0xb8c68081d285c7) (w 0xbdc1468b8d0342 0xccc137830500fe 0x68617783010e8a 0x285c5c6821f0d45))))) (q (q (q (q (w 0x2f9c3d987a90ed6 0x4841ee83db097a 0x1c7c07381a10256 0xbbc18087450666) (w 0x20c04c850c81cf 0x144a0d0c70b1b1e 0x1f2c09581a107f6 0x11b43d98a790e5e)) (q (w 0x4340738607097e 0x1a8a073c71f0602 0xe4c303821f1b1e 0x11cc2368b8d0a76) (w 0x29e44f98a170526 0x39c38a87131602 0xb443a287310666 0x36406e826f19ea))) (q (q (w 0x3742073c30105de 0x4ae1378d89160a 0x260a480e70011 0x181c50b87d51aa5) (w 0x1c4c38d83011d6e 0x1be44fc87bd0726 0x4ac0048c77020e 0x2b22073c14904de)) (q (w 0x93c0f541a1801a 0x1fa42f941d384b6 0xe9401e421f9056 0x6cc64c403d831e) (w 0xb464b28322851b 0xafa171c18f0389 0x35207fc0c501fe 0x303a06ac3c10252)))) (q (q (q (w 0xc72177c51b031e 0x8840cd81eb0502 0x6cc043817d04ae 0x2fc74e817c8337) (w 0xafc0d581ea863b 0xc8e48a8b150502 0x2121b2c25b017d 0x21653b8a750506)) (q (w 0x26821b9c1330c31 0x106c2444375896a 0x8a40e2437d8916 0x16c454e43838582) (w 0x137c5064387865e 0xd1413283788717 0x145c20282f4871f 0x19ac2c880b10d1a))) (q (q (w 0xd1407f40b195be 0x19c062818485eb 0xe6e2db80d4872b 0x180a1cec1af0b75) (w 0x14d21d0c58f04b6 0x58c01943a38266 0x5c00882b08067 0x62429940118036)) (q (w 0x2fa00bc6390b32 0x32a00dc2050416 0xf7a065cadf0632 0x18b4152415782ae) (w 0x3c00a82b082c7 0x56763800f8032 0xf200cc10906c9 0xe44239403d80de))))))) (q (q (q (q (q (q (w 0x160434242058a6a 0x2fba105cd8b0f36 0x1252152ca7913f6 0xefc07d8cdd02c6) (w 0xaf411481c281f7 0x5f402b831c82c7 0x98c03a80be80af 0x194407482aa857b)) (q (w 0xece0a48d1e8753 0x31541ddc4fb0021 0x150444b85bf1c82 0xf062a586c5128e) (w 0x1c1a1e4c37510bd 0x2e2c18783d1831e 0x5c00881eb08c2 0x4a428d88c50c72))) (q (q (w 0xaba1eaca87035e 0x8aa1edc28d0c56 0x2934310862b05a6 0xd140d9828d1956) (w 0x62c008422b8d76 0x62e2db86c509ee 0x1a6428d8e4707a9 0x13dc00842d38c9a)) (q (w 0x2c62de86b70162 0xf56033806f061d 0x93e12781af010d 0xc3a1eec1b31df9) (w 0xe7472381eb0376 0x4cc1d38aff0e0e 0x193434c851b02d2 0x9ec14641698736)))) (q (q (q (w 0x16dc62a818a8377 0x23120c5c2650d8a 0x2b9c734430f8a36 0x115c52542db85b6) (w 0xeec5a8439b84ee 0xb4430408f811e 0xf8e1788d2a8777 0x244c37880d91c6d)) (q (w 0xeec49b43e58552 0xfa626580108777 0xfbe037818f017d 0x24a45db86b10f11) (w 0xdbc1ce8bc687e7 0xdbe00785b704e6 0x1a156c00f0559 0x3fa003c0f715ea))) (q (q (w 0x6ac67240f78686 0xa4443e829281ff 0xa4e27086008523 0xd7e3c286ff06bd) (w 0x103a1fec075105d 0xffe3c2871b0dfe 0x5c2200c49712fd 0xb0a201c9bb0ac2)) (q (w 0x3c7ce81eb0502 0x101e28a8366880b 0xafc00b81ab0809 0x328c0e142e585ca) (w 0x1a4c1588415031e 0x195c31c851b05be 0x126c4d0440d8366 0x10340d98d58881f))))) (q (q (q (q (w 0x35640378d7c881b 0x105600781b30336 0x1a20dcd1313b1 0xbd632782f5068a) (w 0xf0c1588eaf05c5 0xabc16f8d590ab2 0xabe32b851b0366 0x17c24b800912fd)) (q (w 0x1f5438d88af020e 0x12040ae88431c16 0x17e0a48965138a 0x2e1438d8009020d) (w 0x17c4e842df8faa 0x2dea02fc86b111e 0x7ac09f813d091e 0x13e40d7842f068e))) (q (q (w 0x2a1c2638017185e 0x26bc4b4851b061e 0x5e00783bd0ca6 0x39c00484550f79) (w 0xb7a004c1490256 0x2400b40e78292 0x106c34c805f0802 0x223c4b289c50902)) (q (w 0x100200bc86b1342 0x5c4eb83050dda 0x103420a4017911e 0x3c00b89270456) (w 0x1a64157841480bf 0x4fe17784148257 0x5e46b28cff0385 0x25fc35382950876)))) (q (q (q (w 0x326417a8281027e 0x275c182812b13b2 0x5c49381b300be 0x223c4d0814913a2) (w 0x464158401790d6 0x6240c781eb00bf 0x23404581bf0386 0x10c40ae82630152)) (q (w 0x144c4d788431aca 0x120407380091c16 0xaa40a48965138a 0x2744200841b001e) (w 0x61c03780be8117 0x6ac0f58257011b 0x2a3415f80070502 0x195c07e80f70686))) (q (q (w 0x21ac0458927001e 0x1e00b888f1342 0x4b404184bd1bdd 0x10dc21d81f9004e) (w 0xd346f482950e5e 0xc1420082610d4e 0x25944e2800713ae 0x223c4d0814913a2)) (q (w 0x15ec0b8400790d6 0x1a5c37f881f02b6 0x3d424a4017860a 0x196c5ae408b88c6) (w 0x26bc2188f308153 0x39c0a480090a26 0x25fc24089c512ca 0x28cc4478265092e)))))) (q (q (q (q (q (w 0x2162004c41b06ba 0x1e4c12a8b7d199e 0x276432786c50696 0x99400489d70e6e) (w 0x26007826f111e 0x3c15f80ff06f1 0xac404681ea81cf 0xafc14182810356)) (q (w 0x3f407b8343151a 0x24493800f04ca 0x1e003886b1342 0x143c28984551a6d) (w 0x29e43ea846d1a3e 0x144a004c7150e36 0x1e0c3ea850f02ce 0x1c5438c871b13f6))) (q (q (w 0x1bfc1af8002811b 0x1ecc10b8041015e 0x3a2c1b68107021a 0x1df438a841702be) (w 0x30343bc850f0a26 0x25944e2849712fe 0x223c4a082f702aa 0x126c00389a110d6)) (q (w 0x14d4088859e8007 0x3c19f400787de 0x2be00781ea8083 0x2f1a07bc00f068d) (w 0x3c2a040ff801e 0x4ae0078b148223 0x145a09fc00f19c9 0x3c65b4167801e)))) (q (q (q (w 0x61e007896a82e3 0x64a0c4c00f0719 0x3c675418f801e 0x7ae0078cf28327) (w 0x3e72115c00f0ce9 0x3c0784255801e 0xabe0078b3c81e3 0x8a216fc00f1789)) (q (w 0x3c5864229801e 0xbbe0078c9085c7 0x91214cc00f0531 0x3c11c4245801e) (w 0x58600781608473 0x68a17ac00f0ec5 0x3c01a41a3801e 0xc3e0078948806b))) (q (q (w 0xf0219fc00f0751 0x3c0b14347801e 0x66e007819a82c7 0xca0e9c00f03a5) (w 0x3c0744033801e 0xd7e007838281d3 0xb4a191c00f0645 0x3c05842d3801e)) (q (w 0x5a600781688163 0xa007c00f05b5 0x2ba461640038942 0x5740c342db84da) (w 0xe0e3608be4830f 0x56a1c6cbbf12e5 0x25ca1d4cd91168e 0x127c00143c18952))))) (q (q (q (q (w 0x1bac1cd87a88007 0xd2615489130692 0x2fa0c4c4630311 0x348a1cdc1c50812) (w 0xf0e1828d91168e 0x27720a2c1450209 0x92c10f86071732 0x512204c4df075e)) (q (w 0xb1402d8d6501ae 0x6cc32a871b0336 0x348c1368927103e 0x197418283c30086) (w 0x2a72021c9af0af6 0x223a0a2cf4516d6 0x181c7d340438086 0xebc272824b043e))) (q (q (w 0x6cc1f68044843f 0xb1c3ab829084db 0xa4607088c30666 0xa4449389b71cbd) (w 0x27146318af90c12 0x275c0e889a109be 0xa5a148c0031322 0xe2c22d86eb02fe)) (q (w 0x20b441386ff16ce 0x2594148829789be 0x26444eb81d11342 0x1f5c7b242918006) (w 0x14640708eb7058e 0x26dc4f0830a8717 0xe2c4938335039e 0x137c2d28af9032a)))) (q (q (q (w 0x25943a687750ede 0x7444d08409138a 0x119c287419593ae 0x137c0ca882b0fa2) (w 0xa444eb81d11342 0x10244e289650f36 0x26846c28055135e 0xc4c889d703a2)) (q (w 0x10dc4008bf6832b 0x198c2338a5c839f 0x268426f89d10b4a 0x26bc0e7819503a2) (w 0x7444d084df00aa 0x16946c2840310d6 0x26444eb81c11376 0x6564ec89d10006))) (q (q (w 0x54412381b9155d 0x137c02241518b4a 0x2834774876c8373 0x1bfc5b387fd087a) (w 0x20b44138829052e 0x5440dc8af91e16 0x1d1c3a787a50c92 0x2e44e289650f36)) (q (w 0x16946c28055135e 0x278c001899113b2 0x361402a89af043e 0x546001899113b2) (w 0x26bc0dc81cf0089 0x21ac201815100aa 0x26ec4ec85a51b0a 0x275c00189910382)))))))) (q (q (q (q (q (q (w 0x3eb20a8c19513a2 0x9c44f18f13065e 0x92c66387550762 0x1544d785190172) (w 0x209441387850fca 0x11644e78047105a 0x6540a8866309c6 0x36144dd84030b4a)) (q (w 0x21ac4e289d70382 0xc4c889d913a2 0x2e650a897e808f 0x3be475b85ad0289) (w 0x51618182f109ca 0x6f4021c04310d5 0x48a0a8c9d90cf2 0x48e1818145170e))) (q (q (w 0x249c32a81b30d25 0x1a0456c81230426 0x207428d892307c6 0x2c744d789f1142e) (w 0x11b42bd85830f52 0x5444bf84531812 0x264443589c512ca 0x11c32e89d10006)) (q (w 0x2762091c9bb13b2 0x19e40de89d10086 0x10e4a089bb008e 0x25fc0a2c4531811) (w 0x48c2c0804302a3 0x19744e880031322 0x10e4a089d9008e 0x1ba408e817b1035)))) (q (q (q (w 0xcd47ef87710e3a 0x88c16780e101be 0x1304333845b13ca 0x204c37f89f1142e) (w 0x19744e28965103e 0xc4c8845909c6 0x27941118fde823b 0x1a02091c4e3142e)) (q (w 0x276432e886b023a 0x26bc08e8b5c82f7 0x47632e8679037a 0x11b407081230f51) (w 0xc0c08e897f19d2 0x138c22c817b05e2 0x264443589c50086 0x27444ec80470006))) (q (q (w 0x47601582868087 0x2c6461a8e291aee 0x100c4d7857b0a32 0x19e44e28469037a) (w 0x139405c853d0cba 0x285c54987db0ace 0xc4c888131032 0x2e467e86808173)) (q (w 0x276402380430cba 0x11b44bf412393a2 0x27ec66289af037a 0x11644e7882514f2) (w 0xc4c880430246 0x27444ec80470cf2 0xc13689908087 0x26ec4e780b88247))))) (q (q (q (q (w 0x249c5df897f0246 0x204c3b58a171d0e 0x10c17c8bad103e 0xc4c889d9008e) (w 0x37fa021c9d110d6 0x49a023c0e104de 0x290c578813d01e6 0x1ab4339820d0a0e)) (q (w 0x25043638651068a 0x15ec1d4888e8173 0x2944bf81bd135e 0x249c13789d713a2) (w 0x223a052c0031322 0x25fc091c453165e 0x26440e089d7094a 0x2944d0826f0006))) (q (q (w 0x26ec0e0886b124e 0x1e2052c0031322 0x4c40ae826300ea 0x10c421d872f1086) (w 0x5240ad8789103e 0xf540cd4079860a 0x49e34c828d0506 0x7044a08043037a)) (q (w 0xc4c880a51376 0xa0c01e8d82827b 0xa341ed812701a6 0x26ec0e080a5027a) (w 0x250402180031322 0xc044f98046807b 0x52441a86f90e26 0x275c0e8888f1342)))) (q (q (q (w 0x3841378699138a 0x223a023c0031322 0x10c4e88047002e 0x114c730401790d6) (w 0x2714023801712fe 0x2644021869910d6 0x29c42140178006 0x10440a485e10876)) (q (w 0x168c76b822d0af2 0x31bc44789a109ae 0x284c02a84031182 0x7445b4816d169a) (w 0x29ac6c28ad30cd6 0x27444c889d700fe 0x19444a083450d32 0x2942a28352814b))) (q (q (w 0x223a052c94113ae 0x2942bd894100f2 0xf429e8017124e 0x21ac02a89af0086) (w 0x1e602289d10006 0x82c013857b1cb1 0x4c40ad8c93052a 0x1cbc03f83050292)) (q (w 0x11b458e881d0f66 0x277444780a588a6 0xf44e889c512ca 0x21ac23687a913e2) (w 0x264403c897f08a6 0x3b5c05c40798006 0x1b1c1a284f51ca6 0x1e44d0853d1282)))))) (q (q (q (w 0x10c01e8017124e 0x34141958072802f 0x9bc0aa89f90df2 0x3844e289651c56) (w 0x274400b8155124e 0xf6001899110d6 0x1a1440f83ff111d 0x1544d7857b0366)) (q (w 0x275c17c8bbf12fe 0x26444e889bb0382 0x194443580170006 0x41a039c043007a) (w 0x219c3b640798772 0x2c045938a0f0f06 0x41c38a87130e32 0x26444e289650e9e))) (q (q (w 0x14f44e884030006 0x2fda053c055135e 0x168c05384371bee 0x100c26b84d90e92) (w 0x1544eb866b135e 0x27440aa8b3f0a7a 0x232a053c0031322 0x225205cc15505ee)) (q (w 0x14e2053c155014e 0x1f643fb852d17ee 0x1fac3f18b270e36 0x12143a4813b0b46) (w 0x37c06b851909ae 0x69c35701b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1761333),(2,1918659562391637983241),(3,76171182104313496599822469),(4,5699669093672084855711801360793632),(6,2040039),(7,74357793343372403699499140),(8,14631420108),(10,140202833797313),(11,1117024659184287797),(12,132502762094644),(13,15906218120),(14,100609676443681),(22,12953264180),(24,628938224572435297047140802613),(25,9445881507352281227316),(26,9408960995957830828192),(27,16175112405),(29,1139533865390080096),(30,9150666024536265990197),(32,140200686117036),(33,1144050660901322805),(34,16644743264),(35,77078171143974711682572313),(36,6936846558568276579038940627583052),(37,2576175538829649066693219771400258),(39,15237582622516214161430),(41,1148524020133584948),(42,16644874453),(43,1035937327917334664),(44,38386863053418398359134240),(47,1139516821147271300),(48,38387195238940658712977463),(49,139104932773974),(50,11074052148),(51,1122439),(52,118209782014004),(53,936843840987472005),(54,10268778629),(55,1122437),(56,83569393803297),(57,9150666008040236130357),(58,1187977),(59,1253513),(60,4611978781542372810774),(63,8322211925),(64,1148557009911996468),(66,140200014692484),(67,11812520072),(68,17114833145),(69,1108007568553853075),(70,84931650950831579012177952),(71,5192928280497939476709016801034385),(73,20937876514619370005997450250342866969),(74,508960088569397265),(78,11806281034482084618249),(79,3210116310531607601177),(80,16644841496),(81,16711688304),(82,18777495616066588676069414239075541017),(83,2843682612801800501418148619611149182215331862),(84,1711505855499608165),(86,262474421489161483201370275844),(87,12483674284),(88,77078356160951922378596404),(91,127008962437172),(92,240188780588150949056281255958),(93,3579091736498079531030),(94,4612172460519565484064),(95,11812503688),(96,8892402614602286104749),(97,118210050556051),(98,12282290311),(99,117107988783156),(100,12752183431),(101,139100503253044),(102,117107988668468),(103,96718751479049958212427805),(105,12806820172676875095834368198864403600385670651083051864629271),(106,15973802119),(113,14647106643980540108804),(114,67707741537275079305912345),(115,77380587377136758183821462),(116,1107991623890296884),(117,3579060210200169848857),(120,1148557009375502388),(123,12953575596),(125,40878710328039819127154892759236665396),(127,140204578291884),(128,1139516820543406132),(132,11611185204),(133,1121499673590276148),(135,16710811732),(136,106115557081140),(137,1873559573902893073),(138,1157562001888428096),(139,1116976276981866581),(140,139101174456467),(141,172881056715544445603259282406454218432537),(142,32039855012066195602448421),(143,1261043631738003478),(145,9150148058347819409458),(148,15503515783),(149,140200551833772),(153,15369281588),(155,11843201538727830822919),(156,136349642924065),(159,139101174472878),(162,563017030879076437),(163,671110017394835484),(165,16980582424),(166,10268672085),(168,9150539892408605048919),(171,2292174755704676234238833057022001),(173,1711436585125715997),(175,841883855432524205103841017881),(176,132506252222516),(177,7047507517102942773384),(178,4685909891720541642807),(179,139100905914420),(180,1148550411634647092),(181,16643784728),(183,16913473660),(184,9445881518899099713708),(185,38388006967746292936794144),(186,100615448461398),(187,1032526621482544827231367331865),(190,11141415048),(192,1315079681447600132),(193,1315106069726666756),(194,132504104517768),(195,1153061706769375377),(196,118211661054084),(197,1148550411634532545),(198,124807187431476),(199,1148557009375387700),(200,16644743254),(201,119861197504711),(203,47834460594229),(204,140754200477748),(208,16710942744),(209,8449478081103512387636),(210,1324087980348203014),(211,16712081601),(212,16710336536),(213,12282355879),(214,11745419399),(215,15503581351),(216,140754602909879),(217,15503646887),(218,37783433305404295186980889),(219,5192893603666888559323205893529653),(221,1148544911525994548),(223,1035927981531652230),(225,96768164659336),(226,11812520100),(227,124826276785102180816461828),(228,136903559790678),(229,125909249589300),(230,123155503390753),(232,2072801),(233,16174760113),(235,38085074311363111413989420),(237,4685968444013859741728),(239,3579091724402780667936),(240,37782916828106975261376548),(241,631424986754742959876469121207),(242,1098968479300739124),(243,277331515718263861816842534956),(244,572004987136647197),(245,869299194305134737),(248,4612194978516762591264),(250,3210116290738384977937),(251,7896161295393939267637),(253,15089999660526313381934),(255,124825760307802113252712527),(257,38388006895679900658098201),(258,1531353631047319637),(259,4685909891718997868566),(261,980563363679079550956335546428),(264,136901412487222),(266,4612122903329531928605),(268,15385147569556574478404),(269,13208377720165559361615),(270,1711473419906539573),(272,12953460911),(274,3800421137435417001991),(276,12819341489),(277,9408979020803647176756),(279,1035932929870848134),(282,954868682508107837),(283,38387453493357688700248089),(284,140750441553972),(286,1148550409084174511),(287,69824827531324),(289,38388006967746292735189021),(290,9408924968811555643564),(294,572019281593294933),(295,132506654728328),(297,1031432077814431796),(298,12819292332),(299,12953460909),(300,2555893129225997315185235626008601),(301,16174686381),(303,1153054009516892333),(304,237502900903996),(305,12953460881),(306,16174817457),(307,12581147889262788116516),(308,1098981675117879348),(313,631425591586592153365460287678),(316,136904230830166),(317,12282388532),(318,12550823988),(319,12013690932),(322,277332120254960645426268094510),(324,12544902946952722399284),(325,436900846740611104),(327,37783101291044111051563044),(329,38387564173818284277743648),(330,562996686692458532),(332,77681158625073229311574068),(333,886463600268612827217258004558),(334,103365100077108),(335,1098981675118133300),(336,572004987136548893),(337,1098976176620339252),(338,229256563695676),(339,132506520682669),(341,125906699345972),(342,1148550411634614487),(343,1153054009718202557),(344,9798992004),(345,9187559517083812266036),(346,1121500773102043188),(349,14362001432),(350,12953354385),(351,104465886920854),(355,124826276857168573766492182),(356,684615868541739032),(358,58488181990140950046975194948603789316),(360,74959009193827696644890689),(361,1148557008704413911),(363,1144053407936053374),(364,1135043459766738997),(365,115461492395522554988314675),(366,37782510954693659789328416),(367,17114325164),(368,140754199961652),(369,9445881516150320717996),(370,9335160512712199823510),(372,4612122919274396745760),(375,9408970011955728621740),(378,1139543212245393460),(388,37782510954681564490276893),(390,38388006895679900658098205),(391,1153061708514320556),(392,139100906020916),(393,1153054008711561376),(394,16107708528),(395,7748194942241286634869824764084240),(396,139100905906228),(397,1585329197751181329),(398,1035927980860309638),(400,138551150108725),(401,140200014872726),(411,4686036006804564664405),(412,391859900516663321),(413,968374536339898420),(414,851249054754447396),(415,1148543812014366772),(416,106115154362503),(419,9408924951217624711220),(420,1002851422210201728095428329476),(422,4612068857383210950668),(423,37782658542151550118395921),(424,14227914836),(429,9076798001593970106518),(431,9076649365211933098148),(432,16644841596),(433,9150648035980508545188),(434,132502762324104),(439,42374254142003659302199251840926204076),(440,16712114228),(441,125906363514932),(442,15033639008),(445,77078097897519442973646900),(446,1540278906820091926),(448,1148554810352066750),(449,1148554810687791297),(451,14093884498193162969135),(452,16443416628),(454,8265096176868801388597),(455,9445881516148374601911),(458,132504104657031),(460,1459212463857246212),(461,1035927981665927332),(462,1108018014988288175),(464,1153054011127627949),(465,129757741613108),(467,16443547700),(469,5152328795948107138985327016132740),(473,12987016787980898770969),(474,16442687540),(477,1026875694917255192),(480,136904230830164),(482,1098981675453677620),(483,1035945575865442438),(484,15033171992),(485,63145470000283397004500115044417675293),(486,235303877443637),(488,134155922612357),(492,1121499673590530100),(494,140203236188338),(495,15053020595190753755202),(498,1002816060207492161224199684100),(499,1148548762098589886),(500,1139532216055480524),(503,15369371781),(504,136905304703000),(505,5111761500254564699136500083105824),(510,83572077821968),(512,16644759636),(513,1117019165720191081),(514,1107986125325435030),(515,5054700644261083480089),(517,7083986621302783025174),(519,16644759648),(521,9076897063189559279668),(524,38387195238940657437827097),(531,139654687866904),(543,106397868842561389872807952),(547,1031437027898433672),(550,7140250064340820585500926894383129),(562,4611978784842451255318),(567,9445881518899099787387),(568,309517654655861357336746033212),(570,14093884496543895789647),(571,1148524020133707828),(572,436899197473169440),(574,15089828501747556081668),(582,138555176960124),(584,13577600837514064396368),(588,16710893592),(604,1098976177224319028),(605,186923352809557),(610,9002970472558433034292),(612,16644841556),(614,1148555358832615535),(627,465527215438950561632823577518010874216470),(628,311992929939422362203222278210),(630,6247244631740855199448113017634822),(633,136903425523796),(636,136354408882380),(642,16710795288),(654,15436906723),(656,104465886683271),(657,229256563490869),(658,14020088513049937092677),(659,1010265461698437987236072407072),(662,7221231096757792477544315527307269),(666,129757741613220),(671,136903425425432),(677,139101174472756),(678,74962403673992324487102516),(680,1022571721747150195295640870967),(681,29318849450111458238210070),(682,1107986125392363572),(685,140204444623077),(687,1000352269977598010409147957277),(694,124807187562548),(697,124805576818740),(699,1117010918040322100),(703,77380587620358628872519732),(710,1148557009375043636),(718,77078356174452272879616054),(730,3210116310529862737942),(736,4685909891719199383577),(739,1121500773101920308),(740,1080995317645164718),(741,140202162446388),(742,1139547609150963766),(746,689132665597231156),(747,959351393092788276),(750,963875881762865213),(751,2576145827361974932342054689685536),(752,279807698323500492044639010848),(755,9150021961406678212633),(756,111225787599528249327722544),(765,684626314707345432),(798,1148555906574876724),(800,140204444229684),(803,1031424930250530868),(820,77077913330979720786182196),(831,125909249073204),(833,119859452272786),(835,311995045965322454789477810225),(840,9445881522749135487159),(842,132505782591621),(845,21103766337811040899765554716277588012),(847,1148557009375371469),(858,117110606028852),(860,1315106069726666765),(871,4340960580146121367639520394534937),(873,3210003715043231006745),(882,1751936540138848260),(885,1787965337157812228),(886,68725181481013),(887,1751958533056086060),(888,1823994134176776196),(889,13208422760010325221414),(892,2213848007115335213078),(894,2251609936497299083896645445173292),(895,3547445),(902,3350797),(904,4686035998008270110752),(907,3449113),(908,3514649),(909,3547417),(914,3350811),(918,3514653),(919,3547421),(922,3252517),(924,3350821),(925,74357793419941843433873586),(929,14352044320389790793794),(930,1783483730447679532),(931,14499618272979467206722),(932,1148555359906676919),(933,1842030525603495980),(934,14794766178158820032578),(935,14942340130748496445506),(940,4612122919273859915805),(942,14905446628856175190060),(944,16107044928),(949,3547447),(962,3547457),(963,3252551),(964,4612172460518827065376),(965,32040223973969267557703684),(967,1950094374725689366),(968,3252585),(969,140203907473601),(970,14905446628856040898589),(973,14610298737421724516418),(974,117655261069376),(975,1540298698364862486),(977,277330608654923736974124138512),(979,229256563433501),(982,193529012559904),(984,1135007166018068534),(986,75566940623001156706558099),(998,136901412257846),(1000,3514721),(1004,3416421),(1005,3449189),(1008,138555176222816),(1022,3481969),(1034,1148553160883421371),(1035,138552828133500),(1040,154487894032416),(1050,10330613578273650876441),(1067,548888),(1068,136354073264332),(1075,886461786031288140784654999584),(1096,1585320400517603353),(1108,9445881522749001294017),(1115,9445881521099733655647),(1117,9408965514402811355326),(1119,1261131045328330774),(1121,29319661129369800717606937),(1125,28412966764657727915630614),(1140,1711436586065338397),(1148,132506520756388),(1155,1878109354898137148),(1161,1491011),(1175,9150157086437929558081),(1190,136349710737540),(1192,4612235519711112765522),(1194,250089580634849888059726635013),(1197,67704531934416691694026817),(1222,14093884496544365289527),(1233,15237402456538739040278),(1243,1022593785491953435013056020567),(1248,1139543212245663908),(1262,12618036870511105556559),(1267,1540282755446382614),(1268,1878069770868924493),(1269,435580207154399965940830382033066233430045),(1271,3925366735148544090211014647609288722236047389),(1272,3383639),(1273,3383607),(1276,2287643992258695602198),(1277,3416445),(1278,68725181423645),(1280,37783433323428041827393568),(1282,1261055728110796825),(1283,6973441285740873572384),(1285,13023973324872827199510),(1290,22817726549),(1291,3383679),(1295,436896998315655200),(1301,136902083248192),(1303,1253460),(1304,136899398893592),(1305,141304224686144),(1306,688152),(1308,33853833920188962826453008),(1309,10201333784),(1313,136350247157824),(1317,1860053722890649650),(1319,2793793),(1326,4686022494356415168544),(1329,876630),(1331,1148554259522642124),(1332,67704531934416691828269121),(1333,141295700901952),(1334,2941271),(1337,106115690905654),(1338,140200014823574),(1339,140200014921878),(1340,3416405),(1345,572010484829167686),(1346,3579091736498885148704),(1348,4169401045560368242705),(1352,1720444885033402462),(1353,3449173),(1358,1720444885033402430),(1359,1108003718585311410),(1363,38386973832974677137874969),(1365,1108003718115508287),(1368,4686035991410395062301),(1372,1843224),(1383,1153060608666992819),(1388,262470492037476332793191841836),(1391,16980549684),(1397,1148522370866495638),(1398,226505905651744),(1405,38388006895683748143300637),(1408,3416373),(1411,42540468498610616544949466179386720444),(1412,1253462),(1413,255044968012293734397450125334),(1419,139104933036225),(1421,3579051200253008257049),(1422,3514709),(1423,140204377366732),(1427,3383655),(1432,1819512527466643500),(1439,34155954870289456265691158),(1450,1855518784765788192),(1451,9482747966750613733440),(1453,4612235510912603635741),(1454,1711436586065731685),(1470,1153061708849963198),(1471,4612235510913610252320),(1474,1589817399853654021),(1476,11806488200064608370720),(1483,9408965514403885097150),(1489,25569189973),(1490,140204444647665),(1491,37782510923150869070585881),(1494,208915733127228),(1498,20771337609743961784390301034488209425),(1499,8855464076159572877366),(1500,3579015145064824487953),(1501,4612235510914549776416),(1503,68725181521973),(1504,1085498366040080493),(1515,136901412159542),(1516,139654687866964),(1521,9298023808193461969043),(1524,563017030879060036),(1525,73752924623181822760534101),(1530,1139528367697477686),(1534,208923115102330),(1536,9445881522749001416894),(1540,563017030879060050),(1541,226507784814677),(1545,1148522920622260288),(1546,176480005750844),(1547,108203030288100962167349295),(1549,34156139369260888378179616),(1551,1157562001888608368),(1554,15385147566807795408932),(1557,105559626096665),(1562,13134644792563942072388),(1563,4685909891720541560857),(1565,1585320401456832537),(1568,9445881518350417797303),(1571,4686035980413802307616),(1572,2398346971950310694934),(1573,1148553160883396798),(1574,1711436585461653587),(1576,11806479192864883712025),(1586,77380661434360918514974908),(1589,1117010917370028164),(1592,3136315805293932101640),(1594,58035006949893827085934615),(1601,1148550411634647255),(1603,11806479192864682352657),(1607,1107986125592977431),(1609,1711436585461194781),(1613,279808000370424893023302664236),(1615,8855473099851636269140),(1623,9445881516150521987247),(1629,1153054011597529264),(1631,4686035980413466574877),(1634,1711437685778686053),(1635,13208364209916567396390),(1637,76171182036763894597722162),(1638,9445881521098123124919),(1640,1107986125593821247),(1641,4686035998007800332320),(1646,116558434312327),(1648,8523395679381877997718),(1651,563012080190726176),(1652,51682885672982),(1654,1135033556780195901),(1658,14647012062339038109700),(1660,123314603042287727034376258),(1661,37176867309135595300978710),(1662,136347830951989),(1664,572010485097414688),(1665,1396149973036507155),(1666,436893146467737622),(1668,1585336894333083680),(1669,32040297760945562395926534),(1673,140204712845505),(1676,4612172460519766794272),(1677,14094708658021262041135),(1679,1585329197751574560),(1681,14020097521898996146236),(1683,25502392427),(1686,208915598368797),(1687,136353871487108),(1689,102762605831897403118108676),(1693,1153061709319749815),(1696,208915598417979),(1710,38386973864499874327928857),(1711,235847391846422),(1712,33852911673054519103692804),(1714,16644120592),(1715,954846144130785364),(1719,2398355985746635202582),(1722,4612235510914549817373),(1725,136355616866513),(1730,139104865665236),(1732,1387164214124494853),(1733,208915598630972),(1734,122408425186410819356295234),(1735,119688342092277903713206338),(1737,140202162446514),(1739,1585320400316006417),(1747,19647332235249081641074710),(1750,208919893876844),(1751,16912449560),(1752,436900846606368800),(1762,37782769240641937435402317),(1763,3456759802610970293228846808983953707041439748),(1768,186923755413509),(1771,14020088513050138124341),(1772,981902380739747991),(1773,37783433354953239218593817),(1777,3579091736498884837398),(1780,37782510954692559136620573),(1784,15089778950056423038980),(1785,3136315823437887479837),(1790,37782510954693659118010390),(1797,1585329197751148561),(1800,139104933036273),(1806,124826092322162295106363431),(1808,136902083084312),(1809,1148557009912316094),(1812,13134590746619634556964),(1813,436899197472735254),(1817,3579051193653321211926),(1818,1585320400517308441),(1819,1261061226339966998),(1827,140203236540623),(1828,572010484829167648),(1830,130857387704535),(1832,108207346853236357722587203),(1859,93696436884977388666396697),(1861,11806353092076257116189),(1869,68725181481011),(1880,4868370109736605151514842136494226),(1881,1040435979809603750),(1883,2576128490155799620174094440783916),(1884,4686036004055785652256),(1886,14905446628856040955950),(1888,12885581888),(1889,4686036005155297280032),(1896,1711436586065240093),(1898,720660063086346385),(1901,572010484829167638),(1905,129757741351049),(1909,115457101809203891151839319),(1911,1711436586065338413),(1921,139104932995255),(1926,2435051291319650533380),(1935,136905774579814),(1947,14161494171),(1966,14093884498193834369086),(2026,1008906931979452512),(2033,9335137974922853712048),(2036,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722678 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a40d285d3198d 0x1cfc75e839903be 0x14b423e86f10f1a 0x1c6c3ec8b2710ce) (w 0x1f543e587c90f0a 0x5544e289650a1e 0x14f44e8840308d2 0x37c02a89af0a32)) (q (w 0x49e001899101b6 0x10dc58f84cd0bc1 0x34c09383f50afa 0x25944eb866b014e) (w 0x5540018991138a 0x26bc4e884030552 0x2072053c53d00aa 0x1ab432d8dd71abe))) (q (q (w 0x19440aa84d706ae 0x264417c8dfd0af6 0x1e22069c1550006 0x5fc069847d19f2) (w 0x15ec14786e3017a 0x26bc053867905f2 0x27444e2896500aa 0xc4c8850706ba)) (q (w 0x65c4bf40a782aa 0x264401e8073014e 0x5c021886b0006 0x9c4343403d808a) (w 0x10e37c8d6f1892 0x25fc03f8bbf002d 0x5e0018991007a 0x268452186db0625)))) (q (q (q (w 0x99451980e6807b 0x2c046c481c680e7 0x11c38a871313b2 0x249c1378ba7106a) (w 0x26bc44780031322 0x25fc00b886b006e 0x2644435892701d6 0x9bc09140478006)) (q (w 0xc4c884a512fe 0x268449381d113ae 0x1bc0c24047808e 0x1cc09f8fe90356) (w 0x5c2039c9410686 0x216412f8323026a 0x27643c9865116fa 0x1cc4eb832119a6))) (q (q (w 0x2644189837905ce 0x250413283430006 0x275c26f8afa80e7 0x1cc36286d113b2) (w 0x250400b888f0292 0xc4c8886b008e 0x5c0238343007a 0x1a7c348403d9282)) (q (w 0x1e2023c9d90d6e 0x234086407382aa 0x12946c2407982aa 0x275c4fe84c8811b) (w 0x223c26f89a1011a 0x154a053c0031322 0x268469d892701c2 0xc4c8808d0d6e))))) (q (q (q (q (w 0x135c01e801710d6 0x34e05389d9111e 0x38d404e83fb0f45 0x1cb43e8877d0262) (w 0x137403c83cd0a46 0x132204ec2f709b2 0x43438a8a79142a 0x39e43580031322)) (q (w 0xb8c12d801b1975 0x249c073805b0d86 0xbdc00189910da6 0x39e00b886b007a) (w 0x34c4eb809d1342 0x223c09c80a713b2 0xc4c889c512ca 0x21ac01e80170b9e))) (q (q (w 0x1f44287409d89ae 0x16419784ed0ebe 0xdc4d7804705ee 0x5c4e289651b0a) (w 0x230c49380df0272 0x223c04e80b905ee 0x21ac0018991007a 0x11c18489d6808f)) (q (w 0x223c01e82f7013a 0x2684001808c808f 0x8ec5e040a7808e 0x2a446288dd70b46) (w 0x1bfc50b877d103e 0x26bc27687571602 0xcbc4fe897f006e 0x25944ec865d00b2)))) (q (q (q (w 0x11c4d0844b138a 0x37c05389d7002e 0xbdc04e81391196 0xc4c8803d111e) (w 0x13d4073401790d6 0xf409c888f002e 0x12ac00bc0471342 0xc4eb8d85006f)) (q (w 0x11e12b80ae807b 0x5e418d82bd1085 0x25fc15282950f96 0x16601e888f006e) (w 0x5e400b8295145d 0x1644e88265017e 0x250400b8077007a 0x16467e803c80b3))) (q (q (w 0x28bc150888e807b 0x5c4ec80031322 0x1d241b28eb080b3 0xa0c14086270646) (w 0x6cc32883570586 0x2760778a750356 0x2a12053c6b71801 0x2d6a05cc14f0eb2)) (q (w 0x1d3c56c875d0cc2 0xdc6c282d881a7 0x37a2073c003124e 0x5e404e40ef829e) (w 0x164077829509ae 0x25fc03f82f901ce 0xf40018991006e 0xde447801700ee)))))) (q (q (q (q (q (w 0xdc4d084b1002d 0xde1188140802f 0x137c01ec9b715d9 0xc14376810e80b3) (w 0x5c00180631326 0x137c03f8bd8813b 0x3be4108a0481cf 0x43e08382c70e25)) (q (w 0x5c077c0ef0421 0x49e25a88648247 0x39c091807f1469 0x28d2073c09d002e) (w 0x1fc07381238292 0x388c24640e7813a 0xc07089f9064a 0x16744884135802e))) (q (q (w 0x5c26b81351252 0x3be00b80ef0d32 0x3bc17b88c317ad 0x1fc51a807f002e) (w 0x27403f80e70246 0x24c458b898081cf 0x5c03f864b0952 0xc94172897481df)) (q (w 0x43c2ef856101ae 0x260464f84df00b2 0x12a44be898312ee 0x5c325807f001a) (w 0x36c166405981de 0x141206dcd1f01be 0x16600b807f00b2 0x12a406fc0891301)))) (q (q (q (w 0x48c03f801700b2 0x16604e807f01ce 0xc145d38cd31255 0x3be26f824281cf) (w 0x43e07381a1084e 0xfcc48b84330149 0x191448983830952 0x19e45d389111242)) (q (w 0x37c2052c761021e 0x10dc67c802703f2 0x11e41a682950876 0x28d4013c305143e) (w 0x5c3b080a5024e 0x32fc42940a59226 0x39e07384b510de 0x10c098802101b5))) (q (q (w 0x1f2c3968921124a 0x1e9c1e68ba700f2 0x2482021c913060a 0x28d422980271be6) (w 0x12b466540799226 0x1e4492886904de 0x10c00b86790006 0x29407380a50d32)) (q (w 0x10e00b809d00b2 0x4bc00087210241 0x160435c81830e9a 0x324c69687350af6) (w 0x27741058d8b02b6 0x1cbc58e87b7103a 0x98450a82a5052a 0x49c1828a3508a6))))) (q (q (q (q (w 0x53c3b080170342 0x27448980430292 0x9c5ec400180b2 0xc14669896d139a) (w 0x3334216873a8087 0x196430a861b1882 0x192c006893116ae 0x17441c28e5080f3)) (q (w 0x56c01386050bb2 0x1f8c40e8d271da2 0x285450f82a5163a 0x12a403c40a5860a) (w 0x343b08043014a 0x25e2021c30519a6 0x7cc16781d70952 0x3144098812d042e))) (q (q (w 0xf3410a877d0e5a 0x334c0218bbf0f4e 0x5a03cc2a9060a 0x207410e40438086) (w 0x141450a8027163a 0x10c1f8835d10ae 0x16404e801700f2 0x3fc5cb40278002)) (q (w 0x140c12e82510b92 0xd1401a85fb06fe 0x109c71084b50d82 0x53c3b081a101de) (w 0x401381430292 0x5c006809d00b2 0x9e254887e8003 0x1fc013403581d6)))) (q (q (q (w 0x22ec05488848087 0x135c5398383103a 0x28541458893163a 0x221c254887f02e6) (w 0x21e4021864b001a 0x9a02cc87b006a 0x223402c8043177e 0x1660d48016804f)) (q (w 0x220400b80270351 0x2122013c0010006 0xcf201ac4b5006a 0xaf443f837702f2) (w 0x10c1a184a904c6 0x54c418803510f2 0xd60a184b51092 0x9c01a8c2b00b1))) (q (q (w 0x5c00180011102 0x261403f83c08003 0xf02013c0170006 0x4441802713fa) (w 0x15447ae4001802e 0x5a013c5a5142e 0x60008035895e 0xac2021c0631325)) (q (w 0xe0a02cc06f00ce 0x3cc15840638c8a 0x1e604280f9010a 0x400185cf0f39) (w 0x2762548016810b 0x212052c00312e2 0xc00b804303ee 0x27e2042c0a508d2))))))) (q (q (q (q (q (q (w 0x28c51540a581c2 0x2a600b80010b9e 0x36e00b81a70001 0x186c63a88b713cd) (w 0x27c43258ba50c2a 0x6dc3d48911128a 0x449a846d01d6 0x36c042845300fe)) (q (w 0x5c25780170152 0x292c32582da81b7 0x35c4888547142e 0x3ac26f80310f52) (w 0x19742368edb1506 0x1b5c4a289351272 0x114c06d86bd0daa 0x3400180a900fe))) (q (q (w 0xc60428001002e 0x3a1c3b48719117d 0x2a604280e10062 0xc943ea87ad014d) (w 0x471b80a50e36 0x19140aa808501c2 0x26044b98983002e 0x2960548031013a)) (q (w 0x29404e807312e5 0x2f5c04280e10062 0x21fa01ac035002e 0x1ce0aa84df15f6) (w 0x441e3839f07ad 0x1a541c0800b00de 0x340d8835700f2 0x12bc4b980731306)))) (q (q (q (w 0x384432c86351302 0x21400180350c96 0x65c01880170002 0x41a01ac0850062) (w 0x1df438a8367191e 0x1b24001848c80e7 0x27600b8001006a 0xac2052c2f919a5)) (q (w 0x29404240a7803e 0xe32042c031013a 0x1b5401880850952 0x2740008017006a) (w 0x1b540188103039a 0x21600b8001006a 0x21460f8bbf17b1 0x5c01880350d7a))) (q (q (w 0xea000c0010b9e 0xc63f084a9095e 0x28d201ac4d905d1 0xb2403f40858002) (w 0x400182bb010a 0x425a80168003 0xe0d582c08003 0xfa200bc221008d)) (q (w 0x170c1f3404789a2 0x33e42f440859c8e 0x15244c6409d87be 0x5540708d04814b) (w 0x36e2b685328153 0x1312073c00102c1 0x2d52075c00104fe 0x1b1c01940ef9346))))) (q (q (q (q (w 0x8a429040338002 0x3e606281c502fa 0xac202ac4a900a9 0xd5c53b80f30b8e) (w 0x3342079c00104f6 0x1b418e410f833a 0x1284435406d8562 0x2502093c2bb0247)) (q (w 0x1a0a097c86b005a 0x19a40a0829f024a 0x3b416f81d300a2 0x6405f817d163e) (w 0x5a403b88f900da 0x409983a703ca 0x249c0b289d910d6 0x146093805512fe))) (q (q (w 0xac2092c81d0795 0x41d383d10252 0x80400d80da8263 0x409980bf074e) (w 0x564223808e81b7 0x3b406d82df04d6 0x89c098806d00ae 0x79403b80bf02fa)) (q (w 0x27640008133074e 0x1b8c4bf892702ca 0xd7402a84811b0a 0x49c43580510a0e) (w 0x922028c001025e 0x2ff410240578ea6 0x1a6a036ca7913f6 0x263468d83170872)))) (q (q (q (w 0x1f2c4128b891122 0x1384036877d0eca 0xbb417e87111a02 0x4cc0aa8c47065a) (w 0x2faa036c0010cba 0x18a41b1408f8ada 0x23a097c58b1382 0x275a047c001074e)) (q (w 0x25fc099806d025e 0x17044c889c500aa 0x371a097c00113a2 0xc9c0f980d90042) (w 0x41c08689bb0656 0x1c546418e8b18a2 0x3a6c4c8877d0eca 0xbfc04f82a5069a))) (q (q (w 0x1544bf80f113ae 0x27640008149138a 0xbd2083c9d1025e 0x2d401b412f8002) (w 0x16411781bf1a5e 0x13e428d857300ce 0x2fac05f81c507de 0xe9c099826511f2)) (q (w 0x4bc4eb805512fe 0x4bc4eb865d0002 0x249c083894113a2 0x52472489911226) (w 0x1544bf8051111e 0xe6c1a3823c806f 0x4099816904ca 0x249c44781071282)))))) (q (q (q (q (q (w 0xdc4ec891300a2 0x293c4f5403793a2 0x2e140128d1f08e6 0x43406c80dd1e1a) (w 0x27ba012c155023e 0x1c6438d87830faa 0xa4a012c155004a 0x223c04a80250866)) (q (w 0x25040aa832d1a02 0x2564e2805512fe 0xb9c2a5868513ad 0x72c29a856d0af2) (w 0x29e44fd84730722 0xaf44218e0b0f96 0x4099805512fe 0x18b41ad8536816b))) (q (q (w 0x409983a70c56 0x19fc0c4862e81b3 0x70a083c001074e 0x1724119822d079e) (w 0xedc0c982df1896 0xd8c24a85990b2e 0x4cc06c81070c52 0x193c4eb82d30cd6)) (q (w 0x25fc03f89910a02 0xf5a06cc00100aa 0x1bc1d284310926 0x41e06b8d2f1a0a) (w 0x3cdc16f80910281 0x3c18c81670622 0x364009800b01f6 0x26443278501020e)))) (q (q (q (w 0x4cc1d3807f13ae 0x402a897f0206 0x5544ec888f04b2 0x244c05a8941012a) (w 0x271402a897f00a2 0x3e01b85cf124e 0xac2009c05f015d 0x52c6d740378186)) (q (w 0x5944294051801e 0xaec25a885510de 0x28c007849f0ab6 0x3c1f8800f146a) (w 0x10c20c82d680bf 0x24c44c0849f01e2 0x4051805506a2 0x1fc24f80428123))) (q (q (w 0x24a2048c091012b 0x3c02a80910b9a 0x1b3c4c1409180be 0x1541d38ba5093e) (w 0x2d602a89310002 0x1b6553898b00d9 0x30e4ca809f1125 0xe9c5d2849f00da)) (q (w 0x1b600080a3016a 0x127c4a28c371265 0x1b400083a7174a 0x23a036c0a3016a) (w 0x197466980b585ce 0x2e9424f892b1232 0x245c00783a70266 0x24440aa800100aa))))) (q (q (q (q (w 0x17c48980a300da 0x311a036c091001e 0x263a048c65d016a 0x1544be849f0672) (w 0x23a05ac76102aa 0x2492047c0010266 0x3c02f806d016a 0x15429f800e80bf)) (q (w 0x91c1fe80be80db 0x6c18f40b58476 0x94c13e853307a6 0xe9c151829d0ae6) (w 0x20ba00dc0010266 0xc743e580750636 0xbfc00d8cdd054a 0x15409984b51092))) (q (q (w 0x19e402f835d001a 0x1b40288001001e 0x36625a800e80a3 0x190415d824d10dd) (w 0x36442a8001093e 0x17c007806d00a2 0x20ec03a831c80a3 0x8d400d8a8919ba)) (q (w 0x10644c180891302 0x40c006805512e2 0x17c028849f06ba 0x1b6000800f0266) (w 0x55455380910085 0x55419c89948123 0xa7c17382a481b3 0x164086827f0e2a)))) (q (q (q (w 0x6c66e831d00b6 0x24406c8089102e 0x1541d3813300da 0x5541ae8103001a) (w 0x40078051093e 0x24603f804280db 0x262407085b5110d 0x15424f806d12ee)) (q (w 0x1b6028800f001a 0xc747058075106d 0x6c1528cdd0f96 0x127c5fa80910f62) (w 0x17c1ae81030266 0x1540368917001a 0x1b6000800f00a2 0x127c4b8823710fd))) (q (q (w 0x1540318983193e 0x154498800d0b9e 0x20f421d81b480eb 0x23c15e82e71102) (w 0x4cc19b865d1266 0x366000849f0122 0x28544238a790225 0x25144ca8893057a)) (q (w 0x31c402d831c81e3 0x6c76080e119ba 0x3c432089331856 0x4cc081800d00aa) (w 0x1d424f80910cf2 0x3c02f805100da 0x1b403a80d90002 0x6e007805100be)))))))) (q (q (q (q (q (q (q (w 0x408a8f1f0331 0x18c06c892a80eb 0x14402a891700be 0x3c036801b1222) (w 0x6e000829e801f 0xa72028c0010545 0x4063405f8002 0x31e00080cc80db)) (q (w 0xdc2066c0010301 0x456f40d98002 0x41e000838881f7 0x9ea089c001074d) (w 0x413e41158002 0x4c6000854a825f 0xf1209ac0010769 0x41ec413b8002))) (q (q (w 0x4fe00082b4827b 0x42a0a0c0010825 0x4088410b8002 0x50e00082e08223) (w 0x12e20a5c00108ed 0x40b341538002 0x586000828882b7 0x15520b3c0010a99)) (q (w 0x42bb41698002 0x5ce000857e82db 0x16320bdc0010c79 0x40c7417d8002) (w 0x606000826882ff 0x175a0c1c0010b95 0x432041898002 0x64e0008646831f)))) (q (q (q (w 0x2020cac0010455 0x435a40818002 0x14e0008052832f 0x2da002c0010009) (w 0x419d40b78002 0x66e00082988333 0x17520a3c001028d 0x411c41a58002)) (q (w 0x6c6000837a834f 0x4ca0d1c0010345 0x401641338002 0x6de00082b2805b) (w 0x632080c0010201 0x4032418d8002 0x76000801c80cb 0x792084c0010211))) (q (q (w 0x419f41b98002 0x6fe00082aa837b 0xd1a0e0c00106e5 0x406541c78002) (w 0x6600080188197 0x1a20e5c0010745 0x407440698002 0x6ee00081ba81d3)) (q (w 0x2c20e7c0010775 0x12c41e440018002 0x2c60078a3b001e 0x746007849f1341) (w 0x75e4478139197d 0xe840e98caf015d 0x223a0efc44b0d86 0x12bc4a041e5813e))))) (q (q (q (q (w 0x27c44641f781ce 0x246c2578926840b 0x8fc173808e8417 0x205c32e898512e6) (w 0x1540e8800f0076 0x275a047c49b0077 0x12bc4bf41d18fc2 0x2446c2420d80aa)) (q (w 0x7d44214211902e 0x84e09982bd111e 0x38410981d71281 0x84405881031322) (w 0xec1068055011e 0x264201dc03b095e 0x3c207408f8392 0x7944a040b19322))) (q (q (w 0x268405080e10426 0x1544bf800f0162 0x5600a89408163 0x3920e4c00f0931) (w 0x26940318935093e 0x724007805512e6 0x2c4257803b0162 0xec007820a8077)) (q (w 0x216c07c81a4801f 0x7040df813300aa 0x6ac1af403b801e 0x27040ad861f00c7) (w 0x45402a897d1302 0x2c600781bf0266 0x4544eb806302b5 0x127c00781bf0266)))) (q (q (q (w 0x2c4108800f0cae 0x6e4158406380aa 0x3c09981130326 0x3c034886b0163) (w 0x3e40584069893e 0x3c0df813310d6 0x156c55884268227 0x3e405888691092)) (q (w 0x1a415d84530226 0x3c0df81330076 0x3f4202403b80c6 0x15424f897e80d3) (w 0x378c06b813e8227 0x137c3888759064a 0x12bc2ad89731306 0x51c089897112fe))) (q (q (w 0x4cc02a897d01f2 0x3c00e81bf0382 0xe84034411380c6 0x19e41ae86990dbe) (w 0x6fc099835f0356 0x13a40078657022a 0x10c420b83fb097a 0x1cbc71a850f025a)) (q (w 0xa941a682610f96 0xb9c4b289a1111e 0x18c089803b003a 0x3c0df848114c6) (w 0x364c3704069893e 0x1a44e88143027f 0x18c33c835d022a 0xb5454f4069801e)))))) (q (q (q (q (q (w 0x11cc1c882a7015e 0xb9c5d688191526 0x454099835f0356 0x51e00781bf0cae) (w 0x276412281dd03bd 0x1a424e89d1028e 0x1a60898063001e 0x1a1401c85790395)) (q (w 0x276458e881d00f2 0x26444d08e49142a 0x740e081bf05ce 0x1ec3c54147801e) (w 0xfec54987a308e6 0x105c26d834d1032 0x298c4a58881175a 0x147c7248b7f1776))) (q (q (w 0x3c00e81bf05ce 0x18c32e80690226 0x64c53489848327 0x64e031811300d2) (w 0x1a140d2c1fd03cd 0x1374448881d07f6 0xa2c1a687cb163a 0x224c1528a15006a)) (q (w 0x64c4b689a5132a 0xb9c28f81470ab6 0x18c007801d037e 0x51e01d811300d2) (w 0x1a141a683f90349 0x1374448881d111a 0xd414587cb163a 0x25844c782a5142a)))) (q (q (q (w 0xb9c28f8147133e 0xec007801d037e 0xee03480630226 0xabc53386730d59) (w 0x4cc22588f903be 0x1b0c0078651037e 0x114c4478ab113b2 0xec031899113a2)) (q (w 0xec257811300d2 0x4440d581c48077 0x25f4498806384ca 0x3c0df813300aa) (w 0x3a44a040698076 0xec00781bf0cae 0x39244a24113893e 0x6fc0318940828f))) (q (q (w 0x64e01d800f0266 0x2154615855b028d 0x18c49989350326 0x6fc09980f90162) (w 0x44c034803b001e 0x7da031c03b0ec2 0x2742031c0630076 0x18c49f80e90c96)) (q (w 0xee00781bf0076 0xd7c0d5815b027d 0x1544bf80638286 0x173c0df8133022a) (w 0x3c32b835d0076 0x31ac017816280d3 0x56c0d581690582 0x6fc099811513ae))))) (q (q (q (q (w 0xbe00786570382 0x359405f8229153d 0x223c15287cb0636 0x4cc08a802f1342) (w 0x195c01d81bf05ce 0x23a2034c069001e 0x29e44fd846d0c0e 0x45403180688227)) (q (w 0xec2e781bf0266 0x18e007865706ba 0x5a41608d6702c5 0x4cc08a80550356) (w 0x1a600781c1037e 0x204c50b8aab1eb9 0x4fe32b8115175a 0x26ec09f8d9313b1))) (q (q (w 0x454031849d005e 0xec0df82e7016e 0x192c4bf402f801e 0x3c02a806380d2) (w 0x6fc031815a80d3 0x3b8a031c055001e 0x6fc09980db041e 0xf1c22340db801e)) (q (w 0xe4135800707c2 0x359c0db8007817e 0x1b8406d83230256 0x25fc517814319ba) (w 0x173c0e0813300d2 0x2dc017835d0076 0x83402a8063001e 0xbc02a82108073)))) (q (q (q (w 0x11bc34040638072 0x276426b881d0ca2 0x2854724828b163a 0xb9c37189911342) (w 0x741ae85cf037e 0xec33c802f001e 0x223a034c03900c6 0xbc4c8803903d2)) (q (w 0x35c2738ce8827f 0x176c379414788a6 0xb14192819d06d2 0x160464d814715d6) (w 0x350434086851926 0x1edc3f1881d1b16 0x28540898b1d0efa 0x4fc4ec8651111e))) (q (q (w 0x25944dd8991138a 0x2dc08a80690a0e 0x3c00e81bf05ce 0xe4031803b005e) (w 0x6dc02c80068073 0x36c191812b0166 0x173c0e080b70dc2 0x19e4017835d0076)) (q (w 0x6ac07c814300c6 0x4540df813306be 0x12bc00780390c96 0x127c4a040078072) (w 0x3c0df865701d2 0x359c0d1402f800e 0x44411081ab0386 0x6fc09980551262))))))) (q (q (q (q (q (q (w 0xe6003800f0382 0x1c00781bd1281 0x264411f89d88077 0x3c0df82e70076) (w 0x24d201dc039005e 0x251463a86bf0816 0x24cc0588855047e 0x192c0a180e901f2)) (q (w 0x1c01780390076 0x45409981bf05ce 0x57c2894007801e 0x3e38987a90f92) (w 0xbe17381790279 0xac201cc4011321 0xee08381970302 0x15603680c70561))) (q (q (w 0x41c063806500a1 0x3140ad803a80a3 0x32c12a82bf0356 0x2e146cb403b822a) (w 0xbac3ca8ad90de2 0xe4c719405982aa 0xbac02c8ad901ba 0x1f44226405985f6)) (q (w 0x1dfc3c18a790e2e 0x9412440638efa 0x346c37780590ea2 0xbac17d806306d6) (w 0x27cc50b8d030236 0x223c6ae84e1001e 0xcb409181551a02 0x249c4e289af1342)))) (q (q (q (w 0x250400389130072 0x195c08a8aaa801f 0x363404d8056804b 0x20941fd8369070e) (w 0xa941a68b7f0efa 0x275c025865d05fe 0x6cc0f680cb1376 0x3f4161819904aa)) (q (w 0x48c44780251aba 0x25944d789a1003a 0x45432b8a631282 0x26440038039001e) (w 0x4c41328fe2801f 0xe6032805e804b 0x15e03381ad0309 0x65c15880c70071))) (q (q (w 0x19c09481848073 0xe7401b80ae80b3 0x17c0c6810900ca 0x149423940378ca6) (w 0x34202fca7913f6 0x18a40c0849501ea 0xd32034c6170c56 0x6a036c30700fa)) (q (w 0x3dc0848593159e 0x4c407d86d1004a 0x4a40d78012804b 0x2fc043810900ca) (w 0x4040c080d08027 0x3ec016812f0232 0xbcc3a5407d8262 0x17408240b1860e))))) (q (q (q (q (w 0x113c1a48cf51086 0x17f459887451ba2 0xcc4199871b14f2 0x15e42c385a30c16) (w 0x36c438887d50f96 0x259461d8eb91d86 0x5244d7865d138a 0xeac1eb405d800e)) (q (w 0x19c1df805900ae 0x2e00382650016 0x16146e2860b1811 0x3934034803680af) (w 0x168c4dd8653077a 0x3adc56c8a9d0b62 0x14aa01bc9c512ca 0x1ec3ed8579019a))) (q (q (w 0xd3440c85fd0a32 0xbcc69685a3050a 0x3adc01b8a9d03aa 0x363c3d1873500da) (w 0x1a64218800b00ae 0x26bc32e89c512ca 0x138426d84d70292 0x994447897f00ba)) (q (w 0x1c016886b13a2 0xdc01f8d3280af 0x1f2c18382f314f2 0x144c0da8393072e) (w 0x19744e280571636 0x136c26b8149135e 0x223c4bf805d09c2 0xb443589d104ca)))) (q (q (q (w 0x67c15c4057800e 0x33d43078ad91d6e 0x34cc6968d8f060e 0x27a41528dd108da) (w 0x20943b58a7913f6 0x16627084db105a 0x1a61c9858517d1 0xd3415c807b19e9)) (q (w 0x2a7413a82f30a86 0x1b40058eb7006e 0x1f2c71a843f0862 0x15c02f85650eca) (w 0x16426b81490d32 0x1d1c3d28d8f0f22 0x136c4d7865d00d2 0x223c4bf805d09c2))) (q (q (w 0xb443589d104ca 0x2e0038965138a 0x1ec38a8cf50209 0xd3415287a30132) (w 0x363c00582e7036a 0x259402e84db09c2 0x5244e88265138a 0x1974447897f00d2)) (q (w 0x1c4d7802d10d6 0x2e4d089d7092e 0x210c40e87d11c15 0x173c36e81a716ba) (w 0x21ac4d786990016 0x26844eb865d005a 0x3c4c8816d000e 0x16ac38d81768017)))))) (q (q (q (q (q (w 0x143c0ed87d50f96 0xb44358149138a 0x26ea01bc007135e 0x1e1c14d80138026) (w 0xecc7058d8f1aca 0x1ea453c8b270f96 0x21ac4d789c512ca 0x15e00384e1005a)) (q (w 0x41414d805b0025 0x1f543e4871b164e 0x1c016886b135e 0x3dc10480be8027) (w 0x35940ae81eb0156 0x144c70584311086 0x3746c787870026 0x11cc6e88d330726))) (q (q (w 0x5244e2896500ae 0x5c4d7802d10d6 0x26440b6803709c2 0x25fc03e80070262) (w 0x268401289d1092e 0x223c007800b1322 0x152007c49f0017 0x4e0a082c5018a)) (q (w 0x5e08a805102ea 0x48404d832906d1 0x4b43d184570e4a 0x1a423683df069a) (w 0x6d4684801712e2 0x11d406789190c96 0x1cbc50b8a930fa2 0x204c40c881d0f0a)))) (q (q (q (w 0x19742ee8bad103e 0x262c42e888100e2 0x10c584808f130e 0x173c00789331296) (w 0x5e003800b01b2 0x261c4c5804b131d 0x127c4a58043011e 0x5e003800b002e)) (q (w 0x28c00b82790015 0x12c02140178016 0x262c4c3808f1296 0x3c4c28017000e) (w 0x1c4d7400b8016 0x5e255886a801f 0xde005807f12fe 0x2504005830d111d))) (q (q (w 0x282c2874037806e 0x137c4a0832d02aa 0xde005803701c2 0x6ac062815b0071) (w 0x120401d8d848087 0x4540288fe90016 0x249c00584811b0a 0x223a01bc03713ae)) (q (w 0xdc32e89411aea 0x12a401bc00b09be 0xd4403089308077 0x120401b80910076) (w 0x3c0c48b404b8016 0x12c01d881712fa 0xdc00584810122 0xc1c2d78eb680af))))) (q (q (q (q (w 0x28046698237040e 0x137c615887b1c56 0x38415489130cba 0x1c10189371276) (w 0x21fa02cc2031272 0x197426f8d7502ca 0x2a02dc00b1c42 0x6a202cc05b00b2)) (q (w 0x388426f865d1aea 0x554724887e80b7 0x16c32e84df1aea 0x30ac724405d8016) (w 0x2c02d805d1262 0x15e01b80570076 0x15c4eb802513a1 0x16e016886a804b))) (q (q (w 0x2ec16583070df9 0x37f4500871114ba 0x197426f81491c56 0x3844e289af111e) (w 0x2c154891300b6 0x1760038057004a 0xe540a48a070071 0x16c18a8927111e)) (q (w 0x94005805700ba 0x16c2f3897e804b 0x15c00584df004a 0xf2012c0570146) (w 0x137c0258917003a 0xd444ba85611262 0x120401280370122 0xf6003803b0016)))) (q (q (q (w 0xec01b800d00b1 0xcdc48b404b807a 0xdc005804b0286 0xf433c86e10076) (w 0xde34c80250b9e 0xee44785a5046d 0x26ec06a85a3046d 0x223c09880390076)) (q (w 0x249c02183408077 0x275c09880390076 0xb4012800b10d6 0x223a01dc4a9006e) (w 0x16c007857b1bb6 0xdc012800b09be 0xee254803b0cba 0x25fc3668173162d))) (q (q (w 0x120403f88170262 0xdc01285cf0016 0x68201ec0070076 0x204c50b886b1dd6) (w 0xb41ae81cf198a 0xcdc4ba402d800e 0xcdc43f4043800e 0x1974021857b1bb6)) (q (w 0xec01e802d09be 0x960058025006e 0x2c4d084810061 0x29415b402d804a) (w 0x3844f98a171346 0xcb400580250792 0x2c50283c88063 0x1c4c1ba81cd004a))))))))) (q (q (q (q (q (q (q (w 0x24d400689990062 0xc6016865d004a 0x3f5408a81070025 0x192c08a802500a2) (w 0x944d080311236 0x28c01289a08027 0x120c70e40138026 0x9c0278cc71eba)) (q (w 0xb432e8b27142e 0x26642b085a50a32 0x4c4cb89a1001a 0x2c01283c901c2) (w 0x204c6624027800e 0x944cb802d004e 0x3d72013c0070026 0x2c9c50b8cc7021e))) (q (q (w 0x26642b085a5005a 0x4540098997001a 0x2684013891b0c96 0x38a2018c007004a) (w 0x204c3eb8d23005e 0x2664013891b0062 0x4c2bd89a1001a 0x1c0128997005a)) (q (w 0x114c4ad89348027 0x2c009897300fe 0x944d080a3004a 0x1fc229865d12a2) (w 0x944cb801312e6 0x126c005c0070016 0x96257800a8027 0x2a009c0131322)))) (q (q (q (w 0x40c0eb40279572 0x141c04681d0805b 0xb4017c4810016 0x223a016c013004e) (w 0x2f8c0c4403185fe 0xe402a82b102a6 0x70a01bc051020e 0x954084825b080e)) (q (w 0xdc06280c9064a 0x7402880311fd2 0x19e40168927022a 0x4c013802f06ba) (w 0x9c497897e804f 0x2502013c013005e 0x12bc005802701ce 0x16c4a040278016))) (q (q (w 0x9401389d0805b 0x1bbc39880cc804b 0x12bc1b0800a804f 0x1294005402f8016) (w 0x4c4d7857b02a2 0x1c012802f0cba 0x268a005c00b095e 0x3a401c40139a16)) (q (w 0x25fc0a6886a804b 0x13ec0ca402f802e 0x5f418780470022 0x99a018c69f0d6e) (w 0xf941cb8dd10046 0x2408f810d01ba 0x2714489888f0abe 0x5544bf8561124e))))) (q (q (q (q (w 0x5fc4e8849b1342 0x275c007802f0322 0x8e005899113b2 0x26840118063111d) (w 0x2714017800f0936 0x8e0c8897f1322 0x12046c2803113b1 0x10dc05440378016)) (q (w 0x47a01dc15513d6 0x38ac01d877f0e2e 0x244c0aa8b3f111e 0xdc4e880e1138a) (w 0x8c017892713ae 0x8c2408d85008a 0x105c6b0402393ae 0x143c0f980970042))) (q (q (w 0x1f2c628810d1c6a 0xd3403182d10e2a 0x40c09c89c5054a 0x2c4bf888f05fe) (w 0x8c0c8840f0043 0xbe4c88127001e 0x3b44a680650639 0x1f2c092403790d6)) (q (w 0xa9458e878509ba 0x114c0b082611b62 0xee17f814f006a 0xf626e83af0171) (w 0x9dc6d3806d0eb9 0x27ec777404385fe 0x8943db875d0c12 0x2b4375848b01de)))) (q (q (q (w 0x1d3c3cd80e30086 0xd42298955069e 0xd601e82ff029e 0x3b52021c06b02e1) (w 0xd44218159006e 0x244c4d0888f0076 0x271429e800f0046 0x25fc4358077124e)) (q (w 0xd6050802f002e 0xde26e84351615 0x55417e8bb915b1 0x3054643403b8656) (w 0xec1a78ad90b0e 0x3845da832b006e 0x33ec5ad403782aa 0x161c3c4403b85fe))) (q (q (w 0x11e17f80d30f46 0xdb429781ef1471 0x207c40c87850fb6 0x16143c4868507ee) (w 0x34a023c2ff008e 0xcac02381f119ce 0x38ac23280370076 0xbfc0708519007a)) (q (w 0x223c09c8045006f 0x2714011800f1226 0xbc49380350206 0x3c0f2897e801f) (w 0x3e0178927006a 0x8e158817b0f69 0x194408a83550005 0x41c02a80228007)))))) (q (q (q (q (q (w 0x58c09d40238ca2 0xb04026812b0212 0x14401180c5058a 0x8e3288115020e) (w 0x3c4ec81831321 0x1e44ec402f8016 0x2fa01ac00b001e 0x27443a486ad0bde)) (q (w 0x1a14340857b0cb6 0x27641ab8651135e 0x33a426b80070016 0x4540378a7701ae) (w 0x2c7440e807f05fe 0xd4032888f142a 0x3c4ec802312fe 0xbc1ae853d0a3a))) (q (q (w 0x82007c0070016 0x268400089d70322 0x19344d782ad0b6e 0x26444ec800f1376) (w 0x6003800b024e 0x8668f89e90f95 0x33841f28129014d 0x22c08f80d701ba)) (q (w 0x18c2af80090a02 0x125c24d83511342 0x26bc4e28913077a 0x3c4dd864d124e) (w 0x44e8899113b2 0x49c0818139111e 0xf5a000c0070016 0x143c1d687cb120e)))) (q (q (q (w 0xbfc26b8d7b05ba 0x223c1398c4b029e 0x93c00c80ff05be 0x21ac326835d00ee) (w 0x141c24082111b0a 0x16dc000801706a2 0x2c4ec800f1376 0x21c17786aa8013)) (q (w 0x7642e281af06b2 0x10c4a6402f8c9a 0x5840ac8ed509ae 0x27c454988430092) (w 0x206421884330876 0x2f434287891026 0x223c0a782ff0042 0x2744371857b005e))) (q (q (w 0x361422980770012 0x21ac00b83510422 0x19344d789c506ba 0x12044ec800f1376) (w 0x1c00580010a0e 0x440e980c08013 0x21440a836f1af6 0x37f419284d71896)) (q (w 0xd7444782ff0076 0x55407085070c9a 0x242db803113ae 0x249c00789bb0002) (w 0x1f52008c00b13b2 0x143c00bc0e10f1e 0x5c289402f82aa 0x4dc009403182aa))))) (q (q (q (q (w 0xc421b89eb0ef6 0x13740aa80e11c56 0x1e546244013805e 0x5c1d9874f02ae) (w 0x1374009832b064e 0x27144478e2b005e 0x27440aa80e1001e 0x249c00080090022)) (q (w 0x7941a840119226 0x249c00080090022 0x460228009801e 0x249c0f2800902d5) (w 0x4007801106a2 0xac402681628003 0x45408380eb0036 0x27641ee89ba8013))) (q (q (w 0x2c0078001022a 0x21bc007c4b50003 0x2e8c34240118016 0x3c51880008027) (w 0x6e04a8000802f 0x305c04e81fb0d09 0x197c3fe881d016a 0x2c740bc8b2703fe)) (q (w 0x7846058c090f5e 0x217c15d8453142a 0x214c48984af093e 0x218c2b0851910ca) (w 0x5c00d857b001a 0x3640088ba510d2 0x1c00788610002 0x462548000801f)))) (q (q (q (w 0x37a00bc00b1306 0x6e00b80010022 0x25c40aa803710fd 0x25d4257849f12e6) (w 0x444bb891712f2 0x40078913001a 0x254008c0070036 0x127c061401b8002)) (q (w 0x24ac000800f0022 0x8144c7402f8016 0xbc5d28011093e 0xc6007800101b2) (w 0x15ec2b781451315 0x127c04f8986806b 0x4008800f110a 0x17740494037800e))) (q (q (w 0xce4005835d1102 0xc401b849f006a 0x3c0aa89130002 0x7ea018c01b0022) (w 0xf7c34285e30b52 0x19843fe881d02ae 0x30243d78b1d09ba 0x114c05e8a151a32)) (q (w 0x842b0849f1232 0x247448f8925176e 0x244c00680311242 0x6c008800f02aa) (w 0x406c802f174a 0x2e944d6401b800e 0x2c00380d91366 0x86c536837c805f))))))) (q (q (q (q (q (q (w 0x127c25780e48063 0x3c000801b0022 0x3e00d80010f9a 0x5c5d2802312f9) (w 0x3428e80d906ba 0x46003800f0002 0x255404c847d18e1 0x22441fd87a307be)) (q (w 0x11e453c834d0f96 0x224c50a82ff007a 0x2444ca886f08a6 0x26fc4b6849f096a) (w 0x3c00e800d139a 0x2c000802f0022 0x6c41f58dd88037 0x80405780ff03c6))) (q (q (w 0x1bc6f180bf09ae 0x3cc06b810b00ca 0x127c4c7845314ee 0x11a400d8003174a) (w 0x3428e80d90022 0x3c325801d022a 0x14aa001c0070002 0x20643ed8c35023a)) (q (w 0x8d401e81f10d0a 0x127c4b880bd10fe 0x25d428c85610af6 0x8c4c0897712f2) (w 0x14741ae80170102 0x4007801d001a 0x50a008c0070006 0xd7424f82d70dc2)))) (q (q (q (w 0x6e005800f0002 0x218417f857b0025 0xbe00382bb1092 0x1e6c0fc87350199) (w 0x2a4c3ed84bb0a56 0x11c42198819072e 0x1e243428d19069a 0x15ec01085190ac2)) (q (w 0x262c4c488810bba 0x741ae894b130e 0xc008849f0122 0x1c000800d001e) (w 0x1c2400f8082806b 0x1d0c0798e0b1926 0xd340f887cb103a 0xf453c8b1d08f2))) (q (q (w 0x269c4428a1505fe 0x7400689531352 0x4f200fc0070122 0x2c740bc881d1b5a) (w 0x114c2b08a1503c2 0x33b400940378af6 0xd400f857b006e 0x127c25a8091005e)) (q (w 0x173c00d8081001a 0x400785070006 0x13ca001c01108d2 0x14741ae80170046) (w 0xc0078001001a 0x12bc0004011800e 0x4e0058003134a 0x220c17f811300e5))))) (q (q (q (q (w 0x7408a84af0792 0x2040e880110c96 0xc000800f0026 0xe00589d88003) (w 0xde403380190081 0x1b1413281c70072 0xc00087611282 0x5cc454400f92fe)) (q (w 0x29ac4eb813118ca 0x1c00089410006 0x1408240118016 0x306c372871b0482) (w 0x149c67c803f0faa 0xb9c39887390072 0x1a1401580cd004e 0x8646128d2d1926))) (q (q (w 0x15ec0a480bd13f6 0x4e0cd8376800b 0x98c0ae81a70696 0xc6c21888431aca) (w 0xb44a080031c6a 0x10dc24840178002 0x4a468585a3010e 0xe401f806701aa)) (q (w 0x181c3cf82e706fa 0x2d7434285610806 0x27ec00289f10ffa 0x5c3e587c90f9e) (w 0x15ec4478149017a 0x125c4c880e10022 0x27144d7802d124e 0x25fc000800f0b9e)))) (q (q (q (w 0x2682002c0071226 0x22002c0050992 0x3acc1628c130212 0x14432880010366) (w 0x14c0124009822a 0x1944004851d0046 0x1c001897f000a 0x250468989d6800b)) (q (w 0x102004c0030002 0x8f41bc839b0212 0x994362818b038e 0x3e00080031282) (w 0x29e44fd8c4d08d9 0x20c0fc8e288023 0x11c440c80290fb6 0x305c0588685069a))) (q (q (w 0x15ec6058b270a32 0x57400940198e1a 0x3594131834b030e 0x38d418d84311086) (w 0x274444780110f96 0x25044d78009001e 0x4001802d1342 0x2642004c007000a)) (q (w 0x40c4d08009022e 0x260028001005a 0x3e0008003002a 0x3c4c880e103e9) (w 0xb40198843124e 0x140048941111e 0xe3a004c0010006 0x1f2c00b400f8d8a)))))) (q (q (q (q (w 0x26bc4d0888f0022 0x52c0298167026a 0x1944074800f13a2 0x1400089410012) (w 0x1ab2002c0070006 0x143638b0709e2 0x3a40b38615001e 0x52c02983450376)) (q (w 0xc4a080090ca2 0x382c00c40038002 0x38ac01087cb07be 0xc443d8c2b0022) (w 0x5bc760885501c2 0x12d449980891262 0x24ec496849f0952 0x25145d2893f0ac2))) (q (q (w 0x244449a893701b2 0x4001800d1272 0x24ca002c00b000e 0x250c498849f006e) (w 0x147400280810046 0x24fc0068939126e 0xc06c8945174a 0x12bc003800b0002)) (q (w 0x63c5ec40058006 0x260058003000a 0x1584078817903c1 0x2654229800100ea) (w 0x2440c789b30af6 0x14051849f0012 0x2694003800b0006 0x2c0028003031e)))) (w 0x3095e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h20 h28 h44 h46 h58 h59 h64 h78 h79 h92 h100 h108 h116 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u37 Z1915 37),(R Z2910 u116 116)⟩,⟨⟨Z265,(R Z3951 u78 78),Z265,Z265⟩,(R u121 Z1274 121),Z2170,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z562,Z4042,Z562,Z562⟩,Z1517,(R u79 Z2427 79),Z3341⟩,⟨⟨(R Z904 u20 20),Z4122,(R Z904 u20 20),(R Z904 u20 20)⟩,(R Z1658 u92 92),Z2767,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨Z400,Z3987,Z400,Z400⟩,(R Z1337 u92 92),(R u108 (R u100 Z2258 100) 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4059,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R Z1551 u78 78),Z2547,Z3446⟩,⟨⟨Z954,(R Z4138 u60 60),Z954,Z954⟩,(R u100 Z1752 100),Z2804,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3913,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1192,(R u100 Z2043 100),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z450 65),Z4008,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1389 u92 92),(R Z2299 u46 46),Z3297⟩,⟨⟨(R u79 Z776 79),(R Z4076 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,Z1584,Z2600,Z3517⟩,⟨⟨Z1016,Z4154,Z1016,Z1016⟩,(R u100 Z1801 100),Z2842,Z3733⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3932,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1224,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨Z522,(R Z4025 u20 20),Z522,Z522⟩,(R u85 Z1490 85),Z2390,Z3314⟩,⟨⟨(R u79 Z813 79),Z4095,(R u79 Z813 79),(R u79 Z813 79)⟩,Z1609,Z2648,Z3570⟩,⟨(R u85 Z1065 85),(R u101 Z1889 101),(R Z2880 u64 64),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z3955 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3188⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4046,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,Z1521,Z2444,Z3372⟩,⟨⟨Z922,Z4126,Z922,Z922⟩,(R u101 (R u65 Z1692 65) 101),Z2776,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1157 85),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨Z404,Z3992,Z404,Z404⟩,Z1341,(R u108 (R u100 Z2263 100) 108),Z3258⟩,⟨⟨(R Z692 u10 10),Z4063,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1557,(R Z2562 u58 58),Z3452⟩,⟨⟨(R Z960 u20 20),Z4142,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1758,Z2813,Z3707⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3918 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u20 20),Z2051,(R u121 Z3028 121)⟩,⟨⟨Z499,(R Z4012 u60 60),Z499,Z499⟩,Z1393,Z2358,Z3301⟩,⟨⟨Z790,Z4082,Z790,Z790⟩,Z1588,Z2613,Z3524⟩,⟨⟨(R (R Z1039 u92 92) u116 116),Z4158,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R u108 (R u100 Z1846 100) 108),Z2855,Z3758⟩⟩,⟨⟨⟨Z178,Z3936,Z178,Z178⟩,Z1228,Z2117,Z3129⟩,⟨⟨(R u79 Z539 79),(R Z4029 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1501,(R Z2408 u15 15),Z3319⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4099,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1630 u64 64),(R u37 (R u21 Z2710 21) 37),Z3578⟩,⟨(R u85 Z1073 85),(R u101 Z1894 101),(R Z2885 u64 64),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3871,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z343 79),(R Z3959 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u108 Z2201 108),Z3207⟩,⟨⟨(R u108 Z595 108),Z4050,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1533,(R (R Z2460 u44 44) u64 64),Z3427⟩,⟨⟨Z927,(R Z4130 u60 60),Z927,Z927⟩,Z1712,Z2793,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3896 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),Z2011,(R u121 Z2973 121)⟩,⟨⟨(R Z429 u10 10),Z3998,(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u100 Z2267 100) 108),Z3262⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z4068,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,Z1566,(R Z2588 u116 116),Z3488⟩,⟨⟨Z970,Z4146,Z970,Z970⟩,Z1785,Z2824,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,Z2061,(R u121 Z3038 121)⟩,⟨⟨(R Z507 u78 78),Z4016,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u21 Z1462 21),Z2372,Z3305⟩,⟨⟨Z794,Z4086,Z794,Z794⟩,(R u79 Z1595 79),(R Z2619 u59 59),Z3545⟩,⟨⟨(R u21 Z1045 21),(R Z4162 u60 60),(R u21 Z1045 21),(R u21 Z1045 21)⟩,(R u108 (R u100 Z1855 100) 108),Z2862,Z3762⟩⟩,⟨⟨⟨Z184,(R Z3941 u78 78),Z184,Z184⟩,(R u57 Z1242 57),(R (R (R Z2142 u10 10) u46 46) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z546,(R Z4033 u20 20),Z546,Z546⟩,Z1507,Z2416,Z3325⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4114,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1641,(R u101 (R u85 Z2736 85) 101),Z3608⟩,⟨(R u21 Z1078 21),(R u101 Z1901 101),Z2899,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u121 Z2933 121)⟩,⟨⟨Z366,Z3983,Z366,Z366⟩,Z1320,(R u108 Z2252 108),Z3211⟩,⟨⟨(R Z612 u92 92),Z4055,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1544,(R u57 Z2490 57),Z3437⟩,⟨⟨Z932,Z4134,Z932,Z932⟩,(R Z1734 u36 36),Z2797,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,Z2026,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1367 u59 59),Z2276,Z3293⟩,⟨⟨(R u79 Z772 79),Z4072,(R u79 Z772 79),(R u79 Z772 79)⟩,(R Z1579 u15 15),Z2592,Z3496⟩,⟨⟨Z982,Z4150,Z982,Z982⟩,(R u100 Z1797 100),Z2838,Z3719⟩⟩,⟨⟨⟨Z139,Z3927,Z139,Z139⟩,Z1220,(R u57 Z2076 57),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z515,(R Z4020 u20 20),Z515,Z515⟩,(R u85 Z1481 85),Z2383,Z3309⟩,⟨⟨(R u79 Z808 79),Z4090,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u79 Z1599 79),(R Z2642 u116 116),Z3564⟩,⟨⟨(R u85 Z1060 85),(R Z4166 u60 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1873 37),Z2871,Z3776⟩⟩,⟨⟨⟨Z247,(R Z3945 u78 78),Z247,Z247⟩,Z1256,(R u108 Z2156 108),Z3158⟩,⟨⟨(R u79 Z555 79),Z4037,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1513,(R u79 Z2421 79),Z3331⟩,⟨⟨Z883,Z4118,Z883,Z883⟩,(R Z1654 u92 92),Z2753,Z3613⟩,⟨(R u21 Z1082 21),(R u37 Z1908 37),(R Z2906 u116 116),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R Z2911 u116 116)⟩,⟨⟨(R Z270 u5 5),(R Z3952 u78 78),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1277 121),Z2181,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,Z1518,(R u79 Z2428 79),Z3351⟩,⟨⟨(R Z906 u20 20),Z4123,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u37 (R u1 Z1666 1) 37),Z2768,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨Z401,Z3988,Z401,Z401⟩,(R Z1338 u92 92),(R u108 Z2259 108),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z656 79),Z4060,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1552 u78 78),Z2548,Z3447⟩,⟨⟨Z956,Z4139,Z956,Z956⟩,(R u100 Z1753 100),Z2806,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3915 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,Z2045,(R u121 Z2982 121)⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,(R Z1390 u92 92),(R u101 Z2304 101),Z3298⟩,⟨⟨Z777,Z4077,Z777,Z777⟩,(R u79 Z1585 79),Z2601,Z3519⟩,⟨⟨(R Z1036 u92 92),Z4155,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1808,Z2849,Z3750⟩⟩,⟨⟨⟨Z173,Z3933,Z173,Z173⟩,Z1225,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨Z528,(R Z4026 u20 20),Z528,Z528⟩,(R u85 Z1493 85),Z2394,Z3316⟩,⟨⟨Z823,Z4096,Z823,Z823⟩,(R Z1627 u28 28),(R (R (R Z2671 u20 20) u36 36) u60 60),Z3572⟩,⟨(R u85 Z1066 85),(R u101 Z1890 101),(R Z2881 u64 64),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z331 79),(R Z3956 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1293,(R (R Z2194 u44 44) u59 59),Z3199⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4047 u60 60),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1524,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3375⟩,⟨⟨Z923,Z4127,Z923,Z923⟩,(R u101 (R u65 Z1698 65) 101),Z2790,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1158 85),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨Z405,Z3995,Z405,Z405⟩,Z1352,(R u108 (R u100 Z2264 100) 108),Z3259⟩,⟨⟨(R (R Z693 u10 10) u46 46),Z4064,(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,Z1558,(R Z2563 u58 58),Z3454⟩,⟨⟨Z967,Z4143,Z967,Z967⟩,Z1763,Z2814,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,(R u100 Z2054 100),(R u121 Z3029 121)⟩,⟨⟨Z501,Z4013,Z501,Z501⟩,(R u21 Z1449 21),Z2361,Z3302⟩,⟨⟨Z791,Z4083,Z791,Z791⟩,(R u79 Z1589 79),(R Z2615 u59 59),Z3525⟩,⟨⟨(R (R Z1040 u92 92) u116 116),Z4159,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R u100 Z1848 100),Z2856,Z3759⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3937 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1232,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z541,(R Z4030 u20 20),Z541,Z541⟩,Z1503,Z2411,Z3321⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4100,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3579⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),Z2887,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z1958,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z344 79),(R Z3960 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u108 Z2205 108),Z3208⟩,⟨⟨(R u108 Z600 108),Z4051,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1537,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3432⟩,⟨⟨Z928,Z4131,Z928,Z928⟩,Z1729,Z2794,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2019,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z434 65),Z3999,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1364 u28 28) u59 59),(R u108 Z2268 108),Z3263⟩,⟨⟨(R u79 Z751 79),Z4069,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1571,(R Z2589 u116 116),Z3489⟩,⟨⟨Z971,Z4147,Z971,Z971⟩,(R Z1787 u36 36),Z2826,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3924,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1217,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨(R Z508 u78 78),(R Z4017 u20 20),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u21 Z1467 21),(R Z2377 u78 78),Z3306⟩,⟨⟨Z795,Z4087,Z795,Z795⟩,(R u79 Z1596 79),Z2636,Z3550⟩,⟨⟨(R u21 Z1046 21),Z4163,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u108 (R u100 Z1859 100) 108),Z2863,Z3763⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z3942 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u57 Z1245 57),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z550 79),Z4034,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1510,(R u79 Z2417 79),Z3326⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4115,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1647,(R u101 (R u85 Z2742 85) 101),Z3609⟩,⟨(R u21 Z1079 21),(R u101 (R Z1904 u69 69) 101),Z2900,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨⟨Z369,Z3984,Z369,Z369⟩,Z1331,(R u108 (R u100 Z2254 100) 108),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,(R Z1547 u78 78),(R u121 Z2516 121),Z3439⟩,⟨⟨Z934,Z4135,Z934,Z934⟩,(R Z1735 u36 36),Z2798,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2031,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z446 65),Z4005,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1381,(R u37 Z2287 37),Z3294⟩,⟨⟨(R u79 Z773 79),Z4073,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1580,(R Z2593 u116 116),Z3500⟩,⟨⟨Z983,(R Z4151 u60 60),Z983,Z983⟩,(R u100 Z1798 100),Z2839,Z3721⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,Z1221,(R u57 Z2080 57),Z3105⟩,⟨⟨Z516,(R Z4021 u20 20),Z516,Z516⟩,(R u85 Z1482 85),Z2385,Z3310⟩,⟨⟨(R u79 Z809 79),Z4092,(R u79 Z809 79),(R u79 Z809 79)⟩,Z1601,(R Z2643 u116 116),Z3566⟩,⟨⟨(R u85 Z1061 85),Z4167,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1875 37),Z2872,Z3778⟩⟩,⟨⟨⟨Z258,(R Z3946 u78 78),Z258,Z258⟩,(R u121 Z1265 121),(R u108 Z2158 108),Z3167⟩,⟨⟨(R u79 Z556 79),Z4039,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1514,(R u79 Z2424 79),Z3333⟩,⟨⟨Z900,Z4119,Z900,Z900⟩,(R Z1655 u92 92),Z2764,Z3614⟩,⟨(R u21 Z1085 21),(R u37 Z1909 37),(R Z2907 u116 116),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨Z285,(R Z3953 u78 78),Z285,Z285⟩,(R u121 Z1280 121),Z2188,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4044,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1519,Z2429,Z3352⟩,⟨⟨Z920,Z4124,Z920,Z920⟩,(R u37 (R u1 Z1672 1) 37),Z2770,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1154,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z402,Z3989,Z402,Z402⟩,Z1339,(R u108 (R u100 Z2260 100) 108),Z3241⟩,⟨⟨(R u79 Z660 79),Z4061,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1553,Z2553,Z3449⟩,⟨⟨(R Z957 u20 20),Z4140,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u100 Z1754 100),Z2811,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1197,(R u100 Z2049 100),(R u121 Z3026 121)⟩,⟨⟨Z488,Z4010,Z488,Z488⟩,(R Z1391 u92 92),(R u101 Z2311 101),Z3299⟩,⟨⟨Z788,Z4078,Z788,Z788⟩,Z1586,Z2604,Z3521⟩,⟨⟨(R (R Z1037 u92 92) u116 116),(R Z4156 u60 60),(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,Z1811,Z2850,Z3752⟩⟩,⟨⟨⟨Z175,Z3934,Z175,Z175⟩,Z1226,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨Z532,(R Z4027 u20 20),Z532,Z532⟩,Z1496,Z2399,Z3317⟩,⟨⟨(R Z829 u78 78),(R Z4097 u60 60),(R Z829 u78 78),(R Z829 u78 78)⟩,(R (R Z1628 u28 28) u64 64),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3574⟩,⟨(R u85 Z1068 85),(R u101 Z1891 101),(R Z2883 u64 64),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z334 79),(R Z3957 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1309 u10 10) u28 28),(R (R Z2195 u44 44) u59 59),Z3205⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z4048,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,Z1527,(R (R Z2457 u44 44) u46 46),Z3380⟩,⟨⟨Z924,Z4128,Z924,Z924⟩,(R u101 (R u65 Z1703 65) 101),Z2791,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,Z1353,(R u108 Z2265 108),Z3260⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4065,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,Z1560,(R Z2565 u58 58),Z3456⟩,⟨⟨Z968,Z4144,Z968,Z968⟩,Z1765,Z2815,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3921,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1214,(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨⟨Z505,Z4014,Z505,Z505⟩,(R u21 Z1458 21),Z2367,Z3303⟩,⟨⟨Z792,Z4084,Z792,Z792⟩,(R u79 Z1591 79),(R Z2616 u59 59),Z3540⟩,⟨⟨(R (R Z1041 u92 92) u116 116),Z4160,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R u108 (R u100 Z1849 100) 108),Z2858,Z3760⟩⟩,⟨⟨⟨Z181,Z3938,Z181,Z181⟩,Z1235,(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z543 79),(R (R Z4031 u20 20) u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1504,(R u79 Z2412 79),Z3322⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4101,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3598⟩,⟨Z1076,(R u101 Z1896 101),Z2888,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z2931 121)⟩,⟨⟨Z353,(R Z3981 u20 20),Z353,Z353⟩,(R (R Z1313 u10 10) u58 58),Z2222,Z3209⟩,⟨⟨Z602,Z4052,Z602,Z602⟩,Z1539,Z2485,Z3433⟩,⟨⟨Z929,Z4132,Z929,Z929⟩,Z1730,Z2795,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3900 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1170 85),Z2020,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1365 u28 28) u59 59),(R u108 (R u100 Z2269 100) 108),Z3291⟩,⟨⟨(R u79 Z757 79),Z4070,(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z1574 u15 15),(R Z2590 u116 116),Z3491⟩,⟨⟨Z972,Z4148,Z972,Z972⟩,(R Z1788 u36 36),Z2829,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3925,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨⟨(R Z511 u78 78),(R Z4018 u20 20),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u85 Z1475 85),(R Z2379 u78 78),Z3307⟩,⟨⟨Z796,Z4088,Z796,Z796⟩,Z1597,Z2639,Z3557⟩,⟨⟨(R u21 Z1050 21),Z4164,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u108 (R u100 Z1862 100) 108),Z2865,Z3764⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z3943 u20 20) u78 78),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1248 57),(R u108 Z2147 108),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z551 79),Z4035,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1511,(R u79 Z2418 79),Z3327⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4116,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1648,(R u101 (R u85 Z2745 85) 101),Z3610⟩,⟨(R u21 Z1080 21),Z1905,Z2901,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨Z371,Z3985,Z371,Z371⟩,(R Z1335 u92 92),(R u108 Z2255 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4057,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R Z1549 u78 78),Z2537,Z3443⟩,⟨⟨Z936,Z4136,Z936,Z936⟩,(R u100 Z1750 100),Z2802,Z3666⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,Z1190,(R Z2033 u36 36),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1384,(R u37 Z2291 37),Z3295⟩,⟨⟨(R u79 Z774 79),Z4074,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u79 Z1582 79),Z2594,Z3501⟩,⟨⟨Z985,Z4152,Z985,Z985⟩,(R u100 Z1799 100),Z2840,Z3722⟩⟩,⟨⟨⟨Z146,Z3930,Z146,Z146⟩,Z1222,(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨⟨Z520,(R Z4023 u20 20),Z520,Z520⟩,(R u85 Z1487 85),Z2387,Z3311⟩,⟨⟨(R u79 Z811 79),Z4093,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1606,(R Z2644 u116 116),Z3568⟩,⟨(R u85 Z1062 85),(R u37 Z1879 37),Z2875,Z3780⟩⟩,⟨⟨⟨Z261,(R Z3948 u78 78),Z261,Z261⟩,(R u121 Z1268 121),Z2161,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4040,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1515,Z2425,Z3337⟩,⟨⟨Z901,Z4120,Z901,Z901⟩,Z1656,Z2765,Z3615⟩,⟨(R u21 Z1086 21),(R u37 Z1911 37),(R Z2908 u116 116),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z3954 u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1282,(R (R Z2191 u44 44) u59 59),Z3187⟩,⟨⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z4045,(R (R (R Z588 u10 10) u28 28) u44 44),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,Z1520,Z2435,Z3359⟩,⟨⟨Z921,Z4125,Z921,Z921⟩,(R u37 (R u1 Z1677 1) 37),Z2771,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨Z403,Z3990,Z403,Z403⟩,(R Z1340 u92 92),(R u108 Z2261 108),Z3246⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4062 u60 60),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1554,Z2557,Z3451⟩,⟨⟨(R Z959 u20 20),Z4141,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1755,Z2812,Z3696⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3917,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,(R u100 Z2050 100),(R u121 Z3027 121)⟩,⟨⟨Z495,(R Z4011 u60 60),Z495,Z495⟩,(R Z1392 u92 92),(R u101 Z2320 101),Z3300⟩,⟨⟨Z789,Z4081,Z789,Z789⟩,(R u79 Z1587 79),Z2606,Z3522⟩,⟨⟨(R Z1038 u116 116),(R Z4157 u60 60),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1817,Z2851,Z3756⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3935,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1227,Z2112,(R u57 Z3124 57)⟩,⟨⟨(R Z538 u15 15),(R Z4028 u20 20),(R Z538 u15 15),(R Z538 u15 15)⟩,Z1500,(R Z2406 u15 15),Z3318⟩,⟨⟨Z830,(R Z4098 u60 60),Z830,Z830⟩,(R (R Z1629 u28 28) u64 64),Z2700,Z3575⟩,⟨(R u85 Z1069 85),(R u101 Z1892 101),(R Z2884 u64 64),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z335 79),(R (R Z3958 u60 60) u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2200 108),Z3206⟩,⟨⟨Z593,Z4049,Z593,Z593⟩,Z1530,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3410⟩,⟨⟨Z925,Z4129,Z925,Z925⟩,(R u101 (R u65 Z1704 65) 101),Z2792,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),(R u101 Z2000 101),(R u121 Z2945 121)⟩,⟨⟨(R u1 Z417 1),Z3997,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1358,(R u108 (R u100 Z2266 100) 108),Z3261⟩,⟨⟨(R (R Z696 u10 10) u46 46),Z4066,(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,Z1562,(R Z2566 u58 58),Z3458⟩,⟨⟨Z969,(R Z4145 u60 60),Z969,Z969⟩,Z1782,Z2823,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3922 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,(R u100 Z2056 100),(R u121 Z3037 121)⟩,⟨⟨(R Z506 u78 78),Z4015,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u21 Z1461 21),Z2369,Z3304⟩,⟨⟨Z793,Z4085,Z793,Z793⟩,Z1592,(R Z2618 u59 59),Z3543⟩,⟨⟨(R u21 Z1044 21),Z4161,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u108 (R u100 Z1853 100) 108),Z2859,Z3761⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3939,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u57 Z1239 57),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z544 79),(R Z4032 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1506,Z2414,Z3323⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4102,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1634,(R u37 (R u21 Z2720 21) 37),Z3602⟩,⟨(R u21 Z1077 21),(R u101 Z1898 101),Z2894,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u121 Z2932 121)⟩,⟨⟨Z365,(R Z3982 u20 20),Z365,Z365⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u108 (R u100 Z2251 100) 108),Z3210⟩,⟨⟨(R u108 Z604 108),Z4054,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1541,Z2488,Z3434⟩,⟨⟨Z930,Z4133,Z930,Z930⟩,Z1732,Z2796,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3902,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2025,(R u121 Z2976 121)⟩,⟨⟨(R u65 Z441 65),Z4002,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u28 28) u59 59),(R u108 Z2272 108),Z3292⟩,⟨⟨(R u79 Z771 79),Z4071,(R u79 Z771 79),(R u79 Z771 79)⟩,(R Z1577 u15 15),(R Z2591 u116 116),Z3495⟩,⟨⟨Z980,Z4149,Z980,Z980⟩,(R u100 Z1796 100),Z2837,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3926,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1219,(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨⟨Z512,(R Z4019 u20 20),Z512,Z512⟩,(R u85 Z1478 85),Z2382,Z3308⟩,⟨⟨Z797,Z4089,Z797,Z797⟩,(R u79 Z1598 79),(R Z2641 u116 116),Z3563⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),(R Z4165 u60 60),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R (R u100 Z1867 100) u116 116),Z2869,Z3775⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3944 u78 78),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1251 57),(R u108 Z2154 108),Z3155⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,Z1512,Z2420,Z3328⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4117,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1653 u92 92),(R u101 (R u85 Z2746 85) 101),Z3611⟩,⟨(R u21 Z1081 21),(R u37 Z1906 37),Z2905,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨Z372,Z3986,Z372,Z372⟩,(R Z1336 u92 92),(R u108 (R u100 Z2257 100) 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4058,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R Z1550 u78 78),Z2541,Z3445⟩,⟨⟨Z953,Z4137,Z953,Z953⟩,(R u100 Z1751 100),Z2803,Z3668⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z1191,(R Z2034 u36 36),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z449 65),Z4007,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1388 u92 92),(R u37 Z2296 37),Z3296⟩,⟨⟨(R u79 Z775 79),Z4075,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1583,Z2598,Z3505⟩,⟨⟨Z988,Z4153,Z988,Z988⟩,(R u100 Z1800 100),Z2841,Z3724⟩⟩,⟨⟨⟨Z152,Z3931,Z152,Z152⟩,Z1223,(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨⟨Z521,(R Z4024 u20 20),Z521,Z521⟩,(R u85 Z1488 85),Z2388,Z3313⟩,⟨⟨(R u79 Z812 79),Z4094,(R u79 Z812 79),(R u79 Z812 79)⟩,Z1608,(R Z2645 u116 116),Z3569⟩,⟨(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),Z2878,Z3783⟩⟩,⟨⟨⟨Z262,(R Z3950 u78 78),Z262,Z262⟩,(R u121 Z1271 121),Z2168,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z558,Z4041,Z558,Z558⟩,Z1516,(R u79 Z2426 79),Z3339⟩,⟨⟨Z903,(R Z4121 u60 60),Z903,Z903⟩,(R Z1657 u92 92),Z2766,Z3616⟩,⟨(R u85 Z1103 85),(R u37 Z1912 37),Z2909,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
