import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2722819 : Store4 := (node (node (node (node (node (lf 548869) (lf 62126769446957) (lf 1925227) (lf 15771762704)) (node (lf 7674566190327676371080) (lf 103915996946589) (lf 3080313) (lf 16644333688)) (node (lf 972865490711117960) (lf 6912794631) (lf 3326247) (lf 1925315)) (node (lf 56628540137479) (lf 999917878962077846) (lf 3391845) (lf 56628540137479))) (node (node (lf 2483200005) (lf 132504104607889) (lf 69826572574823) (lf 126454038577176)) (node (lf 1677893637) (lf 69823216672815) (lf 141304358969585) (lf 17047027838)) (node (lf 6375612443) (lf 1794253) (lf 3408183) (lf 15436873830)) (node (lf 1044928033423917192) (lf 123710025162959) (lf 3285391) (lf 1044928033423917192))) (node (node (lf 4764917767) (lf 12617949332) (lf 1657386792662171728) (lf 15302099044)) (node (lf 1677910023) (lf 1441187619047702560) (lf 3260675) (lf 13087719478)) (node (lf 88521223381137) (lf 6375989319) (lf 3408201) (lf 139653412798566)) (node (lf 4094009381) (lf 106993846205060452603936802) (lf 3449251) (lf 4094009381))) (node (node (lf 84122371432581) (lf 12685107355) (lf 679987) (lf 1597475)) (node (lf 118207768879239) (lf 680003) (lf 3473689) (lf 12885778496)) (node (lf 1368227) (lf 132505178579089) (lf 3473749) (lf 1368227)) (node (lf 7449485359) (lf 61029808365607) (lf 3441023) (lf 7449485359)))) (node (node (node (lf 1106053) (lf 106114751783081) (lf 1007723) (lf 10470227992)) (node (lf 1812127763) (lf 4362592315) (lf 1007675) (lf 12215189558)) (node (lf 120409073885339) (lf 98531217821735768159698950) (lf 3309867) (lf 16644595832)) (node (lf 96218610196615) (lf 136354476007638) (lf 3539301) (lf 96218610196615))) (node (node (lf 11074084997) (lf 3959873587) (lf 69826572574767) (lf 136349643374616)) (node (lf 86321931657363) (lf 140200686117051) (lf 141304358904001) (lf 13087703092)) (node (lf 6375563287) (lf 1925327) (lf 3522871) (lf 16644833400)) (node (lf 876603) (lf 123710025179297) (lf 3408241) (lf 876603))) (node (node (lf 13355786375) (lf 34638307581975) (lf 141303419347121) (lf 16107405424)) (node (lf 47830433718279) (lf 106115691421873) (lf 3416479) (lf 126456051843126)) (node (lf 123705863938193) (lf 7449731087) (lf 3162443) (lf 16644923512)) (node (lf 12685025453) (lf 59930162274341) (lf 3187075) (lf 12685025453))) (node (node (lf 86321394720901) (lf 4362575931) (lf 2040023) (lf 1835043)) (node (lf 18143619768341) (lf 1613893) (lf 3293467) (lf 139650862661696)) (node (lf 10773132750418740527108) (lf 679955) (lf 3408215) (lf 10773132750418740527108)) (node (lf 7449468943) (lf 1612345298024710182) (lf 83572547584016) (lf 7449468943)))) (node (node (node (lf 1204359) (lf 132504104607919) (lf 7584194661) (lf 98966247473176)) (node (lf 10134659219) (lf 69823350956087) (lf 208915397443644) (lf 14362673238)) (node (lf 103914386137229) (lf 5436399625) (lf 3244337) (lf 125358687682646)) (node (lf 8486322024707295297670) (lf 14899962010) (lf 3457383) (lf 8486322024707295297670))) (node (node (lf 11074183301) (lf 29140480991253) (lf 110620845065368920025317422) (lf 1376412)) (node (lf 99516339658901) (lf 140200551866551) (lf 141303956119745) (lf 126455917625396)) (node (lf 10551960982613844508686) (lf 15906513101) (lf 3350935) (lf 15772450916)) (node (lf 1532077) (lf 141302345375905) (lf 3506545) (lf 1532077))) (node (node (lf 1140924423) (lf 1396149973036613654) (lf 8892402629997261095088) (lf 1376419)) (node (lf 47832446984211) (lf 1153027620231151792) (lf 3547567) (lf 136351656640566)) (node (lf 123708011454617) (lf 1712209) (lf 3342667) (lf 139654083887216)) (node (lf 11611185293) (lf 13134568224772871192612) (lf 3416479) (lf 11611185293))) (node (node (lf 918828891648401540) (lf 4362575917) (lf 2089143) (lf 15435874339)) (node (lf 1261021641035644936) (lf 6778560517) (lf 3195173) (lf 1835203)) (node (lf 99517145063557) (lf 186922480205844) (lf 3539287) (lf 99517145063557)) (node (lf 16040468655) (lf 128108608659625) (lf 98965710602256) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 132504104607917) (lf 132507057823917) (lf 13087473688)) (node (lf 29138736029715) (lf 4228341815) (lf 1720444884831944766) (lf 1376363)) (node (lf 846763051944411276) (lf 180325276221448) (lf 3391797) (lf 131955757547606)) (node (lf 128104984289417) (lf 8523604055) (lf 3244397) (lf 128104984289417))) (node (node (lf 1543577607) (lf 1387137825643986964) (lf 140203907735727) (lf 1278019)) (node (lf 1237015) (lf 1581121) (lf 3187075) (lf 136351522422836)) (node (lf 2214797329) (lf 15906480269) (lf 3522881) (lf 15435915366)) (node (lf 1053944579064430754) (lf 1153045214564843680) (lf 3252619) (lf 1053944579064430754))) (node (node (lf 1677860873) (lf 4228358203) (lf 1007699) (lf 12215148598)) (node (lf 47832446984199) (lf 1153027620096835744) (lf 3178773) (lf 117660629778496)) (node (lf 319523) (lf 1513271052884099088) (lf 3293521) (lf 319523)) (node (lf 8707709976289488437388) (lf 1062977070777794724) (lf 3539325) (lf 8707709976289488437388))) (node (node (lf 113261375774854) (lf 103916399665309) (lf 2039929) (lf 1925283)) (node (lf 720660063086346376) (lf 5839118407) (lf 3162407) (lf 15436636262)) (node (lf 8412490009117514285188) (lf 1540278906820018198) (lf 3228003) (lf 8412490009117514285188)) (node (lf 1450033) (lf 132506789388457) (lf 13087408144) (lf 1450033))))) (node (node (node (node (lf 548871) (lf 62126769446929) (lf 893035) (lf 131951059927056)) (node (lf 7674638256168252850312) (lf 851282596235411612) (lf 3080313) (lf 17046683683)) (node (lf 1269787) (lf 56630687948871) (lf 3162411) (lf 16107044931)) (node (lf 10846928735012479320070) (lf 136904298930391) (lf 3424613) (lf 10846928735012479320070))) (node (node (lf 4630814725) (lf 3691421747) (lf 62129856897103) (lf 10201423896)) (node (lf 3556974613) (lf 8523341879) (lf 141304358969569) (lf 100067638165556)) (node (lf 4228128791) (lf 1925325) (lf 3424567) (lf 1835115)) (node (lf 1044931881915957384) (lf 140202833862871) (lf 3309935) (lf 1044931881915957384))) (node (node (lf 4765048839) (lf 12148048020) (lf 1657386792662171696) (lf 15436316774)) (node (lf 3691192343) (lf 11806208975238779502624) (lf 3293443) (lf 117659958689846)) (node (lf 106113677893785) (lf 7449731143) (lf 3424585) (lf 16107044971)) (node (lf 7315234853) (lf 1876069) (lf 3473785) (lf 7315234853))) (node (node (lf 92918464454789) (lf 12819325083) (lf 1666398938913718322) (lf 1335363)) (node (lf 118209782161559) (lf 811075) (lf 3490073) (lf 15772155968)) (node (lf 1351717) (lf 132506252353681) (lf 3490133) (lf 1351717)) (node (lf 4228243495) (lf 61029808136231) (lf 3473791) (lf 4228243495)))) (node (node (node (lf 1204357) (lf 97318524493969) (lf 1941739) (lf 10200834072)) (node (lf 3422740499) (lf 69823350956091) (lf 8523833403) (lf 12886278208)) (node (lf 119857237680274) (lf 963883583311200390) (lf 3326251) (lf 17046683715)) (node (lf 127005338443943) (lf 123159866687640) (lf 3359079) (lf 127005338443943))) (node (node (lf 10000375941) (lf 3691405331) (lf 62129856700463) (lf 139648178307096)) (node (lf 99516071190675) (lf 106115691372719) (lf 141304358772929) (lf 117659824472116)) (node (lf 6375858199) (lf 1794243) (lf 3359035) (lf 17047486590)) (node (lf 10994736881380318609442) (lf 141302345490641) (lf 3441009) (lf 10994736881380318609442))) (node (node (lf 13355835527) (lf 1396149973036711974) (lf 141303419314353) (lf 16644276344)) (node (lf 47832447000599) (lf 106115691323553) (lf 3449251) (lf 12214689846)) (node (lf 123708011454621) (lf 100949364644900102929432590) (lf 3195211) (lf 17046683755)) (node (lf 11879686285) (lf 1603340847750594628) (lf 3219847) (lf 11879686285))) (node (node (lf 95118293082253) (lf 4094124085) (lf 2039991) (lf 1835171)) (node (lf 18143619768329) (lf 827461) (lf 3490079) (lf 14362001475)) (node (lf 10773348923200854310916) (lf 5839151123) (lf 3424599) (lf 10773348923200854310916)) (node (lf 11879702695) (lf 1612349146650951718) (lf 10470162448) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 106114751766697) (lf 7584194605) (lf 100065759117336)) (node (lf 10403094675) (lf 4362592303) (lf 2089087) (lf 1835176)) (node (lf 720662262378037388) (lf 180325276237892) (lf 3227955) (lf 126458199326806)) (node (lf 97318121808009) (lf 1826911) (lf 3506535) (lf 97318121808009))) (node (node (lf 13221666949) (lf 33538661720085) (lf 110621361574202983892762670) (lf 12080873524)) (node (lf 99516071190661) (lf 140200551833775) (lf 141303419248833) (lf 12080472116)) (node (lf 10551960982613844475918) (lf 14027432077) (lf 3375425) (lf 131956697071716)) (node (lf 1925293) (lf 1153045214564909264) (lf 3359091) (lf 1925293))) (node (node (lf 1677795335) (lf 11437260579116744491030) (lf 9445818464107209818288) (lf 12080021539)) (node (lf 3691175943) (lf 1153027620231151776) (lf 3383707) (lf 139650191573046)) (node (lf 123708011454609) (lf 7583965263) (lf 3359055) (lf 139654620758136)) (node (lf 12684992653) (lf 1603340847750348836) (lf 3441021) (lf 12684992653))) (node (node (lf 1171471) (lf 4094074925) (lf 1892567) (lf 15436374118)) (node (lf 1261025489527685128) (lf 112163408068740) (lf 3227941) (lf 15301640259)) (node (lf 125906229469349) (lf 1761367) (lf 3318163) (lf 125906229469349)) (node (lf 12819226791) (lf 132506789404841) (lf 100065222246416) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 106114751733905) (lf 1080994218401956012) (lf 117657945423896)) (node (lf 1677893651) (lf 69823216705591) (lf 1720444884026638398) (lf 1925288)) (node (lf 846764701413179532) (lf 647235) (lf 3506485) (lf 136353804124246)) (node (lf 792726454291169416) (lf 8523604047) (lf 3309933) (lf 792726454291169416))) (node (node (lf 2617319431) (lf 1387141674136010772) (lf 1974385) (lf 1597596)) (node (lf 1677910035) (lf 35738356260913) (lf 3195139) (lf 139650057355316)) (node (lf 4362346521) (lf 5436465223) (lf 3547567) (lf 15772467302)) (node (lf 3288703013) (lf 9445746397715736690848) (lf 3375481) (lf 3288703013))) (node (node (lf 84122371432583) (lf 8254890043) (lf 1007667) (lf 12885426211)) (node (lf 100615582834835) (lf 1597507) (lf 3375385) (lf 15033958464)) (node (lf 417827) (lf 132506252353743) (lf 3375445) (lf 417827)) (node (lf 1433647) (lf 127558718357668) (lf 3359103) (lf 1433647))) (node (node (lf 1187857) (lf 106115557138605) (lf 3080313) (lf 16107044899)) (node (lf 7969714099905612644488) (lf 6912860231) (lf 3211559) (lf 876611)) (node (lf 8412526040113556504708) (lf 1540282755446259734) (lf 3309923) (lf 8412526040113556504708)) (node (lf 35737416622097) (lf 136904835899561) (lf 117657408552976) (lf 35737416622097))))) (node (node (node (node (lf 548883) (lf 11215908654132681342992) (lf 909419) (lf 136349106503696)) (node (lf 7674638256168252833928) (lf 1564735) (lf 140754200363224) (lf 17046986878)) (node (lf 155035032051730) (lf 47834057990151) (lf 3195179) (lf 16107724912)) (node (lf 10847144907794593103878) (lf 123709622509721) (lf 3457381) (lf 10847144907794593103878))) (node (node (lf 9463472261) (lf 3959857203) (lf 62129856897071) (lf 15771828248)) (node (lf 3556941829) (lf 8523341871) (lf 141304358969537) (lf 105565196386356)) (node (lf 6375612439) (lf 1695939) (lf 3473719) (lf 1925344)) (node (lf 1044931881915941000) (lf 140202833862863) (lf 3342703) (lf 1044931881915941000))) (node (node (lf 10134560903) (lf 103366241058964) (lf 1657386792661942320) (lf 1278059)) (node (lf 5838675991) (lf 1441187619047604256) (lf 3326211) (lf 15033876534)) (node (lf 123705863938201) (lf 5302181903) (lf 3457353) (lf 16108052592)) (node (lf 7315365933) (lf 59930162520101) (lf 3506553) (lf 7315365933))) (node (node (lf 92919001325701) (lf 1548349) (lf 2089209) (lf 14362001443)) (node (lf 963870385950048390) (lf 1614019) (lf 3522841) (lf 131954281152576)) (node (lf 55528894341157) (lf 1080978823360118928) (lf 3539285) (lf 55528894341157)) (node (lf 7449468967) (lf 1612349146651181126) (lf 3506559) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 132503030849705) (lf 1958123) (lf 10939990040)) (node (lf 5570224147) (lf 35738356211759) (lf 1007725) (lf 1376323)) (node (lf 119859250954395) (lf 5436399685) (lf 3178801) (lf 17047249022)) (node (lf 100616656707719) (lf 136354006220952) (lf 3408231) (lf 100616656707719))) (node (node (lf 11074117765) (lf 92484965266054652776169490) (lf 69826438291535) (lf 1277987)) (node (lf 99516339626131) (lf 140200686117047) (lf 141303956250849) (lf 15033860148)) (node (lf 10551816850932691550222) (lf 1925339) (lf 3391803) (lf 126459138850916)) (node (lf 1433773) (lf 141302345441489) (lf 3457393) (lf 1433773))) (node (node (lf 11208417415) (lf 1396149973036711958) (lf 9445818464107210014928) (lf 17046929534)) (node (lf 3691175955) (lf 141300197744817) (lf 3482023) (lf 15772074038)) (node (lf 106113677861009) (lf 14027448519) (lf 3244363) (lf 17047576702)) (node (lf 15906250925) (lf 1603340847750594596) (lf 3375485) (lf 15906250925))) (node (node (lf 112710479126669) (lf 35738221977645) (lf 2089191) (lf 15301640227)) (node (lf 10330320810210796666888) (lf 565253) (lf 3522847) (lf 14362894422)) (node (lf 99517413531813) (lf 679957) (lf 3473751) (lf 99517413531813)) (node (lf 12819243183) (lf 1071984270166769830) (lf 10939924496) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 7315693613) (lf 105563317338136)) (node (lf 10403111059) (lf 69823350956079) (lf 1720444884832075870) (lf 15302197348)) (node (lf 846764701413228692) (lf 180324605132808) (lf 3277107) (lf 14362173526)) (node (lf 128104984289445) (lf 69825364418639) (lf 3539303) (lf 128104984289445))) (node (node (lf 13221798021) (lf 1387141674136125476) (lf 132507192058063) (lf 12215091254)) (node (lf 99516339626117) (lf 864796144299327662) (lf 1157564758855909568) (lf 15772057652)) (node (lf 10551960982613441822734) (lf 15906480325) (lf 3408193) (lf 136354743648356)) (node (lf 1925295) (lf 1013431976446263456) (lf 3391859) (lf 1925295))) (node (node (lf 13745036271621) (lf 104465886920854) (lf 9445818464106941382832) (lf 12080930868)) (node (lf 5838659591) (lf 9445602264933595480224) (lf 3211535) (lf 12885450816)) (node (lf 1335331) (lf 5436465169) (lf 3178833) (lf 1335331)) (node (lf 15906349229) (lf 129757943210180) (lf 3473789) (lf 15906349229))) (node (node (lf 5301739535) (lf 106115557187765) (lf 1892535) (lf 1925155)) (node (lf 1261025489527668744) (lf 125357547602052) (lf 3309861) (lf 15302418532)) (node (lf 125906229502117) (lf 1540282755446358086) (lf 3514795) (lf 125906229502117)) (node (lf 16040583343) (lf 136904835915945) (lf 105562780467216) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 132504104607913) (lf 1067481769849749676) (lf 15033630744)) (node (lf 3556941843) (lf 8523341883) (lf 14093884496544365527102) (lf 16107503728)) (node (lf 2214813719) (lf 181426532761666) (lf 3522869) (lf 139652339056726)) (node (lf 1044931881915957412) (lf 123710025195735) (lf 3211631) (lf 1044931881915957412))) (node (node (lf 4764803079) (lf 103366241058964) (lf 62129856946257) (lf 14362574934)) (node (lf 30238247673875) (lf 11806208975238779502624) (lf 3227907) (lf 105565330604086)) (node (lf 4362346513) (lf 6376005711) (lf 3211591) (lf 131956831289446)) (node (lf 4094042157) (lf 1153045214162190496) (lf 3408249) (lf 4094042157))) (node (node (lf 92918464454791) (lf 94905178124558541550665754) (lf 811091) (lf 12886237248)) (node (lf 118207768879251) (lf 565315) (lf 3408153) (lf 125357211287616)) (node (lf 811043) (lf 132506252353741) (lf 3391829) (lf 811043)) (node (lf 3288719399) (lf 1892455) (lf 3383707) (lf 3288719399))) (node (node (lf 26939175854089) (lf 106115557138589) (lf 3080313) (lf 16107462768)) (node (lf 972865490711134356) (lf 6912925767) (lf 3227943) (lf 1925187)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3342691) (lf 1368103)) (node (lf 62126769446959) (lf 136905372803241) (lf 15033565200) (lf 62126769446959))))) (node (node (node (node (lf 9518817198302440767492) (lf 11216124826914795126800) (lf 876643) (lf 139647641436176)) (node (lf 1543675923) (lf 35738356244535) (lf 1040507) (lf 12080971828)) (node (lf 120407060603027) (lf 56630687883271) (lf 3244331) (lf 16643981379)) (node (lf 100617059377319) (lf 136904298930329) (lf 3506533) (lf 100617059377319))) (node (node (lf 10000343173) (lf 3557187603) (lf 69826572574799) (lf 131951596797976)) (node (lf 10182836929063844724740) (lf 106115691405495) (lf 141304358904033) (lf 12080144436)) (node (lf 6375858209) (lf 1794255) (lf 3506487) (lf 16107962480)) (node (lf 483375) (lf 1144036915530088654) (lf 3375473) (lf 483375))) (node (node (lf 11208302727) (lf 1499191) (lf 1657386792527724592) (lf 1925276)) (node (lf 30238247673863) (lf 1441187618913386528) (lf 3350935) (lf 125356540198966)) (node (lf 106113677893777) (lf 7449862223) (lf 3490121) (lf 16643981419)) (node (lf 11879686309) (lf 55531981545509) (lf 3539321) (lf 11879686309))) (node (node (lf 92919001391241) (lf 35738222026805) (lf 2040039) (lf 14362632278)) (node (lf 1253401) (lf 1630403) (lf 3244315) (lf 136352327729216)) (node (lf 55528894275589) (lf 712787) (lf 3359063) (lf 55528894275589)) (node (lf 7449600047) (lf 1612349146651181094) (lf 3539327) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 106114751783057) (lf 1941613) (lf 11275534360)) (node (lf 82814444134824463330082835) (lf 4362592311) (lf 892989) (lf 1597608)) (node (lf 119859250946194) (lf 4765294601) (lf 3211569) (lf 15034138710)) (node (lf 127005338427527) (lf 14967070875) (lf 3424615) (lf 127005338427527))) (node (node (lf 13221601413) (lf 1482805) (lf 69826438291503) (lf 1335452)) (node (lf 86321931657349) (lf 140200686117039) (lf 141303956250817) (lf 125356405981236)) (node (lf 10551960982613844508694) (lf 1053962173398220994) (lf 3522875) (lf 15301697636)) (node (lf 1417379) (lf 141302345441441) (lf 3482023) (lf 1417379))) (node (node (lf 1122313) (lf 1396146124410372118) (lf 9445818464107210014896) (lf 1376291)) (node (lf 5838659603) (lf 869299194305052832) (lf 3514795) (lf 131953610063926)) (node (lf 123705863905425) (lf 14966989007) (lf 3293515) (lf 136355548954736)) (node (lf 12684992677) (lf 1603336999258325028) (lf 3391869) (lf 12684992677))) (node (node (lf 112710479093893) (lf 4362575925) (lf 2089175) (lf 15302156388)) (node (lf 1261025489527685140) (lf 6778560517) (lf 3178789) (lf 1835075)) (node (lf 125905692598437) (lf 565269) (lf 3490135) (lf 125905692598437)) (node (lf 11879702671) (lf 132506789404901) (lf 11275468816) (lf 11879702671)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 13429734148749317144620) (lf 10201096216)) (node (lf 1220629) (lf 8523358271) (lf 1720444884832075838) (lf 15436415078)) (node (lf 846764701413228684) (lf 180325276237832) (lf 3375413) (lf 15772336214)) (node (lf 128104447385737) (lf 6376054863) (lf 3178861) (lf 128104447385737))) (node (node (lf 1105927) (lf 1387141674136125460) (lf 132507192058031) (lf 12886179904)) (node (lf 810733704834072708) (lf 1144019321196298414) (lf 3162371) (lf 131953475846196)) (node (lf 1318945) (lf 13758931085) (lf 3440961) (lf 139653278580836)) (node (lf 1925307) (lf 1153045214564909216) (lf 3539315) (lf 1925307))) (node (node (lf 1677795333) (lf 1531963) (lf 1007715) (lf 12214255651)) (node (lf 5838921751) (lf 1153027620231053472) (lf 3391763) (lf 13087801408)) (node (lf 303139) (lf 7583965201) (lf 3211601) (lf 303139)) (node (lf 15906218125) (lf 129757943210148) (lf 3506557) (lf 15906218125))) (node (node (lf 9961593105863934074886) (lf 106115557187741) (lf 1761463) (lf 1335403)) (node (lf 119307280507017) (lf 1630279) (lf 3326245) (lf 15435874371)) (node (lf 125906229436549) (lf 1540282755446358038) (lf 3162467) (lf 125906229436549)) (node (lf 8781505959783715618958) (lf 136905372803301) (lf 9664225296) (lf 8781505959783715618958)))) (node (node (node (lf 2483101701) (lf 132503030800529) (lf 1957999) (lf 125354526933016)) (node (lf 29138736029701) (lf 4228309039) (lf 1153061708313116862) (lf 16644374648)) (node (lf 4228128795) (lf 1679555) (lf 3359031) (lf 15302656100)) (node (lf 8560081976655523119240) (lf 140202833862875) (lf 3244399) (lf 8560081976655523119240))) (node (node (lf 2617434119) (lf 12617949348) (lf 62129856946225) (lf 1835164)) (node (lf 47830433718291) (lf 1441187619047702576) (lf 3252619) (lf 12214362166)) (node (lf 35736342700049) (lf 7449747535) (lf 3375433) (lf 136354877866086)) (node (lf 7315267629) (lf 6913040483) (lf 3424633) (lf 7315267629))) (node (node (lf 92919001325703) (lf 12819341499) (lf 811059) (lf 548899)) (node (lf 100615582834823) (lf 581699) (lf 3424537) (lf 126456722931776)) (node (lf 1351843) (lf 123709085556881) (lf 3424597) (lf 1351843)) (node (lf 4228259887) (lf 61029808365639) (lf 3408255) (lf 4228259887))) (node (node (lf 44532435656713) (lf 106115557073053) (lf 3080313) (lf 16643981347)) (node (lf 972865490711134344) (lf 5839052807) (lf 3309863) (lf 1597547)) (node (lf 56628540203047) (lf 14967054551) (lf 3375461) (lf 56628540203047)) (node (lf 35737416605713) (lf 1117024664621465828) (lf 125353990062096) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f23aac2fd06e9 0x12623abc0b502e2 0x1d6e1518759890e 0x6e23aec36706ed) (w 0x1262154c2a9055e 0x17442c0475f88b2 0xdea3b0c5a90b03 0x3cc26d84d30ace)) (q (w 0xcde19b80708ec7 0x1d9611180a3046d 0x159a3b3c27d0481 0x1dae29f87698bba) (w 0x136c28fc5dd0a3d 0x88c077824d0edb 0x17442e7476f8146 0x12e4277816a8ee3))) (q (q (w 0x3ba3b9c007096e 0x108424b47758196 0x127c23882b48eef 0x46c130810e856b) (w 0x1da426d47798226 0x3cc3bec3770ef7 0x116c126477f80b2 0x149c3c1c4990f03)) (q (w 0x15bc26584cf0bc2 0x11841bb47858ad6 0x1e26111824c8f0f 0x17742ed478b81ae) (w 0xde23c7c5cd0f1b 0x1e4e1b3879181ae 0x35c1cc878506ed 0x1dc42d4479586ce)))) (q (q (q (w 0x1e661df83e48f2f 0x11fc2ed85dd0b75 0x159c2ee855a8f37 0x134c2d984628f3b) (w 0x1e7e2e885348b67 0xdc23d0c5cb0a95 0x128c242479d8f3a 0x16442d7856c8f47)) (q (w 0x1e9e28f85168f4b 0x1b723d4c5d10ab9 0x1eae34586e707f6 0x132e26585bf08fd) (w 0x12523d6c79f0a31 0x17042af47af890e 0x133c28d82388abf 0x116424a44cf8ac6))) (q (q (w 0x11fa3d8c37508b3 0x132626487b38b7a 0x1ede1b887b58aba 0x121c24b47b986ce) (w 0x5cc39881b88f77 0x12623dec15f02da 0x1f0624387bf8522 0x14da3e1c5dd0a65)) (q (w 0x1f1616284cb8996 0x176c26985330589 0x1f1e28f853289a7 0x14623e4c2130371) (w 0x88c11c84c98992 0x1f3610e82d88f97 0x1c723e7c2230471 0x169a3e8c46508d2))))) (q (q (q (q (w 0x15cc2a747d38bba 0x1f560d5831d0a12 0xd161a283490f61 0xd260d584c70a15) (w 0x142e28c85d10b79 0x126a3d8c18d04a9 0x71c0dc47d78842 0x14662e885188fb3)) (q (w 0x1c2634087090035 0xdc23edc5750a35 0x1582267c223099e 0xdc43eec5850b5e) (w 0x61c12a47df879e 0xac615881b88fc3 0x158a3e1c7c30bb5 0x54435245638aea))) (q (q (w 0x54436c47e38d5a 0x50c36d47e58e1e 0x17042df47e7828a 0x162a3f5c5370fd3) (w 0x11841b8458b8bba 0x142628481aa8fdb 0x125c3e9c7d30bb5 0x11f426685c28fdf)) (q (w 0x1084266c4450b5a 0xe4608383908fe3 0x1dda3f9c21d05ad 0x1d7c1bb44d389a6) (w 0x1fde23b86588feb 0x1b4c06f80db0035 0x1f1c16047f98e1a 0x1fee2e085d28f8f)))) (q (q (q (w 0x92a3fec51f0b99 0x1f1c12547ff8522 0x1e7c2e747c78522 0x1e7e05781008b9f) (w 0x1672400c3350835 0x1676218831d0f42 0x17842b5c5c10ad5 0x148a401c3750f43)) (q (w 0x20162f085238b82 0x141c403c5b90979 0x201c2a64809800e 0x184a403c31d000e) (w 0x88c11a480b81ae 0x203e22b83cc901b 0x15762ae85d10a81 0x92a408c2910589))) (q (q (w 0x131c26248138446 0x7342248800898b 0x5cc1eb81a507b6 0x112622e83ca839b) (w 0x149c263c5750add 0x204a400c3750adf 0xa9c16948158522 0x206617586dc902f)) (q (w 0x1b3a185c2e70615 0xdd240dc6c70822 0x1eb4160481d86ce 0x15bc1bd47ad846e) (w 0x173e2e78490903f 0x1242410c56f049d 0x15d42a348238826 0x209621f84908a8f)))))) (q (q (q (q (q (w 0x174a272c4d109c9 0x12f400348278abe 0xd4422644bd897e 0x1154198841c889b) (w 0xbac3634331889e 0x14a62688528897f 0x1472414c0a30f9d 0x86c04244d189a2)) (q (w 0x202640481aa9057 0x6aa416c175047d 0x115c1e545078a0e 0x15362a6831c905f) (w 0x6e2418c2750371 0x16b213cc28104f2 0xbac18945ad8b5e 0x20d606180ee9067))) (q (q (w 0xc4a41bc5810a81 0x73c12048398a8e 0x20ee0518238839f 0x20f606182a30edd) (w 0x18ca2a2c5af0a89 0x15741b8483f8146 0x210622d87be8abb 0x942421c0590bdd)) (q (w 0x116c24c48458186 0x1db63b680f2908f 0xdc4424c7a909b9 0x12e425b80069097) (w 0x12e61518844896f 0xde2426c7690a2d 0x32c3ba884f8ef6 0x994167485186ce)))) (q (q (q (w 0x2086410837890a7 0x21560ab815b1075 0x137a42bc0c3049d 0x216629b84df8b82) (w 0x2176162885b81de 0x93a42fc28f04a1 0x11841bc48618446 0x216642c80f290c7)) (q (w 0x3bc27187db046d 0x219622d82368fb7 0x204a3cac2a30f29 0x9cc2484867851e) (w 0x15ac1ba48698826 0x94c2b7837890d7 0x20c613d883090db 0x21be24a87d30885))) (q (q (w 0x8da438c3870909 0xcd41eb48738f4e 0x216c163487587b6 0x21de2ee857e90b7) (w 0x21e61cc82970931 0x160c11c845f0799 0x174c29d85c10a3a 0x1db4422451d8bb2)) (q (w 0x110a3b6c2910186 0x115c24e47ef8fde 0xe641bd484587ca 0x11741f2487b85fa) (w 0x83c418487d86f2 0xaa2107c2d705a6 0x85e16982d9042e 0x125243fc357062d))))) (q (q (q (q (w 0x21dc2ed48818842 0x220e2e085e08bb7 0xf4c24887fb0b05 0xb5c0a58282910b) (w 0xb640e3823c8507 0x9dc13f81b8838f 0xb640e5811a910f 0x20641b841cb8296)) (q (w 0xfac3d283789113 0x22360a582d89117 0x1f52447c8370629 0xc52448c42d085e) (w 0x17042d5476b8ed6 0xf9c2c784431127 0x225e02380fe912b 0xefc21084111129))) (q (q (w 0x22661cc875a912b 0x221a44dc7610885 0x227616b82d90556 0x8440dc8887102d) (w 0x160a44fc89d0432 0x1f741e545838b82 0x220e441858e9143 0xeea2c8c5af0b21)) (q (w 0xef2451c35b0742 0xe741db48a586ba 0x22a62088490914f 0x221617584111109) (w 0x3f22c2c5af0b09 0x150a013c0ff004e 0x8640dc45439126 0xb4c16c82a70556)))) (q (q (q (w 0x16be3fd85be8433 0xdec3fdc7690b75 0xdda455c2fd08f6 0x22b61b3847b0ff6) (w 0x159a457c79b0eb1 0xde41e7856790ee 0x21de1df82fd05d6 0x11ea3ecc1ed0fb1)) (q (w 0xadc16747fb8ff6 0x22ce1cc88ac9163 0x1a45ac3570631 0x16bc23d44c5898a) (w 0x99414282d28b5f 0x22e61088830916f 0x2e407188b30e2d 0xb5c15588309177))) (q (q (w 0xacc15848bd85b2 0xace0bb82428563 0x108416187c30935 0x11142a183168587) (w 0xf9a45fc3570842 0x73c12148c1877e 0x16fe44985be839f 0x26005800901c9)) (q (w 0x3962f284c706f9 0xb0a2aec55d0629 0x110a161c399052e 0xbf436f48938842) (w 0x14e629d85389187 0x111a462c1eb04a9 0xd8c04248c786ae 0xbf41df83e89193))))))) (q (q (q (q (q (q (w 0x21e43d083769197 0x222a466c4870732 0x163a445c42105fa 0x91c3fb458f8b82) (w 0xaac46282d68b83 0xdd417e873e8fef 0x17841cc886a918b 0x13b629d84ec90d7)) (q (w 0x1f12467c48710f1 0x22e410c48d1852e 0xe643ac4219917a 0xb40e881789173) (w 0xbe017833683a3 0xbca0e8c15f03a1 0xb9417a42f385ca 0x6460b0819085eb))) (q (q (w 0x107219bc40b0835 0x57c0bc441b8816 0x5ee0af817a82f3 0x1d9a20ec15f0fb1) (w 0x100c20b47d98162 0x60e0ac8182882f 0x8b20c2c1590309 0xb7c184422d82b6)) (q (w 0x5a60ab81688613 0x10c2219c4050865 0x101c1e04431880a 0x5ae0ab816a8783) (w 0x21ea3fcc6850ff1 0x35c42f487b818a 0x1db609d876c917b 0x22421a2c3950689)))) (q (q (q (w 0x55c3b94891880a 0x130e26180068ee7 0x1a25dc4bb000d 0x135c04740078982) (w 0x130628181aa811f 0x8b20d5c5050355 0x145411644d78a26 0x140e295825c845b)) (q (w 0x972282c52d04b9 0x152418e425d8a5e 0x14562a5831c8a27 0xc72295c54f0639) (w 0x154c1a5431d8aa2 0x14b62bc83c08697 0xf02297c57d0781 0x15dc1e045498af6))) (q (q (w 0x152e2da84628783 0x140a231c5b708c5 0x17741a545038bba 0x23e2e8808e8697) (w 0x152a282c5d10a09 0x15d4271454b8ba2 0x13ae2ba84ea89c7 0x13e212ec53b04b9)) (q (w 0x172426044f98b92 0x144e2e485128983 0x13c21e0c5c90781 0x172c25d44f18b96) (w 0x6ae2e581aa8977 0x13ca28ac5cb0a29 0x16e427e44f38b72 0x135e2dc84d689fb))))) (q (q (q (q (w 0x1a296c5b90a59 0x15cc27440078b42 0x14ee2b9855889d3 0x14aa261c5730985) (w 0x14c427b452b8ae6 0x1406298850089ef 0x6a298c7010035 0xb9400d4325864a)) (q (w 0x153e330801a85cb 0x6a2a8c6ff0035 0xb9c00d42db85b6 0xc7e18f801a85cf) (w 0x6a195c32b0035 0x1bd400d45538d1e 0x15ce36b801a8ab3 0x6a2bac70d0035))) (q (q (w 0x1bb400d45778e0a 0x15ee360801a8af3 0x6a2bec6f90035 0x1bc400d45a18c32) (w 0x16de354801a8b6b 0x6a2dcc5f90035 0x64197401b8c76 0x3e007832e8033)) (q (w 0x14c200ac015065d 0x5542a7432f8cf2 0x153e33b85508a63 0x14ba16dc66305b5) (w 0x5742a4452f82ba 0xf060ae83c08a93 0x154a296c15d0a59 0x19bc2ac45518ca2)))) (q (q (q (w 0x156632e85728aa7 0x15da2b9c6850ae9 0x199c2bc45758cfa 0x15e632c857a8aef) (w 0x16822bdc6730af9 0x19ac2da457d8c1a 0x16d632a85b68b43 0x6a2dbc5ed0b71)) (q (w 0xfec0e6401b8c5e 0x72e13f81ca839b 0x20222dcc4cb058d 0x5e22e4c227044a) (w 0x5e612181cf0052 0x3c00a80190e11 0x36c38441cf8e92 0x35c12645cb81be))) (q (q (w 0x14a412645d1851e 0xa8c44c85dd8bce 0x17e606b85ed8446 0x8da30cc1730485) (w 0x142e111847d0a16 0x18ee23f87eb0581 0x10444634661852e 0xbf435846798406)) (q (w 0xdac17f84bc8d1f 0x14aa354c37706f6 0x108435846c1872e 0xbac39b46d78d6e) (w 0x1bc611185d08ddb 0x1e2a37ac1710485 0x1be6147822310e6 0x16d237fc7850eb9)))))) (q (q (q (q (q (w 0x111a380c0df01b6 0x16fe1ab847b0b7e 0x212382c2af05ad 0x74408d470d86a2) (w 0xda440341d1847a 0x1ea43f682368fd7 0x30c3c148738a32 0x8a440447838546)) (q (w 0x100c20284429013 0x8ae115824c918f 0x25c1b848d3817a 0x3ba46bc7a911ab) (w 0x93246cc09b0176 0x150c18c48db88c2 0x237621083e48a87 0x1a404248df877e))) (q (q (w 0x238e22d824a91c3 0x1262472c2eb0631 0x30c12648e7853a 0x4be276812e91d3) (w 0x1bcc475c4110795 0x1242476c2dd05c6 0x22a2477c4030812 0x8a42a548f1890e)) (q (w 0x77c0f0849691e7 0x77c0ee88e311eb 0x23de260850c91c7 0x9422aac5130aa9) (w 0xfa247cc1df03ba 0x16142e148fb8082 0x23fe1a383e491fb 0x171a47dc03f11f5)))) (q (q (q (w 0x1204079890189ca 0x1442482c0c31207 0xefc1e54907897a 0x242e48084829213) (w 0x1242486c3bf11f5 0xb02487c415037a 0xf142d949118516 0x20bc2484913891a)) (q (w 0x245624783d2905f 0x245e13482890581 0x203e20a880f121d 0x3c00c80150aa5) (w 0x24662a385c4921f 0x167c218491b8632 0x247e14982c4923b 0x248620184070795))) (q (q (w 0x105a491c48b092d 0x10c22cdc52b0b36 0x9a448849258b4a 0x3c00a85769223) (w 0xb02493c7170032 0x1da494c4df0a6e 0x2104126407789aa 0xc6226ac51f0f1a)) (q (w 0x1262270c4e10a8a 0x168c21848418f1a 0x24b614282d09257 0xb022cac5290b29) (w 0x57c11f45cf8b9e 0x24c613e823c925f 0xb62499c5810795 0x147c12642218442))))) (q (q (q (q (w 0xa4426a49358a66 0x134e24384d289ab 0x81a48fc1fb123d 0x5fc12548f791ee) (w 0xcec1f2428d851a 0xb741894937867e 0x7fc163493985be 0x24f60e181689277)) (q (w 0x124242fc0c310bd 0x2c4120493f84de 0x1084243886e9283 0x104424387ee90df) (w 0xaa413d81c68fdf 0x5e408041c78956 0xd5c2a1867882f3 0x1ece2c087b28a87))) (q (q (w 0x22fa4a1c7950d11 0xbac18a48bf85fa 0x251e2c083d2928b 0x1d724a4c0610201) (w 0x1da43aa494b8ed2 0x108c17d83e4929b 0x254606b875c929f 0x254e07e80450201)) (q (w 0xdea4aac5bb08f5 0xd141a5495785fa 0x1da421382f9068b 0xe2c242434b8f1a) (w 0x256e3d283e492b3 0xefc475495d86f6 0x5a4279854c91d7 0x25863d283e892bf)))) (q (q (q (w 0x22043e9c7d30881 0xbac3ef49638842 0x162c43e4965877e 0x252c26d487d8ed2) (w 0x22ce06288b29297 0xdc24b3c883092d 0xa0441648a19142 0x222e1b3888a905b)) (q (w 0xf32224c44906e1 0x1e6c24b4969877e 0x5fc404496b890e 0x2026128824d11a6) (w 0x25b60ac815b0495 0x17da4b7c0cb06f1 0x4dc0a480f300b2 0x1424274810492e3))) (q (q (w 0xb1403e81ff025a 0x52c07985f70daa 0x18e432f81370292 0x25d63fd896e92e7) (w 0x23b24bbc2e105be 0x28c3db48ed8f66 0x10724bcc2dd05c2 0x98e16c82d304c6)) (q (w 0x12cc0a587cd0d19 0x1c0c31c827d0dde 0x1c2a20ec9790d4e 0x25ee1db84ab090e) (w 0x11fc4bec51f0b75 0x88c4c0c24d12ff 0x261611182369307 0xeda4c3c2910e15)))))))) (q (q (q (q (q (q (q (w 0x262e0a889898962 0xed403084ad06c9 0x2bc0a28101076e 0x1943cf498d8c72) (w 0x264627280ee931f 0x18e408386f505b5 0x1ea416e88d50d1a 0xb7c170896f0ad2)) (q (w 0x128c4c386d49327 0xdc24c3c3b71312 0x264c35389898146 0xb7c4b785690f52) (w 0x264e37582dd05c2 0x1a324cac28f0589 0x209424b499787fa 0x17344ccc2bf104b))) (q (q (w 0x152c2d985350bbe 0xb8c170822304de 0x18e24cdc291090e 0xe1c377499d828a) (w 0x1afc23489930c2e 0xe3c1c88638933f 0xe444c682da8723 0x264c30b899f0dde)) (q (w 0xe3c19083270d7e 0xe64072439188d2 0xb8416f80d7119e 0xb8416f896e81cb) (w 0x262e1c3898a931b 0x25ec4c9c5b312a9 0x1e4a4bdc2e305c2 0x267e23f85bb0ed2)))) (q (q (q (w 0xe144d0c6eb05be 0x544111897b1347 0xe3c1c887070dde 0x1f6431c497b8d7e) (w 0x9124bdc97b0d4e 0x52c16d811b005a 0x25c31c810704fa 0x11fc2de87a906e2)) (q (w 0x1a9a016c2dd05c2 0xe44383802d12f2 0x1c2a016c97b0c2e 0x1bba083c48708de) (w 0x23f41e5402d805a 0xb8c16e88fd88fa 0xb8416f879092f7 0x26961a889388f23))) (q (q (w 0x25ea4d3c3630771 0x1e4c375497b8822 0xed24d4c2df070a 0x5144d489ab934a) (w 0x6ac03e80769353 0x23e4079812d04e2 0x139427682c1122e 0x1f142e385390a52)) (q (w 0x1bec32f831b08fe 0x30c09d828f0006 0x151c4d486388007 0x11fc2dd85c50ed2) (w 0xa03bc707071e 0x1dc001c6170206 0x1c1c01686d50d7e 0xde2016c6ef0722))))) (q (q (q (q (w 0x5cc11e40778ff6 0x4be097857080fb 0xb8c170825b11e5 0x151c1c989aa84b7) (w 0x267423f85c5115e 0xe14237870b0522 0x1be03787788723 0x1eda479c91908fd)) (q (w 0x4bc1be47b7812e 0xde2097c2e105be 0x1a324d4c2e105be 0x246418a49ab80ca) (w 0x1e44375491988fe 0x1afc36a86ef0722 0x3c16d47918ff6 0x13c18a49ad8032))) (q (q (w 0x26c64d58100935f 0x3e24d9c4871325 0xde40a880b9135e 0xb8416f86eb0712) (w 0x16ec3b4847905ba 0x1bba4dac5c50a8e 0xdc404b89b5070a 0x16f43d482dd05c2)) (q (w 0x26de0a886ee936b 0x40404a89ab05b5 0x1e444db89b501fa 0xb842de87a911aa) (w 0x8f23c8c47f05ba 0x9f4086426384c6 0x43637e826304c2 0x1c0a4d5c1730d19)))) (q (q (q (w 0x18e24bdc4b312f6 0x1bbc4bd810d0296 0x90c01689ab0de6 0x43616e82e10f6e) (w 0x25ee06182850499 0x152a4d5c4f302d5 0xb8423f85bd020e 0x88c4bb86eb05c6)) (q (w 0x1e4430b810d0d4e 0xc36a41078d7e 0x41e35f8791020e 0x2bc08d802501f5) (w 0x4363bd80ee804b 0x1dee1c3815101f9 0x2142086c10d06f1 0x88c47447918146))) (q (q (w 0x26d603380f892ef 0x9bc49ac9350581 0x26e60a280fc936f 0xe1c049809501f9) (w 0x93405c80249377 0x1a9c111854b0a42 0x43c05782610482 0xb8c17089bb05b6)) (q (w 0x5141518487070e 0x96232870b0c72 0x9861c384b10909 0x1bac14788010f15) (w 0xe4c17082df0746 0x1ddc44183e49003 0x26ee17182df0842 0x12124dec3f50d19)))))) (q (q (q (q (q (w 0xa1416b4997932e 0xb401286be937f 0x9637781070e0e 0x25bc26385e51131) (w 0x1bda016c2e105be 0x11a437549bd937a 0x256c4d4402d805a 0x1bac37b80cb0842)) (q (w 0xb8c16f846908ce 0x94016861692b7 0x9635f81070e0e 0x14a4016c2a312ed) (w 0x270e0a583b89383 0x944e2c4650e15 0x26ea012c1070e0e 0xa3c36a41078522))) (q (q (w 0x35c09b814b025e 0xf2c3b08440825f 0xb7417089888ec3 0x1b5424381069313) (w 0x12b4258870b0e06 0x21dc37941078946 0x25c121816302e6 0x32c16e82e106e2)) (q (w 0x1ea44c486a70d1a 0xe1c30b898d0ad2 0x12124e3c6ef131b 0x16407943f787ee) (w 0xd3c23283a69393 0xe9e1db83bd071e 0x54436a80e51389 0xe3c097810a81cb)))) (q (q (q (w 0xc4a081c1030726 0x151408183b306a2 0x39430b896f0ada 0xb8416f8107074e) (w 0x271c377801105ba 0x11a401286eb0dee 0x2202008c4670d7e 0x35c1be40e5890e)) (q (w 0x41e22d89808207 0xb8c17082231325 0x4be4d087068217 0x152a1c7c05f0d19) (w 0xe4409743a78446 0x4438380030e0e 0x1baa001c6ef0d7e 0x4be05c80e11352))) (q (q (w 0xe1437582dd0f71 0xb5c10488868723 0x18e40e582a905a6 0x25c3ca870b0956) (w 0x198c1c286eb0722 0x72e34681510dfa 0x40409780970f39 0xb841c781cb01fe)) (q (w 0x22ba097c15105ba 0xe3e1c981cb8546 0xa8c1c8c42112d5 0x23ce47989a49303) (w 0x1a9c04b827d00f9 0x10744bc837111da 0x11fc34685bd0f52 0x1c1c30b82dd05c2))))) (q (q (q (q (w 0xc36a812f0c72 0x9400887070dde 0x9f408a40038d7e 0x30c4b840118296) (w 0x4be09d82c0804b 0x45413288ed851e 0x14e4272802512e3 0x1afc001847f0b8e)) (q (w 0x1ea416e82e111aa 0x9631c847f0b7a 0x25c35380110c71 0xb7417083711312) (w 0x1b5400187b50023 0x268c30b4025804a 0x1742012c6bf004a 0x1ed623f85c70a52))) (q (q (w 0xcd430c80b305e5 0x1a340b983d707b6 0xb8442580ee91ab 0x9942e7484b85ba) (w 0xbc1478119020e 0x18e40a581490daa 0xc061884b012e 0x103c1ed86bf026e)) (q (w 0x1a340b983d70832 0x1efa017c8d50c2e 0x1b5438584870f36 0xef41c984b3094e) (w 0xbc4798119876a 0x25ca017c0250d7e 0x23b448f828f04b6 0x18e40a485f70186)))) (q (q (q (w 0x13b43d480110daa 0x171c2de853909ca 0x1afc00180050df6 0x30c4c8425b826e) (w 0x1a3220cc4810b8e 0xeca017c02f07f2 0x267430b43b38746 0x13d429d835900b2)) (q (w 0xd4408c81690636 0xf2c49c83150386 0x17142c08547079e 0xbc37984810b7a) (w 0xb8c16e800105be 0x10ec11780250d7e 0xbe00a89ac8003 0xc6e0ce81f305ad))) (q (q (w 0x18e2017c6fd005d 0x1ea400886d512e2 0x171c2de825b0a72 0x4635f800308fe) (w 0x17dc12dc14f0201 0x24e418a8357009e 0xb7c23d85c50a8e 0x4381802505ba)) (q (w 0x2462000c0110c2e 0x2008c2dd05be 0x616e82e10f6e 0x1ede16e82e10f6d) (w 0x1c23dfc35d0231 0x4540e983631362 0x51408987bf0232 0xc4bc86170c72))))))) (q (q (q (q (q (q (w 0x9400087b70d4e 0xe7437541198d7e 0xccc1a78375005e 0xb7c1db83bd0726) (w 0xe8401741d385c2 0xe4c1ba86eb073a 0xb8416f89a5076a 0x1efe14882be805f)) (q (w 0x17dc40082030e16 0xbc199806d076a 0x514089811504ca 0x14e43b485470c72) (w 0x171c2dd85c50c2e 0x1a9c001847f12f2 0x1afc01280010f6e 0x74a017c1190e06))) (q (q (w 0x16ec38587690956 0x44c085847f090e 0x43db86a70006 0xbc36a86bf004a) (w 0xbc36a86390296 0xb8c17089b28003 0x96151824c8007 0x1bda017c2711045)) (q (w 0x1194233870b11ba 0x438382e305be 0xa44126410b8b16 0x1c1a08cc2230227) (w 0x1c1a0e9c001090a 0x1112199c001138a 0x1b543dbc20306ae 0x17de0a781510bee)))) (q (q (q (w 0x17dc1dd83930205 0x11a4375895b0c2e 0x10841f28593098e 0xb8c17082df0666) (w 0x169c00087070d7e 0x1c1c0e989bd0216 0x265c38141038002 0x40e00087070206)) (q (w 0x1c0a085c1d5066d 0x1bda0e9c4871376 0xa440e981d588ce 0x12b4258870b0daa) (w 0x1c1c35f81030946 0x151c49c41038002 0xb8c16f83e50b26 0x1bdc232870b0842))) (q (q (w 0x40c1a8833388ce 0x12122c9c0010e0e 0x164c38185f787fa 0x164e00087070d1a) (w 0x12b41d8898703a5 0x1c2c08186bf0b26 0x1c1c23386f708ca 0xccc38141d38002)) (q (w 0x74c1d5848507fa 0xd4400087070d1a 0x26340ea41038206 0x40c35f83830dd6) (w 0x8d2000c0010e0e 0x1b4042410384de 0x2124078406d86c2 0x600086ee83a7))))) (q (q (q (q (w 0x23da0eac9330ad1 0x452199c6fb0cbe 0xb021b0c1430162 0x1dc37543b184de) (w 0xb8416f80b901c6 0x8c42a545938002 0x1afe23580008cbf 0x173437dc78d119d)) (q (w 0x9bc400c4871152 0x212e4ce86ee9047 0x13c2de88d701f1 0x4423d884b0b26) (w 0x1afc38382dd05c2 0x16ec3c688788023 0x90a2c9c48708f6 0x3e235fc1730156))) (q (q (w 0x14ec27f484b828a 0x235605187748a77 0x1f2246bc173047d 0xd9c03b47c98412) (w 0xfb4239830a80ef 0xa6c15087d48617 0xfa40f2818291bb 0x104447e48f387ca)) (q (w 0x27405284c491ef 0x5400c857c91fb 0x93248cc625001e 0x1da428f80cb0f0e) (w 0x8dc01088069267 0x172411b4939846a 0x256e1c480fc8b93 0x38c4b8c3850701)))) (q (q (q (w 0x261e4d5850692e7 0x1da4127804306f1 0x3642e385bb0a52 0x131c1b3896e931b) (w 0xbf41c385270c16 0x1a0c33886690ffe 0x56c0ac846508ce 0x55c0ad81029323)) (q (w 0x149c263875c8207 0x193a4c9c78b01ae 0x119c338499787f6 0xddc3cd875e933b) (w 0x1fee1cc82970ff6 0x21da485c90b01dd 0x1e941bd487786ce 0xaca4d0c2fd1196))) (q (q (w 0x24a407742b38166 0x268e1fa864e9253 0x5740ac82fd07d1 0x26a617583ce934b) (w 0x162c4d249ab8b02 0x19c423b86650b76 0x11ac33f847b08ea 0x2ac0598530935b)) (q (w 0x11fc48080f48a63 0x1f8615587e09363 0x1a0a3fdc0c50ff5 0x11641bb49b388e2) (w 0x12044be824e88b3 0x195a4ddc15b02b2 0x26ea4dec9ad01ae 0x26ee4d686570186)))))) (q (q (q (q (q (w 0x11a424289910cc9 0x26964d286709323 0x25b24e2c47f0cfd 0x271e2e38529051e) (w 0x11fa4e5c2a312d9 0x201424b49c7938e 0x273e19a82f2939b 0x16ca4e8c3fd0c9d)) (q (w 0x274e0ae815b06ce 0x10444e9857f0799 0x19c24e9c15d02ae 0x119c06586831116) (w 0x564130860b08ca 0x195c2348665132e 0x1194341488b935a 0x19b44e98997890e))) (q (q (w 0x222e23486651116 0xd9c2a5856912dd 0x182c2328683090e 0x195c0ae815b04c2) (w 0x119c33882fd135a 0x19ec4e884690cca 0x26f412946719116 0x56423286830522)) (q (w 0x19944d6865702b6 0x222e338865b08d2 0x26724d1c9a31349 0x2644256867b0842) (w 0x1a0c2438291092e 0x16442f389a308ca 0x196c44585250a52 0x19944d686570ce2)))) (q (q (q (w 0xd9c2a5452588d2 0x19a2338c15d02b6 0x271c32b45258a4a 0x19ee292867f135a) (w 0x93a445c5310c31 0xd34185499181ae 0x9d446b430b87da 0x14944dd867e84eb)) (q (w 0x1f413e862c869b 0x19ec32d81890a62 0x14c602f888a8313 0x5cc29881890335) (w 0x19ec32d82750f92 0x18b20c4c67502aa 0x624418807d0162 0x19d40aa867b0cb6))) (q (q (w 0x6241a6860a8313 0x14944e241898c9e 0x55c4d585bc84eb 0x624336815d04ea) (w 0x574081865282bb 0x56c0ac89908207 0x12044cb867e8313 0x1484338851f0b76)) (q (w 0x121c4d941898312 0x195c23f85bd0ce2 0x11ac33f42758312 0x6260c4865704ea) (w 0x1f2213ac4c910a9 0x132411a434d902e 0xd3e1a783bc8a63 0x402336c2970581))))) (q (q (q (q (w 0x93c32b467180ca 0x56c0ac80b901c6 0x5664bf81890cca 0xd3201ac03505e5) (w 0x5543fb889d110e 0x22dc11a41558cea 0x171c29484d112da 0x56c0aa865708fe)) (q (w 0x19fc0ae865302ae 0x56433f41558a4a 0x55432741578a4a 0x196c31681570286) (w 0x9d430541558cf6 0x19fc0ae865302aa 0x40c32d41558a4a 0x55e44188808207))) (q (q (w 0x26b432b851f1395 0x566292867f12aa 0x19a40aa84ab0205 0x19fc23f85c709a2) (w 0x40e0ac86830a4a 0x1522008c0110c2d 0xb8c296415585c6 0x56e171852e82b3)) (q (w 0x420aec2e30781 0x25e400841899312 0xd3613e836084eb 0x247a1b0c4030639) (w 0x107400843c1827a 0xc6e104831a883b 0xd2a292c1bb101d 0xdc21a5c353072a)))) (q (q (q (w 0x21cc2de452d8cbe 0x1f64315452f8902 0x1194374864d0d76 0x182e0b382388a93) (w 0xeda30bc4a7134d 0x252c077462d871a 0x81c19989068c9f 0xbf41f243338206)) (q (w 0x243a32bc3bf0ca7 0xec0c1465b8e62 0x199605f83768307 0x19a607080dd0ae5) (w 0xdd405f8303100d 0xde233ac1030eba 0x794219467b85fa 0x12dc26c80a68867))) (q (q (w 0x2cc4a440a78206 0x37405580fc89b3 0xe6415187f48cff 0xe640e5468381ae) (w 0x1fde06d85a08feb 0x5400780190b6d 0xd3c1db48078c02 0xd761ae83b8869f)) (q (w 0x203e0ee81e50889 0xe0240bc13f1275 0x1162024c0450092 0x125a42ac0c50732) (w 0xe543ea4107820e 0x20e42e248838206 0x14e415f483988fe 0x4ec079488b8bb2))))))))) (q (q (q (q (q (q (q (q (w 0x2242487c0c5120f 0x40c25b48918206 0x1e0818006896f 0x1faa25dc1030975) (w 0x40c26247eb8206 0x12f608184bc898b 0x1422261c1030985 0x40c1a445098206)) (q (w 0x141e08185068693 0x6aa260c1030981 0x40c35441ab8206 0x1f5608187d48d53) (w 0x2372404c1031011 0x40c2e448dd8206 0x247e08189388b93 0x261a47ec10311f9))) (q (q (w 0xa5c09741038206 0xfd41fd872c825f 0x11ac23386c89273 0x109c216873c9277) (w 0x2a405787089293 0x130c27f81849297 0x2556261850889ff 0x1d624b6c1ff0fa9)) (q (w 0x23f418e4979852e 0x179c29c82c0930f 0x50403380fe9313 0x265e23286d29323) (w 0x17c07f499d88d6 0x119423387409347 0x3c00a85a0934b 0xc724d3c7250032)))) (q (q (q (w 0x221c44649ab898a 0xa844e68812911b 0x6724d6c17f085e 0xf2a4d9c1a30052) (w 0x12407d488f911e 0x843b949bb81c2 0x204a3b9c235046e 0x23743ea896b03ca)) (q (w 0x11024dec27304d6 0x1e342138495067a 0x27162e185ad0b76 0x271e1ca82f906e9) (w 0x10c24e5c087014d 0x32c12649d183c2 0x3141bb49d38446 0x87434d49d58732))) (q (q (w 0xd41eb49d78e8a 0xd6205832307aa 0x111c208873107e2 0x7e423d85c30b5a) (w 0x201c1ab84670e92 0xc8c19683290436 0x1d321eac21d0e8a 0xf5434d49d99172)) (q (w 0x276e058864687ab 0x6d423a846d056d 0x7940c249dd836e 0x27861c389a693bf) (w 0xb244f1c9db0481 0x37c4c186cc93cb 0x1a6c02f80ff0172 0x279435a82cb050a))))) (q (q (q (q (w 0x27a6054864693cf 0x14a412680b901fa 0x27ae111847d0b8e 0x13c23b88bf0e2d) (w 0xab406d874d01fe 0x201c3a289eb0d9a 0xc8c0fc821b043a 0xb2c142832d0652)) (q (w 0x279435a89dd0e76 0x40245fc9e7065e 0x1a6a048c0ff0122 0x66434d48bf917e) (w 0x86c03881168333 0xb2416583230366 0x24408780b70d36 0xcb40db81990202))) (q (q (w 0x1d2424289e50596 0xcba038c2cd117e 0x191a05bc0db01be 0xb2c038869b131e) (w 0xca419189e080e3 0x267c366410f865a 0x1fc43a64199855a 0xe1438b82fd0332)) (q (w 0x43c3a483570e4a 0x275c34d821b100e 0xca419181f900e2 0x1c64ee873b065a) (w 0x1dda0ccc13901e9 0x25c48542cb890e 0x654403823d0272 0x25dc35a869b0436)))) (q (q (q (w 0x1b3406182c9050a 0xcb40388919055a 0xb264bf83230652 0xa14166c2cb13ad) (w 0xb243a689dd0e76 0x104c1e642c98f36 0x68440481630f7a 0x4e4079804f00aa)) (q (w 0x86c10e88070e8a 0x117c34d817d0302 0x25dc47482510d6a 0x16f429484e50b02) (w 0x1b3406184810b8e 0x10040db81b5055a 0x1c448c82850dfa 0x1cec1918329065a))) (q (q (w 0xb3202ac2c913ba 0x1d3423d85bb0f1a 0x277439d828500aa 0xb2621087ee80ab) (w 0x154166c4650e91 0xa140fc82c90e9a 0x125a3f8c9dd0e76 0x1fc44eb48bf9122)) (q (w 0x10844e689d28fe3 0x1ad43a68717090e 0x1b343de846508d2 0xfec235874507ae) (w 0x102c0db81b5043a 0xcb40388919050a 0x277439d83230652 0x1543a487f10e62)))))) (q (q (q (q (q (w 0x28c07840558d36 0x3fc070832e80e3 0x254436640918122 0x11bc23883930e2e) (w 0x1f523f8c40d093e 0x117c32949198826 0x1b3406b88aa933f 0x11bc23883930e2e)) (q (w 0x10342328749093e 0x22ac25589a69157 0x154191832d0652 0x70412c87d480ab) (w 0x22a44a781e3079a 0x10041df88950822 0xd244ac4870dfa 0x225432d48ab87f6))) (q (q (w 0x162c3c684971156 0x16a42d385810ee2 0xca41918357088a 0x196e2438421065a) (w 0x196c3a483570999 0xca410d880703f2 0x1d142108323065a 0x1543a6869b043a)) (q (w 0x4e4095890a80ab 0x1d142088442865b 0x93c230896e899b 0x201e05c80768cb7) (w 0x15602a83d50e75 0xf5605580b3065d 0x234244ac04d112d 0x1ef41eb48978276)))) (q (q (q (w 0x102c0db81b50e62 0x32c46d896e8f7b 0x16ec3b485c70a52 0x1d3434187169157) (w 0x1e343b4846d08e6 0x9bc15f46838b76 0x1a0e341847e91b7 0x8fc4a7c26f0d69)) (q (w 0x1a0c2338748934f 0xa5c09d82c48d07 0x275e1378872939b 0x1b3246dc53911b5) (w 0x171a341c68308ea 0x1f5246dc47b11b6 0x115c0e28937051a 0x224c222892308b6))) (q (q (w 0x1bf420084210eee 0x147c341873b03f2 0x1b8c148878d0b16 0x25044a7489380aa) (w 0x250609f86470c4a 0x224c3a2821f0c02 0xa443df82c504ca 0x14e402a86e303f2)) (q (w 0x253e2e185ad0b8e 0x194a4a0c2651281 0x1d14210877708ae 0x1a0c39d8601043e) (w 0xb124eec78d0b16 0x15437181f91282 0x1b8c0fc89dd057e 0x1c5c2e3853900aa))))) (q (q (q (q (w 0xa5c4a786cd08ee 0x278a4a0c0550dc6 0xa3c366494f84ca 0x25043a689dd88e2) (w 0x154371847f0b76 0xf8c10f84cc93c3 0x32c09f82510c02 0xafc4a786251156)) (q (w 0x7e43de89e1058a 0x14a429c86830e76 0x1c5c2e185ad0b8e 0x1d3423886cd08de) (w 0x1b8c23f85bb1282 0x1bc437144cd80aa 0x1ad42e3852900aa 0x11c438b86cd099a))) (q (q (w 0x16ec4a0874d08de 0x7141e644cd88fe 0x19fc19748ab8382 0x1334166494180be) (w 0x278e47e836093c3 0x1b3423487950e2d 0x1d34266874908d6 0x9c43ea44cd93c2)) (q (w 0x133434d49e184d2 0x279613785b8899b 0x1d72403c80701f1 0x9944d349e7818a) (w 0x1b8c4ee81f9057e 0x171c29c819500aa 0xb34266869b0902 0x1cc40fc82c8832b)))) (q (q (q (w 0x1a6c1fe874507f6 0x1cec0ca874d099a 0x15437182970d06 0x1a6a166c1950e9a) (w 0x4f43a28601043e 0x16b43df82c51126 0x171c2dd85c30a72 0x6543a6829103f2)) (q (w 0x1a6a266c0550dc6 0x1334241468387f2 0x1b32266c2cd0e92 0x1336266889388ee) (w 0x1b8c0fc894f057d 0xb343a484cb00aa 0x1d243fd8624934f 0x1d3402a86e3059a))) (q (q (w 0x13362668717032a 0x1b8c2668297134d 0x13360ca874d00aa 0x7e41378297057d) (w 0x1d2423e85c70a72 0x1d3402a86e3059a 0x15626686b5032a 0x16920cac39312f1)) (q (w 0xbf438b42cd8692 0x1c5a2d2c385099b 0x58c11a47fb88de 0x1ef63de869a934f) (w 0x1b324eec4250fa9 0x43c24249eb88d6 0x27b620583d6821f 0xf2a4f7c4870921))))))) (q (q (q (q (q (q (w 0xefc175887d0afe 0x1cc417e84210822 0x119401a873b0e9a 0x154227874508ce) (w 0xe0c38b840b081a 0xe0c38b80cb090a 0x121408786250e4a 0x12c4392403593d6)) (q (w 0x8043ea410f806a 0x27c60b1819c93d7 0x8dc12680870ee5 0xbc45481810446) (w 0x14a4243826f102a 0x177c3b885e709a2 0x1ef24f9c2910596 0x253c35a47bd9152))) (q (q (w 0x1cec23586cd13e6 0x1d14251874d08ce 0x43c3718725095a 0x1ad43de86fd006a) (w 0xb2c2ef877113e6 0x11ac39d86cd0522 0x43c37186fd08ce 0x1d3424384ad0e8a)) (q (w 0x1ef601a87250946 0x253e01a84a30e49 0x104434d89f10799 0x177c2c08055077e) (w 0x27b21e6c4870eee 0x1cc435a869b02e6 0x9440be83cd13e6 0x1d143bb85e70a52)))) (q (q (q (w 0xa440658725095a 0x11a439d86cd0e2e 0x1d34243846708d6 0x1b8c01a86fd129e) (w 0xd63de8625021e 0x43e39883fb0d35 0x1364197805b0121 0x1a6a02dc14d0cfe)) (q (w 0x24601a874507fa 0x6dc0d9828305a1 0xd4c46e414d80aa 0x110422182cb0376) (w 0x16042d385e312d2 0x195c2c6858b0b22 0x1c5c04884110842 0x11a43a6873b0d9a))) (q (q (w 0x1004232846708d6 0xd601a810f0dfa 0x1dda048c2eb0795 0x178c45484430576) (w 0x162c2c887710b4e 0x121c21084110b1a 0x6ce0518872821f 0xa0e1e588370625)) (q (w 0x1f043c287870bb9 0x220215dc2910196 0x43c46f43cd9006 0x11742c786528bbb) (w 0x108444083cd0bc2 0x222c45443cd85fa 0x1ef617583708f0b 0x16423784cd062d))))) (q (q (q (q (w 0x1c5a266c3510c02 0x1a0c39848038702 0x17142a3831905d6 0x1d241a8844f08f6) (w 0xd8c3008059006a 0x154205840d08a6 0x1a0e31287250e8a 0x1c9241bc0bd01dd)) (q (w 0x22063a286e30966 0x89c078808d0a95 0xc6417784bd0132 0xf3c49e83ca811b) (w 0x1a0e440868285df 0xc5c17b82fd1005 0x11d406186cc9007 0x3cc05c88030e76))) (q (q (w 0xd8c3008059027e 0x11441a883ab075a 0xeae02a840b081a 0x164079890d0119) (w 0x141c0d5850f040e 0x100448882c711ea 0x171c27285390dfa 0x151c2dd878d0b16)) (q (w 0x124420a83bf0b8a 0x11fc2de877104de 0x23624380350e92 0xeb605182eb10e5) (w 0x14e4401c26f025d 0x1d24440c47f0b8e 0x14944aa488b806a 0x25ac3e288d3085e)))) (q (q (q (w 0x14a437e84010522 0x24442de87710b02 0x1d2423f85c70a72 0x10544af493d806a) (w 0xc4c1e583cf05f6 0x1004472805705d6 0xefc2e285470dfa 0x1d2423f85bd0b02)) (q (w 0x13d40b448e5806a 0xf3c2618415129f 0x243417580a10796 0x1bf407980f5010e) (w 0x16f42c085c709ca 0x1d2423f85bb0b16 0x27b639883bf006a 0x24f41ac853b11e5))) (q (q (w 0x15c02c80530622 0x16ec2c583bf126e 0x27b401a874908fe 0x222c472813b0e62) (w 0xfcc1fc873b0e62 0x151c2e384e50756 0x129c3a6847f0b8a 0xd43a487450e4a)) (q (w 0xeae26085968623 0x1a6a29dc55506b1 0xc4634186250622 0x4fc39283630c01) (w 0x1d3404688e48aab 0x15541a88363099a 0x1d2424185c50a8e 0x1cc41f9873b006a)))))) (q (q (q (q (q (w 0x113c229869b07f2 0x1d14205840d00aa 0x189434183110e4a 0x14c25d850e811b) (w 0x14ba188c20700ae 0xa2c491444f8146 0x2fc06484c48977 0x12241358490899b)) (q (w 0x15560de87d48a5f 0x11fc2dd876913cd 0x189401a87490b2f 0x222e23b87168d07) (w 0x104c46e48e58d06 0x121c37e84010922 0x1dc4142805510a6 0x1d24046847f0b7a))) (q (q (w 0x1e343ad4853806a 0x23940e586cc927b 0x11bc3a680350e92 0x23da341c6830e2e) (w 0xafa472c3bf05d6 0x1d3247bc2710402 0xe643a649e788de 0x27c609d862493db)) (q (w 0x196a4fac1fd0fa9 0x196e065803d0076 0x27624fbc4750e75 0xb6416784ab050a) (w 0x1b8c323827d13b3 0x16ec3c6805513e2 0x1c5c01a87490906 0x10c26249f9826e)))) (q (q (q (w 0x27e64fc872493f7 0xdbc27b816907a5 0x121c1ca802f063a 0x28434186fd0802) (w 0x5a604684110c4a 0x16040b484710e99 0x25c30c87310ee2 0x120c2de86b50d36)) (q (w 0x27620b4c0350e92 0x5a4371827d0296 0x120c2dd878d00aa 0x191c35a80350e92) (w 0xd0432d89aa82d3 0x1b34065896f01e6 0x100404d80a102d2 0x139429486830dfa))) (q (q (w 0xd9c2dd87690b8e 0xd43a486250906 0x5a406280ee82d3 0x171c272872513f2) (w 0x1d2431287170906 0x13ea0b4c6b5006a 0x11c44f649d98356 0x23724f6c7170d06)) (q (w 0x1004243839510d2 0x1dc404686830dfa 0x14a431289d30b7a 0x12ac24f49f98b8e) (w 0xa144fc874d13fb 0x1b8c4f686cd13a6 0x1a0c1c9840d13e2 0x120c2e385290e4a))))) (q (q (q (q (w 0xd43a486250e2e 0x269c0cd49ff82d2 0x127c25586e304de 0xa143a6817d009e) (w 0x274c4fc824f01e6 0x27b436682230196 0x1394268816913fe 0x1c5c24185c70a52)) (q (w 0x1a6c3128055081a 0xd43a486830726 0x9f432341698e4a 0x6dc0da88b10d07) (w 0xc4a458c49300aa 0x4dc45849a78682 0x5a44f886e308ee 0x1f124f6c16913ce))) (q (q (w 0xbc37e840113ea 0x109c04680350e92 0x11dc366828f092e 0x27c6243808d1222) (w 0xb3c14282cb13ed 0x15434186470296 0x52c32349f5811a 0x269a458c7251162)) (q (w 0x27d445849a7867a 0x1dc43c689f10dc6 0x171c2de85bb0a72 0x1c9401a874908fa) (w 0x5a2458c9ed02d2 0x22c6458874d08de 0x189413787651125 0x134445886b502d2)))) (q (q (q (w 0xd43a4847d0b8e 0x27b623b81689127 0x234429848f1389 0x27640c24853890e) (w 0x93401f842913b3 0x214c40984970596 0x10043b2827304d6 0x134429484870c4a)) (q (w 0x11f42dd878d0b8e 0x88c01a8749011a 0x1b8c0a589ed0d9a 0x1ad439286471126) (w 0x2360b489e71162 0x1cec17e842107d5 0x5a612a847502fa 0x11f42dd86fb0dc5))) (q (q (w 0x1b32200c0350e92 0x9c4a046259132 0x1c5c1c2869b01fe 0x1a6a37dc08d0802) (w 0x3741ea832f0ce2 0x1c5c1c286fb01c2 0x191a1eac08d0802 0x2341ea86fb828a)) (q (w 0x5a4259874487ab 0x2340a8805505ae 0x224e14288b890a7 0x1d1445482b30e61) (w 0x214c2598265016e 0x15444982d7059e 0x222c0468151090e 0x22664ed808c90a7)))))))) (q (q (q (q (q (q (q (w 0x1e341ea88530c49 0x16f43b885bb0b16 0x189601a874908fa 0xcba458c3930eb5) (w 0x23407f80270092 0x12cc1b283b48093 0x16c45882b705ae 0x1b343128717070a)) (q (w 0x1e341ea815110a6 0x16f42dd87710b16 0xc8c0db81b508fa 0x124c04680550652) (w 0x23202dc0350e92 0x222a191c32f13d2 0xfc47e43298802 0x93424b834706c2))) (q (q (w 0xa4440a87c10a16 0x124419486cd0446 0x1dc43c6848704de 0x171c2de85bb0a52) (w 0x1ad437e86e308fa 0xd43a4872500b6 0x162c45d81688653 0x224c0a684b30e8a)) (q (w 0x1d2423e85bb0f1a 0x536046805b006a 0x9c07e88950645 0x222a013c08d04aa) (w 0x17e435a414d829a 0x5a60a686cd00b6 0x122191c0b90049 0xc8c32380fd0152)))) (q (q (q (w 0x5a438b83851162 0x1e340a686cd0446 0x11f42e385bb0a52 0x16c35a832902a2) (w 0xd43a48725011a 0x2342d289f68093 0xd44253845280b7 0xbac33c83190e8a)) (q (w 0x180419786bf0e62 0x13c02f806700ca 0x23402a840b081a 0xebc1d482b4829b) (w 0x5a60db81b5081a 0x201c2d2846d0e75 0x22640b4869b029a 0x17142e185470b5a))) (q (q (w 0x1d243a6808d0902 0x2320b4c6e3006a 0x53408041b58df6 0x151c2d681b50d36) (w 0x11f444c85c50b86 0x1d34392808d02d2 0x1b8c01a87490092 0x12ac34182d8829b)) (q (w 0x534046815100aa 0x536024874d0e4a 0xdd409581250581 0xd43a4805b00ee) (w 0x1bc4366405b86ce 0x14a43b4826f00b6 0x12042e385bb0a72 0x1d240a686b50dc6))))) (q (q (q (q (w 0x1e2a02dc725006a 0x1da43f88169850a 0x12042e385bb0a52 0x16c23884ab0d9a) (w 0x1ad4024874d0e4a 0x16e01a8749029a 0xa14300813d0581 0x263c05b80271322)) (q (w 0x191c046826f028a 0x11f42e385390d36 0xd43a486b50dc6 0x1b3411187b4804f) (w 0x1ad439286e3004e 0x16c01a8749029a 0xb5c4bf8168804f 0x54423884ab0d9a))) (q (q (w 0x1540a686b5004e 0x1c9404680350e92 0x1d343fd80490e9a 0x115c1f340278092) (w 0x1264a685ba806b 0x1560f181e707cd 0x111202dc0a50979 0x154a046c347067a)) (q (w 0x242a05bc0b5015a 0x16ca0a6c13b018a 0x5a620481a9045a 0x6a633a830311fd) (w 0x15320dac3430f5d 0x1c25e81690352 0x1e2c5876906ce 0x25aa0b4c4150921)))) (q (q (q (w 0xd9c3de41a9850a 0x8b617f89aa836f 0x125a15ac4890921 0xc3c07843238522) (w 0xc3e1b3837106f2 0x171c2728329818a 0x16ec3b485bd0f52 0x1a34116432f8902)) (q (w 0xd0404d80a10d32 0x3143ae836706f2 0xcbc24085bb0ed2 0xd96247823a86c3) (w 0xea623a84710e81 0x8ea1d7c3950639 0x5a21eac26d02ca 0x9f40e8416984e2))) (q (q (w 0x9a415a41d18162 0xbb417c89aa856b 0x7460a181d087cf 0xbe4200c53b0631) (w 0x102420385b28817 0xcec1a18440881b 0x114e24588e68677 0xbe417e852b02a9)) (q (w 0xa4c28341558b66 0x47428145a58512 0xbfc1f345038246 0xde406a88fc8c03) (w 0x2741b38601063a 0x191e06a83788c4b 0x4447e83970639 0x18b6316861c8ceb)))))) (q (q (q (q (q (w 0x8aa323c2ff0c8d 0x71c169422b81a2 0xaa2341c02702a2 0x9c0dc42a9804e) (w 0x73601381cc8373 0x9e2198c0270661 0x9c4184279804e 0x1ad601388868d37)) (q (w 0x862366c0271139 0x9c1584219804e 0x83e013820e8563 0x85a007c027001d) (w 0x9c00a4217804e 0x660138018802b 0x227a0e3c027038d 0x9c13146e3804e))) (q (q (w 0x1bee01387c884c7 0x16ca013c0271119 0x7c434d46fd8452 0x12ac0a8868305ae) (w 0x122624486fc83e3 0x1a0e0a181510c7d 0x8620f8c1f1093d 0x7e416742198966)) (q (w 0x4406a89ca893f 0x1c5e23885788dfb 0x1ab436d81d10c7d 0x129c31641d18c3a) (w 0x1f52316c62b0c4e 0xd8430742998532 0x9f40a587cc86c3 0x71c25581f08e4b)))) (q (q (q (w 0x26320e3c6510d26 0xaa20f8c8fd0446 0xb5c16c873184f6 0x1a6c15482d28e77) (w 0x1cee39d82090426 0x1cdc03e827d0c99 0x84c1544745812e 0x15423a4c2d305b2)) (q (w 0xb5a3a6c00f0032 0x1bea3dac2a90df6 0x1f2616c82d3054e 0x1fc635180a30c25) (w 0xde20f8c36703e1 0x8d23fdc4c5007a 0x1fec487480788b6 0x1fee1b3809b018a))) (q (q (w 0x22f411589fb06f1 0x205618e828f01ae 0xfc41ed4831872e 0x1dcc0dd82be90a7) (w 0x9b42844887846a 0x1fec18e488b84ce 0x187405186ac911b 0x225617f83789127)) (q (w 0x1ada44cc3bf079d 0x182244ec6270146 0x28c30f489f907e 0x36444a48b18d5e) (w 0x22ee1b38974912b 0x28427287691119 0x12040a685c70b76 0x1cea446c3970002))))) (q (q (q (q (w 0x1af4473c4ab0296 0x184c3628659111a 0x196c262488d86c2 0x1dd407988d90142) (w 0x284187465b81ae 0x8ac1288043097a 0x1ea43b4865b024e 0x16f42dd852909ca)) (q (w 0x35c45d84810b8e 0x196e13487d48457 0x1f1431d81fb03fe 0x52430a85e9051e) (w 0x23fe00081370296 0x185413e84ab0e91 0x123c22149418c1a 0x23e40f282bf129b))) (q (q (w 0x23dc11489758faa 0x250414785d1117a 0x170c29c85290b5a 0x23fc316847b0b8e) (w 0x223406b822b0c3a 0xd841c9847906e6 0x41cb831d0a9a 0x18d411586088c5b)) (q (w 0xe5c2a6831d0c5a 0x71c345462d8002 0x9f42558262838f 0x1422446c0b1069a) (w 0x1b0431d83c104e2 0x23fe24085c70a72 0x171c29485d10452 0x50414785fd0902)))) (q (q (q (w 0x254a4a0c1370fce 0xd3404a85a10712 0x18fc058847906e6 0x23fe09e88fe812b) (w 0x17f403383890201 0x14a42e8822911fe 0x1b6c14784810b8e 0x25044ad8009012a)) (q (w 0x11e41b9863f0162 0x18b436286930002 0x25623686c88013 0x1da41b380b90cf6) (w 0xee24a0c47b0b76 0xc643678351094e 0x1afc36384bf0cf2 0x19c02f85f30af2))) (q (q (w 0x250407c804f00ca 0x17142e185470b5a 0x51444686bd08f6 0x12fe34486350162) (w 0x185c34e88f712e9 0x174411488ff0bde 0xe5c1c9828f117a 0x171c294853901ae)) (q (w 0x71c24085c30b5a 0xe4c31880b1028a 0x23fc134863a838f 0x53c31b85eb051e) (w 0x185e09b8151028a 0x58c4a0c41107a5 0x214e0b9885292b7 0x1b7a4bac2e91032))))))) (q (q (q (q (q (q (w 0x16ec3b4867b08da 0x2236446836708f6 0x7415f894d0815 0x10cc0c287b911f2) (w 0x153427e82fd05da 0x151c2e385290a72 0x12042e185ad0b8a 0x8a447f80770086)) (q (w 0x22f42e8883100ef 0x171c2dd85290ed2 0x2234205c28f0902 0x12fc30b80d706ce) (w 0xe4c1cb86c10b46 0x10ce000862d0012 0x18da3dcc4ab0e75 0x10cc31787b90816))) (q (q (w 0x12fc06b81c70c2e 0xe4c1b386c10b46 0x241cb862d0002 0x8ac18e400988e2) (w 0x71e45d83410a9a 0x8ae00486a70c22 0x1d2413b827f0f69 0x1dc2e8440b8956)) (q (w 0x20542d1828f117a 0xd9c1bc83410a56 0x14a4353807781ae 0x11ec2dd87690b8e) (w 0x1954343840b0d4a 0x1ab41158633028a 0x2843fd422b8012 0x1a8a0a6c31d029a)))) (q (q (q (w 0x26004822b08e2 0x8bc30e8893065d 0xa243ea422b8012 0x16e431d81fb03fe) (w 0x1f9c1cb85fd04de 0x7ee37781370282 0x142c14f82730531 0x171c29481f10f16)) (q (w 0x1ec20f8c31d08f6 0x1fdc07e41ff81be 0x1a4c1b98389131e 0x2bc2d042998c7e) (w 0xab40ff82990152 0x1bbc23c81f10d8a 0x1a4c004822b03f6 0x23f20fdc3970c7e))) (q (q (w 0x7fe37783670c8e 0x89c01186470979 0x8ae1b882370476 0xd9c2a6831d03fe) (w 0x171c268826f0dde 0x16ec3b485bd0f52 0x240fd86db08f6 0x52c20541fb872e)) (q (w 0x1834304861503ff 0xab6051832e8533 0x11d4310432f8012 0x19d406a8379060e) (w 0x16ec3b4861306ce 0x1534137822b0902 0x1344008839706ce 0x1da42de87a90b8e))))) (q (q (q (q (w 0xcbc14c84810b76 0x8ae00481fb06c2 0x1a2431a840b0d79 0x18d43f382998cb2) (w 0x5440a28636865f 0x8ac238832e86c3 0x191c33a41fb83f6 0x1312197c0e706ce)) (q (w 0x8ec11380230c8e 0xc741978371046e 0x441b3826f072e 0x1ea42e384d101ce) (w 0x12042dd87690b7a 0x7ee004822b03f6 0x91c000839703e1 0x2600481fb03e3))) (q (q (w 0xdbc3a2895b0479 0x7ee326827d012e 0xd9c0fd86ed06e1 0x16f42c087a90ea2) (w 0x52c342821908f6 0x193413e88d70e56 0x2435086d30d76 0x8ae23a86d283f7)) (q (w 0x1d0417e83bf11e5 0x186439b86470456 0x53427e862b0162 0x1da42c583970a9a) (w 0x11ec2e385bb09ca 0xd9c35d81fb0dd2 0x24326870b0d42 0x1d020fdc2ad029b)))) (q (q (q (w 0x12f4067867b08ea 0xd9c323870b05da 0x191c33a8370855b 0x16ec3d48769055a) (w 0xe5c2a6847b0b7a 0x1b4c385836703f6 0x251a0a6c14d0012 0x11ec3a885bd0822)) (q (w 0x12cc39b86ed02c6 0x9f4131807d047a 0x7ee0a280b1069a 0x1ba40fd81f10d75) (w 0x18ac326872b0d42 0x24385814d038e 0x1c2c03b814c838f 0x1da42e385290012))) (q (q (w 0x260e3847b0b76 0xa6203bc06701f5 0x3ee36286bd0296 0x5361ba89751185) (w 0x35c23882fd0129 0x11ec2dd876906ea 0x1b1204ac8ad06ce 0x2404a41c781ae)) (q (w 0x3ee07d8634812b 0x6e20f8c0150e99 0x12423d41fb854e 0x1b4a024c4750e82) (w 0xd9c456804901ae 0x8da004c0950012 0x612024c22304de 0xe64004409583c6)))))) (q (q (q (q (q (w 0x1a5c23a894284c7 0xd9c131837505fa 0x2424085bb0ed2 0x61c34d82408533) (w 0x314306861304aa 0x2e44578285012e 0x1da44a88009115a 0xa64131847b0b76)) (q (w 0xb740678600830f 0xdc41b3876906ea 0x22b42de85bb0f52 0x61c153c36708f6) (w 0x165c30a418784c6 0x18420c3c263030e 0x61e00481871166 0x7ea156c4b30e49))) (q (q (w 0x25c15341fb8556 0xcbe34181868557 0x64e11e8193059d 0xd3629588b51255) (w 0x9f42f5836f05fa 0x19c1a181e70326 0x3e41ba87af009e 0x2e43b4878d0a8e)) (q (w 0x22b414285bb0b8a 0xd9c45782a708f6 0xcbc07380110012 0xaac14c818704c6) (w 0x1f9c31b419384c6 0x10c2197c193030e 0x168c18c85f506ae 0x13c03382fd03ce)))) (q (q (q (w 0xdd44e387af0a56 0x1e342a3836f01f2 0x16ec2e280b90ed2 0x22bc153847b115a) (w 0x98c073801106ce 0xcbc14c81870012 0x5341b8432f8326 0x16f42dd87a90ed2)) (q (w 0xcbc04b836708f6 0x53613182990326 0x1ebc0f3836f0699 0x39c00888af054e) (w 0x17142a3878d030e 0xdd417e8009138e 0xd9c23d85bb0ed2 0x13c03385f104c6))) (q (q (w 0x1f8c45680b901f2 0x53414c818704c6 0x26aa0a6c2630556 0x164c0a6418785da) (w 0x284262414d8012 0x10a424b41938136 0xd9c24381548533 0x12cc371415585be)) (q (w 0xaae47a82be854f 0xb74300822702a9 0x10a4221415585d6 0xd364c38370865f) (w 0x1e343d7834302aa 0x1ea43b483750082 0x16f42dd836704ea 0x534004847b115a))))) (q (q (w 0x1dac1ba400984c6 0x268c2bc404185fa 0x5560e0816a829b 0x902131c49f118d) (w 0x1cba13ac371012e 0x194c39c82eb10a6 0x2434c8407080a 0x1244132827505d2)) (w 0x1dc43d486b30806 0x11ec2de85bb0b16 0x9d600483670812 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,69827109085234),(3,562163585951727635107326351910113009254404),(4,8121040983),(7,119860593524869),(8,548888),(10,119860593524871),(12,119860593524883),(13,85771705958532),(18,1396185707164614678),(19,77379554359460933263442077),(22,1396185707164639257),(23,1711434936193916973),(26,1612356293946564646),(32,3800452665383399751688),(36,1387144423049437204),(42,1612345298024652847),(45,14647012061239258005510),(54,72845344589573134576918664),(55,65894021054729772913016965),(56,1261037034399776776),(59,65288229979346952348926097),(62,1031427680908943508),(70,1657386791655301168),(71,126033542186047456325828627),(72,195720318328930),(74,1324114369768120326),(83,19949194593122984313012228),(91,8412530535465772695652),(114,1720444884228038750),(125,140199946879030),(129,32040223829836485148057604),(131,115457101791187840623108118),(133,131957301805245),(134,26297162157915840696205332),(135,13245334264205454123073),(137,11437553318590417354774),(140,11437553318590417379350),(151,1441221704109490201),(166,4381451135646080215947555405594678),(170,1315106070867517444),(171,13245334269153927553118),(172,218259904036963),(173,224307217989731),(174,213861857525859),(180,1711434935388610605),(181,1315106069726666756),(188,68916741526717607754014868),(189,1026919682631049348),(193,1324087980348203017),(194,1324114368627269638),(195,3911061062334940332038),(196,22817562677),(200,1035927981531652230),(201,1842008533156143110),(202,210021687222337),(204,1261021640901402632),(212,105011884269678),(213,1769972931565568044),(217,1878038432035807257),(218,1720444882952773703),(219,186923755429908),(220,102266259734690),(227,123157516836887),(229,69827109306423),(230,9482747976100154253448),(231,1117012568181407864),(232,8412724196291358654488),(233,1535741218305245192),(234,1544794052594778180),(248,119860593524904),(253,869299743725289634),(255,9408852893622244491421),(263,77378373754332164943773841),(267,77380661164111952100982929),(268,72846082535909922618753184),(272,9445818439364976574609),(277,139653479907382),(278,32039744304576306618712068),(301,8302007694811383079048),(302,130870721258093759498174490),(304,1121523865665151129),(305,111228296703545629991641195),(314,8120885300),(316,851279847053607069),(321,3984951637365066612804),(326,11437445232199360462895),(332,14093884496544566591535),(339,72846082535909921343668381),(340,1148524020670759074),(341,945882908765622169971961856047),(342,8892344059559182409885),(344,1148522920622260386),(345,125906229338245),(346,208914457567291),(349,4685896380920317272089),(353,314470925933311831188466696224),(356,4685981958111746310192),(357,1720444884228038718),(358,1652879341253935148),(365,80273342496835),(370,887298196832829572),(371,896305396087570564),(375,107605171299158485925003268),(377,13691822212),(378,15302434948),(388,12027736550504854511622),(389,8781695141206916644998),(391,103375702624076643029925908),(392,2271793298505211346584496205070345),(397,77379812613877415105822880),(398,224307486244930),(399,923326993851793540),(401,14093884496544365289527),(402,932334193106534532),(404,12619104324228105838612),(405,986377388634980484),(406,4464539942438605848593),(407,13577375657532561162287),(408,77380144857964065150337196),(409,2271773491464582780496249394085892),(411,131957301805228),(413,1657386792527716423),(418,68629144009654251201440942259461283910),(420,1842030525603495980),(421,1860056472676393039),(422,841831266273895720851660513286),(423,1153045214162182304),(430,9445818456959444689056),(432,123705863905344),(434,1387168612170891284),(455,122604070314039),(456,572023680713678910),(467,15385134050509878386741),(468,12281954406),(469,1643872141999194156),(470,1878056573977665561),(471,15053115179580162498626),(472,1441187619047645216),(473,9445881507353825304784),(480,175926222905361),(486,4686022496006085263447),(490,11363649248705133256724),(499,32039744273050009715490822),(507,1153058409979617496),(512,812122519605219731735901765640),(517,77077322904553426873745565),(518,227056332455986),(523,1639371844329701420),(524,544965793629282324),(525,130307430383788),(526,106110993170499),(536,13503521126143398363182),(548,13135613063734913171476),(550,9445818464107210014801),(551,544972942334140441),(553,210015244501051),(556,115465033918161135642271766),(561,1945622115810689074),(580,1860040527677186103),(603,1751936540138848260),(604,1396185707164516377),(605,1720444884026400827),(606,1787965337157812228),(608,1751958533056086060),(609,1823994134176776196),(610,1842008532686258180),(611,3514711),(612,2531449),(613,2629753),(614,15089828501747556081668),(615,3025572303103154487316),(616,3547445),(617,38387564200831634563792928),(618,15237582613718174720022),(619,14646976032994075500562),(620,7969808679346279424133),(623,3449113),(624,154486752968712),(625,3514649),(626,3547417),(628,3318043),(629,3514655),(630,3547423),(632,3219749),(633,3252517),(635,3350821),(636,3186983),(638,3252519),(639,30830043577577798159613956),(640,3350823),(641,124826092151012864009969687),(642,126035017979635242799349786),(643,1783483730447679532),(644,1819512527466643500),(645,544968543952085012),(649,213862125781058),(650,216061149036610),(652,3416373),(654,14056905428455328612372),(655,3383607),(657,3449143),(658,1711563578248929325),(660,3547447),(661,222658218803266),(662,1032544755960121344578873106469),(663,208914457518133),(664,544968543817842724),(668,3547457),(669,4132548098606896791568),(673,4169419061608480645128),(674,3481929),(675,3514697),(676,1121465580743196696),(677,1878068121400131634),(678,217710416478274),(679,80273342496875),(680,92368775725188),(681,1026900988382969956),(682,32039412209134286223581230),(684,864771401797632064),(686,369333656914919432),(687,3449173),(689,3514709),(691,2924887),(693,3449175),(695,2810167),(697,1143994578694602878),(698,1080944183911415920),(699,963850593599782998),(700,819735405523927094),(701,1035908187637710950),(702,684627416702812184),(704,3416421),(705,3449189),(706,3481957),(709,3383655),(711,3449191),(712,3481959),(713,69827109249089),(714,2941239),(717,33853944816854226891718700),(718,33854018603831621241552942),(720,123155101302916),(722,1783483730917580844),(726,3481969),(727,3121273),(729,1860053722890649650),(730,810728206269186100),(731,657604719426961424),(732,544971293066657824),(735,544997684566949905),(736,14429905059),(740,51177427936563469212387987540404125700),(741,9150409303414520447096),(743,4501491978483175751712),(744,1396163717603188786),(749,3137893),(750,4685981958111746375745),(758,572004985123282966),(763,1153058409979510953),(764,69824827285557),(768,3911101595831300014098),(773,11363649242107861958661),(780,125906229469332),(786,846783026615504683238108340245),(797,544971293200973856),(803,188022327492615),(807,3468379716618840883220),(809,1612349146651181143),(811,1612349146651205719),(813,32039412209136485448138796),(815,126035018141776923609833493),(816,572023677492101152),(818,12617996332616565071891),(820,9371914347487110922366),(822,1441221704109490208),(824,7969754636150751002757),(828,1657386792057839633),(829,1540287703248683030),(831,7969961813278951940243),(833,12953329817),(839,1035926876180766772),(845,869298644079460514),(852,119998505593084561080893444),(858,869298643609600157),(863,1031423831812808851),(870,77378373722804218773110941),(875,8855473082259450224692),(886,139653278580805),(888,1396163717603188789),(890,99517144924293),(892,3210026235790281318420),(893,869296994543542434),(894,3209967669201768456196),(895,4685896380920115945494),(896,6752319063033396625460),(898,9445881489758954578080),(900,1116972980930379896),(902,6493974569610130817105),(907,1148498178321973302),(920,9408708777335999340706),(925,77380661164108104280064160),(938,1540287703718486098),(939,846776247090651269),(940,210015244501054),(941,210015244501047),(942,188022797295638),(943,1720444882952806462),(944,34156213174253781957345348),(945,28412966809682178847457288),(946,1387141674270367769),(947,106115020071060),(948,3383639),(949,188570942341128),(950,4685765758937125298184),(951,2287643992258695602198),(952,3416445),(953,6247229765882061438279230744051718),(954,10330568524683647590420),(955,14093884496544566927422),(956,8043501078399339872396),(957,9187491964736656031892),(958,1265563178176757782),(959,28412966863725374375903249),(960,1396183508611162134),(961,14094708658023879335961),(962,36876406917306148840767536),(963,1540282755446104086),(964,1396149973036736534),(965,1396163717401862197),(966,3383679),(967,3137917),(968,3210048751039504711705),(969,188022327394359),(970,8523538487),(971,3121521),(972,1612349146651205702),(973,3137657),(974,188571747647508),(975,7969714102104837128325),(976,3137879),(977,1148554809748234456),(978,2941271),(979,2548021),(980,3416405),(981,1049444274347475008),(982,19647332235247982129446932),(983,210015244632158),(985,2924665),(987,1657386792661819409),(988,77077322904560024413290656),(989,210015244632126),(990,186923755388948),(991,11806488200064943972400),(992,1720444882952658999),(993,3137857),(994,544971293200875552),(995,38385793119740276106379296),(996,77378373745326065670439072),(997,544965795038658580),(998,9445818439364976648352),(999,1387138925356941332),(1000,16711139414),(1001,1724940787072729168),(1002,3911061060685136248876),(1003,14093884491596093440062),(1004,106115020071065),(1005,18135842874288826065534996),(1006,2924885),(1007,3726683700737352171540),(1008,869295345141883030),(1009,810736453880905780),(1010,963858841211682880),(1012,3449209),(1013,3911083585280879411204),(1014,186921540542484),(1015,4685981961960037007408),(1016,819754098428919829),(1017,9445818439365110866080),(1018,69827109249079),(1020,9371635123209427206198),(1022,3121463),(1023,11437553318590417354790),(1024,4685981957011295182908),(1025,1441221704109432857),(1026,3137847),(1027,1387176309222187044),(1028,421967749342159460831587756568784098344964),(1029,819738700903809047),(1030,1387141674270367780),(1031,1657386790648406055),(1032,11806488200064608370720),(1033,1396149973036736550),(1035,11806208974138261053457),(1036,125357211033664),(1037,1080989267109191734),(1038,188022797295686),(1039,1400671166997774358),(1040,26297162157928486757777430),(1041,4685981957011295182901),(1042,945901042652916415797861515313),(1043,3121493),(1044,1387138925356941337),(1045,62871263824369476659413128),(1046,125906229502109),(1047,14021128836867009577020),(1048,56830784629254289111288441479549607940),(1049,180326685605958),(1050,1261038134381191188),(1051,10330424396850718212115),(1052,66525822763076),(1053,1387137825643986969),(1054,571987392802848793),(1055,98966515687445),(1056,1860056473280430142),(1057,92368640614409),(1058,945894393560854486646461612094),(1059,1720444882952634419),(1060,2793753),(1061,8301741982433502462088),(1062,2810165),(1063,1265559329550417942),(1064,3210048751038095368212),(1066,14094852773213029195801),(1067,1396146124410372121),(1068,1445673074249875464),(1069,19647258394216945212899348),(1070,19647332181193240051105812),(1071,1396151622304055321),(1072,1396146124611698710),(1073,1540278906014556182),(1074,1387176309222187028),(1075,1396151622304178214),(1076,1711434936193818669),(1077,1724948482110406726),(1078,215426352397781691466688806934),(1079,4685981960860659859504),(1080,1153058409375604889),(1081,1878038432035807252),(1082,127558718431396),(1083,463926292795129878),(1084,1720444884831887425),(1085,1540300898461999129),(1086,15237506057473788264470),(1087,1477242804882251784),(1088,572023677492043801),(1089,314468810017979600957679714348),(1090,549501283724656676),(1091,435612606965043340591911241923478046261254),(1092,12544812896396155289620),(1093,14905446628856040955950),(1095,3984951637364395507720),(1096,4685972950910142726188),(1097,123157383151637),(1098,1540278906819895303),(1099,572023677492002841),(1100,1603338098971279396),(1101,1607847196761096240),(1102,1080962876816883733),(1103,98966516727829),(1104,3984951637365200814100),(1105,77380144799408473029337248),(1106,9445818456959042035872),(1107,9445746396066469306528),(1108,1711434936194211900),(1109,1603336999258267693),(1111,69827109306430),(1112,1026919681288339477),(1114,1477242804748034056),(1115,1153027618216861757),(1116,210015244443710),(1118,1396163717603188774),(1119,945824577910272755534022524972),(1120,1612349146651205670),(1122,103372308198005245676806226),(1124,72846082459336082153635976),(1125,1612345298226176038),(1126,572004986935320598),(1127,210015244443713),(1128,572023677492002848),(1129,1396149973036507155),(1130,10330568524685056933913),(1131,125906699329705),(1132,153933775577107),(1133,544971293200916528),(1134,38387305833825161768788012),(1135,13208440776058035019846),(1136,62870636594536924620849285),(1137,14094708658021262041135),(1138,66528037625957),(1139,77077322904560024413290653),(1140,1396149973036711961),(1141,1603343596663906372),(1142,1441187618913443865),(1143,25502244924),(1144,1711437684973281340),(1145,108209708004949294739537926),(1146,1720444884831576111),(1147,1441214007528112173),(1148,1396146124343336982),(1149,1612345298024325127),(1150,1842008535035191302),(1152,3088665),(1153,544953148775776264),(1154,544965793629282312),(1155,1261043631469543432),(1156,1603340847884836932),(1157,544953148775776276),(1158,1612345298225651719),(1159,1261055728781828104),(1160,1441221704109482016),(1161,15237501552774313558053),(1162,1603336997245001764),(1163,175926223003680),(1164,34156176271745788752117806),(1165,207263311101960),(1166,14610325770565971460142),(1167,6247244624789531714142148633968646),(1168,195720251220036),(1169,1720444884026376251),(1170,15053047628335000698926),(1171,981902380337037398),(1172,19647332235236435579551764),(1174,1153027620096835647),(1175,12617949347),(1176,869294244891959444),(1177,15237433991081979469849),(1178,19647332235249081641074710),(1179,1612345298024800335),(1180,1121524411662123108),(1181,16710942774),(1182,227057674731575),(1183,1711434935858372661),(1184,1603343596529418276),(1186,180326685523976),(1188,1080990362929848399),(1189,9150292209824074612856),(1191,1819482839713095684),(1192,188022797295671),(1193,972865490711117959),(1194,262463237744553761983627837444),(1195,1540287703718486038),(1196,9445854489604888641688),(1198,33249260510085932839911446),(1199,32039412209129337481633796),(1200,1544791303614152742),(1201,38387896287284599861264464),(1202,463926292459585556),(1203,1616862093402554430),(1204,1603340847884836900),(1205,69827109437502),(1206,262466864817246087142086918161),(1207,12617964804669589348377),(1208,8302034750497363271830),(1209,8302034750497363517593),(1211,1396149973036736537),(1212,210015244501057),(1213,1396220891536703513),(1214,3088695),(1216,572023680713678903),(1217,544969643463712790),(1218,1387141674270367764),(1219,3911061060684800499718),(1220,1724914395572043808),(1221,1121520017173127321),(1223,7969754636151019479173),(1225,423386197889835061),(1226,1441187618577842208),(1227,136901412503606),(1228,7748821399743546582623110837026876),(1229,4685981938318121033781),(1230,16711139382),(1231,1612349146651090995),(1232,3800484194429417340950),(1234,16711139430),(1235,180326282944580),(1236,195719848542244),(1237,3911061060682451566596),(1238,4686022490505305563183),(1239,180329101443140),(1240,544953148775759880),(1241,1044931881915957381),(1242,6235720156976914792593),(1243,19647332212729983992594454),(1244,8302007697010741919892),(1245,67103352950413652806238343),(1246,6287861450475913422416690148728885),(1247,1153027619291398207),(1248,1950128461331210265),(1249,9445746397715199697053),(1250,13909417055807471452239),(1252,1261025489527685137),(1253,19949194593124084025966596),(1254,1441221704109391897),(1255,15906414724),(1256,13503521126143398363185),(1257,11437373172956055117849),(1258,1540300897388216345),(1259,1878038432371351572),(1260,32040297616812779986280454),(1262,279808000481163905360227418156),(1263,1324119320187691014),(1264,3911061060685606133806),(1265,4021741525127057809414),(1266,544971292596895776),(1269,279806488290705078612448911406),(1271,208915732987964),(1273,38387564200832184520990773),(1278,9408911458013143376062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722819,get4 s2722819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c3a1828504c5 0x11c40a5874b054e 0x99413786e10e46 0x19dc20184910c8a) (w 0x88c36584050812 0x16b420384090a96 0x1dc42dd878d0b86 0xd9c13a847b0b7a)) (q (w 0x82435a40098012 0x50c131c7c90d9a 0x10ce0cb810084eb 0x127e0af82430ca9) (w 0x12fe33d87a51195 0x11ac2cbc4710ea5 0x75433d45eb8012 0x3f20eac411077e))) (q (q (w 0x1ae22fac145070e 0x24325461788d6 0x1cfa32cc46b0c5b 0xbc401085811132) (w 0x31437e85df08ea 0x1cd41b388cd10f2 0x2404b84870c32 0x1b0605c88cc8ceb)) (q (w 0x2e4371c3671199 0x185c23586748dfb 0xfd435846758012 0x1d1625f873e8e4b) (w 0x192a2f5c6750bd5 0x11ac04b86e70ece 0x52c25882628ceb 0x18cc35286ad0e93)))) (q (q (q (w 0x25c24f86750d72 0x1022f5c0090bd6 0x3e41cc804f05d6 0x186439a8367028a) (w 0x1ca400484750e7e 0x10600483670d82 0x18a433ac0c51199 0x10600483670082)) (q (w 0x18a43a6c3670ce9 0x18b400480410162 0xdc2020c0090b2e 0x11ac020462d830e) (w 0x1d9e3d487bc8083 0x1d4c1cc875d0ad2 0x1cd41b380b908e2 0x1e96004827d11ae))) (q (q (w 0x95411f816d03f5 0x9040568709031a 0x1b9c13e87570f4a 0x17ac23580090d02) (w 0x233a020c6590082 0x10430b416d90d6 0x1e5c45440418012 0x18143a786790bd7)) (q (w 0x1d1230bc20b041a 0x64a32cc17d0316 0xebc2638371112a 0xd9c29085270f52) (w 0x1d163ca86d0875f 0x26ba3abc0410012 0x5f42b6819b0a8a 0x21dc25f867b02c6))))) (q (q (q (q (w 0xcc41f9873f05fa 0xd9c2538439041a 0x83617583c30012 0x10e633c80670c09) (w 0x17540b185ad0336 0x12fe4548617110a 0x6141a085010639 0xde43ae88950cf6)) (q (w 0x15fc294876904a6 0x116c22b83cb0b12 0x12fa30bc2eb06ce 0x1d3c20886170cb2) (w 0x9e414081db041a 0x24340836704ca 0x35c058828f0482 0x2434088e70dce))) (q (q (w 0xdc40508830841b 0x136c3d4851f0ed2 0x1643bf890f09ba 0x4ec06582eb06ce) (w 0x129c1b183bc897f 0x76c30b46598292 0x185e13282790b9e 0xd9c1b888490ee9)) (q (w 0x1da441889328eeb 0x16242bf85290eff 0x28411e81631282 0x104430b8775012e) (w 0x12fc30286590e9e 0xe34065828f0276 0xdcc175820d0c52 0x1d4c47386e706ce)))) (q (q (q (w 0x1dfa106c0090d02 0x24a429980a10a3e 0x4106423d91da 0x243ab80410da2) (w 0x12fe4b0896e841b 0x192c004820d0e51 0x2c4121420d8012 0x1cd430bc1730b13)) (q (w 0x1e543a946598c96 0xa3c09d823c8eaf 0x18a4000836704ca 0x131c187423d8da2) (w 0x149c3d484e30eeb 0x8f411f477f8a42 0x2439a81730cb2 0x10400486d101ae))) (q (q (w 0x239c3ab420d841a 0x181211ec0090d02 0x8f4325465980b2 0x10436887290012) (w 0x836004820d0dce 0x18d211ec147059d 0x21dc49d45898b12 0x58c05885f50172)) (q (w 0x12122c4c5890c6a 0x19323cbc3fd095a 0x150c30347a58f2a 0x1e5437687510a92) (w 0x13c03383c301ce 0x11940a280b10202 0x16243d283870f2e 0x150e106804108ca)))))) (q (q (q (q (q (w 0x1e542a180410d89 0x1626232872a8a93 0x150e2a1820d0a92 0x1b1a2a4c05f0ae5) (w 0x1afc2b946178c2e 0x254c4c787950e6e 0x2c41c38465028a 0x1e943ca85888f4b)) (q (w 0x150c10680410c2e 0x185e3c682ca8b13 0x186432047a58b9a 0x1ed63ca87368f63) (w 0xfec1ed89cf07ad 0x1ec405984650f6a 0x8342a185890c6a 0x5cc32047b18082))) (q (q (w 0x150e2a185890f62 0x151c18a801d014d 0xf3c06880d90b0e 0xefc17e896510ee) (w 0x189a053c2eb06ce 0x1da42c5896f11be 0xbac17e83710ab6 0x1e54363458986ce)) (q (w 0x1d0406581d48f63 0xd9c31586ed0ea2 0x1f263ca86c483ab 0x195c189841f0899) (w 0x76c218444d85fa 0x190c2d1849704f2 0x25bc17c852b11ba 0x26943398621090e)))) (q (q (q (w 0x103c20a844d0d92 0x119c0008367105e 0x14ae175843b04ca 0x14aa2d1c2fd12dd) (w 0x1e342a285850bae 0x15842b187690b16 0xd9c17583710ab6 0x25c11f83fd095a)) (q (w 0x162439e452b8486 0x20bc40d841103aa 0x158c2eb85610b0a 0x14ac1b382eb06e2) (w 0x119c23285430082 0x90c04b823f04ca 0x6fc40441d5841a 0x206401b8291057e))) (q (q (w 0x124413e80b705da 0x1ea43b8864106e2 0x15c42b485390a52 0x1cb424380cb0cf6) (w 0xd9c36387370c3e 0x2de04b82650002 0x1b1430e85a30e41 0xbac1b8855b0ed2)) (q (w 0x2dc0ea846706ce 0x119c11f8243012e 0x150c106804108ca 0x29e0538620816f) (w 0x1daa0eac8f5065d 0x13fc44a82ff00a6 0x944120827903b6 0xebe0658367075e))))) (q (q (q (q (w 0x21c05080070afd 0x21dc4b283cf0192 0xd9c30986c9077e 0xaea003c2eb0002) (w 0x9f436f8291075e 0x26c05082410c86 0x277c1294087812e 0xc7446e8501092e)) (q (w 0x25bc1e982f9082a 0x1da43c68585112a 0x156c2b0845f0a52 0x21c1b887df0aca) (w 0x32c43b89a5090e 0x41b38007014e 0xbac233816302be 0x83405b85430082))) (q (q (w 0x1c3da86c6800f 0x1e106804108ca 0xf6c1eb8033139d 0x5cc043c2430067) (w 0x83400380a787f6 0x2de22d8496800f 0x1a8c23287950d75 0x10600486b90082)) (q (w 0x7c0e94007800e 0x79424b41d386e2 0x111c19f8442841b 0xebe27080f284a7) (w 0x1e5a223c545062d 0x52c13144e1870e 0x150e236873e8a57 0xe961cf83a5039d)))) (q (q (q (w 0x1d022c4c4650ea1 0x267c12645a388ca 0x15c42b685290b22 0x1ea429645d78cf6) (w 0xd9c33d88770ad2 0xf3a296c3bf05d6 0x16042a583710462 0x23f44b243cf8f52)) (q (w 0x66c32bc31d02c6 0x23ec027893702fa 0x163418a83131196 0xefc29683cf0a82) (w 0x112c39f82eb05fa 0x1c1c003836707e6 0x195c0d0444b8012 0x23ec027893702fa))) (q (q (w 0x163418a83131196 0x14b417e83cf0a82 0xbac0038367077e 0x129c3718752879f) (w 0x23f40b384ce8b1b 0x133e2a6831d097a 0xbe43e087a11039 0x3642678657872a)) (q (w 0x11d4368876b81a2 0xbac1e7873f0b1a 0x121c225870706ce 0x1c25380090ea6) (w 0x112e2ef88ce879f 0xf3e00483cf0e69 0x163617583670ed5 0x1724155c2950555))))))) (q (q (q (q (q (q (w 0x134411d83d502ce 0x21cc29a85df0aca 0x2744d5476b86e2 0xde41b8833b05fe) (w 0x17543b4855f0b5a 0x22a40b385cd0ba6 0xd9c20882eb110a 0xde419d822c8f2f)) (q (w 0x15fc2c087690b52 0x22841e5809d014a 0xd9c175879708ae 0x158c194422d8822) (w 0x145c28d876909c6 0x1c1c1164329846e 0x1e5e004800704de 0xdc430280971369))) (q (q (w 0xd9c0a282eb0cf2 0x17542d685d30abe 0x1ed606286288f43 0x3e23d0c0b90f42) (w 0x160404b85a90872 0x51417583cb1142 0x1ed4208800906ce 0x2e43d0893f08ae)) (q (w 0x1044003864b0f2e 0x8b221cc0090e9e 0x151c419479784de 0x133c2c3835305f2) (w 0x10441b382eb0796 0x1e8609d80ee899f 0xca23dac5d909ca 0x9bc3da893f08b6)))) (q (q (q (w 0x110a194c0070146 0x13340fe831d0856 0x16b40b381650b92 0x17642ea851d09a2) (w 0x7f4283442b8192 0x1cd41e78438899b 0x1b042fa43cf8012 0x10e61b380970c92)) (q (w 0x10e443c87670bbd 0x8b221cc75106ce 0x21e432685f50172 0x17343c680e70022) (w 0x1476003826f1152 0xdd2197c1fd065d 0x172444187d5060a 0xc1611b8225065e))) (q (q (w 0x157c28e80970f79 0xd9c21c88a90ba6 0x228221cc00704de 0x1fe417580fd012e) (w 0x364267451d931e 0x51428e879701a2 0x121c3a884110c9a 0xe1c008843908ae)) (q (w 0x10e6003836701ce 0x1374064805301e1 0xd9c17583ad0ed6 0x1c0c3a88627090e) (w 0x12b4251822f113a 0x18aa267c00704de 0x17343c680a3119e 0x1476003826f1152))))) (q (q (q (q (w 0xc14315842b0f69 0x14741b883d505e2 0x1da42af85ad0312 0x17342e985d509a2) (w 0x9bc1b388a90bb2 0x2282182c0070822 0x121c31580a30dda 0x133c208830508ae)) (q (w 0x12b425183670872 0x1e9c4e94305800e 0x189c36782910eca 0x208c00343d58ea2) (w 0xc1618283ce8857 0x2572267c2fd11bd 0x154a28ec3950606 0x263c2fa895301b6))) (q (q (w 0x22c43208387028a 0xdd22afc22f012e 0x1ea42b5837107ce 0x33c06a85df0bc2) (w 0x1bcc43c88cd0732 0x1cdc2af8367090e 0x1cdc3d880070946 0x1dfc4e943e78946)) (q (w 0xc141f3455f8196 0x15ac4624305879e 0xe6446785e108ea 0x242cb800906ce) (w 0xf9e3c38236879f 0x131c2a6867b02b1 0x148429383950a96 0x88c1b3824d0dfe)))) (q (q (q (w 0x221a0acc291090e 0x146426385330c8e 0x27429085270a3e 0xd9c37c85d1051e) (w 0x134444346c18446 0x61c1a646ff8a72 0x34432b86ff0aca 0xd9c148815901b2)) (q (w 0x1b0232bc22304de 0x9bc38387678786 0x1dae00480070da2 0x1da42718563061d) (w 0x1d94187c5170a36 0xc141e7876a8f6b 0x11ac36086d2879f 0x9bc1e186fd0e16))) (q (q (w 0x209c49f46c1800e 0xf5c174840f06e2 0xe641e6476b87b6 0x2a4057814c8fbf) (w 0x195c31a85f5028a 0xf0c00383870002 0x8ec0b1876a829b 0x121c1378367061e)) (q (w 0xd2c2b1862c8fcf 0x58c11d85170a36 0x1f9c05f80c90ed6 0xd9c32b86130fe2) (w 0x1c13783c3045e 0x118a05fc4870002 0x36437f88fd02b6 0x1fc4111829113e6)))))) (q (q (q (q (q (w 0x9bc1178367013a 0x2662064c4870002 0x14642ec85e70a6a 0x36406882370dfe) (w 0x121c13782230522 0x56e011887281a3 0xfec0a680bf07a9 0x3fa05fc00704de)) (q (w 0x51405780a90a92 0x1ed20a6c3870bea 0x18ac1eac0a30196 0x2fc369864d029a) (w 0x1c13786c108d6 0xf3c25684a3060a 0x5360048728817f 0x1e5c3934305817e))) (q (q (w 0xf1424843cf8e3e 0x14643b8854b046a 0x14842c6824c878b 0x88c2438291078a) (w 0xd9c362871f0e56 0x11ac073801104de 0x118e18280bf000e 0x161c1a985630699)) (q (w 0x223c1e582830072 0x11d439083bf05fa 0x44003836705d6 0x1284393841101ce) (w 0x9bc38f8727045a 0x12840738011000e 0x1b1406b83ce8073 0xe40738011000e)))) (q (q (q (w 0xc1405f84630942 0xf3e4b388c08073 0xca2231c6750e55 0x12843938411018a) (w 0x2fc182836708c6 0xe405f871f0c3a 0xbf41b3816c8073 0xc16235830482db)) (q (w 0x1b14003826f0ecd 0xc140008039017e 0x2fe0f581908073 0x1f520c8c28f1325) (w 0x114c15281eb884e 0x179443488b90f5e 0x1d742b484c70ee2 0x11d439f43058732))) (q (q (w 0x121c1cc83cd0653 0x12ac3a78753079b 0x2439486e70966 0x128624387de88c7) (w 0x145e24387df0e41 0x1d5a231c46b08c5 0x1ca437386d10956 0x1ba22a4c4630012)) (q (w 0x12c425186bd0f2a 0x12943ca872a8b0f 0x118c2c386db0d8a 0xc1201cc0390a92) (w 0x23744e94305890e 0x15942ad85290696 0x8b4444834b84e6 0x28c36a83670786))))) (q (q (q (q (w 0x8b41a5837088c7 0x8b6051836705d6 0xdc21a5c0c50609 0x8c0e943c7878e) (w 0x8e26084ef02d6 0xd320e9c3ab082d 0x15ac1ba82f90c02 0x3542ef85e10f52)) (q (w 0x23344678399019e 0x1c38383ab86ce 0xf1429044a58012 0x9bc1b38159049a) (w 0x5661488223090e 0xbac296848d0795 0x19ec2b48581077e 0x12942cb43c586ce))) (q (q (w 0x129600486e70012 0x131c31286470699 0x148429383970f52 0x1be4147878b1326) (w 0x1c1a6c26f06ce 0x2436886e70e0e 0x1c1c1a644a5894a 0x152625e85a48a5b)) (q (w 0x1e1a2c3c4710da1 0x1da43ea8237072e 0xa2414982010a32 0x24a442d84dd09b6) (w 0xa26062813b01de 0x1a04325852b0e89 0x1636205864a8a57 0x1a040a8852b0ea6)))) (q (q (q (w 0x2401c84a50c52 0x1812295c0090e52 0xef41b1864f0272 0x3141cc864b0296) (w 0xe3405180090ea6 0x16322cbc0e706e6 0x52c325458d8d02 0x242cb858d8b1a)) (q (w 0xe400380090e52 0x1d4a2cbc52b094a 0x16340628707060a 0x14ac25280090e9e) (w 0x243948597000e 0x562252c46b060b 0x4309861501ae 0x1af406585ec8a57))) (q (q (w 0x1be2295c52b0e9a 0x1b4c2c6c0a304de 0x1294295862b0dd2 0x119418284e1000e) (w 0x103c450452b860a 0xc12226c3bf089a 0x27cc49c459788ca 0x10e439987370d8e)) (q (w 0x1c1c3848507f6 0x32221cc3050072 0x18ac30981590856 0x32600880070c4e) (w 0x34221cc0110871 0x184c06481590856 0x1c21c86270c56 0xf12064c5970022)))))))) (q (q (q (q (q (q (q (w 0xfd43d586df01ae 0x185435e8387090a 0x1c00484a50192 0x32629583050072) (w 0x3463c9856f0ba1 0xa2436741598446 0x9bc00080a307aa 0x32c2314289800e)) (q (w 0x274c093875c8857 0x1194374443991aa 0x1af437283050856 0x129429580c90512) (w 0x78c011442b800e 0x9cc41489d3049e 0xf54187877f04d6 0x1af411180cb0856))) (q (q (w 0x14ac1b384a50512 0x8e00380c90146 0x32609d828f0edd 0x1c000834d0d89) (w 0x1b6a0f1c4a50046 0x190a011c1e30046 0x190a0f1c6730e92 0x5443ca87410816)) (q (w 0x1c8431086730d92 0x7d4198428988d6 0xa262338288861f 0x3fc04b804f0ab9) (w 0x202c1c381510ef6 0xbf4175846b06ce 0x71c14483c50172 0x1c144846b078a)))) (q (q (q (w 0xb620e3c3050046 0x78a144c1430d6a 0x6b418741e388ce 0xc3e0a5802705ae) (w 0x6721a6c4670c85 0xd320cec15f02c2 0xe2c0ce830f089a 0xdcc1fe821d090a)) (q (w 0x156c2c580e70786 0xbac1b885610a8a 0x1d02187c0a306ce 0x1b240ff80cb045a) (w 0x19cc37b81e30c86 0x71c18787210e7a 0xfd400380390046 0x3141e2422d860a))) (q (q (w 0x12140f1838a878b 0x1b3a0f1c0e706e6 0xa144e9834b8696 0x9de000827705a6) (w 0x7cc18d89b302f5 0x1bec01382d7035a 0xd34117814b04ee 0x10e20bdc5650a52)) (q (w 0x159427285290196 0x1b4a13bc55b0ed2 0xd9c1b8827701f6 0x19ca07dc0070146) (w 0x78c07d817b08ce 0xf1411684850716 0xdcc1758371061e 0x8c15c803906ce))))) (q (q (q (q (w 0x28c07383c3060a 0xb6207dc007038e 0xd44223417b826e 0x68c22a856d009e) (w 0x18ac130872a838f 0x8b63ca861283c7 0x9de33787490c81 0x1f22187c3fb0f61)) (q (w 0x11ac187822d04c2 0x8b6182802301f6 0x1902187c3fb0909 0x1c7c337873703fe) (w 0x11940f1431b87f6 0xc14011822d0636 0x1dfc01241e381f6 0x1b1c012c2230196))) (q (q (w 0x8b6051871f04ee 0x7cc0fa81c710f5 0x6740a5802705ae 0x1b2431a82fd043a) (w 0x99449689d2838f 0x32c0f9c3d50efe 0x1c051821d038e 0x94000834a838f)) (q (w 0x1214233838b038e 0xdcc11683fb08d6 0x3ec18280230072 0x1c0f180a301ce) (w 0xa1409b82d2804b 0x1dfc126885104ca 0x88c06582fd07aa 0x119c4ce84650e82)))) (q (q (q (w 0xe400380250146 0x8e0f183050046 0x9610a820b0371 0xe60c083071041) (w 0x4d207dc2fd01a1 0x3143d04135820a 0xe606c8038838f 0x67206cc2dd030d)) (q (w 0x5543b24187843a 0xe9c35941559052 0x78e3e18846833b 0x126424a828b1121) (w 0x82e44d896883eb 0x1eb210ac42313b9 0xb843f541e383c6 0x9de00889ca845b))) (q (q (w 0x2462145c14b054d 0x30c06442a78806 0x85620282148193 0x3d216ec0d906e1) (w 0x18a2182c13f00b2 0x16541f443078276 0x78e0f182c08637 0x32c25f845f1041)) (q (w 0x8040fe83488697 0xf5648080ee878b 0x6e21f4c43708a9 0xa5c0f141ed83da) (w 0x102e112823683c7 0x9b411d81bb058d 0xb7c17083748857 0x1aa41a1891c8873)))))) (q (q (q (q (q (w 0x1d7a223c37b08b2 0x111c22c837703ce 0x27221bbc7690f1a 0x3543544447827e) (w 0xd2449240d5897a 0x14643b483e6889b 0xf9e07784dd09b6 0xa8c06b881f0f15)) (q (w 0x6b40d882b688b3 0x93c22e831a835b 0x6c61a584611042 0xf9a15bc39908b1) (w 0x8a44aa431b818a 0x6c606581b08697 0xf9e2e884610cf5 0x195222cc29b0a11))) (q (q (w 0x33c06a4463925e 0xa9424d40cf8d52 0x12560a783b481ab 0x126e1cc80d709a9) (w 0xfaa1b5c36b0cc9 0x9262c5887d0492 0xf9e3b480cb07cd 0x129610384c10a19)) (q (w 0x12fe245829b0931 0xee2260c2eb1241 0x11dc36544d58292 0x24fc370450d8e2a) (w 0x1ef43ee89088a57 0x14ac359455b85d6 0x1306260872e8a57 0x4ba2aec4b31385)))) (q (q (q (w 0x24fc13785d90a72 0x49c09580ee8ac3 0x1eba095c0a3024f 0x103c49f45658f36) (w 0xa840bf83ce8adf 0x16561cc8950879f 0x158e27185630ee9 0x1d922cbc7b31211)) (q (w 0x24222d2c02d0f4e 0xbac48445d18b02 0x11fc09c83d48bb3 0x17b6152829887ab) (w 0x204a300c5c10ccd 0x10443b9462592fa 0x74077462d8826 0x9a4441464f81e6))) (q (q (w 0x1c355465784e2 0x159c3aa46658d66 0x23e22b3c3670bb2 0x19d63e2847f12fa) (w 0x3cc114803b12a9 0x19d412682510c9e 0x171c29488d309ca 0x1e6c471467588fe)) (q (w 0xa4424387848d53 0x1bde00486d88d83 0x14ca37dc10f099d 0x1ad416946ff9082) (w 0xe4c3d742d38296 0x15bc1ec4749883e 0x8ec11b816308b6 0x9bc29843d984de))))) (q (q (q (q (w 0x15be1fd866e8a63 0x1d7e2ba84e10aa1 0x15423b3c3fb0aa1 0x4c33b876b8046) (w 0x199c3b7c017001a 0x1a043bac4690ee7 0x24dc17d83128d03 0x1954058801a8ef7)) (q (w 0x127c00b8013001a 0xd043ea477f8c1a 0x604486824e8f0b 0x141c27984bd02d6) (w 0x81a3c3c6770cc6 0x144609e82078a22 0x93432880b900ed 0x142c2e380970a52))) (q (q (w 0x19ac2db838508f6 0xa3c1608137027a 0x15e411185590aee 0x1834340876f0c02) (w 0x1dfc00b8013001a 0x16a03bc6810996 0x9bc03b405b813a 0x3400b85590efe)) (q (w 0xc041f540778026 0x22d42db46018302 0x3400b804f00ce 0x11a42bb46818026) (w 0xb5c0a1801a8edf 0x15cc2548651043a 0x1dc30682850546 0x1e2e0098017001a)))) (q (q (q (w 0x59c3c3822d0911 0x154c1df89a902ca 0x34c0bf818707f2 0x9344098651019a) (w 0x88c03b86770f16 0x16f42c085c70a52 0x1c2424085bb0b16 0x4c00b800d0eea)) (q (w 0x66c06c868082cb 0x151c33b816102be 0x3340b2867d0b8a 0x1944111824d01a6) (w 0x1c2424085c70a52 0x4c00b800d0eea 0x123c31641618c1a 0x7e410d85b70b7e))) (q (q (w 0x194406680d302c2 0x88c03b8663049a 0x12042e384d10a52 0x5c00687750e12) (w 0x5860b2867d0026 0x12ac0b2c3a3076d 0x18343358683070a 0x1c24004857700ee)) (q (w 0xa8c2b9877502cf 0x34009801702c2 0x15e42e0877282c3 0x58400b8013001a) (w 0x3943af41618efe 0x3400b85910bc6 0x1226335860d0026 0x12243cc856f0ca1))))))) (q (q (q (q (q (q (w 0x10b417d807704c2 0x18340b0866b0736 0x122423285728913 0x1226009800d002e) (w 0x59a0b2c38502c9 0x4c00b800d0912 0x10b41cd856482cf 0x122438481670d0a)) (q (w 0x584009800d002e 0x994137846282c3 0x12260af887482cf 0x57c0d783d7066e) (w 0x15be0048708835f 0x248a0d7c767035d 0x21344b745bf8536 0x28c2ad857a8c5b))) (q (q (w 0x19dc1b3800708ce 0x156e00b8013001a 0xe4c1d180e50d09 0x18bc3c6814b076e) (w 0xfd42bd85d90afe 0x156c2bb8383090a 0x3433584b10822 0x19ca2adc0170026)) (q (w 0x18340b0826107ea 0x154c33586510ab6 0x6bc009800d002e 0x5c009800d0876) (w 0x121c2f584428ab7 0x17622f5c4110842 0x121c45485d30b06 0x15640b384650d0a)))) (q (q (q (w 0x5c233857b0ab6 0x59e2088013001a 0x19ba2adc46b0af1 0x5c21d8167035e) (w 0x6a0b3c013001a 0x6be0098017001a 0x5c00681670add 0x23b438b456f8026)) (q (w 0x1c2424185c70a72 0x4c00b800d02ce 0x160c09786848b07 0x1c2424185c70a72) (w 0x4c00b800d02ce 0x197413e84628b07 0x118e0d7822f0b06 0x118e2318265125d))) (q (q (w 0x183403b80b11261 0x6be0d7846302be 0x121c14888250f7d 0x15bc237857688c7) (w 0x160e0098017001a 0x34c06689bd123d 0x72c151839b1306 0x14a411186770cc6)) (q (w 0x1a1423e85c709a2 0x6bc2da85c10af2 0x1c242c1856f0aee 0x4c00b800d02ce) (w 0x11f44e085c682cf 0xb2c09380e4835f 0x15be20885d8824f 0xd2a2c1c223136d))))) (q (q (q (q (w 0x193c469824d00a6 0xd2e26f852301e6 0x26c05080531355 0x148e23b857889bf) (w 0x170623b82a30af1 0x174e04d80a10985 0x4ae210812b0f5d 0x1e3416584730af5)) (q (w 0x1c242e0847b0b76 0x11bc2b945c188d2 0x8a2e0c5c10c5f 0xc942e089270a9e) (w 0x15440b3832b063e 0xf4c119882e8aa3 0x1ea42c087710f7a 0x153c3b5423385d6))) (q (q (w 0x193e21086528b83 0x23604684270f5d 0x8d411b80a502d5 0x2cc2bb4235844a) (w 0x37c2bb46538156 0x2c4425465d81b6 0x17c03285768cc7 0xd9c31687648cd7)) (q (w 0xc6e051831a8c5b 0x16e2337c45b1151 0x240a340c1c5037e 0x1152342c053018e) (w 0x88c298430b8616 0xfde25683f68a63 0xb2238bc4670d61 0x1242164c5eb116e)))) (q (q (q (w 0xb5c13282850f4a 0x104416481f905b2 0x138434342c9890e 0x1a1c1fd88708bd7) (w 0x95c441837c8ebf 0x68c07f80250172 0x5fc0a78067005e 0xfac2f8845d02fa)) (q (w 0x195434787b70c9e 0xf7424386b30d4e 0x15ac2ef87710842 0x11a435585e30b5a) (w 0x163c34383fb070e 0x1a9414882cb0bc2 0x1adc25186bb0962 0x1a8a012c75f095a))) (q (q (w 0x1ba012c02508d6 0x9438b406f8642 0x17c4018825a804b 0x1940fc8203034a) (w 0x68e2f586b68063 0x82a12bc3870f45 0x19401881a102c6 0x43c460817d0d0e)) (q (w 0x12b435b86d70822 0xe1c12b86bb090a 0x98435280250d5e 0x212018c4670d62) (w 0xb2a015c1010056 0x1a8c14885d90bb6 0x133c17b86ab12e6 0x262c352810f11be)))))) (q (q (q (q (q (w 0x1ac401286af0822 0x119435d803107ea 0x53c015410f8d0e 0xd441ab81f90be2) (w 0x43c1c9896310de 0x1ac423286bb090e 0x104434383f500ca 0xc401286af070e)) (q (w 0x116c49a402b8346 0x10434340318b9e 0x1aec1d180418d56 0x16d402f8686821f) (w 0x5142fa80ff0152 0xac3518701070e 0xb24392414f8c66 0x9435782610962))) (q (q (w 0x95e1a984408417 0xcbc13487d5084e 0x1dc42d688a9005e 0x1a9c3ad85df0bc6) (w 0x104424383930d66 0x514343820b0d4a 0x94357814f0c66 0x18ca087c1a3021e)) (q (w 0xe1c1db814f828a 0x3742da41a3821e 0x1774358420b81c2 0x82c1c0847305ee) (w 0x1aec25886a50082 0x68c25686b70946 0x94357802b021e 0x51c1104025870e)))) (q (q (q (w 0x1a1c23486648057 0x43e18083148083 0xc620d1c29d0fa9 0x1ad416a420b80ae) (w 0x50c38282888443 0xa2625785f684b7 0xc8602b80530979 0xe141bec0090d55)) (q (w 0x128e151896a87eb 0x4dc061883f1215 0x163e3c08322899f 0xc4c18c803d0611) (w 0x16d603188e08613 0x10442e8c5d10b51 0x160447545db8cf2 0x17de0a9882a8bd7))) (q (q (w 0x19d2319c3211205 0x1dc4417464f837a 0x174422146558b02 0x2bc03745d18842) (w 0x1122005c1450016 0x16043d482eb0822 0x97c0e481ec80df 0x7b642180f08393)) (q (w 0x97e05d80c10a91 0x19f2224c5510ae9 0x24348416782ce 0x2b405a84488a93) (w 0x273409d8858815b 0x154609e85fc816b 0x1ae21fac3f50d71 0xd1c2ce457586fa))))) (q (q (q (q (w 0x126424b81e1087e 0x1e342e38539057e 0x121c49f88ef0b76 0x7862de877104de) (w 0x93a24cc36309a9 0x1ef204ac24d012a 0x13d425b85d306d2 0x93e029805709de)) (q (w 0xb364e886a90599 0x9c415f81bf0921 0x1d640f387ae837f 0x59e0c3816683cf) (w 0xfd20c3c0e30cb9 0x266c4f94025804a 0x1136202844c87eb 0x33a26ac42d0a39))) (q (q (w 0x7bc03c40cf8872 0x1b2a03cc0850102 0x2062048407033a 0x19d2042c4030a55) (w 0x18c20cec13b04e2 0x9c440b41ef828a 0x10e60078448880f 0x9cc4f781c31019)) (q (w 0x16f43b885c709a2 0x233c3e1812e8a3b 0x3cc06381928a57 0x64c41b45fd81ea) (w 0x17f402b8053098a 0xf4620883d08bfb 0x45a32ec6f70dcd 0x25c0f6411780d6)))) (q (q (q (w 0x19b637f866c8ccb 0x1eba0dac3410369 0x11fa19fc33f067a 0x4f431d46758a3a) (w 0xc84087467984de 0xda43bd854d045a 0xd9c3ce867a821f 0xfb402581f686d3)) (q (w 0x106a025c3ef031e 0x27ba0c7c1d70672 0x1dc42c084151156 0x9a4114893483af) (w 0x1da4431824c83ef 0x213c48743398a3e 0x174c28443ed818a 0x1d641cd87d487df))) (q (q (w 0x1e3401782b50532 0x1174177441b8ee2 0x3d43de8057049e 0x19f621687d4849f) (w 0x15d602084770ae9 0x68a1bdc0c506f5 0x59435541a38736 0x129c02086b90012)) (q (w 0x1ab40a781658d5a 0x53e0a786ac8d0f 0x4f41e089110fa9 0x121c2de8771037e) (w 0x1d641a385c70a72 0x25ac23f85bb0f1a 0xed41b185f10522 0x11fc2dd878d032a))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c35686a70d66 0x1aec02086b90aea 0x53e352814f0d0e 0x53c012c0250d59) (w 0x23b4061819c829f 0x16ec1f386b0832b 0x1a8c23f85c70a52 0x10435c85750d56)) (q (w 0x53c30886a508de 0x244434283ee833b 0x6fc272813f060a 0x16f43b88291090e) (w 0xf9e23f85c70a72 0x4ec40889110949 0x25ac0df842f07ce 0x10ec35386b3090e))) (q (q (w 0x16f43b882910d62 0x184423f85c70a72 0x15d435286a3029e 0x67435d80410d72) (w 0x118406382dc833b 0x20443ff825101d2 0x234c22682cd03ca 0x1672074c3470522)) (q (w 0x1d641a380e9034e 0x1ea43b8878d037e 0x16f42dd85390a52 0x121c23f896b0b8e) (w 0x1a8c35386b30522 0x1ae42ba86a50876 0xf740a786110082 0x11b435d40e9833a)))) (q (q (q (w 0xee2074c19d01d2 0x11bc355414f899e 0x10435c86bb0012 0x12cc2ae814e833b) (w 0x10435c86ad01d2 0x1a8c1c785750d46 0x10435c819d0aea 0xc7409c85fc829f)) (q (w 0x171c27286a70d66 0x1ae42ba86a30902 0x151c18b81b50082 0x12042dd85c50f1a) (w 0xd441b185f100b2 0x10435c86ad029e 0x107c0d4414f833a 0x15d40e586a28353))) (q (q (w 0x12cc01283b70726 0x59435d80410d72 0x1ab407482b90fc6 0x240a012c14f0c22) (w 0x110a074c0590272 0xdf20a7c491037a 0x59602086b908e6 0x1a8c0b286d70945)) (q (w 0x10435c80250aea 0xdbc18a4025833a 0x59605582408083 0x1f320cec0b10c79) (w 0x18f20dec2b90fca 0x1c3a0dec1bd04fa 0x1f520dec1bd0966 0x49448888d111ea))))) (q (q (q (q (w 0x121c2e38539037e 0x1d641cd85bd0ee2 0xa5c23f85bb0f1a 0x8a40f287d4859b) (w 0x25ac166824d04a2 0x171c29c81bf0a52 0xe6c2de8771090e 0x11fc2dd878d0eb2)) (q (w 0x1a6c01242cd852e 0xdf6312848085bb 0x6521f3c0c301d1 0x65623f85c70a72) (w 0x122c114829b0a09 0x122e264876488c3 0xd1c3ea82990b35 0x1b0a251c759092e))) (q (q (w 0x1d6a264c137107a 0x1e22267c02d100a 0x16bc4f745058546 0x1676004871c8aeb) (w 0x249a2d7c0090c79 0x11412a45f18012 0x243894045808e 0x95629787d4808f)) (q (w 0x9cc4f781c30475 0xa7415287d48a5f 0x184622d893e8bfb 0xef22b0c4870ac1) (w 0x9c41a4435f86be 0x5140588178877b 0x25c0b1824282f3 0xbac2c0806f1282)))) (q (q (q (w 0x184630882368c4b 0x78a342c26f0a55 0xd0c22641e38276 0x7de14381f68687) (w 0x1c3a12ac86904a9 0x261a143c61b04c2 0x34437c839705fe 0x88c12380010322)) (q (w 0x1bc1b682328323 0x1cc4107406f8822 0x904012420f842e 0x6400a8438842f) (w 0xbfe0a4835e8467 0x15041a9833b0625 0x30c483433b8b52 0x10e621382a686bf))) (q (q (w 0x1c62133c2670f59 0x5ea1e8c71107a2 0x4dc41a417b84ca 0xd3c1cf82328d0f) (w 0x23c2119c2ff076e 0x8da1a7c0e50f1e 0x8de28c865506de 0xf6210ac2150885)) (q (w 0x54416442e985d2 0x19bc11b439f8962 0xb2a11bc4110ee2 0xf6614b812f0f86) (w 0xa8c29485e70595 0xa442c14655805a 0x88c14887ac8b07 0x119415b86a08cdf)))))) (q (q (q (q (q (w 0x1a3e233869705fa 0x1a3c34dc46b0d11 0x1a7421e83228d1f 0xc5c1fb868b0922) (w 0x9040bc87d904ca 0x15142f2846b0d12 0x15a42b684c70ee2 0x13c05c848706f2)) (q (w 0x119408080fd0d42 0x51434780250162 0x1a5c17e8367070e 0x10f6318817988ce) (w 0x92347c13b0d15 0x83c01246a384fa 0xeb424785d8841f 0x210c18c46a58b02))) (q (q (w 0x1f5411486888d4f 0x13540f2828b0a96 0x18c420a856912ba 0x21ec06289a1090e) (w 0xbf41cc83670ace 0x1a6434684690d22 0xefc23286a10ca2 0xfdc34a84670d2e)) (q (w 0x22940f843f78d26 0x10f4234869089ab 0xfde34983f70c1e 0x9f401586650481) (w 0x139434485f9004a 0x31431885710516 0x119c34b865110f6 0x183c23286a1095e)))) (q (q (q (w 0xfdc1c18691070e 0x128434842418d26 0x1a5c23286a108d2 0x906120869d08ce) (w 0xfde26184f502a9 0x9227ac47f0d3d 0x9f6132827d0916 0x159e02b809f01e1)) (q (w 0x1a7c004846f0d21 0xfba328c6a10482 0x20ea1f7c17f0302 0x134422f845d078e) (w 0x28c2de87a90b8e 0x108c11487d4878f 0x5fc47b85d7049a 0xde42b885290362))) (q (q (w 0xa3c06582fd06ce 0x11fc34f84670d2e 0x1a6434685330b76 0x1e342c743798d3a) (w 0xa442e385bb0a52 0x175e1a387d48b1f 0xeda0cac28f0329 0x119c34b41ef83de)) (q (w 0x1a8434e84b50842 0x199425684f48ccb 0x1d640a28393076e 0x1a8424386310646) (w 0x1e3415c838508de 0xb0429b87e90a66 0x1a7c23286a089eb 0x13d434880090936))))) (q (q (q (q (w 0x1a4c14782c10a66 0x414096449b8c1e 0xaf40fc808300e6 0xc841f784e704e2) (w 0x71c46c8229009e 0x34414783ed117a 0x14a429c80cb0276 0x25bc2b884ed09ca)) (q (w 0xd8c0a4836705fa 0x139422385ef0c62 0x1a34065896f0ae2 0xbf4120868b0d32) (w 0x1a441b384670d2e 0x20e058802480e7 0x2c621488f50889 0xb1c49f81bb100d))) (q (q (w 0x92068c26d0d02 0x8fc012412d8502 0x90e1218024847f 0x92136c27b0049) (w 0x2ac0124245848a 0x2ce05980248157 0x920b8c1710049 0x5d4012417382e6)) (q (w 0x5de0bb802482eb 0x920e6c1cd0049 0x1864012427984f2 0xa06416802484f7) (w 0x9203ec07d0049 0x19fc01242bd8d7e 0xfbe26c802487db 0x224a159c2b30049)))) (q (q (q (w 0x8bc44f44d9845e 0x15c646b802489eb 0x9230cc7b90049 0x86401246658e76) (w 0xab615680248433 0x92043c0870049 0x198c01240a7814e 0x21611780848cc7)) (q (w 0x92040c22f0101 0x1bd401240ad815a 0x6760ce8024845f 0x92329c6530049) (w 0x59401241bd837a 0x96312802482cb 0xbc617887ed0c15 0x17da305c18701f1))) (q (q (w 0x1d143a945f780ce 0x52c2d746258e36 0x27140ea82548cff 0x16f43b884870822) (w 0x170c2d685bb0f1a 0x17f61cd85fc8d03 0x1f4354c6a30b5d 0x1c640ce80250e22)) (q (w 0x6f623f85bd037a 0x57428989a701c9 0xdbc0b585b309de 0x261440680a506da) (w 0x171c26886eb0e2a 0x17142a385bb0f1a 0x19d4243822308fe 0xe6c3d7415d8d86))))))) (q (q (q (q (q (q (w 0x1bac38a89bd084e 0x16ec3c685c70a52 0x7fc2ce847f02ba 0x199c36181bd0c7a) (w 0x11fc37587150d02 0x6f431e81ff0b3a 0xd1c48f415d8cce 0x1d6413280cd01a6)) (q (w 0xa1416c8789092e 0x1c6425987f3043a 0x7fc2ce848702ba 0x1c540de82230c7a) (w 0x1b0c33f86eb0cce 0x1e342e384d10a52 0x186a0aec47f0b76 0x11fc2e3815d1382))) (q (q (w 0x30c1ea41bd8d86 0x25ec16a821b0bf6 0x9940de859d0956 0x19fc111848b0146) (w 0x11fc2e385290d86 0xf420dec15d0c36 0x2b4078827b06de 0x7040c280370076)) (q (w 0xa9c3ea84fb0922 0xab438c82cb0a2a 0xd1c22f82290b5e 0x1d64126825103ca) (w 0x1b0c3758715092e 0x16042e384e50a52 0x16ec3c685bd0ee2 0x121c0ae861b08fe)))) (q (q (q (w 0x19fc0de86190b3a 0x167436182a30cce 0x199c33f81bd0c32 0x1b0c0ae861b0186) (w 0x16ec3c6808c806f 0x1a42046c5c30b5a 0x56c11d4037806e 0x171c26885bd014a)) (q (w 0x576131869082b7 0xdc23a81270e25 0x16ec3c685c709ca 0x1672093c47b0146) (w 0x49e01b812708e2 0x16f43b889c504a9 0x1aa42b841bd890e 0x11ec2de80250e22))) (q (q (w 0x68c4b541c18d22 0x23d40de843f0f5e 0x16ec3c686eb0e2a 0x16f43b8848710d2) (w 0xb3c088860a8347 0x17dc10d80670b6a 0xa141a883570bf6 0x68c21082cb088a)) (q (w 0x11c42ce84750e26 0x70409385af0c36 0x170c3c685ad0d22 0xdc33f847b0b76) (w 0x12cc0ae85ae8223 0x19fc01b81110e32 0x23d42aa41118cce 0x15d44e2844304b2))))) (q (q (q (q (w 0x1e344b585c30b5a 0x49e243847d0b76 0x1c6a0aec1110e1d 0x6f60ae81a388d6) (w 0x18420e0c2690779 0x49a12ac5190ee2 0x78c31442598822 0x121c45f41e38ea6)) (q (w 0xef62d7864a84c7 0x2434f87470045 0x1b4423b871a8047 0x47c12643d18046) (w 0x160448a411d823a 0x105c49f411f85d6 0x1e3449187d487ab 0x15fc0fe820106a6))) (q (q (w 0xbac2ec85d10ec2 0x1c542088421077e 0x1c4423387130dd6 0x1c7414884e10e32) (w 0x1b0a20bc69108ca 0x105e38d841708d6 0x1a44270839f0e31 0x1b6438884670e26)) (q (w 0x18f221fc71b082e 0x1a4433381ff83fe 0x105c36c843f0e3a 0xaf433581cc882f) (w 0x121436186d907ea 0x11ac38c871d050e 0x1a44270846507f6 0x1c4c0738387082e)))) (q (q (q (w 0x736387871b08ce 0x1a4201bc70f006e 0x1f6132819d00fa 0x3e2143c0830201) (w 0x1b0a0cec137033a 0x1c7414783f588e2 0x7340ce86610c76 0x67615e866b00fa)) (q (w 0xafa20bc6530485 0x1b0c0fc828f0996 0x105c02680df0336 0x5cc15e866b033a) (w 0x136348807d039a 0x13403ec15d0db1 0x6f436c419d839a 0x256201bc6d9006e))) (q (q (w 0x199c25483fd03fe 0xdc03e871b0d22 0x1b0a01bc7190db2 0x91203ec0c50186) (w 0x12ac1dd410b8216 0xf426241bd874a 0x5d60ba8244807b 0x7fe46782971311)) (q (w 0xafa15ec4770d11 0x7161008443038a 0x11a434883670ea9 0x1fa42b5847f0d3e) (w 0x105c2f08978882f 0x10fe2ae8630882f 0x1a7c2a483a106b6 0x22c0f6435b8482)))))) (q (q (q (q (q (w 0xc7406c854b0326 0xbb418083df045a 0xd8c4218319062e 0x22e346869906a2) (w 0x15243ac82a30579 0x1a7c23d85bb0f1a 0x7b620b868b0482 0x7b4116c46f0d41)) (q (w 0xf7e0518304857b 0x9bc05182e90365 0x10f434f41b38ee2 0x1cc1bc42e98012) (w 0xba4307846b0d12 0x1a7c17e83750ed2 0xaf434883670012 0x7b4328868b0d26))) (q (q (w 0x1a7c239854883db 0x7b60f6869708ce 0xd9215ec33d0639 0xd962e384d10146) (w 0x1252184c53d0611 0x1a341534375870a 0x10843468699024e 0xe6c23986970d3e)) (q (w 0xa9c220441783da 0x185c2d3448b8d1a 0x1256120868b052e 0xd441da81490c61) (w 0x12543db848b0bde 0x9041c1868b0736 0x7b41c98693082e 0x105e23986970842)))) (q (q (q (w 0x11ec245c4690d3d 0x108449185e10fd2 0xd2254c29d0d2e 0x162c21080b1101e) (w 0x170c2d685bb0f1a 0x1a3c0fe84d2806b 0x11cc34b82410d16 0x2c44b5869e8163)) (q (w 0xd5c2f783750c1e 0x1a5c210839306a2 0x12a420b82a50d26 0x1112058c1ed08e6) (w 0x904345849503fa 0x2c401a847b0d3e 0x1a5c21084a9082e 0xa944b5403588e6))) (q (q (w 0x10bc234869f0163 0xc5a1abc4730d2e 0xd2425e8301057a 0x26c05089110a0e) (w 0x210c182813f080e 0x1a2c31884990bde 0x1a741c9868d0d32 0x151c2e384e50a72)) (q (w 0x4fe307847b0b8a 0x3644b5809b0659 0xc641a083010116 0xd8c2f78843062e) (w 0x183c09f843f06a2 0x16f40f683930d32 0x151c2e384e506ae 0x11a434f847b0b8a))))) (q (q (q (q (w 0x11cc34b80350d3a 0xe140f7408b890e 0x22e0f683930116 0xc8c1f58183062d) (w 0x1f544488341067a 0x9a413881ab09f6 0x151c2dd878d0b16 0x26e243847b0b8a)) (q (w 0x3662438297037d 0x166c0e983470975 0x26c2ba80d9027f 0x1a4c04584b30d16) (w 0xd5c29c87710f1a 0x11ec2e385bd0b76 0xd434e84690d3e 0x7b41e1868d0d32))) (q (q (w 0xc7201ac4730d2e 0xd4116408b8736 0xde204dc549006b 0x1a24039896f0ed2) (w 0xbf4174860f08d6 0x119c34b869106ce 0x1a7c34982410d16 0x1e2201ac0350136)) (q (w 0x1f52039c813007e 0xbc15a832f138a 0x16f43b88411090e 0xc22017c5c30b5a) (w 0x1a64017409b8a2a 0xd434a84830d1a 0x58c351824481b3 0x11743de806f012e)))) (q (q (q (w 0x1ea417583cb07a6 0x1a5424185bd0b02 0x104406c868b006a 0xbc206cc0350d2a) (w 0x3641164183814a 0x228c26a40d98916 0x2842e9894e83db 0x111c182890d03df)) (q (w 0x93c0758400845b 0x1dec44c890d03de 0x7c08740eb877e 0x257a0f7c37101e2) (w 0x8b407581ef0142 0x139406c868d0d32 0x162c3bd87a90b8e 0x17142a383bf0b76))) (q (q (w 0x16f42c088990386 0x1a7c17585970906 0x3ae01a869508d2 0x28c0c1810f06e1) (w 0xbac346869901d6 0x134401a8695077e 0x162c2de87a90b8e 0x120c2e285470b76)) (q (w 0x244a075c4690d3e 0x16ec4eb823106da 0x126a087c4830b7a 0x123c23b8689027a) (w 0xbbc00f831906b2 0xc7428a84f70aae 0x22643bd80eb021e 0x17142c0858b0a8e)))))))) (q (q (q (q (q (q (q (w 0x120c2cb85bd0b76 0x1a641df84690d3e 0xd434a82eb0d1a 0x11cc34b40eb81b2) (w 0x229c0f640eb81d6 0x52c06c869d0966 0xdfc1ae41838d26 0x52c06c869d0966)) (q (w 0x1a4c075868b0306 0x12641a886a683db 0xd6c0f8839d0aba 0x12cc01a869505d6) (w 0x17142a380d90d3a 0x183c120869f0906 0x3ac3458183070a 0x137a06cc1ed0d26))) (q (q (w 0x16440db83150ef6 0x15a42b687a90a8a 0x1a6a075c2fd077e 0xbf430780eb12de) (w 0x1a3434c82eb02f2 0x1a7c233869706ce 0x1a5406c86910012 0x80432d4035806a)) (q (w 0xd434940d983fa 0x6b416840358c62 0x5e6104803481d7 0x1c6a0c1c7570e35) (w 0xe740e741ad92ae 0x5c60b8824483db 0x221a0f7c2eb0c3d 0x7c612380010446)))) (q (q (q (w 0x204a0abc15711bd 0xa8428f878d041a 0x8362c986148413 0xd12116c27b0069) (w 0x1da419f842d072a 0x83431542318f1a 0x5be0b78034841b 0x1822120c3f90069)) (q (w 0x186a127c60d0516 0x9bc11b427b88ee 0xaf62b88034856b 0xc64189801d0079) (w 0xf614881e0803b 0x2f605e80c7096d 0x2184038803b0129 0x55427784f9017a))) (q (q (w 0xa8433a84588077 0x25600486c280e3 0x171c2de84d10365 0xee111803a817b) (w 0x31e1c281510ce1 0x1c6a0aac0670069 0x125a0d9c3850dc6 0x28c3ed42a18fa6)) (q (w 0xba6021831485a3 0x4c61cd80750261 0x732178c3f30069 0x69401a430582ba) (w 0x5c40bb81d0834b 0x2cc15c80e7048a 0x5de351863e82e3 0x31c01a417182e2))))) (q (q (q (q (w 0x31e18280b302e2 0xd422482ad0035 0x5c61c2815107da 0x31c0b881650b41) (w 0x31c0b88177060a 0x11a439440c7860a 0x17e02f803482e3 0xfec01a417781fe)) (q (w 0x5ce0b9803483a3 0x18fa156c05f01f1 0x1a0c07082ad0106 0xb62156c305018e) (w 0x5da108c4b30422 0x3841568151070a 0x19ca063c305018e 0x2ac12142ad82c2))) (q (q (w 0xc161f786048157 0xc2606e80e10e11 0xd20cdc19b0069 0x24063418b8316) (w 0x8e01180c68627 0x25218bc4670a2d 0xdcc196c59d0fea 0x31c197c3730c4a)) (q (w 0x40401484488683 0x10cc121402992a6 0xd040a88261070e 0x19dc0034261806a) (w 0x54401a82610c32 0x1c8c0034261818e 0x9841a0c0c7006a 0xd16003803484c3)))) (q (q (q (w 0x1f84235822f0b95 0x85c24f82dd006a 0xd2130c31304c2 0x39c0b084ab0cca) (w 0xd1406342dd82a2 0xd216ec2dd0e96 0x1d0c1a2435789c2 0xa261448034868b)) (q (w 0xd160638387068a 0xd143a78219065d 0x5440738161018e 0x58616e84930626) (w 0x31c01a80a70f61 0xb74011839f08d6 0x8a053c34102c2 0x98404180a7069a))) (q (q (w 0x29e23586348047 0x39436784e10879 0xe643aa84c70bca 0x1b4c23386c906ce) (w 0xd2063c46b08ca 0x31c362863f04ea 0x31e0738467055a 0x12c425783170e4d)) (q (w 0x119406384b10e56 0x1d442b78736818f 0x15a4270830f0b02 0x12c417e8793006a) (w 0x119c3958741070e 0x31a0b0c0c708ca 0x2112063c1610f2a 0xe9c2c885e507c2)))))) (q (q (q (q (q (w 0x5862b4856d098e 0x11e406384690399 0x6860d08034818f 0xc8c10cc3470899) (w 0x1c4a130c45b108e 0xc14384427588ce 0x11dc23583bc85bb 0x17ec0048604860b)) (q (w 0x19c189c13d061f 0x20c07e83850bea 0x19e01a8137060a 0xcac004846b039d) (w 0xacc026831f064a 0x38c15c80e700ee 0xb72026c0db01be 0x61a0e7c137027a))) (q (q (w 0x18418942dd8012 0x3dc23581cf05ba 0x19c07180df01b6 0xd8c193807880c3) (w 0xc3c38c80690ef2 0x1c4423d813d005e 0xb742ce85930a1a 0x39c0088471048e)) (q (w 0x13406d80df01c6 0x184080838701f2 0xbe1828083026e 0xe1c01781b30ea5) (w 0x18407c81010172 0x11c409b83050106 0x2cc1178692805f 0xbc06f80db0b42)))) (q (q (q (w 0x20c0aa80f8809b 0xbc02685510c7e 0x83413d402f826e 0x4ec01782b908e2) (w 0xbc2358306809b 0x63401a402f809a 0x179445c899c809b 0xa14062867b098e)) (q (w 0x1b0c1b384670d92 0x1861c383830c26 0x18603080950da1 0x904172848905e5) (w 0x129c1d940678892 0x19e03382f480d3 0x112203cc19f0069 0xff401a40b38482))) (q (q (w 0x1dc1f9816681b7 0x37e0738035055a 0x12a042c4090109 0x100c0e9404b886e) (w 0x3e609d899481ef 0x166a0b3c42f079d 0x524119418d8806 0x6ce2148438833f)) (q (w 0xaaa0e7c26f04a9 0xc0c11841d3890e 0x8be051855e841b 0xefc2ec848d0cbd) (w 0xf0c2608035000e 0x15a42c0889906d2 0x1e17583670cf6 0xd2109c2130069))))) (q (q (q (q (w 0x87401a421b8436 0x8c61f88034843b 0xd210fc21f0069 0x18c01a406580ca) (w 0x17602e803480c7 0x128a01ac1970069 0x193c09741978806 0xa44061813b139a)) (q (w 0x1f1432782c08467 0x171c29c823284ab 0x5cc1ed427b88fe 0x1684145801a8557) (w 0x15e4156c5590892 0xab216ec2a3052e 0xb9c4b9857d017a 0x2f603380b30556))) (q (q (w 0x1e242be80b912e1 0xe4c05e857912ee 0x14a416e88af0b42 0xaac173847d0b8e) (w 0xc82059c0670166 0x2cc31740bd8176 0xab623487088167 0x1a42b940b38166)) (q (w 0x153c0118559059a 0xaaa034c44905b6 0xd4448d42ab8482 0x404034847b009e) (w 0x5141c2852305d6 0x168400d85f10106 0x19c22482ab0aa6 0x1dc192832b063e)))) (q (q (q (w 0x15ca034c0e70046 0x15da03bc38f0746 0x14142b942cd8012 0xe04294846f0172) (w 0x148c24080770b8e 0xc942d085f1070a 0x37c173831f0656 0x1682034c44900d2)) (q (w 0x1a4384844906ae 0x2cc0af83da80d3 0x1de03384490482 0xd941e4848f089d) (w 0x16f41e385810122 0x154c034857d0902 0x1a03bc2ad00ee 0x5ec3164091818a))) (q (q (w 0xbf4235857910a2 0x1dc2bb821d095e 0x1124034857d0146 0x15f2059c4670af6) (w 0x15642ad80690192 0x1dc16640b38166 0x1dc059870880ef 0x2ce065800680ef)) (q (w 0xaac23585530af2 0x1a42be80670892 0x19e233857b00ee 0x37e25680db0909) (w 0x1c243b780670e11 0x1a4482857c80cf 0x12920afc52300ce 0xaae0b4817b91ea))))))) (w 0x156423b81950af1 0x15f4033854f05b6 0x2ad80d2 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,69827109085234),(3,56631627538454),(4,991319),(5,1013422626637553797),(7,119860593524869),(8,548888),(10,119860593524871),(12,119860593524883),(13,85771705958532),(14,123624766480033544593907730),(17,12953264180),(18,229255758520372),(19,77379554359460933263442077),(20,72543518913499502723891346),(21,9445818439364976550033),(22,1396185707164639257),(23,100609676443681),(24,32643395485580735895830550),(25,127558718095509),(26,15637717129),(27,1148535560240545856),(28,3800421137435417001991),(29,51513832512100668087372308884167532548),(30,113945944431076972180201525),(32,180324604747784),(34,104465886683271),(35,126458199482470),(36,1387144423049437204),(37,72846304058972241673969799),(38,12282290311),(42,1612345298024652847),(45,1787965339506745350),(46,9731907719),(47,10268778631),(48,8302012231949001080886),(49,9731907717),(50,10268778629),(51,80273342496888),(52,84122438516868),(54,72845344589573134576918664),(55,229255758520373),(56,122106193799066102127845429),(57,1396149973036736519),(59,80273342496821),(60,1044931881714614408),(62,117659958190103),(64,1878101107352944693),(65,86321931657268),(66,208920095055925),(67,127558718095412),(69,1837538474069844034),(70,1697926886090989616),(71,126033542186047456325828627),(72,56631627538457),(74,117659958976566),(77,812120706068952392597357756482),(83,16711385142),(85,90170222338100),(86,1080950232232017972),(88,69827109437487),(89,463926292795285529),(90,4685765755087962161160),(91,1720444884026376243),(94,1787965337627713545),(95,1035927981732978822),(99,16711688345),(100,35737819324441),(103,1788117074863382532),(104,940931155286197499954991570976),(106,1720444884026638383),(108,34156065465173959791583281),(109,16712081641),(111,136905372737752),(114,1720444884228038750),(116,66522131382289),(117,77380624270623806024188077),(123,4132561619849797025836),(124,1441187618577842201),(125,463918594737496114),(129,32040223829836485148057604),(131,115457101791187840623108118),(133,8855504620653464682548),(134,26297162157915840696205332),(135,36574027888451551339388965),(136,1013427576855535702),(137,11437553318590417354774),(139,6936754982421794078865),(140,11437553318590417379350),(142,1396146124410331163),(143,229254952886308),(147,38387859393797552289431618),(149,945870819507385512174356439065),(150,103915459944500),(151,1441221704109490201),(152,86442881931259165788028945),(154,708186935209787489520722264078),(159,519972560421526836289294044955511817093164),(166,16644833367),(167,114861530216529306156105773),(170,10268844169),(171,38387896287281850947977286),(172,391851654850732085),(173,207261968801797),(174,117660697174102),(175,7932757550916840980488),(176,466888511384669673117611231649598252949543),(178,103364361871412),(179,4686022490508392587311),(180,1711434935388610605),(181,1315106069726666756),(182,69825901289537),(183,15369347237),(184,15034146936),(185,15369281588),(186,1031427680371900468),(187,972865490711134343),(188,12953460911),(189,7748194942241286634869824764084240),(193,1144050659156230199),(194,1324114368627269638),(195,824242854582845526),(196,22817562677),(197,15503581351),(198,4132561619851139366956),(199,15906668685),(200,3911101592532161060917),(201,1842008533156143110),(202,4464589483686459007001),(203,7748194942241175927388183661592620),(204,1261021640901402632),(205,96768164659336),(206,1031441972680376372),(207,77380661375801479176364177),(208,127554490237064),(209,117660026077270),(210,127555161325704),(212,131404458352761),(213,1769972931565568044),(214,103372308125947652242915350),(215,572023676820955161),(216,3800421130838347137049),(217,4685981962510329724986),(218,210015244378183),(219,186923755429908),(220,102266259734690),(222,5172628535200708790346518279487608),(223,14020966714974589665325),(224,1842030526073380910),(226,111232981829720293580980269),(227,1261055728781828116),(228,105016045478050),(229,69827109306423),(230,117658012811350),(231,1878060422603907092),(232,16712016101),(233,14094753694018206924847),(234,115465993148859566883962927),(235,1878070870380658733),(240,113945944431076972180258869),(241,5152346103530618623606653851181076),(243,210015244501039),(245,314470926228545305310361141292),(246,74961702855361106359713912),(247,125354526679064),(248,53175367061162214819954162226277007366),(249,5192774756585937829556234781638676),(250,945824577910272770927453806636),(251,292766415063351318),(253,869299743725289634),(255,572004985794428960),(259,14610325736477352624144),(260,15237582629110666403887),(261,1477224662806241285),(262,1860056472005304399),(263,77380661164097658315481140),(264,8892344059559652221088),(265,12953460909),(266,911158025053404622570599612460),(267,12617678900),(268,33854018585813373099032620),(269,12953460881),(270,16174817457),(271,16174686353),(272,633883637795466583818462560413),(277,139653479907382),(278,15369142324),(279,391847256133115929),(280,15638257893),(281,792320013002005624098195431449),(282,93098061459258444876259372),(283,1878063173798953013),(286,7121298999746992775313),(287,12617809972),(288,16175145189),(289,11007066164),(290,103365100077108),(292,124825649622825273462874167),(295,8892344059559316488216),(297,1657386792527716400),(298,53171574265421914771153822686472511510),(299,1657386792662171727),(300,38387859393797552155172930),(301,77380661164105355031191705),(302,130870721258093759498174490),(303,262463238002884740209696759812),(304,519972560421509492735852279392877796507692),(305,115457101710098858074652716),(307,19647332230744382502076436),(310,106115557072948),(314,136903559790678),(315,1918569482702643314692),(316,851275997957562420),(317,38387859362248162755928089),(318,7121294479101243351065),(320,125905692500020),(321,3984951637365066612804),(323,7969714102104837128244),(324,136905372664001),(325,8892344059559316570269),(326,11437445232199360462895),(332,14093884496544566591535),(336,38387896287285699708321854),(339,4169455095903125192750),(340,1148524020670759074),(341,520014597561161866563181221472025144860688),(342,968379482799915140),(344,1148522920622260386),(345,125904350126132),(346,1878063173798993973),(347,572004986129932341),(349,4685896380920317272089),(350,15369470004),(353,314470925933311831188466696224),(356,77378373619194486019907685),(357,1720444884228038718),(360,2213848007115335213078),(361,77379554359468629844836509),(372,1477218063790178311),(375,107605171299158485925003268),(376,16175145191),(383,9445746394416463192209),(387,1116976278525190177),(388,9150553418602596302968),(389,633898146676441623360829702278),(391,136353804320784),(392,2271793298505211346584496205070345),(397,3468379732013882802201),(398,224307486244930),(400,1787965337627672585),(401,14093884496544365289527),(404,136351723749478),(406,1144031965311082583),(407,139654621216855),(408,77380144857964065150337196),(409,2271773491464582780496249394085892),(411,131957301805228),(412,15237402456538739040278),(413,1873559574641500228),(415,210015244394575),(417,33854018585800178959499308),(420,1842030525603495980),(421,69952773377026010453851045877095014422),(423,4685981958111746572348),(427,136905372737689),(431,1261043633482833928),(432,123705863905344),(434,1697916986459455513),(436,463918594938552340),(437,1540282755445891091),(443,8376949636931804880066890956980228),(445,1540282755446259737),(446,544969643463712806),(456,572023680713678910),(466,9408956494009484279928),(468,12281954406),(469,4685950424115912908853),(470,1878056573977665561),(471,2951785314162053398536),(472,1441187619047645216),(478,16644751516),(480,175926222905361),(482,15089945617330784911409),(486,9150409289118788755543),(488,16643981366),(490,940944446607983952301572661292),(492,4685981958109330374681),(495,1261043633348616209),(499,66524144672785),(500,77380144830941916288123055),(502,7969961801733610037300),(503,7969714099905276977204),(506,140202094542902),(507,6247229765881876970824748008259588),(517,1387141674538803220),(518,227056332455986),(524,544965793629282324),(525,69294386229928694400431476942760845374),(526,106110993170499),(533,96725429056282854917668884),(536,13503521126143398363182),(547,1261043631469543441),(548,131951194325124),(549,228706942115905),(553,210015244501051),(560,15385156547615750807578),(561,945901049773382146248086618167),(588,9445818456959444295825),(592,69826572509271),(604,1396185707164516377),(606,1787965337157812228),(607,1720444882952609847),(609,1823994134176776196),(611,3514711),(612,64684246689374855890378777),(614,119687825583426245176467500),(615,572008833413980185),(616,3547445),(619,14646976032994075500562),(620,123155503292437),(625,3514649),(626,3547417),(628,3318043),(629,3514655),(630,3547423),(632,3219749),(633,3252517),(634,85772107948053),(638,3252519),(639,30830043577577798159613956),(640,3350823),(641,124826092151012864009969687),(643,1783483730447679532),(644,1819512527466643500),(645,544968543952085012),(646,7181353014),(648,119687788505281716136804385),(652,3416373),(654,1697926882198462509),(655,3383607),(657,968354193227153462),(658,1711563578248929325),(660,3547447),(661,572004985794428953),(662,74957828512114092743778357),(663,14020912674527034843156),(664,544971292731154468),(668,3547457),(669,4132548098606896791568),(673,140204376522854),(675,3514697),(678,217710416478274),(684,864771401797632064),(688,572016530666463257),(689,1932092070575652884),(690,69827109437534),(691,1261037034399776773),(693,3449175),(697,1143994578694602878),(698,69827109421116),(699,963850593599782998),(702,684627416702812184),(704,3416421),(705,4685765758938131988502),(706,3481957),(707,140204376522806),(708,136905304817776),(709,3383655),(710,391848905400557593),(711,13909417049207180025878),(714,188025011888183),(718,139652339056761),(720,123155101302916),(721,136904633729126),(722,571990141716307993),(726,3481969),(727,14362574969),(731,657604719426961424),(732,544971293066657824),(735,1720444884026351671),(736,80273342496855),(740,51177427936563469212387987540404125700),(743,4501491978483175751712),(747,33551602631927838399643692),(748,195720318345317),(749,4169428086949878964241),(750,4685981958111746375745),(757,1878063173933506628),(758,1720444884832100399),(764,69824827285557),(766,4685950428513959403564),(768,1612349146650828807),(786,1144050659156738168),(790,3210048753788418170905),(793,119990352006072952571478034),(797,544971293200973856),(803,188022327492615),(810,4685981958108659228697),(811,314468810017979600958149599278),(812,1116971880478351369),(814,136353804714048),(816,572023677492101152),(817,8301741982433502363700),(820,9371914347487110922366),(822,38387896201692564689485856),(823,38385793119740276307656724),(826,572023676820955181),(828,544971293200916497),(829,1540287703248683030),(830,314470321581154546459796160556),(834,572004985794371609),(835,1261096410040967188),(849,106115556941876),(850,1878057676240756761),(858,869298643609600157),(864,38387564191824435174891568),(870,77378373722804218773110941),(886,139653278580805),(888,1396163717603188789),(893,4685981958111746515009),(894,83021651435585),(902,6493974569610130817105),(932,210022761750655),(934,69824827367449),(940,210015244501054),(941,210015244501047),(942,188022797295638),(945,28412966809682178847457288),(948,3383639),(950,4685765758937125298184),(952,3416445),(955,14093884496544566927422),(958,1265563178176757782),(961,14094708658023879335961),(962,32040039420953539264233516),(966,3383679),(968,3210048751039504711705),(970,8523538487),(972,1612349146651205702),(975,7969714102104837128325),(980,3416405),(983,210015244632158),(987,1657386792661819409),(989,210015244632126),(992,1720444882952658999),(995,38385793119740276106379296),(997,544965795038658580),(999,1387138925356941332),(1000,16711139414),(1002,3911061060685136248876),(1003,14093884491596093440062),(1015,4685981961960037007408),(1022,3121463),(1024,4685981957011295182908),(1025,1441221704109432857),(1033,1396149973036736550),(1036,125357211033664),(1037,1080989267109191734),(1040,26297162157928486757777430),(1052,66525822763076),(1054,571987392802848793),(1064,3210048751038095368212),(1066,14094852773213029195801),(1067,1396146124410372121),(1069,19647258394216945212899348),(1070,19647332181193240051105812),(1071,1396151622304055321),(1074,1387176309222187028),(1075,1396151622304178214),(1076,1711434936193818669),(1078,215426352397781691466688806934),(1079,4685981960860659859504),(1081,1878038432035807252),(1086,15237506057473788264470),(1087,1477242804882251784),(1088,572023677492043801),(1093,14905446628856040955950),(1096,4685972950910142726188),(1099,572023677492002841),(1100,1603338098971279396),(1111,69827109306430),(1124,72846082459336082153635976),(1127,210015244443713),(1128,572023677492002848),(1129,1396149973036507155),(1132,153933775577107),(1133,544971293200916528),(1138,66528037625957),(1140,1396149973036711961),(1142,1441187618913443865),(1143,25502244924),(1144,1711437684973281340),(1145,108209708004949294739537926),(1146,1720444884831576111),(1147,1441214007528112173),(1150,1842008535035191302),(1153,544953148775776264),(1157,544953148775776276),(1159,1261055728781828104),(1160,1441221704109482016),(1163,175926223003680),(1167,6247244624789531714142148633968646),(1172,19647332235236435579551764),(1177,15237433991081979469849),(1181,16710942774),(1182,227057674731575),(1183,1711434935858372661),(1186,180326685523976),(1188,1080990362929848399),(1189,9150292209824074612856),(1193,972865490711117959),(1204,1603340847884836900),(1205,69827109437502),(1206,262466864817246087142086918161),(1207,12617964804669589348377),(1211,1396149973036736537),(1216,572023680713678903),(1218,1387141674270367764),(1227,136901412503606),(1230,16711139382),(1236,195719848542244),(1238,4686022490505305563183),(1240,544953148775759880),(1244,8302007697010741919892),(1245,67103352950413652806238343),(1247,1153027619291398207),(1250,13909417055807471452239),(1254,1441221704109391897),(1257,11437373172956055117849),(1258,1540300897388216345),(1260,32040297616812779986280454),(1264,3911061060685606133806),(1265,4021741525127057809414),(1266,544971292596895776),(1269,279806488290705078612448911406),(1271,208915732987964),(1278,9408911458013143376062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab425981530771 0x57c02c85b706c6 0x57e22480690afa 0xe8c2b981cb0a45) (w 0x19e033815f0726 0x6c2db86a30055 0x1a42be84490272 0x1124259806700ee)) (q (w 0x8a40f282608037 0x15620afc24d04a2 0x1a42be801b0276 0x15da00dc5a100ce) (w 0x57a00dc01b0b82 0x121c148832302d2 0x87c0a488c880cf 0x1d1c233873880d3))) (q (q (w 0x188406386de82bf 0xe840f6425188ce 0x181432c887e83db 0x95e211825684c3) (w 0x11c40fc82c30ea5 0x11602680450336 0x442156c5750e39 0x12ac2588625065a)) (q (w 0xb36135891e8587 0x13c40d5826b0469 0x78614b81e0846b 0x8e216dc15501fd) (w 0x23a2113c099044e 0x16ec294878d016e 0x2de23e82a30b8e 0x14a43b8878d00cd)))) (q (q (q (w 0x19e2e385bd0b76 0x21a11cc21f00d9 0x1a16ec1d102e6 0xb7438f82e581ae) (w 0x11ac36284670e42 0x1b6c23586c502b2 0x119c39082fd018e 0x69405f81a082b3)) (q (w 0x6860f0847e817f 0x102a0acc1590299 0x2ac00d41a584d6 0xd602f8065006a) (w 0x24a442d829313d5 0xb440518397044a 0xb4613780c50636 0xa5614a842f0f75))) (q (q (w 0x1e643d780550f09 0x121c1df8891092e 0xb762c085d880ab 0x8820a9c153041d) (w 0x3c00d420f8296 0xc2a007c019002a 0xbc421b818b0096 0x1da00ac21d041e)) (q (w 0x1c3a00cc05f00ca 0xf1418e404b82b2 0x56623b86c480ef 0x1e61e183ff00f1) (w 0x7604e836f0039 0x9520c5c0830485 0x91c000828f0186 0x5ac27985988443))))) (q (q (q (q (w 0xb9e032801a84ab 0x219c147818103e1 0x24237870e8303 0xbce23b863483e3) (w 0x254024809d0301 0x1c64023823708e2 0x14e429484d108de 0x9bc24185c70b7a)) (q (w 0x11bc32e42378012 0x8de23c823705eb 0x14e4110c13b0441 0x15c12f43058b8e) (w 0x16e44d8890b0402 0x141a185c13b0c76 0xa4c100825f0c66 0x18ec2dc89170142))) (q (q (w 0x14e409d88d90616 0x1dc447785c709ca 0x23ca050c4830b7a 0x123c10a420185c6) (w 0x186c37580a0842b 0x1c644728711033a 0x99415e40a18012 0x11c47287110142)) (q (w 0x8dc004846f0e32 0xf52050c47905ea 0x19e4103423784aa 0xafc03981bb00b6) (w 0x171c294853904de 0xa34147853108fe 0x9bc21d82230a16 0x171c29480090dd6)))) (q (q (q (w 0x11c404a41bb88fe 0x11bc02381bb040f 0x1ce411040a18142 0x16bc0b1818a8377) (w 0x67438882eb1132 0x2423f85bd0b02 0x186c11082068317 0x11fc2e385390316)) (q (w 0x28423780470e2a 0x11e417a40a18012 0xa144bb40a18142 0x81e0a1879e8317) (w 0x7c412ac0090221 0x189a050c46f0142 0x94c3ea41f18442 0xa1e0a2828684a7))) (q (q (w 0x6ee2e385390375 0x5c00680130035 0x4e10d823c801b 0x52c16b817905a5) (w 0x6941398102802f 0x1872081c50b0f96 0x1640cc41798096 0xcd408541998be6)) (q (w 0x5cc1eb83db0066 0xc1423f410b8462 0xafe23680a0847b 0x110c22081f90e19) (w 0x4b6096817483f3 0x5d635e80230c25 0xc4207bc0f70921 0x18c22442d380b2)))))) (q (q (q (q (q (w 0x222c2e4405d80ba 0x30405d80570986 0x14e4215890b1362 0x18e24185c709a2) (w 0x26412f82d31205 0x1dc403180d1013e 0x16f40ef853909a2 0x11fc4f2863b0b8e)) (q (w 0x1b92031c13b04de 0x41204fc74303e2 0xafc32640898112 0x224406a87d48177) (w 0x416112826681ab 0x12f2044c0890265 0xbb411b4133819a 0x37e1c180de83bf))) (q (q (w 0x8ec0e183ad0319 0x4bc1cd85350a32 0x1c1c21d81e30ac2 0x9bc24986290146) (w 0x1e343dd418d88d2 0x4bc08285330366 0x1d3c18382970ac2 0x28c383826f031a)) (q (w 0x161a082c4690c52 0x4143a986290192 0x4f4336410588d2 0x55411c412f8c0a) (w 0x1d4c2438297025e 0x5141c983a303da 0xe6c4f1412f84de 0x160c2e7866d007e)))) (q (q (q (w 0x1b44111866f0f8e 0x121c14b813d08ee 0x129c1b187530c0a 0x9bc09783b7076a) (w 0x4140a283850e0e 0xb6a01fc4690e52 0x2c1848145070a 0x11a4082872903da)) (q (w 0xb1449e85328017 0x4f410184770da2 0x1d4c14b800b0c0a 0x1d3c39483930746) (w 0x12d2005c469007e 0xedc01f82b90926 0x1ca41c281450016 0x1d4a005c469020a))) (q (q (w 0x192c234800b08de 0x1084150400b88d2 0x69413987d4807f 0x24c08d4105930a) (w 0x9fc0a381168127 0x179c14c8104822f 0xe6c29085290a32 0x121c267802d0546)) (q (w 0x46e23b86d0820b 0x1d3c3a980a3020a 0x41631487470e0e 0x412097c2ed0415) (w 0x10a40f5410588de 0x636006828a828f 0x63436881391079 0x18a432584990c0a))))) (q (q (q (q (w 0x2c37381710966 0x1b420d9c753020a 0xe4c325818d099e 0x41431487530366) (w 0x11bc0b8800b0dce 0x1b3410981fa820b 0x11a40824171801a 0x6ce0328308820b)) (q (w 0x40407e80dd0031 0xc240bb4101820a 0x40432580af1296 0x4143948151070a) (w 0x2e234800b0dce 0x6e2057c00d0551 0x3413c4101801a 0x5de00686b4820b))) (q (q (w 0x9a0dcc00d0561 0x340fd4027801a 0x72600681c883c7 0x5a00ac00d0029) (w 0x341074017801a 0x7b6006825a83d7 0xf42006c00d02a5 0x86c0cd4153848e)) (q (w 0x3f4054801883e3 0x34c09940a981fe 0x52c0b8801681a7 0x4ce005818281ff) (w 0x1d4c00583cd0e35 0x4ce09986d10e9e 0x3942f0856b13a9 0xe540ab41718732)))) (q (q (q (w 0x5c20abc4870606 0x1df4076417186ce 0x19641c980c50272 0x52c0cf83b70c0a) (w 0xd9c394864b0956 0x1b9c38d838d0146 0x3b609986290016 0x1d3c076830705a1)) (q (w 0x2c38d87470e0e 0xfa40f540ed8c52 0xbf43c841338966 0x60e314800b0e36) (w 0xd8c1c682ff0379 0x52c0c181390c0a 0x18a415b87530c96 0x1b9c39480ed0966))) (q (q (w 0x60e005871b05fa 0x60c368818d0c95 0x3b437387290e7e 0x69c0f481348307) (w 0x33c273859f0862 0x179c2b3836b093a 0x14a426d84eb098e 0xb417c89330a4e)) (q (w 0x121c06282b70546 0x11d436840cf8732 0xf742368753019e 0x18a4005871b0306) (w 0x161a067c0ed0876 0x243c26d851f0de2 0x9bc31481ff0ea6 0x4d6005871b019e))))))) (q (q (q (q (q (q (w 0x5240c1c38d0775 0x129c09a865906c6 0x192c18381ff0ea6 0x18a4076800b0e36) (w 0xe4c067826f0e52 0x8ec0e181de826b 0x1dc40e78873075a 0x150a0cfc26f0a32)) (q (w 0x7fc3b1875305fa 0x2c38d8307018a 0x4d4067826f0c52 0x2c295871a826b) (w 0x33e31480cf04de 0x52403683a50305 0x33c3a984a70c96 0x13c32c8363043e))) (q (q (w 0x18a40058729026a 0x84c05740cf81da 0xb0c0f6801701db 0x1b9c005864b0c4a) (w 0x44a067c0cf0e52 0x14b209ac8f10ffa 0x33c005871b0e8e 0x18aa067c1530da2)) (q (w 0x1b4a0c1c6e9018e 0x73430d41a78942 0x1e3412482ca837b 0x31c31341c38842) (w 0x11940c141cf8dca 0x16c412b87d483bf 0x123c135827302fe 0x32c31688210ac6)))) (q (q (q (w 0x7a617e83670446 0x190c3228639014e 0x13d4063860908ce 0x33c005863d018e) (w 0x119c07d864283d7 0x18f405386370446 0x19240f580cf0016 0x3ee2588016814f)) (q (w 0x1c820f5c00b0e1d 0x7a436241ed88ce 0x1bbc39180a308d6 0x5e40f580cf03da) (w 0x11ac30941eb8016 0x7ee09d82d083db 0x9a0f5c1eb0e4d 0x2be05782af0426))) (q (q (w 0x3fc36186550fa1 0x1c4c30d86d90962 0x33c233800b039a 0x1b22101c1eb014e) (w 0x3ec07f8285045e 0x119c12886df0962 0x15a404081e88417 0xd9c123896f0002)) (q (w 0x2672040c0a305fa 0x7ac105808102e2 0x20610180cf014e 0x77a07fc4b101fd) (w 0x31c30981e98f2a 0x31c0f486bc818f 0x204067820308d6 0x11941ec871c8103))))) (q (q (q (q (w 0x33c233871304de 0x2c0e6861b0102 0x32436581fa818f 0x204067846b0002) (w 0x1bf42d141cd818e 0x18841c381450152 0x31c0e6816d08ce 0x33c05381eb0102)) (q (w 0x736137819082db 0x73420685cd0109 0x7361b382b90446 0x267205cc0b9000d) (w 0x33c04080c7039a 0x17e4367408182da 0x3ea063c6e501fe 0x1d44057c4b1015e))) (q (q (w 0x1c6434286e5018e 0x29c04080cf0016 0x33c040858903d6 0x1d0c38183aa814f) (w 0x1c640538589039e 0x206067800b0102 0x10ec01b85a50e39 0xb62053c00b0102)) (q (w 0x1b0c05382650992 0x87425780370e3a 0x20421d800b0db2 0x3fc31e4037819e) (w 0x1b64144838b006e 0x33c040800b01ce 0x12643a48454806f 0xf7c2fd8363043e)))) (q (q (q (w 0x67c31e84dd0bbe 0x36c051843b090e 0x2c01b870f095a 0xda053c081019e) (w 0x29c38e83f50192 0x3ec31a40378016 0x39c144838b00c2 0x20406785f90016)) (q (w 0x186067846b006e 0x18d2053c0a303e5 0x31405386d3015e 0x8741c5806108d6) (w 0x204073800b0512 0xfda030c037019e 0x146c176811d011e 0xda442885690a4e))) (q (q (w 0xbf433d8563000e 0x88c01c80cb0146 0x1b5401b86bd06ce 0x18406784670dbe) (w 0x1b6a01cc0cf08d6 0x33c01c84ad095e 0x1f408640398102 0x28c1b3800b05fa)) (q (w 0xe4233858d0d92 0xe409d80cf006e 0x21b201bc0cf08d6 0xe64151859502c2) (w 0x184c24380d70446 0xd9c232846b0306 0x6f4233862105fa 0x33c005817906ae)))))) (q (q (q (q (q (w 0x64201cc081006e 0x2040bc83570c46 0x6f401c826f019e 0xd5c0f6800b006e) (w 0x33c005803702f2 0xde0d7800b8102 0x171c272812b0721 0x2c23d85bb0f1a)) (q (w 0x3bc05e85068073 0x134427281a501ea 0x171c2f680a300c3 0x121c43485bb0f1a) (w 0x2c23d85bd0ee2 0x11ec2de87a90312 0xec115407d8016 0x28c03780f500ae))) (q (q (w 0x1394294807d0e82 0x1ea40c485c709a2 0x1f6005847b0b7a 0x143c102808d0fa9) (w 0x28c03781a5046a 0x121c43485c709a2 0x2c23d85bd0ee2 0x16ec3c681390bda)) (q (w 0x121c03e87a90312 0x4ec005847b0b7a 0x30c2b3407d80fa 0x1bc23a86d30076) (w 0x1394294807d0e82 0x1ea40c485c709a2 0xee005847b0b7a 0x114c14e812104b9)))) (q (q (q (w 0x1e342e3826b044a 0x1d2a03ec4870b76 0xec040c50d005a 0x2c23d85c70a52) (w 0x106423b86d28077 0xe438e80a30016 0x13c03c8102811b 0x3c40b1829f02fa)) (q (w 0x1f3c4bb88570ace 0x14a423c82230186 0x11ec2e384d109ca 0x56a03cc00b07ba) (w 0x94c1b2816b042a 0x6ac279850f040a 0x6942e185ad0a0e 0x16f403785c709a2))) (q (q (w 0x45a047c00b08f6 0x103c0fc805d0126 0x78c035816f03b2 0x76c21281770026) (w 0x2194434405d8436 0x1cdc02e808f04e6 0x86c03c86d300de 0x4e437486070c9a)) (q (w 0x28c04681370276 0x171c26880390e16 0x170c2d685bd0ee2 0x20401d800b08f6) (w 0x2c23d85c70a52 0xe415f800a8073 0xee004800a8073 0x14e404f40398072))))) (q (q (q (q (w 0x1b3a02ec47f0b8e 0x14a439e802d08ea 0xafc3a8847f0b8e 0x22ba016c0390016) (w 0x1b92037c123024a 0x1bc078407980c6 0xa940cb406f81ea 0x20624380f713de)) (q (w 0x4c046c28504c5 0x1924352808104ca 0x14bc03780590c06 0x13442728703034a) (w 0x1e342de87710b8e 0xafc3a8847b0b76 0x1c0c03c80a30016 0x2c01680390e86))) (q (q (w 0xb623a86128027 0x276201cc2bf0c55 0x1cc1cd80cd059a 0xa8c3ad824d06fa) (w 0x1e3443482230412 0x14a42688771005a 0x11ec2e385bd0b76 0x4415f862b090e)) (q (w 0x188431186270016 0x78431540798026 0x20623d8011057e 0x1104221835300ed) (w 0xb2c43485fc811f 0x188c00880e5090e 0x16ec3c685bd0ee2 0x2c15f862b08f6)))) (q (q (q (w 0x4e03c80130c4e 0x1b4a03cc2bf0e55 0xafc3a04093857e 0x29e2b38376813f) (w 0x1c3a057c0370d89 0x1b62057c0af08ee 0x31e00580bd8222 0x12cc22a81a90265)) (q (w 0x3241b181988193 0x139410e80a30c6a 0xbc4005847f0b8e 0x33c0f086bc819f) (w 0x4c00080370d92 0x33e057800b08fe 0x33c0578477018d 0x11fc2e385391006))) (q (q (w 0xe6405340af8016 0x171c27285bb018a 0x1d62053c00b08fe 0x29a067c96b0432) (w 0x16ec3b489d505c2 0x10ec057800b08fe 0xafc37440a78026 0x11c423b871c815f)) (q (w 0x36e0c582d481af 0x1cac259814b04fa 0x11fc2e385290c9a 0x2bc10e80d70126) (w 0x29c009800b057e 0x1c2c3a5806281af 0x2c21d8063857e 0x35e053801301ae)))))))) (q (q (q (q (q (q (q (w 0x52c36989bf13a5 0x87439584b3031a 0x171c29486e90c9a 0x29c15f800b08fe) (w 0x29e005801301ae 0x34404c82930665 0x14c48b82c1058e 0x4ec0e38567088e)) (q (w 0x29c13780c5121e 0x139429c80130876 0x16f43b885c709a2 0x26600580d708fe) (w 0x1724132808d059d 0x14bc0d285bb0f1a 0x14c26885bd0ee2 0x171c272806f00ae))) (q (q (w 0x2c2046c00b08f6 0x4dc03040a7885e 0x171c268852f011a 0x29c23d85bd0ee2) (w 0x802030c21d0016 0x14c27e806105be 0x14bc053806f0a0e 0x171c26884e5034a)) (q (w 0x16ec2c585bd0ee2 0xdc286800b08f6 0xde04c80130146 0xc84113805502d5) (w 0x1bc283805709e6 0x13940d2852f014e 0x16f43b885c709a2 0x11ec2dd878d0b16)))) (q (q (q (w 0x28c36a86e10016 0x36a01bc099006e 0x1a1c132872b0966 0x13442728529130a) (w 0x2bc10e847b0b8e 0x1932029c00b057e 0x14c049872b031a 0x28c00582bf015e)) (q (w 0x2a01bc013006e 0x1d2a029c0371102 0x14c0314057857e 0x2c009843b006e) (w 0xa1406740378076 0x1824104814b05aa 0x187425981a5090e 0x142c132821d0876))) (q (q (w 0x1e342e384d10c26 0xafc315847d0b76 0xdc30d861508ee 0x2a029c00b0026) (w 0x184c02980618cea 0x186c15f862b08ee 0x782029c00b006e 0x20402940638022)) (q (w 0x7ba029c0370016 0x1441428319002a 0x4c259803700e6 0x130c0388812802b) (w 0xd8c2f4801509fe 0x27405280c906a2 0x121c10484f509b2 0x14c17886230022))))) (q (q (q (q (w 0x14a42dd8613043a 0x11f42e285470b8e 0x185423b82bf0c56 0x4c01b86210c36) (w 0xafc31581a10016 0x17e401b80110016 0x5601b8621005a 0xb601b846d0c41)) (q (w 0xdc01680150c55 0xa1433e896a802b 0x1824132814b05aa 0x188c00881a5130a) (w 0xafc3158487135a 0x11f42e384d1006e 0xb600984b30016 0x16c300842d0639))) (q (q (w 0x188c00885070692 0xafc3158487135a 0x11f42dd858b006e 0x4a412640518016) (w 0xa6c25f826b08c2 0x18ac30e802d00a2 0xdc30a821d057e 0x171c29482230026)) (q (w 0x11f42dd878d0b7a 0x1872016c00b002a 0x18543098013049e 0x26a2016c02d006e) (w 0x4fc1df82eb021e 0xa54243893f03ea 0x16ec2c087710f1a 0x10ec016847d0b7a)))) (q (q (q (w 0x5431180110026 0xdc00582bf0c56 0x18423b86128027 0x2c30d82bf0c56) (w 0x2c0048013006e 0x5615f87368027 0x6a016c2bf0ea1 0x3740708019040e)) (q (w 0xafc38e40198152 0x4c0738062806f 0x2c04f800b08fa 0x6d419f883880a3) (w 0x61c032879e80a7 0x1c7202dc0130152 0x11f4063803d08da 0x2c38984750d86))) (q (q (w 0xf600980e70022 0x64009406388e6 0x1b7c0a886430033 0xf41c2806300a2) (w 0x11cc390403d8026 0xf6009803d0096 0x62028c00b0012 0xafc2ce40198286)) (q (w 0x4c0a1805a80c7 0x1461ee805080b7 0x1f541d885030231 0x16ec21685390a52) (w 0x11fc33a896b0b8e 0x121c4d682230022 0x9bc005801301ce 0x1c7438987150522)))))) (q (q (q (q (q (w 0xec00580510142 0x1c405e804a80e3 0x12e005803b0026 0x22c03e81bf0691) (w 0x39c00882970cc2 0x9bc00584870026 0x16f43b885c70a72 0x14e40e9871500e3)) (q (w 0x11fc2dd878d0b8e 0xec050871d04de 0xc5203ec00b00a2 0x74180853b00fe) (w 0x14bc18e88fd06de 0x3940fa842d01a2 0x1e342a3807d0aca 0x171429c84d10ee2))) (q (q (w 0x11fc2e385bd0b76 0x1c5400980e70022 0x28438e84870e26 0x7601d800b00a2) (w 0x11e41c4805b0c79 0x2f436c804b0d86 0x76005803b003a 0x2c14b8071115d)) (q (w 0x11f42dd878d052a 0x741b9803d0016 0x247c13587d48077 0x934039839b019a) (w 0x39c00882a30396 0x171c26885290026 0x88c2de8771010a 0x2c4d6847d0a3a)))) (q (q (q (w 0xf401d86bd090e 0x16f43b8808506e6 0xee005801d08fa 0xad429280d30a21) (w 0x60412683b111b6 0x4c0738011051e 0x16f43b885810a72 0x14a4111828d04de)) (q (w 0x134402480a5013a 0x2bc005847d0b8e 0xdcc01e803b0126 0x4a01dc00b003a) (w 0x2ec00cc01d0032 0x247c13582628093 0x1cc1cd8405019a 0xa8c0e5896b049a))) (q (q (w 0x134400980e70022 0x14a411185bb0f1a 0x2c030847d0b8e 0xf600e8373007a) (w 0xf403c83850091 0xec005801d0026 0xe1400c86348017 0x4c01d800b0d8a)) (q (w 0x2e00e8477003a 0x186a009c421016d 0x3200cc00b033a 0x13c0f8400d8956) (w 0x136c29f80f304c2 0x1d4c1c989fc803b 0x70c0d68285083e 0x743b4833910fa))))) (q (q (q (q (w 0x1cfc17e81b102fa 0x3200ec0cb06e6 0x19405f400d8016 0x8c36c403b8036) (w 0x88201ec00b0c36 0xfbc00d40498e96 0x2c041814112a6 0x14dc209834a8097)) (q (w 0x30c14788ed0062 0x146005823e8063 0x85a02dc00b0485 0x2c13640618016) (w 0x1ce005824480e3 0x135a03ec00b0209 0x2c140407f8016 0x21600583ec8103))) (q (q (w 0x9da046c00b0565 0x2c04340998016 0x2760058662810f 0x20a04fc00b05dd) (w 0x2c35140838016 0x28e00580ac8143 0x5ca012c00b0049 0x2c01140a58016)) (q (w 0x29e00581648047 0x2aa017c00b005d 0x2c01a40a98016 0x2ae00582bc806b) (w 0xa1a056c00b0459 0x2c08540af8016 0x2fe00581748163 0x21a005c00b0259)))) (q (q (q (w 0x4c2063c241014a 0x22c27480750112 0x4f40e085090faa 0x1d613882690782) (w 0xc740e0813f0ae9 0x6fc23e85bb0f1a 0x14e43b8842f1292 0x171c2de88af12d6)) (q (w 0xb423e84870522 0x41e184690e9e 0x8c372874307ba 0x21e0e88086805b) (w 0xb400c4089814a 0x189c044874f0012 0x2c439e402d818e 0x652016c02d018e))) (q (q (w 0x101411940c98002 0x11fc2e3896b0a72 0x2242066c2910002 0x163c29c8771037e) (w 0x121c14885c70b7a 0x12e40bf834a819f 0x34614880c30276 0x17206bc17f0fa9)) (q (w 0xb415c80c701ce 0xb4234874e805b 0x284028402d818e 0x1b94052864900bb) (w 0x1d3a016c0c7005a 0xb438c80090112 0x31c367402d818e 0x2604390402d805a))))))) (q (q (q (q (q (q (w 0x36e016843b0162 0x36e06d80890e51 0xe04070808d0035 0xe4c22b83e505ee) (w 0x1e3421087d7092e 0xa441c840dd8b16 0x994041807281c3 0x1dc43c684630c86)) (q (w 0x171c2de85bb0a72 0x29401680e108fa 0x16ec15180dc81e3 0x2a407886df08f6) (w 0x29406d8023070a 0x260431040f1805a 0x1812078c02d01e2 0x169c3db864b0096))) (q (q (w 0x1cfc148842101ba 0xe1423480a90dce 0x3c431480a50046 0x2c406d8469005a) (w 0xb2025c02d0876 0x120a009c04b0026 0x376009804b0376 0x37436f805d0c85)) (q (w 0x342009c0a50026 0x14e429485ad038a 0x1ddc2f385e10bc6 0x10843a380010522) (w 0x53a06ec02d090e 0x192a078c7d5054e 0x1cfc06e86e700ba 0x12c23480a50026)))) (q (q (q (w 0x4e016843b0162 0x62025c4690c51 0x2438a80bd04f6 0x17600980db0002) (w 0x17400984930c49 0x17613a871a8027 0x4e05280870025 0x1c6a043c0790e51)) (q (w 0xd401d4037806e 0x20c0a280af12a6 0xe1405480b10176 0x294016843b0c56) (w 0xd600982bf0e3a 0x171c01a85390091 0x4c04382bf08fe 0x29413e80508077))) (q (q (w 0xd401d86e90176 0xd60098087057e 0x51405781b301f9 0xee32583850106) (w 0x12638d80870c52 0x23a06dc013006a 0xd2c21185ab091e 0x5fc018827101ae)) (q (w 0x30c0fb828f10be 0xc8426640318276 0x23641af88f701f2 0x149c28f84e30a66) (w 0x4ec14781f70062 0x1d1c018c73f0186 0x36c016800108da 0x23e01a80130ea6))))) (q (q (q (q (w 0x52c00b80ed05b1 0x1b9c00bc4ab0142 0xd43a98087011e 0xd601a864b0026) (w 0xef4052808300b5 0xc202dc03506e6 0xc631487470002 0xf6c19a800b066d)) (q (w 0xc411883d70066 0x294016843b077a 0xd4004805b06e6 0x3409c830e8017) (w 0x2c32e80b1003a 0x1ca43a9805b0c52 0x10ec01a83730012 0x22400980a5005a))) (q (q (w 0xa741cd80f08017 0x121c16580e50bda 0x2c3b886cb0002 0x2c4364802d0842) (w 0x16b42dd878d0b7a 0xb421d847b0b86 0x11a436880930016 0x11940d3400d8016)) (q (w 0x119c36486c3005a 0x2c00680950da2 0x234054801a8017 0x11dc005400d814a) (w 0x6600480188027 0x1c64004846b0e9d 0x760058013018e 0x6402383d900c5)))) (q (q (q (w 0x74055826508ea 0x66a00cc0130016 0x17c02680450392 0x2ac13280a5001a) (w 0x11d439f802f003a 0x4c00c871b0016 0x1cfc0b8801c801b 0x4c38d800b08ea)) (q (w 0x3600c800d0c52 0x20405181b90089 0x2ac13280ad014a 0x1cfc017801d0876) (w 0x4c38d800b08ea 0xef400c800d0ea6 0x36005846b0026 0x53436c815d0e35))) (q (q (w 0x192a00cc013001a 0x6432e82550142 0x11ac009800d0156 0x1fc001400b8016) (w 0x20c0304003800a 0x1d40bd400584ca 0x14e4468863b122e 0x16ec3c685c709da)) (q (w 0x33a006c48708fe 0x49408980670452 0x121c0e58169001a 0x1dc42e385290522) (w 0x1c7c009c47f0b7a 0x1b14000800b0e46 0x7601285bc8033 0x6423f800b0e3e)))))) (q (q (q (q (q (w 0x1c3c23b86db0e52 0x16f40eb87d48033 0xe6c474822908be 0x30c08381e50f06) (w 0x12e415185bb0f1a 0xb623f85c70a52 0x187439186ef0e3e 0x56400c800b0046)) (q (w 0xb7200cc7290e1e 0x1f0433685df091e 0xa0a018c291090e 0x123c3ea82fb067a) (w 0xbac1df826904e2 0x105428f80d08067 0xb042e785330a6e 0x59c14880310066))) (q (q (w 0x1c3a018c13b090e 0x5e200cc01908d2 0x62019c373018a 0xcc00340358012) (w 0xd439484670e42 0x66005871f0032 0x2bc042895305cd 0xe1432081450106)) (q (w 0x1c4430f800b0032 0x1bcc0ca40338016 0xd600580330e5e 0x17fc320827d0055) (w 0xd436e84b307ce 0x2c01980190e66 0xce06f87348057 0x1c4439980190056)))) (q (q (q (w 0x6fc006402b8016 0x121c39786f3052e 0x171c29c85bd0ee2 0xac23f86c7005e) (w 0x634320400d8016 0x1b1c399800d0dba 0xcc00580190056 0x2c39980190e22)) (q (w 0x32015c009001b 0x11ac363400d8f2a 0x2c0158735001a 0x26ec04282e6801b) (w 0xe140418145015e 0x4e009800c8057 0xa44019c96b080a 0xac17940358022))) (q (q (w 0x6414b88af0726 0x1c540094035806a 0x22bc47a85d6808b 0x1e3414b88d112d6) (w 0x171c29c89110b76 0x11f42de877102d2 0x1c54023c00d090e 0xd40228095005e)) (q (w 0x4400940358022 0x11a009c0350c46 0x440098613005e 0x62009c0350c46) (w 0xee23480358076 0x18a2022c0831371 0x6f401d862701be 0x18da009c0190026))))) (q (q (q (q (w 0xa8c45783930056 0x4c01e80190046 0x38c02286368077 0x8c1c2803b0d7a) (w 0xee009803d0032 0x34c4a2801f1351 0x8a4125824d07c6 0xefc0eb80550a9a)) (q (w 0xa8c457839b12d6 0x16f42c085c70a52 0x151c2dd878d0b16 0x3aa00fc47d0b8a) (w 0x7c310404d80e2 0x25ac20f833105e2 0x13415186230022 0x642598247043a))) (q (q (w 0x189c006800b0926 0x7e01d80130c2a 0x185400f824f017d 0x4c00c803b0c4e) (w 0x8c23486e6803f 0xf400f803b8096 0x401940138026 0x141a00fc291048e)) (q (w 0x245c02388f50006 0x171c29c813b112e 0x1dc40b485bb0f1a 0x34243847d0b7a) (w 0xe009801f0a1a 0x405b84050059 0x4c006801f848e 0x26c1df809e805b)))) (q (q (q (w 0x64c0374033825e 0x14ec07480590182 0x153418e84f30066 0x143440c803380a6) (w 0x1e342c085c709ca 0x4c2e285470b76 0x1b54006847d0b7a 0xe005802d0006)) (q (w 0x52c0508211004d 0xca013c21d0966 0x1394016850d05d6 0x16ec3c685810b8e) (w 0x16f400985c50a8e 0xc20e800d08fa 0x4018800c8007 0x25b2016c013048e))) (q (q (w 0x1db405a835503ba 0x43028659075e 0xc1c0fb8747048e 0xc617580c301ce) (w 0x136c138878d02f5 0x121c42e80ef1252 0x3c08481148067 0x10dc21a807d0202)) (q (w 0x1b40c7806b08a2 0x87c1b182f100d2 0xaaa007c00b0292 0x137426d87710f1a) (w 0x121c006835f016a 0x13c007403d8186 0x1ec0198097007a 0x64016873f0062))))))))) (q (q (q (q (q (q (w 0x7dc148800d0e8e 0xc06180e7060e 0x3e001864b0026 0x64009c0270c95) (w 0x37c001800f0dce 0x37c001811b0032 0x1c54016400f8032 0xb6001800f00ba)) (q (w 0x1b0c01680270db1 0x1c6c235800f0032 0x3c31e800f0006 0x1d3c2348718801f) (w 0x24001c00f0006 0x264010811e801f 0x6dc3ae81ff0c8e 0x1ea42b5832f005e))) (q (q (w 0xe6446785df0bc2 0x8c373800d0926 0x3c00183670c52 0x863ca8002801f) (w 0x1e341cc845301a9 0xb6001847f0b76 0x2152018c2e113a9 0x75c0164033880a)) (q (w 0xc42de83bf041a 0x16ec3b4878d0066 0xb6001800d08fe 0xdec22981e70685) (w 0xc6001839910aa 0x2754018845d03ad 0x1e343b485bd005a 0x34001847f0b76)))) (q (q (q (w 0x1d34007402d801e 0x4c373400f8006 0x3e00c802d001e 0x3431082e50c25) (w 0x11ac1ab84670006 0x24ea009c00f0032 0x340628021000e 0x1e001800f0026)) (q (w 0x3e37380230c51 0x1c00180090e9d 0x7fc00286488027 0x84367802f0006) (w 0x1d340014005800e 0x1600380050c4e 0x1cf40028091039d 0xc003801308ce))) (q (q (w 0x11cc3214003801a 0x22bc1c980190056 0xd4148800301c2 0x10a421389e0800b) (w 0x10444b582ad000f 0x143888715037a 0x124c00180110522 0x1c2ba40058016)) (q (w 0x1b4440d800d824e 0x44001843b0a1a 0x104400640138016 0x1430f86230c52) (w 0x2c00880030026 0xab40038126800b 0x124c38881bd0822 0x91c28680110006))))) (q (q (q (q (w 0x1423b800b000a 0x1e0058640800b 0xfc2ef830d0bd5 0x6f2006c5dd0596) (w 0x14008c47908d2 0x1782009c221000b 0x33400240218696 0x271421489e08057)) (q (w 0xb623e81270aea 0xc21d850d1036 0xac00584870002 0x7f401087ba8057) (w 0x30c48b89cd028e 0xa4400188f70276 0x106c29a40218e8e 0xc20884870a66))) (q (q (w 0x1d1c36882910042 0x14000802b0e6a 0x1623484770016 0x171c29c87150025) (w 0x4e002871b08fa 0x4c233800d0e25 0x1c4400184870822 0x1b0c0058291000a)) (q (w 0x1bac016400d800a 0xc20884870e2a 0x68c00580050e22 0x962002c00d000a) (w 0xc21086dd0dc2 0x2dc363400d8016 0x8c00184210c3e 0x2c0028001001a)))) (q (q (q (w 0x9940b18050801b 0x3420888f112d2 0x11f42de85810ee2 0xa4039400d8006) (w 0xe141b08083010a 0xc21d80190c2a 0x15d4132801f0c6e 0x1436e86bd0822)) (q (w 0x102009c00b0006 0xc840c2806f0086 0x22c469854d0a02 0x12e43c185ed0736) (w 0x139429484870546 0x151c2dd878d0b8e 0x1cbc001847f0b8a 0x1b1c00580230c3e))) (q (q (w 0x2c009800d0002 0xc00e847c801b 0x1401d400d801a 0x2c23487348027) (w 0x17542df80f0803b 0x161419d85a90bbe 0x59c2ec82eb004a 0x7420884870842)) (q (w 0x7e23487470006 0x234c0c2832105d1 0x75427e82a30972 0x16a42ef833b0a9a) (w 0xbac01285210a82 0x11a43a386d1003e 0x104400084870026 0x11dc001800d003a)))))) (q (q (q (q (q (w 0x1405e8018801b 0x52c31e4013801a 0xc38884b10592 0x1b64009871b00ba) (w 0x2c0068019000a 0x2002006c009000b 0x1bec001401384ca 0x1e54002401d800a)) (q (w 0x8600686d1003f 0x19400d8013014d 0x20c0a280af12a6 0x140018019070e) (w 0x8400f86c70c26 0x7432140138016 0x84009800708ce 0xc0b8872c800f))) (q (q (w 0x4e005800508ce 0x195c03b84290fdd 0x57c148800304d2 0xaec1ca800d003a) (w 0x8a403b401b800a 0xe5400d86c1026a 0x4c00e815f0576 0xc00680050196)) (q (w 0x6e0b886c88027 0x400280030026 0x60108467000e 0x1e00284a10005) (w 0x119c00f801b017d 0x400280030042 0xc0b886428003 0x3640074013800a)))) (q (q (q (w 0xe640b8834f10de 0x55c20887070e8e 0xc0068735000a 0x400683290016) (w 0xc250872c801b 0x2c0068467000a 0x3c012844a801f 0x942007c003000a)) (q (w 0xc00680050942 0x3fc0094003801e 0x3c00180070dbe 0x3423380010032) (w 0x400580148003 0xe2001c00b0e6a 0x19433440058002 0xe1405d80af008a))) (q (q (w 0x1e415f8037000f 0x40248001000a 0x402b80930192 0x1d4c237871a801b) (w 0x24006c001001a 0x341728002801f 0xda001c00f0da2 0xc004800108ee)) (q (w 0x340a98002801b 0x43a5823c8007 0x140038078801b 0x1b4c00680010e3a) (w 0x1615f80090002 0x143a980030a85 0x41d440058002 0x1caa001c0050006))))) (q (q (q (w 0x4315800306ae 0x1e0088002800b 0x1934000809d0e55 0x1d0405c80010c56) (w 0x1c39b800308ce 0x176a003c0010016 0x1c0aa86070dda 0x1cdc31580050ea2)) (q (w 0x400184670e82 0x1600184650016 0x400584650e6d 0x11a4059871c800f) (w 0x119400084670e82 0x1e0008997000e 0xc23580050006 0x1ba4013864c8007))) (q (q (w 0x1d42002c0010006 0x11fc2de8005004a 0x43a987370e56 0xafc39440058016) (w 0x5c3254009800a 0xafc00186e70012 0xc0ef4005800a 0x1a000c001000a)) (w 0x800508d6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h15 h20 h28 h36 h42 h44 h46 h52 h58 h59 h62 h64 h79 h92 h106 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722819 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1197,Z2700,Z3913⟩,⟨Z401,Z1543,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4012⟩,⟨(R Z617 u92 92),(R u36 Z1775 36),Z3506,Z4094⟩,⟨Z956,(R Z2218 u105 105),Z3776,Z956⟩⟩,⟨⟨(R u1 Z43 1),Z1228,Z2811,Z3933⟩,⟨(R u42 Z474 42),Z1571,Z3295,(R Z4033 u20 20)⟩,⟨(R u15 Z728 15),(R u101 Z1891 101),Z3574,(R Z4134 u48 48)⟩,⟨(R Z1039 u92 92),Z2413,Z3823,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2880 u52 52) u64 64),(R Z3953 u14 14)⟩,⟨(R u15 Z517 15),(R (R Z1629 u28 28) u64 64),Z3323,Z4052⟩,⟨Z814,(R u37 Z1969 37),Z3653,Z4153⟩,⟨(R u21 Z1081 21),Z2511,Z3861,(R u21 Z1081 21)⟩⟩,⟨⟨Z178,(R u85 Z1481 85),(R u57 Z2928 57),Z3990⟩,⟨Z547,(R u37 (R u1 Z1677 1) 37),Z3436,Z4073⟩,⟨(R u85 (R u65 Z868 65) 85),Z2053,Z3712,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1133 21),Z2607,Z3883,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1213,(R u37 (R u21 Z2720 21) 37),(R Z3918 u14 14)⟩,⟨(R u1 Z417 1),(R u15 Z1556 15),(R u62 (R u57 Z3112 57) 62),(R Z4018 u20 20)⟩,⟨Z654,Z1791,Z3524,Z4098⟩,⟨Z968,(R (R Z2270 u100 100) u106 106),Z3783,Z968⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1248 57),Z2815,Z3937⟩,⟨Z486,Z1583,Z3299,Z4037⟩,⟨(R u15 Z737 15),(R u101 Z1896 101),Z3579,(R Z4138 u48 48)⟩,⟨(R u21 Z1057 21),Z2468,Z3827,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1358,Z2900,(R Z3957 u14 14)⟩,⟨Z521,Z1634,Z3331,Z4058⟩,⟨Z818,(R u37 Z1974 37),Z3661,Z4157⟩,⟨(R u85 Z1104 85),Z2560,Z3866,(R u85 Z1104 85)⟩⟩,⟨⟨Z284,(R u62 Z1504 62),(R u123 (R u121 Z3028 121) 123),(R Z3999 u48 48)⟩,⟨Z566,Z1712,Z3447,Z4078⟩,⟨(R Z904 u20 20),(R u57 (R u42 Z2074 42) 57),Z3718,(R Z904 u20 20)⟩,⟨(R u21 Z1145 21),(R (R Z2618 u52 52) u59 59),Z3895,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1217,(R u62 Z2764 62),Z3923⟩,⟨(R u65 Z434 65),Z1560,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4024 u20 20)⟩,⟨Z714,(R u36 Z1825 36),Z3547,Z4125⟩,⟨Z988,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3789,Z988⟩⟩,⟨⟨(R u65 Z69 65),Z1296,Z2829,(R (R Z3943 u14 14) u20 20)⟩,⟨Z497,Z1592,Z3309,Z4043⟩,⟨(R u15 Z748 15),(R u101 Z1934 101),Z3613,Z4143⟩,⟨(R u85 Z1062 85),Z2481,Z3831,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z148 36),(R (R Z1366 u28 28) u59 59),Z2908,(R Z3982 u20 20)⟩,⟨Z528,(R Z1654 u92 92),Z3339,Z4062⟩,⟨Z822,Z2011,Z3670,Z4164⟩,⟨(R u85 Z1108 85),(R Z2566 u58 58),Z3875,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u62 Z1515 62),(R u123 (R u121 Z3038 121) 123),Z4003⟩,⟨(R (R Z589 u28 28) u44 44),(R u42 Z1732 42),Z3489,(R Z4086 u48 48)⟩,⟨Z923,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3724,Z923⟩,⟨(R u85 Z1159 85),Z2677,Z3901,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1223,Z2792,Z3927⟩,⟨Z462,(R u15 Z1565 15),(R (R Z3234 u59 59) u64 64),(R Z4028 u20 20)⟩,⟨(R Z722 u110 110),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3564,Z4129⟩,⟨Z1034,(R u15 Z2401 15),Z3813,Z1034⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1312 u28 28) u58 58),Z2841,(R Z3947 u14 14)⟩,⟨Z512,Z1606,Z3318,Z4047⟩,⟨(R u15 Z782 15),(R u101 Z1941 101),Z3619,Z4148⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2485 u110 110),Z3854,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1449 21),(R u57 Z2924 57),Z3986⟩,⟨Z532,(R Z1658 u92 92),Z3412,Z4069⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2035 u38 38) u48 48),Z3694,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1128,(R Z2590 u113 113),Z3879,Z1128⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1532,Z3052,Z4008⟩,⟨(R Z612 u92 92),(R u36 Z1770 36),Z3498,Z4090⟩,⟨Z932,(R (R Z2194 u44 44) u59 59),Z3769,Z932⟩,⟨Z1182,Z2686,Z3905,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1202,(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨Z404,(R Z1551 u126 126),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4015⟩,⟨Z618,Z1782,Z3517,Z4095⟩,⟨(R Z957 u20 20),Z2255,Z3778,(R Z957 u20 20)⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1239 57),Z2812,Z3934⟩,⟨(R u42 Z475 42),(R u15 Z1572 15),Z3296,Z4034⟩,⟨(R u15 Z730 15),(R u101 Z1892 101),Z3575,(R Z4135 u48 48)⟩,⟨(R Z1040 u92 92),Z2414,Z3824,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2881 u52 52) u64 64),(R Z3954 u14 14)⟩,⟨(R u15 Z518 15),(R Z1630 u64 64),Z3325,Z4055⟩,⟨Z815,(R u37 Z1970 37),Z3654,Z4154⟩,⟨(R u21 Z1083 21),Z2541,Z3862,(R u21 Z1083 21)⟩⟩,⟨⟨Z179,(R u85 Z1487 85),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3991⟩,⟨Z548,(R u37 (R u1 Z1678 1) 37),Z3437,Z4074⟩,⟨Z883,Z2057,Z3713,Z883⟩,⟨(R u21 Z1140 21),Z2613,Z3884,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1214,(R u101 (R u85 Z2736 85) 101),Z3920⟩,⟨(R u1 Z420 1),Z1557,(R u57 Z3118 57),(R Z4019 u20 20)⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1813 u100 100),Z3525,Z4101⟩,⟨Z969,(R (R Z2271 u100 100) u106 106),Z3784,Z969⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1251 57),Z2816,Z3939⟩,⟨Z488,Z1584,Z3300,Z4040⟩,⟨(R u15 Z743 15),(R u101 Z1898 101),Z3589,(R Z4140 u48 48)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2469,Z3828,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1363 u28 28) u59 59),Z2903,(R Z3958 u14 14)⟩,⟨Z522,Z1640,Z3333,Z4059⟩,⟨Z819,Z1983,Z3663,Z4160⟩,⟨(R u85 Z1105 85),(R (R Z2562 u52 52) u58 58),Z3868,(R u85 Z1105 85)⟩⟩,⟨⟨Z287,(R u62 Z1507 62),(R u123 (R u121 Z3029 121) 123),(R Z4000 u48 48)⟩,⟨Z570,(R u42 (R u36 Z1726 36) 42),Z3465,Z4083⟩,⟨(R Z906 u20 20),(R u57 Z2080 57),Z3719,(R Z906 u20 20)⟩,⟨(R u85 Z1156 85),(R (R Z2619 u52 52) u59 59),(R Z3896 u14 14),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1219,(R u62 Z2768 62),Z3924⟩,⟨(R u65 Z437 65),(R u15 Z1561 15),Z3211,(R (R Z4025 u20 20) u48 48)⟩,⟨(R Z719 u110 110),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3557,Z4126⟩,⟨Z1027,Z2382,Z3791,Z1027⟩⟩,⟨⟨(R u65 Z70 65),Z1305,Z2832,(R Z3944 u14 14)⟩,⟨Z499,Z1597,Z3310,Z4044⟩,⟨(R u15 Z749 15),(R u101 Z1935 101),Z3614,Z4144⟩,⟨(R u85 Z1064 85),(R Z2482 u110 110),Z3833,(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1367 u59 59),Z2909,Z3983⟩,⟨(R u15 Z529 15),(R Z1655 u92 92),Z3341,Z4064⟩,⟨Z823,(R u36 Z2017 36),Z3680,Z4166⟩,⟨(R u85 Z1110 85),(R (R Z2567 u52 52) u58 58),Z3876,(R u85 Z1110 85)⟩⟩,⟨⟨Z300,(R u62 Z1518 62),(R u123 (R u121 Z3039 121) 123),Z4004⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1760 u100 100) u106 106),Z3491,Z4087⟩,⟨Z924,Z2170,Z3756,Z924⟩,⟨(R u85 Z1166 85),Z2680,Z3902,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1225,(R Z2803 u126 126),Z3930⟩,⟨(R u42 Z463 42),Z1566,(R (R Z3236 u59 59) u64 64),(R Z4029 u20 20)⟩,⟨(R Z723 u110 110),(R u37 Z1878 37),Z3569,Z4130⟩,⟨(R Z1036 u92 92),(R u15 Z2402 15),Z3816,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1314 u28 28) u58 58),Z2859,(R Z3948 u14 14)⟩,⟨(R u15 Z513 15),Z1608,Z3319,Z4049⟩,⟨(R u15 Z783 15),(R u37 Z1959 37),Z3620,Z4149⟩,⟨(R u21 Z1077 21),Z2486,Z3858,(R u21 Z1077 21)⟩⟩,⟨⟨Z172,(R u21 Z1456 21),(R u57 Z2925 57),Z3987⟩,⟨Z541,Z1659,Z3432,(R Z4070 u48 48)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2045,Z3707,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1129,(R (R Z2591 u113 113) u122 122),Z3880,Z1129⟩⟩,⟨⟨Z353,Z1537,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4009⟩,⟨Z613,(R u36 Z1771 36),Z3500,Z4091⟩,⟨Z934,(R (R Z2195 u44 44) u59 59),Z3773,Z934⟩,⟨Z1190,Z2688,Z3908,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1203 u20 20),(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨Z405,Z1553,(R (R Z3104 u92 92) u122 122),Z4016⟩,⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z1783,Z3519,Z4096⟩,⟨(R Z959 u20 20),Z2256,Z3780,(R Z959 u20 20)⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1242 57),Z2813,Z3935⟩,⟨(R u42 Z479 42),(R u15 Z1573 15),Z3297,Z4035⟩,⟨(R u15 Z731 15),(R u101 Z1894 101),Z3577,(R Z4136 u48 48)⟩,⟨(R Z1041 u92 92),Z2416,Z3825,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1339 u89 89) u122 122),(R (R Z2884 u52 52) u64 64),(R Z3955 u14 14)⟩,⟨(R u15 Z519 15),(R (R Z1631 u28 28) u64 64),Z3327,(R Z4056 u48 48)⟩,⟨Z816,(R u37 Z1971 37),Z3656,Z4155⟩,⟨(R u21 Z1085 21),Z2548,Z3863,(R u21 Z1085 21)⟩⟩,⟨⟨Z181,Z1500,(R u123 (R u121 Z3026 121) 123),Z3997⟩,⟨(R Z564 u79 79),(R u101 (R u65 Z1692 65) 101),Z3439,Z4075⟩,⟨Z901,(R Z2060 u100 100),Z3715,Z901⟩,⟨(R u21 Z1142 21),(R (R Z2615 u52 52) u59 59),Z3885,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1215,(R u101 (R u85 Z2742 85) 101),Z3921⟩,⟨(R u1 Z421 1),Z1558,(R u62 (R u46 Z3166 46) 62),(R Z4020 u20 20)⟩,⟨(R (R Z668 u69 69) u79 79),(R u36 Z1819 36),Z3545,Z4102⟩,⟨Z970,(R (R Z2273 u100 100) u106 106),Z3786,Z970⟩⟩,⟨⟨(R u65 Z67 65),Z1256,Z2823,(R Z3941 u14 14)⟩,⟨Z491,Z1586,Z3307,(R Z4041 u48 48)⟩,⟨(R u15 Z745 15),(R u101 Z1901 101),Z3591,Z4141⟩,⟨(R u85 Z1060 85),Z2478,Z3829,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1364 u28 28) u59 59),Z2906,(R Z3960 u14 14)⟩,⟨(R u15 Z524 15),Z1641,Z3335,Z4060⟩,⟨Z820,(R u101 Z1985 101),Z3665,Z4161⟩,⟨(R u85 Z1106 85),(R (R Z2563 u52 52) u58 58),Z3873,(R u85 Z1106 85)⟩⟩,⟨⟨Z288,Z1511,(R u123 (R u121 Z3036 121) 123),Z4001⟩,⟨(R Z587 u44 44),(R u42 (R u36 Z1727 36) 42),Z3467,Z4084⟩,⟨Z920,(R u46 (R u42 Z2124 42) 46),Z3721,Z920⟩,⟨(R u85 Z1157 85),(R Z2643 u113 113),Z3899,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,(R u62 Z2771 62),Z3925⟩,⟨(R u65 Z443 65),Z1562,(R (R Z3232 u59 59) u64 64),(R Z4026 u20 20)⟩,⟨(R Z720 u110 110),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3559,Z4127⟩,⟨Z1028,Z2399,Z3792,Z1028⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1310 u28 28) u58 58),Z2838,(R Z3945 u14 14)⟩,⟨Z502,(R Z1600 u79 79),(R Z3312 u126 126),Z4045⟩,⟨(R u15 Z750 15),(R u101 Z1937 101),Z3615,Z4145⟩,⟨(R u85 Z1068 85),(R Z2483 u110 110),Z3835,(R u85 Z1068 85)⟩⟩,⟨⟨Z152,(R (R Z1388 u89 89) u92 92),Z2910,Z3984⟩,⟨(R u15 Z530 15),Z1656,Z3384,Z4065⟩,⟨Z830,(R u36 Z2018 36),Z3689,Z830⟩,⟨(R u85 Z1111 85),(R (R Z2588 u113 113) u122 122),Z3877,(R u85 Z1111 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1527,(R u123 (R u121 Z3040 121) 123),Z4006⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1762 u100 100) u106 106),Z3495,Z4088⟩,⟨Z927,(R (R Z2191 u44 44) u59 59),Z3763,Z927⟩,⟨(R u85 Z1170 85),Z2682,Z3903,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1226,(R Z2804 u126 126),(R Z3931 u48 48)⟩,⟨(R u42 Z469 42),(R u15 Z1569 15),(R Z3237 u59 59),(R Z4030 u20 20)⟩,⟨(R u15 Z725 15),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3570,Z4132⟩,⟨(R Z1037 u92 92),Z2409,Z3820,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1335 u89 89) u92 92),Z2862,(R Z3951 u14 14)⟩,⟨Z515,(R Z1627 u28 28),Z3321,Z4050⟩,⟨(R u15 Z785 15),(R u37 Z1960 37),Z3644,Z4150⟩,⟨(R u21 Z1078 21),(R Z2487 u110 110),Z3859,(R u21 Z1078 21)⟩⟩,⟨⟨Z173,Z1470,(R u57 Z2926 57),Z3988⟩,⟨Z542,(R u37 (R u1 Z1666 1) 37),Z3433,Z4071⟩,⟨(R u21 (R u1 Z849 1) 21),Z2051,Z3708,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),Z2594,Z3881,(R u21 Z1130 21)⟩⟩,⟨⟨Z359,Z1538,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4010⟩,⟨(R Z614 u92 92),(R u36 Z1773 36),Z3501,Z4092⟩,⟨Z936,(R Z2196 u59 59),Z3774,Z936⟩,⟨Z1191,Z2691,(R Z3909 u48 48),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1205 u20 20),(R u37 (R u21 Z2719 21) 37),Z3917⟩,⟨(R u1 Z408 1),Z1554,(R u62 (R u57 Z3106 57) 62),(R Z4017 u20 20)⟩,⟨Z651,Z1785,Z3521,Z4097⟩,⟨Z967,Z2268,Z3782,Z967⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1245 57),Z2814,Z3936⟩,⟨(R Z480 u14 14),Z1580,Z3298,Z4036⟩,⟨(R u15 Z734 15),(R u101 Z1895 101),Z3578,(R Z4137 u48 48)⟩,⟨(R u21 Z1050 21),(R Z2434 u79 79),Z3826,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1341,(R (R Z2885 u52 52) u64 64),(R Z3956 u14 14)⟩,⟨Z520,(R (R Z1632 u28 28) u64 64),Z3328,Z4057⟩,⟨Z817,(R u37 Z1972 37),Z3658,Z4156⟩,⟨(R u85 Z1103 85),Z2551,Z3864,(R u85 Z1103 85)⟩⟩,⟨⟨Z184,Z1501,(R u123 (R u121 Z3027 121) 123),Z3998⟩,⟨Z565,(R u101 (R u65 Z1698 65) 101),Z3445,Z4076⟩,⟨Z903,(R u57 (R u42 Z2067 42) 57),Z3716,Z903⟩,⟨(R u21 Z1144 21),(R (R Z2616 u52 52) u59 59),Z3886,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1216,Z2753,(R Z3922 u20 20)⟩,⟨Z429,(R u15 Z1559 15),(R u62 (R u46 Z3178 46) 62),(R Z4021 u20 20)⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1822 36),Z3546,(R Z4124 u48 48)⟩,⟨Z981,(R u101 Z2317 101),Z3787,Z981⟩⟩,⟨⟨(R u65 Z68 65),Z1288,Z2824,(R Z3942 u14 14)⟩,⟨Z496,Z1588,Z3308,Z4042⟩,⟨(R u15 Z747 15),(R u101 (R Z1904 u69 69) 101),Z3596,Z4142⟩,⟨(R u85 Z1061 85),Z2480,Z3830,(R u85 Z1061 85)⟩⟩,⟨⟨Z141,(R (R Z1365 u28 28) u59 59),Z2907,(R Z3981 u20 20)⟩,⟨(R u15 Z525 15),(R Z1653 u92 92),Z3337,Z4061⟩,⟨Z821,(R u101 Z1986 101),Z3668,Z4162⟩,⟨(R u85 Z1107 85),(R (R Z2565 u52 52) u58 58),Z3874,(R u85 Z1107 85)⟩⟩,⟨⟨Z291,(R u62 Z1513 62),(R u123 (R u121 Z3037 121) 123),Z4002⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1728 36),Z3488,(R Z4085 u48 48)⟩,⟨Z922,(R u46 (R u42 Z2135 42) 46),Z3722,Z922⟩,⟨(R u85 Z1158 85),Z2674,(R Z3900 u20 20),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1222,(R Z2776 u38 38),Z3926⟩,⟨Z459,(R u15 Z1563 15),(R (R Z3233 u59 59) u64 64),(R Z4027 u20 20)⟩,⟨(R Z721 u110 110),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3563,Z4128⟩,⟨Z1031,(R u15 Z2400 15),Z3810,Z1031⟩⟩,⟨⟨Z88,(R (R Z1311 u28 28) u58 58),Z2839,(R Z3946 u14 14)⟩,⟨(R Z510 u106 106),(R Z1605 u79 79),Z3317,Z4046⟩,⟨Z777,(R u101 Z1938 101),Z3616,Z4147⟩,⟨(R u85 Z1073 85),(R Z2484 u110 110),Z3841,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1447,(R u57 Z2923 57),Z3985⟩,⟨(R u15 Z531 15),(R Z1657 u92 92),Z3403,Z4066⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2030 36),Z3690,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1112 85),(R (R Z2589 u113 113) u122 122),Z3878,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1529,(R u123 (R u121 Z3041 121) 123),Z4007⟩,⟨Z600,Z1765,Z3496,Z4089⟩,⟨Z929,(R (R Z2193 u44 44) u59 59),Z3765,Z929⟩,⟨Z1180,Z2684,Z3904,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1227,Z2806,Z3932⟩,⟨Z473,(R u15 Z1570 15),(R Z3261 u125 125),(R Z4031 u20 20)⟩,⟨(R u15 Z727 15),(R u101 Z1890 101),Z3572,(R Z4133 u48 48)⟩,⟨Z1038,Z2411,Z3821,Z1038⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2863,(R (R Z3952 u14 14) u48 48)⟩,⟨Z516,(R (R Z1628 u28 28) u64 64),Z3322,Z4051⟩,⟨Z794,(R u37 Z1961 37),Z3652,Z4151⟩,⟨(R u21 Z1080 21),(R u57 Z2490 57),Z3860,(R u21 Z1080 21)⟩⟩,⟨⟨Z175,(R u85 Z1475 85),(R u57 Z2927 57),Z3989⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),Z3434,Z4072⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,Z3710,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1131 21),Z2606,Z3882,(R u21 Z1131 21)⟩⟩,⟨⟨Z371,Z1540,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4011⟩,⟨(R Z616 u92 92),(R u36 Z1774 36),Z3505,Z4093⟩,⟨Z954,(R u123 Z2202 123),Z3775,Z954⟩,⟨Z1196,(R Z2694 u100 100),Z3910,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
