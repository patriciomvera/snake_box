import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 55531042021381) (lf 140203907735727) (lf 141838207991812)) (node (lf 4093861909) (lf 62128917192783) (lf 136905708437720) (lf 4093861909)) (node (lf 15906349229) (lf 4501428942933745877018) (lf 3293509) (lf 15906349229)) (node (lf 1107989974220161174) (lf 6913040483) (lf 131956428636256) (lf 1107989974220161174))) (node (node (lf 4765048839) (lf 15503843527) (lf 141303419363505) (lf 4765048839)) (node (lf 1315079681447600132) (lf 5839167571) (lf 2089087) (lf 1315079681447600132)) (node (lf 62126769446959) (lf 761941) (lf 3178861) (lf 62126769446959)) (node (lf 4362575925) (lf 9003074083391570215076) (lf 4362575925) (lf 4362575925))) (node (node (lf 12013707411) (lf 118760544960648) (lf 2007251) (lf 12013707411)) (node (lf 1324114368627269638) (lf 121510330671253) (lf 141304358904001) (lf 1324114368627269638)) (node (lf 8855301943827497320592) (lf 12913288357382577635406) (lf 1835104) (lf 8855301943827497320592)) (node (lf 69823350956079) (lf 62129454243941) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 116558232961156) (lf 15906513101) (lf 16443547829) (lf 116558232961156)) (node (lf 11812503688) (lf 9076798001593970114710) (lf 3227927) (lf 11812503688)) (node (lf 29140413874196) (lf 17114587343) (lf 126456722931776) (lf 29140413874196)) (node (lf 140200551833775) (lf 131957301805228) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 9798992004) (lf 15369609413) (lf 1144046262788341966) (lf 9798992004)) (node (lf 14966595735) (lf 12396716465226540220432) (lf 1040507) (lf 14966595735)) (node (lf 7449485359) (lf 9224371956933029675162) (lf 3293511) (lf 7449485359)) (node (lf 4228358203) (lf 1876069) (lf 131956697071716) (lf 4228358203))) (node (node (lf 11208417415) (lf 15503777927) (lf 1153054011731837104) (lf 11208417415)) (node (lf 15369347237) (lf 14698586323) (lf 69826371108926) (lf 15369347237)) (node (lf 11216124826914795126800) (lf 123160135155916) (lf 3342703) (lf 11216124826914795126800)) (node (lf 499765) (lf 61029808365639) (lf 499765) (lf 499765))) (node (node (lf 7748434236364146507923) (lf 181425459019852) (lf 2023635) (lf 7748434236364146507923)) (node (lf 12282290311) (lf 9002984002601856041108) (lf 141303956119745) (lf 12282290311)) (node (lf 3691405331) (lf 123710025162959) (lf 2031736) (lf 3691405331)) (node (lf 12953575611) (lf 1621357445551800420) (lf 12953575611) (lf 12953575611))) (node (node (lf 1252030384766599174) (lf 6376005711) (lf 16712130775) (lf 1252030384766599174)) (node (lf 1532079) (lf 15101272279) (lf 3309863) (lf 1532079)) (node (lf 1098981675319574676) (lf 53332622934048) (lf 125358553464916) (lf 1098981675319574676)) (node (lf 35738289143856) (lf 62129856897103) (lf 35738289143856) (lf 35738289143856)))) (node (node (node (lf 10000343173) (lf 125908377182341) (lf 1974385) (lf 10000343173)) (node (lf 6510092321) (lf 132506252353743) (lf 8523833403) (lf 6510092321)) (node (lf 11879702695) (lf 6241869909) (lf 3293515) (lf 11879702695)) (node (lf 16845873339) (lf 486445941139456068) (lf 139653412798566) (lf 16845873339))) (node (node (lf 1122437) (lf 14564253893) (lf 1007715) (lf 1122437)) (node (lf 125906229502117) (lf 1744981) (lf 9445881521099733975230) (lf 125906229502117)) (node (lf 132504104607919) (lf 69825498701915) (lf 1179664) (lf 132504104607919)) (node (lf 105565801365684) (lf 468430992672604198) (lf 105565801365684) (lf 105565801365684))) (node (node (lf 46732801122323) (lf 5436448837) (lf 2056371) (lf 46732801122323)) (node (lf 127005875298439) (lf 51682885648454) (lf 1157561459784024256) (lf 127005875298439)) (node (lf 12148170899) (lf 15101321423) (lf 117659958689846) (lf 12148170899)) (node (lf 140200686117047) (lf 7584194637) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 12282159239) (lf 7449862223) (lf 17114783927) (lf 12282159239)) (node (lf 4094009381) (lf 136904298930389) (lf 3326251) (lf 4094009381)) (node (lf 1499191) (lf 141302345474257) (lf 123159664394326) (lf 1499191)) (node (lf 141300197728433) (lf 69826438291535) (lf 141300197728433) (lf 141300197728433)))) (node (node (node (lf 13221666949) (lf 56630687883271) (lf 508967238281003056) (lf 13221666949)) (node (lf 15101075617) (lf 132506252353741) (lf 8188166236) (lf 15101075617)) (node (lf 16040452263) (lf 6510321749) (lf 3211615) (lf 16040452263)) (node (lf 4362575931) (lf 1099008066820260036) (lf 4362575931) (lf 4362575931))) (node (node (lf 3422724115) (lf 14564335753) (lf 67076786634802) (lf 3422724115)) (node (lf 1368103) (lf 46734747664404) (lf 141304358969585) (lf 1368103)) (node (lf 132504104607917) (lf 69825364451415) (lf 1490998) (lf 132504104607917)) (node (lf 35738356244535) (lf 1108016365720846502) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 46732801122309) (lf 7315497029) (lf 16712114405) (lf 46732801122309)) (node (lf 96768164659336) (lf 8191327264458147414166) (lf 3252619) (lf 96768164659336)) (node (lf 1482805) (lf 17114587355) (lf 139650191573046) (lf 1482805)) (node (lf 12819325111) (lf 13429734148748914294828) (lf 12819325111) (lf 12819325111))) (node (node (lf 963870385950048390) (lf 14966972615) (lf 2039929) (lf 963870385950048390)) (node (lf 12685025453) (lf 1794139) (lf 3309887) (lf 12685025453)) (node (lf 34088551759894) (lf 9445746397716005126304) (lf 136353804124246) (lf 34088551759894)) (node (lf 1153027620231053472) (lf 140203907735783) (lf 1153027620231053472) (lf 1153027620231053472))))) (node (node (node (node (lf 1106053) (lf 1459212463857246212) (lf 140203773452495) (lf 1106053)) (node (lf 4093911061) (lf 53331750412305) (lf 140754200477912) (lf 4093911061)) (node (lf 1433647) (lf 14967087323) (lf 3342661) (lf 1433647)) (node (lf 1107986125593821334) (lf 194620404039779) (lf 136354475212896) (lf 1107986125593821334))) (node (node (lf 10134560903) (lf 13893165191) (lf 141303419347121) (lf 10134560903)) (node (lf 1315106069726666756) (lf 6107603027) (lf 69827176546398) (lf 1315106069726666756)) (node (lf 35737416605713) (lf 761933) (lf 3309933) (lf 35737416605713)) (node (lf 4362575917) (lf 1099008066820014244) (lf 4362575917) (lf 4362575917))) (node (node (lf 14161191059) (lf 118761216065672) (lf 2007219) (lf 14161191059)) (node (lf 12282355879) (lf 9003002018649834406084) (lf 141304358772929) (lf 12282355879)) (node (lf 3691421747) (lf 123710025195735) (lf 1867876) (lf 3691421747)) (node (lf 69823216705591) (lf 66527500755045) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1237015) (lf 15906480325) (lf 16443416757) (lf 1237015)) (node (lf 163831125229612) (lf 123709622509781) (lf 3178789) (lf 163831125229612)) (node (lf 32988905898004) (lf 1843297) (lf 136352327729216) (lf 32988905898004)) (node (lf 17114325175) (lf 130307430383788) (lf 17114325175) (lf 17114325175)))) (node (node (node (lf 2483200005) (lf 15369674949) (lf 1080995317645164718) (lf 2483200005)) (node (lf 1318945) (lf 15101206735) (lf 1007707) (lf 1318945)) (node (lf 4228243495) (lf 1810525) (lf 3162443) (lf 4228243495)) (node (lf 4228341811) (lf 59930162520133) (lf 136354743648356) (lf 4228341811))) (node (node (lf 13355901063) (lf 127008023109831) (lf 1085498367919390896) (lf 13355901063)) (node (lf 12148056197) (lf 14295916691) (lf 141304358887615) (lf 12148056197)) (node (lf 12953460911) (lf 121510666338508) (lf 3252619) (lf 12953460911)) (node (lf 499757) (lf 61029808136231) (lf 499757) (lf 499757))) (node (node (lf 1220629) (lf 1695949) (lf 2023603) (lf 1220629)) (node (lf 15503646887) (lf 9003002017000365523092) (lf 141303419248833) (lf 15503646887)) (node (lf 11289668611578937106450) (lf 140202833862871) (lf 2080894) (lf 11289668611578937106450)) (node (lf 140200686117051) (lf 1941613) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 12282159251) (lf 7449747535) (lf 16712130743) (lf 12282159251)) (node (lf 12483674284) (lf 136904298930391) (lf 3162411) (lf 12483674284)) (node (lf 1098977826827436180) (lf 53332622835744) (lf 126458065109076) (lf 1098977826827436180)) (node (lf 35738289143840) (lf 62129856897071) (lf 35738289143840) (lf 35738289143840)))) (node (node (node (lf 11074084997) (lf 1026937276964839556) (lf 62129856946257) (lf 11074084997)) (node (lf 53330676293649) (lf 15101206733) (lf 17114816731) (lf 53330676293649)) (node (lf 12819243183) (lf 761947) (lf 3342667) (lf 12819243183)) (node (lf 16845889723) (lf 486445941139456036) (lf 136355548954736) (lf 16845889723))) (node (node (lf 1187977) (lf 13356277897) (lf 1007699) (lf 1187977)) (node (lf 125905692565637) (lf 51132995510293) (lf 9445881521099197104318) (lf 125905692565637)) (node (lf 132503030849681) (lf 53332690001999) (lf 116557896908816) (lf 132503030849681)) (node (lf 105565801365676) (lf 127008828350631) (lf 105565801365676) (lf 105565801365676))) (node (node (lf 3556941829) (lf 6241787981) (lf 1859795) (lf 3556941829)) (node (lf 1035927981531652230) (lf 51682885648406) (lf 3162371) (lf 1035927981531652230)) (node (lf 12550856883) (lf 17114603743) (lf 123157516910646) (lf 12550856883)) (node (lf 12953575599) (lf 7584194605) (lf 12953575599) (lf 12953575599))) (node (node (lf 14429642887) (lf 14027448519) (lf 16577781975) (lf 14429642887)) (node (lf 7315234853) (lf 16711885013) (lf 3326257) (lf 7315234853)) (node (lf 34088551858214) (lf 9445746397716005191888) (lf 125358687682646) (lf 34088551858214)) (node (lf 869299194305052832) (lf 69826438291503) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 13221798021) (lf 1468220762757849094) (lf 141303419363565) (lf 13221798021)) (node (lf 1351717) (lf 16175079633) (lf 8188166204) (lf 1351717)) (node (lf 16040583343) (lf 6510321741) (lf 3318163) (lf 16040583343)) (node (lf 4094124085) (lf 1099008066820260004) (lf 4094124085) (lf 4094124085))) (node (node (lf 3422740499) (lf 118761216065732) (lf 2023669) (lf 3422740499)) (node (lf 56628540203047) (lf 50583239688212) (lf 141304358969569) (lf 56628540203047)) (node (lf 132503030833297) (lf 69825364418639) (lf 1572928) (lf 132503030833297)) (node (lf 69823350956091) (lf 1071983720075411622) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 117110136283283) (lf 7315628109) (lf 16712114389) (lf 117110136283283)) (node (lf 11812520100) (lf 9076798002144061571222) (lf 3293443) (lf 11812520100)) (node (lf 33538661720085) (lf 140202699579599) (lf 116561118134336) (lf 33538661720085)) (node (lf 140200551866551) (lf 132507057823949) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 12550627475) (lf 16040714439) (lf 1153058410315284696) (lf 12550627475)) (node (lf 15906250925) (lf 6376104027) (lf 3350935) (lf 15906250925)) (node (lf 105015642742935) (lf 9445746397715736690848) (lf 139652339056726) (lf 105015642742935)) (node (lf 1153027620096835744) (lf 132507192058063) (lf 1153027620096835744) (lf 1153027620096835744))))) (node (node (node (node (lf 1204357) (lf 1459221259950268420) (lf 140203773452463) (lf 1204357)) (node (lf 6241394709) (lf 62128917192781) (lf 140754200461528) (lf 6241394709)) (node (lf 3288719399) (lf 14832853147) (lf 3211591) (lf 3288719399)) (node (lf 1107989974220062870) (lf 15504023779) (lf 139653010145376) (lf 1107989974220062870))) (node (node (lf 11208302727) (lf 15503909063) (lf 132507057660081) (lf 11208302727)) (node (lf 12148121765) (lf 6107619411) (lf 69827176546366) (lf 12148121765)) (node (lf 62126769446957) (lf 123709890978005) (lf 3342701) (lf 62126769446957)) (node (lf 532541) (lf 1892455) (lf 532541) (lf 532541))) (node (node (lf 10403111059) (lf 118761216049288) (lf 2056439) (lf 10403111059)) (node (lf 11745419399) (lf 8117540287063797563540) (lf 141303956250849) (lf 11745419399)) (node (lf 3959857203) (lf 140202833862875) (lf 1884262) (lf 3959857203)) (node (lf 69823216672815) (lf 66528037642343) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 47832446984211) (lf 15906611405) (lf 17114800375) (lf 47832446984211)) (node (lf 1433773) (lf 14564384981) (lf 3227941) (lf 1433773)) (node (lf 846776247694688404) (lf 53332689952801) (lf 117661971955796) (lf 846776247694688404)) (node (lf 17114325167) (lf 1957999) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 4630683653) (lf 14295801989) (lf 1144046262788145326) (lf 4630683653)) (node (lf 4362346513) (lf 16174948559) (lf 1007675) (lf 4362346513)) (node (lf 7449468967) (lf 53332555817045) (lf 3195211) (lf 7449468967)) (node (lf 4501284810151336230938) (lf 59930430971973) (lf 131956831289446) (lf 4501284810151336230938))) (node (node (lf 13356032135) (lf 127008023044231) (lf 1153054011731607728) (lf 13356032135)) (node (lf 15369412773) (lf 14698602707) (lf 9445881521099734106334) (lf 15369412773)) (node (lf 11879702673) (lf 1826911) (lf 3187075) (lf 11879702673)) (node (lf 106115557187765) (lf 495453140528414790) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 3556941843) (lf 1794255) (lf 2056419) (lf 3556941843)) (node (lf 15503515783) (lf 9003002018649834291348) (lf 1157564758855909568) (lf 15503515783)) (node (lf 12282405043) (lf 15101321431) (lf 100067638165556) (lf 12282405043)) (node (lf 106115691372719) (lf 7584194661) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 14429642899) (lf 6375989319) (lf 17114783975) (lf 14429642899)) (node (lf 4094042157) (lf 16711885015) (lf 3244331) (lf 4094042157)) (node (lf 9002857884217955877012) (lf 53332488618016) (lf 136353669906516) (lf 9002857884217955877012)) (node (lf 35738289045536) (lf 69826572574799) (lf 35738289045536) (lf 35738289045536)))) (node (node (node (lf 13221568645) (lf 1630279) (lf 62129856946225) (lf 13221568645)) (node (lf 12953329809) (lf 16174948557) (lf 17114816699) (lf 12953329809)) (node (lf 16040468655) (lf 53332555767885) (lf 3178833) (lf 16040468655)) (node (lf 9224227824150620029082) (lf 468429893160960036) (lf 139654620758136) (lf 9224227824150620029082))) (node (node (lf 13892968591) (lf 14564253833) (lf 1007667) (lf 13892968591)) (node (lf 125906229436549) (lf 50583239802948) (lf 9445881518900173848766) (lf 125906229436549)) (node (lf 12953460909) (lf 69825498701911) (lf 117657408552976) (lf 12953460909)) (node (lf 105565801316524) (lf 131407143297191) (lf 105565801316524) (lf 105565801316524))) (node (node (lf 5704425477) (lf 7315529805) (lf 1859763) (lf 5704425477)) (node (lf 11879637157) (lf 47834259308566) (lf 3187075) (lf 11879637157)) (node (lf 12282388627) (lf 140202699612375) (lf 125356540198966) (lf 12282388627)) (node (lf 140200686117039) (lf 7315693645) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 14429905047) (lf 14966989007) (lf 16577781943) (lf 14429905047)) (node (lf 7315365933) (lf 16711950553) (lf 3227955) (lf 7315365933)) (node (lf 34088551858198) (lf 8302034753247350751392) (lf 126458199326806) (lf 34088551858198)) (node (lf 1153027620231151792) (lf 13503521126143398363182) (lf 1153027620231151792) (lf 1153027620231151792)))) (node (node (node (lf 2617434119) (lf 1468229558850871302) (lf 132507192107217) (lf 2617434119)) (node (lf 55528894341157) (lf 15101206673) (lf 8188035132) (lf 55528894341157)) (node (lf 1450033) (lf 794717) (lf 3195235) (lf 1450033)) (node (lf 499771) (lf 1062975421309026468) (lf 499771) (lf 499771))) (node (node (lf 10134659219) (lf 972891882010476680) (lf 2056437) (lf 10134659219)) (node (lf 56628540137479) (lf 121510599237843) (lf 141304358969537) (lf 56628540137479)) (node (lf 12953460881) (lf 12913153249393756520526) (lf 1736788) (lf 12953460881)) (node (lf 35738356211759) (lf 1108012517094375590) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 117110136283269) (lf 14027432133) (lf 16712114357) (lf 117110136283269)) (node (lf 11141415048) (lf 9076770979996205891734) (lf 3326211) (lf 11141415048)) (node (lf 32988906012708) (lf 14967038159) (lf 117660629778496) (lf 32988906012708)) (node (lf 17114325179) (lf 132507057823917) (lf 17114325179) (lf 17114325179))) (node (node (lf 4093911067) (lf 8781650092566125265038) (lf 140754200477940) (lf 4093911067)) (node (lf 12684992677) (lf 6376087635) (lf 3178821) (lf 12684992677)) (node (lf 855784546461073558) (lf 9445746396616225063072) (lf 125359358771296) (lf 855784546461073558)) (node (lf 1613893) (lf 132507192058031) (lf 1613893) (lf 1613893))))) (node (node (node (node (lf 1204359) (lf 14295867589) (lf 131407143362735) (lf 1204359)) (node (lf 12819112087) (lf 62128917192721) (lf 2056315) (lf 12819112087)) (node (lf 4228259887) (lf 16846151899) (lf 3227975) (lf 4228259887)) (node (lf 9076653868811560468630) (lf 15436906723) (lf 126459138850916) (lf 9076653868811560468630))) (node (node (lf 13355786375) (lf 14430036103) (lf 1153054011731837136) (lf 13355786375)) (node (lf 11611185285) (lf 14430150867) (lf 69827176415294) (lf 11611185285)) (node (lf 62126769446929) (lf 123709890928845) (lf 3211631) (lf 62126769446929)) (node (lf 4094074925) (lf 61029942616135) (lf 4094074925) (lf 4094074925))) (node (node (lf 14161207443) (lf 745549) (lf 2023651) (lf 14161207443)) (node (lf 15503581351) (lf 9003002018649834406036) (lf 141303956250817) (lf 15503581351)) (node (lf 3959873587) (lf 15101321435) (lf 1966192) (lf 3959873587)) (node (lf 11732417495893935570990) (lf 66528037642341) (lf 11732417495893935570990) (lf 11732417495893935570990))) (node (node (lf 47832446984199) (lf 5436465223) (lf 16712130791) (lf 47832446984199)) (node (lf 1532077) (lf 136903762043093) (lf 3227943) (lf 1532077)) (node (lf 1098981675319574692) (lf 53332622934096) (lf 123159530176596) (lf 1098981675319574692)) (node (lf 1581121) (lf 69826572574823) (lf 1581121) (lf 1581121)))) (node (node (node (lf 4630814725) (lf 15369543813) (lf 1144045712428351662) (lf 4630814725)) (node (lf 6509830161) (lf 14027448465) (lf 8523833435) (lf 6509830161)) (node (lf 7449600047) (lf 6510321755) (lf 3244363) (lf 7449600047)) (node (lf 12819341499) (lf 59930162274341) (lf 136354877866086) (lf 12819341499))) (node (node (lf 1122439) (lf 1035945575865442438) (lf 1153054011597390000) (lf 1122439)) (node (lf 15369281669) (lf 14430134419) (lf 9445881521099734106302) (lf 15369281669)) (node (lf 16174686383) (lf 53332690034775) (lf 3219847) (lf 16174686383)) (node (lf 106115557138605) (lf 495453140528414758) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 5704425491) (lf 14631420108) (lf 2056403) (lf 5704425491)) (node (lf 127005875364007) (lf 1761367) (lf 1157564758318907584) (lf 127005875364007)) (node (lf 12550840499) (lf 140202833862863) (lf 105565330604086) (lf 12550840499)) (node (lf 12953575607) (lf 62129722662989) (lf 12953575607) (lf 12953575607))) (node (node (lf 118209782145171) (lf 7449731143) (lf 17114783959) (lf 118209782145171)) (node (lf 7315267629) (lf 15101272277) (lf 3309867) (lf 7315267629)) (node (lf 1098981675319459988) (lf 123710025212065) (lf 139652204838996) (lf 1098981675319459988)) (node (lf 35738154827808) (lf 69826572574767) (lf 35738154827808) (lf 35738154827808)))) (node (node (node (lf 11074183301) (lf 56630687948871) (lf 508967238281003088) (lf 11074183301)) (node (lf 15100813457) (lf 14027432081) (lf 139654822838458) (lf 15100813457)) (node (lf 12819226791) (lf 6510321749) (lf 3293521) (lf 12819226791)) (node (lf 1548349) (lf 486445941139210276) (lf 1548349) (lf 1548349))) (node (node (lf 1543675923) (lf 14564237449) (lf 811091) (lf 1543675923)) (node (lf 1026919682631049348) (lf 50583239802900) (lf 9408965512754617893054) (lf 1026919682631049348)) (node (lf 16174686381) (lf 69825498701903) (lf 1474612) (lf 16174686381)) (node (lf 1564735) (lf 1108016365720846534) (lf 1564735) (lf 1564735))) (node (node (lf 5704687637) (lf 6241755205) (lf 9224480056518695862450) (lf 5704687637)) (node (lf 11208532105) (lf 9076798002144061571270) (lf 3227907) (lf 11208532105)) (node (lf 12550824083) (lf 14967070935) (lf 126456051843126) (lf 12550824083)) (node (lf 17114341567) (lf 7315693613) (lf 17114341567) (lf 17114341567))) (node (node (lf 118209782145159) (lf 16040730831) (lf 16577650871) (lf 118209782145159)) (node (lf 11879686309) (lf 1117015867454570708) (lf 3309875) (lf 11879686309)) (node (lf 30239925518358) (lf 9445746397716005191840) (lf 131955757547606) (lf 30239925518358)) (node (lf 1153027620231151776) (lf 13503584177088541343790) (lf 1153027620231151776) (lf 1153027620231151776)))) (node (node (node (lf 4764917767) (lf 14430101703) (lf 141303419363537) (lf 4764917767)) (node (lf 55528894275589) (lf 16174948497) (lf 7248511036) (lf 55528894275589)) (node (lf 35737416622097) (lf 6241820749) (lf 3211625) (lf 35737416622097)) (node (lf 4362575925) (lf 1099004218327990436) (lf 4362575925) (lf 4362575925))) (node (node (lf 10403094675) (lf 114362498449544) (lf 2007267) (lf 10403094675)) (node (lf 1324087980348203014) (lf 121510599237781) (lf 141304358904033) (lf 1324087980348203014)) (node (lf 16174817457) (lf 12913288357932669026382) (lf 1753174) (lf 16174817457)) (node (lf 69823350956087) (lf 1108016365720617126) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 98966046916740) (lf 14832771277) (lf 16443547861) (lf 98966046916740)) (node (lf 11812520072) (lf 9076798002144061472918) (lf 3350935) (lf 11812520072)) (node (lf 32988906012692) (lf 17114587351) (lf 125357211287616) (lf 32988906012692)) (node (lf 12819292335) (lf 132507057627309) (lf 12819292335) (lf 12819292335))) (node (node (lf 6241394715) (lf 1712209) (lf 1153058410315284696) (lf 6241394715)) (node (lf 15906218149) (lf 8255168603) (lf 3227973) (lf 15906218149)) (node (lf 1107989974220161190) (lf 1859683) (lf 126458870415456) (lf 1107989974220161190)) (node (lf 55531042086981) (lf 140203907735759) (lf 55531042086981) (lf 55531042086981))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5f60be844b0309 0x5960b2844302dd 0x129a0b7c14d0301 0xa8416941858912) (w 0x126421982b485a7 0x72c0ea80ea8b2f 0x11bc1ad82d68397 0xe7421f83a28b33)) (q (w 0x135427180a2873b 0xee2051c00109a6 0x12921d1c44b08aa 0x113c25644e387ce) (w 0x10d40ba459b8892 0xb3422082c48b3b 0xb360a18174858b 0xb6a2cfc2a1056d))) (q (q (w 0x112416f45a188de 0xd2410f82d985b2 0x17410682c885bf 0x7240e980ea8b47) (w 0x74e1c083ac8393 0x16962a482f30a79 0x169e2a482f50a81 0x16a62c180990ac5)) (q (w 0x1216242843b0905 0x12122d5c52f0a19 0x78c0c045ad898a 0x32c1de45af88e2) (w 0x151429f822508e6 0x89416e45b18a72 0x16d624484a28b67 0xae22dbc2070585)))) (q (q (q (w 0x122425245b98542 0x16f60a685ae8b77 0x129a2dfc22705b1 0x15f22e0c489037e) (w 0x29407545c38786 0x171e22581688b8b 0x58209ac13501d5 0x81c16241618286)) (q (w 0x172e23584808b93 0x924277851b0a21 0x100407545cd81c6 0x174606481828b9f) (w 0x174e02d815102d1 0x222eac13f03e9 0x137c27845d7844e 0x11c40c044f181c6))) (q (q (w 0x138629584e08bb3 0x5a22edc4430305 0x97412145dd829a 0x89c16e45df8482) (w 0x151c1e385428bc3 0x1796061817c8bc7 0x150a0edc1db01d5 0xf0420b45e7879a)) (q (w 0x6022f4c3cd07ce 0x4fc07045eb839e 0x13be27780e28bdb 0x37a2f7c46508fd) (w 0x9ec20745f1819a 0x17d621e84b08be7 0x17de07080ff0851 0x12722fcc13f01bd))))) (q (q (q (q (w 0x127a2fdc31d0352 0xc2c24e45fd879a 0x113e22784b68bff 0x151a300c4890939) (w 0x15ba301c54b0972 0xf82302c55b097a 0x82c1cf460784c6 0x182e17984808c13)) (q (w 0x119c305460d88b6 0x16ac293460b88b6 0x135a293c3f50492 0x183e00084ed0a56) (w 0xf822f3c3990bcd 0x18461cc839f01fe 0x184e07d80ff01c1 0x17140b5461587c2))) (q (q (w 0x18660a1815c8c2f 0xe4a30dc52b0a1d 0x5340b5461d8862 0x12241e686028c3f) (w 0xb42301c49d093e 0x137c26e4621866a 0x3ec211860689bb 0x2b41cd80e1073e)) (q (w 0x137e07e80ea8847 0xc5c29d81a10c05 0x117429b84590a86 0x181e310854a8c07) (w 0xa843018623897a 0x188e15086228c07 0x127a2f3c3cb0bcd 0x8c42404625834a)))) (q (q (q (w 0xecc18b86250bce 0x188c29d84670c06 0x14f4112853f0a8e 0x3aa1d9c2150c16) (w 0x12e430345e782a6 0x89429f82a10766 0xece305853d042a 0x1262301c2250a7d)) (q (w 0x15c15b46078912 0x85431046238632 0x1886305853d0542 0x180a313c45d08f9) (w 0x12b2301c54b0c42 0x11f4310c43d06be 0x11f2314c2a10a7e 0x14fa315c3b308ce))) (q (q (w 0x18a410a82d10c42 0x12b4196860b0a7a 0x180c233862b087a 0x93a1d9c3b50766) (w 0x10b4214827307be 0x10b407d842684e7 0x3aa1dac42707c6 0xf4c24d4603892a)) (q (w 0x18a6143836a8c43 0x2315c1a10939 0xada26bc4d909ae 0xc5c26cc4990866) (w 0x18be143836c8c5b 0xaea318c2590931 0x5340b346338096 0x18de06380ea8c6b)))))) (q (q (q (q (q (w 0x38a31cc3cd0931 0x10d40af460f8c1e 0x13b627680e28c77 0xe4231ec4350931) (w 0x143c124463f8862 0x19060d680ea8a1f 0x185e22881910c2d 0xad4321c4330939)) (q (w 0x191e19684b68c8b 0x129a324c0fd02d1 0x134c000464b886a 0xc641b444d389aa) (w 0x1936244863889ab 0x12da323c4870c8d 0x54c0ca464f86b2 0x12c18582c6832b))) (q (q (w 0x194e23384808ca3 0x127232ac211073d 0x115a32bc15f086a 0x167a32cc2ab02aa) (w 0x196e02b83198632 0x19760d4805702bd 0xb6a32fc3170939 0x69c24d4661854e)) (q (w 0x16ac28c466387a6 0xd061a085ab8492 0x7ba332c43305a1 0x11742404667824e) (w 0x19060d786408cd3 0x39e0d880e70369 0x119c23c85a70905 0x12ec2a041b18766)))) (q (q (q (w 0x6c61d981b10a96 0x6a40dac3210939 0x19ae190859e8907 0x984214466d80ae) (w 0xb9c2404261885a 0x10dc1d6442988b6 0x19c61f384a28cdf 0x11fa339c321056d)) (q (w 0xb5a23fc45b05e2 0x12c233ac2ad0686 0xe041d7467786a6 0x19ee17a84808cf3) (w 0x59233ec4890369 0x9ec206467f8136 0xfc41f985cc8d03 0x1a161c283b88d07))) (q (q (w 0xdf2343c13103f1 0xf3424d46898526 0x1a3618582c48d17 0x5fa347c4590901) (w 0x1982348c47103a2 0x4c0b2466185c6 0x9c1de46938022 0x10fc22a81668d2b)) (q (w 0x10fc22a816a8d2f 0x1a6e14d842c8d33 0xb6226ec4dd0001 0x7840ed469d8696) (w 0x78614d842e83b7 0x60a34fc11902fd 0x1a860a6816f022e 0x90a351c47502dd))))) (q (q (q (q (w 0x19240b546a58452 0x16861a585a08c93 0x19fa353c3e70831 0xe041d8467f832e) (w 0x1aae0cb867c8d53 0x90a356c603095d 0x7240fc46af8536 0xc03041c98132)) (q (w 0xa40bf46b1800e 0xf6c10483988d67 0x1ade08a86028d6b 0xeda35cc0570ce5) (w 0xbd424246bb870a 0x1abe11486ae8d7b 0x12d425884010c05 0x5d40db84b08d7f))) (q (q (w 0x13fa360c435090e 0x186e10282490c36 0x1b0e0d7813903f5 0x180c07581dd0961) (w 0x12cc22284b48d8b 0xb7e17482de8967 0x187a25ac46b02dd 0x11ac313461f88ba)) (q (w 0x10a623484288d8f 0x17c2364c4c50d79 0x117c30445f1805e 0x195622f86548c13) (w 0x185a2fbc1370bed 0x11742114617887a 0x626d80008847 0x52a071c4eb01c5)))) (q (q (q (w 0x13dc0a544db89ea 0x13ae28582488297 0x92227ac50d0491 0x144c12444f78a22) (w 0xe0e28e83828493 0x13aa071c52d01c5 0x14bc27a44eb8a5a 0xe0e297838289eb)) (q (w 0x139a272c52b09c9 0x14ac27f44e78a56 0x141e295850689ff 0x140226dc52b09b5) (w 0x146c28445018a36 0x142e28d85168a13 0x13da000c51b0001 0x13ec27944f78a36))) (q (q (w 0x127c1e583a089e7 0xa6c105824489f7 0x32c23a83bc8a1b 0x19240d981688a23) (w 0x57a289c451092a 0x76c2ec45178286 0x1476055816a8a37 0x1632289c43d0a25)) (q (w 0xee2295c3c3078e 0x14be1fc852d8196 0x12c425980f90d6d 0xd7c0eb81f903ee) (w 0x13f410145d988de 0xe4c21884988d6f 0x59404d83948d97 0xaec15a804b086e))))))) (q (q (q (q (q (q (w 0x10de0db81f2872b 0x126157806d0091 0x17aa0a4c14902e9 0x11dc0a685eb80ea) (w 0xc3419883688d9b 0x166610f8598861b 0x1b3e1ae8357049d 0x16fa368c28506d9)) (q (w 0xf341c845bf80e6 0x1b56244868a8da7 0x1b5e1e683170d95 0x12722f0c0730bc1) (w 0x1b6e0ce86d9891a 0x168a36ec46f096d 0x42425245a388c6 0x13ac28a46df820e))) (q (q (w 0x89416b45158512 0xb9416d46e188e6 0x4140bc46e3854e 0x3b424f46e5820e) (w 0x1ba60cc86d88dcf 0x19e21d8c01f0761 0xec2375c109020a 0xfe4216401d803a)) (q (w 0x1bb61c083908763 0x129a377c1d103e9 0xeda378c1bb0922 0xe0400e46f3844a) (w 0x1bde14f823e8deb 0x126a37cc1bb03d5 0x3bc37346fb8c7e 0x12dc1fc84d08dcf)))) (q (q (q (w 0xb942d946fd8962 0x124425246ff854e 0x94412a85968e03 0xfd629483f48e07) (w 0xee2382c1a30c1d 0x66437c470787f2 0x1c260cb86008df3 0xc02385c44d096d)) (q (w 0xa8c15a40818102 0x13040e586be8e1b 0x4c40e586ac8e1f 0x982098c4c10272) (w 0x13041fc813107f2 0xb9415386e08273 0x1b861f284a28d5b 0xca2388c2250485))) (q (q (w 0xe3424c4713849a 0xee238ac2b5071b 0x12e41fc84ad089a 0x12b422683b68e2f) (w 0x12e438b83f90766 0x1c660f286be8e2f 0xc7438dc1a50939 0xcdc198850e8e3b)) (q (w 0xa9c17382c68e3f 0x16be03a85ae8e43 0x93a391c31d06d1 0x9441c84725843e) (w 0x1c9e02d80088723 0x1262394c2a70b45 0x68c0f7472b8916 0x90c00a823a8e5b))))) (q (q (q (q (w 0x84e109823a802b 0x102a397c05b0591 0x1dc16c440b8236 0xabc0044227844e) (w 0x1cce0a685ae8e63 0x180c07581dd095d 0xed2099c13b0266 0x4cc216413b87fe)) (q (w 0x119425c847a8267 0x1cde13b840c8e6b 0x86a375c6eb03d9 0x1404291421b8042) (w 0x3d400683d9040a 0x7fc2cb4739856e 0x2ec0b9459787aa 0x2f40bb473b837a))) (q (q (w 0x1cf6061817e817b 0xb5a39fc3cb093d 0x122c24e474186aa 0xedc0d883b88e87) (w 0x126a0d8c4650942 0x131c24247458342 0xbce17984848e8f 0x16d23a4c09109a9)) (q (w 0x12ec2f7474b87ce 0x1d3613c822e8bdf 0x4c23a7c3cd0df5 0x17fa098c46d07f2) (w 0x9434a45ff832e 0x1d461ed842e8d2b 0x17f23a9c1a10e9d 0x12e424247558342)))) (q (q (q (w 0x1b0c0e581f68eaf 0x1c5624487148eb3 0x8123adc699073d 0x5fa269c4d309fa) (w 0x2c41cd44fd8746 0xecc1dc475d87ba 0x12e423e43b3876e 0x1a7e08d869e8ebf)) (q (w 0x12d23b0c1a50c01 0x1ace0a6846b0d66 0xece23383850765 0x12023b1c2a70585) (w 0x1a7c301476585da 0x1a7e0ed84b30962 0x1d9e177820b0585 0xe4a241c4890905))) (q (q (w 0x7ba3b4c3810782 0xdea373c1a30dce 0xada3b5c2e90536 0xb1a3b6c2fb05fa) (w 0x116c3b7c2c30032 0x1dce0d2867c8ee3 0x12ca3bac1430871 0xba41b947778802)) (q (w 0x8841db47798536 0x5923bdc46d0806 0xfe4256477d815a 0xd3c259477f88da) (w 0x67c0af478187fe 0x82c164419f80ae 0x16ce23985b28f07 0xe72109c0150425)))))) (q (q (q (q (q (w 0x9e416e47858416 0xb9c16d427985b6 0x6fc0f5478788d2 0x1e2e22c875e8f13) (w 0xb6a3c6c3e50759 0x11f23c7c2d70056 0xb9c3c7479188d2 0x1d923c9c469054e)) (q (w 0x1cc170479588d2 0xbac262847a80e7 0x116423d42e188d2 0x12b420584b088f7) (w 0x12240df84e28817 0x1e5e19a85c089c7 0x1e0a3ccc3350e95 0xd742df478388be))) (q (q (w 0xd3417485be86bb 0x1e761f385ba8f37 0x7ba3cfc20b0589 0xaac3c147a1811a) (w 0x1e961c2839e8f47 0x12ca3d3c1bf03d1 0xefa13ac27504ee 0x18823d4c473044a)) (q (w 0x6fc0ba46218346 0x4041f041758286 0x1eb60d0815c8f57 0x1ebe17684690cd1) (w 0xe723d8c28d0859 0x88412147b38136 0x1ede06680dc8f6b 0x3823dcc3170569)))) (q (q (q (w 0x82c3b147bb884a 0xab41ab82da8ec7 0x1efe15682da8f7b 0x3723e0c29b0489) (w 0x11ac34747c38196 0x1f1e06581828f8b 0x19ea3e4c32d06e9 0x11840b5467b88b2)) (q (w 0x3723e5c0ad029a 0xa4409d47cd8062 0x1cc209dc4bf0496 0x11cc16c82db045a) (w 0xa4608a840c845b 0x1cc6056814f02cd 0x5fa095c12b0269 0xa8416a413588ea))) (q (q (w 0x9ec013822e8f9f 0xeda3e8c23b048a 0xbec12443b788da 0x11cc37f47d384b6) (w 0x70c0e285cc8dff 0x1f561c28510838b 0x17623c8c45d0f21 0x13722ecc4c30132)) (q (w 0x191202cc05100b2 0xa4c12747d7862e 0x117c3b147d98516 0x11bc15687408ec7) (w 0x1f6e24485fa8e83 0x127a2dbc3270b6d 0x1f760d3815d01e6 0x19c0bb802105a9))))) (q (q (q (q (w 0x17be17a85ee8fbf 0x1cf23f0c1b703d5 0x17428e41cd839a 0x1dc2e8451d88c6) (w 0x1ca617287288ba3 0x1f8e055801101b9 0x1e0a342c0cf0d09 0x1bca3f2c2a705ca)) (q (w 0x4541d146f3870a 0x1fa619686708fcf 0x189a264c4c90d79 0x119430647eb897a) (w 0x1fbe1ec849a8fdb 0x1cc623081ad0e61 0x1b0c32081cb0d0d 0x11ac30646878eb2))) (q (q (w 0x117c10582ca8eb3 0x1ec61ff87b08fe3 0x11f218ac3150da1 0xcd41b446d188d6) (w 0x1a1623a86848fe7 0xfe423e843f0361 0xbb424241b18972 0x1d9622c87648feb)) (q (w 0x1e1a390c45b0e41 0xb943b14787854e 0x1fae23287ea8ec7 0x14320d8c46d0361) (w 0xf0c354450d85de 0x19e61e186788d53 0x1c5a37ac3c30de9 0x11b4297471788da)))) (q (q (q (w 0x1d9e22f87668a5f 0x171a2e8c4770ba1 0xc7c2cb45c78876 0x4e623681388b2f) (w 0x1b4a343c4c10d0d 0x92c38946d3878e 0x496092872c8e27 0x1bf234fc4710d3d)) (q (w 0x111c1df46fd88da 0x11943c543bb8776 0x1c0e18f8702877f 0x1cda285c50b0a45) (w 0xbbc1b94523822a 0x146419f472d8536 0x174393433f89ea 0xb2c11882c68a33))) (q (q (w 0x18c415a42318a32 0x343824727863e 0x1c1615b82b5093a 0x1a2a39bc31d093d) (w 0x1f1a30ec3cd0c3a 0x19da3c5c4430876 0x9c16c467783ae 0x1b411642d98046)) (q (w 0x19d2116c005069a 0x12923fbc473044a 0xcec2e6459d8b3a 0x114c16547f98672) (w 0xe1429642cb887e 0x1fee02c82488a5b 0x1b4423e84650ab1 0x13b427380be88fb)))))))) (q (q (q (q (q (q (q (w 0x139e0488722817f 0xabc23b806f05b5 0xf341d085428e47 0xe8622a84430796) (w 0x4e06f801301b5 0x5740af800b0145 0x28e059839c8017 0xfb42518269082d)) (q (w 0x56e0ad83968167 0xfb6199832f0a1d 0x6042f3c0c30bcd 0x146a3fec46b02fa) (w 0x195a28dc17d0bce 0x12da2f3c32100ae 0x11d43e347ff83b6 0xb14008823c8f8f))) (q (q (w 0x11d42964801841a 0x201618b82b69007 0x201e28785070439 0x17323b2c4690ec9) (w 0x11b4257480987a6 0x6401f80089017 0x20363258172807f 0xe4a407c14d02fd)) (q (w 0x5fa07ac0f101ea 0x139427648118886 0xc4424c48138142 0x112c0b348158916) (w 0x122424d48178876 0x206e18b84989033 0x7e240ec1b70f39 0xfc4251481f839e)))) (q (q (q (w 0xb8c1ba4821866e 0xc4438642e3869a 0x38e07185209047 0x1262380c1bb0e01) (w 0x126a412c48b05f6 0x572413c48d0336 0x3b42e64829871e 0x20b60fe85b89057)) (q (w 0x105a1bcc29d06f1 0x94e1e8849904a6 0x20be23b80750cc1 0x20c60e081bb09dd) (w 0x1c9a37ac6f50f9d 0x8cc1ce47278542 0x42c08783ae8467 0x6d60d281b48f9f))) (q (q (w 0x16d2419c21905a9 0x20d619d82d104de 0x1d0a10cc2190de9 0x12fc09946f58622) (w 0x126a099c29b07f2 0x62c0a5474387ae 0x148424687ee8317 0xc4427585cd0a43)) (q (w 0x122439382488fdf 0x1d0a41bc3390676 0xa6c11d47438346 0x20ee1a2824e9073) (w 0xc442e681990fdd 0x34606883bc8fdf 0x128c0c5826f09ed 0x129a0c5c4350c96))))) (q (q (q (q (w 0x143a325c4910312 0x20241ec31f0622 0xc8415086f50916 0x202e1fc880a8103) (w 0x1c1e23683850e0d 0x20fe23881d10961 0xe620a4c0650291 0x2642a04841870a)) (q (w 0x2116038817c9087 0x19fe365867f093d 0x1b5c24f80f10141 0x100432040a1879a) (w 0x151c26084b30baa 0x7fc28784e50142 0x152c0eb87b90402 0xccc19781590a76))) (q (q (w 0x207a050c32d0542 0x6b409540f1827e 0x75c26181f903ee 0x14ec2a585411086) (w 0x1fea050c0a103ef 0xc640a181ff0fbe 0x139615085370f72 0x175615086b90a6d)) (q (w 0xf3433f40a18142 0x1fee0a187de8cff 0x132c09f86c30391 0x5ac1d0849e8393) (w 0x1df40568461032e 0x11843ad43a18a86 0x1ee40fe8543015a 0xa8415b804b0542)))) (q (q (q (w 0x14da050c1f70142 0x286050805780ae 0x1b0e05483dd0735 0x2a050c0a10b3d) (w 0xf741ce475b8fba 0x65c27d481f8152 0x2b423081650d32 0x146e0f1851a89f7)) (q (w 0x12da0f2c1e501d5 0x211e228814f0b9e 0x1642a182190a89 0x8663e884b680b3) (w 0x79c0fe86fd8dfa 0xac423c82cf05ee 0x135c03386e49093 0x1b960de814903da))) (q (q (w 0x1bf2425c6e709dd 0x7f44238169087a 0x171c0f3847909a2 0x1f7c0a384f08dfb) (w 0x7b40f584d701da 0x1b9437e81b70292 0x9441b283ed0492 0xd8c19682cf04fe)) (q (w 0xa8415a832f0666 0xcc14f824481db 0x7f41b680930a62 0x35c12246fd856a) (w 0x14e40a681db02fe 0x29437e827f01da 0x7f402581650b8e 0x167c15082b5001a)))))) (q (q (q (q (q (w 0xb3c17b81e709a2 0x35e1b182b108f2 0x1fec02881430eb5 0x14e427285370342) (w 0xa842cf832f0666 0x114439e860281db 0x139613f84711092 0x113429780590a6d)) (q (w 0x924272881f1092 0x13440fe827f04a2 0x1bf423881e708f2 0xccc19680ed03c6) (w 0x167c15082b5065e 0xb3c17b81e709a2 0x1661b182b108f2 0x6e427781230a29))) (q (q (w 0x3437281ef03d6 0xad412884f70b3e 0x185c10c41238542 0xb3c0bf80c30196) (w 0x11c40a6827f03fa 0xfb409185390fc2 0x1bf40cb825106ca 0xccc196805901ae)) (q (w 0xa8415a804b065e 0x79c26884110b3e 0xac423c82cf05ee 0x1ba4425405986c6) (w 0x7aa091c6e501af 0x35e06b81ef020e 0x15340dcc1a1093d 0x16602c80a08433)))) (q (q (q (w 0x13dc29c80910245 0x34197833307da 0x150a091c2a1056a 0x7fe0fe81ff09f6) (w 0x1a7c0f185f50c91 0x7fc091814d08e2 0xa8415a804b065a 0x48e02c80a10b3e)) (q (w 0x3b20ffc43502b9 0x14da076c0a10246 0x12c424382518c56 0x48c076847103c6) (w 0x152c02c80a1065a 0x19fc099854680b3 0x35c0468531040a 0x10c41d6854508da))) (q (q (w 0x1374000849d0a06 0x14e40338541034a 0xb5401b82710096 0xad4006833f04da) (w 0x167c15080a100b2 0xbfc38d80a08003 0x96431240018002 0x152a06bc2a1056a)) (q (w 0x605080d70002 0x26c1c7839d0aa9 0xf2c24e843502ba 0x7f42a682190342) (w 0xa840508001056a 0x5741c7800a81af 0x50c0dc81a10fba 0xad415b80510ff6))))) (q (q (q (q (w 0x406b85370542 0x4040f040018142 0x1a7c052813702ca 0x150c33f8547097e) (w 0x1f2c0a685410a96 0x167c0258059065a 0x68441440018002 0x94429b84350372)) (q (w 0xa8400080a1056a 0xf2c3d9815c80a3 0x150c21a81b90342 0xad40fe82510a6e) (w 0x14400082a10142 0x1460ff849c8003 0x1661b682870a61 0x1e92050c3cd072d))) (q (q (w 0x3b623080d7815a 0x48e097813701d5 0x18d2000c3210001 0x3aa099c461015a) (w 0xe820ecc1df03b2 0x22c34385470cfe 0x1ee426a804b03fa 0x14dc29d83170632)) (q (w 0x1d2415086230542 0x24c31441df8002 0x77c0fb85368433 0x18c2de853883ef) (w 0x94629b800105a6 0x1dfa143c48b0601 0x85c2a38545097e 0x964269850f0cfe)))) (q (q (q (w 0x20426b8513093e 0xad40258055034a 0xb4429b81e7056e 0x19c03283210542) (w 0x77c2a082d306a6 0x19b400081f704a2 0x5343e340018a96 0x6f409081ec80cb)) (q (w 0x1f1c22a85108103 0x135404186008243 0xc640008335062e 0x77e06581348107) (w 0x26c31c82b30141 0x12c3be81650a86 0x210c0e485470d56 0x404184890a82))) (q (q (w 0x20e29b866b0a76 0x37a050c0c91089 0x4ac07041f78246 0x872128c0ad0e62) (w 0x30606084e90a12 0x5e41d5810d0042 0xcec15082d50b3a 0x3020bcc001037e)) (q (w 0x203413783ab021a 0xb4400f81bf0952 0x30600082d30542 0xe2c21c80390295) (w 0xacc30d86e90c0e 0x43627b8489001a 0x4340a5c3210569 0x19ac19d83390542))))))) (q (q (q (q (q (q (w 0x424480830e4e 0x126c07787a6821b 0x1fba10ec4890346 0x137216ac79d07e6) (w 0x6fc0a4883700aa 0x20c086817900ce 0xe142a242f78002 0xb5423080ad073e)) (q (w 0xae40fe82010a86 0x137410e82f70b3e 0x122439385bb106e 0x6fc0a4833b0542) (w 0x20c0bc80670002 0x20f4382410d821a 0x61403481c109c2 0xb4400f86f10912))) (q (q (w 0xdc00082d30542 0x9bc16982a10572 0x415082d10b6a 0x1c12034c083021a) (w 0x62a01bc0370566 0x201c1d484390076 0x9bc01b859f0622 0x6142da87270382)) (q (w 0xb4400f86f10912 0x404182d30542 0x4340608069021a 0x1a0429640018106) (w 0x14da00fc4750faa 0x54c0fb40018002 0x32c09087c7046a 0xee41885ba806f)))) (q (q (q (w 0x1062034c6df03d1 0x1ae4000408387de 0x1ac00440018542 0x436235867a8183) (w 0x1902090c4bb0d79 0xc5c3f94149839a 0x5260a6814882f3 0x62e07e80f901b5)) (q (w 0x1a020e6c0a70f99 0x1444240811b006e 0x60c22a817d0746 0xc8424c403788d6) (w 0x8061fe83b883ef 0x87609780c501bd 0x362137c351049d 0x18fc31c42b3822a))) (q (q (w 0x20e36f80828573 0x5ac169c09b0ed1 0xbde01787b685ab 0x5a40b2814f0b89) (w 0xe6c10487aa85ff 0x35c11b8422865f 0xeba06bc45d070a 0x202205dc3eb0176)) (q (w 0x12c18c433f87a2 0xd9638c86c486a3 0xe2e200812f0d35 0xe5e1ed82090739) (w 0x1d7a1d0c1dd0245 0x70403443a988ca 0x68431d874480d3 0xf460d0868a8757))))) (q (q (q (q (w 0xda1f5c3e50775 0xe7a1f6c78b0196 0xe8a211c43b088e 0x32c3e3817d0956) (w 0x24e049862e890f 0x38406e811101a5 0x10de0cb84368223 0x152a071c0e307b1)) (q (w 0x8dc1ce44a9866a 0xa6614c837c8977 0x1b421bec295085d 0x8d406f44d188b2) (w 0xfaa26ac0cb0a22 0x19c41943eb842a 0x13761fd83ba80cf 0x138610780b5073d))) (q (q (w 0x15f2272c12b01bd 0xee2274c581078e 0x2bc3d24405880a 0x8841dd44fb841e) (w 0x14260aa817e8a07 0x144e2c483c50b0d 0x101226ec22109b9 0x101623680eb0c6e)) (q (w 0x129c25181bb0d05 0x7760ee81e48377 0x1fda0f2c28306d5 0x53428e428385d2) (w 0x128e23986f286d7 0x138228ac4c30ced 0x11c43ff44e188c2 0xe2e25f838a8a3b)))) (q (q (q (w 0x179a118c4630461 0xf1c33f452d8352 0x15361a3826e8a5f 0xffc3d883a10965) (w 0x111c22a81808743 0x48c13984048b13 0x9ce2e1857e8247 0x16762a183c30a89)) (q (w 0x1012289c52b0a25 0x76c09a845502a6 0x46c00f44058196 0x23e0478530803f) (w 0x195400bc0170589 0x121c01b42118422 0x3fc05b40378196 0x3aa295c0db0026))) (q (q (w 0x2bc32a41138226 0x1f0a2dec3850b3f 0x1ac00481d9014e 0x7c40145c380e2) (w 0xa942478300803f 0x5140af43018672 0xa7614e8244828b 0x1b422e2c2ef0f3d)) (q (w 0x9dc1274037806e 0x13c41fa425d84ba 0x179e01e805e87eb 0x17d61f4821703a5) (w 0x8fa147c28f0f69 0xf142a346038416 0x9c11d46178a8a 0xa541274623848a)))))) (q (q (q (q (q (w 0x11d44074625851a 0xacc1d146298196 0x2431b80eb0d2a 0xace2258151029e) (w 0xe8e1a582e905ad 0x32c24385db08f9 0x11f61fd86ba8897 0x602243c44105ad)) (q (w 0xf2c3a245db80ea 0xd1c19283748c57 0x3c626580f08c5f 0xde231dc6670aed) (w 0xb40c34379812e 0x199e21d88108c7f 0xb5a335c345107d 0x19b61a482e9043e))) (q (q (w 0x121a33bc0150011 0x11bc1d144878876 0x100c11583b68747 0x1be03780088cff) (w 0xf34005407780ee 0xfac168468787a6 0x6643fc43eb8b6a 0x1ba4276469f8346)) (q (w 0x122c19f46ab8dce 0xcfe18e86db093a 0xe72078c09901e1 0x57c04d84350c56) (w 0x112a0b1c1a102c6 0xfb623a83ed0942 0x127a19ec5ab0679 0x4a2225c2c50616)))) (q (q (q (w 0xe3c2254129811a 0xfc419e438f83fa 0x9b613685cc867b 0xada225c3270d11) (w 0x86c1d645ab8c86 0xc3c395421b875e 0x1a261e086a68c57 0x16aa353c32506ed)) (q (w 0x118c16145ab8642 0x1a36025868c8d77 0x198c0d3809d03fd 0x6ac04185cc83ff) (w 0x20e1918313033a 0x1e3a35ec3490f1d 0x48c1db46c58686 0xfe42268493092a))) (q (q (w 0x6ca091c4bf0efe 0x7560c780e503aa 0x1a2a14bc297047d 0x122430380b30106) (w 0x1f3c3754083879a 0xc8c2e643b78702 0x12560ce81ab0626 0xbfe0b487e705fd)) (q (w 0x5a115c22b08f9 0xc9c30840178036 0x1846231872e88fb 0x184214cc3270531) (w 0xf4c24f46118556 0x50c3d643d38356 0x1bae0d287a08dcb 0xb1a378c2251071))))) (q (q (q (q (w 0x1bce23182ab00b6 0xec237ec1a50f11 0x1c0c1b64705897e 0xf7c1be4703862e) (w 0x1c6608d80ea87bf 0x13d438f848f0ce1 0x22247c5050a0e 0xc02f450580da)) (q (w 0x10b408087188ce3 0x1bb238cc18f085e 0x1fd2376c3cd0782 0x11ac2f5471f897a) (w 0x123e247821a8bd7 0x1d42395c3e50b69 0x81c127472f852a 0xb6c18384568e7b))) (q (q (w 0x8aa020c03d0082 0xf6c420422b88e6 0xf6e238870e860f 0x1baa3a4c4c10efd) (w 0x3dc2024127824e 0x7600e80bc8dd7 0xef205ec00d0c35 0x11cc11283850232)) (q (w 0x2fa204c409081a 0x88c30140218042 0x3d440940bf805e 0x1e1c01e80088447) (w 0xc9c12746038f26 0x12603d80488c37 0x192c2e681a3038d 0x122425385b5021e)))) (q (q (q (w 0xa6203dc4f709f2 0x1c33841c78996 0xb0c01f83088533 0x13e6249840a807f) (w 0xb9c3b886030e41 0x173c28e4603854e 0x173e192861a8a3b 0x22206c11b0819)) (q (w 0xf4008861b8046 0x10c400e86868c97 0x145c026849d093e 0x19c60d48143078a) (w 0x44e0c780f90225 0x2ac06587e30c3d 0x11d411480d08c3f 0x1a1408d818681a3))) (q (q (w 0x177208dc475019e 0x11c3514685831e 0x11e23080430d0a 0x64c2ee803d0d45) (w 0x11d402384570322 0x11e230814d070a 0x2c41cd81010c69 0x11841c280cf01d6)) (q (w 0xf40c140cf808e 0x33e23a80cf029a 0x2c41cd810102d9 0x1ac08d418388c2) (w 0x11c067818301d6 0x342023c14d070a 0x13840238009070a 0x11843ae4047870a))))))))) (q (q (q (q (q (q (q (q (w 0x46e32a8008819f 0x2d608d80b50011 0x46e15482990591 0x3a634080e9092d) (w 0x60e1518311050d 0xe9c2a280cb07d5 0x415082d10b6a 0x9c417d85268323)) (q (w 0x129c2528109082a 0x12243a2825b03d2 0x912084c1a10c02 0x17320c9c207052a) (w 0x7ac24f810704aa 0x41e37386e903de 0x68c0f480ef0935 0x7be23185d281df))) (q (q (w 0x12212dc34d105d 0xbbc2db404982ae 0xa1e249866a82af 0x1bc2151c2ad0d89) (w 0x5c41f642ad85d2 0xfae0898718874f 0x1a6a041c3c70105 0x18dc08c86170996)) (q (w 0x1cc409581af0c82 0x1861588060878f 0xbfc2e3843f0779 0x17c427281ad00c2) (w 0x9442898229019a 0x1860008009005e 0x36a0d6c5e30001 0x1cc40b3812b078e)))) (q (q (q (w 0x5440d68461015a 0x6b2030c00100c2 0x1754030803104a2 0x4ae416816280c3) (w 0xad424f825909a5 0x9460d280550642 0x56402b812b0a75 0x15e00085e300c2)) (q (w 0x1860aa84fb0011 0x14dc07681fd0295 0x15c00082a10c2e 0x12c0b54057835a) (w 0x138402b80cf0566 0x16e423080ad070a 0x1dd2067c0ed03fa 0xa8429c85370912))) (q (q (w 0x4ae19d84f481db 0x93c0c8872705f2 0x3b43ea82210912 0x10441e4851f0706) (w 0x406783a50712 0x20ea0a5c057072e 0x52c2a581230ef6 0x52e02b8385072e)) (q (w 0x3b40c887270255 0x642095c54b0912 0x152c09580ed0672 0x1c1406a870681db) (w 0xe0c14d814b01da 0x15c20883c90a3e 0x33c1d283890002 0xad405e82b6819f))))) (q (q (q (q (w 0xa8419c8321017b 0x4ae104830681db 0x1bd440a87390e19 0x52e15082470622) (w 0xc8439388350179 0xe2415080bd8912 0x14da0aac54b05f2 0xf7435c80eb0e62)) (q (w 0xa6c1c5813f085e 0x19c1284191897e 0x15141508673009e 0x5540c8853b0712) (w 0x14e41508057019e 0xf7409b81e080cf 0xd1425881db0323 0x55425f84710926))) (q (q (w 0x1482033c05700ce 0xfcc27586830d3e 0x1afa01dc4f70076 0x1b9429d415583b6) (w 0x26c09f85390a6e 0x152a0d6c397015a 0x94602b8247897e 0x9662a587b1049d)) (q (w 0x94403380570e5e 0x93c1a783a08567 0x15c15981ad0a96 0x1a6a033c25100ce) (w 0x132c09f80ed0e56 0x6fc077803a81db 0x1514076853b0b82 0x52c39388350a72)))) (q (q (q (w 0x104415080670912 0xee067838900ae 0xd4c0c8847102a9 0x91c01d80570a96) (w 0x52c05e403b80ae 0xe2402b84110076 0x1674000403b8542 0xd4c09140678076)) (q (w 0x152c1908714817b 0x41508543017a 0xee033803b00ae 0x69c40c80f30c31) (w 0xa0c104824e80af 0x1272033c2ad0456 0xfd2067c48b05f6 0x1a0c087841304d6))) (q (q (w 0x3b60c285b506ce 0x1794079c6c301d5 0x54c079410f8b12 0x54c08740f388aa) (w 0xd1c353410f8302 0x1e42e181de8247 0xc943b34005800a 0x2bc07040798552)) (q (w 0x54e10482968297 0x55624983590961 0xb520c0c4c10761 0x3d440c4191879a) (w 0x1f430040f587ae 0xcd4187830106d2 0x6b625f872c834f 0xb82115c4eb0d6d)))))) (q (q (q (q (q (w 0xc4122424788b2 0x122438e4251841e 0x9241ec881484d7 0x110c07942498a4a) (w 0x1f0c07d823281e7 0x1f5420280a901b6 0x130c14340a98196 0xa1e3fc81ba8467)) (q (w 0x11c403a835f0dc5 0x41e083836c852f 0x1262156c31d034a 0xace18d836704aa) (w 0x8120a5c0310295 0x60a006c76d001a 0xccc1b3407d80fa 0x24415641838502))) (q (q (w 0xa0601280d2840b 0x13e2156c3e50b75 0x13c307424d849a 0xad63208536809f) (w 0x93a16ac2570c61 0x632151c2a30d7a 0x51e24881470386 0x32c09a80a9003d)) (q (w 0x17b408b84de803f 0x63c1f582390bf2 0x4fc24281f903f6 0x1502054c547098e) (w 0x17dc1f141178992 0x4d614a8239083a 0xc01780b70bd9 0x40404487fc8007)))) (q (q (q (w 0x34c37781d1107e 0x98c11f4089805e 0x1c3c1f180030e9a 0x46404485ed01fe) (w 0x4fc09a852b085a 0x119426384850fea 0xea421e81b1077e 0x72c0aa86248007)) (q (w 0x34e0eb81f48113 0x8e42f6808901fa 0x5642328003085e 0xe2638485027e) (w 0xc5c00187f30a95 0x1fd42a0853d0a7e 0x131c04584c905e6 0x5e42a540038152))) (q (q (w 0x1fac29f853d0b4e 0x11e43c882f30e8e 0xc29b808b098e 0x22001c5470152) (w 0x66c36c40898f36 0x3f619385c88153 0x91207fc06d05bd 0x9941f141358022)) (q (w 0x63e1128014831b 0x14fa0e1c1a91031 0x74629e81cb8076 0x7d62bd803b0add) (w 0x5f6012802302f9 0x3f2078c0f10a8d 0xec2b540fd85de 0x1b3429b41fb8aea))))) (q (q (q (q (w 0xa2428583d885e7 0x5c004425584aa 0xacc07642898de6 0x6ac0ce81a70c0e) (w 0x3b618e84890c02 0x69e0c284370c01 0x2217cc30b0fe1 0x108426a42fb8022)) (q (w 0xbfe3e2838509a2 0xbfc00f80d100c1 0x11641c285391006 0xa4437587c2803f) (w 0xee426a827b046a 0x18606584670a22 0x73407b82f70181 0x11540ef81d90196))) (q (q (w 0x4c2f880c081ef 0x18401b80cb01ee 0x12ac20640138b96 0xee4030827b090a) (w 0x4c21f86670a22 0x4e29c80cb08ce 0xde045831d06d9 0x1862a086c90025)) (q (w 0x2207bc0230a09 0xb7422982af0d2a 0x1894388818f01ee 0xbb4112846706ae) (w 0x120207bc0130aa2 0xbb411280f7090e 0x153a07bc4670aa2 0x736208800309ce)))) (q (q (q (w 0x3dc38b8559066a 0x18207bc01300c2 0x4c07b832d039a 0x1f0c00280b681ef) (w 0xac1128235026e 0x110c1de84d50f8e 0x32c3688485087e 0x3dc363801f08ce)) (q (w 0x131c29d40058026 0x2200fc013000a 0x3dc03580710c3e 0x14f205bc0f7074e) (w 0x3de24481a10cbe 0x2dc29b801f00c2 0x16ca00fc4670c1a 0x7c2a5406180ee))) (q (q (w 0x1600980050972 0xae2009c45d0ca5 0xb9c161401f879a 0x169203bc45b054e) (w 0x12f424284790a5a 0x151a05bc7eb0a6e 0x97412141b18362 0xeca0e6c2410776)) (q (w 0xcd41e685430dc2 0x206c29e41df8912 0x77c2a584890c16 0x182c29e41df8a96) (w 0x2dc0ef8002846b 0x8d208bc1170a7e 0x14dc0028143033e 0x67c2d38012833f))))))) (q (q (q (q (q (q (w 0x67e08b853b08f2 0x189c06b85fd0a85 0x6c435c85370026 0xc5c0d286010a96) (w 0x67c29d853f0542 0x1ebc11a8467022e 0x50c32e82348027 0x1600280130a6e)) (q (w 0xf3437d838f0c39 0x35e34a86a48027 0xc5c1ca81970fad 0x563ec8014822f) (w 0x67e01180290399 0x19320d8c1a50ab9 0x736244868b092a 0x93a0efc26b0ab9))) (q (q (w 0x6843c442358e82 0x1804042815e84bb 0x9ae0d281430dfa 0x11e42d385cb0a71) (w 0x3941f181e084f7 0x84c1da85f3022a 0x138c2a240e58536 0xf442a14115800a)) (q (w 0x9ec22e84590a6e 0x14ec2448363022a 0x16b42a341158992 0x4842a582f5022a) (w 0xabc03682da822b 0x1e43ec82448243 0xc6c24741e18416 0xf041c088210c9a)))) (q (q (q (w 0x28a109c3e70912 0x11bc12640a381f6 0x16641a5840a81f7 0x59a126c441087a) (w 0x143a0b3c0b1035e 0x1f7c26b800b07aa 0x10cc245804d00a6 0x1f7424e8517093e)) (q (w 0x1992005c1430352 0x6a4005849d04ce 0x14e0c78060809b 0x1860c281c500f5) (w 0x14da03dc35f06c9 0xc7432b418f8322 0x6be25a85368323 0x14da0a8c1510a6d))) (q (q (w 0x5ac29b40a5814a 0x5be0b7853682d7 0x14da0b4c1690a6d 0x59429b416d82da) (w 0x17e0ac805e82cb 0x14da02dc05b0a6d 0x117429b405d80ba 0x9ee231853684cf)) (q (w 0x14da148c4610a6d 0x53429b40ab8156 0x53e0a78536829b 0x14da056c0ad0a6d) (w 0x56407340b18162 0xa86363853681cf 0x14da15cc6690a6d 0x192429b42db8d26))))) (q (q (q (q (w 0xbde350853685bb 0x14da17fc6970a6d 0x168c29b43018d32 0xc3e3598536860f) (w 0x14da19cc7330a6d 0x1f2c29b433b8e52 0x8c61188536868f 0x14da1b2c5190a6d)) (q (w 0xdac29b43838fd6 0xe2e40b853686d7 0x14da1c7c52f0a6d 0x19429b41498292) (w 0x4ce099853680cb 0x14da1cac4e10a6d 0x72429b43a18c52 0xe9e0ac85e68393))) (q (q (w 0x14da1d8c6f30a6d 0x184429b43b38d76 0x7be0f78536876b 0x46a05ac0b50a6d) (w 0x56414c411b82b2 0x11e023853682b3 0x14da144c2890a6d 0x59c29b4117822e)) (q (w 0x65c02585aa82cf 0x62436f882a8533 0x20640598419104a 0x122412985b50b76) (w 0x2e18e800a8167 0x2c199804d06cd 0x178c3a7400b863a 0x1522026c5430a8e)))) (q (q (q (w 0xa0c07d4189822a 0xd2c1bd876b0fb2 0x2d422987828773 0x8ec122802706ca) (w 0xc041cf40b5876a 0xa9c1728598877b 0xaac0ac82fa878f 0x7863b381e10b8a)) (q (w 0x1f621e4c34b0359 0xf4617488010cea 0x132c045825d0ac1 0xf2439683750b22) (w 0x155c1a182e90536 0x80a12ec25b0506 0x1d4c0dc809f04ae 0x3ea0dcc3cd0f5a))) (q (q (w 0x15840e185910986 0x42c27785010372 0xb340bb81ff104e 0x974289858d079a) (w 0x1efc11880630286 0xac417482a30cea 0x163c3b18587054e 0xa0c2ab83430c06)) (q (w 0x1e6c01f40fb84b6 0x3ec21d8445058e 0x3ee15382e90686 0x10ec163803d0111) (w 0xa2c336821f1002 0x42e15382e905be 0x5d42b0809905c5 0x18c1a6866082eb)))))) (q (q (q (q (q (w 0xa4c12d855702ea 0x10ec17482070766 0x15820bac2a702ae 0x9342618517034a) (w 0x10ec0ba85910792 0x3f40ab83b30096 0x155c15382e9040e 0x3ec127417584b6)) (q (w 0x42e0ba80fb8216 0xf4401e861b0479 0x10ec08586ff044a 0xa4c10380fd02ae) (w 0x3ee15382e901f6 0xd343308135074d 0xa9c0ab843b0766 0x3f41748293040e))) (q (q (w 0xb7c01f824e8217 0x10ec222876f074e 0xfe08582a705d2 0x5c00883a50221) (w 0xd0c01f87be8023 0xec401e82df049e 0x1e08582e9000e 0x17a00bc79b06c9)) (q (w 0x1c3cd80170022 0x1e07d825b05d2 0xb14008c20d0011 0x1c163843b0546) (w 0x5e174810b054e 0xd0c3df80450611 0x10f43368017049e 0x42c00382c70876)))) (q (q (q (w 0x93a003c2a705d2 0x1c193832501fe 0x8f416c82fa802f 0x834044403f8582) (w 0xd24243803f0592 0xba412787d90e4a 0x1c1938325054e 0x62c16d4007802e)) (q (w 0x1c40ec85c30012 0x32c03283a100d6 0x8543c6859a802f 0xba41a5869d0b42) (w 0x3c409403f897e 0xf34365801f0db6 0x124c1aa84ac803f 0x2b41ce404588de))) (q (q (w 0x3ee04c81c88113 0xca207fc4350935 0x6a40c8410b84be 0x55e047836c826b) (w 0x9fc14d829f0a82 0x5d6185820b0476 0x1e0c0bbc04b0269 0x8bc09583290552)) (q (w 0x5d422f82cf0e26 0x5dc3f2412b86c6 0x4ae2a0812b0a7e 0x1e8c02581a90cad) (w 0x4ac28680310012 0x1eec1ce412b8616 0x1ad4286832882eb 0x46c3c18453005e))))) (q (q (q (q (w 0x82c22f812b02b2 0xaac108805e8237 0x46c16182c508a6 0x2fa08dc20b08be) (w 0xaac1278009051a 0xe542298306817f 0x22421280de8257 0x243118027005a)) (q (w 0x82c08d83b50256 0x9c0178240804f 0x46c1da812b0012 0x1f6c05640278416) (w 0x14402582f8805b 0x46e10581a102c6 0xa410e80f302fd 0x76c087803d0012))) (q (q (w 0x12c0b0853908e2 0x1fc418581568053 0xa7c13f845f0052 0x9c105881f0472) (w 0x152c05780ad0136 0x82c11c8175005a 0xaa41274029804e 0xb40148540805b)) (q (w 0x9c1778295051a 0x9c17785408053 0x4fc260872e805b 0x1ad42cf80be807b) (w 0x106c32740af8552 0x8c0c340bf82aa 0x18fa011c23f004a 0x54422b40258056)))) (q (q (q (w 0xf74058839c8057 0x43e18e860681e7 0x43a095c3cb005a 0xacc030410f8796) (w 0x151419a82a51042 0x122402b84390a7e 0xb94044814302ba 0xdfc420802d004e)) (q (w 0xe7404d845f0732 0x1c2a02bc20b0256 0x1861ff8361088e 0x4ae01382e50a7d) (w 0x184105881f03b9 0x18405f824e80c3 0x11342238397073a 0x186105881f03ba))) (q (q (w 0x18405fc00b0159 0x152a030c12b005a 0x182202bc06100ae 0xb40958057017e) (w 0x1474073819480af 0x124c181830507b6 0x1cfc1ce406183b6 0x46c0d0809b017f)) (q (w 0x9c15e830b0416 0x130401e825881cf 0x82c40f84a100c2 0x22c0d3403d827e) (w 0xf42a5833506d2 0x14e4073853b027e 0xb401382e50a7e 0xd1a01ec30b00ae)))))))) (q (q (q (q (q (q (q (w 0x14e4013803d057e 0x15c29c402780ae 0x12c09a802c807b 0x8e012802280af) (w 0x1fc2012c00903b2 0x117c02b82cb015e 0x9202bc0270416 0x1fc41ca84490556)) (q (w 0x3cc01380290596 0xf402b814d0416 0xe64087854a804b 0xd92013c44708e2) (w 0x117c0ec80270046 0x53410580f30052 0xf402b802d004a 0x9602d816a8047))) (q (q (w 0x1f9419d805b0011 0x1e43ec80b4804f 0xb42014c20b05de 0xccc1f482170cde) (w 0xf619a80ec805b 0x139a02bc4bf0f01 0x122c1b6820504d2 0x18cc0b64061893a)) (q (w 0x2d61fb821a815f 0x1ba03dc46f00f5 0x11c2f1406f8ba2 0x7043fc40e78c2e) (w 0x1e743a582530e02 0x3b6244862107ce 0x151402380830a85 0x152c20880e701da)))) (q (q (q (w 0x25c3e440e78a76 0xc4c2a081bb05de 0xc2c244829f063a 0xc4c37c8286812f) (w 0x25c2988489011a 0x180440c806907aa 0x16741c080f5034a 0x122429d80230a86)) (q (w 0x25e00b85470a8a 0x150409981970cbd 0x14f4000803b0b3a 0x12240738017012e) (w 0xdac03740178a96 0x14a037c14d00ca 0x16c4229829b05d2 0x14e29f83a502e2))) (q (q (w 0x19204bc5410076 0x197c29f81a100ea 0x151c2448097066a 0x73c29d81b7094e) (w 0xe415b40658912 0x1a0c17e843909b6 0xf5c0d0819909da 0x181c30083f307aa)) (q (w 0x15141c081850b76 0x14ec0b881b700ca 0x16ea01cc489039e 0x6dc2a28185067a) (w 0x150401d8311063e 0x150401d8053062e 0xe62a38039062e 0x14e1d28109008d))))) (q (q (q (q (w 0x1c8c11382510011 0x129c19682e90536 0x150c244803b0a7e 0x18cc0b240658a8e) (w 0xfcc07180b105aa 0x6840cc81a303b2 0x197c30385bb032e 0x15140328541062e)) (q (w 0x6dc01c854300a6 0xe624481cf0a76 0x12240e7871b0a75 0xe94011859c80a7) (w 0x25e0d2853a80cb 0x7a43e984f30251 0x14c04b81eb1032 0x16ec1f980ef07e2))) (q (q (w 0x73c29d81b7030a 0x1bc29f40538912 0x128429d8109002e 0xe429e80530a8a) (w 0x150a01cc1cf036e 0x4242a28047039a 0x16ec13883e707de 0x14ec0db8039030a)) (q (w 0x194424e4039839e 0xe40f1854a80a7 0x2e00585388073 0x9f2037c2250745) (w 0x3040d74035806a 0x11540b44097861e 0x1b6c02740b1887e 0x60c19f404f87a6)))) (q (q (q (w 0x2060c31d093e 0x14c28b40e3878a 0x39e0d4873680a7 0xd6c33f844d0e91) (w 0x60413a824e81df 0x12bc249813104c2 0x13041fc846d03ae 0x4261fe87a881eb)) (q (w 0x17ba087c0050ae9 0x46e01d854904ce 0x2408d836b0a79 0x1d4038806b0a7e) (w 0x78c0b780910a82 0x2442a0406b88e2 0x5e00b853e80e3 0x11dc03a803902dd))) (q (q (w 0x62403581e7002e 0xf042fa401780e2 0x1d6177844a80d7 0xee208dc29102cd) (w 0xa441de412985d2 0x10602180408257 0x782021c48900d1 0x2b41cf406985de)) (q (w 0xcc37b41318522 0x9a40678106826b 0x142a240cf86da 0x50e0658690820f) (w 0x102413b80d70ced 0x89423984a3070a 0x55e3b2857c81af 0xeea0acc4650d1d)))))) (q (q (q (q (q (w 0x4a0aec229019a 0x5a20b0c5170096 0x59e13d82c70bfe 0x36a0a2c19b0289) (w 0x9b20b4c17f0226 0x12940e985b50f9e 0x5b624483810d06 0x2761eb809d0725)) (q (w 0x8020b7c13f01a5 0x4bc2074175818e 0x10ba097c37d084e 0x14520bbc3dd026e) (w 0x50e236814308a2 0x1f62091c12304dd 0xbbc1bd8377064a 0x6041a7883a8303))) (q (q (w 0x48c1bd418380ea 0xc5c0304185838e 0x77420d86dc830f 0x224079844d00f6) (w 0x18f2044c35f0262 0x47c082817304aa 0x92427881bd03da 0x1c0c373836d04d2)) (q (w 0x3ce18b86e906d2 0xd1a044c1fd0111 0x13a082c1330532 0x10d4218873b003a) (w 0x554127401d80aa 0x1ea027c4bf00ae 0x4142a14055897e 0x14b429e40578a72)))) (q (q (q (w 0x2d629480b4820b 0xc5c1b481a5019d 0x47e19c8538819f 0x344114155820a) (w 0x1aac13484ff0b9a 0xc541b4812506da 0x1c418b86e90102 0x3c05d8222801b)) (q (w 0x1514040c3810da6 0x3436b83cd093e 0x4142a083170dd2 0x224411400d82aa) (w 0xda41b682690682 0xc5c00084a10e06 0x2262a3854300e2 0x1aac27885070169))) (q (q (w 0x9a42a28381076e 0x41b4836d0dce 0x24425083170dd2 0x41400685410112) (w 0x127c2468080801b 0x20636b83cd0c72 0x14fa006c00d0a75 0x3600680898002)) (q (w 0xe8a05ac04b0c59 0x19e410a83e5089e 0xe40bf80b90d52 0x15c29c8545029a) (w 0x16aa02bc34b08de 0xc840da81a5003a 0x41400680570a8a 0x7f422a80ae803b))))) (q (q (q (q (w 0xf2c148839d0736 0x7600e853a80af 0x15625f817700a9 0xfc03186c10e35) (w 0x11bc02a85430702 0x12fc3bc830b0536 0x47c2a385450696 0x3400e853b020a)) (q (w 0x82411b8614801b 0xa4405681310736 0x4006853e803b 0x150403880ce801b) (w 0x190c402403f8a76 0x21c3de4055862e 0x4dc1ef832b009e 0x12fc3bc812900f6))) (q (q (w 0xd2c237800d0c2e 0x2fa027c03f05d2 0x694031c64503fa 0x41428980ad0642) (w 0x3cc29c4087801a 0x10441c480710a82 0x694048806080e3 0x1c41398061863a)) (q (w 0x15040cb818680e3 0x9ca057c0170266 0x1c400b80af019e 0x1c60068105010e) (w 0x14ea043c04b00a9 0xc84031407180e2 0xf0c2b980ad0362 0x13c038803b03f6)))) (q (q (q (w 0x3629e8105001a 0x13e0bd811301b1 0x1c62bf80e30ae1 0x2be09e803301c1) (w 0xc7402cc08f00b1 0x15e0cb80568173 0x2b405780b90a81 0x2fe006852d0a8e)) (q (w 0x15142a183170101 0x20629685470a72 0x2ec19083d3003d 0x15fc2a9857d0702) (w 0x14b42a380bf0102 0x14b4179801f8c2e 0x20600685d9001a 0x2ee23881490265))) (q (q (w 0x2040e5852d003e 0x144c044401f801a 0x7e29e8081003e 0x5ba040c3cd01cd) (w 0xd6412740898982 0x754200877704c2 0x2fe26087b1056a 0x7c082813f0112)) (q (w 0x67c004400d801a 0x1bc34e8015055e 0x14fc1748283044a 0x93a00ac03b001a) (w 0xfe4260804501de 0xbc0188008803f 0xf3405a838e808b 0x98c11a406f862e))))))) (q (q (q (q (q (q (w 0xe6c1cf801d0ef6 0x8941c280ad0522 0x740378542803b 0x226006852d0a8e) (w 0x13041fc8261003d 0x12c26c401f827e 0x15f41e68321071e 0x7c0448581003a)) (q (w 0x76006852d007e 0x46c30981510089 0xe6c1cf826307c2 0x7e1c280ad0522) (w 0xfc2a3806f0a86 0x13a2037c00d0a5a 0x1bc2b88001003e 0x7401f852d001a))) (q (q (w 0x54006803f01ea 0x175c039400d8a7a 0xbc11e40158012 0xed408585d70012) (w 0xb94153833b0766 0x19c200ec24f040e 0x7e29c8545063a 0x3400385410a8e)) (q (w 0xaa01fc00d052e 0x9c2eb8493070e 0xfc13d833b003a 0xb941e3878f05ae) (w 0x34153846f000e 0x12da00ec00d0d5a 0x124c03d81dd083e 0x9140888625014e)))) (q (q (q (w 0x1b42eb820d0062 0xb94371878f05ae 0x3400e82a708de 0x9e030853a803b) (w 0x7600e86ad0019 0xd7c00e82970019 0x93c1c38040803b 0xfe176847a8057)) (q (w 0x9e43b182070055 0x1dc422d83a700be 0xa9c03b82e70e42 0xc8429e8469000a) (w 0x1c2b6402b8616 0xac18e85830642 0xfe234803e8057 0x14f2020c3170a79))) (q (q (w 0x28c1f0405f8642 0x1642036c14b073a 0x150a037c0050fb6 0x6c122827f0bd2) (w 0x48400480310222 0x12243f485e102e2 0x12043b284410a96 0x1bc1768469000a)) (q (w 0x161432681568037 0x17ac2ab401b8036 0x84c2aa4031800a 0x1562037c2cf0bd6) (w 0x110c018806f0bd6 0xbb423484810eca 0x133c3fa40318036 0x110c2f5855280df))))) (q (q (q (q (w 0x6c03784810062 0xac2a482ed08d2 0xc6019829c8037 0x151c2a481150035) (w 0x6c38f853a8037 0x1d542a1401b8a92 0x1524015801b0eca 0xa04070401b8a8e)) (q (w 0x19b4097402b81b6 0xdcc22080e504ca 0xb8412384c5069a 0xbb423480050536) (w 0x152c21480f680df 0x1ce20880030a76 0x1cc2a0800700dd 0x1d5a037c5490036))) (q (q (w 0x6c2a4806f05da 0x130c04c81828037 0xa6c177818480df 0x130c0c140738996) (w 0x90c29180de80ef 0x226201850280f7 0x14fa046c08d0df9 0x1d6429e40998036)) (q (w 0x29e3cc854a8147 0x181424240b5820e 0x119432d860d0b4a 0x15242a380b50942) (w 0x152c37e8538816b 0x5643aa8568819f 0x119418e85a50c1a 0x2d42a3865b0a92)))) (q (q (q (w 0x36604c80b5019e 0x26406c80910169 0x152432d80a28123 0x6242a080910132) (w 0x1044001853a8123 0x14fa04cc5490122 0x150a00dc01b0952 0x1d6429c40a38046)) (q (w 0x2642e0854a816b 0x14f42a480b50036 0x169404885490eae 0x68424480528037) (w 0x14ec2a5847f0892 0x1504178845b098a 0x152404884110006 0xbc422d87350036))) (q (q (w 0x1524048801b0a82 0x14b429e8549016a 0x8ec311822e8037 0x51434680a880a7) (w 0xeb401083ae8123 0x26607f815e8043 0x2a61e78391082d 0x48a05ac6590011)) (q (w 0x1d6177818100ea 0x1e1206cc00d0add 0x8b406b409b8136 0x4c0fe815a81af) (w 0x3961e6804b058a 0x14e02983450e79 0x8c0d6813b0b9d 0x82c22f847c81df)))))) (q (q (q (q (q (w 0x412079c38500d2 0x1f6c2a540f5800e 0x150400d853f003a 0x4207ac53f01ea) (w 0xbbc02287c10d5e 0x32c01c85088023 0x64c12740f788ea 0x14c43178033051e)) (q (w 0x1284067808d0116 0x3dc29c82ef0536 0x3d416781d10022 0x210c039408b8036) (w 0x1cc045853a80e7 0x3d4167801b03a2 0x22e24485fb0a82 0x4e4405849304b1))) (q (q (w 0x9c260813f03ae 0x22c2a580bd0a82 0x51404286f88117 0x1d141ea831302da) (w 0x3c429d81a10c02 0x2162448381013a 0x14e4039826b0a75 0x1940518411010a)) (q (w 0x6c167854103a2 0x3bc09d805280cb 0xbbc01180650a96 0x6c2a081d10536) (w 0x22c2a280f5059e 0x8a029c7db0047 0xf2c0734027804e 0xdc13f842f00cb)))) (q (q (q (w 0x9c260813f03f2 0x14c2a580230072 0x3d4011800b0036 0x34407480b48017) (w 0x1f542de807908be 0x8e23a83851006 0xf3405983e509f9 0x128401185430bc6)) (q (w 0x3d401c82cf03a2 0x11d400585470036 0x173c03440238196 0x6c0e880cb0112) (w 0xeaa013c0f5059e 0x150c2f183cd01ca 0x22429d85cf004e 0x32c011854b0286))) (q (q (w 0x744177800b0a8e 0x8e07a801b059e 0x2441bf87cf0041 0x150c105845f0732) (w 0x198c05983cb079a 0x151c3ce848907ce 0x5c416781d105de 0x2c01186170a8a)) (q (w 0xeaa010c01b01ea 0x6841e680130096 0x9143d18044804f 0x1e40b187d90096) (w 0x151c01385430416 0xb3c0e882ef0016 0x262013c01b01ea 0x4e1e680130096))))) (q (q (q (q (w 0x1a43e8836f0965 0x6a400985430416 0x130c11980770fb2 0x74417780270a76) (w 0x185c2a38039059e 0x6c07a800b0046 0x742009c0210a96 0x6c07a82cf01e6)) (q (w 0x178c0d481608043 0x2c2a380210a86 0x6c16781d105de 0x86009853901ea) (w 0x58418580690a85 0x74417781a90ce2 0x151400d8617059e 0x150400985390042))) (q (q (w 0x4e07a800b0a8e 0x82c22f80650731 0x150a010c013070a 0x2c2a380210102) (w 0x120c2a540218026 0x6c010800d0a7a 0xd9c1f286468043 0xc6c14280a905aa)) (q (w 0xe4c315809f0456 0xe41c083cd0dda 0x26a011c4710036 0xc7407380510796) (w 0xb401185430352 0x152c071853d0c2e 0x6c01085450f32 0x3d400585470026)))) (q (q (q (w 0x151c0098021003e 0x35a005c01b0016 0xbfc1cd401385d2 0x7e0cb83cb0037) (w 0xa2010c00b01f5 0x2bc05c40238016 0x28c2a380610a76 0x150400580ad0712)) (q (w 0x40c06040238046 0x2540f98197056a 0xc7402c813d03ae 0x9e005801d0a7e) (w 0x9600581510049 0x36c06e811302f9 0x15c30340298192 0x181c00f8062805b))) (q (q (w 0xa4429e854b0082 0x7e00580ad0046 0x7c01bc00d0a91 0xb4300401f8046) (w 0x1e5c2a5402d8016 0x184c00d40518a72 0x2b4070829101f2 0x124004401b8016)) (q (w 0x14fc028853a8093 0xc00f8765077e 0x14f2028c547003e 0x1e5c29f40538046) (w 0xd8c25084cf007e 0x6ca01fc1e70822 0x53c1cd82370c26 0x5ac0b283010256)))))))))) (q (q (q (q (w 0x21c00580ad0522 0x152c232868f034a 0x14c01f801f03ce 0x14fa01fc01f00a2) (w 0x2c3b28383014e 0x7c01f81070a76 0x5aa00fc53900a2 0x2c0b2403f8016)) (q (w 0x15e005805a80a3 0x54202cc00b00b9 0x2c133405b8016 0x18e005827a80bb) (w 0x532032c00b0521 0x2c0a740698016 0x1de00582b480e7 0xb7203cc00b0541))) (q (q (w 0x2c17b40818016 0x21e005833a810b 0xec2044c00b0715 0x2c0f7408b8016) (w 0x2460058364811b 0x63a023c00b008d 0x2c14440958016 0x26e00581168133)) (q (w 0x2b204ec00b05e5 0x2c04b409f8016 0x28e00580b0812f 0x5a053c00b0155) (w 0x2c05240178016 0x2a600580ba814b 0xd1a055c00b0265 0x2c05f40ad8016)))) (q (q (q (w 0x2c60058166815f 0x52205ac00b0571 0x17c3b0400b8016 0x1524006854b00bf) (w 0x7c2a0806505c2 0x46434d40b98046 0x132c09f80db0056 0x27c1d280b90a76)) (q (w 0x1522015c01f0a82 0xac29f803b0d92 0xae029801f0a82 0x111c044832f0845) (w 0xae01585468173 0x14fa05dc01f0a81 0x142a4803b00ce 0x2ec01580530a8a))) (q (w 0xec009857680cf 0x16340028593001a 0x14c01580bb00ce 0xab4215402b8046) (w 0x11a4175868e80cf 0x177 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,16711688304),(2,2040039),(3,15101255893),(5,135252883775671),(6,17114497145),(8,1085494518890537106),(9,9372026980363983921367),(10,9076798001593969688708),(11,12281454625),(13,15369347208),(14,17114521721),(15,15369420897),(16,16175079617),(17,1876181),(18,134154714120339),(19,1148524015972655201),(20,103916131090567),(21,15369420912),(22,1031414483144900693),(24,123709555245201),(26,8781650092566125265071),(27,17114792148),(28,12819292281),(29,123703179010133),(30,8523620439),(31,134152365310100),(32,14227873885),(33,69823350931503),(34,1196169),(35,15504023735),(36,968376734155063428),(38,1080989263015215164),(39,7047507517102942773384),(40,12617810068),(41,1876052),(42,53332018692116),(43,14295408787),(44,14295408773),(45,1466515),(46,2040053),(47,14228119617),(48,794689),(49,2007253),(50,2007269),(51,8892393607401084805182),(52,1499315),(53,508963389520404559),(54,8855468591858593333381),(55,140202833780929),(56,69521499733023047719583829),(57,1532083),(58,140752589594784),(59,12953559214),(60,17181909175),(61,76775645059163404664881288),(62,423388398456643617),(64,134152365383828),(65,69827109462117),(66,135252212572310),(67,14430150789),(68,16577429668),(69,120960776315027),(70,14295728275),(71,9664471073),(72,14295408774),(73,508960090381361169),(74,9002812830075377737829),(75,136901949841540),(76,990910679572848774),(77,468429893093990468),(78,14429986999),(79,1876133),(80,12752183431),(81,15235252372),(82,1417381),(83,1351813),(84,140203102052535),(85,15369470135),(86,15369429140),(87,1148550409084182704),(88,7969952822023823720570),(89,572019282465882216),(90,16712122584),(91,17114800321),(92,1112523264487104676),(93,136904567431383),(94,140203907670241),(105,1153061705292939440),(108,116556689252436),(113,544997684231725141),(118,4685981958661636546625),(119,1148550411231936725),(123,127005875134585),(126,123709353992340),(131,2039910),(132,1085494518219137190),(134,136904567431351),(135,136903559790678),(136,1035927980860309638),(144,1108007568621101203),(147,7583834129),(154,132504440307857),(163,571990141984759834),(169,1031437027898433672),(174,15973802119),(180,9076649365211933098148),(182,314468205850280762412575965228),(186,1108018014988288175),(188,572010484829167648),(198,130307430523052),(201,1085486271747956872),(226,38386715538020300621275180),(229,123709420413013),(232,123709421158521),(237,140200551833772),(239,963875881897173078),(242,436900846203306001),(250,9371959417022582866041),(251,8188166229),(253,8486515701484524347494),(265,4685981958111746596950),(268,508960090515578897),(277,3320792278522472734724),(361,743156068171702373),(390,572010485097603104),(396,53332153114644),(424,81920126541909),(430,118761685901447),(444,1153045214564941969),(454,549496885678407749),(462,129757741613220),(468,140204444647665),(479,140204444623077),(605,1062975420704784521),(612,16711950529),(622,132506654990502),(625,572019281995767863),(653,140200014872726),(678,15101321420),(715,6778691661),(718,126459139006569),(723,14563606624),(724,1116981226327769152),(727,140202162446514),(730,8523726942),(735,122060287959175),(736,69825297129527),(743,123709890928846),(747,118210855846020),(749,1108003718585311410),(751,118761014739080),(753,131956697145449),(759,140204444647649),(764,132504104517768),(768,8523579452),(774,16712122581),(779,131956831363177),(797,72543444770686604279021585),(805,10134659209),(829,136905708314849),(830,8523522108),(836,4685981960860659916848),(837,67077793423420),(839,136905708314840),(856,14228299911),(868,16712081633),(871,14967038156),(874,69826572492860),(892,69823350923296),(900,12684615772),(929,67076987822125),(944,8523579457),(946,16711983319),(948,508966138433806372),(953,8523522113),(970,16712106199),(972,572019281996030039),(994,136904567357623),(1014,17114800341),(1017,572010485164728352),(1020,38386900045993434027507756),(1038,105011884204135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x8c2b383210059 0x52016c09f003e 0x111c229820f0242 0xf2c1cd839d069a) (w 0xba401580650166 0x27c2088617005a 0x56015854507ce 0xb400a80bb0a91)) (q (w 0x128401584110026 0x8c0e84013805a 0x1a3a009c013005a 0x152404f80650172) (w 0x1044009801f0b4e 0x43c2bc40138056 0xae06c856c802b 0x8c016c00d0a95))) (q (q (w 0x152a059c5490026 0x7c03285410bde 0x1522009c0130166 0x340fa401f805a) (w 0x152401c85da805b 0x196009847700d2 0x5e400f40b38eca 0x8c23c803b0a82)) (q (w 0x1dcc2a5401f8a7e 0x7c2a48547077e 0x4c00b80530166 0x2e62d784ce803f) (w 0x2fe2bc83190b05 0x4fc03b80c301b5 0x2e005853a8183 0x2ac04f80c10a75)))) (q (q (q (w 0x7e2a3801f0026 0x1a403280b900f1 0x4c0f3801f0822 0x5fc325804e8173) (w 0x27c03480c3010a 0x13e00980ad0156 0x19605c80bb00c9 0x864299812d01b5)) (q (w 0x159404f8567066a 0x11ac01580c300ca 0x7c0098023009e 0x15943f9802a809f) (w 0x40425d40858ace 0x4c055809f0036 0x92c11781528037 0x38400c814100da))) (q (q (w 0x146c0ed864b012e 0x1ac400cc4cf0036 0xc7404287c500f2 0x2b404f8567009e) (w 0x5c0f3801f0822 0x8c009804700ca 0xac1e280ec8037 0x15ac03285650ada)) (q (w 0x8c00f8013008e 0x6e009801b021a 0x65c023805500e1 0x4c056804b0156) (w 0x2fc00d801f00ca 0x19400980ad0096 0xcb41bc404f8036 0x180429a85b50616))))) (q (q (q (q (w 0xb4266863b07ce 0x8c006803b03f6 0x10440558197008e 0x4c00b81e7003e) (w 0x1524027801b00ca 0x2b402380188037 0x1940f3801f0822 0x30c01480790f8a)) (q (w 0x1a4055809f02d2 0x19ec009801b08d6 0x66009801b08d6 0x38c2c187990b29) (w 0x6c18c857e8037 0x2a42b1401b8a7e 0x640098023001a 0x12c023801a8047))) (q (q (w 0x2cc00f8013015a 0x165200dc02300a6 0x8c00d81cb0cfa 0x2cc00980ab032e) (w 0x11ac005401b80a6 0x4c05580190036 0xb942df80088017 0x29c01f4013810e)) (q (w 0x79200cc06300b2 0x1842a0401b866e 0x29c028401f8a76 0x8e04680910012) (w 0xd741ab85df049d 0x8c02285d70026 0xb943848087011a 0x1b3a009c53d063a)))) (q (q (q (w 0xb9401785bf0326 0x16c02b80b08053 0x21c17280290012 0x12240418581054e) (w 0x2c009857d0ace 0xc34198807c8027 0x71413f80668053 0x14c4047801b06da)) (q (w 0x5b42a28225026a 0x7f409f83cb0052 0x165c04d85470932 0x180404181ab033a) (w 0x6e00584890a86 0xa601780cd0bf1 0x29c0ba804901d5 0x11cc02880a3014a))) (q (q (w 0xfe0638108805b 0x1224025838d0575 0x1dc016800b0a86 0x178c2ce8029007e) (w 0x2c15880410036 0x14e2009c01f0026 0x150400f8013013a 0x1e52009c5490a7e)) (q (w 0x7e009801b80ba 0x6c2b8402983be 0x4c00180290026 0x11e410980148007) (w 0x15c4001800b0ae6 0xe01e8013003e 0x1502009c12d01bd 0x2c2a140038006)))))) (q (q (q (q (q (w 0xc003853e802b 0x84001400780be 0x1e003853b0a8e 0x7ac3fc807f028d) (w 0x10c19181bf0b82 0x3dc2a2401f834a 0x1be4050800902da 0x1a400b80390032)) (q (w 0xc8c189801f0a72 0x14f424487430ec2 0x1c00a80030076 0x5c010853a802f) (w 0x35421540178006 0x173c0c683fb09ba 0x15c04580250102 0xa6c177801100b6))) (q (q (w 0xec29e859d00c6 0x1c00180170016 0x151c00186c90a92 0x4617a80b4800f) (w 0x20c003401788d6 0x1ec0ae4019802a 0x104425080cd0452 0x1a00fc02f000e)) (q (w 0x1522010c53909c6 0x8408340258032 0x1a240034021804a 0x47440e81f28053) (w 0xd8c0cb85a90052 0x162c1e685630006 0x2c00c8021000e 0x642c580070daa)))) (q (q (q (w 0x26406d40298016 0x101c01a402d85de 0x15341b885cf0442 0x31c00180fd005a) (w 0x8c03b81f10122 0x16a41778075003e 0xc1b180290b1e 0x7e01080190ac6)) (q (w 0xf3400f81f70ad9 0x1c24480190b16 0xb4c04440198016 0x84003855f079a) (w 0x7e00580190c1a 0x7a011c6d5000d 0x842af8023032e 0x6400184c90016))) (q (q (w 0x7c2648560803f 0xc00c80050042 0x156c1e681f6803f 0x2c00384890abe) (w 0x6400f80030992 0x4400140078042 0xe003802508d6 0xc29f801d0a95)) (q (w 0xc8c11540078a92 0x1a2c24f800f0916 0x151c1e6806b0ed2 0xd4c0d280ef009a) (w 0x2c1e180010a96 0xac03085410006 0x541e180070002 0x152a000c5490006))))) (q (q (q (w 0xc429840078006 0x151c026812703fa 0x1842a082ef017a 0x340d280010a8a) (w 0x62a480070016 0x400387ed0a79 0x240628012801b 0x16c05280a701d6)) (q (w 0x3e4075400980e6 0x44406e80e1018a 0x254039800900a2 0xcc1a8805d000a) (w 0x14fc02080930a62 0x15142f7801b0a82 0x151c00682b1000a 0x402e80070752))) (q (q (w 0x400b800b0a86 0x1600180610b0a 0x1402e85ef0a81 0x629d80610002) (w 0x4fc26080af01a5 0x162a380070002 0x1400380270001 0x403785410a92)) (q (w 0x1600180070056 0x1c00282b1006d 0x405b854a800b 0x3000a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h28 h44 h58 h59 h62 h64 h76 h78 h79 h92 h100 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1732,Z2841,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u14 Z677 14),Z2019,(R (R Z3102 u92 92) u116 116),(R u14 Z677 14)⟩,⟨(R u85 Z1111 85),(R Z2299 u173 173),Z3639,(R u85 Z1111 85)⟩,⟨(R Z1390 u92 92),(R u57 Z2490 57),Z4137,(R Z1390 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u100 Z1797 100),Z2894,(R u1 Z104 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R u57 Z2067 57),Z3211,(R (R Z904 u17 17) u20 20)⟩,⟨Z1191,(R u62 (R u14 Z2348 14) 62),Z3810,Z1191⟩,⟨(R u62 Z1513 62),Z2592,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R u100 Z1868 100) u116 116),(R u121 Z2933 121),(R u65 Z440 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z2161,Z3299,(R (R Z959 u17 17) u20 20)⟩,⟨Z1232,(R Z2408 u15 15),(R (R Z3931 u12 12) u76 76),Z1232⟩,⟨Z1562,Z2648,Z1562,Z1562⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R u101 Z1934 101),(R u121 Z2981 121),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2222,Z3425,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z4072,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z1597,(R (R Z2803 u117 117) u126 126),Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u100 Z1750 100),(R Z2853 u117 117),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z757 79),(R Z2034 u36 36),(R u62 (R u57 Z3106 57) 62),(R u79 Z757 79)⟩,⟨(R u21 Z1133 21),Z2325,Z3649,(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),Z2541,Z4144,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1801 100),(R Z2907 u116 116),(R u65 Z128 65)⟩,⟨(R u84 Z922 84),(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z922 84)⟩,⟨(R Z1205 u20 20),(R (R Z2379 u78 78) u126 126),Z3825,(R Z1205 u20 20)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z2606,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩⟩,⟨⟨Z455,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2937 121),Z455⟩,⟨(R u84 Z970 84),Z2167,Z3309,(R u84 Z970 84)⟩,⟨(R u57 Z1251 57),Z2413,(R (R Z3937 u12 12) u76 76),(R u57 Z1251 57)⟩,⟨(R u79 Z1582 79),(R (R Z2670 u20 20) u36 36),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u37 Z1960 37),(R u121 Z3028 121),(R (R Z533 u12 12) u15 15)⟩,⟨(R u85 Z1066 85),(R u100 Z2254 100),Z3505,(R u85 Z1066 85)⟩,⟨(R Z1337 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4116,(R Z1337 u92 92)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z2812,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1758,Z2859,(R u65 Z63 65)⟩,⟨(R u14 Z793 14),Z2045,(R u57 Z3118 57),(R u14 Z793 14)⟩,⟨(R u85 Z1156 85),(R u62 Z2335 62),Z3668,(R u85 Z1156 85)⟩,⟨(R u85 Z1482 85),(R (R Z2562 u58 58) u178 178),Z4153,(R u85 Z1482 85)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u100 Z1846 100),(R u57 Z2923 57),(R u100 (R u84 Z183 84) 100)⟩,⟨Z927,Z2117,Z3260,Z927⟩,⟨Z1217,Z2385,(R (R Z3895 u12 12) u76 76),Z1217⟩,⟨(R (R Z1549 u78 78) u126 126),(R (R Z2618 u59 59) u179 179),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩⟩,⟨⟨Z469,(R u37 Z1906 37),(R u121 Z2941 121),Z469⟩,⟨Z982,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3316 u126 126),Z982⟩,⟨(R u121 Z1271 121),(R u79 Z2417 79),Z4055,(R u121 Z1271 121)⟩,⟨Z1586,(R u62 Z2767 62),Z1586,Z1586⟩⟩,⟨⟨(R u79 Z555 79),(R u37 Z1972 37),(R u121 Z3038 121),(R u79 Z555 79)⟩,⟨(R u21 Z1081 21),Z2261,Z3525,(R u21 Z1081 21)⟩,⟨Z1341,Z2475,Z4124,Z1341⟩,⟨Z1647,Z2823,Z1647,Z1647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1785,(R (R Z2881 u64 64) u184 184),(R u65 Z70 65)⟩,⟨(R u79 Z813 79),Z2051,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u79 Z813 79)⟩,⟨(R u85 Z1168 85),(R u14 Z2342 14),Z3752,(R u85 Z1168 85)⟩,⟨(R u62 Z1504 62),(R Z2588 u116 116),(R u62 Z1504 62),(R u62 Z1504 62)⟩⟩,⟨⟨(R u1 Z414 1),(R u100 Z1862 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z414 1)⟩,⟨Z936,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3295,Z936⟩,⟨Z1223,Z2394,(R (R Z3924 u12 12) u76 76),Z1223⟩,⟨Z1554,(R Z2642 u116 116),Z1554,Z1554⟩⟩,⟨⟨Z479,(R u37 Z1911 37),(R u121 Z2974 121),Z479⟩,⟨(R (R u84 Z1036 84) u92 92),Z2218,Z3322,(R (R u84 Z1036 84) u92 92)⟩,⟨Z1288,(R u79 Z2424 79),Z4064,Z1288⟩,⟨(R u79 Z1591 79),(R Z2776 u53 53),(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R Z562 u76 76),(R u101 Z1995 101),Z3052,(R Z562 u76 76)⟩,⟨(R u85 Z1104 85),Z2276,Z3611,(R u85 Z1104 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2485,Z4130,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R Z1657 u92 92),Z2837,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1734 u33 33) u36 36),Z2849,(R u65 Z19 65)⟩,⟨(R u14 Z683 14),Z2020,(R (R Z3103 u92 92) u116 116),(R u14 Z683 14)⟩,⟨Z1129,(R u101 Z2304 101),Z3641,Z1129⟩,⟨(R Z1391 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4138,(R Z1391 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R u100 Z1798 100),Z2900,(R u65 Z116 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R u57 Z2070 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z906 u17 17) u20 20)⟩,⟨Z1196,(R u62 (R u14 Z2349 14) 62),Z3816,Z1196⟩,⟨(R u62 Z1515 62),(R Z2593 u116 116),(R u62 Z1515 62),(R u62 Z1515 62)⟩⟩,⟨⟨(R u65 Z441 65),(R (R u100 Z1869 100) u116 116),(R u121 Z2934 121),(R u65 Z441 65)⟩,⟨(R u84 Z967 84),Z2164,Z3300,(R u84 Z967 84)⟩,⟨(R u57 Z1239 57),Z2409,(R (R Z3932 u12 12) u76 76),(R u57 Z1239 57)⟩,⟨Z1566,Z2649,Z1566,Z1566⟩⟩,⟨⟨Z512,(R u101 Z1937 101),(R u121 Z2982 121),Z512⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2250,Z3488,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2435,Z4076,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1598 79),(R (R Z2804 u117 117) u126 126),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 Z1752 100),(R Z2855 u117 117),(R u1 Z43 1)⟩,⟨Z777,(R u100 Z2042 100),(R u62 (R u57 Z3111 57) 62),Z777⟩,⟨(R u21 Z1140 21),Z2329,Z3661,(R u21 Z1140 21)⟩,⟨(R u21 Z1458 21),Z2547,Z4145,(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1808,(R Z2908 u116 116),(R u65 Z129 65)⟩,⟨(R u84 Z923 84),(R u121 Z2100 121),Z3246,(R u84 Z923 84)⟩,⟨(R u84 Z1213 84),(R (R Z2380 u78 78) u126 126),Z3854,(R u84 Z1213 84)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z2613,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩⟩,⟨⟨Z459,(R u101 Z1889 101),(R u121 Z2938 121),Z459⟩,⟨(R u84 Z971 84),Z2168,Z3310,(R u84 Z971 84)⟩,⟨(R Z1256 u17 17),Z2414,(R (R Z3939 u12 12) u76 76),(R Z1256 u17 17)⟩,⟨Z1583,Z2753,Z1583,Z1583⟩⟩,⟨⟨(R u79 Z550 79),(R u37 Z1961 37),(R u121 Z3029 121),(R u79 Z550 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2255,Z3517,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1338 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4117,(R Z1338 u92 92)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z2813,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1763 u97 97),Z2862,(R u65 Z64 65)⟩,⟨Z797,(R u100 Z2048 100),(R u121 Z3143 121),Z797⟩,⟨(R u85 Z1157 85),(R u62 (R u14 Z2339 14) 62),Z3670,(R u85 Z1157 85)⟩,⟨(R u85 Z1488 85),(R (R Z2563 u58 58) u178 178),Z4162,(R u85 Z1488 85)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u100 Z1848 100),(R u57 Z2924 57),(R u100 (R u84 Z186 84) 100)⟩,⟨Z928,Z2135,Z3261,Z928⟩,⟨Z1218,Z2387,Z3907,Z1218⟩,⟨(R (R Z1550 u78 78) u126 126),Z2636,(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩⟩,⟨⟨(R u14 Z476 14),(R u37 Z1907 37),(R u121 Z2942 121),(R u14 Z476 14)⟩,⟨(R Z988 u81 81),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317,(R Z988 u81 81)⟩,⟨(R u121 Z1274 121),(R u79 Z2418 79),Z4056,(R u121 Z1274 121)⟩,⟨(R u79 Z1587 79),(R u62 Z2768 62),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩,⟨⟨(R u79 Z556 79),(R u101 Z1985 101),(R u121 Z3039 121),(R u79 Z556 79)⟩,⟨(R u21 Z1083 21),(R u100 Z2263 100),Z3551,(R u21 Z1083 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2482,Z4125,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R Z1653 u92 92),Z2824,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1787 u33 33) u36 36),Z2887,(R u65 Z71 65)⟩,⟨Z883,(R u100 Z2054 100),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z883⟩,⟨(R u85 Z1170 85),(R u62 Z2343 62),Z3756,(R u85 Z1170 85)⟩,⟨(R u62 Z1507 62),(R Z2589 u116 116),(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨(R u1 Z420 1),(R (R u100 Z1865 100) u116 116),(R u121 Z2930 121),(R u1 Z420 1)⟩,⟨Z954,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3296,Z954⟩,⟨Z1224,Z2399,(R (R Z3925 u12 12) u76 76),Z1224⟩,⟨Z1557,(R Z2643 u116 116),Z1557,Z1557⟩⟩,⟨⟨Z495,(R u37 Z1913 37),(R u121 Z2975 121),Z495⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2219,Z3325,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1305,Z2425,Z4068,Z1305⟩,⟨Z1592,Z2791,Z1592,Z1592⟩⟩,⟨⟨(R u79 Z656 79),(R u101 Z1996 101),(R Z3099 u116 116),(R u79 Z656 79)⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3613,(R u85 Z1106 85)⟩,⟨Z1384,Z2486,Z4132,Z1384⟩,⟨(R Z1658 u92 92),Z2838,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1735 u33 33) u36 36),Z2850,(R u65 Z21 65)⟩,⟨(R u14 Z684 14),Z2025,(R (R Z3104 u92 92) u116 116),(R u14 Z684 14)⟩,⟨(R u21 Z1130 21),(R u101 Z2311 101),Z3644,(R u21 Z1130 21)⟩,⟨(R Z1392 u92 92),(R u121 Z2516 121),Z4140,(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1799 100),Z2901,(R u65 Z117 65)⟩,⟨(R u84 Z920 84),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z920 84)⟩,⟨Z1197,Z2356,Z3817,Z1197⟩,⟨(R u62 (R u14 Z1516 14) 62),Z2594,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩⟩,⟨⟨(R u65 Z443 65),(R (R u100 Z1870 100) u116 116),(R u121 Z2935 121),(R u65 Z443 65)⟩,⟨(R u84 Z968 84),Z2165,Z3307,(R u84 Z968 84)⟩,⟨(R u57 Z1242 57),Z2411,(R (R Z3933 u12 12) u76 76),(R u57 Z1242 57)⟩,⟨Z1571,Z2652,Z1571,Z1571⟩⟩,⟨⟨Z528,(R u101 Z1939 101),(R u121 Z3026 121),Z528⟩,⟨(R u85 Z1060 85),(R u100 Z2251 100),Z3491,(R u85 Z1060 85)⟩,⟨(R Z1335 u92 92),Z2444,Z4114,(R Z1335 u92 92)⟩,⟨(R u79 Z1599 79),Z2806,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u100 Z1753 100),(R Z2856 u117 117),(R u1 Z44 1)⟩,⟨(R u14 Z791 14),(R u100 Z2043 100),(R u62 (R u57 Z3112 57) 62),(R u14 Z791 14)⟩,⟨(R u21 Z1142 21),Z2330,Z3663,(R u21 Z1142 21)⟩,⟨(R Z1470 u157 157),Z2553,Z4150,(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z130 65),Z1811,(R Z2910 u116 116),(R u65 Z130 65)⟩,⟨(R u84 Z924 84),(R u121 Z2102 121),Z3258,(R u84 Z924 84)⟩,⟨(R u84 Z1214 84),Z2382,Z3866,(R u84 Z1214 84)⟩,⟨Z1527,(R (R Z2615 u59 59) u179 179),Z1527,Z1527⟩⟩,⟨⟨(R u14 Z465 14),(R u101 Z1895 101),(R u121 Z2939 121),(R u14 Z465 14)⟩,⟨(R u84 Z972 84),Z2169,(R Z3312 u126 126),(R u84 Z972 84)⟩,⟨(R u121 Z1265 121),(R u79 Z2415 79),Z4034,(R u121 Z1265 121)⟩,⟨Z1584,(R u62 Z2764 62),Z1584,Z1584⟩⟩,⟨⟨(R u79 Z551 79),(R u37 Z1969 37),(R u121 Z3036 121),(R u79 Z551 79)⟩,⟨(R u21 Z1078 21),(R u100 Z2257 100),Z3521,(R u21 Z1078 21)⟩,⟨Z1339,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4121,Z1339⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z2814,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1765,Z2863,(R u65 Z65 65)⟩,⟨(R u79 Z811 79),(R u100 Z2049 100),(R u121 Z3144 121),(R u79 Z811 79)⟩,⟨(R u85 Z1159 85),Z2340,Z3689,(R u85 Z1159 85)⟩,⟨Z1496,(R (R Z2565 u58 58) u178 178),Z4166,Z1496⟩⟩,⟨⟨(R u79 Z346 79),(R u100 Z1853 100),(R u57 Z2925 57),(R u79 Z346 79)⟩,⟨Z929,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3262,Z929⟩,⟨(R u84 Z1219 84),Z2388,Z3908,(R u84 Z1219 84)⟩,⟨(R (R Z1552 u78 78) u126 126),Z2639,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩⟩,⟨⟨(R u14 Z477 14),(R u37 Z1908 37),(R u121 Z2943 121),(R u14 Z477 14)⟩,⟨(R u84 Z1016 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318,(R u84 Z1016 84)⟩,⟨(R u121 Z1277 121),Z2420,Z4057,(R u121 Z1277 121)⟩,⟨Z1588,(R u62 Z2770 62),Z1588,Z1588⟩⟩,⟨⟨(R u79 Z557 79),(R u101 Z1986 101),(R u121 Z3040 121),(R u79 Z557 79)⟩,⟨(R u21 Z1085 21),(R u100 Z2266 100),Z3557,(R u21 Z1085 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2483,Z4126,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R Z1654 u92 92),(R Z2829 u53 53),(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1788 u33 33) u36 36),Z2888,(R u1 Z102 1)⟩,⟨Z901,(R u100 Z2055 100),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z901⟩,⟨Z1182,(R u62 (R u14 Z2345 14) 62),Z3767,Z1182⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z2590 u116 116),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩⟩,⟨⟨(R u65 Z434 65),(R u100 Z1866 100),(R u121 Z2931 121),(R u65 Z434 65)⟩,⟨Z956,Z2144,Z3297,Z956⟩,⟨(R u84 Z1225 84),(R Z2404 u15 15),(R (R Z3929 u12 12) u76 76),(R u84 Z1225 84)⟩,⟨Z1558,(R Z2644 u116 116),Z1558,Z1558⟩⟩,⟨⟨Z505,(R u101 Z1932 101),(R u121 Z2976 121),Z505⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2220,Z3327,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z4069,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1595 79),Z2792,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u14 Z674 14),Z2009,(R (R Z3100 u92 92) u116 116),(R u14 Z674 14)⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3632,(R u85 Z1107 85)⟩,⟨(R Z1388 u92 92),Z2487,Z4133,(R Z1388 u92 92)⟩,⟨Z1712,Z2839,Z1712,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u100 Z1749 100),Z2851,(R u65 Z25 65)⟩,⟨(R u79 Z756 79),Z2031,Z3105,(R u79 Z756 79)⟩,⟨(R u21 Z1131 21),(R u101 Z2316 101),Z3645,(R u21 Z1131 21)⟩,⟨Z1393,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4141,Z1393⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z1800 100),(R Z2906 u116 116),(R u65 Z118 65)⟩,⟨(R u84 Z921 84),(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z921 84)⟩,⟨Z1202,Z2366,Z3820,Z1202⟩,⟨(R u62 Z1518 62),Z2600,(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩,⟨⟨(R u65 Z447 65),(R u37 Z1875 37),(R u121 Z2936 121),(R u65 Z447 65)⟩,⟨(R u84 Z969 84),Z2166,Z3308,(R u84 Z969 84)⟩,⟨(R u57 Z1248 57),(R u79 Z2412 79),(R (R Z3936 u12 12) u76 76),(R u57 Z1248 57)⟩,⟨(R Z1574 u15 15),Z2658,(R Z1574 u15 15),(R Z1574 u15 15)⟩⟩,⟨⟨Z532,(R u37 Z1959 37),(R u121 Z3027 121),Z532⟩,⟨(R u85 Z1062 85),Z2252,Z3501,(R u85 Z1062 85)⟩,⟨(R Z1336 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4115,(R Z1336 u92 92)⟩,⟨Z1606,Z2811,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u100 Z1754 100),(R Z2858 u117 117),(R u1 Z45 1)⟩,⟨(R u14 Z792 14),(R u100 Z2044 100),(R u57 Z3117 57),(R u14 Z792 14)⟩,⟨(R u21 Z1144 21),(R u62 Z2332 62),Z3665,(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),Z2560,Z4151,(R u85 Z1475 85)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R Z1817 u97 97),(R Z2911 u116 116),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z925 84),(R u121 Z2106 121),Z3259,(R u84 Z925 84)⟩,⟨(R u84 Z1215 84),Z2383,Z3868,(R u84 Z1215 84)⟩,⟨Z1537,(R (R Z2616 u59 59) u179 179),Z1537,Z1537⟩⟩,⟨⟨(R u14 Z466 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2940 121),(R u14 Z466 14)⟩,⟨Z980,Z2170,(R Z3314 u126 126),Z980⟩,⟨(R u121 Z1268 121),Z2416,Z4050,(R u121 Z1268 121)⟩,⟨(R u79 Z1585 79),Z2765,(R u79 Z1585 79),(R u79 Z1585 79)⟩⟩,⟨⟨Z554,(R u37 Z1970 37),(R u121 Z3037 121),Z554⟩,⟨(R u21 Z1080 21),(R u100 Z2260 100),Z3524,(R u21 Z1080 21)⟩,⟨(R Z1340 u92 92),Z2465,Z4123,(R Z1340 u92 92)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z2815,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1782,(R (R Z2880 u64 64) u184 184),(R u65 Z69 65)⟩,⟨(R u79 Z812 79),(R u100 Z2050 100),(R (R Z3155 u117 117) u126 126),(R u79 Z812 79)⟩,⟨(R u85 Z1166 85),(R u62 Z2341 62),Z3694,(R u85 Z1166 85)⟩,⟨Z1500,(R (R Z2567 u58 58) u178 178),Z1500,Z1500⟩⟩,⟨⟨(R u1 Z408 1),(R u100 Z1859 100),(R u57 Z2926 57),(R u1 Z408 1)⟩,⟨(R Z934 u81 81),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3263,(R Z934 u81 81)⟩,⟨(R u84 Z1221 84),Z2390,(R (R Z3923 u12 12) u76 76),(R u84 Z1221 84)⟩,⟨Z1553,(R Z2641 u116 116),Z1553,Z1553⟩⟩,⟨⟨(R u14 Z478 14),(R u37 Z1910 37),(R u121 Z2945 121),(R u14 Z478 14)⟩,⟨(R u84 Z1018 84),Z2217,Z3321,(R u84 Z1018 84)⟩,⟨(R u121 Z1280 121),(R u79 Z2421 79),Z4058,(R u121 Z1280 121)⟩,⟨(R u79 Z1589 79),(R u62 Z2771 62),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩,⟨⟨Z558,(R u101 Z1987 101),(R u121 Z3041 121),Z558⟩,⟨(R u85 Z1103 85),(R Z2272 u76 76),Z3560,(R u85 Z1103 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2484,Z4129,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R Z1655 u92 92),(R Z2830 u53 53),(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u100 Z1796 100),Z2893,(R u1 Z103 1)⟩,⟨Z903,(R u100 Z2056 100),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z903⟩,⟨Z1190,(R u62 Z2346 62),Z3794,Z1190⟩,⟨(R u14 Z1512 14),(R Z2591 u116 116),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩,⟨⟨(R u65 Z437 65),(R (R u100 Z1867 100) u116 116),(R u121 Z2932 121),(R u65 Z437 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z2156,Z3298,(R (R Z957 u17 17) u20 20)⟩,⟨(R u84 Z1226 84),(R Z2406 u15 15),(R (R Z3930 u12 12) u76 76),(R u84 Z1226 84)⟩,⟨Z1560,(R Z2645 u116 116),Z1560,Z1560⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u101 Z1933 101),(R u121 Z2980 121),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2221,Z3328,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z4071,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u79 Z1596 79),Z2795,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u14 Z675 14),Z2011,(R Z3101 u92 92),(R u14 Z675 14)⟩,⟨(R u85 Z1109 85),(R u37 Z2290 37),Z3635,(R u85 Z1109 85)⟩,⟨(R Z1389 u92 92),Z2488,Z4134,(R Z1389 u92 92)⟩,⟨Z1729,Z2840,Z1729,Z1729⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
