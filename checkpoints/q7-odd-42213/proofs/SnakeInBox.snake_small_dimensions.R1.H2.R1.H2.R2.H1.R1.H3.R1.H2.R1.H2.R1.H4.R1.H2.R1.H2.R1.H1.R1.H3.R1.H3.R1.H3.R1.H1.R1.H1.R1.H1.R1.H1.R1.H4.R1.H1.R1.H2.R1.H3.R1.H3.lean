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
private def s2721055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228414548) (lf 57349) (lf 57349)) (lf 1433647) (lf 62128917192783) (lf 508967238281003088)) (node (node (lf 112161729912964) (lf 15301640259) (lf 112161729912964) (lf 112161729912964)) (lf 1098977826827436180) (lf 123709622509781) (lf 140754200461528)) (node (lf 118209782145171) (lf 12819325111) (lf 140202833862863) (lf 3277079)) (node (lf 125905692598437) (lf 14027366537) (lf 131407143297191) (lf 3293535))) (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 16175079633) (lf 1153054011731607728)) (node (node (lf 3422724115) (lf 126458065109076) (lf 3422724115) (lf 3422724115)) (lf 1107989974220161190) (lf 6376087579) (lf 8188035132)) (node (lf 1270064576834273307) (lf 1153025970829394080) (lf 436900847076114464) (lf 3309863)) (node (lf 96218610196615) (lf 1679555) (lf 876643) (lf 3252619))) (node (node (node (lf 13221798021) (lf 17047027838) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 14698569875) (lf 2023635)) (node (node (lf 3556941843) (lf 15033262176) (lf 3556941843) (lf 3556941843)) (lf 12819325083) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 14966546575) (lf 11953940561512599404548) (lf 6913040483) (lf 3326269)) (node (lf 92919873962120) (lf 14027432133) (lf 132507057823917) (lf 15771762704))) (node (node (node (lf 13355835527) (lf 116560447045686) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 9003002017000365523092) (lf 17114800375)) (node (node (lf 117110136283269) (lf 16107044971) (lf 117110136283269) (lf 117110136283269)) (lf 1564735) (lf 1826911) (lf 3227907)) (node (lf 1335331) (lf 12027736546106338197510) (lf 1099004218327990436) (lf 3162443)) (node (lf 3288703013) (lf 7449862223) (lf 140203907735783) (lf 876572)))) (node (node (node (node (lf 286727) (lf 15033720928) (lf 286727) (lf 286727)) (lf 4228243495) (lf 53331750395921) (lf 141303419363565)) (node (node (lf 13892706439) (lf 1925187) (lf 13892706439) (lf 13892706439)) (lf 34638307680295) (lf 136904298930391) (lf 1007675)) (node (lf 118209782145159) (lf 140200551833775) (lf 14967070935) (lf 3293467)) (node (lf 125906229502117) (lf 972891882010476680) (lf 1108012517094375590) (lf 3195235))) (node (node (node (lf 2483134469) (lf 12215189558) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 1728595) (lf 1007667)) (node (node (lf 10134659219) (lf 136353669906516) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 16846135515) (lf 69827243532351)) (node (lf 119859250946194) (lf 565315) (lf 53332488618016) (lf 3244331)) (node (lf 127004935774343) (lf 1794255) (lf 1925347) (lf 9663963152))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 50583239802900) (lf 2056371)) (node (node (lf 1946329093) (lf 139653010145376) (lf 1946329093) (lf 1946329093)) (lf 1548349) (lf 53332555702301) (lf 17249067257)) (node (lf 999903581619568782) (lf 15369674949) (lf 1876069) (lf 3309887)) (node (lf 876603) (lf 15906480325) (lf 1067481769849749676) (lf 286748))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 52232641372183) (lf 17114783975)) (node (node (lf 116560313360516) (lf 17046683755) (lf 116560313360516) (lf 116560313360516)) (lf 1432213954964701238) (lf 69825498701911) (lf 3326211)) (node (lf 811043) (lf 15503909063) (lf 61029942616135) (lf 3293515)) (node (lf 3020201997) (lf 14027448519) (lf 140203907735727) (lf 17046683676)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 16174948559) (lf 141303419363505)) (node (node (lf 26940249612297) (lf 16107724912) (lf 26940249612297) (lf 26940249612297)) (lf 34088551858198) (lf 16711950553) (lf 17114816699)) (node (lf 17593662603272) (lf 17248542909) (lf 17114587351) (lf 3178789)) (node (lf 8412526040113556504708) (lf 118761216049288) (lf 66527500755045) (lf 3211625))) (node (node (node (lf 9463472261) (lf 14362673238) (lf 9463472261) (lf 9463472261)) (lf 1369155862660497452) (lf 6107619411) (lf 67076786634802)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 4228341811) (lf 16846119067) (lf 69827176415294)) (node (lf 51131384602653) (lf 1614019) (lf 141302345441441) (lf 3178801)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 62129722662989) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 126455917625396) (lf 4764917767) (lf 4764917767)) (lf 3691421747) (lf 119311307530389) (lf 9224480056518695862450)) (node (node (lf 5704425477) (lf 131956697071716) (lf 5704425477) (lf 5704425477)) (lf 33538661785629) (lf 6241755165) (lf 141303956250849)) (node (lf 2214830097) (lf 117111747289221) (lf 59930162274341) (lf 3195205)) (node (lf 1532077) (lf 8707854109071898083468) (lf 62129856897071) (lf 12214255644))) (node (node (node (lf 9731907719) (lf 136351656640566) (lf 9731907719) (lf 9731907719)) (lf 29140413874196) (lf 51682885550102) (lf 16577781943)) (node (node (lf 3691175943) (lf 139654620758136) (lf 3691175943) (lf 3691175943)) (lf 1564859) (lf 12913153249393756520526) (lf 3227913)) (node (lf 1859747) (lf 127008023044231) (lf 56631493189671) (lf 3293521)) (node (lf 12685025453) (lf 14966972615) (lf 9372026984762366017742) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 15101206733) (lf 1153054011731837136)) (node (node (lf 7674638256168252850316) (lf 17047249022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100617327796375) (lf 6241869907) (lf 8255152189)) (node (lf 2147647496) (lf 17248428193) (lf 53332690051105) (lf 3326245)) (node (lf 56628540137479) (lf 745539) (lf 1621361843598311524) (lf 3342701))) (node (node (node (lf 10000375941) (lf 1376363) (lf 10000375941) (lf 10000375941)) (lf 16174686383) (lf 14698586323) (lf 2007251)) (node (node (lf 14161240211) (lf 136353804124246) (lf 14161240211) (lf 14161240211)) (lf 12819341499) (lf 6510321755) (lf 9445881521099734106334)) (node (lf 10805797015) (lf 1613893) (lf 9445746397716005126304) (lf 3227955)) (node (lf 97318121808009) (lf 7315529805) (lf 7315693645) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 3691405331) (lf 9003002018649834406084) (lf 16443547861)) (node (node (lf 46732801187861) (lf 15772467302) (lf 46732801187861) (lf 46732801187861)) (lf 11658617006051033448476) (lf 123160135155924) (lf 1157564758855909600)) (node (lf 1297089471455658000) (lf 1630279) (lf 486445941139210276) (lf 3211591)) (node (lf 1925295) (lf 7449747535) (lf 69826438291503) (lf 14362001436))) (node (node (node (lf 11342585993) (lf 14362001475) (lf 11342585993) (lf 11342585993)) (lf 134702859460757) (lf 9076798002144061571222) (lf 140754200477940)) (node (lf 47832446984199) (lf 17114325175) (lf 15101321435) (lf 3326221)) (node (lf 10773132750418740527108) (lf 13356277897) (lf 468430992672604198) (lf 3277149)) (node (lf 11611185293) (lf 14966972559) (lf 9372022478413690945710) (lf 1597475))))) (node (node (node (node (node (lf 155653) (lf 14362001443) (lf 155653) (lf 155653)) (lf 3288719399) (lf 53331750412305) (lf 508967238281003056)) (node (node (lf 9731956871) (lf 15302418532) (lf 9731956871) (lf 9731956871)) (lf 9002857884217955877012) (lf 14564384981) (lf 2056315)) (node (lf 12282159239) (lf 140200551866551) (lf 15101321423) (lf 3326231)) (node (lf 99517145063557) (lf 14564237449) (lf 1108016365720846534) (lf 3318163))) (node (node (node (lf 1409359877) (lf 17046683683) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 15101206673) (lf 1153054011597390000)) (node (node (lf 5570207763) (lf 14227955796) (lf 5570207763) (lf 5570207763)) (lf 1107989974220161174) (lf 4501428942933745877018) (lf 67077457805372)) (node (lf 12550627475) (lf 140750240481440) (lf 53332622934048) (lf 3326247)) (node (lf 127005338443943) (lf 1794253) (lf 1007723) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 100067638165556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686381) (lf 1744981) (lf 2023603)) (node (node (lf 5704425491) (lf 15772418144) (lf 5704425491) (lf 5704425491)) (lf 16845889723) (lf 6510321749) (lf 9408965512754617893054)) (node (lf 855771900466610318) (lf 14295867589) (lf 106993846205060452603936802) (lf 3211583)) (node (lf 96768366002312) (lf 14832771277) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 12550856883) (lf 9003002018649834291348) (lf 16712130791)) (node (node (lf 98966046916740) (lf 16108052592) (lf 98966046916740) (lf 98966046916740)) (lf 69823216705591) (lf 53332690034775) (lf 3252619)) (node (lf 303139) (lf 14430101703) (lf 9003074083391570215076) (lf 3195211)) (node (lf 4094042157) (lf 6375989263) (lf 132507192058063) (lf 1925148)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154436111) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 13892968591) (lf 1597547) (lf 13892968591) (lf 13892968591)) (lf 34638307680279) (lf 16711885015) (lf 8523833435)) (node (lf 963870385950048390) (lf 17114325175) (lf 17114587355) (lf 3326235)) (node (lf 125906229436549) (lf 114362498449544) (lf 1108016365720617126) (lf 3228003))) (node (node (node (lf 2483200005) (lf 1376323) (lf 2483200005) (lf 2483200005)) (lf 62125695688721) (lf 5839167571) (lf 811091)) (node (node (lf 10403094675) (lf 139652204838996) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 14832853147) (lf 69826438225983)) (node (lf 33537319477275) (lf 581699) (lf 123709890961617) (lf 3260715)) (node (lf 127005875364007) (lf 1925327) (lf 2056427) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 16174686353) (lf 46734747664404) (lf 1859795)) (node (node (lf 3557007381) (lf 126459138850916) (lf 3557007381) (lf 3557007381)) (lf 33539064504349) (lf 6510321693) (lf 141304358904033)) (node (lf 999903581619536014) (lf 14295801989) (lf 59930162520133) (lf 3326271)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 1957999) (lf 1335324))) (node (node (node (lf 1140924423) (lf 12214689846) (lf 1140924423) (lf 1140924423)) (lf 33538661720085) (lf 51682885648454) (lf 17114783959)) (node (node (lf 1237015) (lf 17047576702) (lf 1237015) (lf 1237015)) (lf 1432213954964701230) (lf 69825498701903) (lf 3350935)) (node (lf 1351843) (lf 14430036103) (lf 57731273252903) (lf 3342667)) (node (lf 7315234853) (lf 14966989007) (lf 140203773452495) (lf 1376291)))) (node (node (node (node (lf 1597573) (lf 876579) (lf 1597573) (lf 1597573)) (lf 4058562945784431820814) (lf 14027448465) (lf 141303419347153)) (node (node (lf 2951695233922430500872) (lf 16643981379) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 30239925518358) (lf 1117015867454570708) (lf 16846119099)) (node (lf 2147663892) (lf 17248542897) (lf 17114587343) (lf 3195173)) (node (lf 1368103) (lf 647245) (lf 66528037642343) (lf 3228009))) (node (node (node (lf 10000343173) (lf 15033761888) (lf 10000343173) (lf 10000343173)) (lf 11879702697) (lf 5839151123) (lf 2023669)) (node (node (lf 12013723795) (lf 14362173526) (lf 12013723795) (lf 12013723795)) (lf 4228341787) (lf 9224371956933029675162) (lf 69826371108926)) (node (lf 51131384569877) (lf 1630403) (lf 9445746397716005191888) (lf 3211569)) (node (lf 8486322024707295297670) (lf 1679437) (lf 62129722662957) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 12080472116) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 121510599237781) (lf 16712114405)) (node (node (lf 5704687637) (lf 136354743648356) (lf 5704687637) (lf 5704687637)) (lf 4094074925) (lf 105180088500219139439820828) (lf 17249018097)) (node (lf 6509830173) (lf 125907840311429) (lf 486445941139456068) (lf 3227973)) (node (lf 1925293) (lf 1695823) (lf 69826572574799) (lf 548892))) (node (node (node (lf 11342520455) (lf 139650191573046) (lf 11342520455) (lf 11342520455)) (lf 270245118056103956) (lf 122610110881991) (lf 16577650871)) (node (lf 5838659591) (lf 17114325179) (lf 12913288357932669026382) (lf 3326217)) (node (lf 1351717) (lf 8486466157489704943750) (lf 61029808136231) (lf 3227987)) (node (lf 11879686285) (lf 16040714439) (lf 9372026984762366017710) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 16174948557) (lf 1153054011731837104)) (node (node (lf 7674638256168252850312) (lf 117661971955796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015642742935) (lf 8255152219) (lf 7315628093)) (node (lf 1269787) (lf 104466222547104) (lf 53332689952801) (lf 3162407)) (node (lf 10846928735012479320070) (lf 876635) (lf 1925227) (lf 3211631))) (node (node (node (lf 11074117765) (lf 1925288) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 14295916691) (lf 2007219)) (node (node (lf 7748434236364146507923) (lf 139652339056726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107379) (lf 53332555816989) (lf 9445881521099734106302)) (node (lf 14966595735) (lf 55531042086981) (lf 9445746397715736690848) (lf 3309875)) (node (lf 792726454291169416) (lf 6241755205) (lf 7315693613) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 139650057355316) (lf 13355786375) (lf 13355786375)) (lf 92484965266054652776169490) (lf 8117540287063797563540) (lf 16443547829)) (node (node (lf 46732801122309) (lf 131956831289446) (lf 46732801122309) (lf 46732801122309)) (lf 12685107381) (lf 123160135155916) (lf 3162371)) (node (lf 1319057) (lf 56630687948871) (lf 1099008066820260036) (lf 3227975)) (node (lf 1925307) (lf 6375989319) (lf 61029808201775) (lf 15033171996))) (node (node (node (lf 24740957921293) (lf 14362894422) (lf 24740957921293) (lf 24740957921293)) (lf 846776247694688404) (lf 9076770979996205891734) (lf 1153058410315284696)) (node (lf 10256777044238822162438) (lf 1564847) (lf 123710025162959) (lf 3277077)) (node (lf 10773348923200854310916) (lf 14564335815) (lf 495453140528185382) (lf 3293533)) (node (lf 15906218149) (lf 16040714383) (lf 1974385) (lf 1335363))))) (node (node (node (node (node (lf 286725) (lf 14362632278) (lf 286725) (lf 286725)) (lf 4228259887) (lf 62127843434513) (lf 508967238012370992)) (node (node (lf 11745239183) (lf 15435874371) (lf 11745239183) (lf 11745239183)) (lf 1098981675319459988) (lf 136903762043093) (lf 1040507)) (node (lf 14429642887) (lf 17114325179) (lf 17114603743) (lf 3195163)) (node (lf 125906229469349) (lf 14564335753) (lf 1108016365720846502) (lf 3342687))) (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 16174948497) (lf 1007715)) (node (node (lf 5570224147) (lf 15772319828) (lf 5570224147) (lf 5570224147)) (lf 1107986125593821334) (lf 14967087323) (lf 7248511036)) (node (lf 14698111123) (lf 140750106263712) (lf 436900847076114464) (lf 3162411)) (node (lf 100616656707719) (lf 1925325) (lf 1941739) (lf 3219847))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (lf 11879653521) (lf 51132995510293) (lf 2056419)) (node (node (lf 29139004465171) (lf 131956428636256) (lf 29139004465171) (lf 29139004465171)) (lf 12550824091) (lf 53332555767837) (lf 141304358969585)) (node (lf 999887088542466190) (lf 15369609413) (lf 15504023779) (lf 3244351)) (node (lf 96768365985928) (lf 15906513101) (lf 130307497500845) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 12282388627) (lf 1761367) (lf 16712130775)) (node (node (lf 116558232961156) (lf 16643981419) (lf 116558232961156) (lf 116558232961156)) (lf 69823216672815) (lf 69825498701915) (lf 3260675)) (node (lf 319523) (lf 15503843527) (lf 1099008066820014244) (lf 3244363)) (node (lf 7315267629) (lf 7449731087) (lf 132507192058031) (lf 16107044892)))) (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 12396716465226540220432) (lf 132507192107185)) (node (node (lf 927837190414786694) (lf 1925315) (lf 927837190414786694) (lf 927837190414786694)) (lf 34638307581975) (lf 15101272277) (lf 8523833403)) (node (lf 2214780949) (lf 17114325167) (lf 140202699579599) (lf 3293473)) (node (lf 6641602578041397330052) (lf 118760544960648) (lf 9076870067985174806694) (lf 3309923))) (node (node (node (lf 4630683653) (lf 1597608) (lf 4630683653) (lf 4630683653)) (lf 62125695672337) (lf 6107603027) (lf 811059)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (lf 4094124083) (lf 14967070875) (lf 69827176546398)) (node (lf 33537319477269) (lf 680003) (lf 141302345474257) (lf 3309867)) (node (lf 127005875298439) (lf 1794243) (lf 1941613) (lf 11275468816))) (node (node (node (lf 2617368583) (lf 123157382692916) (lf 2617368583) (lf 2617368583)) (lf 8855234388183685070992) (lf 50583239688212) (lf 1859763)) (node (node (lf 5704491029) (lf 15301697636) (lf 5704491029) (lf 5704491029)) (lf 4094124085) (lf 6241820749) (lf 17249067249)) (node (lf 999903581216882830) (lf 15369543813) (lf 55531981545509) (lf 3350935)) (node (lf 1433773) (lf 14832738445) (lf 69826572574823) (lf 1376284))) (node (node (node (lf 1140924421) (lf 15772074038) (lf 1140924421) (lf 1140924421)) (lf 32988906012708) (lf 51682885648406) (lf 17114783927)) (node (node (lf 3691175955) (lf 136355548954736) (lf 3691175955) (lf 3691175955)) (lf 1432213954964668462) (lf 69825364451415) (lf 3178761)) (node (lf 1368227) (lf 15503777927) (lf 61029808365639) (lf 3178833)) (node (lf 7315365933) (lf 16040730831) (lf 140203773452463) (lf 1376419)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 132506252353743) (lf 141303419347121)) (node (node (lf 2951695242168969052168) (lf 16644595832) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 34088551759894) (lf 1794139) (lf 1144052309766652090)) (node (lf 1476558856) (lf 17248526513) (lf 1843297) (lf 3227941)) (node (lf 30239724199943) (lf 745549) (lf 66528037642341) (lf 3178861))) (node (node (node (lf 11074084997) (lf 15302197348) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 102157552558725185994768402) (lf 2056437)) (node (node (lf 14161207443) (lf 15772336214) (lf 14161207443) (lf 14161207443)) (lf 8254906427) (lf 1810525) (lf 141304358887647)) (node (lf 3394471143134332141588) (lf 1728707) (lf 8302034753247350751392) (lf 3260721)) (node (lf 97318121824421) (lf 5436448837) (lf 7584194637) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 15772057652) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 119311307415701) (lf 16712114389)) (node (node (lf 29139004465157) (lf 139653278580836) (lf 29139004465157) (lf 29139004465157)) (lf 4094074909) (lf 123709890978005) (lf 17249018081)) (node (lf 53328528777233) (lf 125908377182341) (lf 486445941139456036) (lf 3293509)) (node (lf 1433763) (lf 5436465223) (lf 69826572574767) (lf 1597468))) (node (node (node (lf 9731907717) (lf 14227767363) (lf 9731907717) (lf 9731907717)) (lf 32988905898004) (lf 9076798002144061571270) (lf 2039929)) (node (lf 5838921751) (lf 12819292335) (lf 123710025195735) (lf 3244301)) (node (lf 55528894341157) (lf 14027382981) (lf 495453140528414790) (lf 3277139)) (node (lf 15906250925) (lf 13893165199) (lf 8855513644349823500462) (lf 12215148598)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 132506252353741) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (lf 135801968320663) (lf 6376087635) (lf 8188166236)) (node (lf 1270046982634954770) (lf 140750240579760) (lf 53332555735073) (lf 3211559)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 893035) (lf 3285391))) (node (node (node (lf 11074183301) (lf 16107503728) (lf 11074183301) (lf 11074183301)) (lf 11879686313) (lf 14698602707) (lf 2056439)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 12685107355) (lf 6241869909) (lf 9445881521099733975230)) (node (lf 10403111055) (lf 55531042021381) (lf 9445746396616225063072) (lf 3178813)) (node (lf 96768366002340) (lf 7315497029) (lf 110016382146554406048989228) (lf 125353990062096))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 12282405043) (lf 9003002018649834406036) (lf 16443416757)) (node (node (lf 83418980840616371454885892) (lf 136354877866086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12685058221) (lf 121510666338508) (lf 3187075)) (node (lf 1843361) (lf 56630687883271) (lf 1099008066820260004) (lf 3293511)) (node (lf 1053944579064430754) (lf 7449731143) (lf 110620845065368920025317422) (lf 15301640220))) (node (node (node (lf 9887797121270329483268) (lf 15033172035) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1098981675319574692) (lf 9076798002144061472918) (lf 136905708437720)) (node (lf 12282159251) (lf 17114325167) (lf 140202833862871) (lf 3162391)) (node (lf 99517413531813) (lf 14027382921) (lf 495452590436827174) (lf 3342685)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 62129856946281) (lf 1597603))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 7449485359) (lf 62128917192781) (lf 508966138500743216)) (node (node (lf 13892722831) (lf 15436636262) (lf 13892722831) (lf 13892722831)) (lf 1499191) (lf 15101272279) (lf 1007707)) (node (lf 14429905047) (lf 12819292335) (lf 140202699612375) (lf 3244315)) (node (lf 125905424130181) (lf 118761216065732) (lf 1071983720075411622) (lf 3162467))) (node (node (node (lf 4630585349) (lf 12080971828) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 131955623329876) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1107989974220062870) (lf 14832853203) (lf 2089087)) (node (lf 14698373275) (lf 1597507) (lf 53332622835744) (lf 3195179)) (node (lf 127005875314855) (lf 1695939) (lf 1958123) (lf 9663905808))) (node (node (node (lf 1543577607) (lf 13087703092) (lf 1543577607) (lf 1543577607)) (lf 16174686377) (lf 50583239802948) (lf 2056403)) (node (node (lf 46732801122323) (lf 136354475212896) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150620029082) (lf 6510321741) (lf 141304358969569)) (node (lf 999903581619568790) (lf 13758931077) (lf 8634112179769926238370) (lf 3277119)) (node (lf 483375) (lf 14832738501) (lf 1080994218401956012) (lf 139647641436176))) (node (node (node (lf 13356032135) (lf 125356540198966) (lf 13356032135) (lf 13356032135)) (lf 12550824083) (lf 52232641470535) (lf 16712130743)) (node (node (lf 116560313360530) (lf 16644923512) (lf 116560313360530) (lf 116560313360530)) (lf 1432179320012849198) (lf 53332690001999) (lf 3293443)) (node (lf 417827) (lf 13893165191) (lf 1892455) (lf 3260747)) (node (lf 4094009381) (lf 4058707078566841466894) (lf 140203907735759) (lf 16643981340)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 4228243471) (lf 15101206735) (lf 141303419363537)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 34088551858214) (lf 16711885013) (lf 17114816731)) (node (lf 2214780937) (lf 12819341489) (lf 14967038159) (lf 3326241)) (node (lf 8412490009117514285188) (lf 118761216065672) (lf 62129454243941) (lf 3342691))) (node (node (node (lf 4630814725) (lf 14228455508) (lf 4630814725) (lf 4630814725)) (lf 1369121227842879504) (lf 5704933395) (lf 679987)) (node (node (lf 14161191059) (lf 125358687682646) (lf 14161191059) (lf 14161191059)) (lf 8254890043) (lf 14698569883) (lf 69827176546366)) (node (lf 51129505521685) (lf 811075) (lf 141302345474209) (lf 3326251)) (node (lf 6715398561535624495238) (lf 1925339) (lf 7584194661) (lf 98965710602256))) (node (node (node (lf 2617434119) (lf 125356405981236) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 121510599237843) (lf 1728691)) (node (node (lf 3556941829) (lf 15772450916) (lf 3556941829) (lf 3556941829)) (lf 4094124061) (lf 6241820701) (lf 17249067233)) (node (lf 1318945) (lf 125908377247941) (lf 59930430971973) (lf 3178821)) (node (lf 1417379) (lf 15906480269) (lf 62129856897103) (lf 12080021532))) (node (node (node (lf 1188959098322862084) (lf 131953610063926) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 32988906012692) (lf 47834259308566) (lf 16577781975)) (node (node (lf 5838659603) (lf 139654083887216) (lf 5838659603) (lf 5838659603)) (lf 12819325111) (lf 69825364418639) (lf 3211529)) (node (lf 1466531) (lf 127008023109831) (lf 61029808365607) (lf 3211601)) (node (lf 11879686309) (lf 14027448463) (lf 131407143362735) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 123709085573265) (lf 132507057660081)) (node (node (lf 7674566190327676371080) (lf 17046683715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015642841239) (lf 6376104027) (lf 8255283293)) (node (lf 2147663880) (lf 17248526497) (lf 53332690051153) (lf 3309861)) (node (lf 56628540203047) (lf 745551) (lf 1621357445551800420) (lf 3309933))) (node (node (node (lf 13221568645) (lf 15436415078) (lf 13221568645) (lf 13221568645)) (lf 11879702673) (lf 14430150867) (lf 2007267)) (node (node (lf 12013756563) (lf 131955757547606) (lf 12013756563) (lf 12013756563)) (lf 4501284810151336230938) (lf 53332555817045) (lf 141304358887615)) (node (lf 3394471143134332092428) (lf 1859779) (lf 9445746397716005191840) (lf 3309873)) (node (lf 92919941079177) (lf 6241787981) (lf 7584194605) (lf 116557896908816))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 3959873587) (lf 121510330671253) (lf 16712114357)) (node (node (lf 46731190509573) (lf 15435915366) (lf 46731190509573) (lf 46731190509573)) (lf 4094009373) (lf 123709890928845) (lf 17248952545)) (node (lf 6509830161) (lf 8412670172895966150788) (lf 468429893160960036) (lf 3342661)) (node (lf 1532079) (lf 6376005711) (lf 69826438291535) (lf 14227767324))) (node (node (node (lf 11342520453) (lf 14228676692) (lf 11342520453) (lf 11342520453)) (lf 103915996881045) (lf 8191327264458147414166) (lf 1153058410315284696)) (node (lf 47832446984211) (lf 1564855) (lf 140202833862875) (lf 3260685)) (node (lf 55528894275589) (lf 14564253893) (lf 495453140528414758) (lf 3178845)) (node (lf 12684992677) (lf 16040845519) (lf 9372026984762365821102) (lf 548899)))) (node (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 123709085556881) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 125358553464916) (lf 1543675923) (lf 1543675923)) (lf 855784546461073558) (lf 8255168603) (lf 8188166204)) (node (lf 1270064574820999186) (lf 140750240579744) (lf 53332622934096) (lf 3227943)) (node (lf 100617059377319) (lf 1695949) (lf 909419) (lf 3342703))) (node (node (node (lf 13221666949) (lf 16644374648) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 14430134419) (lf 2023651)) (node (node (lf 1946329107) (lf 126458870415456) (lf 1946329107) (lf 1946329107)) (lf 16845873339) (lf 6241869853) (lf 9445881521099197104318)) (node (lf 12819062935) (lf 11953868503918561476612) (lf 1859683) (lf 3309885)) (node (lf 792726454291169416) (lf 7315628109) (lf 132507057823949) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 9002984002601856041108) (lf 1117027413064843444)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 103916332548268) (lf 123160135106764) (lf 3195139)) (node (lf 15100813457) (lf 12027664488512300269574) (lf 1062975421309026468) (lf 3342663)) (node (lf 1417261) (lf 5302181903) (lf 110621361578709332567638062) (lf 15435874332))) (node (node (node (lf 9887797121271134789636) (lf 15033983072) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1098981675319574676) (lf 9076798001593970114710) (lf 140754200477912)) (node (lf 14429642899) (lf 2089151) (lf 15101321431) (lf 3227927)) (node (lf 95119098552453) (lf 14564253833) (lf 127008828350631) (lf 3211615)) (node (lf 15906218125) (lf 1712209) (lf 62129856946257) (lf 14227767331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce1ad84e708d5 0x23d6434859310dd 0xa7e14f8643054d 0x9ee13d863b0509) (w 0x1ac2142c25d0545 0x10ac23642a78d0a 0x1a74313844691ef 0xbcc17e81dc91f3)) (q (w 0x23ee31386b085e7 0x9ba47ec6cf0a79 0x11d247fc25101a6 0xa4a480c66b0a1a) (w 0x44a481c5790c5a 0x18dc2b2490581a6 0x1c440bd455f8abe 0x159600586db0dba))) (q (q (w 0x241e321864d0b09 0x1ae2484c0f50225 0xa42485c6410c8e 0x18bc236490d8c52) (w 0x118c31c845a921f 0x118e128829088b7 0x11e2488c42b0891 0x190423e49138cd6)) (q (w 0x13ec1b1847788ee 0x245e319827e922b 0x38448cc34b08bd 0xbc417d81dc9237) (w 0x247e2a08574923b 0x248642c848f1091 0x19fa491c15d118d 0x1d8a340c6810c66)))) (q (q (q (w 0x10ac23549258f4a 0x14143678536924f 0x164c302492982ba 0x24b617f86bc9257) (w 0x11aa497c2ff0299 0xbdc43949318c56 0xc2c14f493385fe 0xa8a49bc1a7126b)) (q (w 0x162249cc66d0616 0x19cc151493b86d2 0x24fe1b4847a927b 0x11e24a0c6850d59) (w 0x189c356494389fe 0x11624a3c46b128b 0x10ac22549498686 0x8f40be81c49297))) (q (q (w 0x253e34286ae929b 0x11f24a8c25d1271 0x11f6335851106d6 0x5f40c288cf03b9) (w 0xdac23b495382d6 0x255e2c888bc92ab 0x9fa382c7a50e09 0x8f40ee49598c86)) (q (w 0x2576128827092b7 0x82e107820b051d 0xc92107c34308b5 0x1384292495f848e) (w 0x2586333867c8a4b 0x1da24b1c2470c35 0x72c1ce872d0f06 0x169c2f481dc92cb))))) (q (q (q (q (w 0x25a6332867a92cf 0x209a4b5c1a50549 0x98413f496d8cae 0xf944a3496f81be) (w 0x91c18e494787be 0x25ce1b5801e92e3 0x1cbe0e586eb0e5d 0xa7a4bac66d0545)) (q (w 0xa8a4bbc2f7034a 0x1e8437f497984ca 0x25ee12e827e8dff 0x25f61c683c1071d) (w 0x772381c6eb0e05 0x225400f497f83de 0xdac23d48959042 0x260e132801e9303))) (q (q (w 0x26160d386710b15 0x7724c3c19f053d 0x163c30049898606 0xa8a4c5c5af0b9a) (w 0xccc4b9498d85ee 0x263e12381c492e7 0x26460b5816d0381 0xa924c9c68b0d61)) (q (w 0x72a4cac6410c9e 0x198433d472d8e5a 0x265e25585368cf7 0x17e24ccc1a90385) (w 0x260c152499b87e6 0x260e0d3867106da 0xa924cec2470645 0x5b40b787f50ce6)))) (q (q (q (w 0x7140fd861a933f 0x268e12381c29343 0x269626582d50d41 0xe424d3c5af0d49) (w 0x1a824d4c3ff00d2 0x1a1435049ab896a 0x26be0d3882e935b 0x15824d8c3c90b8d)) (q (w 0x1a4c32849b38692 0x26d6247867c8d27 0x198c4da49b78caa 0x24943cd49b58caa) (w 0x26ee2ee89b9873a 0x1ca44dec7a10dc1 0x7ec2e349bf8016 0x7124e0c55b0ac2))) (q (q (w 0x270e2e381f503f6 0xe7400589bd0ec9 0x2716263851e937b 0x1d924e3c25104d9) (w 0x18942aa49c98f42 0x2736164869e9397 0x11aa4e7c25d0501 0x94414749d189d2)) (q (w 0x1ba637586e893a7 0x26c2375c2610175 0x7142b081f50c2a 0x154a30ac1850aba) (w 0x19424d8c4470c56 0xce42ad49d584c6 0x42e058810a93af 0x1a724ecc26303b9)))))) (q (q (q (q (q (w 0x195c33c49db8d0a 0x277e331867893bb 0x13841ac89271095 0x198c33c86570a22) (w 0x10ac1478862924f 0xb8426184490c5e 0x64c493851101a6 0x219c2d7886e924f)) (q (w 0x278e31a867893c3 0x160433189270d76 0xfa42e183b0924f 0x279619986210c36) (w 0x198c49389e30d71 0x7d430c49278b02 0xc2c35d49e38c42 0x249c33c863513cf))) (q (q (w 0x1ae2493c5810cc6 0x19e4340863508e6 0x1954247867688e7 0xc2c4e9886093d3) (w 0x195435d884905c2 0x64c4ef86350cae 0x21824f5c6630b02 0x249c4f549af935e)) (q (w 0x27ae34881dc924f 0x13a44f6c0f508e1 0x27c6247882e93df 0x1f5a4f9c5b70d3d) (w 0x149a4fac685134a 0x27d442449f78816 0x198c33c86550cae 0x198c33c86551156)))) (q (q (q (w 0x258c42b49f5924e 0x1a1434e85ad0b5e 0x27ee06687ce93f3 0x160432b89f910b5) (w 0x27e633186790986 0x213c4fec6530cf1 0x1a724fcc9f90cc6 0x28062ae89ff8b5a)) (q (w 0x112421583690fb1 0x2a501c4c301a6 0x280a370c6e30dc2 0x1a1426186a105aa) (w 0x16bc4b188ee8dc7 0x189c22449638b5a 0x28162618a038d3a 0x23544b18a0781a6))) (q (q (w 0x55c205852892c7 0x1b8c2c089629413 0x194c33189dd13f2 0x194c2ad46e393be) (w 0x258e2d685af115e 0x27e610d82150639 0x282e138862f0891 0x34c48883691061)) (q (w 0x249c4fa86e30986 0x18841e285c8941b 0xb243504a0f8c36 0x258e4b188b69423) (w 0x1b8c506896d0cf1 0x1b8e331892713ea 0x44a493c43d0d25 0xef434e49f581d6))))) (q (q (q (q (w 0x6ac4ec82a2941b 0x2f42264a1382da 0x285e12e827c942b 0x284c13182c30ca1) (w 0x284e0d5816d03ba 0x257250cc1a303b9 0x16bc34e4a1b81a6 0x26fe4df81ca943b)) (q (w 0x72a50fc62904dd 0x18a434e47298e52 0x288e31285529443 0x7723b2c7650739) (w 0x189c3504a2585b6 0x28a62e2855c944f 0x9fa515c0cd0fc9 0x7dc13f4a2d807a))) (q (q (w 0x28c60698270945f 0x2a4fdc0d313f5 0x112236dc6dd0db6 0x3d423746dd898a) (w 0x28d626285229467 0x131451bc1530a45 0x28ee06989109473 0x3ac2384a3d8986)) (q (w 0x69c51e896c947f 0x28724b6c1a71062 0x22ec45b8a418d0a 0x130c45786c90da6) (w 0x28cc4214a438ca6 0x25b4521842b147a 0x28ca4b6c3590cae 0x3343e84a438856)))) (q (q (q (w 0x291e2708522948b 0x148a4f5c5ab13d5 0x3342244a498986 0x292e36484c30fd2) (w 0x292a526c2c904fd 0x10ac1ac89d10856 0x293e28586c29497 0x1b4c45d896313b5)) (q (w 0x19f41bb84c30d92 0x292c4b6857f0cc6 0xc6a2bfc3690dc6 0x69c42046e382b6) (w 0x25b605e811292c7 0x9441494a4b81d6 0x294e1b4889a94a3 0xa4a52ac6630cf9))) (q (q (w 0x158252bc46f0c5e 0x3d452b4a5986aa 0x297618586c294b7 0x26ba52fc0cf0231) (w 0x15fc0c9835914b6 0x11e22bfc57f14a6 0x18a435049af89c2 0x1f32530c26f14a7)) (q (w 0x13a44204a638996 0x9943284a659062 0x42c0a54a678876 0xc14361410b8292) (w 0x15fe4da857e94d3 0x29ae16a80d904dd 0x2ac0a24a6d8fb2 0x29c605e844894df))))))) (q (q (q (q (q (q (w 0x11e2539c4c30d41 0xb4c34f4a75886e 0x24943bf4a778b6e 0x1a445344925873a) (w 0x29e632b867c94d3 0x20ca512c2dd1449 0x69c4194a7b8922 0x29f44f6886494fb)) (q (w 0x1ae42708491115a 0x19e433f84730c6a 0x15fc2c083590cc6 0x27a452188aa88e7) (w 0xd6433183691176 0x11cc4b1847310e6 0x19fe27f853488e7 0x258e2b083c90ab9))) (q (q (w 0x23224f4c4cf0fd1 0x29f6239857f0daa 0x117a53fc0cb0fb5 0x1b2453e4a81886e) (w 0x133c3ed447388e6 0x2a0e26786a094fb 0x18b42aa4a8585aa 0x2a262678910950f)) (q (w 0xf1430d4a8b81b2 0x121433e4a8d8c42 0x18ac2ba4a8f8caa 0x2892549c46f1523) (w 0x2a56191831f046e 0xbca54bc0cd1511 0x2a6618f83250482 0x245a4b4c48912d1)))) (q (q (q (w 0x18cc12e8a17007a 0x2a6e042809a922f 0x112254ec5cd0d59 0x15142c44a9f899e) (w 0x17b40ee4aa18cc6 0x195c36a89689547 0x2a9627d847492d3 0x28b612e8a2d142d)) (q (w 0x2a9e21e84f508e9 0x404554c43f08f5 0x13f435e4aab8ce6 0x1af2556c67305f2) (w 0x15042bb4aaf8a0a 0x1d463d287509563 0x2a0a559c4910cf9 0x19c1524a838d0a))) (q (q (w 0x5cc13d4ab580ca 0x2ae626e8532956f 0x285c054803d1129 0x17da55dc25d04fe) (w 0x17644b24abd87e6 0x18ac2bc4abf8bae 0x2b0e2a285849583 0x15d2562c2390645)) (q (w 0x106429e4ac78c4a 0xc94121891c9593 0x13fc29d4acb863e 0x2b3e2d7869e959b) (w 0x198c568c6530cf9 0x247410a832295a7 0x247256ac2dd144a 0x2b5e18f83250482))))) (q (q (q (q (w 0x21611b8085044d 0xb745128ad5123a 0x90c0ee422795ae 0xc7c19282ef05ea) (w 0x64c1ac858895ab 0x2b6e0d582a095b3 0x15e2560cac108dd 0xbe41504add86b2)) (q (w 0x120453a4adf8cda 0xcc01a827a94eb 0x2ab63678aac95c3 0x16224bfc21712fd) (w 0xdc2b04ae380b6 0x2b9e18a8a9a95cb 0x2ba631b864d04f9 0x19341404aeb8aba))) (q (q (w 0x10843104aed8c6e 0x1ba6374800a95df 0x11da578c6690b09 0x8e45124af389fa) (w 0x18d431989e695eb 0x2bde0d682a493cf 0xc9419182f51449 0x20e041809a95f3)) (q (w 0x188a184c3091311 0x62c14049898842 0x87c1504afb8cb6 0xa1410d82a495fb) (w 0x19c456d4aff84ba 0x2c06338828495b7 0xa02581c36d071d 0x13f44894a2f945e)))) (q (q (q (w 0x2c1e2e68602960b 0xa8255bc2c9156d 0x8740a54b0985c2 0x15e2585c307053e) (w 0x21c1fe4b0d8a82 0x2c464f586ba961f 0xa0422f8349031d 0x2c4e0578650831f)) (q (w 0x2c560ae891d0645 0x2c5e00a800d01c9 0x2c662df83450ab5 0x2a7a58dc21913d5) (w 0x75c16f4b1d81b2 0x15142c14b1f839a 0x2c8e17b829e9643 0xe22592c4910d01))) (q (q (w 0x17a44f54b2786b2 0x1d4a594c6c10d7a 0xd044e4c39d1392 0x2be457a8ad49657) (w 0xb74121832495ab 0x77418286bc95eb 0x18f4360430593d6 0x2a7c3f246bf8d7e)) (q (w 0x1a562d586948d83 0x17c22fcc5a70bf1 0xccc1b945f18b4e 0x17d62d385f486e7) (w 0x151a2f9c5a70be5 0xcc41ab4547866e 0x2456243891486af 0x6ca0d7c16d035d)))))) (q (q (q (q (q (w 0x5b40d841b382da 0x17de2d385f68363 0x17222e3c5a50b8d 0x5ac0c645c98b4a) (w 0x6460b58190831b 0xa124cdc5a71335 0x195c4e74af98cce 0x2a3e3328a8e939f)) (q (w 0x2af24bfc16b12fd 0x1b445924abd8b4e 0x16f62ce85bc8da3 0x6720cdc1650335) (w 0x59c12d419d82ca 0x10d6196843484b7 0xd7a1a0c3290681 0xcac1b0435f8656))) (q (q (w 0x5e60b1817886c3 0xcfa2efc59f0bbd 0x167c2ee433f8652 0x150e2d085428bbb) (w 0x25da0bdc16302f5 0x41423e49778206 0x2666039899888fb 0x29624d9c6591365)) (q (w 0x198c5594a598cb2 0x268611f89a0965b 0x270a4f2c1d313c9 0x56c56b49c38b4a) (w 0x260e199898295af 0x2afa4a3c4ef128d 0x56c1134abf8b3e 0x284e3388a12844f)))) (q (q (q (w 0x159230ac6570c29 0x1b9c005456582c6 0x1b7e36f800a8dcf 0x72a005c6e50015) (w 0x1c9c0e546e58e4a 0x72e39581ca8e4b 0x96a393c73904b5 0x1d841ce425b8e76)) (q (w 0x1ce63b1839c8e57 0xe7239dc7670739 0x1dac1ce47618ed2 0x1d8e3b98434873b) (w 0x150a21ac7750869 0x1e3c2a147678f16 0x1dae3c485428ed3 0x150a3b9c78d0a85))) (q (q (w 0x1e8c37e45438f0e 0x1c6e3d1871a8dfb 0x1caa372c7a30dc9 0x1e8c2a1472b8f46) (w 0x1c4e3d287128a87 0x1c9236fc7a50dbd 0x1e9439c47258f4a 0x1dae3d2876a8e73)) (q (w 0x1c52378c7a10de1 0x1e8438f47158f42 0x1d4e3d087528e3f 0x1e4a3adc7a10eb5) (w 0x1e8439347758f42 0x1d8e3d087628e4f 0x1bda3b3c7a10ecd 0x1e7439a46f78f3a))))) (q (q (q (q (w 0x2e3ce800a8e6b 0x1cea0e5c79d0395 0x1e0c384473b8f3a 0x1c363c1870c8e13) (w 0x1d723aac7830ea9 0x1e0c3b8475d8f06 0x1dee3c1877a8ee3 0x1b9a3c0c7830f01)) (q (w 0x1e0c3b046e78f06 0x1d2e3a6874a8ec3 0x1c2a38cc74d0e31 0x1d34391470b8e9a) (w 0x1bce3a686f28e47 0x1be23a0c74d0e81 0x1d3438746f98e9a 0x1d36446801e8e1f))) (q (q (w 0x7a1d3c3a7003d 0xcc400f4335866a 0x1e0e3fc801e8663 0x7a3c3c88b003d) (w 0xccc00f4327864e 0xcde19b801e8667 0x7a1d0c3a1003d 0x20b400f43ad875a)) (q (w 0x1e2e441801e8f13 0x7a3c6c877003d 0x224400f478f9132 0x1e7643d801e8f27) (w 0x7a3d0c85f003d 0x21fc00f47a3910e 0x1fe6423801e8f4b 0x7a3dac7b5003d)))) (q (q (q (w 0x741d8401f8faa 0x1f563fe83b0803b 0xec2009c0130761 0x20643ea40198032) (w 0x1d3640c874c8763 0x1e0a2a3c1710a8d 0x205c3c3478382c2 0xc9e3fd83268f0f)) (q (w 0x28b219bc171066d 0x5a43b447d58cae 0x1dce0b487728ed3 0x1daa2a1c1690a85) (w 0x5a43b3476b82d2 0x1e263f687888ecf 0x1e323c5c80d0f15 0x20943c7478d9002))) (q (q (w 0x1e4e40e87928f1f 0x1e823cec8050f39 0x20443d147a18fea 0x1e9640487a48f47) (w 0x1ed23fac7f10ff1 0x1f2c00f47ab8f56 0x10841a48390803f 0x6400e88948f6b)) (q (w 0x16223fcc8e70026 0x6423fec1a70ce2 0x6a44cc81c103de 0x211e128826e905b) (w 0x217e0c282610501 0x214243bc30912e9 0xa0243dc8570b9a 0x1654427487f8306)))))))) (q (q (q (q (q (q (q (w 0x1654477488390ae 0x1654437488791aa 0x1654453488b90ce 0x165446d488d913e) (w 0x69419a48918b22 0x69c2c24899932a 0x19b42a285e1145b 0x1afc0f88b1a965f)) (q (w 0xbfc191831f0d7a 0x1aba58dc66b0a22 0x93c1484b318b96 0x2cd601e827c9667) (w 0x1a7259bc74f067d 0x26f259cc5550c4a 0x11324dec42f085a 0x77259dc4c5019a))) (q (q (w 0x1b82120c241046e 0x13944c94b3d81da 0x1004203839c9327 0x26fe12b89be967f) (w 0x2d062ce859f0c05 0x10fc5a1c0ff0175 0x239c12087c4968b 0x2c3804b479042)) (q (w 0xef4226470181f6 0x2d2e12c82909693 0x41c4c64b4d81da 0x2d46339825d169f) (w 0xf841ce4b5390e2 0x2d5e0a789f496ab 0x148a5acc4b7088d 0x2d7625b8b5b89ca)))) (q (q (q (w 0xba617481c705d9 0x18c2176c62f0521 0x2c37d454b8a96 0x1bee25d8b5a8017) (w 0x11d25adc48308b9 0x3841934b5f8a22 0xd8c4804b6181be 0x2d96070845c96c7)) (q (w 0x2d9e28785090ff1 0x15d25b4c0bf0dcd 0x2db62a08b6b8b9a 0x1e3a5b7c629051d) (w 0x2dc647580130032 0xc82041c0710105 0xbdc18d4b7385fe 0x2dde203852896eb))) (q (q (w 0x58c0b485551015 0x2cf60788b3c96f3 0x18025bdc3690fbd 0x4243c74b7d8b9a) (w 0x2556082895496ff 0x22045c0c5af0aa5 0x14a25c1c329065e 0x1a145674b858986)) (q (w 0x2e2639e82d8970f 0xc9418d82f90db1 0x16bc2618b389717 0xbac0e58746971b) (w 0x168c34e47478556 0x26060828980971f 0x1a825c8c2570c61 0x2e561678b938d12))))) (q (q (q (q (w 0x246a5cbc2ff0d85 0x41444a491b8cba 0x81c3574b9981fe 0xca42234b9b840a) (w 0x2f408c4b9d865a 0x80c5b78b9a973f 0x1b345b94205840a 0x1034395876c96df)) (q (w 0x2e86470888f16e7 0x2e8e337836908e9 0xb419f86e90ead 0x120c23c4ba58652) (w 0x1c9c3944ba7886e 0xb7459447278562 0x2ea636682f9063a 0x26c25c7c59d171d))) (q (q (w 0x1a725d5c5b90676 0x2eb62dc83b51446 0x15e2005c00b01b9 0x15042aa40dd80a2) (w 0x113419d89bc975f 0x15d25d8cb9d0892 0x3725d9c3db07c2 0xed419f40dd809e)) (q (w 0x2ede2f08620976b 0x10325dcc5410aa5 0xc725ddc397072a 0x167c3564bbd85f2) (w 0x11145d24bbf8b46 0x2f0e1b485829783 0xe2a5e2c54101b9 0xf643564bc7884a)))) (q (q (q (w 0x1a7a5e4c4eb0a4e 0x1a7a5e5c5bb03c6 0x1041984bcd9446 0x16ec4e58bca979f) (w 0x7400c878a9797 0x120c49f4bd18026 0x19cc1424bd3886e 0x2f3e0b58bce97ab)) (q (w 0x11da5ebc1070551 0x11e25ecc0eb09c2 0xee44d84bdb8c9e 0x1a343574bdd876a) (w 0x117c1e384da97bf 0x2f8e00e833297c3 0x2f961da83b911f1 0x2f9e3b087970b79))) (q (q (w 0x16125f4c79f0bb9 0x6ac2c24beb8bc2 0x90c5944bed8bca 0x1b3433682f91752) (w 0x4c00c879c9753 0x26b25f7c8b5003a 0x132c3f34bf18592 0x2fd632286c297e7)) (q (w 0x98406f8a2f031d 0xe220c7c91b0cba 0x10b42234bf78686 0x1b341798b2897f3) (w 0x8e41798b1097f7 0x1afa588c6cd0486 0x16e434e4bfd85fe 0x120c21b8ba297ff)))))) (q (q (q (q (q (w 0x30061b4838e9747 0x1a72601c3a909b5 0x148a602c4470a9e 0x17942c54c0787ae) (w 0x302e1868b289813 0x303627584e50ec1 0x303e27584e50ec9 0x2dc25acc42d16b1)) (q (w 0x22aa5b8c8eb003a 0x121422e4c118a22 0x144444b4c13886e 0x305e0838938982b) (w 0x89c54a82231449 0x14a2113c15b15ae 0x132c2914c198812 0x90c11c81dc9837))) (q (q (w 0x16ac35c88ea983b 0x5bc0b5827c983f 0x307e2d38c1e9843 0x1622611c35908fd) (w 0x26c2612c47f0c96 0x7a4d8c4c30b5e 0x89c3db4c2781c2 0x2f8a614c801114a)) (q (w 0x1e4a5f1c36306d6 0x30ae471801d0032 0x246a616c0df0665 0x1a1c34e4c2f886e) (w 0x25f41ab838c9863 0x309e06f8c269867 0x16242c1821f035d 0x151e2d48546986b)))) (q (q (q (w 0xde1c78037070d 0x117a61bc357070d 0xb243524c3981be 0x2cd659a827e9877) (w 0xe2261ec2230be9 0x42423b4c3f80ae 0x10fc19a4c4186d6 0x17a418686ba9887)) (q (w 0x311e1f685f6988b 0x1b0a624c0cd153d 0x2ecc2934c4b8a22 0x3136029835e9767) (w 0x16f41a087550f2d 0x11240f6802d189f 0x16e419d88f898a3 0x301e603852891f3))) (q (q (w 0x2cf4629c1990525 0x315639687290dce 0x315e1ec83d50ae9 0xc404c4bb39766) (w 0x67c15040318136 0x316628384748133 0x5e262dc6870d41 0x60c0e24c5d83d6)) (q (w 0xcf4068844c98bf 0x160c239858498c3 0x1362239c6610d4e 0x306a26cc4df0746) (w 0x1b4c34044df82a6 0x3196247868098c7 0x14ea633c4cf0f99 0x31ae2818c69881e))))) (q (q (q (q (w 0x51c0a282210119 0x31b61d484f90443 0x19ea637c5cd1281 0xf340404c718d8e) (w 0x25c04d81f30072 0xf361f883728073 0x2bda639c5af0c05 0x16bc5e64af78ce2)) (q (w 0x19a42f08b1098eb 0x4a615e81289623 0x157a4d5c2c91355 0x1645714c778b5a) (w 0x31e62df862295c7 0x19ea63dc0d90f99 0x165441e467b8d92 0x1be459f4c7d906a))) (q (q (w 0x31fe27089548df3 0x320657a82f3063d 0x1582602c6851809 0xffc1c54c8395da) (w 0x1b6c3a78340990b 0x20dc2c9883c990f 0x17040c4855c9913 0x160c2bf85849917)) (q (w 0x323e2a2855c991b 0x2bf2648c6c50cf1 0x40c3c44afd8446 0x10dc23d4c9381fa) (w 0x38406f8788992b 0x2a860d68aa0992f 0x6c264cc3f70be9 0x15146464c9b80c6)))) (q (q (q (w 0x34c2244c9d8cc6 0x32862e986ac993f 0x11621f3c94707cd 0x122c33e4947886e) (w 0x1af457e89ea9947 0x1af2652c3090d7e 0x2d445324ca78d92 0x12341a484589953)) (q (w 0x32b61ff86049957 0x15520d8c2150361 0x148a657c5410b1e 0x26fa658c4b909c6) (w 0xa541488b4d032e 0x103c61f8914937f 0x135422b84d70032 0x108429d4c3f86d6))) (q (q (w 0x12742244cb3890e 0x59c1474cb5892e 0xcac519428f82ca 0x16545c14cb7865a) (w 0x34c2254cb99102 0x25fa65dc329065a 0xb06192831f0582 0x25fe22580cd0fa5)) (q (w 0x225a65ec329065a 0x14dc3678cbf8d0a 0x330e2a286509983 0x14da662c6850c61) (w 0xfc22e4cc78daa 0x332e32a8cc988b2 0x333606681530225 0x1f4c6668cc710f9))))))) (q (q (q (q (q (q (w 0x332c43a80eb0272 0x12b423c80b1064e 0x331e25784ab0cca 0x331a667c1530a51) (w 0x130c5ce4cc78916 0x9fc1308bce99a3 0x32c0894cd384f6 0x32dc43c4cd582a6)) (q (w 0x3366668887499af 0xcb466dc2510c61 0x337e3428cdd865e 0x331e6638cd710b9) (w 0x32fa670c5e90d7d 0x32e444786310d9a 0x15d265fc32f065a 0x172c2f088850b22))) (q (q (w 0x18c434288970d72 0xcb41958cb9111e 0x18c2671c881065e 0x3306197832d1982) (w 0x335a672ccbd10e9 0x197422e8ce78902 0x12bc65e887516c2 0x121c2994ce98956)) (q (w 0xfc0714ceb8842 0x12bc22e84590156 0x28cc43c4ced8956 0x9440ae8cc099df) (w 0x211465d887519ce 0x217425584ad19d2 0x11e4319845c9983 0x196465f8ce299cf)))) (q (q (q (w 0x19ac4964ce98c66 0x33a42418cec99e3 0x32ec65b887510f2 0x12b4258826904a2) (w 0x12c6663889310ba 0x331e3428cf1112d 0x21e45b0865d16b5 0x12bc6688cb710ea)) (q (w 0x217425888450956 0x33ba258ccc110fa 0x2d6e196832b0906 0xcbc19485950aa5) (w 0x160a674c5af1983 0x19a42f58ced86ca 0xb16162827e99e3 0x1ae2679c18504f5))) (q (q (w 0x274267ac6690bc2 0x2f0a67bc32d0656 0xcac2374cf98cde 0x6d42c24cfb865a) (w 0x33fe28086be99fb 0x117a680c1831055 0x196c42f4d038692 0x341e123882a9a0b)) (q (w 0x632684c66f08f5 0x19bc49f4d0b83f6 0xb06160827a927f 0xb7451282331629) (w 0xb0644487fb0582 0xc9a679ccf31055 0x6144154d019a02 0x33a6674888e9a1b))))) (q (q (q (q (w 0x5741604d0f8dae 0x32fc66342c19a1e 0x138435086290d06 0x54c65b852310f2) (w 0x1f4c160887d0996 0x32fe440827f0592 0x21d466882c110f9 0x2dc4158cbf0cba)) (q (w 0x21746868d011102 0x32fe094827a8583 0x64c680c2470379 0x2e0c586888f1056) (w 0x2e0e440832b0b22 0x120c686ccd910f9 0x2e0c442893f090e 0x32fc05c80b119ae))) (q (q (w 0x2e40948cf28173 0x4a642e84b10582 0x196c09480b70501 0x217425882c10172) (w 0x2e628286be816f 0x2f45b0844b10e9 0x2de194832d016e 0x1afa094c3690719)) (q (w 0x211a160c5e70a26 0x32fe0658b8385aa 0x211442e8cf38fa6 0xdc61b40b7816e) (w 0x343e38a817a986f 0x9ba688c5930ae9 0x21e2689c0cb05aa 0x26ca68accb7090e)))) (q (q (q (w 0xd242af4d178a8a 0x199424284789a33 0x34760a989089a37 0x2f821e3c3c708bd) (w 0x195421b8c13090a 0xf1e1e3845c9827 0x335a5f0cbe108b9 0x32fc4228b611826)) (q (w 0x224c258885d0fa6 0x3242258cd0d016e 0x172c2ba4c138ca6 0x347e36a86809a1b) (w 0x335a690c48919dd 0x3482691c67d0cca 0x348a690c32d0656 0x224c2588d210cae))) (q (q (w 0x2112691c85d016e 0x337e42e8d2319be 0x2c1427e813f0d79 0x19dc31a863919ae) (w 0x225c363866110ba 0x2dc44984b119be 0x224c258885d1a42 0x19423c40b7816e)) (q (w 0x199433c44b188ea 0x21d465d88448cef 0x199433e8a8f0cae 0x199465146c78916) (w 0x21743638cd699bf 0x1ae461e86bc8d8f 0x34861a4855a987b 0x31ba124c2490c41)))))) (q (q (q (q (q (w 0x32dc42e4d2389d2 0x340e32c8d029a4b 0x117425a8c7f0a45 0x27da63fc483086e) (w 0x120c23e4d2782ae 0x17ec36c8cd110ea 0xd0c1c34d298a2a 0x143c00c841b1a57)) (q (w 0x21d42418955095a 0xdac694888f197a 0x349443c80b71112 0x12ac22e4d258d8e) (w 0x115416244af895e 0x89a162ca2503ba 0xe2a22ac8890ff6 0x19c0d0838f058a))) (q (q (w 0x102c44789a3129a 0x1ecc0ab852707fe 0x22243fd807308aa 0x38c22f42c59056) (w 0x64287895488ab 0x11541a180e3095e 0x21e421b88890906 0x5400682c5196e)) (q (w 0x1a1460a8878858b 0x9446718cdd196e 0x18d432e8659108a 0x292c23b47b38c66) (w 0x54c1b5848318fe 0x335c27087b30fa6 0x2dc66c87b3058a 0x217436388931a4a)))) (q (q (q (w 0x13fc2438954858b 0x21f465b88790f67 0x2de42e80b7058a 0x253a162c4ad132d) (w 0x345442e44ad8b9a 0x30562828538932f 0x31fe32d81850501 0x8d40de821b0645)) (q (w 0x20ac0c2895f144a 0x57444487fb0dae 0x28941118a0e99af 0x91c4af8af50646) (w 0x1b5c41588890ff6 0x171a4afc15d19ae 0x10ec68141ff83fe 0x335e2a28560941f))) (q (q (w 0x33bc21b8c3f08b1 0xcb4444832b16c2 0x135c32589c0987f 0xd2461f845b1a06) (w 0x222432d8cbd10ea 0x265e4af899710ba 0x220261fc5030a69 0x257e4af899719d2)) (q (w 0x12ca4cbccbb10e9 0x1afa66cc4f70d1e 0x3362671c3eb07da 0x33cc4224cd98872) (w 0x224a4afc85d12be 0x171a674c95f0d02 0x1b546744cef83fa 0x224c248895f1126))))) (q (q (q (q (w 0xcac235495f92be 0x132c3e94ce9865a 0x122c3328a7899e7 0x349620886209a2b) (w 0x148c34184e1198d 0x21e426581530d42 0x21744af887d196e 0x2f82694c7d3198f)) (q (w 0xbfc35e868f16b6 0xb54422865d086e 0x138465e88751a52 0x1f4c0a984cb0a46) (w 0x32dc43c88970cd6 0x34b642e895f10fa 0x3ac23f8061125d 0x34b405e8b610226))) (q (q (w 0x54c291884509c2 0x34a43e984cb05aa 0x32f443a8437016e 0x32dc43c88970cd6) (w 0x24be42e895f10fa 0x257c43e8cf30a45 0x34a60a987d299e7 0x257c43e84e119e6)) (q (w 0x257c694887c99e7 0x1f4c5268cc69a5b 0xcbc1968631049e 0x1a1466e88450cba) (w 0x32f443a885d125e 0x16b4683861e949b 0x14a434e85cb07fe 0x1f4c14584cb129e)))) (q (q (q (w 0x34b452680bd0226 0xcb449786850c62 0x21744af887d065e 0x21745ad89548c3f) (w 0xc9c43f882a925f 0x19744978b611686 0x33743188845049e 0x1b3444b868519e6)) (q (w 0x32dc43c84370c3e 0x217405b832f065a 0x14a205bccbd10ea 0x34a430fc1191352) (w 0x340c22c80bd096a 0x2d6c32c8349086e 0x334465b887510f2 0x21764af887d10ba))) (q (q (w 0x32e2497c4e10a4d 0x224c05b888f10ba 0xd241c340b78d8e 0x157a363c3630822) (w 0x6a40e0485d82e6 0x26a6261844692bf 0x30ca526c6170389 0xd244a34b4386d6)) (q (w 0x2d6e21e8478928f 0x192c2b08d0b0ab5 0x10841c84b618c72 0x331e0d381c09867) (w 0x177a668c66715a1 0x19b452e4cdd841a 0x3ac0c9893499e7 0x27442378b0d112e))))))))) (q (q (q (q (q (q (q (q (w 0x164405b832d0656 0x342e0d382a49a0f 0xa02694c24f04dd 0x1ae2696c25d0cb6) (w 0xcac5b54d2f89fa 0x7e40c64b6b865e 0x34c60c28d2c83f3 0x9944d98187064d)) (q (w 0x24cc4ba89770c9a 0x11bc4e880eb112e 0x2dc143832d0656 0x123443c887d1056) (w 0x225a672cce50906 0x274444280eb126e 0x21e443e8d0708de 0x21d44158483091a))) (q (q (w 0xcac6728881197a 0x70249bc0b7065a 0x243c1494ce580ee 0x11e41b88c429a0f) (w 0x17da621c66f08ee 0x97c13e4d338432 0x8cc4ad4d35830a 0x68c11a81c292b7)) (q (w 0x34e633882a09a6f 0x160a69dc42b08dd 0x125c1ce4d3d8cd2 0x19bc5e94d3f877e) (w 0x275633889d497a7 0x35062f086690b15 0x350e17182e512c9 0x66a6a2c0410319)))) (q (q (q (w 0x351e2ba8579041a 0x2c3a6a4c5450ff9 0x195c33b44138826 0x1b3c0ae8b1a961f) (w 0x10ec06f86ea9637 0x29be0548a6e9a97 0x353620784190031 0x353e07a890f0521)) (q (w 0x30ae47180131855 0x1a7c01586e91a7d 0x34fe13686a104de 0x354601e80330375) (w 0x31624a3c659128d 0x269262cc66b087a 0xb4c3504d538d0a 0x252626b89489aab))) (q (q (w 0x1a926abcd0f0e51 0xfec2fa4d5983d6 0x35641364225844a 0x14c2374d5985a6) (w 0x1e0a6adc0f90526 0x13a447b4d5d84c2 0x59c0b282929abf 0x195c65188029ac3)) (q (w 0x9fc05487829ac7 0x359e08187829acb 0x195c12e827f0152 0xb0c5894d698faa) (w 0x69c0ee87830a8e 0x20540b0817d034a 0x2c4e333865704ba 0x289404cc2f50131))))) (q (q (q (q (w 0x20540b087eb1ad2 0x28926b4c66704ba 0x199c6b48aff02c2 0x6145894d6b902a) (w 0x1f5413f827d0fd6 0x2be457f82a51ad6 0x199c32b825d1ad2 0x2be62d785548fab)) (q (w 0x21fa589c4b51359 0x25aa43fc65d01c2 0x120c617496b8212 0x35a62d78b78985f) (w 0x35926b5c1a50f05 0x27245da4d65966a 0x35b603481189393 0x7026b7c2f70509))) (q (q (w 0x359e6b381830066 0x2ce214dc0a90536 0x164c4058d718b5e 0x2cd440d84cf0cb6) (w 0x1f240e28a25048e 0x21fc0c180330ffe 0x67c0d38783101e 0x2a414d82a100c6)) (q (w 0x58c40a81611ade 0xa6e3ea881f04ba 0xa6c054829d1acd 0x35be0ab85269acf) (w 0x10843d4880709d2 0x91c30e83ff084a 0x16b42e585cd1036 0x5a40b28b790aee)))) (q (q (q (w 0x6146b9c80b0b22 0x19b441187d5103e 0x19c440786731006 0xbd44c34d758536) (w 0x35d413e8a251aef 0x18cc12e881502c2 0xa7a14dcd670536 0x60c0de4d67860e)) (q (w 0xa8408082170f06 0x19cc4b5819f15fe 0x2c46b54aff84ba 0xbbc16382850542) (w 0x18d40c1817d03ba 0x289413f827b0c66 0xa6c12e881502c2 0x203c6b988229ad7))) (q (q (w 0x2bfc69c8adf1006 0x34c46b582f5033e 0x1f5440f825d0536 0x1f560d58ac28537) (w 0x11b214dc29b0fd5 0x193c1404945928a 0x10dc2418d029587 0x2bae0c28aea95ff)) (q (w 0x2f0a6b0c0f51ac1 0x5f40de4bc38a8a 0x35ce10c89069ad7 0x358e33284651ac5) (w 0x2c926bac4e11539 0x35843f94d798daa 0x35ee4018d618536 0x13a43564d639ac6)))))) (q (q (q (q (q (w 0x1b244ee4d7d8d0a 0x360607a8d5e9aff 0x24426c1c4cb0a51 0x308c2be4d858986) (w 0x1afc35e85cb0c8e 0x308e335816902ca 0x289413e8ae11ab9 0x6f40e281a90346)) (q (w 0x30226aec81502c2 0xa3c3f94c098346 0x3ac23f4d878536 0x18c414984291b13) (w 0x1f24265852309c2 0xc6c0a7815d100e 0x208c3428d8705c2 0x5a40b381650bc2))) (q (q (w 0xda414d87f30cde 0x29240a987c89b0f 0x121c3ff84e1100e 0x359449f8bd308fe) (w 0x160c31b864d0c96 0x26646048a251b0e 0x19bc40a8161048e 0x16546b447ff86d2)) (q (w 0x201e6b1881f1016 0x35741a2823d0b8d 0x15140c2855d0ac2 0x1ffc40d88070cb6) (w 0x63a3ffcd7b0fd6 0xb6c69a418f8876 0x54408c4c098cb6 0x2bb457287829a6b)))) (q (q (q (w 0x71402c865b10be 0x584604895b037a 0x1ea23c1c185102a 0x2f43e480791a6a) (w 0x256c0e280690f06 0x20540b081851812 0x10b419f41618fd6 0xd7c3ac87510e72)) (q (w 0x15dc2bc85b907ba 0x1a143188b790aae 0x24002816702ca 0x204c3fb816902c6) (w 0x58440585911ac2 0x358c40f87ff101e 0x3ac2888c22800b 0x594147829305c2))) (q (q (w 0x203c6b0880302ce 0x1441186cd0ffe 0xa6c3f988071036 0xbcc562400582c2) (w 0x266408af5144a 0x143f782d50f91 0x1413687ee82c3 0x160b0816702c6)) (q (w 0x26da0b0c2f91339 0x43423841638cce 0x19641a4846082cb 0x5a62f38d2482cf) (w 0xa3e0d4836d0b11 0xa6e32a848f0cf5 0x156a3c1c17f0389 0x98c15047a9878a))))) (q (q (q (q (w 0x1fae2608b768f93 0xe1a3f7c2c90639 0x199c33c47f387fe 0x1ffe27485228fef) (w 0x200e210848d0a79 0x2f241ea862713a1 0x1f5633887d4900f 0x178433c863708e5)) (q (w 0x122c34044738d8a 0x202e2618a608d8b 0x17e2407c6531945 0x204e30d862307da) (w 0x117240ac3691a91 0xcbc3b9481b8cb2 0x1d9e19787668ee7 0x150a3b4c32f0ed1))) (q (q (w 0xcbc3b54543865e 0x7fe1e781fe8ed7 0x251a1e7c4371a35 0x19846bf481f8906) (w 0x11ce33484729047 0x2c323dac48d0f69 0x1644558485f8b22 0x26762c88bc4928f)) (q (w 0x328a562c6631919 0x19646554ae58cc6 0x2dde3308ca6961b 0x25aa5b2c65d16c9) (w 0x120c363496b8ce6 0x256631989588d8f 0x2eba5b6c58f16d9 0x6c0c74b798b22)))) (q (q (q (w 0x23e626688f8831f 0x20b2575c65b15d5 0xedc5ff482d801a 0x263668008975f) (w 0x2f2a5c0c5951701 0xe7c6014bc583c2 0x2ffe3368ca49797 0x39e073800f01d1)) (q (w 0x3a62c3863f0b15 0x20b22c3c6611825 0x13345d5458b80e6 0x2eae1db8bdc905b) (w 0x2f925d6c3b71759 0x1e43e24bdd899a 0x1cc44a4be5907e 0x2a45544c03907e))) (q (q (w 0x11ec4cf88989553 0xe7244ccaab0ce6 0x2da225bc4b70982 0x9c24cfc0050192) (w 0x146434b6982ee 0x308e07a88f69827 0x31523b8c7710f2d 0xa4c14881970556)) (q (w 0x108429c4c81800a 0x323607a8114990f 0x2f42623c219188d 0x12342994bd1919e) (w 0x3bc2364ca58842 0x1b6c2718431194f 0x1419f874f0e56 0x346e36b88c89957))))))) (q (q (q (q (q (q (w 0x349639c877f09e5 0x154a6aec89711d2 0x3846164d618b62 0x11841bb845c985b) (w 0x9641494d63985a 0x28342234d6581ee 0x132c3524d69899a 0x35fe2d78cae9af7)) (q (w 0x272e2d789cb159d 0x19a42c685a71545 0x4c00e87aa9547 0x147a6c3c7c10032) (w 0x18126c5c499093a 0x32826c6c203041a 0xbfc5574ca18c4e 0x363e0d38ade955f))) (q (q (w 0x11da24ec49d0869 0x310a6c8c05700b6 0x6c00784ff01fe 0x19bc1b48aa69b27) (w 0x1a2c27686ac9b2b 0x366648686ae9b2f 0x25926cdc75f06c1 0x367600284ed09de)) (q (w 0x367e31b864b08c1 0x368629383b70a45 0x1b6a55fc005157d 0x1436f46db800a) (w 0x26f600289bc8dbf 0x1b82374c0050dd1 0x1437346e1800a 0x1cb6002872c8dcf)))) (q (q (q (w 0x1ca2397c0050e5d 0x143724729800a 0x1c9600287248dcb 0x2ec20e5c0050395) (w 0x143804bb1800a 0x259600289648e03 0x2f02393c0050e4d 0x140054bc1800a)) (q (w 0x2e960028ba48017 0x2cf23a3c0050e8d 0x1462a4b3d800a 0x26fe00289be98ab) (w 0x34fa6a1c0051a85 0x146ab4d3f800a 0x19f43318868800b 0x1c840ce4d5792c2))) (q (q (w 0x16444344da38dce 0x345c4584da590ce 0x1b9c3964da7915e 0x36ae2a28a2c9b53) (w 0x18726d6c5f90c39 0x1bb26d7c1fb03de 0x1c5a6d8c06f0db6 0x1c7c0cd4db38dce)) (q (w 0x122c4b04db58e52 0x4c00c87a49b6f 0xe726dcc8c3003a 0x18b42bb4dbb8dd2) (w 0x274a6dfc2931b7b 0x11e26e0c19705ca 0x370e21f86730202 0x37160e180350379))))) (q (q (q (q (w 0x371e06980cb0fad 0x134a50cc16d1431 0x15926e4c72b0eee 0x1596136826f0056) (w 0x25944a7820d13a5 0xb3426684bd1a86 0xf5c3004dcb85a6 0x16226e6c5d30d5a)) (q (w 0x373e33781a906e2 0x374627384e30ec9 0xa8c4ecc19f13b1 0x21da6e9c667053e) (w 0x29824ecc29f13b2 0x1b0a06cc4cf01b2 0x19c46854dd58612 0x116c01983889a17))) (q (q (w 0x3842304dd78696 0x3d41484dd98cba 0x21b26eec2511bb7 0x37866ee8ddf85ee) (w 0x378e2d485a71589 0x378c6f2c4911185 0x1632189c3130d02 0x91c41d4de3834e)) (q (w 0x16546f4c8e31bcf 0x169c21086189bd7 0x19c46d54ded8b4a 0x37c626184489bdf) (w 0x16a42d286591a41 0x37ce27482a69a43 0x233a6fac2d50fc5 0xddc2af4df79a42)))) (q (q (q (w 0x169c2c28583036a 0x3a26fcc5a90b4a 0x15742ad81b506ee 0x16942d38df90c66) (w 0x37ac467883b0b52 0x33e46f088b486ef 0x378617085a90b4e 0x21b2516c6711459)) (q (w 0x9f450b824f1bb6 0x37e61ac80e89bd7 0xa5431781931466 0x37ee2d380f50522) (w 0x25ec33884510ca1 0x19742d485ab04ba 0x2f443168af89bfb 0x37ac690829102e6))) (q (q (w 0xebc32e88b501ea 0xb8424183a50756 0x378442a8dfd10da 0xddc1878de711c6) (w 0x33f2189c31311ce 0x160a1bbc5a90b4e 0x2f3c67ec58500ce 0x190c327826108be)) (q (w 0x16a42d3827b04fe 0x169c67e4de78cba 0x37ae3218cfd8b52 0x22d21bbc3771075) (w 0x9f41bb866f1bf6 0x1d3432e82e11bd6 0xc4c6f380df01c2 0xdde6f08855061e)))))) (q (q (q (q (q (w 0x19c40d68ab50b19 0x1d341bb886d04ba 0xc4c6f380e101be 0x215418785a90b4e) (w 0x2bc3a643139bc2 0x16ac59a827f0ca2 0x169c2c243778b52 0x2a243f14de78b52)) (q (w 0x9ec05e8cf9116a 0xa1c6f381af036a 0x22942d481d90b4e 0x2154187831319fa) (w 0x69c41d4cfd9bc2 0x33f667e8dde9bcf 0x2f46efca9f0fc5 0x1d943ad83609bd7))) (q (q (w 0x22d42158dea9bf7 0x33f4319866f04fe 0x22946f08855061e 0x169c67c430f8626) (w 0x376c45a43138b52 0x93c12e886d0626 0xb846f08855061e 0x18cc3218b34861f)) (q (w 0x33f655f86ae8627 0x37a26edc5931bd1 0xc3c46c82e1095a 0x31ca187c2ff11d6) (w 0x34c08a4c738b9a 0x157c19c844c9bc3 0x203e332880e9bd3 0x37ae1d783a509b9)))) (q (q (q (w 0x25926fecd7d1169 0x198435d4dff8b6e 0x326c1514e018d92 0x1aac14a4c9b8542) (w 0x230c36780b89c07 0x169c2d786070816 0xeac1228d870452 0x91c47183a5075e)) (q (w 0x38044738ddb1076 0x2e62d585a7061e 0x380647b8d211149 0x138445a886d01ea) (w 0x1aec35f866b0cda 0x38162d585a7119e 0x16ac703c66b1895 0x2f40b34e098b4e))) (q (q (w 0x21b407a8e0b8226 0x1904335866d116a 0x229429384e10d86 0x55c29484b50986) (w 0x38143678db90816 0xebc1d582451b0e 0x20ec12388e3074a 0x233c2d585a7061e)) (q (w 0x55c29440b98172 0x122c6fe8db89c0b 0xeac1d286810922 0x14e26fec5cd075e) (w 0x230c690815d1bd6 0x16bc1ff840b119e 0x2a74583892b09c2 0x37f447386850b9a))))) (q (q (q (q (w 0x10dc33986509bd7 0x197412e85a90b56 0x239c6ed8dea9c1b 0x238c05c88eb1bfa) (w 0xeac1228d87048e 0x8a441d83a5075e 0x13a40ab85229bb7 0x229445a8db90986)) (q (w 0x239c690880f0daa 0xe942c78593119e 0x18126f5c3af0756 0xe9436a8db90816) (w 0x37ac2e683af0756 0x2cac01782749bfb 0x13c4488894b0d36 0x34c65a87390efe))) (q (q (w 0x348457588a510aa 0x16bc2da8405119e 0x145454e8b071256 0x37ac6fe88e70db2) (w 0x173444485a50b36 0xc5447588e30d0a 0x91c6c380b91bb6 0xe94114883b048a)) (q (w 0x230a05cc3af0756 0x16a42d38ac51af2 0x14ea202c0b911b2 0xa440ae86ab195a) (w 0x2f4431784e10b2a 0x22946908a3308e2 0xebc1d583a51a76 0x19a435d4aeb81ea)))) (q (q (q (w 0x914046810a995b 0xc3c1d581d9035e 0x17c031814a9b0f 0x17e270815d1b0e) (w 0xd6407481931a0e 0x8a443680f515d6 0x23ac2d48cf9116a 0xc3c05c88d9195a)) (q (w 0x37b447185ab0b4e 0x1612202c40511ce 0x1014575c6711bce 0x2e446c85a70b52) (w 0x169c2d48aea880b 0x379e05c88d91bb7 0x341c23881931bf1 0x13a46f3886d01ea))) (q (q (w 0x33e445a84051b72 0xe941d583af0b52 0x2e446c8cad11d6 0xe962d585a7061e) (w 0x13a41d7c0f51a0d 0x160c0c9866f116a 0x10162d485a701d2 0x230a575caeb10d9)) (q (w 0x34ec27488a5091a 0x22d457580f508e2 0x23ac2d4835919f2 0x16ac2d3830f195a) (w 0x230a575c0b911b2 0x3d42028d0700be 0x19c4337886d116a 0x2bac07485830326)))))))) (q (q (q (q (q (q (q (w 0x32b447585a9074a 0x169c18780b911b2 0x1ba46cd405f8b56 0xaa41ac8a3e874b) (w 0xd6452d886c880b 0x16142c18193034e 0x169c2d48cf9116a 0x341c2708d86947f)) (q (w 0x3d418c81930352 0x20ec51f867110da 0x16a467c88b500be 0x296e05c88d90b4e) (w 0x11c404684e10215 0x296c074835906da 0x3d4122831903b2 0x20ec51f867110da))) (q (q (w 0x33e445a805f061e 0x2e446c85a70b52 0x35142ad405f8756 0x10cc31840b98aba) (w 0xc3e3b386308217 0x2a0a18cc4b50a51 0x138452e43ab8592 0xcca52dc5a70b56)) (q (w 0x36ea52ec03f0156 0x254c2ae4aeb87ae 0x16940ed81d9119e 0x169c5164cad8b52) (w 0xbb45194a2d8b52 0x19c46f142ed81ea 0x1b0a6a2c5a90b4e 0x361e2d385ab09fa)))) (q (q (q (w 0xa826cdc5050d85 0x196c6564de384ba 0xac0bc4cad919e 0x79c0f685549bcf) (w 0x16ac3358d2e9bd7 0x133c3f14d2f8b4e 0x37f62c78c729bdb 0xaa2707c63b0541)) (q (w 0x1862708c2e101d6 0x3e456046198d96 0x1c543944ac186ba 0x12f434e4e1382f2) (w 0x190c13e4e158d0e 0x13fc23a4e178c66 0x386e397879e9c33 0x1a7a70ec5d112c9))) (q (q (w 0x348c45a4e1f8d0a 0x3886330866511d6 0x9444528a6b0fc5 0x277433c88550caa) (w 0x16a456288d91c42 0x169c02f861b11c6 0x38863408de50b4a 0x388e2d784c30d39)) (q (w 0x186c4718653119e 0x23ac34285a500be 0x195445285a713ce 0x388443686670cf2) (w 0x236233cc6811bca 0x16a42d38ac51a46 0x1b2447586d311c6 0x379633c86d51186))))) (q (q (q (q (w 0x233a710cd530fc5 0x2294261880f143a 0x1a146f288b5151e 0x1b4c47186d51186) (w 0x19e633c86c911d6 0x712655c02f1955 0x12e455f4de582e6 0x389e17084ac9c4b)) (q (w 0x147a714c4cb0fc5 0x16c44b24e2b89d2 0x169c30d45b18b66 0x3152716c05f0b4a) (w 0x238a717c0cf0182 0xbdc1914e2d9c5a 0x55c71485289c63 0x18741ff84250f82))) (q (q (w 0x230c2d285a700be 0x154a3e0c8e30dae 0x26b2471c55718ba 0x36ea62ec2c91c52) (w 0x94c1364e298182 0x13ac2eb86ac9c67 0x9c4067833e9c6b 0x1f047164e379462)) (q (w 0x13fc24085348f83 0x38e61ae885e9c5b 0x19fa71dc20d0e5d 0x121c29a467f890e) (w 0x16d4266869c9c7b 0x39060a987e29c7f 0x361a6cdc30b1b35 0x125c34e4d878cd6)))) (q (q (q (w 0x4344884e438d0e 0x381c45a4e4591ee 0x16ac2618a491c8a 0x12e459f4e478b4e) (w 0x1ba2724c5230a4e 0x1942725c0ef01e6 0x1a7a726c8550cba 0x2362727c689059a)) (q (w 0x19e44738593145a 0x2592728c83b0f82 0x16ac6cd4e5383c6 0x23ac6cdc66d0b4e) (w 0x20ec51688d918de 0x236272ac7c11186 0x1f042d38a9d01d2 0x320272bc6270326))) (q (q (w 0x155430181e3005e 0x233c2d78acf1702 0x23642c98e010ae6 0x10cc72b88eb1546) (w 0x64c1ac86270c56 0x341c238846d121e 0x74c72a886d01ea 0x16a42cd81db1032)) (q (w 0x19e447387c11112 0x32062db8d4283c7 0x395646c866f147d 0x396641d8685153a) (w 0x23ac3e081e3116a 0x22d446182e11b0e 0x28fc41d4d8783c6 0x93c1288e4c9cb7)))))) (q (q (q (q (q (w 0x10dc53a80eb0522 0x158a726c5a90b56 0x397646789530cb6 0x34be47586cf1a5d) (w 0x78c45a88c3054e 0x33e446c41e39b0e 0x239c2d485a70b26 0x64c5914d878cf2)) (q (w 0x18944a2857701d6 0x376c46c8a9d0b9a 0x180272fc7c11ca2 0x1c8c59f860503ca) (w 0x8240298db50336 0x1a2c34685770aea 0x236454e85cd0c4a 0x397c45a86731cb6))) (q (q (w 0x394414388890b36 0x32aa6dac7c103c6 0x2ac42a9857500a6 0x22242cd8b790a82) (w 0xcfa2a9c67911ce 0x2e040178bb5138a 0x233c2d78541195e 0xba43a187511a42)) (q (w 0xa1c4738a2d11b2 0x78c3e08679114a 0x36d44758e471076 0x2922174c1e305c2) (w 0x78a3a8c4c31c8a 0x12e44e449c59c82 0x148c2938da11766 0x32bc5c0802f138a)))) (q (q (q (w 0x348446785af0a82 0x376c46c8751114a 0x78c444859b116a 0x271633c88e70f82) (w 0x19b44e282f91895 0x16ac17482a711d6 0x131c2a942e98b4e 0xd6c46785af0d3a)) (q (w 0x2a8c46c8e010ae6 0xd643138e5711d6 0x341c238846d0326 0x20640e9875101ea) (w 0x1f040f185a903b6 0x27ca0f1c2e910da 0x39643e042e98592 0x23aa2a9c1e3116a))) (q (q (w 0x16ac17085531c0e 0x154e0f188b50b4e 0xa9c47582ff1c11 0x78e0f188b50aa6) (w 0x361c4528c231169 0x3944467886d1a42 0x1f0433c88e70b2a 0x3343f141e383c6)) (q (w 0x23ac3368a5a8aa7 0x12452b481989d2 0x272607a89c58096 0xd641ae8d4511b1) (w 0x30c0688d3b0dd2 0x27ce41d8889021a 0x16bc4168e430739 0x34c469d88cf07b6))))) (q (q (q (q (w 0x166c05e810d13e6 0x1f040f1883b1112 0x20b645a842b1bbe 0x2fe42d783391cb9) (w 0x76c0ec84971c86 0x78c41d85a90b4a 0xacc09049f38f82 0x2d3412c82b3814e)) (q (w 0x9c1ce870b0dd2 0x244464684cd1392 0xf6c2a98a9f1296 0x20b443680f51466) (w 0x10ac0f188890b36 0x23aa416c8b513e6 0x1b843b28d9b09de 0x21b407780f3004e))) (q (q (w 0x24240898119099a 0x20b42a9894b1222 0x78c444859b13e6 0x154e42a88b51186) (w 0xb2446781731395 0x9744bd8d310502 0x1c72416c7c11076 0xba418d4a2d8e4a)) (q (w 0x22242cd82e11a86 0xba634287c100be 0xa542ea80530339 0xba417684ad129e) (w 0x22242cd839d0e46 0x78c27684ef0f82 0x9fc1708b3285d3 0x25dc3a64a5b8636)))) (q (q (q (w 0x974416887f01be 0x1f8a3a6c65d1076 0x16d434f869d0262 0x53c3e0868505d2) (w 0x1b3c5fe482d81ea 0x1d34436882d11d6 0x230c0f184e10b4e 0xb242da869e905b)) (q (w 0x1a140ae8a5b05d2 0xba607a87c100be 0x254e1648acf12a5 0xb8413f8281121a) (w 0x1b3c60f86bf0c86 0x44c05e82e911d6 0x20b43a6886d01ea 0x21542a988a50cba))) (q (q (w 0x20ec0ed81d90b4e 0x22d446181e309c2 0xb7c18d42e98f82 0xedc30042df85ee) (w 0x350a1dbc5b50d3a 0x13b435583b714ee 0x22242cd868509de 0x154e6ee87c103c6)) (q (w 0x154c47586cf0d7d 0x154e4368ddd05c2 0x76c0e9815d05bd 0xba413488c300be) (w 0x169c45a82e90aa6 0x74e46181e309c2 0x1ce216fc3ab0fc5 0x174c278877f1c7e))))))) (q (q (q (q (q (q (w 0xb7c18d82e10d5e 0x17c444859b13e6 0xba634287c103c6 0x12b4726866f11b1) (w 0x16bc6f6869c8757 0xb7c1bb865b119e 0x3834339896b114a 0x20ec34287c104ba)) (q (w 0x230c0ae82e885bf 0xb245678df685d3 0x17c170815d0636 0x22941d586850f82) (w 0x138416f886d05d2 0x119446187c103c6 0x74c4618d2f03a6 0xba60838a7485bf))) (q (q (w 0x206a1bbca2d0339 0x9bc46784b5017a 0xeae3e08acf0d42 0xb7c42a8a850fc5) (w 0x19cc17445538d0a 0x230c0f184e105d3 0x37d41d5474d914a 0x10dc3a6886d04a2)) (q (w 0x1a142a988a50902 0xb7c42a81d31186 0x74e46181d31a5e 0x17c1708c5d0639) (w 0x19e428a86a70db2 0x395216fc7c10bf6 0x13a445a82df095a 0x1f040e981e31076)))) (q (q (q (w 0x1464508831a85bf 0x254c14043ab829e 0xeac08980bd04fe 0x18cc02f81db03b2) (w 0x23ac2d586c30c86 0x169c0f184e105be 0x17e41d81d30f82 0x76659f85b50c01)) (q (w 0xbac3a1874b0e72 0xa4c51982090ae6 0x17c31486270d12 0xb84361866911b2) (w 0x22242cd85a70b56 0xb7c47587c109c2 0x21b407a84e309ce 0x76e0f181d31032))) (q (q (w 0x76c48682ff00bd 0x78c40c886d01ea 0x17e16f88eb03a6 0x76e45a866b172d) (w 0x16ac16f88eb00be 0x17e0f184e10b4e 0x1d1c42380c11a7d 0x139c444859b14ee)) (q (w 0x94414981990412 0x21b433588b501ea 0x1b0c33488d90cda 0x16ac0f184e105c2) (w 0x215471088eb0b4e 0xeae0e987c100be 0x1ce439284c71ab1 0xeac34482eb0e86))))) (q (q (q (q (w 0x139c27182930412 0x21b445a825101ea 0x23ac361866d0cd6 0x169c2d582e11c42) (w 0x78c27088890b36 0x74e02f885503a6 0xeae2d385ab19e5 0xeac4368ddd03b5)) (q (w 0x21540e982df11d6 0x13842d385ab00be 0x18cc4eb405f83c6 0x22940698a3f1296) (w 0x21546c38d21116a 0x165446c88cf195a 0x16a42d2805f0b26 0x19e447387c11076))) (q (q (w 0x74e2158d6880bf 0x15ea0edc3790abd 0x64c14a41e38326 0xde6312857685bf) (w 0x25921d5c5cd153a 0x131c60c45538972 0x1696271839c8b37 0x15da2d3c1991581)) (q (w 0xe222d4c2090422 0x1840a245ab87fe 0xf841eb860480c3 0x1ba41ae846e8cf3) (w 0x126c318474d9c96 0x1dfe1ee89408937 0x1f323e0c4ef08d6 0x12f462d47e39512)))) (q (q (q (w 0x206e2dd869e9033 0x1f8c416c0cd0f99 0x1fa44a887d08fc7 0x215656f87e89077) (w 0x139c0898e4b096d 0x21b621584490a32 0xbaa444c32912fd 0x54415948a58e86)) (q (w 0x1ba40378b4d04b2 0x27241ce870b0de6 0x323465a83bb067a 0xf6c224844b1212) (w 0x3d447b842b1466 0x350c6f5881a8567 0x1a2434f46f389da 0x206e30088e08e17))) (q (q (w 0x304a45ac3bb1825 0x9c59548c3804e 0x233e237811507b6 0x21b428c80270231) (w 0x21b6215844b0892 0xeec47b8cb5119d 0x236621584490896 0x35a2473c18b0f11)) (q (w 0x24e442d48eb8c52 0x25fe34d827492a7 0xb9a098c13104e9 0x250415382ab0422) (w 0x96a4f9c9ad13af 0x74c1ce425b8dce 0x28b627684ef0d0a 0xd8412a85411989)))))) (q (q (q (q (q (w 0x11bc08a804b0dd2 0xe743b28e4b0eb6 0x32d422483bb09de 0x10ac069844b067a) (w 0xe743a582e6867b 0x10841c34a3f8422 0x2a8e1088ab094b7 0x772560c1ad0b11)) (q (w 0xa9417782f502da 0x18c2599c05f0546 0x276a5cbc5a30b42 0x1a2c1ce4bb58b3a) (w 0x1a3415586b097fb 0x17842a28d3c9833 0x1d3c1ad8542983f 0x1a6431883411656))) (q (q (w 0x12f43b245438776 0xb347194c4b899a 0x112445a844a98b7 0x317615a8630916b) (w 0x7e241dc83b0f9d 0x5b4150403b8076 0x15145f541f982de 0xbe435e4beb8cd2)) (q (w 0x3dc5a54cab8cda 0x32b62a2855a9697 0x772179c05f05e5 0x17c48e41dd80be) (w 0x284e02f8a12923b 0x270230ac05f0c29 0x17c51249c180be 0x2b2e02f8aca944b)))) (q (q (q (w 0xc2256ac05f15a9 0x17c56b430980be 0x2c5602f8b1495af 0x2a52182c05f0609) (w 0x17c43b4a9580be 0x4e02f801290ef 0x90254cc05f1531 0x17c00c424180be)) (q (w 0x7602f801c8033 0x89a5fdc05f17f5 0x17c60e422780be 0x2602f8008983b) (w 0x2f8a588c05f1621 0x17c5ff4be380be 0x256e02f895a97ff 0x374a662c05f1a99))) (q (q (w 0x17c6ea4d2180be 0x286602f8a189a5f 0x18c202fc05f13b1 0x2fac40849d98512) (w 0x5b44068825103a 0x2e463448b909a7f 0x35164328ba91189 0xc6a6a6c6d715a9)) (q (w 0x4c3fa4d878452 0x36d6081829e9b37 0x1a926e9cadf0f41 0x375659c8ab7956e) (w 0x20244268d451191 0x376e2f0886e9a8b 0x152a16ccdeb05b1 0x1b945c4454b8d2e))))) (q (q (q (q (w 0x4c00e87a08d2f 0x10642078b709713 0xcec3a6839c9bbf 0x11242238b9d0186) (w 0x236a5cec42b18c2 0x37b643488111752 0xe226fac25d1b1d 0x37d43e84df780f2)) (q (w 0x79c0bc4e019bda 0x38042d78b8d0d4a 0x33419d87650e2a 0x31842248447173a) (w 0x9a4270842b1112 0x38063f184e309ce 0x21540d38b9d11bd 0x21cc6c2825d019a))) (q (q (w 0x138c27387e31c02 0x38062f48a2490ab 0x18b412b82d90d41 0xe746ad87410c52) (w 0x2e74519833b1bf6 0x2dc43680cd088e 0x139c2718855050e 0x20ea3a0c2690856)) (q (w 0x2156066826901d6 0x24cc6fa8ddb0d7d 0xf6c42a846e90db 0x1124223833b1a4a) (w 0x66a42ac42b1112 0x1b9c12d8721038e 0x150448f857706ba 0x83471c825a9113)))) (q (q (q (w 0x1e7c44485df038e 0x318422480a10e9a 0x2862a0842b0c62 0x2820e3c2471c61) (w 0x21b2050ca1d04d2 0x9a46a28ded0d9e 0xe6424f80a1143a 0x2862708855072e)) (q (w 0x244412dc0cd0fd1 0x2863a087e30142 0xc8c18f82db12b5 0x2a8a1ccc2ff0d9e) (w 0x16ec4df872d0512 0x95c39e82d90d46 0xd7431886db0dce 0x3d414380b70a82))) (q (q (w 0x1b3c36688c48bbf 0x91c40e8a248d47 0x1a8c191831f0466 0x45c14a814f05c2) (w 0x177c1d289c900a6 0x3d414380b704d2 0x30c0668a3318c2 0x1fa450e842b0892)) (q (w 0xcec1ed8d25093e 0x11242238a33019a 0x1d040508287016e 0x11ba050c7e30856) (w 0x9ac35243a586b2 0x177e4fd8d84893f 0x28605089fb1221 0x375239ecc9f10b5)))))))))) (q (q (q (q (q (w 0x9446ad47418b5e 0x91c57a8b1490ab 0x380418e486d8dae 0x26fe16e82f29113) (w 0xc7a551c323064a 0x8cc11e8a2505e6 0x127c59c4aa39546 0x61432d8c82893f)) (q (w 0x2e7406687dc973b 0x1f8c21589a90672 0x2842158449017a 0x26a60ae87da8143) (w 0x1f6c36787cb1545 0x1f6a5cec0cd1352 0x2e743f14d45819a 0x2892050c0a104b6))) (q (q (w 0x2844884b9d833e 0x37562e082f28143 0x366e00e80191b35 0x1572050c0a113f5) (w 0x24426edc1810b82 0x17042af40a18142 0x5b46e94ded8302 0x6c0b78011002e)) (q (w 0x17e185805e9ba7 0x2ca633682f91651 0x37d6009801d0f11 0x3382622cc450609) (w 0x259c3614e01861a 0x210a703c64904be 0x3746a34e0981a6 0x3886314826c9c1b)))) (q (q (q (w 0x672718ca451221 0x34c4264e338ae2 0x38fe71086a09c73 0x39060b7816b0501) (w 0x320a722c5410aad 0x130c0504c83830a 0xf6c51987d09c8f 0x2dc24b842b1a4a)) (q (w 0x180a726c0a1099a 0x133c7264e518d36 0x335a726ce470142 0x395e32d8e55830a) (w 0x24e41ed80eb1a75 0x97424b87d31a4a 0x391c05084cf099a 0x13346924e479c9a))) (q (q (w 0xf6c05084970986 0x133c3e74a439486 0x391e72380a11c9b 0x77272cc06b022d) (w 0x29f272dc235047e 0x236272ec0a10986 0x32aa159c2b301ea 0x1f4436789390c92)) (q (w 0x1384215846f01d6 0x125c2668d2507b6 0x32ec72e85150142 0x391e05084cf1c8e) (w 0x391c14380b71485 0x38ce71986309487 0x391e32d8185142d 0xc06183830103b9))))) (q (q (q (q (w 0x28652189e90141 0x46429380690b55 0x16ae0aa87cc860f 0x4c00e8019003d) (w 0x290e05088f693d3 0x20ec72ec0cd1221 0x20ea521ca4301d6 0x290c47b80eb099e)) (q (w 0x20ee0508c230142 0x1f42521c6870945 0x38c67188e5f899e 0x1f6a730c6e11895) (w 0x15343184a8b9516 0x153613782710d32 0x398e075893312e9 0x9c42a6802f0a85))) (q (q (w 0x1f422a1c32b04de 0x12f42a1824f1cc6 0x23dc2258449163a 0x20ec069842b0142) (w 0x308c050842b08d6 0x646fa45438142 0x20ee00c8b888a9b 0x150c05087511191)) (q (w 0x2e2654b87e88ea3 0x289413e81b516e9 0x574142819f0c66 0x23dc07589331646) (w 0x21cc412885b04ba 0x1fa26fac8411846 0x37d42158e65963a 0x2862a180a10ea2)))) (q (q (q (w 0x342c2a1c64d0ff9 0x37d6104819c8ea3 0xe725a5cd651696 0x2d746d08e4b07aa) (w 0x13a408680d10a4e 0x13a447b8d658656 0x361421580a113a2 0x399e3fe87a29b43)) (q (w 0xbdc734c1a71a71 0x291412e8e6b8fbe 0x10ac1958a2d0e9a 0x1f8c54b80d10186) (w 0x392c5164e6d8142 0x344736846f197a 0x1f7265ec0a10856 0x18b414a86f318fe))) (q (q (w 0x1ba46ad8053049e 0x2a5c51980c301a2 0x2f43f1842b01ea 0x13bc65e8cb7145a) (w 0x1bce050868503a6 0x150425682ab05b1 0x1b0473587dd159e 0x1f2c6a6825d1a62)) (q (w 0x26a434287db0fa2 0xca43b0873f0fc6 0x74c277842b0896 0x28454484ed0d0a) (w 0x5b3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(4,1148550408278655136),(5,207993875794555023565875363844),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(24,7674638256168252850309),(27,118761216065669),(28,66800826099900788803485832),(29,98967322140813),(47,9408663730893022838934),(48,8191250673024153862279),(65,936845490254913671),(66,1071961176664227985),(76,1107986125593895081),(80,4649124500410815144021),(91,1491011),(92,73753182891143742128226472),(108,46733271146525),(110,468430992672219143),(115,14228553877),(116,130857387475110),(133,549493036447842323),(148,1040450275608395912),(152,3431333108283651366932),(176,9445881516147703357600),(177,16711852215),(178,423386198426525717),(179,1031445275242807444),(180,1153061708514320560),(188,1315079681447600132),(189,1315106069726666756),(198,810742502202318980),(199,972894629648466067),(200,1026919682631049348),(205,1324087980348203014),(206,1324114368627269638),(215,819750800968704134),(216,1035925232349929606),(217,1035927981531652230),(227,1153054008040300704),(229,1806001728584532012),(233,67076048461901),(236,8275502925988131246486228057038914),(237,1062975419496824969),(238,102266259734690),(241,752161617890566214),(252,135252682399907),(255,16108069005),(258,69822679752751),(261,30239925592079),(263,990910679573176468),(272,67102983767830900373586054),(274,131957436235919),(275,140749636386961),(288,102266460979345),(292,9445818464105330450577),(301,139646433140757),(317,103366241058964),(322,1107989974220185750),(327,1108012517094137991),(333,17114800341),(335,104465886920854),(339,8523595838),(345,3911101603527679991828),(352,1153061708514320574),(354,9445746396066468855963),(364,2018418907734962219064738372480378702924251156),(367,91813382119446),(372,1013431976379195575),(374,47833453936695),(377,140200551743650),(384,105015642783906),(386,77380661402821424854696098),(387,65289300052602024003633172),(388,1148522920622260386),(391,14647264289761727758386),(393,135802303979653),(396,121502545084448),(403,80273342496835),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(414,314468810239376570185897492533),(415,1459212463857246212),(416,1459221259950268420),(427,1026937276964839556),(431,1468220762757849094),(432,1468229558850871302),(441,1035945575865442438),(443,32040297616812779986280454),(444,554003234286264358),(460,9408852887025174724768),(462,15053020595190753755202),(464,923326993851793540),(466,109407246106646),(467,932334193106534532),(469,4685981958661636603942),(470,986377388634980484),(471,51682885427238),(472,119860593524899),(475,549501284328996941),(483,9002984002601856114836),(486,1035950524204638342),(487,1121518367436087446),(499,38387453479846891496267846),(514,609126650398519927660924878935),(521,1071978770998018193),(538,14757800630218742456338),(554,604180029024783603212443861124),(557,990910679573102740),(561,34088551882774),(569,140204444623079),(571,999917878962077846),(574,140202229817479),(589,441403896880578610),(590,14757823148216879308818),(591,3984965149814021333013),(598,69826572509246),(599,9002997515050206584980),(600,9076798002144061571207),(603,123314344747336099095494722),(620,15034196180),(623,6510329885),(658,1004356049392238624),(673,1040440377856123049),(675,15436906723),(677,4021845122763840856114),(678,119860593524904),(681,2150175606465101769137225524953132),(687,129757741613220),(690,247607957346947703477347958790),(703,1121523314164293729),(707,140204444623077),(709,1040456870329131143),(717,53331481591825),(722,1010191112170186332089059213378),(723,468430991934283783),(724,468430992672546863),(725,92365486563345),(728,2292182188181463838263381710028846),(734,13429734148748914294828),(739,131957301805228),(740,130307430383788),(750,13503521126143398363182),(751,98962556772437),(760,1144046262788341966),(761,1144046262788341934),(762,1080995317645164718),(763,1144046262788145326),(764,1144045712428351662),(778,77682671420237203461447816),(780,9408924975959790854352),(783,7969876198701979140116),(827,140754200461527),(828,508963938873499696),(829,140204444647640),(831,1013430876867526816),(832,17181909208),(841,74357940935341590908985522),(842,139654822838458),(843,32038784983802034472189980),(849,141304357847136),(863,1153061708313116862),(864,1080925488924999700),(866,17181909207),(867,1085493418707820751),(872,16712081633),(877,1751936540138848260),(878,436895898602283028),(879,1769950938648330244),(880,1787965337157812228),(881,104466222547089),(882,1751958533056086060),(883,1823994134176776196),(884,1842008532686258180),(885,7748447747163028619411),(888,3252489),(889,448170868138529172266330791957),(891,3285261),(892,81304430810679363213336642),(893,572010485097168925),(894,3186967),(895,3252503),(896,25994340335139282386731012),(897,3350807),(898,3219739),(900,3318043),(901,7248248891),(902,3318049),(903,3350817),(905,3219749),(906,3252517),(908,3350821),(909,3186983),(911,3252519),(913,3350823),(914,1769972931565568044),(915,262462330902642123870004674578),(916,1783483730447679532),(917,14352044320389790793794),(918,1819512527466643500),(919,1842030525603495980),(922,3285297),(924,14499618272979467206722),(925,14794766178158820032578),(926,9371756706652786171986),(928,6678387949557095637084),(931,4649056922774018572332),(933,3350847),(934,123616465476733269268643844),(936,1040440377856041110),(937,3252549),(938,3318085),(941,3252551),(942,3318087),(944,14942340130748496445506),(945,14647120165776485146642),(946,14610298737421724516418),(947,218259904036963),(948,224307217989731),(949,216060880781411),(952,2990417),(953,222108194734179),(954,3252585),(957,3318109),(959,69825297244231),(960,3318111),(961,792728653515522181),(963,80273342496875),(964,92368775725188),(965,1026900988382969956),(966,954843394345042004),(967,1143994578694602878),(969,1080944183911415920),(974,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,1008886589873487968),(980,9003042556543770403012),(981,657604719426961424),(985,15101255815),(986,1085493419378909320),(992,69824827506767),(996,1107989974488637606),(1002,1071983720276615343),(1009,11275001941),(1013,508960089911697440),(1015,140750240481341),(1017,118760544960593),(1018,810728206269186100),(1019,140754200461495),(1020,1117012568181407864),(1022,1040455772025577641),(1023,572010485164728352),(1025,9445818456959310536864),(1027,4685909891720273322016),(1029,436895897126084628),(1031,16711983319),(1033,77380624486822979638263982),(1034,1040457422433869993),(1036,6107603004),(1037,8854932610720404930640),(1039,125908847091925),(1041,17114800309),(1046,11274985493),(1053,981897982156128310),(1059,32989040254996),(1066,391858251249393671),(1070,129757741613093),(1071,544992186539229222),(1078,8892344052961307279520),(1083,9408663734191759048854),(1085,8855473082259450224692),(1087,959366238378991749),(1089,8855464075059792781364),(1091,9372026978707803414633),(1092,633902378027522241662937333922),(1093,8855464076159304409142),(1094,8855464092651978825812),(1096,1080990362527146085),(1098,1116972980930379896),(1100,534855084039823469914153320502),(1106,1765480327390117934),(1114,247613700556306142509884555268),(1121,30225949706249592599814150),(1127,144296340851476987808024374821576117501972),(1132,32040223960462316294815764),(1137,88255422209552704338296836),(1139,8449424029661579591814),(1141,46734747738163),(1145,463924093772251215),(1146,8855473083358559150134),(1147,51682885672982),(1148,6778691661),(1149,69825297276990),(1150,9408852908468805959840),(1151,46733271162933),(1152,9408812373322977894598),(1153,3837386676579804168214),(1154,46732801212438),(1155,130857387319462),(1156,47832447057940),(1157,1153061708313116883),(1158,67624126308374),(1159,51682885394454),(1160,50583374045204),(1161,9408839395470833500310),(1162,123709488226454),(1163,1112492474335928453),(1164,9002984002601855647877),(1165,972894631594729605),(1166,12819202210),(1167,495453140528439366),(1168,977380083239649332),(1169,136350247354464),(1170,12950091770787864870978),(1171,74357940935341591244529842),(1172,140202833838296),(1173,4464621033075656753200),(1174,1153061709118619870),(1175,122602056712224),(1176,54432134520902),(1177,12818825270),(1178,140200014823574),(1179,14563614787),(1180,140200014921878),(1181,1108012517094514854),(1182,968378385771675798),(1183,1040450275608510614),(1184,8523726942),(1185,9076811512942943682710),(1186,572017632124526614),(1187,544996034964398118),(1188,9003024536647971258573),(1189,47834460618772),(1190,99517413531784),(1191,8523726910),(1192,140200014946454),(1193,6752319076777224814644),(1194,122060287959175),(1195,8412724170455587283040),(1196,135802303979668),(1197,102266461036706),(1198,30240126828564),(1199,1040424433662099591),(1200,136905573990583),(1201,1099004218328064164),(1202,262470492037476332793191841836),(1203,9408924976506190790818),(1204,136904298913973),(1205,968374537145360519),(1206,9999482902),(1207,1098995419684708499),(1208,1153054008510218409),(1209,968383332164452484),(1210,1148522370866495638),(1211,12282306695),(1212,1107989974219931795),(1213,1098981675453816980),(1214,118761014739080),(1215,490943490231140372),(1216,1108004270019068039),(1217,69822808711137822655037572),(1218,1071983718196240553),(1219,855784546259771542),(1220,1153054011597529264),(1221,572019281996062800),(1222,135252212596886),(1223,132502493888648),(1224,11342733448),(1225,69825498669118),(1226,116010759012502),(1227,14227628085),(1228,127005405552775),(1229,1144045712428294318),(1230,544992186538844167),(1231,1823994134915096582),(1232,9445818464102981640328),(1233,132502493905032),(1234,67076719288349),(1235,62129185718332),(1236,10805313564),(1237,14832607354),(1238,8523579452),(1239,9076770979996205498463),(1240,4169432590551452655684),(1241,125909249728676),(1242,16711999701),(1243,16712122581),(1244,13540387581146570522690),(1245,2271904730338006202848682145497134),(1246,262468981064678267941168398340),(1247,1148522921024987298),(1248,9003092097790079762628),(1249,1080994216388403336),(1250,391843405627465735),(1251,32989040255012),(1252,47832446869511),(1253,508963939275997220),(1254,12684574828),(1255,1121496924677243028),(1256,572010484829143110),(1257,34088551882790),(1258,75566866777478066511241399),(1259,1432214506800914486),(1260,4501446951832817950759),(1261,8523710556),(1262,140754200477877),(1263,140754200461543),(1264,1080989267109191734),(1265,1153054011731607725),(1266,77380144857956366622785709),(1267,1153061708783009975),(1268,119860593524764),(1269,1148555905367113890),(1270,51682885550135),(1271,572010484829044791),(1272,136903761657940),(1273,1432214506801168438),(1274,10133700628),(1275,508960090515308561),(1276,140750106255527),(1277,12080291861),(1278,140754200477925),(1279,15905800284),(1280,9003042556540749824092),(1281,59379802611732),(1282,59380138156052),(1283,59380138156085),(1284,62128917282833),(1285,414377898519330836),(1286,67076383940677),(1287,1031443076219043987),(1288,12684574812),(1289,604184562976222496840935071894),(1290,81919790981188),(1291,1098981675453816996),(1292,1040433780048076967),(1293,46732935602212),(1294,67077793423452),(1295,67623992074260),(1296,7248511027),(1297,554002134774620228),(1298,103915996954786),(1299,6174695484),(1300,9003042556543501705380),(1301,131948912222229),(1302,123315119551120691188899906),(1303,1098977826827509908),(1304,46732801359908),(1305,47834259308599),(1306,436900846605959197),(1307,53332622934045),(1308,53332622876701),(1309,50583374045237),(1310,53332153114677),(1311,2251609936497372893390938420232246),(1312,69826572492892),(1313,423388948615282714),(1314,100061262823445),(1315,122602056810528),(1316,53332622876704),(1317,10134659104),(1318,8892398111549998530696),(1319,9408965512754617868478),(1320,30240126844950),(1321,6174507059),(1322,136905574113496),(1323,391851654179504150),(1324,1031448573777313925),(1325,1085491219751551172),(1326,7342691439533838475398),(1327,29139205685253),(1328,50581561843732),(1329,11275083869),(1330,1144031964371361887),(1331,75566940623001156706558099),(1332,1148553160883421371),(1333,46732801359901),(1334,963817604961968178),(1335,999887088206897294),(1336,81919790981202),(1337,67076719550524),(1338,9076811516241478590614),(1339,67077793030189),(1340,136905708208309),(1341,136903761657952),(1342,123151745523797),(1343,123151745196053),(1344,9002984003701568995476),(1345,69824693108765),(1346,67075913981981),(1347,486445941139071012),(1348,47834460299284),(1349,1008859098928291893),(1350,1153054011731583152),(1351,16711868629),(1352,495453140528291910),(1353,4058752127208035762198),(1354,9445588749185166082193),(1355,5839167517),(1356,9445881487009235861649),(1357,7674638264415596716168),(1358,572024230469492830),(1359,46734747344916),(1360,9187519006128649724039),(1361,9445881483161414942880),(1362,74357239914028594649227462),(1363,9076811514592278274246),(1364,9076770979995400183955),(1365,972895730301067411),(1366,1148555359034204343),(1367,1153061709118619873),(1368,495453140528439334),(1369,136905708437729),(1370,1107994922022486151),(1371,815232903663026213),(1372,633893310382804295846721093836),(1373,614092010897345138692159750264),(1374,1144046262788087982),(1375,314470321470415540720478142508),(1376,9076838540037124972679),(1377,1098994319703179412),(1378,1121527164602957921),(1379,554003234286264390),(1380,9445746396616225038496),(1381,1153054008375787680),(1382,9445746394417134698656),(1383,67077793423420),(1384,136905708314840),(1385,136904701681880),(1386,9445818433866948690080),(1387,140750106149009),(1388,1108012517093335079),(1389,1040435979809603759),(1390,896273507364388902),(1391,140200014921894),(1392,103366240837765),(1393,1108012517093875847),(1394,136905574113495),(1395,77681158607051135227404424),(1396,124807187701924),(1397,2150170653798360943369593620054020),(1398,124806717800596),(1399,1153054011731746992),(1400,1148548762367180966),(1401,9408852906269715513494),(1402,1153054007906115744),(1403,1040432131183132807),(1404,508963939276308516),(1405,1031423832416747653),(1406,1108016912255041711),(1407,125908511531156),(1408,1040435979809628310),(1409,1040450275138142343),(1410,9408852906269715611798),(1411,4685981960860727042096),(1412,1107986125593821247),(1413,999899734335553686),(1414,1031448024491663570),(1415,140754200223925),(1416,1148550411634221218),(1417,14832099388),(1418,1153045211477541026),(1419,14228299911),(1420,1099010815599329485),(1421,140202833797282),(1422,46734747541533),(1423,12685050031),(1424,1108016365720871110),(1425,12282282134),(1426,17181909217),(1427,972891881875767367),(1428,77380661380303427321823394),(1429,262473514794756239832709087236),(1430,136905574113505),(1431,9408924972111030050985),(1432,131400163344446),(1433,1107986125593870486),(1434,1098981675319574661),(1435,1747442840008957956),(1436,486445941139406884),(1437,53332018757661),(1438,1787965339640979460),(1439,123314603042287727034376258),(1440,62129588469808),(1441,68916741679864182729662596),(1442,968371786755506323),(1443,1116994974048518160),(1444,490942942623146004),(1445,10847144930335655092230),(1446,4161200147),(1447,135254360121522),(1448,14429905077),(1449,1117010917235556406),(1450,123314529255310332684501058),(1451,10805764116),(1452,53332421550148),(1453,9076798003793396162710),(1454,572010485097603104),(1455,9408947481861890392262),(1456,8449559153044570308740),(1457,1148536666665402575),(1458,8117540287063797440645),(1459,1117015317564457080),(1460,454892702778163205),(1461,572019282063188035),(1462,572019281996062790),(1463,1148550408748531872),(1464,1144034165945630846),(1465,277330608654923736974124138512),(1466,103366375375008),(1467,1148555360644874430),(1468,544994935452770340),(1469,118210855485468),(1470,4685981960860727042128),(1471,76774722469722402436710526),(1472,544997684097597508),(1473,30240126771220),(1474,53332018855968),(1475,69826572492860),(1476,139646433157205),(1477,74962256262172072322924704),(1478,4169432590551452655652),(1479,876636),(1480,53881573171255),(1481,6174507067),(1482,6174498845),(1483,7181320242),(1484,1117010915222388856),(1485,69827176046639),(1486,6973693518111164391586),(1487,9999482888),(1488,72539681652918763341316112),(1489,127008492937429),(1490,3099395315889445421062),(1491,1108007568553975958),(1492,9408924967160140701858),(1493,468429892288651341),(1494,57181383303245),(1495,67076987953229),(1496,262473817100029646078455365636),(1497,3837386691975785865248),(1498,8523702364),(1499,9445881516150924902576),(1500,486445941273698372),(1501,1513271053555212304),(1502,1153061704957354160),(1503,8523702366),(1504,3431436709216217350150),(1505,1108016365720871127),(1506,57181383041069),(1507,1085476375001964680),(1508,572024229395554336),(1509,15034196175),(1510,486445941139210300),(1511,108312969494662),(1512,1026940575633997924),(1513,127008023158934),(1514,968378385771700374),(1515,9076766462650871070886),(1516,972895730300346391),(1517,9076798002144061317270),(1518,5704917069),(1519,69826370846779),(1520,73752740119740881854677140),(1521,8043748802220791185540),(1522,136348636741648),(1523,2271899778577775274351287710793772),(1524,15053047628335000698926),(1525,1148550411634647206),(1526,9076883578784056795311),(1527,981902380337037398),(1528,12684615772),(1529,136347495702621),(1530,9408947493957323702462),(1531,7969952820926124441736),(1532,50583642480708),(1533,9408947495606255190178),(1534,123315119627687931564097602),(1535,77380661294713593589498018),(1536,1040450275608494216),(1537,1116972981131706488),(1538,4685945928214611927122),(1539,53332488609824),(1540,125906632220841),(1541,633902378211998707191070949538),(1542,122408425186410819356295234),(1543,119688342092277903713206338),(1544,1004420928631717972),(1545,30225949706249592599789572),(1546,9445881507354093682848),(1547,140202162446514),(1548,69825297096763),(1549,53332622442525),(1550,132503634845858),(1551,1148550411634647238),(1552,134153036538019),(1553,51682885673015),(1554,74357461301979076122427542),(1555,959366236432547868),(1556,1153038064986783760),(1557,1080983771162443888),(1558,7859209291242790887558),(1559,118211795656837),(1560,7248511067),(1561,1085491219751534728),(1562,74357461319984127709347974),(1563,8412688191693260423366),(1564,73752444949314404689027219),(1565,12684460124),(1566,633902378359595187678180262094),(1567,8302025743848535875744),(1568,999917878961954951),(1569,69823657410009289765077124),(1570,633902378359595188227398795426),(1571,1144046262788169905),(1572,5704925213),(1573,14610298739071461736514),(1574,1468220762757849127),(1575,33853944789819434383802372),(1576,2271899776764091374508365482336317),(1577,463901001544548359),(1578,17614360195764928077450771906454241284),(1579,468430992672694351),(1580,1148538315999994054),(1581,3959857188),(1582,441397847687389234),(1583,815248300919816325),(1584,55531511914501),(1585,16712081624),(1586,17181909205),(1587,11275051093),(1588,9445746397715736682656),(1589,1153045214162182304),(1590,68010157747887788702957702),(1591,69826572509278),(1592,1148554810553540824),(1593,4685981958661636661296),(1594,508963939276062780),(1595,125907236061293),(1596,9445818459157528420528),(1597,92364681420821),(1598,1080989266169765993),(1600,21103786615273720540303786547010330679),(1601,9003042540049216643220),(1602,108864805601361),(1603,9445818456959444811936),(1604,1080990365681393769),(1605,9003096601389706944685),(1606,47832446959624),(1607,1099008066954502308),(1608,1148554810687914225),(1609,100616589467780),(1610,9076770979996407218326),(1611,959366237707739270),(1612,1080995317645303982),(1613,74357424264358147099312296),(1614,1121527164602982497),(1615,50583239802933),(1616,572019281391935567),(1617,136905708437719),(1618,9445818456959444811989),(1619,51682885648403),(1620,9371770247693338419295),(1621,1153061709118423223),(1622,1099008066954502340),(1623,508966138433806372),(1624,53332421566496),(1625,9445818456959444770976),(1626,52232909922324),(1627,5839020087),(1628,125352446664771),(1629,5704802357),(1631,3691421725),(1632,544997684567384131),(1633,75566940623003906559590578),(1634,123709689569415),(1635,1040432130579267720),(1636,9003002018649834406021),(1637,9187469459386929922181),(1638,53332018438166),(1639,53332488618013),(1640,136904567357623),(1641,9002898420463094104198),(1642,53329870954518),(1643,1099005318040944804),(1644,9408852908469007327386),(1645,549493036112338997),(1646,13503584177088541343783),(1647,16712106199),(1648,9445881516150320775343),(1649,1153061706366836926),(1650,92919873962117),(1651,549711876332749477534313398420),(1652,6308945987),(1653,9445818456959444811991),(1654,1108016365720846543),(1655,131957301805245),(1656,140203236540623),(1657,1148555359906676919),(1658,9445881521099398504670),(1659,69825498636355),(1660,130857387704535),(1661,5839020054),(1662,2576168108166508387948204992708652),(1663,9445881514501254799550),(1664,132502493905060),(1665,1031443076219551892),(1666,1031423831812767891),(1667,423386197419933718),(1668,8523368657784919343254),(1669,1040432131183288470),(1670,1076417492459208774),(1671,1787984030600568836),(1672,4464621033075656900678),(1673,3557179421),(1674,16711868597),(1675,127008962683044),(1676,129757741752484),(1677,1157564758385213536),(1678,436896996301971476),(1679,16711950552),(1680,75262642858011976906588310),(1681,572019281996030039),(1682,311992929976338370547801489474),(1683,62128917299217),(1684,98410317651988),(1685,972894631460708550),(1686,1031424932129833108),(1687,631424986976139917556459077794),(1689,1144046262788145329),(1690,15944260919304),(1691,1085494515534733448),(1692,1040435979809603750),(1693,47834460635158),(1694,1148548762367180998),(1695,734156016010969188),(1696,1148550411634393254),(1697,2576128490155799620174094440783916),(1698,123151745458197),(1699,88859885128367218314625030),(1700,1040457421293019305),(1701,959366236768223379),(1702,8892344054061624213664),(1703,51682885484599),(1704,792726454291046533),(1705,69825498357789),(1706,67076383744045),(1707,1121530462130192438),(1708,50581092057133),(1709,391858251249369095),(1710,76771438557433324471173196),(1711,572010484829167638),(1712,4169432590551519699012),(1713,604181237950603219490953248902),(1714,314468810091766587698750611477),(1715,100617059352726),(1716,67075914219597),(1717,815248301188522150),(1718,9194176532),(1719,53332622835729),(1720,508963939276259364),(1721,1040429932092973222),(1722,1004372544080191591),(1723,100617059377302),(1724,2040033),(1725,59380137951261),(1726,69826371133527),(1727,62129320009764),(1728,572010484829167671),(1729,53331682918429),(1730,53332153114644),(1731,104466222415921),(1732,9076798001593970114583),(1733,53332421533776),(1734,508963937866604583),(1735,1148544910854865065),(1736,999917878961578119),(1737,1040455223477985427),(1738,1040455223679320279),(1739,69826371084375),(1740,572017629976780822),(1741,981897982156111924),(1742,2576128491667288936085707345477676),(1743,1022438075987951764),(1744,4464589504579327680597),(1745,30830043577577798159613956),(1746,8486529194685113376822),(1747,7896165820435117408342),(1748,262463237744553761983627837444),(1749,9076870067985376010409),(1750,628946386445504106124769886382),(1751,1085498366040055973),(1752,2435051291319650533380),(1753,1319590975911280644),(1754,104465886920839),(1755,136905573982391),(1756,1008926177124515936),(1757,262470492037476332790507159556),(1758,495453140528029734),(1759,4058752127205888016406),(1760,572013781216305199),(1761,999917878961954963),(1762,96768366002309),(1763,14227513365),(1764,2150173130585465956269840052797468),(1765,2576128491062752248309297376059445),(1766,4686022496006420889679),(1767,1040455773166313607),(1768,119687567288493311217205314),(1769,17114095670),(1770,9408924975409564999842),(1771,8117540287063663362181),(1772,8117526774614708363397),(1773,9003096601389706879145),(1774,47832917008437),(1775,1144038015041675390),(1776,46732801130504),(1777,1107989974220185766),(1778,96768365756453),(1779,1315079681447600149),(1780,8707894617271704395796),(1781,468429893160902701),(1782,1085493417432424617),(1783,1071983720276615337),(1784,53332018872340),(1785,69825498636350),(1786,1324114369768120326),(1787,7969930297429825233041),(1788,130857387212871),(1789,262474119257666047147430658054),(1790,572019281996062768),(1791,2292182188181057955849465059819566),(1792,1153061708514443439),(1793,4685972946511357853718),(1794,53332488618001),(1795,5172623588276476207135381280620706),(1796,819754093932625941),(1797,8449599694789077630998),(1798,88859885128367218314625047),(1799,1108020211259728038),(1800,9076622340864583655447),(1801,32038674276312695781498884),(1802,7248502869),(1803,135802303979684),(1804,9076811512942943682758),(1805,1652879341253935148),(1806,18777597050402363529304283675741339692),(1807,8523710524),(1808,67623992074276),(1809,549501283724959829),(1810,2576140873485902440565880637571116),(1811,105011884204135),(1812,2150158270771006118239077111218180),(1813,572010485164728400),(1814,8302025743299115614368),(1815,17614360195764928077464284904494039061),(1816,100061397295158),(1817,727945618362887658983301373958),(1818,572024229798355023),(1819,11953832471272177942564),(1820,1008905279020638229),(1821,15089936610131060293671),(1822,8302034753247283642528),(1823,50581561843748),(1824,134152566628500),(1825,7248535643),(1826,468430992873914404),(1827,1031427681043259561),(1828,123314603042287727302688800),(1829,1842020080779714564),(1830,98962288320564),(1831,7248240693),(1832,4169459613798215688240),(1833,2150158270771006118243477641109550),(1834,9003051565391419973801),(1835,1040457421158785193),(1836,17593662578695),(1837,1085469776657326242),(1838,50583374045213),(1839,100061799948342),(1840,262471398990104467993576652804),(1841,9408663734188671156247),(1842,1143983580289581109),(1843,559608746337332327986616107110),(1844,1040435979809603753),(1845,824256599685906460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721055,get4 s2721055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dd43ee822918e5 0x2a400f473f9c8e 0x256c0cf8b231aa2 0x39ac39f82db144a) (w 0x353412e89770d82 0xb643ed87d10f96 0x36844d4842b0fc6 0xacc05086f31512)) (q (w 0x10ac379844b0652 0xb6454b87ce85b3 0x1b060ae886485b3 0x38ca379c1a51b69) (w 0xa4414986a905ca 0x1d1462589f28e7f 0xcac04f80d10dc2 0x1ab41ee88f700a2))) (q (q (w 0x10ac050846b0d0a 0x1dca04fc2d91846 0xac42a586310ada 0x1a143568c190e16) (w 0x18c42b68dfa8563 0xf741948a3e8a97 0x15b6215846b0d5a 0xac42b6828b0a95)) (q (w 0xca402883dd0ec2 0x12f4225846b0d5a 0xa9c48888f7099a 0x27c050842b0d0a) (w 0x396c0e1409f85b2 0x30244ad81c48517 0x2a243e742d9830a 0x15b60d289a28a97)))) (q (q (q (w 0x1c2e07e81030f49 0x27ce06180d10dd1 0x1a7a51fc3371ccd 0x17543574c7398ee) (w 0x10ac4fd844a98ef 0x352455e8daa98ff 0x5b45914cbd8ce2 0xdfc131828a9a63)) (q (w 0xa2e0d387511a16 0x31fa6a8c1eb04d9 0x1f7a63fc09f04d2 0x1dcc318824f1a16) (w 0x28419e809e8ee7 0x74c21580eb119e 0x111419484ed0d0a 0x175430148cf8142))) (q (q (w 0x18b46a387729b43 0x401784691c6e 0x233c19e834111b2 0x1c8c3b0842b163a) (w 0x13bc0e9872b0e9e 0xca4516844509da 0x28404f8c7f0d0a 0x1dce215809f193e)) (q (w 0x9c017813114bd 0x27c19e88d91c96 0x13b41dd839d088a 0x1f4419480a109de) (w 0x27c2158773193e 0x2c743e6413198fe 0x4c6098809f0856 0x398219ecc7b0891))))) (q (q (q (q (w 0x112c22380c701b6 0x1d0c15882e6888b 0x74c25e87390ec2 0xf7422282110d0a) (w 0x32ec23580511282 0x36c6d442b18856 0x11246aa8c19018e 0x14410882b1135a)) (q (w 0x32ec47b846b1282 0x2842158685054e 0x2042063c131013e 0xb9a06dc16f1a16) (w 0x6f2098c7250e86 0x1d42158cdc50322 0x5ec13844459306 0x1dce0f3817a8ea3))) (q (q (w 0xb846c348cf84de 0x18c42b8836091b3 0xa4439086a90eba 0x13bc234873f0526) (w 0xeec0178dba8e7f 0x3dc4fd844b04e2 0x13b4277873f08de 0x215412882690142)) (q (w 0x31c14380b70856 0x327c0638c23013e 0x1f8204fc09f0856 0x15dc46b40a1899e) (w 0x16842cf8193034e 0x1674050869c818f 0x208204fc09f0b46 0x2860b587f1139e)))) (q (q (q (w 0x1f9a07bcabd0b09 0x7fc021473f819a 0x20861a681870abe 0x10ac47b8d6508d5) (w 0xc045ce82a090ab 0x195c13f8a2f04ba 0x97405e873f0cce 0x1a5a050c0bd0142)) (q (w 0x260e10888f783da 0x2892050c0a113f5 0x27c05049cf8132 0x27c54487e68143) (w 0x130c3ff4a2d8142 0x10ac6f887da945f 0x199c2158ab3153e 0x28b651680a10cae))) (q (q (w 0x5224e7c25d139d 0x5fc6724c7b844a 0x88c1458abc98ff 0xa7c48387fd0cfa) (w 0xa2e33382a50c9a 0x152a672cc7f0fe9 0xe2a050c0a1145a 0x133c34e454b86e6)) (q (w 0x17962f28584945b 0x1f9c215873f153d 0x222435f4d65813e 0x1fe2444c6cd048e) (w 0x4946364dab8a06 0x36d639f844898db 0x10ac6da84c50fcd 0x38ce10c81ba9b6b)))))) (q (q (q (q (q (w 0x2b1a71bc4cf0fcd 0x288c50e4ac78b9a 0x39863708dd09447 0xe726d0cb9b1b41) (w 0x35e46b24e6793e6 0x257e039895e9cd7 0x10ac4328a451be1 0x97c0be81dc9cdb)) (q (w 0x33f2737c27f04f6 0x2a7c3ed4cfd9a86 0x357c738cd450856 0x39ac0508e6d01ea) (w 0x3614411825a8143 0x35940508e6b1ce2 0x359602581168143 0x33be2ae834519dd))) (q (q (w 0x1b4431f8e170ac2 0x2ace0c286571566 0x151472a83830c29 0x65c2bb46158cae) (w 0x16d46ff4e558ba2 0x320c68283309bff 0x16ec6ce4c839c82 0x39b625688509cd7)) (q (w 0x28404f8d7910b1 0x2dde17f8b769ce7 0x28473985df1099 0x18603280608143) (w 0xc122efc20d0d5d 0x8d45774c0b9816 0xd142af42358bd2 0x19846484e738b7e)))) (q (q (q (w 0x1a1454287e69923 0x2c743f34e7591e2 0x27c0508e778856 0x39ee2e580e89cf3) (w 0x39f60a582250d85 0x39fe0c3834d0abd 0x3a06319863f0ac1 0x241a741ca6b0fc9)) (q (w 0x69c685829f0d6e 0x2ad655a83329a17 0x6ca742c0490af1 0x7140e08e87842a) (w 0x3a2e0c982929d13 0x28404f86cf1ce9 0x2a143ed4e758daa 0x231c36488c90d0a))) (q (q (w 0x2a16050809f1cea 0x1d1a73ac2d50fcd 0x3a3e1498e8d8412 0x354c3f24e919bba) (w 0x28451e8a849d27 0x3a563348c7a950b 0x188a74bc41d0a79 0x3a545574e998836)) (q (w 0x338c3fc868f058a 0x57429b853b0786 0x3a5617f85050d7e 0x277a74dc6530fed) (w 0xb4c7464e9d8ca6 0x279c0cf8c989d3f 0x18ec31a8adf1956 0x5ac0b681bc9933))))) (q (q (q (q (w 0x1ff41bf81c29d43 0x2c945454ea3834e 0x2a160508e79150a 0x1fdc31d8d8f1931) (w 0x34c6f88a849517 0x36ea542c0a10856 0x36a2592c35d06b6 0xd6473d4da98332)) (q (w 0x32f4111829e9b77 0x392a73cc1a71bde 0x3a96089811900da 0x193413185e503b9) (w 0x3a9e33883010552 0x2a4a754c6430175 0x2b5a755c0f306ba 0xe942c14ad78592))) (q (q (w 0x3ab64f984b6874b 0x1582757c49110c9 0x1622758c34d0316 0x98c69c4eb380c6) (w 0x26444ad81c29d6b 0x23142ca88bc9d6f 0x3aee2f685849d73 0x3af61a6818719ad)) (q (w 0x162210cc2190be9 0x95445a4ebf81ee 0x91c75048b59976 0x3b060a781129d43) (w 0x23fa761c591106d 0x214a3b9ca1b0ee6 0xbdc0fc4cdb99b6 0x23442c988ca9d8b)))) (q (q (q (w 0x3a9e0758ea69d8f 0x19a40ee8a191d75 0x8ee11d8a9a9d77 0x186a54dc5e319d9) (w 0x36ea676c21f042a 0x142c2a64ec98326 0x3b3627c8c2a9d97 0x3872767c5ed0fa9)) (q (w 0x121c6ca4e1d8b9e 0x2f0e3378bc29b2b 0x2aba5e0c3bb1781 0x196c7584aaf8d9e) (w 0x2fb63388bec9d63 0x2c1a4dec32d1379 0xca46094ed18b26 0x34be3368d2e9827))) (q (q (w 0x230a612c66f1849 0x1b340b048c38656 0x31b600a8c6c82c3 0x2a2a410c0771041) (w 0x1b2c11a4a8b8d92 0x39be6108e6e846b 0x22626b1c65d1ac5 0xca45954899850e)) (q (w 0x37ee1958dfa9657 0x320a703c6431c0d 0x16746ff4c838cb6 0x16c62ce85b09bff) (w 0x3a52592c32b1649 0x167c70e4e958d9e 0x398e1438e629c3b 0x2f7a003c0071695))))))) (q (q (q (q (q (q (w 0x12c4614b4b85c6 0x36616a80d89187 0x21b25efc16f1c0d 0x1a9c731486d82ba) (w 0x1d062ca87409c0f 0x2102731c6d11065 0xb843594c7198e2 0x3a432685cb0552)) (q (w 0x18f432482a89da7 0x36ae27c8daa9dab 0x3b5e20c840f0025 0x3b6608b80690715) (w 0x20d276dc0cd0f95 0x2efc42a4ec39d86 0x20b4224485589d2 0x30fe2078c3e9dbb))) (q (q (w 0x3b7e31f864d0545 0x279672d89e51d75 0x237a72dc3591a75 0x2142770c8d50b22) (w 0x22fa771c84f0b22 0x3b4c2c4495792ae 0x2744236835901d6 0x11aa769c4e90ce2)) (q (w 0x40c3c745698ad2 0x20342c888109dcb 0x20942f08af09dcf 0xcda578c16d02e2) (w 0x3ba600c801d0026 0x1f92448c8911d8d 0x3aea763c7dd0b2a 0xc2469c864d04c6)))) (q (q (q (w 0x16544064ebb834e 0x88c65e4eeb903a 0x215c2c98850997b 0x3bbe2c987e49ddb) (w 0x116a778c4f71855 0xd5452c8ef3807a 0x3bde0a987cc9deb 0xaa2403c8070a4d)) (q (w 0x8443724ef9849e 0x7ac0f086069df7 0x342c06d828a83c3 0x64206dc1a70ace) (w 0xa2e0de8dc503f6 0x251210bc21703b9 0x61c52c4d0b8b96 0x101277fc5451dfb))) (q (q (w 0xb842e580e9120e 0x3b4c31388fb0d5a 0x1ff2202c67109d2 0x37ba769c3370666) (w 0x7dc0ee4cbd997a 0x10c434584a29e03 0xb443964f0389da 0x1c1409042cb8596)) (q (w 0xb460d384048243 0xbb2782c25304dd 0x3d46cc85cb1bf2 0x368a16fc0f505be) (w 0x2e5c3924df98866 0x6746d1871d0866 0x944e481e70556 0xa4c64688470412))))) (q (q (q (q (w 0x2dc128895d1bba 0x25125cbc0f5050e 0x27bc6838ec99d92 0x11b41728df89e0f) (w 0xa1c05b8d4f1a0e 0x3d47834df981ea 0x54c3f34f0789d2 0x3c2e02984709e13)) (q (w 0xcc207cc0f90526 0xd3c1d88019003a 0xb44413434f86aa 0x341c7858df885a3) (w 0x36c3fb435581ea 0x1fde1288e8a81b7 0x13b46fcc43108d9 0xf041f680189e17))) (q (q (w 0x2fa63978be89e1b 0x3352787c0cb1211 0x193c1504f1181ea 0x5f413e4f138c82) (w 0x3c5e31789d09e2b 0x33d278cc0cb0231 0x53c4b64f1b89ee 0xb0617f82c092db)) (q (w 0x38a78ec5f50d7d 0xec419a4f1f8152 0x1054281853a9e43 0x3c96171872c9e47) (w 0x2592765c5131d95 0x13242944f27841a 0x308661087f08993 0x3ca612780eb12e9)))) (q (q (q (w 0x247a264c4070991 0x23a2795c5cf06b6 0x13a44034f2d977e 0x1ab410885dc900f) (w 0x3cbe31388fb0bbb 0x11ac23680511bf5 0x3cc632585629bf7 0x3b661ac84691db1)) (q (w 0x1eac799c2450375 0x148c25d8b3e9e6b 0x17346cb44bb8a4e 0x16742cf881a9e6f) (w 0x1e39180069037 0x3ce606780c10dd1 0xe2a79dc75d0e41 0x119c2ba4f3d8692))) (q (q (w 0x1dc3c94f3f8c56 0x3f47724f4180e6 0x9401385589dcb 0x33b667689a29e87) (w 0x3d16683856b08e1 0xcd2777ceef0fbd 0x40c19b4f478026 0x5ac0b889b29e93)) (q (w 0x3adc1778eb49e97 0xe4402d83869d6b 0x200e0ae88029e9b 0x1aa66cc86a913b1) (w 0x4a56ec19315b9 0x11c27a7c4110836 0x329a7a8c0f306ba 0x2dac44744338866)))))) (q (q (q (q (q (w 0x2a4c146857a994f 0x3d5635584709ea7 0x3d5e07a82ed1526 0x1b8a778c5011de1) (w 0x190414746e3848a 0x19c46f1428f8c96 0x38cc4834de3834e 0xcc450c81dd15c6)) (q (w 0x97e321826104be 0x286634682e30d61 0x87c2c083f30be9 0x1afc3238ed508fe) (w 0x11d2719c66d0d7a 0x363a7acc4fd090e 0x191c7ac45438a86 0x228a7adc673155a))) (q (q (w 0x2e3c25a84c3103e 0xda42a188389ebb 0x235c43588b311d2 0x238411f83088a87) (w 0x164c15088391b8a 0x205c2be85750326 0xa5c7afc5a10b3e 0x238214bc6cb0d7a)) (q (w 0x16842cf82971a22 0x12c43c3847506b2 0x2c1427e8dc30ce6 0xa5c3248f5e852f) (w 0x12c43c3847506b2 0xa5e27e8dc30ce6 0x21ac14b864f182d 0x41c4354297890e)))) (q (q (q (w 0x38457d4c179166 0x20e406389349a23 0x3d74466859110d6 0x150c14b88c1182e) (w 0x1a02063c8b311d2 0x150e24582978d92 0x22cc06388e511d2 0x4c00e8786818f)) (q (w 0x120423a4c178032 0x178c5904f5d886e 0x3d7e31c84749643 0xa8a7b0c1b50639) (w 0x168c35782e1020e 0x15f27b1c6730b3e 0x69c23f88d706b2 0x3d8c14f864f0326))) (q (q (w 0xb8433985a11072 0x13842cf85a30d5e 0x31c3538f2d020e 0x2922063c8b310d6) (w 0x199c4c6457d89c2 0x13e426a8534931b 0x315c1eb89309ec7 0x71e36b81c69263)) (q (w 0x6ba7b2c1971561 0x6be2c2858300ce 0x2c547b3c2db1839 0x2702565caf51596) (w 0x2aba58ac6330c7e 0x5c43284f698cd6 0x18cc7074f6b82de 0x3db627b8caa9c1f))))) (q (q (q (q (w 0x13ec243836308e9 0x370c01b83349edf 0x103c1b18f6f1882 0x310627d8673090e) (w 0x3dc624384fb18d1 0x30ac1988be314b5 0x121c00c801d0026 0x3d7e3198f5e9ee7)) (q (w 0x38627acc66b1eb1 0x1d1a70cc4870cde 0x9c2264f7585ae 0x17ac1b78d3c9eef) (w 0x42408083309ef3 0x25046dd846a9ef7 0x45c01181129b77 0x3df62cd839c8047))) (q (q (w 0x44c08c80471761 0x129c26d4f7f98c2 0x129e32e845b08be 0x116249ec2f71279) (w 0x29627c0c34f09ae 0xe727c1c18b15da 0x9c4de4f858972 0x4642268449008e)) (q (w 0x12c2bc4f878226 0x26764ce81170092 0x3e26199833508e9 0x18027c5c6d315a9) (w 0x13844a04f8d9c3a 0x71e0ae81c69f1f 0xf061cf83c11b59 0x16226d6ca251cdd)))) (q (q (q (w 0x1e227c8c16d02e2 0x3e4e00b80110036 0x13c27cac3bf1b91 0x12d43524925924a) (w 0xce42a8845b1f2f 0x3e6e1ed89649f33 0xec27cec42f0891 0x14ec26a84d7081e)) (q (w 0x135c5644f9f8a6e 0x140427b83b11593 0x289a7cfc6cf1f3e 0x11227d0c4490592) (w 0x2f47d04fa3944e 0x5ac0b782811842 0x5ac4b14fa18fe2 0x73c2ae85c702e2))) (q (q (w 0x8ba4b1c17102d6 0x81c3928fa58e66 0xb3430386011f4f 0x194c4b14fa98b5e) (w 0x15dc62685749f57 0x197476d8800989b 0x2f40b5816f0502 0x37442364edb8fe2)) (q (w 0x1d4c4028e4b1f5b 0x116c19f84830eae 0x12d426383390c56 0x1fec59c85590aaa) (w 0x6c008878d102e 0x3cc7d64757802e 0x120c19f88050ea6 0x3e6431384c71782)))))))) (q (q (q (q (q (q (q (w 0x9ac5e68acf0d4a 0x33c060878d0eae 0x16542d78edb01a6 0x4444a88170ff6) (w 0x1d4e05e80170036 0xe743abc4b91861 0x59c21488f30e9a 0x16b42e383b30796)) (q (w 0xd2440287a30ac6 0x1e3457f8d170cb2 0x73c06980cf0182 0x5ac00b80110036) (w 0x2f440b87fb02e2 0x1fc432d8962979b 0x17ec3a9880d179a 0x18a434c826e8ea7))) (q (q (w 0x16b40b58de88d33 0x3d2c40084c31406 0x3cd25e6c753101a 0x6c008816d02d6) (w 0x30c60348f93002e 0x3ac0768d310f41 0x34c600b80110036 0x34c461881570225)) (q (w 0x1d4c69881150ea6 0x55c0348f349a63 0x4400d8113022a 0x37a60b6816b002e) (w 0x149c30084b916a9 0x30c4205859b1412 0x1fec023810f0dd2 0x3e4c6988de9102e)))) (q (q (q (w 0x1d4c5e685950b5e 0x5c00d8011112a 0x1eac03c8f32821f 0x43c3fdc11902ae) (w 0x443a9816d02d6 0x43e7c980170036 0x3e4c0878f430ff5 0x1d4c5e685950b5e)) (q (w 0x5c008801b112a 0x30ea087c16d02d6 0x195c3e5827d0996 0x2da23a9c16b02de) (w 0x1e2a3fdc177150e 0x6c2fd8fab0b5e 0x205e08780170022 0x442543c6671d89))) (q (q (w 0x1eac06980f502ae 0x1a403c8801100a 0x1a040e08c650916 0x5c008801b0fda) (w 0x20425aac16d02d6 0x123c32a8c6f14aa 0x4400d8a850f1a 0x2094274810f002e)) (q (w 0x20025e6c10f0d92 0x2a3c2058157170a 0x2f3403c879d0f56 0x1fd45aa8f930382) (w 0x4400d88170ea6 0x43c0b6816b002e 0x1d4c54387a08ea7 0x43c00b80110036))))) (q (q (q (q (w 0x2af41bf82968ea7 0x198c56285891322 0x1e2c2c788110fda 0x17ec08787531f56) (w 0x5b400b80110036 0x2022087c1d502e2 0x2b323a9c10f1af2 0xf0c29b481782ba)) (q (w 0x2a1e2c78b069323 0x3e824b1c9631dd5 0x7c40084cf04d2 0x2c1e008801b002e) (w 0x443a987411129 0x9e43c580170036 0x20042678b070cb6 0x5c00d8011003e))) (q (q (w 0x2c1e26a853684f3 0x2b3c25a881f1019 0x2f363418b558d42 0x19ac412868516a9) (w 0x3daa5aac2790592 0x197421b8b55179a 0x158a13cc2c904f2 0x2b3c4068b558692)) (q (w 0x1a7c2d6817102d6 0x1fb25e6c65d0592 0x242403481511e6a 0x209456f87a1191a) (w 0xa0405e8bcd0d0a 0x5b40b5816f0cba 0x5c00d8011003e 0x258a5e6c279100a)))) (q (q (q (w 0x3082618ceeb0cb6 0x27c3c6865d179a 0x1d4c44a8c3104d2 0x17ec00b801b0022) (w 0x9ec32e80e4979b 0x5ac008801b1842 0x2f343ce827904d2 0x9e600b801b0022)) (q (w 0x276a5e6c3691c31 0x289c54f4c218b5a 0x1dec2694c31899e 0x30ee65f87ca8ef7) (w 0x204431980f71f21 0x5b42fd859312c6 0x1d4c44a81d502e2 0x3de00b801b0022))) (q (q (w 0x20342d6865916a9 0x5c40b58acf0d3e 0x27c3c688250d0a 0x443a9889501ee) (w 0x1f2a07bc0170036 0x9e43fa80f705aa 0x3de00b801b0022 0xec20b8c48d1f3d)) (q (w 0x30520eac4d709aa 0x5c2406c6cf02ba 0x3dc087880902ba 0x5c60698b96821f) (w 0x200404f85931ba6 0x1d4c44a80f7021e 0x4400b82790fea 0x30ec3fa40f78036)))))) (q (q (q (q (q (w 0x5c00d801104f2 0x41c17b82a8821f 0x5bc08787a10ce6 0x4407b879d02da) (w 0x1e8a07bc0170036 0x172c2e681930b1a 0x41c3d08d99052a 0xccc19b847f01d6)) (q (w 0x3d62087c0f7066a 0x9e607b83350666 0x1e322c6c65b1381 0xccc5af47538906) (w 0x37da4b1c66b066a 0xf6c1af4b558846 0x3134315844696bf 0x1cb46a1875d077a))) (q (q (w 0xb8c300892b03ca 0x30562e6859305ca 0x3e1c61dc0cd13d1 0x1e1c60a84070a36) (w 0xeb41d38465064e 0x13943d180f70742 0x1e84241878d09d6 0x199444a866f0ce6)) (q (w 0x24ac0f289649a63 0x34c428b84c10c02 0x139427584830f1a 0xb9417183270f0e) (w 0x164c33987a10b9a 0x199444a866f0f46 0x30c06886e69a63 0x34c42438db89b33)))) (q (q (q (w 0x3dc1d083ad074e 0xccc198838c9a63 0x5444f44de981ee 0x1a403c81170f56) (w 0xe9c1d687891bd2 0x11dc07580f70742 0x34c427080f70666 0x24ac0ab8fa49a63)) (q (w 0x16cc2008bb30e4a 0x16b42ad878b0b62 0xcc41938787066e 0x1e8a2d8c59301ee) (w 0x34c6698866f18de 0x16242c1821f0bed 0xe9c3538d311bd3 0x17ec19b80f70666))) (q (q (w 0x121c7c784749bef 0xa847b08a169c33 0x386276dc25d139e 0x34c407b83350666) (w 0x3bae6fb87a30b9a 0xefc27581e51a85 0x27dc300892b092e 0x55c2e685931412)) (q (w 0x19dc3fc41e58816 0x1e8411387ab03ca 0xb8419387871db6 0x36e46fb87a31a62) (w 0xeb41d083a71dd6 0x1b62495c78901ee 0x3bac35385fb0cea 0x328c3fc492b9256))))) (q (q (q (q (w 0xe841d38d311256 0x19f2495c0f7075a 0x29024fbc48b1a62 0x1e343c58ca38986) (w 0x24ac32e865b1db7 0xe9c1d68eeb1b72 0x1e82495c0f70742 0x139423f8d43020e)) (q (w 0x25041db8e3509c2 0xc9c3c3868514ee 0x34c407b83350666 0x164c49587f50b9a) (w 0x3132799cdf70f46 0x3d0e6078f358eb6 0x3b6a79acf350ec9 0x3ccc3fc86550ca6))) (q (q (w 0x3dc1d083a7075a 0x3b6c70c8db89db7 0xeb41d383350666 0x173469880f70742) (w 0x305270ccdf70f46 0x1e34482851b0a32 0x13ac08387a10906 0x1194193878709ca)) (q (w 0x37dc3d1892b0fea 0xe841d38eeb1b72 0xccc23f80eb075a 0x3dc6988f89066a) (w 0x241428e8448982b 0x16c43c68dc70c02 0x36e470c85cd0906 0xeb41d083a71dd6)))) (q (q (q (w 0xcd4199847f01d6 0x82407b8d311f12 0xad431386250756 0x1fd460a8a9d0d16) (w 0x37dc3d185931256 0x24ae0838b22920b 0x1e42d88c850c01 0x1e840f287ab0f12)) (q (w 0x189415a868b1256 0xeac54e81930412 0x3bac6dc890509c2 0xeb419387870b26) (w 0xe841d383330662 0x37dc3d185cd01ee 0x38644fb41e59c32 0xeb41d381e50ff2))) (q (q (w 0x11620f2c0f70742 0x27045e842b58cba 0x24162fd85950b63 0x1654482865b17a1) (w 0x1e8c337810e9257 0x79415384e1095a 0x7966f487a2821f 0x28724fbc9cf1c8d)) (q (w 0x1b2433b4c158c4e 0x2dda33bc10f0f1e 0x1e3c33b86350a22 0x14443c74677821e) (w 0x35647474b77821e 0x34c612888ff08c6 0x130c698858d0fe9 0xcc43c383370bf6))))))) (q (q (q (q (q (q (w 0x41c3d083a101d6 0xcd41998b7708fe 0x43c3c7866b01ee 0xccc5bb84750ea6) (w 0x1e3c33580f7066a 0x18d44e0458d821e 0x17ec2c68db9155e 0xeb41d38331066e)) (q (w 0x1e3c33580f70742 0x9e43c7458d821e 0x9ec3fa4279821e 0x5cc13580bd0592) (w 0x130c5c68a030d4a 0x36e42d784830f1a 0xe841d683a704f2 0xcd41998b7708ea))) (q (q (w 0x43c3c7866b01ee 0x22542c6878b0b2a 0x194c4e0410f8cee 0xcdc32c89c084f3) (w 0x55c6b6838a8b1b 0x3e9a33bc7ab084e 0xffc3008607178a 0x19dc04780790716)) (q (w 0xccc19887870bf6 0x16547278db90f12 0xeb41d083a70b5e 0x259233bc89501ee) (w 0x8ac116875389ce 0x166c30385270972 0x8b60ab840b1412 0x81c26384b90ea5)))) (q (q (q (w 0x180430385290a4e 0xccc1988c84840f 0x393c11687ab00f2 0x43c5f785950b5e) (w 0xe9c1d68787064e 0x1d4e3c480f70742 0x1d4c3038bc5040d 0x165472783270f0e)) (q (w 0xe9c0878bef0b5e 0x81e07b83ad0742 0x29dc16981751c41 0x18b47d4826c8ea7) (w 0x16bc59c85550a3a 0x4342364b778ea6 0x1a9431386990a32 0x19da34cc5af159e))) (q (q (w 0x81c5bb869904d6 0x16542d78e4f045a 0x123c24688951b72 0x43c5f783270f0e) (w 0x3dc1d083a7075a 0xccc19887f2840f 0x17340f2422d81ee 0x2abc3c7822d0c02)) (q (w 0xccc1d383370bf6 0x16542d7867701ee 0x32620f2c0bd112a 0x19540f2422d8d9e) (w 0x116422d86330c6a 0x17ec2c6878b040e 0x3dc1d083350662 0x7c16a86a483cb))))) (q (q (q (q (w 0x19643c585af096a 0x1e421341e583ca 0x1152135c387071a 0x79413483350662) (w 0x81c2d8442781ee 0xcdc2fd81e5084e 0xe841d383ad0662 0x29ac4f441e581ee)) (q (w 0x164c51f87a104a2 0x2f4413c8895150a 0xccc19883370bf6 0x7945f7878d0f12) (w 0xe9c1d083ad021e 0x197c482420781ee 0xcc419b8895150a 0xeb4087878d17de))) (q (q (w 0x9e607b83a70742 0x36e4213c4c3193d 0x81c2a482790922 0x2fbc215878904d2) (w 0xeb408781e50f1a 0x81e07b83a70742 0x164c51f81710f41 0x43c5f78333013e)) (q (w 0x3dc1d083a7075a 0x7960f2878d0f12 0x7943fc8d7904d5 0xcc42fd8789040e) (w 0xe841d383ad0666 0x163c54241e581ee 0x2acc15a878b0f1a 0xe1c135852d0f46)))) (q (q (q (w 0xcc42fd868114aa 0x43c5f783350666 0x3dc1d083a7075a 0x81e0f287f50cae) (w 0x10ac2618c3b0891 0x123c248878d1b72 0xeb40878bef040e 0x81e07b83a1074e)) (q (w 0x12d42658c2708c1 0x3bec388426b8cba 0xffc0bc82910c02 0x1e841c5802f01ea) (w 0x79c3128a171702 0x28840b982c9055e 0x16bc59c86a5143a 0xccc2fd89c10f16))) (q (q (w 0x28243d580790cba 0x12346dc833504d6 0x24ac3c380a10f1a 0xcdc19881e50fea) (w 0x81c44a810f17de 0x3dc1d083a7075a 0x5cc1648a1684d7 0x16c42d78b390d4a)) (q (w 0x1eac0a889090f42 0x2f461384db16aa 0x9ac22c845f096a 0x24ac050878d0cba) (w 0xcdc2fd8207112a 0x2fbc19a83330662 0xe841d383ad021e 0x43e0f287f501ee)))))) (q (q (q (q (q (w 0x1e220f2c48f08b1 0x32c530410f821e 0x2592135c2d5040f 0x12fc16782d71b42) (w 0x13ec258427989a2 0x115627a84b0855f 0x1a3c34889e51a79 0x1b2c67a85e10c8a)) (q (w 0x1636313846e88c3 0x16c61c387a91381 0xf140c680350715 0x197e4e0855b03f6) (w 0x1cbc6ff82d70d3d 0x25440318ade8cef 0x9e4567469984ba 0x16bc34289db1b9a))) (q (q (w 0x1b7e06086de84f3 0x1ea66158013021d 0x1fce20c8cc5003a 0x9ca482c365186d) (w 0x1964647427394a6 0x1a0436988ee9257 0x279652a88df0b1e 0x15043698af911dd)) (q (w 0x279452a88df02e6 0x61446a8c650caa 0x27a60a987e893cb 0x28fe13f8d731cdd) (w 0x216c455848f13c9 0x131c29449e591e2 0x2ace1b78b2094d7 0x31aa4f2c9e51081)))) (q (q (q (w 0x1047794af982ba 0x2dde1a48b609643 0x2f1633386d313f9 0x271a5bbcb771a05) (w 0x58c4394bd185aa 0x23c40b987e917a2 0x2fbe3148ace97a3 0x30ee07f81050f1d)) (q (w 0x27964558bd113c9 0x2f46599826303b9 0x23bc46a88871395 0x2dc461d8914990b) (w 0x120c21b894909aa 0xc1c5ec8112991f 0xb543f4430782a6 0xc1a5ecc0bd04ea))) (q (q (w 0x37c3f4878f06d6 0x323c4648bd910b6 0xd24241865902e6 0x2bfc01e80bd103e) (w 0x4045bf43079156 0x2f667598c3496ff 0x2a96337836f1549 0x2c8426b84d50025)) (q (w 0x13d426a8ce6991f 0x18cc4a14c99886e 0x190c05d878e9287 0x12ac23b847906d6) (w 0x3b8472240bb894a 0x5cc49f8ce791be 0x30ec19c88d5086e 0x22ac18384830082))))) (q (q (q (q (w 0x339c46a4c3b93ca 0x12940548d9e99cf 0x6dc5b8878f1276 0x104420d803500ae) (w 0xda45d18387071a 0x3b84241866f17a6 0x2ec22d4887910e 0x45c08c80eb017a)) (q (w 0x106c5b888c902ae 0x10dc1c384110842 0x7344cd8dae8177 0x266e32e8c389277) (w 0xda41be893b0322 0x1cc3e3878f0176 0x10dc034803500f2 0x6440f781c28177))) (q (q (w 0xdf60c9878f1336 0x1d5471f82cb0fd1 0x2c8419f885b096a 0x8341be80210306) (w 0x15542bc891f077a 0xdac46f85410aae 0x2ec1c6835906d2 0x235421b817311d2)) (q (w 0xc1c4208c3b110e 0x35c205dc8ab13ca 0x23bc0b98b21096a 0x18dc554845e841b) (w 0xfac0398de90f1e 0xda45d18387071a 0x23ba165c4370cde 0xb2c46f837d9afe)))) (q (q (q (w 0x23540b980bb041a 0xc1c4208c3b110e 0x3a5a05dc8ab13ca 0x120c05d420d89ae) (w 0x6943c740bb9156 0x60c77242cb92de 0x98c73443079082 0x9d22abc1a71d6e)) (q (w 0x1fa4443c0cb05aa 0xc1c49dc85b02e6 0x16962d28522860f 0x261c14f8a250595) (w 0x21040be81830602 0x2094183893b0cba 0x25b473742cb9156 0xc1e0da81a10636))) (q (q (w 0x44c0a886e30f8d 0x268c1be46e38fd2 0x1a43f480bf1b46 0xc6c0a781170046) (w 0x93c10082330526 0x1b8c05e827f1cde 0x3d40b98897060e 0xb2c43980bb1176)) (q (w 0x1e3c022818511aa 0x60c455865d12de 0xc1e0be8825123a 0x2e921bec8251239) (w 0x339c5bc86e3877a 0x1a44e48d3711be 0x5cc0898117017e 0x2ec45d88d501ea))))))))) (q (q (q (q (q (q (q (q (w 0x346c191493b93ca 0x321449d814f13d2 0x8cc3f4837d0592 0x5f41838825144a) (w 0x27941658873030a 0x10ec4cd430782e6 0xa4c74f89c686fb 0x94407a88e91bba)) (q (w 0x22ec183885b02e6 0x2ee16588730176 0xb2e16b85b70d49 0x3e5a05dc0bb1081) (w 0xa42183c1670592 0x13d45ad493b9d1e 0x261e3298cd692db 0x11724cdc36914b5))) (q (q (w 0x279632e843b01be 0x13d4055863d0965 0x27a621b8c9912da 0x2b601e80ad0665) (w 0x38a554c6cb176d 0x11746648f1f13d2 0x10f432c84d50902 0x130c5ee852893d3)) (q (w 0x170e2e18e98974b 0x2f8e5f183630025 0x37a41cf83ed1209 0x2e8c77649058b06) (w 0xf0c6cd4c398bf6 0x213a61dc4a507d6 0x2b642384c859a32 0x366a56cc0f5075e)))) (q (q (q (w 0x27341924c9989aa 0x1a142d78dfd0452 0x107c20b8d9a99af 0x107e27f884a882f) (w 0x2a72673c22303b9 0x1d6c39c8c0f0d16 0x2ecc79a468b8eb2 0x3fc7c44d1b8fd6)) (q (w 0x38a621cc43020a 0x10a44d74d31801a 0x335e0ae8cd6935f 0x253c17089cd0641) (w 0x188c31085ad0b96 0x108441382470d0a 0x18840fe8ce6939b 0x232673c2b90c46))) (q (q (w 0x5240a3805d07de 0x256c15e894109c2 0xc8c18f8233048a 0x15c4354405d8fe2) (w 0x3e3c5898538811b 0xb8418f805d0592 0x273442b887b1cda 0x16c202ec15d104e)) (q (w 0x15dc1ac853f0692 0x18145cd819b0af6 0x21ec342853507fe 0x215c4288c6f09c2) (w 0x16dc6a1848d0cb2 0x26b434f884f096a 0x1abc04f8849159e 0x31bc27787650e3e))))) (q (q (q (q (w 0xedc4228d9710a6 0x3bb443d885710a2 0x14fc2ad41498d0a 0x213c2d483490cb2) (w 0x180c2d685af1bfe 0xb24155831b0452 0x13bc0ae8eab0292 0x365c3578c6f05c2)) (q (w 0x215c3428851108a 0x3bb404f884910f6 0x35e442c805d0dae 0x526083884280bb) (w 0x66e2d7858f1771 0x86635d82190639 0x27aa15eca390f9d 0x18846cd85e90b86))) (q (q (w 0x1a443478c1d02d2 0x150c42c43ef8fe2 0x21244fd8a888d53 0x1aa44e6c84b0f9e) (w 0x1aa422189208d53 0x1a5a14bc859052e 0x19f2354c2e305ca 0x198c5628a398c6e)) (q (w 0x2d3e3338b4e9627 0x199469bcd7d1095 0x194c569867d10f6 0x17ec14b885b10b2) (w 0xac60e682b09a7b 0x15fc1b28abd1a66 0x26d45898637120a 0x163c428866314aa)))) (q (q (q (w 0xa5c42c8d3d109e 0x21222bfc5fb104e 0x1a1452a86551c46 0x313269ec84f10b6) (w 0x2a3c69b468b8d16 0x17ec43d8ca31092 0xa5c42d884f1a7a 0xf2c0f24d3790b2)) (q (w 0x21241a4855b162a 0x1904332884b0142 0x34dc329867d0c7e 0x209c42c85fb0afe) (w 0x28463188568143 0x13a415e40a190b2 0x2484245884b03cb 0x28442c829710b6))) (q (q (w 0xa5e0a987ce8143 0x21640508d791099 0x15fe2e589408143 0x147a490c41b18f1) (w 0x1e5c3958c0d0806 0x366a69bc5bd0f2a 0x2a944cd8d950686 0x252464c4d3d886e)) (q (w 0x3b8c32c881f0d8e 0x326624084371a7a 0x34f632c8f811b35 0x32b2559c66f1565) (w 0x30ec1c34d6d8b7e 0x207a61dcba306d2 0x1ebc3e781550632 0x46218cc3ff084a)))))) (q (q (q (q (q (w 0x1e43d78d7182ae 0x2f418c839100d2 0x3bb4413834915fe 0xc661a4881f1876) (w 0x1e43d78157022d 0x24fc0758c0100d2 0x14246cd4c3b886e 0x2e8c61d841b07d6)) (q (w 0xc644418ee3104e 0x13d469e43198906 0x3bb44418c39154a 0x21342408c9910ae) (w 0x3bb218cc4370632 0xe0422d43eb8842 0x5560aa85288703 0x366a61cc4250f5e))) (q (q (w 0x273461dc40f1b2a 0x27361e184d907d6 0xf0c26a840f1b35 0x15144e04c99939a) (w 0x35ce44183490cb2 0x12d43e783c31872 0x273464c884d07fe 0x37de3368bfa939b)) (q (w 0x1f3c4e68c391dd9 0x326442684b507fe 0x366c20784da939b 0x333c3e74c398786) (w 0x30e426a884d1933 0x136261cc4b507fe 0x212404f884b1876 0x30e61e189cd1872)))) (q (q (q (w 0x1eba6fec6cd19e9 0x38661ff84251c0a 0x19ac17f8c7b0d85 0x12d41ff8c9898f7) (w 0x15d446181189c43 0x1a7450e85b51c3a 0x1134313862b085e 0x2e5416581510892)) (q (w 0x135442487cf13f6 0x108c6cd87af092a 0x215c710884d081e 0x27341e184b5108a) (w 0x2132461cc3910a2 0x109421087af1c0a 0x230e25a83ff1186 0xfb41f4890b1201))) (q (q (w 0x230e46180a09203 0x3aea485c5c11959 0x16bc64249cd83de 0x132c3e74c398b5a) (w 0x314a70ec84d190b 0x143c6cd40dd81ba 0x3fc3fa4c538a12 0x2cae0168b2a9c43)) (q (w 0x39b62e58bc310f5 0x19bc1b485451bd1 0x11d41ac85749cdf 0x1622747c4290c56) (w 0x19bc1b48545043e 0x346a2f8c5f10bee 0xa5c4264d1b96ba 0x92621282489d2f))))) (q (q (q (q (w 0x3a6623b89551c41 0x25022eec5dd0d61 0x26b4155869d1306 0x14da4c1c685054e) (w 0x342274fc53b1186 0x4041524d0986e2 0x3cf2759c67304ca 0xf1a76dc07306ce)) (q (w 0x11dc3198c5301c6 0xdac006801508f6 0x3bae08284370906 0x3bce27e86cf1d3d) (w 0x342277dc7f117c5 0x28dc3e74d09820a 0x3cd62708f33896a 0x13ec7b0c4d71b35))) (q (q (w 0x3cd62528f35109a 0x2d12082c1051c41 0x79c2ac4b458246 0x3cd41078c528ab3) (w 0x11e42558ea89c43 0x1fd474c810517c6 0x10dc3f88eeb0696 0xd2c0824e999c42)) (q (w 0x3a6422e863308f2 0x260a74cce21086e 0x3c9a754c52302a6 0x253c148829504ae) (w 0x3bae75484e51a86 0x41c4218ea909d6 0x276c07581ed0b72 0x12d423c884f135a)))) (q (q (q (w 0x117c22d86330cb2 0x214c422884d1d32 0x213a74cce21086e 0x1b5c42b8a1d15fe) (w 0x3c9e342815d159a 0x3c9a79ac5a90d5d 0x3a6674c84b51186 0xd2c25980b10759)) (q (w 0x11e4258843717c6 0x116c31986351ebe 0x10dc3f88e9908ba 0xd440824e999c42) (w 0x3884319847908b6 0x3c9e21b8e99078e 0xb5c0a4ceeb0291 0x1f3c79989ad09d6))) (q (q (w 0x3c9c25a84d7109a 0xf1c319847901d6 0x21147108e990766 0x522710c43710a6) (w 0x526429884501d6 0x19cc4288cfd1085 0x13840a484790cde 0xb5c2918bc90df6)) (q (w 0x1a140a989ad059e 0x12d426b884d0f9e 0xecc21b8853108a 0x16f42a08b908293) (w 0x10d442885cd157e 0x1e5c076866f129e 0x3bac23c873b1a86 0x7b427084e5181a))))))) (q (q (q (q (q (q (w 0x214c42289db1d52 0x26b421b844308ca 0x1d244eb4435990a 0x3214754473b8ec2) (w 0x210c339847909c2 0xecc21b8853086a 0xa5c5e443b3909a 0xece42686850766)) (q (w 0x10dc1d989431291 0x83636b820c8767 0x9e442b841d1c59 0x52418c8853108a) (w 0xe7c69e87cf109e 0x2a3c42c83a3086e 0xecc07580bd1d82 0x132c75441499c42))) (q (q (w 0x213414b81128747 0x2f41d980eb0292 0x5469841499c42 0x276c1dc84348767) (w 0x12d42918ccf09d6 0x10dc23c86731086 0x388405e811301d6 0x12ca20ec7cf02a6)) (q (w 0x107421ac45914ba 0x11e4319863d1df6 0x52421b87f108ee 0x1f3c0a9811301d6) (w 0x314c71083b3017a 0x13ec6cd441d8292 0xe4716479789ea 0x1a43d78417010e)))) (q (q (q (w 0x44c08a814f02a2 0x3ac48a4417817a 0x21347108d9b082e 0x3c7a20bc149083a) (w 0x215a4a1c4771bae 0xd6436b885116da 0x1e5c71085331286 0x27a442784d50292)) (q (w 0x107442684171b2a 0x108413c88568293 0xc6442988450292 0x213420b89e9109e) (w 0x1f3c5478859083a 0x105e31a84b28293 0x522088cd890221 0x1a3c61e41498906))) (q (q (w 0x30ec2108d9b083b 0x3d7429983e90832 0x19ac24084fd0d9e 0x38741f4c14910b6) (w 0x259c6974481896a 0x1e5e26a8f608a67 0x2f4a4a1c2230bed 0x1b7a4b3c34b1ef6)) (q (w 0x15c3c646df819e 0x24c24ebc0a90066 0x7c410b43d587aa 0x3ac08b41f18572) (w 0x33c012895c842f 0x32c3ec493194be 0x386a52ec84b13d3 0xa9c2ee8c190422))))) (q (q (q (q (w 0x297e34284ed1b2e 0x193c1ac81e317ad 0x78e083847908ee 0x383219fc027067d) (w 0x2e46238846b0c56 0x2f5e338836d1581 0xaa2220c4410d25 0x19c40d587d50446)) (q (w 0xaa615c897a8447 0x2bc15480b51601 0x2a458040af8cb6 0x194415f82c312f6) (w 0x9742a28671015e 0x7f450b40af8cb6 0x6ac0ee81890aba 0x2bc00d865b0a8a))) (q (q (w 0x97405482a48553 0xa0a152c6710552 0x196c0c4855d03fa 0x77407e82228553) (w 0x6c05782a50552 0x2f5a057c25d0a8a 0x3ac419942238a8a 0x16142c1816d035a)) (q (w 0x6b605785450ce2 0x158401f8bd70661 0x9742a281890552 0x1e2201fc0af0cb6) (w 0x2bc11182a59da6 0x34ea111c5451d62 0x3e441ac894f1c22 0x3dc69f88051002)))) (q (q (q (w 0x6b42e5822302da 0x97433885670a92 0x88e32d8c8a835b 0xaa62b08a590661) (w 0x62c15fc10f0f25 0xa92154c65b0552 0x6b47a58bd71d62 0x2b020d6c0af0a8a)) (q (w 0x171a152c67106e2 0xd4c2ae80130bc6 0x196c2a28331179e 0xb0c47385608587) (w 0x6ac01f81dd124e 0x16246a485831f22 0x2bc32d825d0ce2 0xda42a281ad054a))) (q (q (w 0x3dc40e403f835a 0x6ae51687cc815f 0x6b634a83a90bed 0xc045128189142d) (w 0x42457b42c38cb6 0x226c536884a86a7 0x20c404f882e86e3 0x216404f884a8bc7)) (q (w 0xec1e846939092 0x10e41d9845e87a3 0x2af40eb86948f27 0x10b425e8a4283af) (w 0x135426b854c8d2b 0x19641a4890a8fab 0xd0c20d839091cf 0x23de15588f69217)))))) (q (q (q (q (q (w 0x824313869d0d42 0x3d46a783af08da 0xd8479d8df4924f 0x290e0658d3492f7) (w 0x3de07b8af11039 0x207642f8cdd123d 0x3d4176856b0529 0x2b0632c8cc294db)) (q (w 0x2bc61488df50525 0x363c36784fd1e39 0x2bde339809905f2 0x1a0c3128d0d0d85) (w 0x322e21f87f498a7 0x330e15382111281 0x337626a84d70ff1 0x2ba160c6cd0581))) (q (q (w 0x19744b74cfd9d42 0xba627f82e892df 0x2d12056c16b0159 0xb7478a4b4584ce) (w 0x34c60708f829a1b 0x3db24a4c48d1291 0x41c49e4d358d1e 0x34fe3318582927b)) (q (w 0x266a21ec43d08a9 0x14344804455890e 0xb0e17a82c29203 0x339a4cdc66f1885) (w 0x106461d4c4383e2 0x23de2ce88f69877 0x2fa24bdc05312f5 0x1b5c5654be98b3e)))) (q (q (q (w 0x339e1d88f729597 0x97a1e0c3c90781 0x165413c416f82de 0x9e6331890484bf) (w 0x1cea482c5911339 0x256c6b5473b977e 0x69c6f182ef0602 0xb0c77042ef99fa)) (q (w 0x267667e82ef05f2 0x91c0b48c791b35 0xfae3678eed07d6 0x31e641380d90f99) (w 0x16226b5c44301c9 0x35ac51f89590c6e 0x6a44cc8eb705b6 0x1cc16c889106da))) (q (q (w 0x2566057809f057e 0x320c51fca971d8d 0x320e4ac8015013e 0x23d251fca3f013d) (w 0x6f46bb81a3191a 0x34344ad81dd00d2 0x196c0c28c0905b2 0x320c05e80a9147e)) (q (w 0x2bc04f895904c2 0x1dc16c8a3e92b3 0x39a4acc0af12b2 0x21aa073c9590886) (w 0x16862d185a119b6 0x2a2405b82b30fa1 0x27ec21589590b42 0x2cc69c4a3f92b2))))) (q (q (q (q (w 0x69c65e8bd70666 0x2bc2a28d491cf2 0x3bb458e8eee9907 0x2b7a58ec42b013e) (w 0x320c5eb83330166 0x15146a48445034e 0x256451f8b1d015e 0x2cc5448ec68167)) (q (w 0x2ce04f895913f6 0x331c2ab817f0601 0x2cc03b88211122 0x39c057809f147e) (w 0x3af415f40b38fc6 0x2f414040e784ca 0x3ac4059822302de 0x196c0c28e570a8a))) (q (q (w 0x5be72b83391296 0x11822abc4ef0e71 0x6d45f547e389ee 0x5c443941b59552) (w 0x2e5c3e8417190b6 0x155a410c0d301b2 0x1a1461181d309da 0x155e05b88531086)) (q (w 0x1e440d381711042 0x159c2a485fb0b2e 0x2cc21081b502de 0x13bc6dd4821813e) (w 0x286c4358a0b1896 0x10ac05b855701a6 0x25661808e689297 0x35241ac8ea71a75)))) (q (q (q (w 0x165c3ba87911296 0x159c04f85490bf6 0x77413189589297 0x20844a5817117da) (w 0x5ac0b98181036a 0x15142b380b30842 0x69c68041b582de 0x13844f6883a9043)) (q (w 0x118467887e306b2 0x3dc4108171183e 0x39cc0b785450ace 0x1f420b8c0b3036a) (w 0x5bc2ab81b581b2 0x17ec2cb879102e2 0x159c04f85490166 0x5c42ab80d3172e))) (q (q (w 0x17ec2cb879102de 0x159c04f85490166 0x3ac77c863082df 0x1a144a78d3b05c2) (w 0x37bc1ac85cb0856 0x5bc6a481a70ce2 0x165c3c8876b02e2 0x152405985fb013e)) (q (w 0xf44739416f8ace 0x2e3c59541718b7e 0x14e21e8c4470892 0x118628a86d71352) (w 0x13b41e884b5099e 0x35b229cc42b09c2 0x3cb46fd4557868a 0x10843c8c5390ed7)))))))) (q (q (q (q (q (q (q (w 0x74c35385670166 0x1f8e21587c10d0a 0x206470a81ed14bd 0x10ac3e087e30736) (w 0x159c2a480b30bf6 0x38546288bf88737 0x10ac1ca84bd1032 0x4c1998c1e872b)) (q (w 0x1f8e5b8801d0032 0x2cc3f18cf11081 0xe6c07b816f0a8a 0x161410a81ae9033) (w 0x399442d41af8c3a 0x18cc32d81af0bc2 0x10ac40c85bf0aae 0x5bc2a280b30842))) (q (q (w 0x178430c41af8736 0x16fc0b884b50e7a 0x19c454d87e3068a 0x108421581af007e) (w 0x3dc0b785450166 0x1a3c78d41718736 0x356c4f941af8d96 0x35a43c284490c52)) (q (w 0xf6c6ae84f3099a 0x10ac28a8c231a76 0x13ce43980f5112e 0xe6c0b881af1081) (w 0x216a0b7c0b302de 0x1254279417190da 0x74c27785388737 0xe6c71886851846)))) (q (q (q (w 0xe6e2a480b30842 0x1f34170888913f5 0x1f7c3e58a6d0566 0x2cc04f8a970fc2) (w 0xe6c27b80b702de 0x1f043c8439b9c62 0x10ac46f868503a6 0x5bc2a480b30842)) (q (w 0x108429c4495892a 0x1a140e987c10166 0x25022dfc42b0a92 0x27c2df85698ad2) (w 0x12565c484950856 0xe6c24a86cb1a69 0xc243e4439b8166 0x1b2c1ca84f2892b))) (q (q (w 0x13ce2a480b30bf6 0xacc60480d307d5 0xec441d8c1703ba 0x5bc5c4823502d2) (w 0x170449080b70736 0x2cc210809f0c46 0x8d6059824709e6 0x30c14988eb1649)) (q (w 0x34ec159856b01a2 0x3d4215809f072a 0x30e41488371072 0x152405985fb046a) (w 0x30a11ac0b702de 0x15fc57740c3816e 0x108436b82470a72 0x17ec2a4816f0186))))) (q (q (q (q (w 0x1f0434281d30166 0x1532061c2350856 0x179c11f81ef1ce6 0x10842e089e31312) (w 0x5bc6e98b2882df 0x8fc4c4416f850e 0x14140b742358b82 0x30c1cd80b31712)) (q (w 0x30c3658b888187 0x15a43b540c38166 0xe540e987c10a72 0x27c06186a70d0a) (w 0x2cc21085fb0856 0x2a5c3ef40c38a92 0x3644368ee282df 0x2cc0618ec31dce))) (q (q (w 0x5bc2c887dd013e 0x2fe2061c0c3013e 0x12f470a83950a9e 0x3640b8416f813e) (w 0x10841238aa90fd2 0x5c606180f70166 0x14e423084b51809 0x1f040e9876b09c2)) (q (w 0x27c0b78a970d0a 0x2cc21085fb0856 0x5be35380c30ace 0x19144f582150b09) (w 0x141467a42158cd2 0x17843658aa9042a 0x5bc07b80b30842 0x5c442043958186)))) (q (q (q (w 0xe560b7839502e3 0x278a0b8c16f02e1 0xe540b885e10d96 0x2ce05984210186) (w 0x1e7c1ce84ed0bb9 0x7ac4e340c397fa 0x276a0b8c2d31c3e 0x1a146ff867709a6)) (q (w 0xe563958777073a 0x276c70f82d71b91 0x36541a28ce68737 0xfae2fd84551566) (w 0x205c27f8ed71335 0xa8222acd95090e 0xf645f444618602 0x147c55f82110bfe))) (q (q (w 0x1582279c2a71282 0xaac1484539869a 0x2cc430e454f855a 0x13fc4c88acc8ad3) (w 0x16fe33988688ad7 0x26b22eec3db0efd 0x2502097c12d025e 0x77230cc3d907ae)) (q (w 0x19de32682631bb6 0x1cf610482110af5 0x263227cc4f9160d 0x31745a6476b81d6) (w 0x1b9436d82570146 0xac0f588e30e22 0x95e2a08e451772 0x1dde21c84d51619)))))) (q (q (q (q (q (w 0x614604895b0379 0x1e162b989448eff 0x1e4607a8f5709d2 0x3a8a3c1c0770f05) (w 0x1934131896112b6 0x61c0e247c98c76 0x1f8e58f89f88f97 0x2066347850b0d79)) (q (w 0x197a41dc6cd176d 0x19642a28d170692 0x1ba46e884ba8cbf 0x2f82005c00b0dc2) (w 0x10ec3758125824a 0x18e456144bb8cba 0x21b62c88bb88dd7 0x22260a980cd1f0d))) (q (q (w 0x29aa475c1a71d69 0x139c271839d167e 0x37ac70f49219c92 0x4ac4c1494b8b76) (w 0x12e47818523135a 0x13a4661495989d2 0x150455f8f349307 0x2e9c5258afe9323)) (q (w 0x27e671d879e93e7 0x247c42f81ed0a9e 0x2874350869d103a 0x41c629884f1086) (w 0x120442982ff13e6 0x11d41ac8ba701d6 0x216c33584370906 0xc645d188510292)))) (q (q (q (w 0x148c29483d70142 0x52442d84810a22 0x1cac59b4319852e 0x1a4c4a48d9a8903) (w 0x1afc32384fd0a02 0x1b3c69a89e70d76 0x388a4f3c2f90cda 0x1d5c4b284810d12)) (q (w 0xd4422d49f38b5e 0xd3403b839086a3 0x2d8401a89b2947f 0x3f46724a4b8c96) (w 0x28633a80a094bf 0x1a144ed88f70d41 0xb46168885a91ef 0x215a401c6d71005))) (q (q (w 0x29ae4268827038e 0x2f5c0eb8a670fe9 0x37bc77f8d490eee 0x75e33886590a8a) (w 0x75c427825f0f9d 0x212453585fb104e 0x214c168884d0166 0x28442c885b108a)) (q (w 0xb461b4898483af 0x41c1b48f8f1849 0xb460d382d10b96 0x212a33bc63b0ced) (w 0x209c42d81d705a2 0xb460d3893503af 0x6f466381f503b5 0x69c6a48ebb0302))))) (q (q (q (q (w 0x162c52f8eba83b7 0x75c3f882d103b6 0x3b5436141d7834e 0x162e3678d3485a3) (w 0x275249ac4cb199d 0x209a4c2c1dd13d6 0xb840f141d783ae 0x275643d8d7c83c7)) (q (w 0x2e9a52fc4b51841 0x299e33681070a22 0x15e42e5819305a1 0x2c92168c66d0aea) (w 0xee434e4a6b8046 0x213a536c4c70a3e 0x1e479e4a89959e 0x58442d4ab3884a))) (q (q (w 0xfbc6554acd904e 0x27ec7c343ef8d9a 0x166c42983191092 0x53c291852907ae) (w 0x56c3d787cf0996 0x13a41f7885a960f 0x148c2708b071096 0x215c0a7852907fe)) (q (w 0x1ebc3e784cb1412 0x109404143ef82b6 0x28445b740838496 0x2fec65582430d06) (w 0x13a442d866d0d9a 0x32141f787f109c2 0x1a844ac873a9423 0x214c30c868514da)))) (q (q (q (w 0x2b3428f8287108a 0x28461f78c851422 0xaf618c82bd1091 0x26f2583ca111096) (w 0x2afc1568631120a 0x16442a08c61189a 0x2dcc6078d370eb6 0x1a144ed86a103da)) (q (w 0x2f7426184e509d6 0x2c1c14b8acd170a 0x284442583191092 0x2144422885310ae) (w 0xfbc050885903ae 0x39f4324893c855b 0x346a3adc67305ee 0x29042e683d10c56))) (q (q (w 0xf5c3ad885b09ca 0x21242618b850fd6 0x2114429884b0632 0x28442c859307de) (w 0xab42fd81d710a2 0x254a3adc13d0282 0x216c3368e7d0c92 0x4f40a082f703ae)) (q (w 0x27543ad8c6e827b 0xfbc0eb8851027a 0x51a09ec2ad0bf6 0xc6408388490afa) (w 0x32ba0a0c3ef05ee 0x5fc0bc884f1872 0x27ac0ef88271dfa 0x77e01086450fe2))))))) (q (q (q (q (w 0x1fd40ef8099104d 0x33cc07e81030c92 0x89417b8851028e 0x77e33685fb03ae) (w 0x8962708c850a45 0x248442d871903be 0x504425869313aa 0xfbc4228853027a)) (q (w 0x216415685930bf6 0x4f60eb88510142 0x26c1ff8d830f9d 0x9141318c9a8283) (w 0x1d40a082370482 0x3f408187f50fe2 0x212c4ea885b0cda 0xbdc112814b020e))) (q (q (w 0x75c15685fb07de 0x1ebc6428a088283 0xa5c156813d0282 0x35dc33b82a2827b) (w 0x77e03b87ca8283 0x4f442681c7104d 0x1e5c20c88fc844b 0x1b3c74f85011b36)) (q (w 0x78c2564237891a 0x3bb442b885110f6 0x28442c81d7044a 0x4f442684870ce6) (w 0x27ec5ab41e389c2 0x1b3c120cef31c66 0x13840f1885b05f2 0x3bb42218693090e)))) (q (q (w 0x4f442681d7044a 0x9020f1c0a110b2 0x216c17c86cf09fa 0x215c42881e318de) (w 0x3bb42218693090e 0x28442c81d7044a 0x2bda0f1c13d109a 0x2ab47ad864906c6)) (w 0xfa47b787968483 0x4f44268673086e 0x14bc1e31092 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,1842028328526471187),(4,1148550408278655136),(5,10323037385189039406528903849940698339921562222596),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(17,2147663877),(24,7674638256168252850309),(27,118761216065669),(28,66800826099900788803485832),(29,98967322140813),(31,127008962437301),(46,8486515682787122143284),(47,9408663730893022838934),(48,999908529421893767),(65,132501889753223),(66,1071961176664227985),(70,2576138397605750033286690582618134),(76,1107986125593895081),(79,66527433515093),(80,16711581748),(86,896314743211597958),(87,1966243),(89,123703179010133),(91,1491011),(92,73753182891143742128226472),(93,139649050722388),(97,8275537588913694137928542201675842),(99,7181353014),(108,5704687645),(109,9187577554022310420630),(110,3837386691972967055367),(115,604187283243869638887063494790),(116,130857387475110),(123,15503483006),(124,423386197420032007),(130,968372886065676340),(133,549493036447842323),(135,80273342496881),(136,609133602644441523640219107336),(144,1769964135472398363),(146,604182446987116815406836383891),(148,1040450275608395912),(151,69821203193877),(152,3910993502292410744876),(158,100617394331700),(160,609139345558503446962976866454),(164,968391029953650740),(170,436899746758762513),(176,1148550408412930208),(177,16711852215),(178,423386198426525717),(179,1031445275242807444),(180,1153061708514320560),(183,1013379743267610709),(184,69822679785517),(188,1315079681447600132),(189,1315106069726666756),(198,810742502202318980),(199,972894629648466067),(200,1026919682631049348),(205,62129320009796),(206,1324114368627269638),(213,92367164899413),(214,9372076524908358090926),(215,1148550411634614491),(216,1035925232349929606),(217,1035927981531652230),(218,100061262823477),(227,132506252140713),(229,1806001728584532012),(233,67076048461901),(234,1013431426489106595),(235,127005875404852),(236,8275502925988131246486228057038914),(237,9408879935012157595810),(238,102266259734690),(239,125905893924997),(240,508963937866588197),(241,100617394233396),(242,6641399877020267749428),(248,105016045478050),(252,135252682399907),(255,16108069005),(258,69822679752751),(259,50581561843741),(261,30239925592079),(262,8892344072205713907872),(263,990910679573176468),(266,77078282337941328869294242),(267,10133700616),(268,5192928283521803777459651633201340),(272,67102983767830900373586054),(273,1085493419445756077),(274,132503433543732),(275,140749636386961),(278,77078060986019097074917545),(282,9445818459158669009065),(283,77077323017167608021778484),(285,8892267488468502978696),(288,9408920465211928273065),(292,1153054011731288209),(299,144297005627761386033050434917945397387270),(301,139646433140757),(303,38387859393795352796086301),(309,6174449693),(313,414364154623983636),(316,5152348606011161006644280237392070),(317,103366241058964),(322,1107989974220185750),(325,8744783610621226983590),(327,127007754363015),(331,118209782382644),(333,17114800341),(335,104465886920854),(338,1040455773166428295),(339,8523595838),(340,594280438199043157025853948038),(343,74357239914028594649227399),(344,8412526042313250906278),(345,3911101603527679991828),(346,8117540287063797563573),(350,968372882441486388),(351,131951194325124),(352,17114734799),(353,1031429330310701218),(354,9445746396066468855963),(357,62128581353501),(360,5172564151739347282571593406758982),(364,1031423831812882568),(367,1040401338749927479),(372,123709488275639),(374,47833453936695),(375,127005875413161),(377,140200551743650),(384,105015642783906),(386,77380661402821424854696098),(387,8449568167941010260076),(388,1148522920622260386),(391,14647264289761727758386),(393,135802303979653),(396,968391029953404980),(403,80273342496835),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(414,756655320638046261),(415,1459212463857246217),(416,1459221259950268420),(423,1031444175731146949),(424,8117540287063461625989),(425,1040449723704950919),(426,4685932413567103328260),(427,1026937276964839556),(431,1468220762757849094),(432,1468229558850871302),(440,963886880570130482),(441,1035945575865442438),(443,32040297616812779986280454),(444,554003234286264358),(446,972894630655205523),(448,8117540287063730061449),(458,172882219891450331054649270457350421430318),(460,9408852887025174724768),(461,21103685195795039731717371286369353773),(462,15053020595190753755202),(464,923326993851793540),(465,4685950429615349989405),(466,74357719596934544566665238),(467,932334193106534532),(469,4685981958661636603942),(470,986377388634980484),(471,51682885427238),(472,119860593524899),(473,12080816263),(475,549501284328996941),(480,76775681912113108056670382),(483,9002984002601856114836),(486,1035950524204638342),(487,1121518367436087446),(488,30226540096645993136242764),(490,468430991934496847),(499,38387453479846891496267846),(501,1085494519159070935),(514,8523220012053610373207),(521,1071978770998018193),(523,9039904516195934159002),(526,633902378211994207992644591822),(527,1013432523785158708),(531,53332018872373),(537,6308945939),(538,2787925302296982284059550938786404027631575174),(542,9076811514592278274183),(544,74357940935341589365407891),(546,8523220013705227059332),(554,1153048513301110946),(557,990910679573102740),(560,9076622340864987152546),(561,34088551882774),(569,140204444623079),(571,999917878962077846),(574,140202229817479),(576,262470492258846274375257702404),(586,77078097640790622163222690),(589,441403896880578610),(590,14757823148216879308818),(591,3984965149814021333013),(595,67707815851237960280613012),(598,69826572509246),(599,9002997515050206584980),(600,9076798002144061571207),(603,123314344747336099095494722),(605,67707815851225312809615507),(612,508960089374457885),(620,15034196180),(623,6510329885),(633,21103705455921118287155139763268698156),(636,9445746396066469290144),(658,1004356049392238624),(665,631424986791600399434116333730),(668,1099004218327728261),(673,17114800343),(675,15436906723),(677,69521130771166710578872454),(678,119860593524904),(679,33539064520726),(681,2150175606465101769137225524953132),(683,1099010815733571789),(684,3984965149812410785837),(687,129757741613220),(690,247607957346947703477347958790),(692,72846488431829686724542526),(693,9445746394417134674080),(694,1085468126852743303),(703,16040058974),(707,140204444623077),(709,140202833830071),(710,67625804152854),(717,53331481591825),(720,100067638599762),(722,8275485590898055752009130818682912),(723,468430991934283783),(724,468430992672546863),(725,92365486563345),(728,73753330465096334220771524),(734,13429734148748914294828),(735,1112515566226948150),(737,1153054009516753069),(739,131957301805228),(740,130307430383788),(750,8523472967),(751,572024227046481959),(753,963886879765110888),(754,9076883578784056729766),(760,9372026984762030350542),(761,1144046262788341934),(762,1080995317645164718),(763,1144046262788145326),(764,1144045712428351662),(778,77682671429246054399647913),(780,8523489359),(783,7969876198701979140116),(815,72544072604081230240448680),(828,508963938873499696),(829,140204444647640),(831,1013430876867526816),(832,17181909208),(837,1416251146015577968656245512340924377781076034),(841,9150548947440507879476),(842,51683154108442),(843,32038784983802034472189980),(844,140200014946439),(849,141304357847136),(852,314468808837270880602240155676),(863,1153061708313116862),(864,100066363441206),(866,17181909207),(867,1085493418707820751),(872,16712081633),(877,1751936540138848260),(878,436895898602283028),(879,1769950940997263366),(880,1787965337157812228),(881,4021768548371941965830),(882,1751958533056086060),(883,1823994134176776196),(884,1842008532686258180),(885,116010624778388),(888,3252489),(889,104465886945415),(891,3285261),(892,81304430810679363213336642),(893,572010485097168925),(894,3186967),(895,3252503),(896,25994340335139282386731012),(897,3350807),(898,3219739),(900,3318043),(901,1008906931979452512),(902,3318049),(903,3350817),(905,3219749),(906,3252517),(908,3350821),(909,3186983),(911,3252519),(913,3350823),(914,1769972931565568044),(915,262462330902642123870004674578),(916,1783483730447679532),(917,14352044320389790793794),(918,1819512527466643500),(919,1842030525603495980),(922,3285297),(924,14499618272979467206722),(925,314465183056012789434508877878),(926,468430990793498671),(927,136347495604245),(928,6678387953955746127964),(931,4649056922774018572332),(933,3350847),(934,123616465476733269268643844),(936,88255274419400942658158596),(937,62129185398829),(938,3318085),(939,7248552027),(942,3318087),(944,14942340130748496445506),(945,14647120165776485146642),(946,14610298737421724516418),(947,218259904036963),(948,224307217989731),(949,136901480038423),(952,2990417),(953,10773348945742050795524),(954,3252585),(955,125909182669013),(957,122407281429727605179383836),(959,1031423831812915362),(960,3318111),(961,96768634462341),(962,38387195225429858958237718),(963,80273342496875),(964,92368775725188),(965,1026900988382969956),(966,954843394345042004),(967,1143994578694602878),(968,38387232159455901655687207),(969,73752555643291295095881863),(971,8302030245798761365556),(974,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,1008886589873487968),(980,8855419053362740609158),(981,657604719426961424),(985,15101255815),(986,1085493419378909320),(992,69824827506767),(996,9187518980838607102114),(1002,1013431426489106600),(1009,140749569384615),(1015,140750240481341),(1017,1080987620258488526),(1018,810728206269186100),(1019,91812912341014),(1020,1117012568181407864),(1021,3984965149811403816965),(1022,1040455772025577641),(1023,572010485164728352),(1025,132506252443861),(1027,572010484829118496),(1029,436895897126084628),(1030,140202833838288),(1031,16711983319),(1033,77380624486822979638263982),(1034,1040457422433869993),(1035,1153045214162247888),(1036,1153061708849963198),(1037,131948576833616),(1038,7423673912400549873440004898406470),(1039,125908847091925),(1040,1085494516071604388),(1041,17114800309),(1046,11274985493),(1053,1148550411634475184),(1059,32989040254996),(1066,572010484829167637),(1070,129757741613093),(1071,544992186539229222),(1078,544994935452770372),(1083,9408663734191759048854),(1085,8855473082259450224692),(1087,959366238378991749),(1089,8855464075059792781364),(1091,3557064733),(1092,32040113302515872980107293),(1093,8855464076159304409142),(1094,8855464092651978825812),(1096,1080990369707925609),(1098,1116972980930379896),(1100,65289927250955013417255044),(1106,1765480327390117934),(1114,247613700556247612757293187076),(1121,121510062096436),(1127,88255274419400942188396548),(1132,103364830945329),(1137,88255422209552704338296836),(1139,1085494519158972589),(1141,127005875314824),(1145,463924093772251215),(1146,8855473083358559150134),(1147,4685887360526050508828),(1148,6778691661),(1149,69825297276990),(1151,46733271162933),(1152,9445881502405955821775),(1153,3837386676579804168214),(1155,130857387319462),(1156,47832447057940),(1157,1085486271747956872),(1158,67624126308374),(1159,51682885394454),(1160,50583374045204),(1161,9408839395470833500310),(1162,123709488226454),(1163,1112492474335928453),(1164,9002984002601855647877),(1165,972894631594729605),(1166,12819202210),(1167,495453140528439366),(1168,123314603042287726832926752),(1169,136350247354464),(1170,262472306053458114634320543810),(1171,32040002622052528690724892),(1172,140202833838296),(1173,1062976521022120100),(1174,1153061709118619870),(1175,122602056712224),(1176,30240126795781),(1177,12818825270),(1178,6510215197),(1179,14563614787),(1180,140200014921878),(1181,38085074302354262623354902),(1182,14429905074),(1183,1040450275608510614),(1184,8523726942),(1185,1144046262788145343),(1186,572017632124526614),(1187,544996034964398118),(1188,1099002018432434381),(1189,572014334059495469),(1190,99517413531784),(1191,8523726910),(1192,140200014946454),(1194,122060287959175),(1195,8486529217774857560160),(1196,4685950429615148949556),(1197,102266461036706),(1198,30240126828564),(1199,127004935749767),(1200,136905573990583),(1201,77076990962235442539315332),(1202,262470492037476332793191841836),(1203,8523364153084907806882),(1204,136904298913973),(1205,968374537145360519),(1206,9076811514592278274198),(1207,117110606307475),(1208,1153054008510218409),(1209,968383332164452484),(1210,1148522370866495638),(1211,12282306695),(1212,1107989974219931795),(1213,459410047710519335),(1214,118761014739080),(1215,490943490231140372),(1216,1108004270019068039),(1217,69825498636335),(1218,5172618633494152180603390147264674),(1219,1121523316177797284),(1220,1153054011597529264),(1221,572019281996062800),(1222,136901480038550),(1223,132502493888648),(1224,172883715232398104363020297572664717205548),(1225,69825498669118),(1226,116010759012502),(1227,14227628085),(1228,127005405552775),(1229,8523395679932774629508),(1230,57732960210173970531426409),(1231,1823994134915096582),(1232,9445818464102981640328),(1233,132502493905032),(1234,67076719288349),(1235,62129185718332),(1236,10805313564),(1237,14832607354),(1238,8523579452),(1239,9076770979992178516051),(1240,4169432590551452655684),(1241,125909249728676),(1242,16711999701),(1243,16712122581),(1244,13540387581146570522690),(1245,2271904730338006202848682145497134),(1247,1148522921024987298),(1248,9003092097790079762628),(1249,1080994216388403336),(1250,391843405627465735),(1251,32989040255012),(1252,47832446869511),(1253,508963939275997220),(1254,77077544220450713630974114),(1255,9076649365212134449314),(1256,572010484829143110),(1257,34088551882790),(1259,954846144130785364),(1260,4501446951832817950759),(1261,8523710556),(1262,140754200477877),(1263,140754200461543),(1264,1080989267109191734),(1265,1153054011731607725),(1266,990910679572979859),(1267,631424382218023636826684457012),(1268,117653515968533),(1269,1148555905367113890),(1270,51682885550135),(1271,572010484829044791),(1272,136903761657940),(1273,153825244167971889534059072963844774395908),(1274,10133700628),(1275,9076829509197229269154),(1276,13540410107939457957927),(1277,12080291861),(1278,140754200477925),(1279,15905800284),(1280,9003042556540749824092),(1281,59379802611732),(1282,59380138156052),(1283,59380138156085),(1284,62128917282833),(1285,414377898519330836),(1286,67076383940677),(1287,1031443076219043987),(1289,604184562976222496840935071894),(1290,81919790981188),(1291,1098981675453816996),(1292,69825297080375),(1293,46732935602212),(1294,67077793423452),(1295,67623992074260),(1296,7248511027),(1297,4169450606599498072132),(1298,103915996954786),(1299,6174695484),(1300,9003042556543501705380),(1301,131948912222229),(1302,67077457747997),(1303,572010484829167648),(1304,46732801359908),(1305,47834259308599),(1306,436900846605959197),(1307,53332622934045),(1308,136905708298456),(1309,50583374045237),(1310,53332153114677),(1311,1031443075883671685),(1312,69826572492892),(1313,29139004432392),(1314,100061262823445),(1315,122602056810528),(1316,53332622876704),(1317,69218862436280206116585609),(1318,8892398111549998530696),(1319,9408965512754617868478),(1320,30240126844950),(1321,6174507059),(1322,136905574113496),(1323,391851654179504150),(1324,1031448573777313925),(1325,1085491219751551172),(1326,117659824472085),(1327,15906611327),(1328,50581561843732),(1329,11275083869),(1330,1144031964371361887),(1331,140202162692279),(1332,1148553160883421371),(1333,2150190460839210870385626239385618),(1334,67076719624269),(1335,999887088206897294),(1336,81919790981202),(1337,67076719550524),(1338,9076811516241478590614),(1339,67077793030189),(1340,136905708208309),(1341,136903761657952),(1342,123151745523797),(1343,123151745196053),(1344,9002984003701568995476),(1345,69824693108765),(1346,92915712581717),(1347,4685981960860659916848),(1348,8412526012622275313716),(1349,1148554810284761257),(1350,1153054011731583152),(1351,16711868629),(1352,495453140528291910),(1353,4058752127208035762198),(1354,9445588749185166082193),(1355,5839167517),(1356,9445881487009235861649),(1357,1108018014988288207),(1358,572024230469492830),(1359,46734747344916),(1360,9187519006128649724039),(1361,9445881483161414942880),(1362,8523409190731657134287),(1363,9076811514592278274246),(1364,9408924972110761820336),(1365,972895730301067411),(1366,1148555359034204343),(1367,140204511772897),(1368,495453140528439334),(1369,8892362084953949020305),(1370,74356280534697629862477956),(1371,815232903663026213),(1372,633893310382804295846721093836),(1373,614092010897345138692159750264),(1374,1144046262788087982),(1375,314470321470415540720478142508),(1376,75566940564456010818404530),(1377,1098994319703179412),(1378,1121527164602957921),(1379,4686026999605779816518),(1380,9445746394417000456352),(1381,1085491217402445984),(1383,67077793423420),(1384,136905708314840),(1385,136904701681880),(1386,9445818433866948690080),(1387,140748361179197),(1388,9076838540030144864311),(1389,1040435979809603759),(1390,896308142047813730),(1391,140200014921894),(1392,103366240837765),(1393,1108012517093875847),(1394,136905574113495),(1395,77681158607051135227404424),(1396,124807187701924),(1397,2150170653798360943369593620054020),(1398,124806717800596),(1399,1153054011731746992),(1400,10847144912743133528070),(1401,9408852906269715513494),(1402,1153054007906115744),(1404,140752589619407),(1405,1031423832416747653),(1406,1108016912255041711),(1407,125908511531156),(1408,1040435979809628310),(1409,1040450275138142343),(1410,9408852906269715611798),(1412,1107986125593821247),(1413,999899734335553686),(1414,1031448024491663570),(1415,140754200223925),(1416,1148550411634221218),(1417,1121527164602876001),(1418,1112521064725446852),(1419,14228299911),(1420,1099010815599329485),(1421,140202833797282),(1423,12685050031),(1424,990910679572848773),(1425,12282282134),(1426,262474421489161483201370275844),(1427,972891881875767367),(1428,77380661380303427321823394),(1430,136905574113505),(1431,9408924972111030050985),(1433,1107986125593870486),(1434,1098981675319574661),(1436,486445941139406884),(1437,53332018757661),(1438,1787965339640979460),(1439,123314603042287727034376258),(1440,62129588469808),(1441,68916741679864182729662596),(1442,118210050556051),(1443,1116994974048518160),(1444,490942942623146004),(1445,69826370822199),(1446,4161200147),(1447,136903627563186),(1448,14429905077),(1449,1117010917235556406),(1450,8302007719553616126097),(1452,53332421550148),(1453,9076798003793396162710),(1454,572010485097603104),(1455,1468225711097044998),(1456,8449559153044570308740),(1457,1148536666665402575),(1458,8117540287063797440645),(1459,1117015317564457080),(1460,454892702778163205),(1461,572019282063188035),(1462,572019281996062790),(1465,277330608654923736974124138512),(1466,103366375375008),(1467,69218973125743050730143876),(1468,544994935452770340),(1469,118210855485468),(1470,4685981960860727042128),(1471,9371914363979785339006),(1472,544997684097597508),(1473,30240126771220),(1474,53332018855968),(1475,69826572492860),(1476,139646433157205),(1477,74962256262172072322924704),(1478,4169432590551452655652),(1479,876636),(1480,88859885128365020432351286),(1481,6174507067),(1482,6174498845),(1483,459414994439020564),(1484,1117010915222388856),(1485,69827176046639),(1486,6973693518111164391586),(1487,9999482888),(1488,72539681652918763341316112),(1489,127008492937429),(1490,53332018831392),(1491,1108007568553975958),(1492,9408924967160140701858),(1493,468429892288651341),(1494,57181383303245),(1495,67076987953229),(1496,262473817100029646078455365636),(1497,3837386691975785865248),(1498,8523702364),(1501,1513271053555212304),(1502,1153061704957354160),(1503,8523702366),(1504,418872699906048006),(1505,130857387729111),(1506,136905372770487),(1507,1085476375001964680),(1508,572024229395554336),(1509,15034196175),(1510,127008694264018),(1511,108312969494662),(1512,9076622338665963864214),(1513,127008023158934),(1514,968378385771700374),(1515,127008761110663),(1516,74357461319984127709347991),(1517,9076798002144061317270),(1519,77077913330979720920457388),(1520,73752740119740881854677140),(1521,981902929958592674),(1522,136348636741648),(1523,2271899778577775274351287710793772),(1524,33854018585804027250196524),(1527,62129185456179),(1528,12684615772),(1529,136347495702621),(1530,9408947493957323702462),(1531,7969952820926124441736),(1533,9408947495606255190178),(1535,77380661294713593589498018),(1536,1040450275608494216),(1537,1116972981131706488),(1539,53332488609824),(1540,125906632220841),(1541,77380661402831873436385442),(1542,122408425186410819356295234),(1543,119688342092277903713206338),(1544,1004420928631717972),(1545,3689691126247949647876),(1546,62129185718355),(1548,69825297096763),(1549,53332622442525),(1550,132503634845858),(1551,1148550411634647238),(1552,15905841244),(1555,959366236432547868),(1556,1153038064986783760),(1557,1080983771162443888),(1558,7859209291242790887558),(1559,118211795656837),(1560,46733270949908),(1561,1085491219751534728),(1562,74357461319984127709347974),(1563,8412688191693260423366),(1565,8523409190181498421300),(1566,633902378359595187678180262094),(1567,1013430876934627488),(1568,1013428127551381666),(1569,9445818447611515347106),(1570,633902378359595188227398795426),(1571,1144046262788169905),(1572,5704925213),(1574,98531513050719486512644174),(1575,33853944789819434383802372),(1578,17614360195764928077450771906454241284),(1579,468430992672694351),(1580,1148538315999994054),(1581,3959857188),(1583,815248300919816325),(1584,55531511914501),(1585,16712081624),(1586,17181909205),(1587,11275051093),(1588,9445746397715736682656),(1589,1153045214162182304),(1590,8302021209458690121872),(1591,69826572509278),(1592,9187577550725990121598),(1593,1031432077814218812),(1594,508963939276062780),(1595,572024230469156911),(1596,12080971861),(1597,631424986754742959877072879770),(1598,1080989266169765993),(1599,95119098560645),(1600,21103786615273720540303786547010330679),(1602,98962556821556),(1603,9445818456959444811936),(1604,1080990365681393769),(1605,7933050310181522538548),(1606,47832446959624),(1607,8302007727800624390277),(1608,140204444647665),(1609,100616589467780),(1610,9076770979996407218326),(1611,959366237707739270),(1612,810701265415307316),(1613,74357424264358147099312296),(1614,1121527164602982497),(1615,50583239802933),(1616,572019281391935567),(1617,572019281861812309),(1618,9445818456959444811989),(1619,1080933736537448515),(1620,9371770247693338419295),(1621,1153061709118423223),(1622,1099008066954502340),(1623,508966138433806372),(1624,53332421566496),(1625,9445818456959444770976),(1626,52232909922324),(1627,5839020087),(1628,125352446664771),(1629,5704802357),(1630,76775645023141754001875113),(1631,3691421725),(1632,544997684567384131),(1633,8523595823),(1634,123709689569415),(1635,1040432130579267720),(1636,9003002018649834406021),(1637,9187469459386929922181),(1638,53332018438166),(1640,136904567357623),(1641,9002898420463094104198),(1642,53329870954518),(1643,9445746345482021298277),(1644,9408852908469007327386),(1646,9150598491986426708088),(1647,16712106199),(1648,9445881516150320775343),(1649,1153061706366836926),(1651,8302016736099391078512),(1652,6308945987),(1653,9445818456959444811991),(1654,9445818463003604230280),(1655,73753330465096332945629348),(1656,140203236540623),(1658,9445881521099398504670),(1659,69825498636355),(1660,130857387704535),(1661,5839020054),(1662,1384611),(1663,9445881514501254799550),(1664,132502493905060),(1665,1031443076219551892),(1666,1031423831812767891),(1667,423386197419933718),(1668,1040450275608510599),(1669,1076430136238858262),(1670,1098977826827509929),(1671,1787984030600568836),(1672,1031441424804364421),(1673,3557179421),(1674,16711868597),(1675,127008962683044),(1676,129757741752484),(1678,436896996301971476),(1679,16711950552),(1680,75262642858011976906588310),(1681,572019281996030039),(1682,311992929976338370547801489474),(1683,62128917299217),(1684,98410317651988),(1685,972894631460708550),(1686,1031424932129833108),(1687,77078245444448234050519202),(1688,125908377051269),(1689,1144046262788145329),(1690,1153061707440677047),(1692,1040435979809603750),(1694,4645228938148338070026940874915892),(1695,1121527164602958022),(1696,1148550411634393254),(1697,2576128490155799620174094440783916),(1698,123151745458197),(1699,88859885128367218314625030),(1700,1040457421293019305),(1701,959366236768223379),(1702,8892344054061624213664),(1703,51682885484599),(1704,490925348289396781),(1705,69825498357789),(1706,67076383744045),(1707,1121530462130192438),(1708,50581092057133),(1709,391858251249369095),(1711,572010484829167638),(1712,4169432590551519699012),(1713,66498779337645340180627590),(1714,39034810449927),(1715,100617059352726),(1719,53332622835729),(1720,53327656263688),(1721,594281042182297085474839011380),(1722,1004372544080191591),(1723,100617059377302),(1724,2040033),(1725,59380137951261),(1726,69826371133527),(1727,62129320009764),(1728,572010484829167671),(1730,53332153114644),(1731,104466222415921),(1733,53332421533776),(1734,508963937866604583),(1736,999917878961578119),(1737,1040455223477985427),(1738,127008694296791),(1739,69826371084375),(1740,1824004582758588422),(1742,2576128491667288936085707345477676),(1743,1022438075987951764),(1744,4686022496006420889647),(1745,30830043577577798159613956),(1746,8486529194685113376822),(1747,7896165820435117408342),(1748,17614360195764928077432756408097587204),(1749,1117016417612955768),(1750,9002826355171669590164),(1751,1085498366040055973),(1752,2435051291319650533380),(1753,1319590975911280644),(1754,1116958684795822165),(1755,136905573982391),(1756,1008926177124515936),(1758,495453140528029734),(1759,4058752127205888016406),(1760,572013781216305199),(1761,999917878961954963),(1762,96768366002309),(1763,14227513365),(1764,2150173130585465956269840052797468),(1765,2576128491062752248309297376059445),(1766,4686022496006420889679),(1767,1040455773166313607),(1770,9408924975409564999842),(1771,8117540287063663362181),(1772,8117526774614708363397),(1774,47832917008437),(1775,1144038015041675390),(1776,46732801130504),(1777,1040435979809628329),(1778,96768365756453),(1779,1315079681447600149),(1780,76775866424604137023455430),(1782,1085493417432424617),(1783,1071983720276615337),(1784,53332018872340),(1785,69825498636350),(1787,9408924967160140628130),(1788,51683154124822),(1790,1148555360108077278),(1791,34156176199688194714189870),(1792,1153061708514443439),(1793,4685972946511357853718),(1794,53332488618001),(1795,140200014921751),(1796,819754093932625941),(1797,8449599694789077630998),(1799,134702926586022),(1801,32038674276312695781498884),(1802,7248502869),(1803,135802303979684),(1804,8892271994812681125940),(1807,8523710524),(1810,2576140873485902440565880637571116),(1811,105011884204135),(1812,2150158270771006118239077111218180),(1813,572010485164728400),(1814,8302025743299115614368),(1815,17614360195764928077464284904494039061),(1818,572024229798355023),(1819,136347495669845),(1820,1008905279020638229),(1822,8302034753247283642528),(1823,50581561843748),(1824,134152566628500),(1825,7248535643),(1826,468430992873914404),(1827,1031427681043259561),(1829,1842020080779714564),(1830,98962288320564),(1831,7248240693),(1832,4169459613798215688240),(1833,2150158270771006118243477641109550),(1834,4169432591651031146543),(1835,1040457421158785193),(1836,17593662578695),(1837,109407246131222),(1838,50583374045213),(1839,100061799948342),(1840,2150175607069896720337864199553028),(1841,136905372270688),(1843,262470492295739762522475110406),(1844,1040435979809603753),(1845,21103705478206154725143263955883868206),(1846,72543998754036393911902260),(1847,9372026980363983839438),(1848,123151745474645),(1849,132506520756388),(1850,136347495407669),(1851,1116958684124717109),(1853,127006881923183),(1855,129757741392005),(1856,135805055565988),(1857,1080925488924762162),(1858,3837386691973973352455),(1859,1035927981732978822),(1860,8486322021958314688646),(1861,91812912316438),(1862,4649056922774018555943),(1863,609133602681357481412095959123),(1864,2555846079644826301157929310846998),(1865,1080933737074270261),(1866,9408956502255955804280),(1867,123157382332449),(1869,140754200338615),(1870,140754200355045),(1873,8523413694878892556457),(1874,15089828501748025819153),(1876,4685950429615350317108),(1877,495453140528324615),(1878,262472608211103519599786893318),(1879,1121515616441466934),(1880,125909249466501),(1881,118209782268051),(1884,8855464099249048592480),(1887,76775866424604137023193254),(1889,1035953269896061033),(1890,16510279843),(1892,69820151979125755559075862),(1893,140202699489448),(1894,8855450587906115731568),(1895,1148544913941913775),(1896,4686017992406793510960),(1899,123709689569413),(1900,7674728292422779461664),(1901,8449568166842706763911),(1902,92365151445074),(1903,124807321936022),(1904,9371981942711529709673),(1906,1144014920800567422),(1908,124809201172684),(1910,8855473082259047522356),(1911,1080990362527146012),(1912,9408920465212465315952),(1913,77077323008161508278665268),(1914,8449626720235536687237),(1915,11275083809),(1918,1031448573777354885),(1919,1040457422299537541),(1920,851282595832701090),(1922,32989308690452),(1923,1040401339421220919),(1924,136347495702561),(1925,69825095983126),(1926,1076480171736342663),(1927,391843407708028957),(1928,436896996302168093),(1929,116011228913830),(1931,572010484829044787),(1932,29139205857288),(1935,98966181159044),(1936,65894242622850078675615876),(1937,9445818456959042052256),(1938,122106193731488467680346156),(1940,1148522370865455127),(1941,4169432591651232735311),(1943,110621398472192531379150926),(1944,9003074083390563582116),(1947,572019281995980887),(1948,1842008535035191302),(1951,4058752127208572772435),(1952,1080956829100482672),(1953,1416247061962520352205627439305109588979318850),(1954,3874280177923510427670),(1955,65894242622850079749456006),(1956,1022417730861678724),(1957,15369674915),(1958,118761216049287),(1959,132505782591621),(1960,56631157776391),(1961,33249297426088228964261943),(1962,4685972942114318180374),(1963,4685941425714160517175),(1964,1148541614467727558),(1965,1148541614467629239),(1966,9076811516241478590662),(1967,1103503968993730758),(1969,8302021240249244057760),(1970,4058752127208975163439),(1971,1085471426193268898),(1972,140204511600855),(1975,1108009217821393103),(1976,1153045214095073440),(1978,4649056922774018572317),(1979,414377896304517125),(1980,1148544913740849359),(1981,7932987261437885997188),(1982,1010191112170163809142314369041),(1983,32040260876468462656159764),(1986,123314344747336098625716290),(1989,9187564016835014967456),(1990,18777536198221792417160497933645725740),(1994,2211045119104011747347490360803356),(1997,2150170653798176453410861072367660),(1998,50583239294995),(2001,50583239622676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec6cb83b70901 0x8b4017885b0d0a 0xce422c8caf1e56 0x3bb442288531702) (w 0x212c24680a110b2 0x75c4288541052e 0x2c3442788270b5e 0x4f442681e31092)) (q (w 0x216a116c22510ae 0x17d44f3805d80ba 0x75c1128eed0132 0xa5c42580a110b2) (w 0x21343cb822d0c9e 0x19040f18849027a 0x21343cb822d104e 0x2660f18849027a))) (q (q (w 0x1a44350895b0fdd 0x89617c8cab0d06 0x8b609e815d1099 0x2134116823700b9) (w 0x78c42481d7027a 0x2641d482971096 0x266096844c80bb 0x212c02e8f071085)) (q (w 0x341a096c84d0292 0x3d409ecf450f22 0x212c274812d10a2 0x174421884d0292) (w 0x4b40f28848825b 0x4ac34a41d7909a 0xf6417288f712ca 0x28644a082a70a3e)))) (q (q (q (w 0x2114429852314da 0x29cc26189db03da 0x4ae02e88430d0a 0x350c5d283bd0131) (w 0x211442982e511ee 0x29cc26189db03da 0x139402e88430d0a 0x187204cc12b09d6)) (q (w 0x209c42682471c32 0x2904736884e8257 0x4ac42b41e38bf6 0x172c4ed85ad03c6) (w 0x75c4258099129e 0x213409688490986 0x4ae273851e8133 0xbac2a2854f1511))) (q (q (w 0x19a43a2885715b2 0x2bc4428871f1a82 0x14c1ac835b0c4e 0x11b448781930412) (w 0x3d46a783af08e2 0x216c02e884309ce 0x1f3a04cc84d0132 0x21146d8812d817e)) (q (w 0x45c4e480230226 0x75e02e884301ea 0x10241ce812d0dd1 0x44c01189c903ae) (w 0x21144298cb1022e 0x210c42680f50132 0x54c493409980ba 0x213442980990a36))))) (q (q (q (q (w 0x213464c805d1086 0x213204cc84d190a 0x4b604c884b057a 0x2e141eb88890f9d) (w 0x21242618e97174a 0x212c42688530632 0x6ca04cc12d0132 0x6f40e2812d80b2)) (q (w 0x253a0ebc23f0302 0x1a3c7b441e58b96 0x2cc4018848845b 0x8de05088590132) (w 0x212a14bc099083e 0x1b5c14b823719d6 0x2be43cb42378132 0x1b5c0598849091a))) (q (q (w 0x28442c82370132 0x212c2438816852f 0x230c04c86d7052e 0x24a404c4237846e) (w 0x14ea156c8c3052f 0x1e5c28082bd82ba 0x212415686cf052e 0x216404c884b0166)) (q (w 0x2cc424848d0142 0x26405088591096 0xea420e429790b6 0xa5c2438ef2855b) (w 0x26214bc09910b6 0x78a14bc29702ba 0x212411b88571c9a 0x34aa0f1c2970292)))) (q (q (q (w 0xc6604c8419091a 0x64c1ecce03075d 0x78c42580f51cf6 0x78e14b805d1086) (w 0x35ca1ecc0f507b1 0x8dc05088590632 0x28fc6458f6e8633 0x373c2438c3b1bd2)) (q (w 0x2124059884b0cde 0x209c44185450632 0x8dc04c80a110b2 0x266a18cc2970d4e) (w 0x1fc42438c3b006e 0x33447b43e98132 0x1a4a1f7c4bd196a 0x2504270844307d2))) (q (q (w 0x2840f182970632 0x13bc2db839a87d3 0x5244258d9d1b2e 0x25041f4839b9092) (w 0x253c1db82e305ca 0x211442981e30632 0x26428a805d1086 0xa5c342823710ae)) (q (w 0x2114429839a83c7 0xedc18cc0990a2a 0x253c17282e30d0a 0x21ec42b8eed1282) (w 0x1744218297046e 0xfba1cdc0a110b2 0xa5c02e884305ca 0x454048811287d3)))))) (q (q (q (q (q (w 0x1cb43998d99045e 0x16dc14681990e4a 0x17746e686790af6 0xe6c05983e9124a) (w 0xedc17182e51282 0x214443d8eed129e 0x210c422885303c6 0x215c04c851500ba)) (q (w 0x1a140508859046e 0xb7c42141e3852e 0xda4425829700ba 0x27b4425439b83c6) (w 0x1aac0f1835906d2 0xa5c02e88430736 0x34f421d87f48737 0x21242468eff0eee))) (q (q (w 0xd941b6884b0166 0x2164413888306d2 0x78c11b80990142 0x215c18c894087d3) (w 0x1a4a18cc297046e 0xb9418c844306d2 0xe6c4a783b705c6 0xa5c02e88430d0a)) (q (w 0x78c11b88570142 0x4144b6431987d2 0xdd473f8b1517c6 0x3d4c42584870832) (w 0x213c31285ad0d5e 0x209c5b685750c02 0x26402e88430fe2 0x21440f1835910ae)))) (q (q (q (w 0xc64776829710f6 0xffc0508859046e 0x112406b8c12820b 0xedc04e88f7088e) (w 0x1ecc33f87f5096a 0x209c0828487147e 0x65c0cc8b6d109e 0x2640ae862b0af6)) (q (w 0x3d4c42581491092 0xd642ba86250d5e 0x3bb4428887b03c6 0x216411b88570632) (w 0xa5c02e88430142 0x2665738a2480bb 0x1b4c18f8f670645 0x35e512805c8143))) (q (q (w 0x2832082cc0900b9 0x297442341498776 0xb244028a2500ba 0x133c0668fa283c7) (w 0x10f41578018846f 0xabe0168480852f 0x1af2111c5450445 0x2f9a18cc6690d1e)) (q (w 0x1abc1f0896518ee 0x32846a14375854e 0x24dc449439b91f6 0x34e40ed8cbc87d3) (w 0x259c1c641db834e 0x10765638a9c87df 0x23121a8c4d706a1 0x345445b441f9af2))))) (q (q (q (q (w 0x15f63338a78887b 0x22dc4538d5f11dd 0x18063b58823118a 0x122c2478ec51f16) (w 0x15f412e86670922 0x2bd448e80a08c4b 0x123c07240a18da6 0x6c0088e4118c6)) (q (w 0x20f2050c6570142 0x357c47786c91546 0x22da33bc0f5015e 0x10f2349c9691222) (w 0x133c34988c50cee 0x19de02e87e51456 0x1f94349c4e909bd 0x19ec4778d15116e))) (q (q (w 0x107c34ac48f0cae 0x2844378677114e 0x30aa050c05d0c4a 0xab2312cef118d2) (w 0x28f445346778a0e 0x122c24788b70e67 0x2ec23adc8c50d02 0x229a3b5c4c318c2)) (q (w 0x18ec5a74791936e 0x1b2474988ee8f2f 0x2846bc88c50eb6 0x263c10d8f008eb7) (w 0xae462183851346 0x33f43408323064a 0x218a15cc6d3048e 0x1acc274837104a2)))) (q (q (q (w 0x1ace170826905ee 0xbfc49988ff1155 0x7f430d85cb0d66 0xc8c19282c9123a) (w 0x318c24586d318ca 0x1ebe069880a8d67 0x1f5c27481571835 0x1f2e3d7889b0f6e)) (q (w 0x11cc64d88ff1051 0x20bc42082390cc2 0xc7c16482bb0f96 0x1acc60e824b05e2) (w 0x122c3698c650572 0x28f440242bb98c6 0x318c24582bb1002 0x188a15dc6d318ca))) (q (q (w 0x92c21283211baa 0x1d6c15d80a08497 0xaee16482728143 0x1d6c05082b91cc5) (w 0x86e10d81b28143 0x20cc4188a3d105d 0x318c368848b0573 0x2272178c6d318ca)) (q (w 0x354c4568321952e 0x1f5c51e89a88d67 0x1722359c6b30fb2 0x106c1c2860b1342) (w 0x31946bc86b28c17 0x263a359c6d30d8a 0x1d6e00680730322 0x188c409838519d9))))))) (q (q (q (q (q (q (w 0x1acc05047cb848e 0x22ac51e88c88d67 0x1b146328d791176 0x4ec69047cf8da6) (w 0x2ef417c8cab03fa 0xe2a0fec0730366 0x17243ad83cd0792 0x7f44c781fb17f6)) (q (w 0x182c1458621043e 0x1a043628cfd048e 0x11cc2c386610da6 0x3d3a0fecc910c6a) (w 0xa2e17981911032 0x7dc239c2ff0639 0x188c1c2898f0516 0x1f3c330858703fa))) (q (q (w 0x91c67e86810d66 0x9a436980a105e2 0x53c5178e7083ef 0x306c3eb41fd8da2) (w 0x53c0fe889d09d2 0x7f63698c650da2 0x31940fe8b891155 0x7dc02e86d31046)) (q (w 0x13144ed41fd8142 0x1f2c2d6889b0fb2 0x208c45688bb1062 0x2c3c6328c630da2) (w 0x17432b89df03fa 0x229a0fec6d303ee 0x208c34a88ef1b02 0x10f40fe8d79118a)))) (q (q (q (w 0x123c300428b83fa 0x9742be84910916 0xa2e0fe828b10de 0x28bc4778a8b1079) (w 0x7f40508791029e 0xbc60fe841f0cce 0x22dc20fc7971b6d 0x229a178c1fd05e2)) (q (w 0x10f61288a8f1d06 0x23bc2748c1b0fc9 0x1cca2bec14f0d92 0x10f445b857d18ca) (w 0xbc44378d79118a 0x2840fe828b00ba 0xa2e3d982be8143 0xbc61288d130fc9))) (q (q (w 0x84a21ec9311679 0x82c2ec8197040a 0xb34423420585ca 0x2c943a480cf05d6) (w 0x10c41ad8a6d0ec2 0x11b421984710c4e 0x3d414981971bba 0xb345c9420b84a2)) (q (w 0x4a609488908427 0x11340178551189d 0x36a22bec95d1406 0x94423182930412) (w 0x1a8c56486248b0f 0x135c1074601918a 0x28cc01a8b26841f 0x1a1435082c90506))))) (q (q (q (q (w 0x180425a840f11de 0x10a421c845b1856 0x246c1a583510c9e 0x229c32e851501c2) (w 0xb244b743518166 0x180447786850d42 0xafc4f284b509aa 0x17405988a706a2)) (q (w 0x28447682f10a2a 0x182e07f891486a3 0x27944a484d51856 0x16f2312c43f0cba) (w 0x31543978c610f32 0x11240a4862f040a 0x8dc0f682cf089a 0x23bc26786851406))) (q (q (w 0x236c58287e51456 0x18944538d9301fe 0x223c470809d087e 0x236c1028c548c4b) (w 0x18bc214842f179a 0x8dc0f682cf0892 0x8444788e11406 0x1f942678a2b057e)) (q (w 0x115433b84dc8c9f 0x1a8c33589290ad6 0x1454057864f11de 0x189415f8c2f114e) (w 0xbc402e8351116e 0xb1426a8cd886a3 0xb1628a86a30c02 0x15c46883490711)))) (q (q (q (w 0xb846a1814b0b72 0x172c16b86af1b2e 0xff435089db0fca 0x30fc2818089096a) (w 0x30ac66283d306ce 0x2cc453888f11c2 0x5443f240898d0a 0x108c05e87c30226)) (q (w 0x22426a8f6308ba 0x229c32e80f51292 0x135c29a44558166 0x11b4662808909c2) (w 0x23bc22a84290872 0x3d405988a7058a 0x1741a887b3116e 0x22605088ed05e2))) (q (q (w 0x2221a8c367070d 0x2cc453408982ba 0x224243848d116e 0x16c2044c0a111da) (w 0x31f464483490a8a 0x115626587e486cf 0x243414982091ee9 0xee434e8a210d4a)) (q (w 0x32c427384e91742 0x1f940a984df0a52 0x22dc07a88e108aa 0x398222ac089118a) (w 0x27243f284df017e 0x166c08b81130046 0x223c470845502ae 0x22446288b701ea)))))) (q (q (q (q (q (w 0x13841d188ee88ab 0x238415f895508fa 0x11f602e87e5185e 0x11f406f80ff0975) (w 0x3dfa23ec05d118a 0x236c44885411766 0x341407f88d1127e 0x54c51588e1087e)) (q (w 0xafa25dc7e5098a 0xb6413d81831686 0xb2411b44dd815e 0x1f9425d8f4109ba) (w 0x8dc3f244bb914e 0x26bc29044dd8592 0x36c45d884030dba 0x46407580ed01e2))) (q (q (w 0x39401083130226 0x148605e8153098a 0xf4c62b85250441 0x23c2908f7f0156) (w 0x4a46d888d111b6 0xce401382d9127e 0x3c403484290c56 0x46436e8b3b01da)) (q (w 0x223c47080af0226 0x13140a98b17017a 0x137441e84bb0fca 0x11f445388c500ba) (w 0x23b4178808908aa 0x54c08980eb0142 0x20f425d80bd0fca 0xbc402e845508fa)))) (q (q (q (w 0x2844768089118a 0x10b41da8aea811f 0x14a407680f100da 0x46436e8b3b146a) (w 0x229c26280cd0226 0x1f940ad87c308fa 0x223c470808f029e 0x224462845505e2)) (q (w 0xed40788aea811f 0x464217842d004e 0x2cec51a81130a52 0x54c26280cd0dba) (w 0x8866038f7e8253 0x120c45381290fc9 0x223c04488c5011e 0x1d92044c45511c2))) (q (q (w 0x27ac163408f8b36 0x1dfa178c1dd05fe 0x132c52943b5973a 0xafa217cd1305aa) (w 0xbbc448445584ca 0x13a41d1447d98fa 0x238402e8b51116e 0x1f9443788ef1d26)) (q (w 0x8f43c182be8747 0xe8c49c805f04ca 0xe8e4378977015e 0x20f225dc42f0fc9) (w 0x27a1d1c8c50746 0x21fc16c88a708fa 0x11f612e80af1e82 0x17226ec8ed107a))))) (q (q (q (q (w 0x22dc15f84dd0976 0xe8c083810301fa 0x50a1d1c8c510de 0xe8a0a1c14707f2) (w 0x42a1d1c0890142 0x40415f410b84aa 0xb8415343f98212 0x9946e182a309c2)) (q (w 0x23bc44c836b057e 0x904243867307f2 0xc6c25a8bf08483 0x48c055895b08ba) (w 0x51a091c43b015e 0x57409181431d9a 0x23bc21d8949091a 0x99415189750c66))) (q (q (w 0x229c14f81a5057e 0x90445b82f70166 0x40c07e82be8247 0x1f0a091c83d0246) (w 0x331c1b9815116aa 0x12d45908c3f0226 0x32c16a86850d42 0xd2c16287e511de)) (q (w 0x11f4453805d091a 0x3ac08388b70166 0x57403b800d001e 0x26443e089648287) (w 0x12fc268862f04a6 0x15044d6826f1296 0x23bc46888910d0a 0xb1477e80cb05aa)))) (q (q (q (w 0x11f4453805d091a 0x3c44788e10166 0x1f9417b8edf02ba 0x50c59181a711b6) (w 0x13fc5ed893c801f 0x3c45b84870ce6 0x23b441e81230286 0x28404483a310de)) (q (w 0x22627e8b28801f 0x2f5414f87e317a1 0x205a091c3010ce6 0x50e24384210dae) (w 0x170a0a3c2d51c3d 0x2cc41742418486 0x1f62162c8310547 0xe8e151889b01b2))) (q (q (w 0x3403b88eb0a95 0x10841628347073e 0x135c40143478286 0x30ca1a3c34708fb) (w 0x4c26a845b0066 0x123457c834b091a 0x34c50544bb8dae 0x22ec05988aa89bb)) (q (w 0x1e0c0ef85c88a43 0xb1436b82471312 0x3c0a183470976 0x16b419c885c868f) (w 0x200405988048977 0x1740e383a28a4b 0x149436b815d15aa 0x1f6405987d6838f)))))))) (q (q (q (q (q (q (q (w 0xcc41998a5a8747 0x12341d88019003a 0x123436b8c6a8a97 0x16402b829e8ad7) (w 0x152c0ae856a8b63 0x20842fc454b838e 0x26242e481cd03f6 0x15ae36b824715de)) (q (w 0x71c2a584d51005 0x17e20e3c347001e 0xc04044831d163e 0x2264fb8815046a) (w 0x30dc2b58d3517c5 0x310424384210dae 0x2bbc620808919fa 0x19cc36b824719fa))) (q (q (w 0x3dec19983868113 0xe1a11ac1090202 0x6400e854b8662 0x310411a896d17c6) (w 0x1fb42b5c673090e 0x2f8a044c4210112 0x121c0808aab12da 0x10842b546018ce6)) (q (w 0x75427a8cea8ad7 0x22421b8f6f0762 0x1b5c0e386730ad6 0x1fb2044c347001e) (w 0x8d409141c799fa 0x121c21086d70482 0x8d60a38b7a8247 0x83a091c1c70245)))) (q (q (q (w 0x268c162420f891a 0xe821d8c06300ae 0x149423e83b101fa 0x17c2fc43b188fa) (w 0x11146bb8aef0482 0xb141cf86d7048e 0x48c23e83b10a4a 0x17e00783470112)) (q (w 0x9d2044cb5100b9 0xb4c70f812383d6 0x8940a78a4683d7 0x3612112c6cd02c2) (w 0x4ec4a842c590aa 0x391a1a3c0091752 0x2afc7a143b1876a 0x26b45d782d7059e))) (q (q (w 0x22bc2a085910a52 0x13a434288791162 0xec45a884eb09ca 0x31c0a98cfd05de) (w 0x16f21dac28709d2 0x11161dc840d0ee2 0x17451b83b51951 0x2d443ec43b58d4e)) (q (w 0x14961bf847e88fb 0x3aa223ec4e908f9 0x1741da847d0fc2 0x35da23eca63076b) (w 0x309c00f8dad01fa 0x25dc3eb865d10fe 0x132c23e825d19fa 0xed602e83b50986))))) (q (q (q (q (w 0x11744f28b210669 0x1cc2b6447d8cba 0x276c53684f28ad7 0x26b416b82cf12b2) (w 0x1f5a279c4cb0d0a 0x20ca2b6c4c30996 0x193e4048625939e 0x27c41982ef12ad)) (q (w 0xbbe32d865d113a 0xbbc12e864f1669 0x2a0c0c7889c8cef 0x1f6c13f82c9139e) (w 0x97433b87a50152 0x25ba0c7c2ef1012 0x118403187a50c4a 0x20ca312c25d1012))) (q (q (w 0x124c312867790fe 0x11840318465031e 0x317a0c7c25d1012 0x2b844198493848e) (w 0x22b408087a50c9e 0x9742308063031e 0x2a43d2418f9012 0x5f43c1807304f6)) (q (w 0x90e16e8243129a 0x2a445682ef04fd 0x20ca230c25d0202 0x20ca0c7c18f0486) (w 0x11843d280571346 0x59a121c29d0626 0x19dc385429d896a 0xb243ed8a83113a)))) (q (q (q (w 0x17412e818f0486 0x28946bb8832831f 0x15ac41942439012 0x255a230c96f0f4a) (w 0x227404f88330762 0x19cc33888ad08c2 0x149423c44619012 0xbbc45682a709c2)) (q (w 0x2ccc686894d0c72 0x20cc14282e104ba 0x1186121846105df 0x90c230831305dd) (w 0x3c05083b5031e 0x6c20c7c05d00be 0x6c618e89711622 0x67c420816d068d))) (q (q (w 0x3402121c16d144a 0x2b7c77288410306 0x2094180829f04ba 0x97416e824315be) (w 0xbbe4ce88408487 0x285a189c2871265 0xd1e45580bb0cba 0x209477083b11081)) (q (w 0xec46f188408763 0x124c42042ef85de 0xc4c1428b7f15c2 0xbbc04f88bb0ce6) (w 0xbbe0078243068e 0x1a6456f81f90361 0xbbc33682f90d9a 0x974007818f0486)))))) (q (q (q (q (q (w 0x2f8c23f418f80ba 0x7e601983a68363 0xc72121c0fb0229 0xef419f42398472) (w 0x3892177cb791c8a 0x1b242fb4313898e 0x3abc569433f8da6 0x38246c28862868f)) (q (w 0x218474e86150916 0x38a21a3c34715a6 0x123c1a343b1819e 0x3a8a1a3c82915a6) (w 0xed62a28e9b0c22 0x15921dec4410039 0x2e2220c26f0182 0xed466844618b8e))) (q (q (w 0x124e5e28346876b 0x261c0b98a31105d 0x2e4230824f0792 0x194c33181cd15fa) (w 0x2b144da803f00ba 0x2d44c640b98a8a 0xd341d382650ca2 0x6b42a286530cc6)) (q (w 0x2a8423089c103a2 0x2e419f8abd073e 0x1514562803f0ca6 0x3a743648493015e) (w 0x1f240ed40b5868e 0xd1c24980b5015e 0x2d453d8ad2816b 0x76c5eb80e6816b)))) (q (q (q (w 0x2d46f783b5015e 0x2d63298545068e 0xdfc69989cd198d 0x1ff42c28ea307e6) (w 0x2e60d380af0cc6 0x257c073c0fd066d 0xc040d38c7f03de 0x6b63268e69015e)) (q (w 0x6b46e2899901cd 0x258405c80db034e 0x1a0435b894281b7 0x1ff42c280b907e6) (w 0x198c06d86371c1e 0x1b244ef40b9834e 0x39e26189da81b7 0x21cc4118e090891))) (q (q (w 0x218c261842b01ce 0x16bc247848b10c2 0x219443780b510ce 0x145475740e78172) (w 0x2182073c0b901ce 0x195443988651946 0x1a046ab86c90daa 0x21bc05a88670ace)) (q (w 0x2cb205cc0e70172 0x6b602e80e78cae 0x20ba0e8c6551659 0x1740e887cd01b2) (w 0x2482073c0b901ce 0xda413c41d18dd2 0x3d7c34086b50916 0x122c1b48b130c6e))))) (q (q (q (q (w 0x9e622181db95ca 0x9e41a3c9b5105d 0x76a05ac0b9016a 0x130c76e41db936a) (w 0x2d441883470856 0x2e407388330172 0x2e62fd80a0816b 0x172c6be40b5816a)) (q (w 0x9e65c488ba81cf 0x29521a3c4891a3d 0x17ec0fb437f8cae 0x122c1bf805d03b6) (w 0x364c3c741db84f2 0x377c01b838f00e6 0x122c0ed88c91b2a 0x2b44420827906d2))) (q (q (w 0x76e33182790916 0x198c0ed89b71155 0x98406f828283b7 0xed62718df883ef) (w 0x1f5a230c5af1445 0x1f5a249ca3d1e1e 0x17451e849302a6 0x76c06d88230caa)) (q (w 0x3c341c74493816a 0x532292c38d01d2 0x1604158461189c2 0x33fa158cabd1a66) (w 0x26fc54a45818bd6 0x2b8c58145eb9532 0x16bc55b8b8c8c4b 0x3b5c01b464f8986)))) (q (q (q (w 0x103c6628f468cef 0x4c79046958832 0x15c03185248d67 0xdfe1bf805c80c7) (w 0x2d940708b211585 0x25c0f980808a4b 0x643d440818136 0x18544ee409b803a)) (q (w 0x7ce1bf805d0cc6 0x22b230ac48b06fd 0x6b430a86b59ce2 0x6b4248889c835b) (w 0x6b61bf848f06fe 0x20c230ac0190d65 0x1b4e1bf86b38916 0x1f5a399cf070925))) (q (q (w 0x37fa3a4c48f1abe 0x132c3ff475b8ba6 0x124c34987488ee3 0x6b41bf80b501ea) (w 0x122c52088ae8d27 0x2840f9869306fe 0xdfc24781ad0ada 0x6b406d81da835b)) (q (w 0x1a4c369805d0cae 0x54c262822081b7 0x76e62c809a835b 0x1a020f9c2670779) (w 0x198c2c4821f067e 0x30dc1f6821f9a7e 0x2b4c52a86551a7e 0x3d421583a48443))))))) (q (q (q (q (q (q (w 0x198c56288ad113a 0x1b241584267816a 0x2842fd82b90d02 0xda4133836504d2) (w 0xac606d8ad304cf 0x295432a82670441 0x2952110cad301b6 0x14246dc42678c6e)) (q (w 0x12cc05583308573 0x88219fc4591992 0xac2110c6631472 0xe7c52a821f0caa) (w 0x87e6bc82670442 0x11b41ed897b0521 0x36c128856708de 0x226a110c0b501ea))) (q (q (w 0x123c24888ad084e 0x99e06d821f0916 0x99c07a82210525 0x88605a80db04a2) (w 0x226c2618a1d0141 0x122c2478491115a 0x99e1108627043e 0x99c21587331139)) (q (w 0x123c24880b50442 0x39c2494221843e 0x124444e889f193a 0x39e110821f091e) (w 0x1ca43ba85991509 0x82447f82d3059a 0x23044198ddd0526 0x19d407a80e7147a)))) (q (q (q (w 0x124405a82510ace 0x1f6411080db043e 0x944689821f0916 0x118a05ac0b501b6) (w 0x64c6a040db967a 0x87e16a869e81cf 0x8861698d510d3d 0x1ae41cf83ed1571)) (q (w 0x1f7a133c2ad187a 0x3fc23c42919506 0x10ec34a42b1887e 0xe9668987d886ff) (w 0x1a2a1dec0d90fb5 0x150471a8a41098e 0x109e2e686850b1e 0x124e2d98175195d))) (q (q (w 0x15322cccc711065 0x14f429b841909ea 0xab229ecf71090e 0x269402e42ad8cd6) (w 0x834791854c8b67 0x1162331c15d09f2 0xdca1a7c7d5069e 0x348c359406180c2)) (q (w 0x35e441980b5106e 0x31e2345c0b9107a 0x1a2c42086939046 0xb7413e468b93e2) (w 0x3bdc41942dd8312 0x203c41a46959af2 0x148c53284c31482 0x2e441e86931082))))) (q (q (q (q (w 0x1a546bc88330986 0x20bc32a867a8d27 0x16ca32ac68b0d26 0x12c407f810f185e) (w 0x29941e78665086e 0x1f34265852309c2 0x1a5442086851066 0x2e441e8d790caa)) (q (w 0xf3e3458693105e 0x21022d9c4e9146d 0xf1c25346558a22 0x1721e3c65d192e) (w 0xb8423144a7885e 0x18d432e86bd00ba 0x1174254892c8cf7 0x10bc02e8c9717c2))) (q (q (w 0x3ac25885150cf6 0x19ee21b866b08f2 0x31ea188c31119a5 0x334c18b8a250bda) (w 0x12a425783110d86 0x325c1e38be108ba 0x19ac25885150fda 0x129c33d86cd086e)) (q (w 0x20d416a89a68623 0xc4432e865900ba 0x195433d86cd107a 0x1d92188c8410996) (w 0x356c37085650b72 0x189c34380c501aa 0x356435088470d4a 0x3472062c25105aa)))) (q (q (q (w 0x27146d840d5817a 0x45c50480bf0192 0x20f426580f502a6 0x189c47943c79056) (w 0x132c16a80c50d42 0x20d47618e44818b 0xa0c17881730312 0xce4062805d144a)) (q (w 0x190c5f0845f095e 0x338435e88370c82 0x20ac1e386cd19ea 0x20fc28a87ed1072) (w 0x2f82062c0bd079e 0x2f406286470d1e 0x31668e82ff0a2a 0x17436683c71705))) (q (q (w 0x18cc31a865d0d7a 0x137a062c2ff018a 0xc4441880c509c2 0x20ac09440c59082) (w 0x31441782f19072 0x1b840478db0818b 0x8c05f89c909ce 0x347408b84df1962)) (q (w 0x20e441580f502a6 0xbc441784831062 0x3564746408f818a 0x23e04787cc818b) (w 0x1e22188c82d0225 0x2f540808699185e 0xbe43e6842f00ba 0x404188882e8203)))))) (q (q (q (q (q (w 0x10bc02e8bd501d6 0x20a43e6815305f2 0xc4659a805c8203 0x20f457d87411069) (w 0x25445d48c971926 0x20bc02e869904ba 0x148c2708a97085e 0x298c41487ed02a6)) (q (w 0xf3c41f81011062 0x18d4323845e8203 0x23c08087cc878f 0x121c29d408f9082) (w 0x23c41986cf09fa 0x141442041019082 0x14ea253c08f1066 0x210436784a7091a))) (q (q (w 0x40441880b3105e 0xf3c41f808f1066 0x2404116854c8203 0x404367852b0786) (w 0x23c41980b31062 0x14f442083cf107e 0xf3c41f80b31062 0x210404788330d9e)) (q (w 0x23c2468832845b 0x24a2253c22d105e 0x1b3c17f8ce30faa 0x129c080808f1066) (w 0x406420822d105e 0x106420787770a99 0x402116c83f18fa 0x23e047883302ba)))) (q (q (q (w 0x5bc417848d0cc5 0x20fc36b808f1062 0x20ca080c143079e 0x63a0b7c10105e2) (w 0x17ec0b788291aa6 0xf3c41f81011066 0x11320b7c7cd011e 0x30644b242f18aa2)) (q (w 0x20c4532898314da 0x7b435388391056 0x23c342869d0d42 0xa9c6a1873a894f) (w 0x2afc16787cc895f 0x20dc7618541189a 0x1d6425784e11746 0x20ac5f387390a92))) (q (q (w 0xf3c41f85fb1072 0x20bc23281ed011e 0x3c7c5d3452b82de 0x157c64b863f007a) (w 0x19641a48aff0ab6 0x16e4270883512aa 0x129c241852b14da 0x16b4350816f105e)) (q (w 0x1a1408088330d3a 0x16ac5dd44a7811e 0x306410887250ede 0x264c4a085230a3e) (w 0x7b42fd883909ca 0x404419869d0d42 0x147a295c08f0d0a 0x14ac253861909d6))))) (q (q (q (q (w 0x298c04781011066 0x1eb2080c1011066 0x1fb450486a115ae 0x1a9c28a86d90d0a) (w 0xf3c0478101107a 0x345c41a44a794c6 0x1f34443825f02e6 0x20ac649828500ba)) (q (w 0xf3c41f808f1072 0xbdc3388101107a 0x197c1b28c8e850b 0x97c41a803f1a2e) (w 0x23c41c882b0f9a 0x40441e83cf107e 0xa142538833091a 0x97c6e48a40850b))) (q (q (w 0x2c341bf85348a57 0x9321bfc777091a 0x17cc1ac81ef0826 0x80439e8b75142e) (w 0xaac16a82e700ba 0x1f5435087cd0592 0x20d432c837f096a 0xedc39c87430a56)) (q (w 0x173427084ef09da 0x20dc6448a9d095a 0x20e4415815d050a 0x40441e86a70fda) (w 0x1a141e7883f0886 0xa1c2538833011e 0x20d412f87cc849b 0x3dbc3ea881f050b)))) (q (q (q (w 0x93441884370ce6 0x40441e88391056 0x20cc1e7883f011e 0x20ac142424d894e) (w 0x20fc047883d1072 0x3c7c48a4285879e 0xd2457f834f06fa 0x1e2414287770cb2)) (q (w 0x129c419848d0202 0x32fc3e64285886e 0x20a41428c2f00ba 0x1ecc4194285849a) (w 0x36fa142c285094e 0x2a747ab8f3f011a 0xe52046c0f50b9a 0x2d2c1db84ef05ca))) (q (q (w 0x1a146cb8941129e 0xd847aa82ec869f 0xf640ce87210eba 0x2341a785d50ba6) (w 0xd9a1b0c0f50d0a 0x31f4644865906da 0x20e4415804506c2 0x20f404783cf107e)) (q (w 0x20cc24684430202 0x20c41268829094e 0x27940c64367850a 0xd42e284d70f12) (w 0x15141c8855b1382 0x8b432c83491a2e 0x123441f8c7d1912 0xd5435582ec845b))))))))) (q (q (q (q (q (q (q (q (w 0xd841ec800100a6 0xd9c116808d069e 0x93441482851062 0x20ac34284a71066) (w 0x20f404783cf1072 0x112a116c4430202 0xe2c19c84471d5a 0x11457188330852)) (q (w 0x2f6461a89150362 0x20bc3f688391056 0x15143378369045a 0xea41cf83ed07ee) (w 0x32245e185f107a6 0x4041e7883f18fa 0x1e22022c08f0d4e 0x1fb41fc81b1087e))) (q (q (w 0x1eb40698d708363 0x20cc1c5806900ea 0x1740d88c41069a 0xea402282a5007e) (w 0x17c41fb83ed073e 0xda43378bc30a8a 0x1a9c3f68c7d1912 0x8b4417808f0202)) (q (w 0x27ea022c3cf107e 0x55c69381191952 0x1a9c03480750f5a 0x20bc0478101107a) (w 0x26c441a424d845a 0x9341c58339069a 0xfdc1f681b11066 0xa941cf83a91882)))) (q (q (q (w 0x1a9c3f68de90b06 0x20f4116882f008a 0xda4339808f0202 0x8b4416882e8363) (w 0x9340d687cc849b 0x8b44178839035b 0x365433b424d906a 0xda41268833090e)) (q (w 0x20ca126c1b10a8a 0xfe423d8487035a 0x19cc0808839049a 0x151441a822d105e) (w 0x6b61b481b10c96 0x124424682a3107d 0x9362888c0a8363 0x2982103c4cb040d))) (q (q (w 0xc4c6be42858996 0x986130805c8547 0xd362ea8b9b0c09 0xb341298b870881) (w 0x1bba129c68514ee 0x133c09b41218242 0x5f60be805c826f 0x17213ec27d00b9)) (q (w 0x9fc02e42818502 0xb6e16d805c84ff 0x172141c28300b9 0x9a4071427b84f6) (w 0x37e06f805c81c7 0x172070c0e100b9 0x197402e43618cae 0xfde32d805c86cf))))) (q (q (q (q (w 0x1720c1c18300b9 0x61402e425d84ba 0x6260c4805c830b 0x6320c5c18b00b9) (w 0x9a40c8418d84d2 0x9de13b805c8323 0x172209ca1700b9 0x254402e4441922e)) (q (w 0x129e55d805c888f 0x172295cafb00b9 0x2bb402e453d95d2 0x15461348b1e8a9b) (w 0x1722b2cb5300b9 0x309c02e45ab9236 0x17ce614805c8b8b 0x172113c22700b9))) (q (q (w 0x352c02e40098012 0x195e1348b608cab 0x17232dcc2f00b9 0x358c02e465d9a5a) (w 0x198e616805c8cbf 0x17233dc82300b9 0x385c02e468b9bb2 0x1a563a0805c8d27)) (q (w 0x172359c2691c71 0x2f7c02e46d39602 0x1cce4e7805c8ddf 0x17216cc2d900b9) (w 0x391c02e47399cae 0xe661cc805c8e83 0x1723a4cd4d00b9 0x378c02e477f9d62)))) (q (q (q (w 0x1e46698805c8f07 0x3c7a3cbcacb00b9 0x279402e47a984d2 0xad615a805c8f5b) (w 0x1721bec37d00b9 0x9a401d47c392de 0x1a6634c805c8077 0x172161c2c300b9)) (q (w 0x9a42d042a98552 0xdc613483708b43 0xeca3c9c2690f25 0x344402e43b384d2) (w 0xfe01f805c8f93 0x1723e5c2691495 0x26402e46eb8dd6 0x7de0fb805c8133))) (q (q (w 0x2dda23ec47d00b9 0x88c02e426984d2 0x17ae2f5805c8447 0x172327c64f00b9) (w 0xb7402e45258a4a 0x112c3178a3080bb 0xcd216ec027004a 0x14e2147c43b051e)) (q (w 0x133c1d145398a8a 0x218c12883708f9f 0x1f5606683a286e3 0xfdc0c2853d0ac5) (w 0xb2445785ad0672 0x8dc12f89db089a 0x158e43c88b3099e 0x1abc15383e11249)))))) (q (q (q (q (q (w 0x158c1d147e38d0a 0x14843cb87d5116e 0x57440283710732 0x2cf408a43719136) (w 0xdc61b888308733 0x226c2b1c0d90745 0x40c07e879c8fab 0x35c3a088308207)) (q (w 0x2ac427088af1616 0x22c42c985cd18de 0xbdc14f86d30326 0x57440284470a42) (w 0x1a92369c3710faa 0x1cea3e7c2c90f9e 0x180c29085d3124a 0x2dd431a8229155e))) (q (q (w 0x21e445983110882 0x5741b8825d050e 0x1f3c70a88f90a2a 0x226c3ea85af0b2a) (w 0x1b3c70f85208883 0xbdc081831f0882 0x1b4c44d85af0f9e 0x30c218fc15d06e2)) (q (w 0x14ac16483a3017a 0x22bc08183f70622 0x1f5412e86d3063e 0x1d22081c3711136) (w 0xdc408188b70ac6 0x40e402889b02ba 0xc8c19282fb03c5 0x17c43186d702ba)))) (q (q (q (w 0x78e41888b7048e 0x394a097c12f022d 0x180c72182ab1736 0x25044a78e1f1b9a) (w 0x1fca17dc685076e 0xb24141431f881e 0x110657e85f486e3 0xab2290c4871801)) (q (w 0x14ec659831f1b2a 0x207c454452b89fa 0x1a8446984b5099e 0x340a2b1c685170e) (w 0x16c33182a90c96 0x17d61be83870722 0x117c0ffc1ff1e61 0x22540c580e10086))) (q (q (w 0x15342b0404386fa 0x10dc2418b628317 0x339c2fd809a8c07 0x13d436b8ca48da7) (w 0x237c36782ac8e93 0x1d2446d85af046a 0x121c14b8aa70cbe 0x204440f88cb086e)) (q (w 0xcfa11acd9509ea 0x18cc31e845d0f66 0x365427a8811046a 0x1e8a11ac437090e) (w 0x18cc22e80a90f66 0x2a947b783631bae 0x10dc2438915081e 0x10640ae8e2c855b))))) (q (q (q (q (w 0xab411a86d2867f 0x2e0c3f44235867e 0x23c2156c41d10e6 0x2244156440f98de) (w 0x4a156c567081e 0x1ea409c8cc9082e 0x10dc2438f6f14ea 0x10d400e4139867e)) (q (w 0x38c48a84770036 0x18cc31e8cc90f52 0x103e19f8437090e 0xb542b18e9511e1) (w 0x105e24388ed0fce 0x172c744891f1069 0x29a20cc567149e 0x3a3435585871d1e))) (q (q (w 0x118c4ae854f03ce 0x138412888471206 0x219c12f87d0883b 0x1064007841d10e6) (w 0x4fc20b88911036 0x108431a84b30236 0x2c84009803307fe 0x14d40108ccb1992)) (q (w 0x4e41ac80eb0f52 0x103c7b78f5d14ea 0x2dc40f8437090e 0xcfc11a856705d2) (w 0x46e3d984e1017a 0x1eb420ec803057d 0x121c3d9811b0cb6 0x13d42078b5a8237)))) (q (q (q (w 0x1eb40548915003a 0x103e19f8487002a 0x121c3198cc90839 0x10d620787b3086e) (w 0x10763d9865b0839 0x224420c82ad001d 0x12cc210813f082e 0x4c01985350c6a)) (q (w 0x4e46658cc91642 0x3d741ac841d01c6 0x13fc21a8f6f14ea 0x121c08d840f0f66) (w 0x159c174881f086e 0x46e05e833f046a 0xba43d08cbf003d 0xa5c1b3845b0696))) (q (q (w 0x10dc08d845d0c66 0x12ca09cc487067e 0x7427a8b5b0162 0x18cc31a8f6f0272) (w 0x121c19f811b08ba 0x91c4c440b1886e 0x182c00e411b8dae 0x4e605884d709aa)) (q (w 0x115c1c48d9103f1 0x117c1a5828a827f 0x2f8c27d8f5f027e 0x121c057809b063e) (w 0x2c426b84d5086e 0x24641d341f98272 0xd8c7af8437027e 0x172408d87ec827f))))))) (q (q (q (q (q (q (w 0x1ecc09f84d7039e 0x2c409c842109f6 0x4fe0fc86c7090e 0x75400983330a95) (w 0x7e4210813f0032 0x2c426a84d70272 0x15cc45040b1890e 0x341c7838471128a)) (q (w 0x4e644d84e901ea 0x4fe6838ec908e1 0x321a0e7c3d91b7d 0x46e36b811b14be) (w 0x46c57784e11a15 0x227436b815d048e 0x46e44d80f50272 0xe8a046c5930119))) (q (q (w 0x37fc1ca89db09a2 0xb9417184ef09da 0x21d445182df027e 0x23445080f50a2a) (w 0x4e644d88a70d0a 0x3d416f86ab027d 0x7e66be834e83ab 0x228478381391139)) (q (w 0x1a1444d85fb011a 0x229c08d882e811b 0xbc709408d811a 0x16bc59c8461172a) (w 0x1a3c28386b88237 0x190c14041398cd6 0x5242be42358c66 0xa2e34284c3089a)))) (q (q (q (w 0xa5e5018b490af9 0x1f9a156c9f308c1 0x1b345de433f8746 0x6142af434f848e) (w 0x130c08188ac8747 0x1b3411c43d98886 0xd5e1e083568473 0x91c36680d708e5)) (q (w 0x391406086e28783 0x1644518855512ba 0x1fa207c2510a82 0xf7c04a809302a2) (w 0x8c4626839318ae 0x1ba439b86f50ebe 0x1e7404e86e70dc2 0x1dc03c80730f72))) (q (q (w 0x5d40bb81bf00d2 0x6641e0840f02e6 0x251c48f8193032e 0x21e440285910a82) (w 0x17a42e5824710c6 0x25645b85e11162 0x27643182510749 0x27408281d703b9)) (q (w 0x17842f48095115e 0x35ba04ac8b7100a 0x92431087b907fe 0x22b417f86bf09c2) (w 0x1b34123809503c6 0x1f6204ac831116e 0xd3c399809d885e 0x17c33688ad1062))))) (q (q (q (q (w 0x25645b8805012a 0x22dc04a81fd1171 0x4160ae8796812b 0x1f420dfc6290d3d) (w 0xf0c26d41d785aa 0x92616a828483fb 0x20cc294814f00c1 0xa1670287a680c3)) (q (w 0xd3e3ed8a430f75 0x10941a7842f0509 0xe1c03483ff0842 0xa1625a8349071a) (w 0x19c44ae82490fa1 0x340c05e80ad1582 0x5cc26d84390952 0x2f2c1b98d170aae))) (q (q (w 0x1454142865908ca 0x257449e87d0815b 0x156c2af864d02e6 0x12d432c89db0b5a) (w 0xd3e1a48aff017a 0x53c0ab824b0f4d 0xd3c3f486cd0c3e 0xd247a58a610592)) (q (w 0x92e57f80bd096a 0xc040ef87a90281 0x91c1a48ded1e96 0x92605e8248869f) (w 0x92a1d2c1530c3d 0x1f62124caff0492 0x2b412489e9074a 0x221a056c4b50692)))) (q (q (q (w 0xdcc68b824982e6 0x2b414287db1796 0xe9629781448497 0xfc41fa83f30c42) (w 0x634055801d0372 0xd40fd80e30f52 0x1904740855b1a06 0x10841a486590c7e)) (q (w 0x6e63da84d70eee 0x2a6c01a801d0665 0xf067a585451a2e 0xe9429d814f0231) (w 0x2a405e80690842 0x3d2c1998a0f0156 0xf041b983f5079a 0x1ed43bb84d70372))) (q (q (w 0x340a0dcc2850496 0xd2403b80330f96 0x92c3da81b9050b 0x1a142d6821e8373) (w 0x244c31f88c90ab6 0x10dc1a48659174e 0x924739421f8162 0x1ea410f84a509b6)) (q (w 0x2c43ed8aff050a 0x87a124c0ad0372 0x20ca10fcaff0152 0xf42af8617038a) (w 0x7f4252821f075a 0x2c43ed82490722 0x3d2c05681b915fe 0x155c1b940ad8692)))))) (q (q (q (q (q (w 0x1ed426d41b9873e 0x9a432580731632 0x341d987931a06 0x2b61a48659015a) (w 0x192c21d8ef501c5 0x1964056845908b6 0x104476d40ad8692 0x10ec30a8657066a)) (q (w 0xd4210fc3491e96 0x136a124c0190822 0xcd41c382b50842 0xdf47a583330742) (w 0x3d32125c349015a 0x16aa124c2490836 0x92a134c77f0c96 0x2b413483490492))) (q (q (w 0xea41ff80608493 0x3d3425584b50eee 0xeb431f84b10a8a 0x12941be8f4b04d2) (w 0x10e41a480ad056a 0x185c0e140618492 0x16c03380610746 0x3d2c13483ad1e9a)) (q (w 0xd24056824906fa 0x4640a7814480b7 0xe34034805700aa 0x129468180bd00b6) (w 0xeb421c82b50956 0xdf47a582690492 0xc9202ac349015a 0x20cc2948057829e)))) (q (q (q (w 0x61413b86170c26 0xffc02a89b30ab6 0x340c15a84b51e9a 0x9243bb8439075a) (w 0x3d2c056837d04d2 0xc9202ac3490cb2 0x218a02dce1f0592 0x149c05e84e912ba)) (q (w 0x16c25a814f02ce 0x185c309828f13b6 0x3bfc0b980bb0b5a 0x345c60f8cad1a92) (w 0x19647a584430e72 0xdec1ff84830692 0x1f6202dc22d00aa 0x15c293406189d2))) (q (q (w 0x184c30b83ff00c2 0x16b470f82c91aa6 0x8b40c280550906 0x1efc0f5831280af) (w 0x149c6cf8157017a 0x38ac2748d7d096a 0x156c6a98c5b0fb2 0xffc241865900ae)) (q (w 0xfa402d8349084a 0x6140b98055091e 0x2f414e4057845a 0x25c202dc2751c7e) (w 0x16c16486cd05fe 0x2ec116818502e6 0x1f1a02bc44300ae 0x16e4ed852902ae))))) (q (q (q (q (w 0xe1402b8a4d0abd 0x15e02a8349045a 0x18621d84390c29 0x1e944ae81a510c9) (w 0x268c0e281df02e6 0x15c1c28a7f048e 0x123420d841100c2 0x29341d140ad80aa)) (q (w 0xe141a480ad030a 0x15c41940ad80aa 0x123420d841100c2 0x3794443414580aa) (w 0x16b41834249848e 0x6141d180df03ee 0xe141a486590492 0x15c0a280ad0fb6))) (q (q (w 0x123420d841100c2 0x5cc639405780aa 0xb5468988870c52 0x15424683490fb6) (w 0x51603982d8815b 0x59c34580df0f4a 0x15424683491e96 0x114c1b886a483ef)) (q (w 0x15432c81f7096a 0x19341a483a30b5a 0x2b605681851366 0x2c6477e821f0309) (w 0x2b432584391366 0x182452740ad8cb2 0x2b441941f79032 0x772056c055091a)))) (q (q (q (w 0x144c1fe8a690116 0x98432842498bce 0x17040c4855e8497 0x17742b989ba8313) (w 0xebc4f78bbf128a 0x276c17284c70972 0x13a414380b71be6 0x132c3ec426981ea)) (q (w 0x2b402a848313b6 0x17ec13442778b5a 0x9a605682770b5a 0xebc4f7878506a9) (w 0x33c13bc4e901ea 0x22c46e08c54850b 0xa1c05b80cf04ee 0x2e3c31880a304a2))) (q (q (w 0x12d4342817118b6 0x9444ae80bd02ce 0x2b402a84830746 0x156c29f864b195a) (w 0x9a42af81730cb2 0x1b0a051c22d0692 0x3b2c1798c450c12 0x18fc5fa42699082)) (q (w 0xa3e2f3851304ef 0x120c2fd80951175 0xbca14ec0a300aa 0xd241168ded1e96) (w 0x7dc774428f851e 0x18fc739855f051e 0x8b46f682f30c8a 0x9b20fbcf4b0692)))))))) (q (q (q (q (q (q (w 0x6141288173018a 0x294423180c5971e 0x367c25a80f5030a 0x5cc0c2895d017a) (w 0x8b41a480a303ee 0x2acc02d41f7853a 0x11b41ac8ed90a36 0x15c34e86270b1a)) (q (w 0x157c2d680f5015a 0x28c1a484430176 0x1fa202dc22d053a 0x2b40fb805b0996) (w 0x10e410f405b8146 0x59c25a80c483ef 0x257405e8ddd14a2 0x6140fb80a302e6))) (q (q (w 0x2c641168efd1366 0xa7407a865900b6 0x3162528df680b7 0x18742e58d7d0139) (w 0x87e12389db0b5a 0x3a040ef8ee50281 0x87c43980bb0602 0x1542418f4b0886)) (q (w 0x37b402d80ad00ae 0x75a0a0c2470692 0x188c2d686a5044a 0x15c7a581410d9a) (w 0x91c25a805b015a 0x75e21787d08283 0x3ba42f385131a5d 0x276c4208645018a)))) (q (q (q (w 0x16b42e081d7096a 0x3d2c73989b30abe 0x50402d80ad0692 0x1542468bca83bf) (w 0x2b0414c8a12843f 0x2742a284050ce2 0x87c00983730952 0x113c05684430176)) (q (w 0xd2401a838b0372 0x3402a848300ae 0x19640a081df031a 0x1a0c4ff855a843f) (w 0xfcc1f886c304ee 0xc2433680c50026 0xd41c581b9043e 0x19647a5818d001a))) (q (q (w 0x12d402b84830692 0x3160a081df00aa 0x17e20dcc6b71935 0x18fc32681b91796) (w 0x7bc6d7855b0c46 0x3140e688e70b82 0x15c24683490cb2 0x3160a081df00aa)) (q (w 0x75a0a0ca6d0e75 0x31602d80ad018a 0x21cc4148c210745 0x31425a805b0692) (w 0x77e06285fb031e 0x63a10fc64504d1 0x136a112c0c50bf6 0x35c58c82c7024e))))) (q (q (q (q (w 0x380431e863f03ba 0x19647a58bfb0dde 0xd240c48055091a 0x137c3e842698d9a) (w 0x89417f826909c2 0x77c06280ad00b6 0x156c306831c83bf 0x1afc700863f01ae)) (q (w 0x21cc36682ff17f6 0x1f4426f84e109d2 0xd247a581890cb2 0x16c02a848310c6) (w 0x16c05681d7015a 0x3f4055814c80b7 0xdcc19983cd07ea 0x6261858b2f12ee))) (q (q (w 0x6344d9821f0abd 0x120c1a48f4b0312 0x16c33686a700aa 0x63477489b28313) (w 0x53c6fb81610a16 0xd241c580690232 0x16c33681890492 0x58605e80571e96)) (q (w 0x142c25981270a65 0x2a47a441278d1e 0x19640b08b191dbe 0x9da0b0c05b0616) (w 0xe2c00983cd0bce 0xcc68b8e731366 0x49c0b0800d007a 0x15c24183491e96)))) (q (q (q (w 0xc2c02a845103be 0x6e4311412780b6 0x157c32681ef1b5e 0x37b447385c10ab6) (w 0x15c1a48659039a 0x49e093805b0cda 0x9c20b0cd710f55 0x62604e83591e2e)) (q (w 0xe2c0db8301053d 0x2f402b80a90312 0x2ec0b980550906 0x6340568443024e) (w 0xf41a4855b0b82 0x3d2c32c805b1366 0x2acc03481608313 0x3d2c0c483330716))) (q (q (w 0x63405680bd00ae 0x19641a4855b0b82 0x6342b589b3007a 0x26cc2ad803d0b82) (w 0xf602d83490cb2 0x154241809d0159 0xb840758ede82c3 0x58427486b1121e)) (q (w 0x2f402d82710c52 0x49c05d8173007a 0xa8a0b0c0ad0886 0x1fa43ef89db03d6) (w 0xfa404e842f1c9e 0x15140b0855f0b5a 0xd2405e8127007a 0x2b402a848f0906)))))) (q (q (w 0x2ec4e88830807b 0xd641e683f31a5e 0x2a6c00680350716 0x1840fb81870b82) (w 0x2c6432086470852 0x367c0b389b30ab6 0x19647a58443007a 0x15c02a84830692)) (w 0x63c02d81df015a 0x1ec05b0bf6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,32040223829836485148057604),(3,1842028328526471187),(4,1148550407003570228),(5,10323037385189039406528903849940698339921562222596),(7,1966192),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(17,2147663877),(24,7674638256168252850309),(27,118761216065669),(28,66800826099900788803485832),(29,92370050850869),(30,132506520821881),(31,127008962437172),(33,337600654307787742394038237546575175811124),(34,14429782121),(42,132506520846549),(46,1099004215106576436),(47,123707340038256),(49,8523377665533124206727),(64,62871669612198455084646532),(65,132501889753223),(66,1071961176664227985),(68,14429904948),(70,7896161296495799861303),(71,1376382),(74,140202094755926),(76,636364051308904352987741225012),(77,131956026753228),(79,66527433515093),(80,2039920),(81,1085493418572898359),(87,1966243),(88,15101255893),(89,123703179010133),(90,2040039),(91,1491011),(92,2040049),(93,139649050722388),(97,8275537588913694137928542201675842),(98,1085493419110473781),(99,7181353014),(106,671089676631072797),(107,103915527094324),(108,5704687645),(109,14647012066189342318596),(110,3837386691972967055367),(111,117107988783156),(112,117107988668468),(113,81923415244853),(115,1148550411634393127),(116,130857387475110),(123,15503483006),(124,423386197420032007),(128,1974440),(129,1013427578130604118),(130,132506251968564),(133,549493036447866899),(135,80273342496881),(136,609133602644441523640219107336),(141,2292174759936765225167321989218333),(144,1193503383168974875),(145,490925348289355796),(146,604182446987116815406836383891),(148,3911146639523953696797),(149,436899747228942415),(150,1035927981531652233),(151,571973097071222792),(152,3910993502292410744876),(155,3136216726102398369804),(156,1153061708313092311),(158,38387195238944507204919318),(159,8522967770889374326806),(160,2576168106353267295535843028475958),(161,16175079639),(162,1031417234273132596),(163,69826236555293),(164,8187912261),(170,436899746758762513),(177,16711852215),(178,423386198426525717),(180,1153061708514320560),(183,16174612565),(184,69822679785517),(188,1315079681447600132),(189,1315106069726666756),(190,95119098552372),(193,92919806599220),(194,125905424130100),(197,9003042540048075620404),(199,100613435031604),(200,1026915284114505781),(205,62129320009796),(206,1324114368627269638),(213,92367164899413),(214,127008022913192),(215,1148550411634614491),(216,123709622124631),(217,1035927981531652230),(218,100061262823477),(223,7248248883),(227,163),(229,1806001728584532012),(231,38387232159450401949925398),(232,2292174757820628414903069758767108),(233,67076048461901),(234,1040401340360745015),(235,100062068129845),(236,8275502925988131246486228057038914),(237,77077876410483721310404806),(238,102266259734690),(240,508963937866588197),(241,1013427572023623766),(242,16040058942),(245,69822545502228),(248,105016045478050),(249,74357940935334443680751763),(252,2576145827362011857351552484786231),(254,123160135155921),(255,73753330465088086541107341),(258,572013781216280623),(259,53330340913181),(261,2555846084481857920848831336341557),(262,8892344072205713907872),(263,123709353992340),(265,6174498869),(266,77078282337941328869294242),(267,10133700616),(268,5192928283521803777459651633201340),(269,1035932929870848134),(272,67073766473773),(273,1085494519158644788),(275,140748361179188),(278,1745064),(282,135800693096500),(283,5704744989),(284,1148550408882847919),(285,8892267488468502978696),(288,140753663271085),(289,84023517546402781887266822),(293,75566940623001156504936500),(294,77380661402831872966623394),(297,4685981937767962550278),(299,144297005627761386033050434917945397387270),(301,139646433140757),(302,12282388532),(303,38387859393795352796086301),(304,12013690932),(307,42540468498610616544949476626693554388),(309,6174449693),(313,414364154623983636),(315,1148548762098712766),(316,139652339056725),(317,103365100077108),(318,1098981675118133300),(319,1098981675118002228),(320,1098976176620339252),(321,9002857882567748780084),(322,4685909891718528278549),(325,314470623480486985949375725588),(328,1035897740129378364),(331,33853317532955387902656532),(333,17114800341),(335,104465886920854),(338,1040455773166428295),(339,8523595838),(340,594280438199043146579419643956),(342,1260136400722567394167327512949789109623554052),(343,262470492258846274375257702421),(344,1108007568621101203),(345,3911101603527679991828),(346,8117540287063797563444),(348,8265145765950108827744),(349,851230910664966164),(350,1153045214564909264),(351,131951194325124),(352,17114734799),(353,1031429330310545460),(354,69825498636373),(357,62128581353501),(360,5172564151739347282571593406758982),(365,12685107252),(366,382835106726879237),(367,1040401338749927479),(372,123709488275639),(374,47833453936695),(375,802221719300356454291347898377),(376,4021845122214286106644),(377,140200551743650),(381,38387564232380474408632386),(384,105015642783906),(386,77380661402821424854696098),(388,1148522920622260386),(391,14647264289761727758386),(392,1098981675117879348),(396,9445881510652762874046),(399,131956496613585),(400,1008922871206699037),(403,80273342496835),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(414,756655320638046261),(415,1117016417009041436),(416,1459221259950268420),(419,16711950551),(422,4686022496006152257583),(423,609139345558607029754406281269),(425,1040449723704950919),(426,4685932413567103328260),(427,5152328795948107138985327016132740),(431,1468220762757849094),(432,16712114228),(435,16443416628),(442,172883715333817579719282907070393343229996),(443,32040297616812779986280454),(444,554003234286264358),(446,972894630654926900),(447,69219305207690767400976544),(448,8117540287063730061449),(458,172882219891450331054649270457350421430318),(460,14647012062338702442500),(461,21103786607842453527155179008228253740),(462,15053020595190753755202),(464,923326993851793540),(465,1062975419295539252),(467,932334193106534532),(469,4685981958661636603942),(470,986377388634980484),(471,51682885427238),(472,262470492037476332792856092678),(474,53332421566486),(475,549501284328996941),(478,123151745458229),(483,1130522268021588116),(487,2039976),(488,30226540096645993136242764),(490,468430991934496847),(492,963836846952595541),(499,38387453479846891496267846),(500,16644776003),(501,1085494519159070935),(503,571993588077164204258500034696),(507,16443547700),(508,1080982120351064196),(521,1098981675453677620),(527,16711868599),(531,314470926044064373018454573122),(535,6509994013),(537,6308945939),(542,14647012062340917231639),(544,74357793419941843433873586),(546,33853944789822183766851600),(547,140200014692404),(554,1080964527896445060),(557,990910679573102740),(560,508963939276259396),(561,34088551882774),(569,140754602655920),(574,544758907138882669340208971828),(576,262470492258846274375257702404),(585,508963389520125997),(586,77078097640790622163222690),(589,441403896880578610),(590,14757823148216879308818),(591,3984965149814021333013),(595,614092010897345122198344368180),(598,69826572509246),(599,2576128491365168170659189658984492),(600,9076798002144061571207),(603,123314344747336099095494722),(605,125901396811813),(612,508960089374457885),(620,15034196180),(622,50583239565348),(623,6510329885),(633,314468810091798113995318525981),(636,9445746396066469290144),(656,1040455223410819208),(658,9003002018649833775156),(661,9445881507353825304736),(668,1099005318040682629),(670,124807187562548),(673,17114800343),(675,15436906723),(678,124805576818740),(679,33539064520726),(680,12685008949),(681,2150175606465101769137225524953132),(683,1099010815733571789),(684,3984965149812410785837),(687,129757741613220),(690,1117010913141375028),(692,72846488431829686724542526),(694,14227873885),(703,16040058974),(704,9445881510652964102334),(709,140202833830071),(710,67625804152854),(716,9187577545774966227040),(717,53331481591825),(720,100062739447861),(722,8275485590898055752009130818682912),(723,468430991934283783),(724,468430992672546863),(728,104465886683271),(729,572010485164728349),(734,13429734148748914294828),(735,1112515566226948150),(737,1153054009516753069),(738,959348643239198748),(739,131957301805228),(750,8523472967),(751,572024227046481959),(753,963886879765110888),(754,9076883578784056729766),(757,9445881472715450359860),(760,9372026984762030350542),(761,1153038058476961808),(762,594280437830108290397351723060),(763,1144046262788145326),(768,8302003219251651166355),(769,140202162692303),(776,855768601663225951),(780,8523489359),(786,9076838540038333137031),(807,44734424758331830916784180),(810,959351393092788276),(813,118211795263540),(814,1031424930988851252),(815,66498779337645338905329716),(817,7859209280796557885492),(827,1013429777422925957),(828,508963938873499696),(829,17114800180),(831,1013430876867526816),(832,17181909208),(841,135802303840308),(842,5460781243502124826676),(843,32038784983802034472189980),(844,140200014569524),(849,141304357847136),(852,314468808837270880602240155676),(857,1008859098793811989),(858,123159664394325),(863,1153061708313116862),(864,100066363441206),(866,17181909207),(872,16712081633),(877,1751936540138848260),(878,436895898602283028),(879,1769950940997263366),(880,1787965337157812228),(882,1751958533056086060),(883,1823994134176776196),(884,1842008532686258180),(885,116009483796532),(888,3252489),(889,104465886945415),(891,3285261),(892,81304430810679363213336642),(893,572010485097168925),(894,3186967),(895,3252503),(896,25994340335139282386731012),(897,3350807),(898,3219739),(900,3318043),(901,1008906931979452512),(902,3318049),(903,3350817),(905,3219749),(906,3252517),(908,3350821),(909,3186983),(911,3252519),(913,3350823),(914,1769972931565568044),(915,262462330902642123870004674578),(916,1783483730447679532),(917,14352044320389790793794),(918,1819512527466643500),(919,1842030525603495980),(921,9076649365211329085492),(922,3285297),(926,468430990793498671),(927,136347495604245),(928,1031427681043161140),(931,4649056922774018572332),(933,3350847),(934,123616465476733269268643844),(936,88255274419400942658158596),(937,62129185398829),(938,3318085),(939,7248552027),(941,314470926228558829303919755310),(942,3318087),(944,14942340130748496445506),(945,14647120165776485146642),(946,14610298737421724516418),(947,218259904036963),(948,224307217989731),(949,32040260898986460792913926),(952,572010484828733469),(953,10773348945742050795524),(954,3252585),(955,125909182669013),(957,122407281429727605179383836),(960,3318111),(961,1040435979809529908),(963,80273342496875),(964,92368775725188),(965,1026900988382969956),(966,954843394345042004),(967,1143994578694602878),(968,125908376657972),(974,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,1008886589873487968),(980,83023128199221),(981,657604719426961424),(983,53332018692149),(985,15101255815),(992,69824827506767),(993,117110606028852),(996,1031441424602669108),(1009,314468810054886610900305330238),(1019,91812912341014),(1020,1117012568181407864),(1021,3984965149811403816965),(1023,572010485164728352),(1027,572010484829118496),(1030,140202833838288),(1031,16711983319),(1036,1153061708849963198),(1037,131948576833616),(1038,7423673912400549873440004898406470),(1039,125908847091925),(1046,11274985493),(1053,1148550411634475184),(1059,32989040254996),(1071,544992186539229222),(1078,544994935452770372),(1083,9408663734191759048854),(1091,3557064733),(1093,8855464076159304409142),(1094,8855464092651978825812),(1096,1080990369707925609),(1098,1116972980930379896),(1106,1765480327390117934),(1114,247613700556247612757293187076),(1127,88255274419400942188396548),(1132,103364830945329),(1137,88255422209552704338296836),(1145,463924093772251215),(1146,8855473083358559150134),(1148,6778691661),(1151,46733271162933),(1155,130857387319462),(1156,47832447057940),(1157,1085486271747956872),(1167,495453140528439366),(1168,123314603042287726832926752),(1169,136350247354464),(1170,262472306053458114634320543810),(1173,1062976521022120100),(1175,122602056712224),(1176,30240126795781),(1177,12818825270),(1178,6510215197),(1181,38085074302354262623354902),(1182,14429905074),(1184,8523726942),(1186,572017632124526614),(1187,544996034964398118),(1189,572014334059495469),(1191,8523726910),(1194,122060287959175),(1195,8486529217774857560160),(1198,30240126828564),(1201,77076990962235442539315332),(1202,262470492037476332793191841836),(1205,968374537145360519),(1209,968383332164452484),(1212,1107989974219931795),(1213,459410047710519335),(1214,118761014739080),(1215,490943490231140372),(1216,1108004270019068039),(1217,69825498636335),(1218,5172618633494152180603390147264674),(1221,572019281996062800),(1225,69825498669118),(1226,116010759012502),(1227,14227628085),(1229,8523395679932774629508),(1231,1823994134915096582),(1233,132502493905032),(1236,10805313564),(1237,14832607354),(1238,8523579452),(1241,125909249728676),(1243,16712122581),(1244,13540387581146570522690),(1245,2271904730338006202848682145497134),(1249,1080994216388403336),(1251,32989040255012),(1252,47832446869511),(1253,508963939275997220),(1257,34088551882790),(1259,954846144130785364),(1260,4501446951832817950759),(1261,8523710556),(1264,1080989267109191734),(1265,1153054011731607725),(1268,117653515968533),(1269,1148555905367113890),(1271,572010484829044791),(1274,10133700628),(1276,13540410107939457957927),(1278,140754200477925),(1280,9003042556540749824092),(1281,59379802611732),(1282,59380138156052),(1283,59380138156085),(1284,62128917282833),(1287,1031443076219043987),(1290,81919790981188),(1292,69825297080375),(1293,46732935602212),(1294,67077793423452),(1295,67623992074260),(1296,7248511027),(1299,6174695484),(1300,9003042556543501705380),(1302,67077457747997),(1303,572010484829167648),(1304,46732801359908),(1305,47834259308599),(1306,436900846605959197),(1309,50583374045237),(1310,53332153114677),(1312,69826572492892),(1314,100061262823445),(1316,53332622876704),(1320,30240126844950),(1323,391851654179504150),(1324,1031448573777313925),(1325,1085491219751551172),(1328,50581561843732),(1331,140202162692279),(1333,2150190460839210870385626239385618),(1334,67076719624269),(1335,999887088206897294),(1336,81919790981202),(1337,67076719550524),(1339,67077793030189),(1342,123151745523797),(1343,123151745196053),(1344,9002984003701568995476),(1345,69824693108765),(1347,4685981960860659916848),(1350,1153054011731583152),(1351,16711868629),(1352,495453140528291910),(1353,4058752127208035762198),(1355,5839167517),(1358,572024230469492830),(1359,46734747344916),(1364,9408924972110761820336),(1365,972895730301067411),(1366,1148555359034204343),(1367,140204511772897),(1368,495453140528439334),(1370,74356280534697629862477956),(1375,314470321470415540720478142508),(1380,9445746394417000456352),(1383,67077793423420),(1384,136905708314840),(1389,1040435979809603759),(1390,896308142047813730),(1391,140200014921894),(1400,10847144912743133528070),(1401,9408852906269715513494),(1407,125908511531156),(1410,9408852906269715611798),(1412,1107986125593821247),(1416,1148550411634221218),(1421,140202833797282),(1426,262474421489161483201370275844),(1436,486445941139406884),(1438,1787965339640979460),(1439,123314603042287727034376258),(1440,62129588469808),(1442,118210050556051),(1443,1116994974048518160),(1445,69826370822199),(1446,4161200147),(1447,136903627563186),(1452,53332421550148),(1454,572010485097603104),(1455,1468225711097044998),(1459,1117015317564457080),(1460,454892702778163205),(1461,572019282063188035),(1462,572019281996062790),(1465,277330608654923736974124138512),(1468,544994935452770340),(1469,118210855485468),(1470,4685981960860727042128),(1472,544997684097597508),(1473,30240126771220),(1474,53332018855968),(1475,69826572492860),(1477,74962256262172072322924704),(1478,4169432590551452655652),(1479,876636),(1480,88859885128365020432351286),(1482,6174498845),(1483,459414994439020564),(1484,1117010915222388856),(1485,69827176046639),(1487,9999482888),(1489,127008492937429),(1491,1108007568553975958),(1493,468429892288651341),(1494,57181383303245),(1496,262473817100029646078455365636),(1498,8523702364),(1503,8523702366),(1504,418872699906048006),(1505,130857387729111),(1507,1085476375001964680),(1508,572024229395554336),(1511,108312969494662),(1513,127008023158934),(1515,127008761110663),(1522,136348636741648),(1523,2271899778577775274351287710793772),(1524,33854018585804027250196524),(1527,62129185456179),(1529,136347495702621),(1531,7969952820926124441736),(1535,77380661294713593589498018),(1537,1116972981131706488),(1542,122408425186410819356295234),(1543,119688342092277903713206338),(1544,1004420928631717972),(1546,62129185718355),(1550,132503634845858),(1562,74357461319984127709347974),(1571,1144046262788169905),(1572,5704925213),(1578,17614360195764928077450771906454241284),(1579,468430992672694351),(1581,3959857188),(1584,55531511914501),(1585,16712081624),(1587,11275051093),(1590,8302021209458690121872),(1591,69826572509278),(1594,508963939276062780),(1600,21103786615273720540303786547010330679),(1606,47832446959624),(1610,9076770979996407218326),(1615,50583239802933),(1619,1080933736537448515),(1621,1153061709118423223),(1623,508966138433806372),(1625,9445818456959444770976),(1626,52232909922324),(1627,5839020087),(1628,125352446664771),(1629,5704802357),(1631,3691421725),(1632,544997684567384131),(1633,8523595823),(1638,53332018438166),(1642,53329870954518),(1643,9445746345482021298277),(1646,9150598491986426708088),(1647,16712106199),(1648,9445881516150320775343),(1649,1153061706366836926),(1652,6308945987),(1655,73753330465096332945629348),(1656,140203236540623),(1659,69825498636355),(1660,130857387704535),(1661,5839020054),(1664,132502493905060),(1665,1031443076219551892),(1668,1040450275608510599),(1671,1787984030600568836),(1673,3557179421),(1675,127008962683044),(1676,129757741752484),(1678,436896996301971476),(1681,572019281996030039),(1682,311992929976338370547801489474),(1683,62128917299217),(1684,98410317651988),(1689,1144046262788145329),(1692,1040435979809603750),(1697,2576128490155799620174094440783916),(1698,123151745458197),(1699,88859885128367218314625030),(1705,69825498357789),(1706,67076383744045),(1708,50581092057133),(1709,391858251249369095),(1712,4169432590551519699012),(1714,39034810449927),(1715,100617059352726),(1722,1004372544080191591),(1724,2040033),(1725,59380137951261),(1726,69826371133527),(1727,62129320009764),(1730,53332153114644),(1731,104466222415921),(1733,53332421533776),(1734,508963937866604583),(1737,1040455223477985427),(1738,127008694296791),(1739,69826371084375),(1740,1824004582758588422),(1743,1022438075987951764),(1744,4686022496006420889647),(1745,30830043577577798159613956),(1746,8486529194685113376822),(1747,7896165820435117408342),(1749,1117016417612955768),(1752,2435051291319650533380),(1753,1319590975911280644),(1754,1116958684795822165),(1756,1008926177124515936),(1758,495453140528029734),(1759,4058752127205888016406),(1760,572013781216305199),(1763,14227513365),(1764,2150173130585465956269840052797468),(1765,2576128491062752248309297376059445),(1766,4686022496006420889679),(1774,47832917008437),(1776,46732801130504),(1779,1315079681447600149),(1783,1071983720276615337),(1784,53332018872340),(1785,69825498636350),(1790,1148555360108077278),(1791,34156176199688194714189870),(1795,140200014921751),(1797,8449599694789077630998),(1799,134702926586022),(1807,8523710524),(1811,105011884204135),(1815,17614360195764928077464284904494039061),(1818,572024229798355023),(1819,136347495669845),(1822,8302034753247283642528),(1826,468430992873914404),(1829,1842020080779714564),(1831,7248240693),(1832,4169459613798215688240),(1834,4169432591651031146543),(1836,17593662578695),(1837,109407246131222),(1838,50583374045213),(1839,100061799948342),(1843,262470492295739762522475110406),(1845,21103705478206154725143263955883868206),(1847,9372026980363983839438),(1848,123151745474645),(1849,132506520756388),(1850,136347495407669),(1851,1116958684124717109),(1856,135805055565988),(1858,3837386691973973352455),(1859,1035927981732978822),(1861,91812912316438),(1863,609133602681357481412095959123),(1864,2555846079644826301157929310846998),(1866,9408956502255955804280),(1874,15089828501748025819153),(1876,4685950429615350317108),(1877,495453140528324615),(1881,118209782268051),(1884,8855464099249048592480),(1887,76775866424604137023193254),(1895,1148544913941913775),(1896,4686017992406793510960),(1911,1080990362527146012),(1914,8449626720235536687237),(1922,32989308690452),(1923,1040401339421220919),(1924,136347495702561),(1925,69825095983126),(1928,436896996302168093),(1929,116011228913830),(1932,29139205857288),(1938,122106193731488467680346156),(1940,1148522370865455127),(1941,4169432591651232735311),(1943,110621398472192531379150926),(1947,572019281995980887),(1948,1842008535035191302),(1957,15369674915),(1959,132505782591621),(1960,56631157776391),(1961,33249297426088228964261943),(1964,1148541614467727558),(1965,1148541614467629239),(1970,4058752127208975163439),(1979,414377896304517125),(1980,1148544913740849359),(1982,1010191112170163809142314369041),(1986,123314344747336098625716290),(1990,18777536198221792417160497933645725740),(1994,2211045119104011747347490360803356),(1997,2150170653798176453410861072367660),(1998,50583239294995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d2c02bc145107d 0x16e01e8055091e 0x1934030c0df0501 0x2743c88894813b) (w 0x123c01e865900b6 0x20fa02dc9b300aa 0x123c02d809d830a 0x1f9a02dc03d00aa)) (q (w 0x49e27480ad89be 0x16a0b0cf1110e1 0x221c3f340c5818a 0x154247803d02e6) (w 0x3c24463416780b6 0x154246848f007a 0x123c01e883e8313 0xd3c02d418d80aa))) (q (q (w 0x3144d98d9f1d02 0x16e0c6834902ce 0x16c0c6c90910e1 0x123c01e84831172) (w 0x26cc6cf80bd00aa 0x624062834902ce 0x38c02b8894807b 0x192c21d8ef51e96)) (q (w 0xd2432c845908b6 0x7fa02ac8c7091a 0x25c1228d030076 0x1d401880430072) (w 0x53c1a48659001a 0xf43bb831f091a 0x231c02a8cdd010e 0xc63f381510f8a)))) (q (q (q (w 0x1c415f8a6f141d 0x36ac04380310102 0x1f1402a84d719ba 0x1ddc18f87e702a2) (w 0x53c01e88c7091a 0x1a478c80319e12 0x37c0c540398fce 0x51403b8185112a)) (q (w 0x19647a58039045a 0xb0c14f40398692 0x196c06f82be8077 0x17d2021c03d15fe) (w 0x3d2c2468777063e 0x26540c640558692 0x15e22d8459017a 0x382c228809d0dd5))) (q (q (w 0x207c45c803101ea 0x2ad404e8e8080b7 0x15c02d887104ba 0x54006806500ce) (w 0xc41a486591e96 0xaa200ac81f1172 0x198c32f8d9f0876 0xf41a48f4b002a)) (q (w 0xe8c1e289c2802b 0xe2c41f803d0692 0x5600a80390692 0x20fc1d183cb1385) (w 0xe401e8349002a 0x1ddc18f8390802b 0xf41a488c7091a 0x81c00a40318072))))) (q (q (q (q (w 0x5473a87e70062 0xd6c548846a8063 0x74201cc4e70b9e 0x17344a240238046) (w 0x13a4279405789d2 0x11b407a82e680b7 0x26ec06184310e96 0x1c61e7883e80cb)) (q (w 0x20bc637816f1079 0x2f0a03ac08f045a 0x1ab2040c08f0afe 0x20cc26189db0bfa) (w 0x20441885e30166 0x5bc047883d0d0a 0x8b441780b5107e 0x30d41a286008103))) (q (q (w 0x19dc31283870f12 0x365424383eb063e 0xda433785450fda 0x1d40408836810f) (w 0x20a41db8c8080eb 0x253c27284eb13b6 0x6b4022883d0d0a 0x20ac41c816f011e)) (q (w 0x20cc116882f0986 0x1d45e180870b96 0x34c4bf84dc8103 0xd346c68378812f) (w 0x319c417409d8b9a 0xcf404440c3845a 0xb942d488290c56 0x1812062c22d105e)))) (q (q (q (w 0x57433f83ff1b0e 0x1cb4606883305c2 0xedc25682ab018a 0xb2441588390b9a) (w 0x276c34286a103da 0x314080883c818b 0x20441b80750186 0x23a040c08f008a)) (q (w 0x1d4059883309d2 0x8b441780811062 0x65434b407180e2 0x1d6078854f052a) (w 0x13e4e9804f08c5 0x1362040c6291ab1 0x30e28a8071045a 0x3a3a062ca150505))) (q (q (w 0x5162e686271aea 0x1a1405a8a9d106d 0x20fc32981b10b32 0x20bc06188330166) (w 0x74c1e84167845a 0x1c425a85490856 0x59c27784ed0d0a 0x20fc32981b10b32)) (q (w 0x20cc116882f0166 0x1b4441e41678186 0x20bc059883f02ce 0x59e0618833045a) (w 0xf6c49285b50355 0x20f42e68a9d0aea 0x20e40b7808f008a 0x10b431586271056)))))) (q (q (q (q (q (w 0x20c404388370892 0x12d4061883302ce 0x20b4116882f00e2 0x1562022c22d105e) (w 0x97c047407183da 0xf3c41f8101107a 0x20ac02288350f9a 0x21e11980459072)) (q (w 0x932047c1e31171 0x177c4e940c38cd6 0x1e0c022410185ca 0x175c27783e682cf) (w 0x604022416f8c32 0x6263a080448303 0x1b6a0c6c1a70089 0x2bc20cac0ed01e2))) (q (q (w 0x6545288de10092 0x69e3b987110e36 0x6ae17281711e49 0x5520d6c4c310c1) (w 0x2cc43141558816 0x3d620d8c86510c2 0x9440d341b786d2 0x22e04583fc8373)) (q (w 0x1120e6cdef0089 0x71402241838306 0x5f60be8044838b 0x1120d4c1a90089) (w 0x193413f4185830a 0x6ec02241d18c6e 0x68e0d180448377 0x1a520e9c4c314e1)))) (q (q (q (w 0x227444f88a70ada 0x78e265815483bf 0x232443280a31139 0x7be39980448147) (w 0x23220fbc593013d 0x2e1a0ffc6d50d92 0xb546bd420785aa 0x7060e08044843f)) (q (w 0x37f2112c9a30089 0x8b62868f790c8a 0x2a3441d8ce31b71 0x1aec34788091622) (w 0x1b342f0866905fe 0xd640c98a568467 0x92607a85830b0a 0xbb414a835901cd))) (q (q (w 0x3d4124827705c2 0xae2073c6690bc2 0x3c46d842498a1e 0x936089811901da) (w 0x2df2134c3e117d1 0x2d4458426d8b6a 0x59e185816684ef 0xa0e12e896b0089)) (q (w 0x1120d2c1a50089 0x524436428f8de6 0x32d427842958b72 0x5b45e78d008533) (w 0xa760228331057e 0x34a2151c10f0141 0x108418f42a98592 0xae62e287d68557))))) (q (q (q (q (w 0x3caa124c4ff0491 0x56c04142c38b1e 0xb1e2468ac88107 0x149202ec3f700b9) (w 0x121c29542d986ce 0x8e617e823885cf 0xdfa176c16b08f9 0xfdc0c543079e96)) (q (w 0xc4e2ec8f648317 0x2f9a18fc59f1375 0xca424043258b3a 0xabe19482ae8663) (w 0x2072194c5d50eb5 0xc5c04c433d8b22 0x5be1ad816e8133 0xe6a068c0d105b9))) (q (q (w 0x8f402242dd865a 0x8fe11f8044847b 0x1120bfc17f0089 0x91c0224245848a) (w 0x1e603c8044848f 0x112039c0730089 0x684022419f833e 0x61e0c380448343)) (q (w 0x11203bc0770089 0x70c02241bd837a 0x70e04f81f8808b 0xdd20fccbbf095d) (w 0xaac1c343178b3a 0x6142b0432d890e 0x36400f434f87ee 0xcdc14e834f06a3)))) (q (q (q (w 0xdc401e878c86e3 0x6342c44371857e 0xdd65cf8a8086e7 0xdd4319821708f5) (w 0xccc14e8b850f1a 0x85c23f4375866a 0x1daa10bc333066a 0x1e840788b5d1cce)) (q (w 0x19ac33981170f1e 0x102452484e1042e 0x120c3d5878d0806 0xe2c1c3806900f2) (w 0xc9c3c3852907fe 0xcb46dc83710f16 0xccc1d083a7075a 0x1e45e34217853a))) (q (q (w 0x1a41ff837486f3 0x1e34241838d070e 0x1eac0ab82170986 0xa741968db906f2) (w 0xeb41d08333057e 0x19c41b94217874e 0x3dc1998582865b 0x1e3c19b82bf0bc2)) (q (w 0xcce0c6829e81ef 0x1a6c2aa437385ee 0xdd613882750c5a 0x1e921bdc42f003d) (w 0xd443c6837b0162 0x26b4282878e86a3 0x7c22d84b505aa 0x1eaa1bfc29d01c6))))))) (q (q (q (q (q (q (w 0x53c0a8853b0846 0x1e3c65587a11212 0x32c16a84b5135a 0x38c00f845b078e) (w 0xa7415f86d706fe 0xc8a00fc3510f3a 0x123400f40e3848e 0x7c1bd87a4803f)) (q (w 0xdee0f58130803f 0x1e9207bc66901ed 0xd443ce80b3147a 0x225200fc01f0f1a) (w 0x7e00f82a38546 0x6f21a8c143057d 0x85c0b5816d048e 0x3dc3c7416b857e))) (q (q (w 0x16443d182c501ef 0x2cc3d283710f16 0x5ac3ce82a3013e 0x108436b82bc82db) (w 0x4fc3d284e1091a 0x1e3415f80f51e0e 0x85e0b5879d02da 0x85c15ec18f0f41)) (q (w 0x16443d180f7042f 0xb16151801f021e 0xa8c00f810f042d 0xcc4471421781ee) (w 0xdfe64682bc86e3 0x7c0878de7004a 0xe16151816b0f3a 0x391417782af06fd)))) (q (q (q (w 0x1c5c3a78371070a 0x1e1c19387610e56 0x252c0b6801f021e 0x5bc34282950a82) (w 0x1e7416282170f46 0x1c9a177c2a302d6 0x11b4153843301ea 0x365c27686310bb2)) (q (w 0x1a144a582ef0862 0x1e8c2a0801f0f0e 0x5ac3ce82c5042e 0xa8c087818e85df) (w 0x123452d4371803e 0xed41ac87a506ff 0xdc43d080f51466 0x5ac3ce829d0862))) (q (q (w 0xdc615f816d0f1a 0x1e940ab829514d5 0xd641bc87ab06fe 0x18a431782591466) (w 0x5b43c6829d0f0e 0x85c3d18371057e 0x5ac3ce80f50546 0x166c157825684b3)) (q (w 0x1eac3d281571212 0xd641ad837906fe 0x7c14e8787064e 0xdc415f816d0f1a) (w 0x96414981970b4e 0xb1410b87a301ea 0xcf212bc16b0f3a 0x11c41f082951372))))) (q (q (q (q (w 0x3d412b8a930b1a 0xdc40878787064e 0xb1410b87a305de 0xaf4151816b0f3a) (w 0x43e151801f021e 0x29b450c83dd00c9 0x37cc4c18d7d13de 0x1e2a10bc68509d2)) (q (w 0xcdc00f834f021e 0x91c0e2410f853a 0x454012827084af 0x3acc0b54259819e) (w 0x18bc45a4035806a 0x112c1dd834082d7 0x34e40bf83008527 0x3e74373429d8382))) (q (q (w 0xd344b242a39b32 0x1a1426384eb0a2e 0xaf60c68ade855f 0xc72162c4ff1135) (w 0x2942177c31b0a62 0x18ac07a8a330ae2 0xcde0c381bc864f 0x4260d28109053d)) (q (w 0xfb43128037021d 0x19bc5e185450be2 0x14408a403786d2 0x3ae463a404b8096) (w 0x22f21a0c8bd118a 0x2bfc44e4371901e 0xb421bcc0bd01a6 0x3a2168c56f0ae6)))) (q (q (q (w 0x2962074c36d0352 0xfba1bfc545030e 0x299c432438586d2 0x1f6c06582d5108e) (w 0x3c60788b5e8737 0xd9c22e89ab04fd 0x5160a2863084ff 0x6440ee82630539)) (q (w 0x1140e0823d010e 0x3a1c0e04191831a 0x67c0ee429d838a 0x21dc1848263053e) (w 0x8fe11f81c4873f 0x25721d0c1850cb9 0x2292016c02f005a 0x1d4c72783a38e4a))) (q (q (w 0xb3478243a58b5e 0x11bc1ed846c874f 0xeb633684948753 0x7c615081f10379) (w 0x247c4a085a91f35 0x1a142a08abf0d5e 0x16ec0ba85548767 0xeee2748f5082eb)) (q (w 0x255c2c9803d1189 0x91c23943c1917e 0xbe4123831c878f 0x42617c81088797) (w 0x7121e6c5e101d1 0x68402c81dd02fa 0xf460be81bc879f 0xcf21eec1a30bc9)))))) (q (q (q (q (q (w 0xcf642f891f13f2 0x178455489e30429 0x57e0af85ea842b 0x17b40ee81811451) (w 0x1afc31a86910136 0x151405786bd0632 0x35c11e831c8633 0x1afc34885ed03ba)) (q (w 0x192455743df8d7a 0x6f21f3c669057a 0x4c08743cf879e 0x1054009c01d0032) (w 0x6bc123883b151a 0x5c00f40198bc2 0x6ea00ec01b0022 0x140c00941af8b62))) (q (q (w 0x1fdc0dd43eb89f2 0x14dc26a82aa87db 0x4a1f7c48d0a76 0xb1c1f7850109ee) (w 0xda4324844087e3 0xbe47ad8aad0d7e 0x14ea1f9c66b09fa 0x712106c20d07d6)) (q (w 0x218a0fac1f503f6 0x247a0fdc861013e 0x126424d43f587b6 0x281425d844c87fb) (w 0x5c1a8440389ba 0xd4658d801b0022 0x12e4263869b1f19 0x9446ac8296880b)))) (q (q (q (w 0xf841fa817a852f 0x28246938711096e 0x3b412681950dd2 0x4640898931008e) (w 0x79c0698287016e 0x44a076c8ff1436 0x65614380b7087a 0x8fa1f0c2ab0cfd)) (q (w 0x9c722423f82fa 0xfd609487de804f 0xcec6b0440991ae 0x103e05e8a048677) (w 0x1f62208c64f0b5e 0x193406244158252 0xfdc2af855d0672 0x7d42e340c58b5a))) (q (q (w 0xd3c2ae83450706 0x5b219cc3f7030a 0x4600d8011002e 0x5e2618a271be1) (w 0x1a1c00dc4d10661 0x2b3c352802f0586 0x164c4518b811396 0x5b644f85af0a82)) (q (w 0x19e0e080670539 0x34c1a2c1ad0805 0x5ec06e8db2869f 0x11247ce802d0c56) (w 0x25740f3856d089a 0x164c1a78251108e 0x34c2a480b7001e 0x235c1fa8868869f))))) (q (q (q (q (w 0xd3e1de80b7069e 0x219406989e11409 0x934205881a8707 0x3b606980ed1262) (w 0x1f742b685af1405 0x2dc00780ed02a6 0x2dc20480d31122 0x3b61a78383077a)) (q (w 0x22b2126c8f503f5 0x2c121a7c8bf03ee 0x34c133864713ea 0x13f424382e7029e) (w 0x1b3c05981030cd6 0x15b420140ed81da 0x1f72133c0d3077a 0x112431380d9143a))) (q (q (w 0x99c1de80d30ada 0xd8c1f94267801e 0x3b413386cf1eb6 0xb9e059810281db) (w 0x712076c0ed04ce 0x1e9a133c24500f2 0x2e3c50487b10252 0x3121b1c56d016e)) (q (w 0x8dc50180c58592 0xd8c3ed8d45099e 0x3b4007818504ce 0x193c31381d286c7) (w 0x130c4f088670d3a 0x4a420887dc83a7 0x3c2b681d3171e 0x46a1c1c0b701da)))) (q (q (q (w 0x39543ed84cf0596 0x22fc43288bd0a82 0x3c1b183831182 0x4a4777436381da) (w 0x164c47a88bf11ae 0xd8e00780b706c6 0xe0e1a880ed0112 0xfce33681ef0311)) (q (w 0xb9c07680af06c6 0x105412643638706 0x21e400782e7069e 0xd8c448809f1166) (w 0x79c352424d8706 0x16bc5c68c61055a 0x251c2e885cf07b2 0xbe412e82a10326))) (q (q (w 0x150419d824d0cda 0x21e445988b1115e 0xd3c1b18891013e 0x3c076838305ce) (w 0x9bc794811281db 0x227421787d683cf 0x12156c0ed049b 0x211c4ae83a705a6)) (q (w 0x94468987d6800b 0x20321a7c0ed0677 0xaac3eb826b096a 0xab41a788610b16) (w 0x16bc10f42ad81da 0xd8e5a68c54869f 0x5cc0c28d7f113d 0xab407688a1001e)))))))) (q (q (q (q (q (q (q (w 0x282413387b68707 0x3b444e83830ada 0x68406b4383801e 0x61414e827b0382) (w 0x5b4099869487eb 0x2f403483f5113e 0x226c07a8909022e 0x1f5c3db815106a2)) (q (w 0x21841c186cf02be 0xab400788a1015e 0x54c264416d81da 0x9ec19882b90707) (w 0x32bc3ab8173005e 0x251c2e785af1702 0x2b7c0c986991146 0xfd644f854104ba))) (q (q (w 0x27ac5ff85010431 0x2274367831d047a 0xfcc56f819f07ea 0x19b417c825d03de) (w 0x3b445082ad02da 0x4a076c0af001e 0xbfc06188190b86 0x91c33586cd02d2)) (q (w 0x6c200ec01d01da 0x10ac51e85a10566 0x2dc069801d012a 0x79a00ec0ed0bf6) (w 0xc8c164814f01a6 0x91c00e82f90796 0x218200ec0ed0d9a 0x93204ac01d0676)))) (q (q (q (w 0x17ec00e809500be 0x1b341e3401d81da 0x2a342858012812b 0x35c17e85e919c2) (w 0x20020b4c6cd02d2 0x5a404a40118022 0x44076801d048e 0x10fc0318334803b)) (q (w 0xda40db8af30cee 0x1aea031c4871b2a 0x108410a89e305e6 0x25636585e10cd2) (w 0x3b615e864d0659 0x5b600e8369036a 0x11342d7802d034d 0x94426180d3140a))) (q (q (w 0x3c2b3816d034f 0x741b480ed016e 0x99c3d8416d877a 0xd1444541b582aa) (w 0x1120dbc1fb01a6 0x3dc4c28077047a 0x994483836d0bda 0x3b47078f130c9a)) (q (w 0x6dc17c818d057a 0x3b600e80110d4e 0x19340758e5b0659 0xbe40c682bd053e) (w 0x740768865115a 0x69c45b40ed82da 0x69e51e8287016e 0x69c3598b971159))))) (q (q (q (q (w 0x742b3816d01da 0x4e4116801281db 0x37f209cc5e10d9a 0x1a7428f868309c2) (w 0x186c1ff85ad0986 0x1b342f082331076 0x74076816d848e 0x18e008806281db)) (q (w 0x3b600e80ed05ce 0x69e46681290fb9 0x6de039807701ed 0x1a520f3c88b03f5) (w 0x85626185af081e 0x33c40ee81f301ed 0xfdc2ab853907ba 0x1a9c2a28223030a))) (q (q (w 0x76a07bc3cd0cd2 0x158419c8cf10792 0x15140c283f70aba 0x222c0e941db86d2) (w 0x74c10a81a683a7 0x59c05b800f03b6 0x4e20e9c01d01da 0x91c36685e1151a)) (q (w 0x1a5405e8a028273 0x76c45e85af14fa 0x3b409c81d3118a 0x9840db41d3803a) (w 0xf242e3805d03ea 0x6141fb855d0ac2 0x69c0f341db8a8a 0x1a9c007821503b6)))) (q (q (q (w 0x740768167016e 0x76c75c41a783a6 0x1a9c0d388ad013e 0x5b40e980ed003a) (w 0x59c00e40ed803a 0x3b41a882e682db 0x18c0d3c24d01db 0x344c19f41d3803a)) (q (w 0x6340e98adf049e 0x79e0d3801d0cea 0x1b3c44f85810631 0x14c23884e1074a) (w 0x30452882091b46 0x2e5c07a82e1019e 0x21840e9889b1bba 0x19a42b386a703ce))) (q (q (w 0x69c43a88a3003a 0x69c04a80ed114e 0x26204ac011003a 0x56c1ff831b00f2) (w 0x54c3db8529048a 0xf7c2b687d71412 0x443538c1105fe 0x229c04a801d0cd2)) (q (w 0x5b20d3c0ed113a 0xc34042416d812a 0x77a042c5ed0346 0x21840ed87d701aa) (w 0x22740d3889b02da 0x254076801d0d4e 0x18e00e806301ab 0x1a54578813317dd)))))) (q (q (q (q (q (w 0x76c4cf889f0e42 0x45c08989c9017a 0x544031889b01ea 0x1b3c0af87d70f6e) (w 0x229c06a816d10c2 0x742b380110d4e 0x18e04a80ed10ea 0xf4206ac01d0272)) (q (w 0x34e41818309183a 0x39a0afc25d031a 0x53c1ff889d125e 0x1b34004883b0032) (w 0x218406a889b048e 0x7404a806302be 0x2812004c0ed0022 0x1a72008c4c305e2))) (q (q (w 0x1ca200cc6a103da 0x1cc1c4401d8732 0xdf40fe8973057e 0x2bc21b865b056a) (w 0x18e04d83430906 0x219204ac42f1ddd 0x272c45e409b83ae 0xa041648173030a)) (q (w 0xd9c06f82610f86 0x1f7405e8afe815f 0x1f8439e83a5000a 0x335404d846316f6) (w 0x24058800f0d4e 0x841cd809506b2 0x11d425880ff12c6 0x2e9c07584370906)))) (q (q (q (w 0x71c00480b10cd6 0x92a010c00914ce 0x10c4b9868f0a8e 0x841b3865b00c6) (w 0x120c30184b108ea 0x2421b866b0162 0x61c0e24021838e 0x35c18d406380ee)) (q (w 0xbfc122815b010a 0x2e8c0104085838e 0x183c36140218012 0x5fc34780c305e6) (w 0x1dc1c8829d1e9e 0x11d407f89730696 0x19ac2418ba70962 0x71c0048021086e))) (q (q (w 0x845d180088043 0x35659e8a508043 0x14440108a670011 0xfe44bc801e8043) (w 0xf0c3d48380803f 0x2f4c1c6838700ee 0x39e1a1848306d2 0x3b633289b70ad9)) (q (w 0x19fa0afc0b11151 0x133c0af416d8842 0x29f444e415f8fce 0x5fe63184850ada) (w 0x2db20c3c22b0c09 0xb344b28c6f07b6 0x163c2d781750d3e 0x370440788bd0a82))))) (q (q (q (q (w 0x12f4266841f10ca 0x22fc44e88c50d0a 0x2a3c2b688c110fa 0x1b120bfc0b502fe) (w 0x3b60bf80ed03fe 0x64475980771805 0x7a0bfc1c7031a 0x7e335810905f2)) (q (w 0x3b60768bf3118d 0x34cc19b410982be 0x3acc2c2836f021e 0x15140c6832d054a) (w 0x38dc454415f8ce6 0x3b41a38108834f 0x42650487c481db 0x1f9a0e9c81f11a5))) (q (q (w 0x57c0bf41d7997e 0xdfc0bf415f8d4e 0x2f945a381ba82ff 0x2e14139840b02e6) (w 0x7c131817f1152 0xb540af88f115be 0x3b40eb8871031a 0x32c463815311da)) (q (w 0x109c0e9401f8fce 0x57e44988e508ca 0x22a40af8a6711e1 0x23b465f887111ba) (w 0x1f425086f882bf 0x102c0f48029026a 0x4dc5248273080e 0x7c16a815f170a)))) (q (q (q (w 0x23b444988e501da 0x1f9c06588c702a6 0xc41a788d2803f 0x231c3f3801f09b2) (w 0x3fc23f401f91da 0x170c3fc407d887e 0xbfc16080c31032 0x354c478866b0d9a)) (q (w 0x231c0e387e7048e 0xb4c394401f803e 0x3643f340c3859a 0xbca09ac0b11152) (w 0x71c0ee415f838e 0x35e0e380d682ff 0xc020e9c1c70609 0x71c4cd41d7838e))) (q (q (w 0x2660e3809883b7 0x4120eec1c7044d 0x71c01d4105838e 0x77e0e389728077) (w 0x5a20f3c1c707e5 0x71c1c24169838e 0x6460e3819083d3 0x7ba0f6c1c7079d)) (q (w 0x71c0f841ef838e 0x7ce0e3839e83e3 0x3da0fac1c70759 0x4d400f40f7838e) (w 0x227c66687dc803f 0x71e36489fc826b 0x2d446f8d530fbd 0x22ac213889e83fb))))))) (q (q (q (q (q (q (w 0x262c09a41ff9146 0xa74020839107fe 0x11e415f80eb00ee 0x35d44c082870562) (w 0x1d1c1b140418d0a 0x124c1668b691caa 0x34c3d7858f0a82 0x94402088e911aa)) (q (w 0x119414380b703fe 0x2d433e880f0c72 0x2a3c0fe848b0cca 0x232452083708083) (w 0x2d3c43440418082 0x109c4334135816a 0x11945a780c7016e 0x7f45a7887283fb))) (q (q (w 0x19f4407863b026a 0x4d6020848b0cca 0x4d431d8b4f10c9 0x122c33280410cfa) (w 0x3c00f80ed068e 0x9b2020c01f0a86 0x3b62728c0d167e 0x4b60de812d0389)) (q (w 0x7e00f80b90081 0x234a020c031034d 0x10405cc7e7040e 0x1152020c8ed11e2) (w 0xbd40438adb00c6 0x6342a28bd71d7e 0x13bc4a041358ce2 0xc405c41fd8ba6)))) (q (q (q (w 0x28ec45440b991e2 0x10400f88b90172 0x330c098404191da 0xcc205cc4ed054e) (w 0x94474841ff805e 0x39dc454420781ea 0x9940db8190842b 0xfc20dbc6a7057a)) (q (w 0x88e46386cf1246 0x69e0d3804117e6 0x234c2d7821f0fcd 0xfc2018c8ed0062) (w 0x88a10fc6cf02ba 0x327a018c0410062 0xc4454842b034e 0x3152018c01f1172))) (q (q (w 0x1b5c07140418216 0x22e20d3c8c71246 0x5863f3801f02c2 0x1b5c210848d0419) (w 0x22e40188215041b 0x5844638923003e 0x8560ab8e5882c3 0x9040f9813b03a5)) (q (w 0xb0433688190ff2 0x154426587ff11e2 0x7c45c80e3063a 0x4ee3f3824705ee) (w 0x4ec366877111e1 0x58401887e702a6 0xbdc0d3801f1172 0x1b9a018c03102c2))))) (q (q (q (q (w 0x8f40bf413b80da 0x69e36783f082c3 0x74e1c78c470089 0x344a0a6c21d0299) (w 0xa1408941f3849e 0x3d43eb829b0fd2 0x28f43eb4223947a 0xc411187d102c6)) (q (w 0x88e217801f0fb2 0x1e41228e8b0089 0xaea022c25101ea 0x15b46e3831b02e6) (w 0xbdc0b1824504ce 0x55c3d380450fa2 0x10bc3ec8223029e 0xc82022c031003e))) (q (q (w 0x1f6c65f886502c6 0xc400f8045115a 0x17347a984ac803f 0x7c6bc8030808b) (w 0xc625c8212803f 0x27bc12c83b51649 0x13a4219825101ea 0x1dc039810e82c7)) (q (w 0x89e26385528447 0x2c920e3c661038d 0x8ae26385190866 0x6ca09ec4e90279) (w 0xb42116c1bb0476 0x2e5a119c0eb09c2 0xddc06a423b850a 0x35614380b70e52)))) (q (q (q (w 0x131c25c8dcd0ec1 0xb3452085af0e5a 0x2cf4383423d8d0a 0xadc2728463023e) (w 0x2dc3468a1905c6 0x32c4e3802b050e 0xae128826f0182 0x1ab2076c0ed18dd)) (q (w 0xdca08fc5d309d6 0xe8c06d4241820e 0x9441098d590e52 0x92e33785be81b7) (w 0x25045cd86791249 0x12fc3f183290262 0x51c13583a70b6a 0x1f420a3c6850196))) (q (q (w 0x72120c7df0482 0x287c53b401d874e 0x21c0b0424d85a6 0xbdc150831b04c6) (w 0x58415482a082c3 0x19c40c6815d05ee 0x1cf4098426390e6 0x9961d384ad03d6)) (q (w 0x3c2c05c80f304a5 0x219a136c68514ee 0x9ba139c8691256 0x8445841bf837e) (w 0x84439428591be 0x19341a9429b90c6 0x8940de8035054a 0x3cba01ac18d048e)))))) (q (q (q (q (q (w 0xa963b1849d072e 0x28642dc84970fc5 0xaa6727821305c6 0x4c44a78269054d) (w 0x34e2134c1eb074e 0x22fc3ed818d03e6 0x2302156c2f71306 0x84a158c59f1afa)) (q (w 0x2322159ce4f1f2a 0xaa15ac8ad0042 0x944717402b859a 0x24f40f987da856f) (w 0xa6215dc86503e7 0x253c15387810bae 0x23a214cc1310e5a 0x6fa15ec8b30042))) (q (q (w 0x5d2091c2d30246 0x2f0c43341758a82 0x1ef215fc86910c6 0xb063dc87bf1786) (w 0x95400080250485 0x32c13a826f02f6 0x95401287008487 0xb36023826f04ea)) (q (w 0x181a168c0fb04b1 0x11c08c42f1967e 0x19c40b042f38226 0x102c0c34161831a) (w 0x3ee00180fa830f 0x1bc408c82f300dd 0x88a17ecc0f0a36 0x13fc23a838f087e)))) (q (q (q (w 0x19bc2438d950556 0xaac290430186d2 0x73445788bd1b2a 0x1e416041cd857e) (w 0x843ec41cd839a 0x8445742ab8fd2 0xc16842c191aa 0xc0e0a188be85a3)) (q (w 0xc0401ac03510c9 0x88c0f48874860b 0x21e41b48aab1976 0x19d405b888507d2) (w 0x146416e41e9803e 0x2d64225844d0982 0x34c0dc802d1262 0x14240738012805b))) (q (q (w 0x1fa2073cba30a1e 0x75c15041b98252 0x7d4767817e83af 0x52a0c6c18d036e) (w 0x2f0c73783fb0a1e 0x5ac4678a308297 0x294149416b81a6 0x1c5c36d87550546)) (q (w 0x296069816b0e22 0x4ea0b5c3791179 0x44c08c82f301de 0x7d61e0889c8277) (w 0x46406880470149 0x22aa023c0d30226 0x29601088c90162 0x12341f782c707d5))))) (q (q (q (q (w 0x1f7c07387d881a3 0x25042ff89da8527 0x1d8c24e84b91b16 0x5ec3b380030c62) (w 0x30c0e5823d0e2a 0x257412881eb074e 0xa863428101108e 0xb1e46b80e71165)) (q (w 0x7459e804914a1 0x211c06183a701aa 0x2da4152830e85bb 0xa843cd82dd0006) (w 0xe9c06187250396 0x404423825103d6 0x2f4c04a42a18d0a 0x3ac2cb8da70bf6))) (q (q (w 0xa843ba825916d2 0x110c16380c305ba 0x211c12881eb03d2 0x25740b986850202) (w 0x8f40164095803e 0x40442381eb0542 0x281c451423d8d0a 0x8f414542c78b3a)) (q (w 0x8f60f581e90542 0x2234450814b0119 0x274c2fd802d05c2 0xddc075814f0b2e) (w 0x96411e893116d2 0x30c16e87750002 0x211c0808095058e 0x7a434286a704a2)))) (q (q (q (w 0xb600f81eb074e 0x276a04ac42f0525 0xa9c4c98329055e 0x1bfc07d423d929e) (w 0x303c17e82f30226 0xedc4a081870a36 0x8f409885d5069a 0x31c0f583a70d0a)) (q (w 0x61e12087d881f7 0x371a016c42f005a 0xdea016c02d012a 0x343c62d4095874e) (w 0x7e40988765170e 0x33dc53b811f04da 0x254067868514da 0xac44c184e9054e))) (q (q (w 0x594403411f8a2a 0x1920b2c4e90bba 0x47c0b2831f0062 0x35f41538a6d012a) (w 0xac411d84e91306 0x1a1428a802d19ee 0xe8c02780d4805b 0x10bc01682aa8063)) (q (w 0x10bc155404f803e 0x14645c780da80cb 0x368c4e480f9022e 0x33c0608a510412) (w 0x2e5c65b8ddd01ea 0x10bc3ef40f984a2 0x6dc0c08d16823f 0x1fa404d8165831a))))))))) (q (q (q (q (q (q (q (q (w 0x47c28a842f01f2 0x22aa07cc02d009e 0x28f407c811f8012 0xb600f802d009e) (w 0x2da406e806f0039 0x164c076404f8a82 0x2cf408940dd803e 0x2dc2c8804e81db)) (q (w 0x5c41288205050e 0x1094116404f803e 0x1edc12380790106 0xa2c02787dd007a) (w 0x5cc0a78157001e 0x2574376819501ba 0x1b94394872f0e5a 0x2dc2b3842f056e))) (q (q (w 0x5c41288205050e 0x19421787e10056 0x2dac07d402b803e 0x13e015801f0b26) (w 0x150414f8add1929 0x120c33982f70b22 0x1f6404d87dd020e 0x196007803d003e)) (q (w 0xac2178515009e 0x1446b24079805a 0x4c404e873d0a36 0x1c5c370817b18b6) (w 0xbec6068c0f0b5e 0x2a7453b8b6b076e 0x7c2c985cd095a 0x33c06080650d0a)))) (q (q (q (w 0x31c217851500f2 0xc92015c02d0056 0x44226842d0292 0x15b46f88a07012e) (w 0x13c4cb842f0fae 0x1a1471a8dc703d6 0x10bc155802d0056 0x12e44d64011803e)) (q (w 0x3ce4370839d0186 0x29b40b18095019e 0x260c2748433054e 0xeec67b8e350562) (w 0x1d12015c5150d0a 0x72408582eb0dc2 0xec4484404f8b46 0x36c2738519098e))) (q (q (w 0x377465b804f0416 0x94412c83b5064e 0x3d452881970332 0x80c728404f8056) (w 0x174423485770a46 0xb4c316872f1a8e 0x392c012827504e2 0x44c08c82f30e46)) (q (w 0x7c1d385931242 0x1962638f8480a3 0x1a1c25184330239 0xbc203cc4e30862) (w 0x8bc03280791bfe 0x1cb437287090e62 0x36f413740838e5e 0x164c28e84051b1a))))) (q (q (q (q (w 0x25e2e8801f074e 0x26c3d382451715 0x2984164801f0cea 0x10bc28a8083012e) (w 0xe9c2c980390bf6 0x1440ab814f003e 0x9340168011009e 0xd743158e8480a3)) (q (w 0x392c79c874d022e 0x33c00f85931242 0x8ac23840978182 0x2c9204dc3b50a32) (w 0x3aac5498f3903b2 0xed406080cf0b26 0x27600f8097021a 0x20c6ff82d30d49))) (q (q (w 0x26c109809d0ba2 0x25c0ab810d076a 0xe42178051019e 0x7c01680110b26) (w 0x15e418582328073 0x225c6748cfb0aea 0xe419580b7065e 0x44015801f0b26)) (q (w 0xf542934039805a 0x18b46a3405189ce 0x94293827108d2 0x3a94725876d081a) (w 0x12e4032872b0e46 0x44c0798119098e 0x2884138408380a2 0x1b60368025088a)))) (q (q (q (w 0x1b47258f7d1b61 0x14a42718469067a 0xac02880830a46 0x3bc0798119074e) (w 0x1f72036c01f0226 0x25e2178083807a 0x47c0368591001e 0x7c0278a3d0056)) (q (w 0x276041800e80db 0x1ba404e817706e9 0x176c392409d80ca 0x2e44315871d0aea) (w 0x10cc04e835b11e6 0x47c21785191ea2 0xe9c0278a3d0056 0x13e00f812300da))) (q (q (w 0x29a013c177004d 0x36c403782550242 0x11a42338115004e 0x1dba013c35d09c6) (w 0x2dcc20680790e0a 0xcf4013851f175a 0x48c1d3802b085e 0x315c0954027803e)) (q (w 0x20c2a0802700df 0xac08f842f009e 0x1b40ab800f147a 0x20a013c01f0246) (w 0x47c21780270b22 0x3c00f8a3d0056 0x3ce47258214804f 0x1942d2404f819e)))))) (q (q (q (q (q (w 0x45a027c59b009e 0x1d34725862b1d0a 0x12e40328b251e72 0x14406080cf098e) (w 0x2dcc5d6808280cb 0x194291852909c6 0x47c2178051009e 0x3c00f8a3d0056)) (q (w 0x25c08f404f804e 0x16440078a3d0056 0x2c92027c01f009e 0x20c19e849f0b72) (w 0x84c06080cf001e 0x2046aa4051803e 0x1504037805080cb 0x26c03280830b22))) (q (q (w 0x33c027810d076a 0xac08f842f004e 0x1f4c007801f147a 0xb4008842f0072) (w 0x51a008c42f0fc2 0x32fc1664027997e 0x40416e402b85aa 0x61c016c1230d0a)) (q (w 0x46408981e90056 0x9444381868057 0xae08c802b1262 0x22ea01cc15d01a1) (w 0x29408f88ad043e 0x14633b81da809f 0x2446483011175 0x196142804f0886)))) (q (q (q (w 0xae00f80110056 0x22fc45882e91141 0xf4c2fb81cd057e 0x250404a89250402) (w 0x17f42da84bf129e 0x9c0a88e1f135a 0x36416a825f197e 0x19409186a703d2)) (q (w 0x1f72013c5fb003e 0xb843ef87d90296 0x1c7c0ce80eb13a6 0x2da4394800104b2) (w 0x7a41288101005a 0xe9c09186850d4e 0x17ec0a7801f00ca 0x440138187004e))) (q (q (w 0x1c6412140278056 0x16f43ca87990dfa 0x1be18188b080db 0x38f203cc08f1159) (w 0x250427080350842 0x12d425f87e30422 0x387c4d68269077e 0x1940f482d5197e)) (q (w 0x19d403c800f00de 0xf944a04035803e 0x372c30c809307c6 0x56411882a5052e) (w 0x1da438687310c62 0xc01280290f3e 0x1cb439486e50396 0x4040168b690e5e))))) (q (q (q (q (w 0x7a4128884712ba 0x1941d381230d0a 0xc140a78035003e 0x9c007806f00f2) (w 0x7c00886750056 0x9e6c980368007 0x22fc45680e71139 0x121c16280508053)) (q (w 0x1f640588d9506d2 0x32c00880290fbe 0xd7a001c00301a6 0x1d74146857b0bba) (w 0x140d5800104b2 0x5ea000c251040a 0x9c4389870305a2 0xd7c31687590ebe))) (q (q (w 0x2542ee804b0b52 0x12b4091800104ca 0x2dac2e682fb0b5e 0xaaa000c01f0b26) (w 0x7c000804f01b2 0x21f417489968003 0x16441d94005816e 0x387c25f84d100da)) (q (w 0x48c16a8b83135a 0xfb2014c01f074e 0x2da400e8b3d00d2 0xa1c0518247117a) (w 0x5cc1d3872904a2 0x2194128820512ba 0x48c353814303e6 0x5b43ed401d800a)))) (q (q (q (w 0x1ca425a8195029e 0x48c1288205052e 0x14014801d074e 0x3c00f867500f2) (w 0x1b5c65940298002 0x251c023814f0576 0x253c4a0820909c2 0x7401482990bb2)) (q (w 0x1e409183a7000a 0x4007801f0cea 0x840a188c8800b 0x40078079000a) (w 0x5aa000c01f0cea 0x16bc6e389e90162 0x42e68b6b05f6 0x7c00185930022))) (q (q (w 0xc4c15482b6800b 0x7d40b582bb02ea 0x3c03c814310fa 0x4069804f000a) (w 0x7c33a80030ace 0x1dc38540018022 0xbdc19981350322 0x232a001c8bf10ca)) (q (w 0x161398d190666 0x1445083330361 0x5ec012811501d6 0xc5c3b282e10e2a) (w 0x162d681730d0a 0x22144cb892b1971 0x16b43e08005003e 0x2e1c317817309a2))))))) (q (q (q (q (q (q (w 0x344c44389ad1c3e 0x2e5c05c846505aa 0x7c0598123074e 0x16d43e08004803b) (w 0x9bc13a8e1f0c5e 0xe9c0918b9708ca 0x5843e84005803e 0x26a405980050592)) (q (w 0x1600f8b970fbe 0x45407980ef0dc1 0x181c117813b0122 0x1ca43728bad0e62) (w 0x37346d08dc90e5a 0x16bc2ca8a410ff6 0x1a1400f83a70246 0xe9c5cb80b9000a))) (q (q (w 0x7400f80b30246 0x1a9c001801d0fa6 0x22001c5fb172e 0x22fc464886502ca) (w 0xf9c46a4005803e 0x16bc68c82731196 0x221c0df81730b5a 0x69c131401d85aa)) (q (w 0x47c00e89a90fbe 0x2e5c00180050166 0xab44324003803e 0x218436083ee803b) (w 0x74059805f0dae 0x2e5c1348cc309c2 0x76001800f003e 0x8602f86c10419)))) (q (q (q (w 0x7400280b3023e 0x7c5cb8003001e 0x1f7200eca7f0007 0x276c0a784b5060e) (w 0x1246ff8595022e 0x35427084ef0386 0xd543558f0b14a2 0x3d408082e3011a)) (q (w 0x29dc2328cb71bba 0x88a012c01f0d0a 0xccc09a819101fa 0x1f7c014c7d105ee) (w 0x34c00e80250d4e 0x400180cb019e 0x1c5a00ec5fb0022 0x1a7c0bd85b50ef6))) (q (q (w 0x189c53b8207138e 0xe9406d8d5b0932 0x3d452882091b46 0x961288cb71bba) (w 0x1f7c06886cf0051 0x47c01280051352 0x34c00f85fb003a 0xc06080cb019e)) (q (w 0x1f6a002c0110002 0x12408b814f041a 0xb940468a5106ee 0x377407a817105c6) (w 0x32c069801f08ca 0x84007401d8006 0x562012c7db0fae 0x1c3c03f82310126))))) (q (q (q (q (w 0x1de43be86f70e6a 0xacc1df83d709a6 0x88410380310d3e 0x45c24c862708e2) (w 0x13406d8d5b00a6 0x29441048da30092 0x32dc6ee80f5003a 0x14007802504a2)) (q (w 0x34c06780cb0182 0x7c00080110006 0xb8c12c80408007 0x3d41938dc102e2) (w 0x1a141288cb71bba 0x18b412c8750800b 0x1cbc13285a908d2 0xe7412987151e72))) (q (q (w 0xedc75585af0eca 0x31bc53b8ca705f6 0x164c2568f370b9a 0x7c0b786850bf6) (w 0x1344135401d800a 0xf445e87db0766 0x159c00f889d03ea 0x740078e7110fa)) (q (w 0x1409183a70172 0x8402f81b08053 0x7c23280290057 0xa600e800f000a) (w 0xa406980cb0049 0x1600f8005003a 0x760918207108d 0xbac26983930565)))) (q (q (q (w 0x1b7c79c87430efa 0x36c1fe801d01a6 0x9645288199032e 0x377407a8327197e) (w 0x11b200ec251196e 0x134470383a91a4a 0x9ac127862f097e 0x21943ed80259a26)) (q (w 0x1400e887d1192 0x235401289e08053 0x16b42d78d191972 0xb5444381bf02e6) (w 0x1fa2016c5fb003e 0xb4018c9a9034e 0x7c0fb811f0052 0x2192014c005003a))) (q (q (w 0x8443e88c9004a 0x3c00f8a97023e 0x26a435180e28043 0x8401588c91266) (w 0x119400f8029001e 0x1f6a00ec005003a 0x32c00f811f0062 0xc002801d01a6)) (q (w 0x235a000c0110002 0xffc6ca881b0b26 0x280c25a867f07c2 0x50c451800f01a6) (w 0x167400f88b30162 0x165440d400382ba 0x14d418383ff119a 0x2efc00784b509c2)))))) (q (q (q (q (q (w 0x34447486d7171e 0x2cc451848d034e 0x4460815d0006 0x9a000c011003e) (w 0x6a40e04003890e 0x120c7408980800b 0x61421b83490086 0x3a040f840118002)) (q (w 0x62412e81850692 0x3a044db401d8002 0x7e00081850692 0xb242d6853d0ab9) (w 0x9600081048043 0x22da013c00100a9 0xbea014c03d0022 0x346400885ad1166))) (q (q (w 0x61414380b70b9a 0x446d3402b8002 0x6142a4802b005b 0xb2015c0010052) (w 0x6142a4802b0b26 0x1ee2015c0010052 0x99c155802d83c6 0xa401582b50022)) (q (w 0x182008c001030a 0x4f410b402984c2 0xae07a8287016e 0xeba018c03d001d) (w 0x15c6f989ef12f6 0xd607a81fd09d2 0x1e9c05e81571211 0x6141a482670316)))) (q (q (q (w 0x272400540378002 0x32408b8b8f017e 0x54c26583831a3a 0x407a8287016e) (w 0x4422180370017 0x19c1c540118062 0x2bc2e38223078a 0x26cc1e0864d00ba)) (q (w 0xa1c1a48d191a2e 0x4400085fb030a 0xf401340118062 0x70a008c011004f) (w 0xa1c05b85930b9a 0xa600080288063 0x4600080110029 0x5607a812f1919))) (q (q (w 0xae28a82b10055 0xde2da84d113b5 0x6d200ec1a50039 0xf443787d10996) (w 0x444328001030a 0x740874011804e 0x9743e483f70052 0x460088001030a)) (q (w 0x1a4c18a82db03d9 0x76000867d0d02 0x2c22008c01f0021 0x3144ed401f8326) (w 0xf600089ad004f 0x29ca020c6110a45 0x844ed4027804e 0xfdc0c2856d135a))))) (q (q (q (q (w 0x400880091156 0x9a021c4c30043 0x61402180010d0a 0x6e2013c0010042) (w 0x84013804391d2 0x860088009016e 0x2ac05481530081 0x86c01980e5043a)) (q (w 0x28042a2854d025a 0x6f40e280590fa2 0x6b41fb8185048e 0x21cc00086850022) (w 0x9e00880210012 0x17cc3eb856d02a9 0x229c00485150db2 0x6b429440338002))) (q (q (w 0x99c3d881570816 0x84013886f030a 0x2802010c0010022 0x9e00083f70a7a) (w 0x6cc5cc80ab0299 0x153403982230436 0x6f40318b670a8a 0x91c7398a01038a)) (q (w 0x1a1400083f7030a 0x28bc45c84c511da 0x4445487e702a6 0x5a411c40418042) (w 0x61407b8247025a 0x23b402088f10002 0x131408440418042 0x4445487e704ce)))) (q (q (q (w 0x1040108001030a 0x1065a2810e8043 0x82023c2c9004d 0x61401340498142) (w 0x15b42d940278002 0x22ac407889b0fae 0x1f62025c011038e 0x6146918267005a)) (q (w 0x9e2016c001101e 0x84025880f0cf6 0xb24148404d8002 0x134342802d004e) (w 0x12402580b50986 0x413e40218042 0xb60008280804f 0x37a024c00104f5))) (q (q (w 0x4070404b8002 0x13e0008260809b 0xd82028c00102f1 0x41b340538002) (w 0x15e00083f680ab 0x104a02cc00104b9 0x406b405d8002 0x186000844680bf)) (q (w 0x1592031c001094d 0x418840658002 0x1b6000865480cf 0x19ea037c0010cb5) (w 0x434940778002 0x1fe000869480f3 0x1aa2040c0010d2d 0x43e140838002)))))))) (q (q (q (q (q (q (w 0x2460008698811f 0xfa049c0011d51 0x40c7403f8002 0x25e0008098812b) (w 0xbb204cc0010571 0x402d409b8002 0x226000808880b7 0xb6204ec00103b9)) (q (w 0x408d40a38002 0xee000803a814f 0x1d2054c0010469 0x40c240758002) (w 0x2be00081d08157 0x5f205cc0010305 0x40f340c18002 0x31600081888187))) (q (q (w 0x5a2064c0010741 0x411f40cb8002 0x34e000827e819f 0x7ba06ac0010505) (w 0x40b340d78002 0x6000808481b3 0x18fc03c8cef1d01 0x11e02386a0810b)) (q (w 0x227405587db099e 0x2446486850022 0x231a06dc0110042 0x36e01080db101e) (w 0x8406ece711139 0x8406d88ad0022 0x37e54b833e81b7 0x3864a7859f0fc5)))) (q (q (q (w 0x2b4206dc02501b5 0x3a071c6650912 0x397c01e40db81b6 0x227453e803c81cf) (w 0xf605580210022 0xf8411180ff18d9 0x12d43d9815d053a 0x1a1401e8267008e)) (q (w 0x36c2fd80030156 0x22a2001c03d0d4e 0x3c42bd40eb868e 0x3be2e683ab1b7e) (w 0x4417380110119 0x2b42046c003007a 0x22a42488085810a 0x3c6055801100ae))) (q (q (w 0x15e05580570109 0xc45c801101bd 0x17ec01e808d01e2 0x124402b400381b6) (w 0x36c2fd800300af 0x9dc45c4003807a 0x21608f88a8807b 0x11a046c2b5118d)) (q (w 0xaac2678a9f0c4e 0xc008800904b6 0x121c74a40478156 0x36c2fd804711e2) (w 0x840468011010a 0x2445d40478006 0x44023808d9172 0x2cc46440478006))))) (q (q (q (q (w 0x37c46340f18012 0x84023846501e2 0x11e0088003010a 0x1984568848b0d69) (w 0x84008889d1192 0x11c02b8003008e 0x2182001c0db0bf6 0x2ac008800301ce)) (q (w 0x38c43884650536 0x11e001802110ca 0x219406d85fb00ad 0x4402381b110e2) (w 0x29f2001c0030042 0x8634289ad14e6 0x91c02f819f0379 0x31433980d6808f))) (q (q (w 0x2ac02340578006 0x11e0078003018a 0x67c0dd89d70075 0x2ac008805f010e) (w 0xee00180c9018a 0x22e445d83d91359 0x231c69188f08157 0x361445f40db83ee)) (q (w 0xa055c0ab01b6 0xfc05540c38186 0x32405e80c50592 0xec02b80470006) (w 0x2a0c3f3403f8186 0x30c01f82e711e2 0xc06282c90022 0x35a008c03b00ae)))) (q (q (q (w 0xc06280110cce 0x120c4aa810e8007 0x19c087401180de 0x43a01dc055011e) (w 0xb201fc04b009a 0xb602a804d0172 0x20c60780750dc1 0x1a144d688f90032)) (q (w 0x2d32023cc610252 0x26b400c80470106 0x122023c1290d0a 0x68411240578172) (w 0x35c01d407580e6 0x2ae02c867301aa 0x149c00983ff17ed 0x44270850f0a12))) (q (q (w 0x120c037822303be 0x43c02680568027 0x24c4a58226809b 0x16442a083131c6a) (w 0x342427087df1432 0x1f743f0868512aa 0x13c06940578006 0x120c02b8099021e)) (q (w 0x1f4421b868500de 0x4a02bc0ab016e 0x54c4d682c9011e 0x15a202bc0570996) (w 0xffc1dc85ad1a86 0x276c00c8bc90df6 0x1f5c2b68153126a 0x2244308033048e)))))) (q (q (q (q (q (w 0x1a1402b88a310ea 0x255448582488067 0x34a02bc48300e6 0x15c087804f0096) (w 0x13e21b806f0906 0x2312026c08f0099 0x1a143ed825f009e 0x22f444e887d1182)) (q (w 0x892019c0030066 0x5fa027c0730352 0x30405c83dd0082 0x1063378049015e) (w 0x19c23f80ff01c9 0x12631b864d0c96 0x15e16b807b026d 0x11c00c8083054d))) (q (q (w 0x2dc34284c314e6 0x2ed409487dd050e 0x110c14380b70ada 0x442023c0330006) (w 0x2ec4214836900d6 0x318436e88690496 0xb3c5d58b730766 0x138427284eb05ae)) (q (w 0x2dc51a82370a52 0x19e001815310ce 0x88c08780b90389 0xda402784e100fa) (w 0x19c6d285230cde 0x54c04485fb048e 0x97c43740678006 0x6b452287d100ce)))) (q (q (q (w 0x22443380b70886 0xcc02380c70006 0x1ca40a780ec808f 0x38417082e50636) (w 0x3184462842d048e 0x31245ca82c905ae 0x351401084cf04be 0x21f445e88f90fb6)) (q (w 0xc01980471182 0xce12f80948043 0x230401088650fb6 0xc02388bd10fa) (w 0x18746a181e48043 0x6412385ad0b72 0x1bec1ff88b70d3a 0x24d412f84cb1792))) (q (q (w 0x21e434287d902a6 0x8445788ad1166 0x21e401940198006 0x1f6400188b3115e) (w 0x66010801910c6 0x440ef897d16cd 0x1b2008c06f1806 0x2e64008804b024a)) (q (w 0x10dc02a806f0906 0x1d41ab838a8023 0x34039836b009e 0x28b2006c003048e) (w 0x12402040218b72 0x2374337836919f2 0x25944a785d90b96 0x2e5447288931a86))))) (q (w 0x340108b7300ae 0x239444986a707fe 0x132c0a988d30d0a 0x137c27584e509c2) (w 0x23b43f388a90e7e 0x22a40a98b850006 0xd8fce 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114652817),(1,229),(2,127004599976071),(3,1842028328526471187),(4,17114497145),(5,4169401057656607006749),(6,5030569960002511966027316883890231),(7,1966192),(8,1117015867320344696),(9,968391027671703584),(10,572004985123086344),(11,53332018692116),(12,1117015861414010966),(13,262471399174598936928928899076),(14,1121530462130700423),(15,1107986125592977447),(17,2292174757820628414903070027300870),(18,1974497),(19,134153036513444),(20,134154714120339),(21,572018731837481015),(22,14295646341),(24,38387859393795352930476087),(26,572019281593294903),(27,69826572296221),(28,17181712597),(29,117110606282886),(30,117655798071382),(31,14295408774),(33,9371513496329519644727),(34,38387564205356126589993015),(38,14295728262),(39,16175128711),(40,160531650748420),(41,2040053),(42,2007253),(44,1499315),(45,4685950429614880342045),(46,134153036554404),(47,1548462),(48,17114259606),(49,74962403673992324487102584),(50,136353871233078),(56,468429891147636781),(57,1122439),(59,2089209),(60,16577429668),(63,666599272888442972),(64,3910984495092619116572),(66,136353669955668),(67,1450159),(68,1761463),(69,8781650092566125265071),(70,1117010369560166486),(72,17114259591),(74,12281913456),(75,1157539466128269448),(77,8117540287060777271430),(78,2097297),(79,66527433515093),(80,2039920),(81,120960776315013),(82,968343197238165588),(83,279806489250093411274905190429),(84,16577233044),(86,136347495702622),(88,15101255893),(89,123703179010133),(90,2040039),(91,1491011),(93,139649050722388),(96,1417381),(101,140203907326128),(103,16174653576),(104,140752589594784),(107,16510329015),(108,17114652855),(110,123159530176599),(116,15973802119),(117,1013428127886409812),(119,807175293178273295360751755302),(129,1013427578130604118),(135,9798992004),(147,1116962534630105175),(150,1035927981665927332),(156,140203907670231),(159,8522967770889374326806),(160,2576168106353267295535843028475958),(162,40878142403213156641604440317359833138),(164,8187912261),(170,508960090381066257),(175,17114325164),(205,62129320009796),(207,12282355879),(209,15503581351),(210,12282290311),(212,15503515783),(215,7010587003509603074183),(222,11812520100),(231,38387232159450401949925398),(233,76775645059163404664881288),(234,1040401340360745015),(235,1107986125593870502),(240,508963937866588197),(253,7896161326732369788982),(254,69826572378191),(255,32039855012066195602448421),(263,123709353992340),(266,53327790481415),(268,5192928283521803777459651633201340),(271,17114603733),(273,1196169),(274,16174596232),(284,140203907317935),(290,1450129),(291,1974449),(299,16174579848),(301,139646433140757),(303,38387859393795352796086301),(316,139652339056725),(327,12752183431),(330,549505681905721421),(337,14942277077604128309252),(341,69277353426972),(346,1008875593884500054),(350,69277353599062),(352,1026889992394014806),(353,508963389520404559),(357,62128581353501),(367,1040401338749927479),(375,1013429225922199728),(381,38387564232380474408632386),(384,15503990999),(408,32039855012066195602448388),(415,1117016417009041436),(416,72543961901048205465387068),(419,16711950551),(424,17114603735),(449,62128917159965),(458,172882219891450331054649270457350421430318),(485,1153061708514164919),(531,314470926044064373018454573122),(560,508963939276259396),(569,140754602655920),(598,69826572509246),(623,6510329885),(679,33539064520726),(882,1751958533056086060),(908,3350821),(918,1819512527466643500),(927,136347495604245),(939,7248552027),(942,3318087),(1078,544994935452770372),(1132,103364830945329),(1168,123314603042287726832926752),(1169,136350247354464),(1178,6510215197),(1181,38085074302354262623354902),(1186,572017632124526614),(1187,544996034964398118),(1238,8523579452),(1243,16712122581),(1252,47832446869511),(1260,4501446951832817950759),(1281,59379802611732),(1294,67077793423452),(1296,7248511027),(1302,67077457747997),(1312,69826572492892),(1347,4685981960860659916848),(1359,46734747344916),(1368,495453140528439334),(1436,486445941139406884),(1440,62129588469808),(1445,69826370822199),(1468,544994935452770340),(1475,69826572492860),(1504,418872699906048006),(1522,136348636741648),(1546,62129185718355),(1591,69826572509278),(1623,508966138433806372),(1628,125352446664771),(1632,544997684567384131),(1643,9445746345482021298277),(1646,9150598491986426708088),(1647,16712106199),(1715,100617059352726),(1724,2040033),(1744,4686022496006420889647),(1749,1117016417612955768),(1754,1116958684795822165),(1766,4686022496006420889679),(1807,8523710524),(1811,105011884204135),(1819,136347495669845),(1834,4169432591651031146543),(1838,50583374045213),(1845,21103705478206154725143263955883868206),(1884,8855464099249048592480),(1896,4686017992406793510960),(1925,69825095983126),(1979,414377896304517125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1cfc00682c9002d 0x3646380111152 0x343f384cb1439 0xc463868511a6) (w 0x3600c88b900ca 0x34008c05319bd 0x66050800c802f 0x19d401e8879084d)) (q (w 0x6400188b3115e 0x360068017115a 0x3200bc19f1acd 0x13c02640198056) (w 0x16c3e840218592 0x49c04a80b710d6 0x66050800d0032 0x37345c387570281))) (q (q (w 0x1a142748cb90b2a 0x62015c0030b5e 0x1f72019c00d006a 0xc44088cd00b6) (w 0xd401580ac806b 0x6400684e90066 0x13a463787de8057 0xac05a84e909be)) (q (w 0x73a00cc019001a 0x5403482250326 0x6407a88bd0b22 0x39aa00ac003001a) (w 0x22f44d68e1f09a2 0x3400c88c110fa 0x2d2c17280210006 0x22fc0ea82df027e)))) (q (q (q (w 0x3d446287db002a 0x5600c88c7001a 0x231c00a809510c9 0x1f6a00ac0a10032) (w 0x54460887d04be 0x860018019117a 0x2ac4256846713b1 0x15043428045128a)) (q (w 0x2d445f858f0b9a 0x5445e8021118e 0xc006801901ea 0x2ac400f84ac8057) (w 0x2d445f858f0b9a 0x199c02c8015117a 0x84463802b10ca 0x3406e80030032))) (q (q (w 0x165404f400d8032 0x66058800c802b 0x7e00780250019 0x86372871100a1) (w 0xae00f85cd128d 0xa341518f770229 0x3bc26780cd0332 0x1d7400c889f0fba)) (q (w 0x2d2c17285b70e5a 0x12b4466886705f6 0x2dc00f85cd0b26 0xa240a240338006) (w 0x5cc43582ef00f2 0x32bc17d82c90452 0x15045c3802b1da2 0x164c17080330b5e))))) (q (q (q (q (w 0x1a1400685cd095a 0x32015c0b7003e 0xac46580338602 0x97c3ef40358006) (w 0x2dc019801f11ae 0x234a015c02b006a 0x3aa019c003068e 0x341a380191c6e)) (q (w 0x7c00680331482 0x13200cc0890056 0x1734458802b81d2 0x387c17d82c90b96) (w 0x21e400681030b2a 0x6445785af1166 0x335a019c003003e 0xf400f88af0daa))) (q (q (w 0x6400680331172 0xdc1ca40198006 0xb7c17282e30fba 0xc44658f0b03fa) (w 0x1454466886701ea 0x6400680b3003e 0x1c2018c003016e 0x97c1ca80810292)) (q (w 0x373400680b30a2a 0x642d786851b42 0x2362019c01f0b2a 0x167c5a086af02ba) (w 0xd6342801f001a 0x3d4785854f0065 0x6400f85af1c3e 0x7ec01588688067)))) (q (q (q (w 0xbec2e585cd0066 0x165470f82c9006a 0x119400f80310b5e 0x5a015c0b70032) (w 0x134087805f01fa 0x227c01682f7051e 0x16400c800d0166 0x75a00bc0030056)) (q (w 0x69406087df0ce2 0x16402a803b004e 0x97c17d85cd067e 0x330470f82c9006a) (w 0x7c00b85af0b2a 0x64006867508ca 0x74c07440178056 0x17ec35381a906da))) (q (q (w 0x7a013c073003e 0x389c18d402b950e 0xb24491802b0452 0x234c2d7800d0a2a) (w 0x2e1c0018017003e 0xc00b88d3003e 0x123404d81bc8057 0x17bc0454031807e)) (q (w 0x36ac2968cdd06ca 0x5c006820f0062 0x17c18a803f0346 0x12340688027009a) (w 0x145401588dd1246 0xcfa013c017001a 0x16bc01388a9145a 0x64232800d11a6)))))) (q (q (q (q (q (w 0xc00f8685002e 0x5c6bc800c802f 0x5e06b804c801b 0xcc4010840703c1) (w 0x2c45d4019805e 0x88c12b88ef0026 0x1fa40a980550052 0x21cc042800d0176)) (q (w 0x225c0214013801a 0x4c0068873001a 0xb0c0ff8cae8027 0x237a00fc5af0336) (w 0x28c087801f000a 0x23a425a84bf09a2 0x2ec014822311aa 0x16001800d00aa))) (q (q (w 0xb2c3528a211275 0x22ec24680f5000a 0x23bc2d788e9014a 0x235446487e9004a) (w 0x21cc0428003001a 0x16006801311e2 0x1fa412d84cf1405 0x9447785af001a)) (q (w 0x235400988c9000a 0x6ba002c003001a 0x17c0d2808705ea 0xb402e8029021e) (w 0x16404280bb00aa 0x232009c00d000a 0x1446a80150112 0x3447880130886)))) (q (q (q (w 0x1447880950006 0x32c2394005801a 0x3c00282470d9a 0x1cc067815e8027) (w 0x91c065804d063a 0x214002800f0d9a 0x1a2400c400f801a 0x7c4368b79052a)) (q (w 0x1d5c2a08e550586 0x1c01140158b5e 0x1e0ab82151242 0x118459c840103fd) (w 0xaac1c184cb126a 0xaf42ca85af0eae 0xc006800f0582 0x219c00587dc8033))) (q (q (w 0x1c3d3401f8006 0x1f8400a87df0002 0x1e2ca80f50016 0x2ce438c802f00a1) (w 0x132c49084610596 0x1c43587d102a6 0x6400f85950b5e 0x1e00780b7000a)) (q (w 0x27417f80970635 0x1f145f2824502b6 0x1449a815507fe 0x3c00387e70996) (w 0x2e16580a6800f 0xbc00584bf0035 0xb0c0cd8e5516f2 0xd02005c5af0a82))))) (q (q (q (q (w 0x2fc03f8bc10266 0x45c08989c9017a 0xad445e80f50bf6 0x1eea007c00d0006) (w 0x22fc00781510002 0x23043ed8eb90016 0x17ec15a8865117a 0xc0038013000a)) (q (w 0x14042821f001a 0xe40424001801a 0x1400388c70d9e 0x5a000c00d0002) (w 0x214000866d0122 0x57a000c00d000a 0x8e418e812d0182 0x91c36681390196))) (q (q (w 0x305454f4007800a 0x23b4005c73f0fce 0x231c46984c3000e 0x400284430012) (w 0x36d445c40078006 0x110c00488c7000e 0x141a880050002 0x1c72e88b8800f)) (q (w 0x110c00487e7099e 0xf2a003c0050002 0x130c005400f8d9a 0x3c47688d3118e) (w 0x24003866d01ae 0xc00280010886 0x86428086bc8007 0x18d400780030d9e)))) (q (q (w 0xbe406c80d700c6 0x1c33680610122 0x1400084430012 0x2a400e803e8003) (w 0x22ac05d89b7091e 0x34000807700a6 0xc03b82788007 0x680010022)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h20 h28 h44 h58 h59 h62 h64 h76 h78 h79 h92 h96 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3996,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,Z2019,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4087,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1338 u92 92),Z2250,(R (R Z3104 u92 92) u116 116)⟩,⟨Z554,(R u79 Z1591 79),Z2416,Z3427⟩,⟨Z922,(R u100 Z1857 100),Z2639,Z3755⟩⟩,⟨⟨⟨Z35,Z4012,Z35,Z35⟩,(R u85 Z1169 85),(R u100 Z2054 100),(R Z2910 u116 116)⟩,⟨⟨(R u1 Z414 1),Z4117,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1389 u92 92),(R u37 Z2291 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z642 u5 5) u15 15),(R u96 Z1656 96),(R (R Z2457 u44 44) u176 176),Z3505⟩,⟨Z968,(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4033 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1222 96),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u12 Z462 12),Z4135,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u85 Z1487 85),Z2340,Z3262⟩,⟨(R u79 Z765 79),(R Z1735 u36 36),(R u57 Z2490 57),Z3604⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1932 101),Z2792,Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),Z2168,(R u121 Z3026 121)⟩,⟨⟨Z505,Z4154,Z505,Z505⟩,Z1553,Z2382,Z3321⟩,⟨Z830,(R Z1788 u36 36),(R Z2591 u116 116),Z3661⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),Z2837,(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4000,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1140 21),Z2026,Z2887⟩,⟨⟨(R u79 Z344 79),Z4092,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1352,Z2255,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z558,Z1597,(R u79 Z2421 79),Z3447⟩,⟨Z927,(R u100 Z1866 100),(R Z2644 u116 116),Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4018 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,Z2064,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4121,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1393,(R u101 Z2310 101),Z3227⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3521⟩,⟨Z972,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3898⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z470 12),Z4140,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1500,Z2344,(R u96 Z3297 96)⟩,⟨(R u79 Z774 79),(R u100 Z1752 100),Z2541,Z3611⟩,⟨(R u21 Z1057 21),(R u101 Z1937 101),(R Z2804 u126 126),(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1288,Z2188,(R u121 Z3036 121)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4160,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R (R Z1576 u15 15) u32 32),Z2388,Z3327⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1799 100),Z2600,Z3668⟩,⟨(R u21 Z1082 21),(R u101 Z1985 101),Z2841,(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1144 21),(R u100 Z2043 100),Z2894⟩,⟨⟨Z370,Z4096,Z370,Z370⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2266 100),(R u121 Z3144 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u96 Z1636 96),(R u79 Z2427 79),Z3488⟩,⟨Z934,(R (R u100 Z1870 100) u116 116),Z2649,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4024 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1204 u20 20) u32 32),(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1458 21),(R u101 Z2322 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),Z2480,Z3545⟩,⟨Z985,(R u101 (R Z1904 u69 69) 101),Z2765,Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1239 57),Z2147,(R u121 Z2945 121)⟩,⟨⟨(R u12 Z474 12),Z4144,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1517,(R u62 Z2349 62),Z3307⟩,⟨(R u12 Z788 12),Z1756,Z2560,Z3633⟩,⟨(R u85 Z1062 85),Z1957,Z2813,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4062,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨⟨(R u12 Z520 12),Z4166,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u96 (R u79 Z1582 79) 96),(R Z2404 u15 15),Z3353⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,Z2610,Z3694⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2853,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),(R u100 Z2048 100),(R Z2906 u116 116)⟩,⟨⟨Z403,Z4102,Z403,Z403⟩,Z1381,(R u37 Z2281 37),(R u62 Z3168 62)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u96 Z1652 96),Z2439,Z3496⟩,⟨Z956,(R u37 Z1882 37),(R (R Z2671 u20 20) u36 36),Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1217 96),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1475 85),(R u62 Z2332 62),Z3258⟩,⟨(R u79 Z751 79),Z1712,Z2485,Z3557⟩,⟨Z1027,(R u37 Z1908 37),(R u62 Z2770 62),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1251 57),Z2164,(R u121 Z2980 121)⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,(R Z1521 u32 32),(R (R Z2378 u78 78) u126 126),(R Z3311 u126 126)⟩,⟨(R (R Z801 u15 15) u32 32),Z1765,(R (R Z2567 u58 58) u178 178),Z3644⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),Z2824,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4083,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1333,Z2219,(R (R Z3100 u92 92) u116 116)⟩,⟨Z532,(R u96 Z1586 96),(R u79 Z2412 79),Z3380⟩,⟨(R Z904 u20 20),(R u100 Z1848 100),(R (R Z2618 u59 59) u179 179),Z3746⟩,⟨(R u85 Z1108 85),(R u101 Z1999 101),Z2858,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3997,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),Z2020,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u79 Z331 79),Z4088,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1339,(R u100 Z2251 100),Z3105⟩,⟨(R u79 Z555 79),Z1592,(R u79 Z2417 79),Z3430⟩,⟨Z923,(R u100 Z1859 100),(R Z2641 u116 116),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),(R u100 Z2055 100),(R Z2911 u116 116)⟩,⟨⟨(R u1 Z415 1),Z4118,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1390 u92 92),(R Z2299 u173 173),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u79 Z656 79),(R u96 (R Z1657 u92 92) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3506⟩,⟨Z969,(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩,⟨⟨⟨Z87,Z4034,Z87,Z87⟩,(R u96 Z1223 96),Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u12 Z463 12),Z4136,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1488 85),(R u62 Z2341 62),Z3263⟩,⟨(R u79 Z771 79),(R u100 Z1749 100),Z2511,Z3608⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1933 101),Z2795,Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1274 121),Z2169,(R u121 Z3027 121)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4155,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1566,Z2383,Z3322⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),Z2592,Z3663⟩,⟨(R u21 Z1078 21),(R u37 Z1973 37),Z2838,(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1141 21),Z2031,Z2888⟩,⟨⟨(R u79 Z346 79),Z4093,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1353,(R u100 Z2257 100),(R u57 Z3117 57)⟩,⟨(R Z562 u76 76),(R u79 Z1598 79),(R u79 Z2424 79),Z3449⟩,⟨Z929,(R (R u100 Z1867 100) u116 116),(R Z2645 u116 116),Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1192,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4123,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3231⟩,⟨Z674,(R u37 (R u1 Z1672 1) 37),Z2472,Z3522⟩,⟨Z980,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1228 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z471 12),Z4141,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1506,(R u62 Z2345 62),Z3298⟩,⟨(R u79 Z775 79),(R u100 Z1753 100),Z2547,Z3612⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z2806,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4059,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1305,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R (R Z1577 u15 15) u32 32),Z2390,Z3328⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),Z2604,Z3670⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),Z2849,(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1154 u151 151),(R u100 Z2044 100),Z2899⟩,⟨⟨(R Z376 u136 136),Z4097,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2272 u76 76),(R u121 Z3150 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 Z1641 96),(R u79 Z2428 79),Z3489⟩,⟨Z936,(R u37 Z1873 37),Z2652,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4025 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1213 96),(R u57 Z2080 57),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1461 21),Z2325,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z690,(R u101 (R u65 Z1698 65) 101),Z2482,Z3546⟩,⟨Z988,Z1905,Z2766,Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),Z2156,(R u121 Z2974 121)⟩,⟨⟨(R u12 Z475 12),Z4145,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u62 Z1518 62),Z2351,(R u96 Z3308 96)⟩,⟨(R u12 Z790 12),Z1757,(R (R Z2562 u58 58) u178 178),Z3635⟩,⟨(R u85 Z1064 85),Z1958,Z2814,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4064,(R u100 Z177 100),(R u100 Z177 100)⟩,(R (R Z1313 u58 58) u154 154),Z2201,(R u121 Z3041 121)⟩,⟨(R u12 Z521 12),(R u96 Z1583 96),(R Z2406 u15 15),Z3359⟩,⟨Z883,Z1817,Z2613,Z3701⟩,⟨(R u85 Z1105 85),(R u101 Z1996 101),Z2854,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),(R u100 Z2049 100),(R Z2907 u116 116)⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,Z1384,(R u37 Z2284 37),(R u62 Z3178 62)⟩,⟨Z618,(R u96 (R Z1653 u92 92) 96),Z2444,Z3498⟩,⟨(R Z957 u20 20),(R u37 Z1885 37),Z2700,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4029 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,(R u85 Z1478 85),Z2333,Z3259⟩,⟨(R u79 Z757 79),Z1729,Z2486,Z3560⟩,⟨(R Z1036 u92 92),(R u37 Z1910 37),(R u62 Z2771 62),Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1256,Z2165,(R u121 Z2981 121)⟩,⟨⟨Z479,Z4150,Z479,Z479⟩,(R u96 Z1527 96),(R (R Z2379 u78 78) u126 126),Z3317⟩,⟨(R u96 (R u79 Z811 79) 96),Z1782,(R Z2588 u116 116),Z3645⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),Z2825,(R Z3952 u78 78)⟩⟩,⟨⟨⟨Z261,Z4084,Z261,Z261⟩,(R Z1335 u92 92),Z2220,(R Z3101 u92 92)⟩,⟨(R Z538 u15 15),(R u96 (R u79 Z1587 79) 96),Z2413,Z3417⟩,⟨(R Z906 u20 20),(R u100 Z1849 100),(R (R Z2619 u59 59) u179 179),Z3747⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),Z2859,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1131 21),Z2021,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u79 Z334 79),Z4089,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1340 u92 92),Z2252,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R u79 Z2418 79),Z3443⟩,⟨Z924,(R u100 Z1862 100),(R Z2642 u116 116),Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),(R u100 Z2056 100),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z421 1),Z4119,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1391 u92 92),(R u101 Z2304 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z657 79),(R u96 (R Z1658 u92 92) 96),(R (R Z2459 u64 64) u176 176),Z3517⟩,⟨Z970,(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u96 Z1225 96),Z2135,(R u121 Z2939 121)⟩,⟨⟨Z465,Z4137,Z465,Z465⟩,(R u85 Z1490 85),Z2342,Z3295⟩,⟨(R u79 Z772 79),(R u100 Z1750 100),(R u121 Z2516 121),Z3609⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1934 101),Z2798,Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1277 121),Z2170,(R u121 Z3028 121)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4156,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1571,Z2385,Z3323⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),(R Z2593 u116 116),Z3665⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),Z2839,(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),(R Z2034 u36 36),Z2889⟩,⟨⟨(R Z349 u69 69),Z4094,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1358,(R u100 Z2260 100),(R u57 Z3118 57)⟩,⟨(R u12 Z566 12),(R u79 Z1599 79),Z2425,Z3473⟩,⟨Z930,(R (R u100 Z1868 100) u116 116),Z2646,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4021 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1198,(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1452 21),(R u101 Z2317 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z683,(R u37 (R u1 Z1677 1) 37),Z2475,Z3524⟩,⟨Z982,(R u101 Z1898 101),Z2753,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1231,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z472 12),Z4142,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u62 Z1507 62),(R u62 Z2346 62),(R u96 Z3299 96)⟩,⟨(R u79 Z776 79),(R u100 Z1754 100),Z2551,Z3613⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),Z2811,(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4060,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨⟨(R u12 Z515 12),Z4162,(R u12 Z515 12),(R u12 Z515 12)⟩,(R (R Z1578 u15 15) u32 32),Z2394,Z3351⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),Z2606,Z3689⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),Z2850,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),Z2045,Z2900⟩,⟨⟨(R Z378 u136 136),Z4098,(R Z378 u136 136),(R Z378 u136 136)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,(R Z3155 u126 126)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 Z1647 96),Z2435,Z3491⟩,⟨Z953,(R u37 Z1875 37),Z2658,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4026 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,Z2086,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z447 65),Z4128,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1462 21),Z2329,Z3245⟩,⟨(R Z694 u142 142),(R u101 (R u65 Z1703 65) 101),Z2483,Z3548⟩,⟨Z1016,(R u37 Z1906 37),(R u62 Z2767 62),Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),Z2158,(R u121 Z2975 121)⟩,⟨⟨Z476,Z4147,Z476,Z476⟩,(R u62 Z1519 62),Z2356,(R u96 Z3309 96)⟩,⟨Z792,Z1758,(R (R Z2563 u58 58) u178 178),Z3639⟩,⟨(R u85 Z1065 85),(R u37 Z1959 37),Z2815,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4081,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2217,Z3052⟩,⟨(R u12 Z522 12),(R u96 Z1584 96),Z2409,Z3375⟩,⟨Z901,(R u100 Z1845 100),(R (R Z2615 u59 59) u179 179),Z3703⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2855,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),Z2051,(R Z2908 u116 116)⟩,⟨⟨Z406,Z4115,Z406,Z406⟩,Z1387,(R u37 Z2287 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z639 u5 5) u15 15),(R u96 (R Z1654 u92 92) 96),Z2450,Z3500⟩,⟨(R Z959 u20 20),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1219 96),(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u85 Z1481 85),(R u62 Z2335 62),Z3260⟩,⟨(R u79 Z761 79),Z1732,Z2487,Z3598⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1911 37),Z2776,Z3910⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1265 121),Z2166,(R u121 Z2982 121)⟩,⟨⟨Z484,Z4151,Z484,Z484⟩,(R u96 Z1537 96),(R (R Z2380 u78 78) u126 126),Z3318⟩,⟨(R u96 (R u79 Z813 79) 96),Z1785,(R Z2589 u116 116),Z3649⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),Z2829,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4085,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1336 u92 92),Z2221,(R (R Z3102 u92 92) u116 116)⟩,⟨(R u79 Z550 79),(R u96 Z1588 96),Z2414,Z3422⟩,⟨Z920,(R u100 Z1851 100),(R (R Z2620 u59 59) u179 179),Z3749⟩,⟨(R u85 Z1111 85),Z2009,Z2860,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1133 21),Z2025,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u79 Z335 79),Z4090,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1341,(R u100 Z2254 100),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),Z2420,Z3445⟩,⟨Z925,(R (R u100 Z1865 100) u116 116),(R Z2643 u116 116),Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4017 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2061,(R u57 Z2924 57)⟩,⟨⟨(R Z429 u137 137),Z4120,(R Z429 u137 137),(R Z429 u137 137)⟩,(R Z1392 u92 92),(R u101 Z2307 101),Z3211⟩,⟨(R u79 Z660 79),Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩,⟨Z971,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4037,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1226 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨Z469,Z4138,Z469,Z469⟩,Z1496,(R u62 Z2343 62),Z3296⟩,⟨(R u79 Z773 79),(R u100 Z1751 100),Z2537,Z3610⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R Z2803 u126 126),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1280 121),Z2181,(R u121 Z3029 121)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4157,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R (R Z1574 u15 15) u32 32),Z2387,Z3325⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1798 100),Z2594,Z3666⟩,⟨(R u21 Z1081 21),(R Z1983 u167 167),Z2840,(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1143 21),(R u100 Z2042 100),Z2893⟩,⟨⟨Z353,Z4095,Z353,Z353⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u100 Z2263 100),(R u121 Z3143 121)⟩,⟨(R u12 Z570 12),(R u96 Z1634 96),(R u79 Z2426 79),Z3475⟩,⟨Z932,(R (R u100 Z1869 100) u116 116),Z2648,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4023 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1203 u20 20) u32 32),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4125,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1456 21),(R u101 Z2320 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),Z2477,Z3525⟩,⟨Z983,(R u101 Z1901 101),(R u62 Z2764 62),Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2144,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z473 12),Z4143,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u62 Z1510 62),(R u62 Z2348 62),(R u96 Z3300 96)⟩,⟨Z777,Z1755,Z2553,Z3632⟩,⟨(R u85 Z1061 85),(R u101 Z1941 101),Z2812,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4061,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨(R u12 Z516 12),Z4164,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u96 Z1580 96),Z2399,Z3352⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z2607,Z3690⟩,⟨(R u85 Z1103 85),(R u101 Z1988 101),Z2851,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),Z2046,Z2901⟩,⟨⟨Z401,Z4101,Z401,Z401⟩,Z1379,(R u37 Z2278 37),(R u62 Z3166 62)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 Z1648 96),Z2437,Z3495⟩,⟨Z954,(R u37 Z1879 37),(R (R Z2670 u20 20) u36 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4027 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1216 96),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z449 65),Z4129,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1470 u157 157),Z2330,Z3246⟩,⟨(R Z697 u142 142),(R u101 (R u65 Z1704 65) 101),Z2484,Z3550⟩,⟨Z1018,(R u37 Z1907 37),(R u62 Z2768 62),Z3907⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1248 57),Z2161,(R u121 Z2976 121)⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,(R u62 Z1520 62),Z2366,(R u96 Z3310 96)⟩,⟨(R u12 Z795 12),Z1763,(R (R Z2565 u58 58) u178 178),Z3641⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),Z2823,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4082,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1331,Z2218,(R Z3099 u116 116)⟩,⟨Z528,(R u96 (R u79 Z1585 79) 96),Z2411,Z3376⟩,⟨Z903,(R u100 Z1846 100),(R (R Z2616 u59 59) u179 179),Z3742⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),Z2856,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),Z2052,Z2909⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1388 u92 92),(R u37 Z2290 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z640 u5 5) u15 15),(R u96 (R Z1655 u92 92) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3501⟩,⟨Z967,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4031 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R u12 Z460 12),Z4134,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1482 85),(R u62 Z2339 62),Z3261⟩,⟨(R u79 Z762 79),(R Z1734 u36 36),Z2488,Z3603⟩,⟨(R Z1038 u116 116),(R u37 Z1913 37),Z2791,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4052,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),Z2167,(R Z2998 u126 126)⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,(R (R Z1551 u78 78) u126 126),(R (R Z2381 u78 78) u126 126),Z3319⟩,⟨(R u96 Z823 96),(R Z1787 u36 36),(R Z2590 u116 116),Z3651⟩,⟨Z1076,(R u37 Z1971 37),Z2830,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4086,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1337 u92 92),Z2222,(R (R Z3103 u92 92) u116 116)⟩,⟨(R u79 Z551 79),(R u96 (R u79 Z1589 79) 96),(R u79 Z2415 79),Z3425⟩,⟨Z921,(R u100 Z1853 100),Z2636,Z3752⟩,⟨(R u85 Z1112 85),Z2011,Z2862,Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
