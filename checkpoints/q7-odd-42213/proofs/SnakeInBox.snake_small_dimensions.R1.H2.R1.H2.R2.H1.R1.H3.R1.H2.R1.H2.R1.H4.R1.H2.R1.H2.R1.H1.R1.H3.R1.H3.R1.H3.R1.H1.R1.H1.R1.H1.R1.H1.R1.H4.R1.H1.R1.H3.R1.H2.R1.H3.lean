import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2714383 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228341815) (lf 1108016365720617126) (lf 3252619)) (node (lf 7674638256168252850312) (lf 1794243) (lf 1007667) (lf 15033720928)) (node (lf 2214830105) (lf 121510330785989) (lf 141304358887615) (lf 131955623329876)) (node (lf 7449468967) (lf 123710025195735) (lf 3408183) (lf 7449468967))) (node (node (lf 2483101701) (lf 581699) (lf 68726792429645) (lf 10939924496)) (node (lf 46731190542357) (lf 6375989319) (lf 1728691) (lf 15302197348)) (node (lf 1351717) (lf 1108003719927611542) (lf 141303956250849) (lf 139653010145376)) (node (lf 3557187603) (lf 53332690051153) (lf 3260743) (lf 3557187603))) (node (node (lf 10134560903) (lf 125908377247941) (lf 69826438291503) (lf 10201423896)) (node (lf 47830433718291) (lf 62127843418129) (lf 17114783975) (lf 12080472116)) (node (lf 127005875314855) (lf 53332555767885) (lf 3383707) (lf 127005875314855)) (node (lf 1396149973036613654) (lf 1153045214430625952) (lf 3473751) (lf 1396149973036613654))) (node (node (lf 9731907717) (lf 127008023044231) (lf 62129856913457) (lf 15301640220)) (node (lf 10330320810210796666888) (lf 6107603027) (lf 2072701) (lf 14362001475)) (node (lf 1433763) (lf 139103053717709) (lf 3178789) (lf 1433763)) (node (lf 483379) (lf 1892455) (lf 3457381) (lf 483379)))) (node (node (node (lf 1106053) (lf 8523341871) (lf 893035) (lf 3375485)) (node (lf 12013707411) (lf 6241755205) (lf 1666398938913718322) (lf 16107462768)) (node (lf 53328528744465) (lf 1098999269653364884) (lf 9445881521099733975230) (lf 123159664394326)) (node (lf 12819226791) (lf 15101321431) (lf 3277117) (lf 12819226791))) (node (node (lf 11074084997) (lf 1728707) (lf 139104396091597) (lf 13087408144)) (node (lf 83418980840616371454885892) (lf 14966989007) (lf 16712114389) (lf 16107503728)) (node (lf 125906229469349) (lf 6376087635) (lf 3195139) (lf 16644882534)) (node (lf 12148170899) (lf 1585320401457250336) (lf 3244363) (lf 12148170899))) (node (node (lf 13355835527) (lf 56630687948871) (lf 132507192058063) (lf 138548666662936)) (node (lf 47832446984211) (lf 16174948559) (lf 16577781943) (lf 138550545711156)) (node (lf 127005875298439) (lf 53332555702301) (lf 3326223) (lf 127005875298439)) (node (lf 9076653868811560468630) (lf 8634112179769926238370) (lf 3211615) (lf 9076653868811560468630))) (node (node (lf 11342651529) (lf 14027382921) (lf 13577312605488510992432) (lf 16107044892)) (node (lf 1261025489527668744) (lf 14698586323) (lf 141304224653533) (lf 15302418532)) (node (lf 3288703013) (lf 1135030266232471756) (lf 3326247) (lf 3288703013)) (node (lf 1126004372998078618) (lf 13208364209916567371846) (lf 3457383) (lf 1126004372998078618)))) (node (node (node (lf 1204359) (lf 140200551833775) (lf 1941739) (lf 3359103)) (node (lf 14161207443) (lf 15906513101) (lf 2007251) (lf 17046986878)) (node (lf 15100813457) (lf 1761367) (lf 141304359002361) (lf 131955757547606)) (node (lf 1450033) (lf 14967070935) (lf 3440961) (lf 1450033))) (node (node (lf 7231862348606289805445) (lf 55531042021381) (lf 9298240007368015970476) (lf 10939990040)) (node (lf 117110136316053) (lf 16040845519) (lf 16980549813) (lf 100067638165556)) (node (lf 6641602578041397330052) (lf 16846151899) (lf 3293443) (lf 2031851)) (node (lf 3557187621) (lf 141302345490641) (lf 3211601) (lf 3557187621))) (node (node (lf 7305658333200028598407) (lf 14430101703) (lf 140203773452495) (lf 1376284)) (node (lf 118207768879239) (lf 16174948557) (lf 8523833435) (lf 117659958689846)) (node (lf 97318121808009) (lf 105181121531399715726917660) (lf 3293463) (lf 97318121808009)) (node (lf 16711606425) (lf 13134568226422340206660) (lf 3440993) (lf 16711606425))) (node (node (lf 1216014783430647814) (lf 13960265864) (lf 141303419347153) (lf 1376291)) (node (lf 6241361941) (lf 14698569875) (lf 1153060609606910172) (lf 2031811)) (node (lf 11879686309) (lf 53332690001999) (lf 3260715) (lf 11879686309)) (node (lf 434221) (lf 13208364209366475784230) (lf 3285391) (lf 434221)))) (node (node (node (lf 1597587) (lf 516145) (lf 1941613) (lf 3473791)) (node (lf 15944596496403) (lf 1695823) (lf 2056419) (lf 1597608)) (node (lf 417827) (lf 1540282755446259734) (lf 141304358969569) (lf 125359358771296)) (node (lf 7583703057) (lf 17114587351) (lf 3547567) (lf 7583703057))) (node (node (lf 4764803079) (lf 13758931077) (lf 62129856897071) (lf 13087473688)) (node (lf 954862087250813074) (lf 62128917192783) (lf 17114800375) (lf 117659824472116)) (node (lf 56628540203047) (lf 53332555817045) (lf 3416479) (lf 139654083887216)) (node (lf 1499191) (lf 1153045214564942032) (lf 3539285) (lf 1499191))) (node (node (lf 92918464454791) (lf 14430036103) (lf 9372026984762365821102) (lf 1597468)) (node (lf 14429642887) (lf 15101206673) (lf 16980598971) (lf 16644489270)) (node (lf 385069) (lf 139103053766869) (lf 3473689) (lf 385069)) (node (lf 16711491737) (lf 1099008066820260004) (lf 3539297) (lf 16711491737))) (node (node (lf 927837190414786694) (lf 1679555) (lf 1153054011731607728) (lf 12215148598)) (node (lf 12819030159) (lf 1531274456545771588) (lf 1720444884832075838) (lf 123159530176596)) (node (lf 3288719399) (lf 69825364418639) (lf 3326257) (lf 3288719399)) (node (lf 1024045) (lf 1108016365720846534) (lf 3482023) (lf 1024045))))) (node (node (node (node (lf 155653) (lf 8523341883) (lf 9076870067985174806694) (lf 3449251)) (node (lf 5570224147) (lf 1053962173398220994) (lf 811091) (lf 15302156388)) (node (lf 53328528777241) (lf 121510330671253) (lf 140204578824383) (lf 16644735060)) (node (lf 4228243471) (lf 15101321435) (lf 3424567) (lf 4228243471))) (node (node (lf 4630585349) (lf 680003) (lf 139104396091621) (lf 11275468816)) (node (lf 46730922074117) (lf 7449862223) (lf 9224480056518695862450) (lf 15436415078)) (node (lf 55528894275589) (lf 1108007568553853078) (lf 1157564759124345056) (lf 15772450916)) (node (lf 3959873587) (lf 53332690051105) (lf 3293511) (lf 3959873587))) (node (node (lf 11208302727) (lf 125908377182341) (lf 110620845065368920025317422) (lf 15771828248)) (node (lf 30238247673863) (lf 62128917192721) (lf 17114783959) (lf 15772057652)) (node (lf 127004935774343) (lf 68725987057749) (lf 3178761) (lf 127004935774343)) (node (lf 12282388647) (lf 1859683) (lf 3490135) (lf 12282388647))) (node (node (lf 10268778629) (lf 8486466157489704943750) (lf 62129856716849) (lf 15435874332)) (node (lf 1261025489527685140) (lf 5704933395) (lf 1711436586065690716) (lf 14362894422)) (node (lf 1532079) (lf 1008927827197329612) (lf 3227941) (lf 1532079)) (node (lf 12819325083) (lf 57731273252903) (lf 3359079) (lf 12819325083)))) (node (node (node (lf 1204357) (lf 69823216705591) (lf 909419) (lf 3391869)) (node (lf 14161191059) (lf 7315628109) (lf 2023669) (lf 2031651)) (node (lf 6509830169) (lf 1098995421161226388) (lf 9445881521099197104318) (lf 126458199326806)) (node (lf 16040452263) (lf 15101321423) (lf 3350935) (lf 16040452263))) (node (node (lf 13221568645) (lf 1859779) (lf 139104396091565) (lf 117657408552976)) (node (lf 117108257235091) (lf 16040730831) (lf 16712114357) (lf 2031784)) (node (lf 125905424130181) (lf 14967087323) (lf 3227907) (lf 138553901154406)) (node (lf 12550856883) (lf 1585320401323032608) (lf 3260747) (lf 12550856883))) (node (node (lf 11208417415) (lf 56630687883271) (lf 132507192058031) (lf 139648178307096)) (node (lf 47832446984199) (lf 14027448465) (lf 16577650871) (lf 139650057355316)) (node (lf 6715398561535624495238) (lf 68725987057693) (lf 3457297) (lf 6715398561535624495238)) (node (lf 12282405033) (lf 1876069) (lf 3318163) (lf 12282405033))) (node (node (lf 6198790635083801870468) (lf 13960265924) (lf 13577312605488510795824) (lf 2031644)) (node (lf 84122774184073) (lf 14295916691) (lf 9445872513900345131228) (lf 15436636262)) (node (lf 401453) (lf 1826911) (lf 3162411) (lf 401453)) (node (lf 483381) (lf 13208364209916567371814) (lf 3506535) (lf 483381)))) (node (node (node (lf 1335431) (lf 17114325175) (lf 1958123) (lf 3383707)) (node (lf 14161240211) (lf 14832738501) (lf 2056439) (lf 12080971828)) (node (lf 123156108083344) (lf 1540282755446358086) (lf 141304359002353) (lf 16644751446)) (node (lf 3288719377) (lf 17114587355) (lf 3473729) (lf 3288719377))) (node (node (lf 1105927) (lf 11953940561512599404548) (lf 9298226494919463764140) (lf 11275534360)) (node (lf 117110136283269) (lf 16040714383) (lf 16443547861) (lf 12080144436)) (node (lf 8412490009117514285188) (lf 14698569883) (lf 3318163) (lf 17046683755)) (node (lf 1387137825643986964) (lf 141302345490593) (lf 3375445) (lf 1387137825643986964))) (node (node (lf 1122313) (lf 15503843527) (lf 131407143362735) (lf 12080021532)) (node (lf 12282159251) (lf 14027432081) (lf 8523833403) (lf 123157516910646)) (node (lf 11342749833) (lf 105181121517887267174711324) (lf 3375385) (lf 11342749833)) (node (lf 12148088985) (lf 13134568226422340206628) (lf 3473761) (lf 12148088985))) (node (node (lf 9731956871) (lf 13960249480) (lf 132507057660081) (lf 1376419)) (node (lf 85837127537679366701088780) (lf 8043744303020015894674) (lf 1153060609204256988) (lf 16913031292)) (node (lf 15906250925) (lf 69825498701911) (lf 3309867) (lf 15906250925)) (node (lf 434205) (lf 131407143526599) (lf 3342703) (lf 434205)))) (node (node (node (lf 873787397950718084) (lf 516129) (lf 68727060930661) (lf 3506559)) (node (lf 46730922074131) (lf 5436465223) (lf 2056403) (lf 14228455508)) (node (lf 1351843) (lf 1108007568553951430) (lf 141304224751857) (lf 15772418144)) (node (lf 11216124826914795126800) (lf 17114587343) (lf 3178821) (lf 11216124826914795126800))) (node (node (lf 4764852231) (lf 15369674949) (lf 69826572574799) (lf 116558433779736)) (node (lf 954862087250813060) (lf 62127843434513) (lf 16712130791) (lf 123157382692916)) (node (lf 56628540137479) (lf 68725987057755) (lf 3449251) (lf 16913465468)) (node (lf 1396149973036711974) (lf 1013431976714698912) (lf 3359063) (lf 1396149973036711974))) (node (node (lf 9731907719) (lf 15503777927) (lf 9372022478413690945710) (lf 14227767324)) (node (lf 14429905047) (lf 16174948497) (lf 17114816731) (lf 138550679928886)) (node (lf 10994736881380318609442) (lf 123709890928845) (lf 3490073) (lf 10994736881380318609442)) (node (lf 100067639099544) (lf 1062975421309026468) (lf 3375461) (lf 100067639099544))) (node (node (lf 44533509398537) (lf 1794253) (lf 1153054011597390000) (lf 1597603)) (node (lf 999887088542466190) (lf 1531274456545771540) (lf 1720444884831944766) (lf 125358553464916)) (node (lf 4228259887) (lf 12913153249393756520526) (lf 3391797) (lf 4228259887)) (node (lf 1024029) (lf 1108016365720846502) (lf 3539313) (lf 1024029))))) (node (node (node (node (lf 155655) (lf 4228309039) (lf 62129454243941) (lf 3187075)) (node (lf 10134659219) (lf 5436448837) (lf 811059) (lf 15436374118)) (node (lf 6509830173) (lf 1098999269653364932) (lf 9445881521099734106334) (lf 138552693194836)) (node (lf 7449600047) (lf 123710025162959) (lf 3506487) (lf 7449600047))) (node (node (lf 4630814725) (lf 1614019) (lf 132507057823949) (lf 98965710602256)) (node (lf 46732801155093) (lf 6375989263) (lf 16980582645) (lf 1376363)) (node (lf 10773348923200854310916) (lf 9076798001593970114710) (lf 3162371) (lf 16644866148)) (node (lf 3691405331) (lf 1585320401457348640) (lf 3162443) (lf 3691405331))) (node (node (lf 13355786375) (lf 8412670172895966150788) (lf 110621361574202983892762670) (lf 131951596797976)) (node (lf 47830433718279) (lf 12396644407632502292496) (lf 17114783927) (lf 131953475846196)) (node (lf 127005875364007) (lf 53332555767837) (lf 3293449) (lf 127005875364007)) (node (lf 12819292327) (lf 6913040483) (lf 3539287) (lf 12819292327))) (node (node (lf 11342520453) (lf 14027382981) (lf 62129454063665) (lf 876572)) (node (lf 1261021641035644936) (lf 6107619411) (lf 141304224768237) (lf 15033172035)) (node (lf 1925307) (lf 1135030266232520916) (lf 3211559) (lf 1925307)) (node (lf 12550824091) (lf 56631493189671) (lf 3408231) (lf 12550824091)))) (node (node (node (lf 1335429) (lf 140200551866551) (lf 876643) (lf 3416479)) (node (lf 10403111059) (lf 14027432133) (lf 2056437) (lf 2031779)) (node (lf 6509830161) (lf 9003002017000365523092) (lf 9445881518900173848766) (lf 14362173526)) (node (lf 16040583343) (lf 17114603743) (lf 3375425) (lf 16040583343))) (node (node (lf 11074183301) (lf 1613893) (lf 139104127590605) (lf 16644177936)) (node (lf 117110136283283) (lf 14966972615) (lf 16980549861) (lf 16912810108)) (node (lf 125906229502117) (lf 16846135515) (lf 3252619) (lf 16108052592)) (node (lf 6863008549520194945170) (lf 141302345490653) (lf 3293515) (lf 6863008549520194945170))) (node (node (lf 13355901063) (lf 12027664488512300269574) (lf 140203907735759) (lf 286748)) (node (lf 10256777044238822162438) (lf 132506252353743) (lf 140754200477940) (lf 13087719478)) (node (lf 11342766245) (lf 51132995575837) (lf 3277077) (lf 11342766245)) (node (lf 16711606453) (lf 57731139018789) (lf 3375457) (lf 16711606453))) (node (node (lf 1155085) (lf 114362498449544) (lf 13577312604388730732592) (lf 16912449564)) (node (lf 10805780629) (lf 14698602707) (lf 1153060609606975724) (lf 16107724912)) (node (lf 368677) (lf 53332690034775) (lf 3195179) (lf 368677)) (node (lf 483357) (lf 13208337187768711561254) (lf 3539303) (lf 483357)))) (node (node (node (lf 1597575) (lf 17114325167) (lf 1925347) (lf 3408255)) (node (lf 7748434236364146507923) (lf 15906480325) (lf 2023651) (lf 12215189558)) (node (lf 303139) (lf 1540282755446358038) (lf 141304359002337) (lf 138552827412566)) (node (lf 7583703087) (lf 140202699579599) (lf 3506497) (lf 7583703087))) (node (node (lf 1543577607) (lf 14295867589) (lf 1957999) (lf 98966247473176)) (node (lf 810731505810817156) (lf 8781650092566125265038) (lf 16443547829) (lf 13087703092)) (node (lf 1368103) (lf 9224371956933029675162) (lf 3326211) (lf 16644964464)) (node (lf 12148056213) (lf 141302345474209) (lf 3391829) (lf 12148056213))) (node (node (lf 13745036271621) (lf 13893165191) (lf 9372026984762366017742) (lf 12214255644)) (node (lf 14429642899) (lf 132506252353741) (lf 17114833147) (lf 12214689846)) (node (lf 11879653513) (lf 123709890978005) (lf 3408153) (lf 11879653513)) (node (lf 16711590057) (lf 13134550210374361710628) (lf 3490145) (lf 16711590057))) (node (node (lf 13892722831) (lf 12175328519692063703106) (lf 1153054011731837136) (lf 12080021539)) (node (lf 10805797015) (lf 1744981) (lf 2089087) (lf 17047249022)) (node (lf 15906218149) (lf 69825498701903) (lf 3326251) (lf 15906218149)) (node (lf 1024053) (lf 127008828350631) (lf 3375473) (lf 1024053)))) (node (node (node (lf 1089541) (lf 175926021586976) (lf 62129722662989) (lf 3539327)) (node (lf 15944596496389) (lf 6376005711) (lf 1859795) (lf 14362673238)) (node (lf 1368227) (lf 999917328870719638) (lf 141304224751841) (lf 16644833376)) (node (lf 1466419) (lf 9371954918371161194702) (lf 3260741) (lf 1466419))) (node (node (lf 4765048839) (lf 14295801989) (lf 69826572574767) (lf 117657945423896)) (node (lf 1237015) (lf 62128917192781) (lf 16712130775) (lf 125356405981236)) (node (lf 10846928735012479320070) (lf 53332555816989) (lf 3514795) (lf 17047683198)) (node (lf 1396149973036711958) (lf 1153045214564941984) (lf 3408215) (lf 1396149973036711958))) (node (node (lf 10268778631) (lf 127008023109831) (lf 1974385) (lf 14362001436)) (node (lf 7896026202252887867526) (lf 1728595) (lf 17114816699) (lf 139650191573046)) (node (lf 1433773) (lf 139103322218709) (lf 3522841) (lf 1433773)) (node (lf 136351657132184) (lf 1099004218327990436) (lf 3391845) (lf 136351657132184))) (node (node (lf 82209907429036952849072136) (lf 1695939) (lf 1007715) (lf 14228414548)) (node (lf 999903581619536014) (lf 1531270608053633044) (lf 1720444884026638398) (lf 126458065109076)) (node (lf 7449485359) (lf 12913288357932669026382) (lf 3522869) (lf 7449485359)) (node (lf 11658900732827557789724) (lf 1071983720075411622) (lf 3359091) (lf 11658900732827557789724))))) (node (node (node (node (lf 9518817198302440767492) (lf 8523341879) (lf 197919610052710) (lf 3219847)) (node (lf 10403094675) (lf 6241787981) (lf 679987) (lf 1925283)) (node (lf 2214797329) (lf 990909030104334484) (lf 9445881521099734106302) (lf 139652204838996)) (node (lf 16040468655) (lf 140202833862871) (lf 3522871) (lf 16040468655))) (node (node (lf 10000343173) (lf 1630403) (lf 132507057823917) (lf 100065222246416)) (node (lf 46732801187861) (lf 14027448519) (lf 16712114405) (lf 1925288)) (node (lf 125905692598437) (lf 6376104027) (lf 3187075) (lf 139653278580836)) (node (lf 12282405043) (lf 12986944728738600452128) (lf 3195211) (lf 12282405043))) (node (node (lf 11208351879) (lf 1630279) (lf 140203907735783) (lf 16644243480)) (node (lf 47832447000599) (lf 15101206735) (lf 16577781975) (lf 16644472884)) (node (lf 127005338427527) (lf 68725987057741) (lf 3326217) (lf 127005338427527)) (node (lf 12282290327) (lf 15504023779) (lf 3277149) (lf 12282290327))) (node (node (lf 11342585993) (lf 13356277897) (lf 13577312605488510992464) (lf 1925148)) (node (lf 1261025489527685128) (lf 14430150867) (lf 141304224768221) (lf 15033983072)) (node (lf 1053944579064430754) (lf 1135030266232520908) (lf 3227943) (lf 1053944579064430754)) (node (lf 16845856923) (lf 61029808136231) (lf 3424615) (lf 16845856923)))) (node (node (node (lf 1597573) (lf 17114325179) (lf 1007723) (lf 3441021)) (node (lf 12013723795) (lf 14832771277) (lf 2007267) (lf 16912769148)) (node (lf 15100813465) (lf 1098999269653250196) (lf 9408965512754617893054) (lf 15772336214)) (node (lf 16040452239) (lf 140202699612375) (lf 3408193) (lf 16040452239))) (node (node (lf 13221666949) (lf 55531042086981) (lf 139104127590573) (lf 10200776728)) (node (lf 117108257235077) (lf 16040714439) (lf 16980549845) (lf 17047027838)) (node (lf 125906229436549) (lf 14832853147) (lf 3260675) (lf 2031723)) (node (lf 1482805) (lf 123710025212065) (lf 3342667) (lf 1482805))) (node (node (lf 13356032135) (lf 12027736546106338197510) (lf 140203907735727) (lf 1335324)) (node (lf 14429659287) (lf 15101206733) (lf 8523849851) (lf 116560447045686)) (node (lf 11342766217) (lf 68725718556701) (lf 3277079) (lf 11342766217)) (node (lf 16711606441) (lf 59930162274341) (lf 3408225) (lf 16711606441))) (node (node (lf 42333143965709) (lf 13289160840) (lf 141303419363537) (lf 17046683676)) (node (lf 1269787) (lf 14430134419) (lf 1153060609606975708) (lf 2031683)) (node (lf 892973) (lf 69825498701915) (lf 3244331) (lf 892973)) (node (lf 1024059) (lf 13208364209916567142438) (lf 3211625) (lf 1024059)))) (node (node (node (lf 1335443) (lf 1144019321196298414) (lf 2056427) (lf 3441023)) (node (lf 1220629) (lf 15906611405) (lf 2023635) (lf 1376323)) (node (lf 319523) (lf 1540278906820018198) (lf 141304358969585) (lf 139652339056726)) (node (lf 7583703085) (lf 14967038159) (lf 3522881) (lf 7583703085))) (node (node (lf 2617319431) (lf 15369609413) (lf 69826572574823) (lf 100065759117336)) (node (lf 954846693886673028) (lf 1712209) (lf 16443416757) (lf 116560312827956)) (node (lf 30239724199943) (lf 1810525) (lf 3350935) (lf 138554572243056)) (node (lf 1098977826827436180) (lf 141302345375905) (lf 3473749) (lf 1098977826827436180))) (node (node (lf 1188959098322862084) (lf 15503909063) (lf 8855513644349823500462) (lf 548892)) (node (lf 118209782145171) (lf 16175079633) (lf 16980599003) (lf 131953610063926)) (node (lf 792726454291169416) (lf 139103322218715) (lf 3424537) (lf 792726454291169416)) (node (lf 16711590041) (lf 1099008066820260036) (lf 3514795) (lf 16711590041))) (node (node (lf 113811198713999) (lf 1695949) (lf 1085498367919390896) (lf 12080930868)) (node (lf 12819112087) (lf 51132995510293) (lf 1720444884832075870) (lf 117661971955796)) (node (lf 1433647) (lf 69825364451415) (lf 3178801) (lf 1433647)) (node (lf 368669) (lf 131407143297191) (lf 3457393) (lf 368669)))) (node (node (node (lf 1409359877) (lf 565315) (lf 62129722662957) (lf 9663905808)) (node (lf 29139004497941) (lf 7449747535) (lf 1859763) (lf 15033761888)) (node (lf 1859747) (lf 1108007568553951382) (lf 141304224686305) (lf 138553498501216)) (node (lf 3691421747) (lf 1843297) (lf 3227975) (lf 3691421747))) (node (node (lf 9597689991) (lf 15369543813) (lf 69826438291535) (lf 123155503644696)) (node (lf 30238247673875) (lf 53331750395921) (lf 16712130743) (lf 126455917625396)) (node (lf 10847144907794593103878) (lf 51133398294557) (lf 3547567) (lf 139654889193596)) (node (lf 1396146124410372118) (lf 1153045214564843680) (lf 3424599) (lf 1396146124410372118))) (node (node (lf 11342520455) (lf 127007486173319) (lf 62129856946225) (lf 15033171996)) (node (lf 1253401) (lf 5839167571) (lf 16846119099) (lf 14228676692)) (node (lf 1532077) (lf 139103322218701) (lf 3391773) (lf 1532077)) (node (lf 516155) (lf 1099008066820014244) (lf 3424613) (lf 516155))) (node (node (lf 82209907429036952849055752) (lf 1794255) (lf 1007699) (lf 14362632278)) (node (lf 1318945) (lf 1531274456545656852) (lf 141304358887647) (lf 15772319828)) (node (lf 4228243495) (lf 12913288357382577635406) (lf 3359031) (lf 4228243495)) (node (lf 1564735) (lf 1108012517094375590) (lf 3539315) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0612483710625 0x17423a1c1f30cd5 0x13ea2e8c5570c06 0xb7c18a4745899e) (w 0x1d2623f84fa8e8f 0x13c22eec60d0bb9 0xc6a278c4f3091a 0x16ea279c4c3072a)) (q (w 0x184c2bf474b8c26 0x6f43a7c5530e9b 0x1d46052819f01c6 0xf7a305c60d0c15) (w 0x4921edc3db091e 0x1c29285270ac2 0x1e60c7807887bf 0x13e20c7c0c701c5))) (q (q (w 0x126c2824561886e 0x1d2c2a94753892e 0x13ec24081bc8eab 0x14f430b85850eaf) (w 0x1d662df85c30a76 0x1d6e1c583830505 0xc1a3aec4870629 0x13aa183c30f0922)) (q (w 0xc7a187c4af09aa 0x184c308475f8986 0xc7424b83228ec3 0x1d8e1c28251063b) (w 0x2cc3b2c23d0615 0x16ec30985b28ecf 0x15042fe84888ed3 0x1dae306858e8bfb)))) (q (q (q (w 0x13ba3b6c6070b4d 0x184c2e6476f89aa 0xea43b9c6110ee3 0x1dde25284cc8eeb) (w 0x1aaa3bcc4a90999 0x13323bdc1d303ae 0x17541d4477d8a22 0x17023bfc5950a7a)) (q (w 0x16d23c0c5e90bf2 0x1e162e787838c1a 0xeaa3b8c7710b75 0x157e2af85390b9e) (w 0x17342a0861109f9 0x1e262eb85d48f0f 0x95c190478b8b2a 0x1e3e23f84f68f1b))) (q (q (w 0xc123c8c2a904e1 0x7643634793846a 0x8723cac77b0d26 0x13b23cbc53d0b2a) (w 0x1e5c2ea479989aa 0x96419145d58756 0xc72191c4c30732 0x81c27d479784b2)) (q (w 0x8723cec4cf0f37 0x18442a0879f8b1a 0x1e8e3a6858c8f43 0x6ca3d2c235060d) (w 0x157c07947a7833e 0x157e30985f481e7 0x1ea625584a50d91 0x1542278c42309e1))))) (q (q (q (q (w 0x1e8c10e45338a66 0x129425787028aa3 0x12c425786b68f57 0x15cc2e585ac8f5b) (w 0x1b1a3d7c15b04ea 0x6a3d8c4b1094a 0x96400d47b3815a 0x56c29b85748f6b)) (q (w 0x1ede3a483128aeb 0x9c23dcc43709f9 0x15ea3ddc26f051a 0x1bc400d457b8c1a) (w 0x17e42db460d8d1a 0x1bc61ea82fd0bc2 0x59a3dec2590641 0x1e8427e420d841a))) (q (q (w 0x1ed611387b48f43 0x13ba3dfc4a10641 0xe2418e47c18766 0x178e30985e28f87) (w 0x13ea3e2c1d90d5d 0x135c19a47c789a2 0x1f2e1af83b88f93 0x18422b9c57302b5)) (q (w 0x1f3627c855f8abe 0x11d23e7c2af08b5 0xa4c14147d1852a 0xefc1e082ad0656) (w 0x1f563a483148fa7 0x1eca307c6030c1d 0x7cc35c47b38166 0x9cc01481b68faf)))) (q (q (q (w 0x6c11a8307051e 0x128417482eb0506 0x1f6e19684a28fb3 0x8d400d82830352) (w 0x1f641858309047a 0x4743eb87b38f66 0x197425d84a90e1e 0x1f660a0869c8faf)) (q (w 0x73431b47dd8da2 0x75c35847df8c6a 0x6ea3efc7df03a2 0x50434d47e1840e) (w 0x128c27383088fc7 0x1f9e11d83dc8fcb 0x18ca3f4c1f30c5d 0x4743d947eb839e))) (q (q (w 0x1fa431a47b38952 0x89c12987b30fdb 0x190c1fa804f0976 0x185c2e187b68fdf) (w 0x160c2c2853b0a7a 0x14ee10383730376 0xc4c30b86030b7d 0x14ec24084870f36)) (q (w 0x1354282453b86e6 0x185c30185828b7f 0x1ede27d81bb0b07 0x10c23f8c6010a55) (w 0x1fce1eb83dd02ea 0x9d400387f10b51 0x18dc0a086328fe3 0x1fde1b983128feb)))))) (q (q (q (q (q (w 0x8723fcc42d07ad 0x67c0dd47fb840e 0x1ffe3b984fa8ffb 0x3f407d81e3042d) (w 0x85e29b853483c7 0x18ba04ac1a90129 0x6ac251453583f6 0xbe411683d68a6f)) (q (w 0x200e2eb85c29003 0x14d432448058b0a 0x1fd4123853a8a6b 0x4d429a85110c96) (w 0x18f229ac2570c7a 0x81c3fe464984ae 0xd1405382fa8feb 0x15042d9862f100f))) (q (q (w 0x91c1b983130b76 0x20263f7863b05be 0x91c404853b0fbd 0x19263258649026a) (w 0x1f7e24683990a09 0xb7c31e8809899a 0x203625d84cc9017 0x16143fe480f8a6a)) (q (w 0x7fc18985c30a7a 0x20443ef863c9023 0x4d412381410c6e 0x18d43f7863b1016) (w 0x1414283836b0956 0x192425d880f091a 0x14d631983f70a6a 0xe92324c5850381)))) (q (q (q (w 0xb7c18947df8f0a 0x1fbe24684cc8627 0x203e0e2880b8a0e 0x204623c817308e9) (w 0x1a6a409c7710749 0x2044219481583aa 0x13740b3481188ea 0x201640281be89bb)) (q (w 0x205e063819f0632 0x194a2aec53f0ab9 0xadc1d548198142 0x14b429580069037) (w 0x14b625383d68a57 0x1a7240ec2570d39 0x25c17f481f8a76 0x161e29f85869043))) (q (q (w 0x15f23d3c0a50f4d 0x1064271453f8a7e 0x15be2b7815a8afb 0x208e35781410db9) (w 0x17da2d4c5a904e9 0x145c39b45f78bf2 0x146c39c47378a22 0x133239bc7370e7e)) (q (w 0x2940d94739894e 0x81c2a887e0904b 0x206605288188aa3 0x18443f084810f35) (w 0x8723cdc5410afe 0x10bc1ec48278b22 0x13ee24084fa9053 0x1a415c7830aa9))))) (q (q (q (q (w 0x1ab2292c5270a4a 0x16d417d482d8282 0x40c336482f8a72 0x38c050866c9063) (w 0x16ec2a085531062 0x91c36d80c7062e 0x1c5429a882d05be 0x1d5418b482d84ae)) (q (w 0x20c616f80c7031e 0xc5a419c3450749 0x31c0cf8805900a 0x10240b787ae906b) (w 0x12040d1820509c6 0xdc41b682850232 0xeac0df81c1043e 0x18242c282f9074a))) (q (q (w 0x150429e85b30b9a 0x31c18b85bb0b86 0x46608582df0686 0x4640d1c1fb0ca9) (w 0x137208cc247026a 0x7343494417882e 0x38a08cc1190282 0x46226ec2fb1056)) (q (w 0x75435c411983ea 0x95c416811903ea 0x20b408c869d0a6a 0x15a08cc53504ae) (w 0x1aba293c5270a86 0x180c2ab453d8282 0x170e07185910aaf 0x19ba304c1410ca1)))) (q (q (q (w 0x1824416c6550a76 0x4642888135048e 0xdcc40987f68c13 0x28441888231027) (w 0x91c16f8609068a 0x14d408c85110216 0x1f6612b87d90c13 0x173c10e84630755)) (q (w 0x13e42da85390b1e 0x81c3f0848105f6 0x42c09a87d90da2 0x182438885110e2e) (w 0xd1408c851b04ae 0x18442bf85350142 0x121c3f087dc8a73 0x144438b81350a72))) (q (q (w 0x15fc08c82570c12 0x9d429385a48a73 0xdd41b782bd0586 0xe941d580350046) (w 0x173407180e905fe 0x14e42a085530b66 0x14d408583450142 0x144438b870d0dc2)) (q (w 0x146c12b86090e22 0x95c304865d0232 0x14e626a85068a4f 0x46425285270999) (w 0xb7c3fb41198976 0x16963b585b48a4f 0x20322dac1ff0381 0x95c37b4609894a))))))) (q (q (q (q (q (q (w 0x4d412386cf0a76 0x46430485110e0e 0xa0a308c1190fc6 0xd640b2c1ad02ca) (w 0x1f941848293011e 0x59425141ad8616 0xc14273836106b2 0x6b4042801b005e)) (q (w 0x89c12e82e7063e 0xfd4027811d0976 0x94c3eb4165894a 0xfd4027822702ca) (w 0x20720b2c37306d6 0x5961b981650282 0xa0a0d6c75501cd 0x128c26b84e70f26))) (q (q (w 0x1b8615b827289cf 0xc1c2e680270752 0x16ec19b82350a82 0x1fdc40982830036) (w 0x139c16e82e905d6 0x91c11386a70216 0x70c12b82530d3a 0x13c08e84bb0282)) (q (w 0x18440b284a507ea 0xea20b2c5350c12 0x7cc35841c388c6 0x1f5c123882d0a76) (w 0x4d4113825704a6 0x184428883f5009e 0x19ba0b2c60902ca 0x14d636584e783e6)))) (q (q (q (w 0x59630481650a22 0x1aba29dc2530f65 0x89c29d454183aa 0x1a9c1fa804f0976) (w 0x18440b283f583aa 0x14ee2e683a482cb 0xc5a308c24307b9 0xfd440a4755890e)) (q (w 0x7d436d41198232 0x1dae0f9866c87eb 0x1f5e0b287b383ea 0x1dc618c87710751) (w 0x194a3ecc1cf0d25 0x1f5c36487dd83f6 0xeaa08cc11902ca 0x1e5408c41658f16))) (q (q (w 0x1f5e0e881188f17 0x1abc123881f0d29 0x12ec26681d90a22 0x4d408c87d704ae) (w 0x4640ec86ac8fc7 0x201c33641198fc6 0x16ec309c6130b66 0xc4a336c5270b77)) (q (w 0xc4e16f82470b76 0x7fc0dd86130afd 0x15fe36d819f026a 0x15fc287836b0625) (w 0x1cfa189c71505be 0x1c5416f83130cda 0x1294254870504ae 0x1e2c3eb8119091a))))) (q (q (q (q (w 0x4661fb82470976 0xc7a189c41b09c5 0x794251457f85ce 0x1db42e441e583ce) (w 0xdfe1bf81e784ea 0x16ee0ec81d10295 0x1a5208cc1f50231 0x4643c5461383b2)) (q (w 0x202c0c485ba8233 0x16ee027811d0f8a 0x4740a581891015 0x1e8c0e04189809e) (w 0xe34282466d843a 0x1c161fb84bb0fde 0x1b4c38488170d75 0x14141b587050c7e))) (q (q (w 0x75412381350fde 0x12ec1fb81190312 0x203c1fb84bb1012 0x1b2a0c4c3f70976) (w 0x1c1c25582df106a 0x95c38b8779099a 0x192c36e82470976 0xfdc2dd8189026a)) (q (w 0x16ec0c4853d0976 0xeea0c4c3f70976 0x7d439f43f78712 0x62408c87210a3a) (w 0x14f42a086ca8a7b 0x150604f865e8a7b 0x46428881f50e3d 0x16ee0c4853d0a32)))) (q (q (q (w 0x1a7c2dd81d50d75 0x62429e85190232 0x14f63e684688313 0xbea2ddc43709ed) (w 0x180c30b4705869e 0x12ec1e383fe8c07 0x177e30785de8c2f 0x183e17683810635)) (q (w 0x35c38ac2ef0641 0x1da417d40d78996 0xe34284471f8e8e 0x1da615784588e7f) (w 0x10fe21f84410f5d 0xfea3b6c48307d9 0x11f41f4478b878e 0xd7c16783c08f47))) (q (q (w 0x179e30185e68f8b 0x180e35a86c30eb5 0x17822f4c5f90bd1 0x1db418b45e18bf2) (w 0x1db621184ec8eb7 0xc2a3e6c04507fd 0xb5c23c40b18162 0x85e10b80068faf)) (q (w 0xc723f1c3810639 0x131c1ff47e5870e 0x836108820c9013 0xfaa108c2d708f5) (w 0x96c138480b878a 0x165e2cc8596901f 0x2da2ccc2d704e1 0xf5a05bc0110012)))))) (q (q (q (q (q (w 0xfe2409c425046e 0xb7c38f4815878e 0x205e0d186da8e3f 0x1cae39581fb0cc5) (w 0x105c0b3820f0a11 0x142c249850c903b 0x1e615980788a17 0x115222dc41308b5)) (q (w 0x89c13144558826 0x115e209845684c7 0xbca1e4c22b0791 0x89412242f38452) (w 0x52e08e814a848b 0x10c222cc41308b1 0x104421944318822 0x4ce08d81328823))) (q (q (w 0x1f3a098c11b0261 0x12f43bc44338826 0x104e20987688a1b 0x4fa09ec1170279) (w 0x87c1194117822e 0x8ce110824c827f 0x1112126c221049d 0x102c221424f8816)) (q (w 0x49608a81248887 0x1f9a191c0d90645 0x12b441444458966 0x184625986108ed3) (w 0x1f4a058c4b70161 0x102c21f47cf844a 0x45608a83de887f 0x1a1efc531000d)))) (q (q (q (w 0x14bc00345298a52 0x14be2b5815a800f 0x56a298c56d02b5 0x169c13a415b8ae2) (w 0x15b62d582748ad7 0x9d22b8c5ad04e9 0x17fc24442758b5e 0x152e2fc854a8913)) (q (w 0x14ba2adc5d70ab5 0x181c294452f8c0a 0x14c630385308a53 0x158a2b5c6070ad5) (w 0x18042b345638c02 0x167e300859e8acf 0x16822cec5f10b39 0x17c400345a18be2))) (q (q (w 0x56e2f8815a800f 0x15122b6c5f10ad9 0x172c2d145458b96 0xf7e2e583de8b47) (w 0x15222b8c5cb0ae1 0x162c2b445498b16 0x151e2c585468ad3 0x6a2bcc58b0af1)) (q (w 0x8a400d427d84fa 0x896112801a8453 0x6a113c2270035 0x9e400d422b8456) (w 0xa06140801a84f3 0x6a2c5c6990035 0x1b7c00d45a78dd2 0x16b6379801a8b57))))) (q (q (q (q (w 0x6a2d7c6f50035 0x1b8c00d45cb8dda 0x17c6366801a8baf 0x6a2fcc6eb0035) (w 0x1b9c00d45ff8c72 0x181635a801a8c03 0x6a303c6290035 0x64141401b8cb2)) (q (w 0x18a633d82828033 0xa0a007c00f0505 0x1a1c3144015802a 0xf2608f83c88507) (w 0x162a115c11f0455 0x1a0c2d3458b8ce6 0x16ae33e85aa8b4f 0x16ba2d6c68f0b59))) (q (q (w 0x1a242e545af8d22 0x175e33f85d68b97 0x17e22f8c6790be1 0x18c42ff45f98d0a) (w 0x180634086008bff 0x181a302c6770c09 0x193c00d46078c42 0xbac11e82288037)) (q (w 0x12bc1ae8309060e 0x18a611d82728c43 0x64306463985ae 0x1966398800f002a) (w 0x50433dc4c907fd 0x19fe2c381bc8cfb 0x126c27746818c3a 0x1a0e1ae84af0612)))) (q (q (q (w 0x1a1636284370d7d 0xee2343c1f50fb9 0x12bc3b742cd859a 0x8b41e8468986ba) (w 0x1a463ac87468d1f 0xb8e17182e10fe1 0x142234cc82b05fd 0x2fc29546b589aa)) (q (w 0x1b7e1b787c68d9b 0x1b8e15c82bd04e9 0x153a373c41d08cd 0xe922a7c0cd000e) (w 0xdbc36f86e98ee6 0x6940de46df8672 0xe92376c0bf0dd7 0x1bd619c86f386de))) (q (q (w 0xbea3b9c4c30d69 0x17343c187610e92 0x6f23e3c3a50b9e 0x56c2c447d3890e) (w 0x1c2a6415b83fa 0x7f619e86f2800f 0x13ba2a6c3990635 0x9442794589852e)) (q (w 0x1f761b087928de7 0xc6c04380b30f69 0xd641c783350612 0x12c437987dd0cb2) (w 0x130c26a82e70d1a 0xe5c1c886588de7 0xf7a3f3c31f0f6b 0x10dc1f447f18132)))))))) (q (q (q (q (q (q (q (w 0x12040dd481f878a 0x20a615e83aa9047 0x198a366c0c30d99 0x3643cb482d84ae) (w 0x1d5e3b087568f2f 0x20d62ec85cd0b0e 0x1ef21a1c3430755 0xe5c18e47bd81b2)) (q (w 0x1d9e25b8766906f 0x20e606a80d90c19 0x20ee0bd817d09f1 0x20f6111821f05f1) (w 0x5ec0bc88231075 0x131c12b831a82f7 0x20fe28985be9047 0x2a22bcc57904e9))) (q (q (w 0x5e44054007800e 0x8bc17140a982fa 0x5e641e82fb05fe 0x202e15082a307d1) (w 0x84c26183990a11 0x95c404483d89aa 0x21061e283d09013 0x171c04d809906a5)) (q (w 0x210e2d4856d0a56 0xf42422c2e70611 0x95c1fc428b8516 0x212620c84ea908f) (w 0x20e04d808305f5 0x3c00c80150b4d 0x212e173878c8b4f 0x2136123836b0639)))) (q (q (q (w 0x1e62269c4d309f1 0x1dba427c4b10856 0x89a428c4b10a26 0x17cc22148538032) (w 0x2156289884e8887 0x6400780150bad 0x1ed418e470f8e1e 0x1d343ab48579072)) (q (w 0x138c2ef83d08eaf 0x208a210c421050a 0xb4432c44e385ce 0x9fc1b345df8592) (w 0x1ba637487449047 0x20723a2c29d0749 0x213c3b985bf031a 0x21662c385ec909f))) (q (q (w 0x216e1ba836f0ae1 0x1d3e073874f0381 0x1f1e1a280a10f8d 0x1e6242ec61d09f9) (w 0xafc1d5485f8a22 0xffa431c34110c3 0x214a432c325093a 0x172a429c25104b2)) (q (w 0x219e3968019002a 0x1d9a434c0ad044d 0x8e4139486b85ce 0xc6a437c2d310db) (w 0x9c2438c251072e 0x17641d5405b80b6 0x1d5e103875690e7 0xffc1fc818b0295))))) (q (q (q (q (w 0x209e2ab882690eb 0xf22437c06110dd 0xac13543c9882a 0x914135441584e2) (w 0x81c3ab879e90ef 0x21e63a681c08f3f 0xbea43dc0ad0615 0x21f61d287858f0a)) (q (w 0x16fc22bc18d08ad 0x162442f47738ee6 0x21fe020826c90bf 0x18411c82d304d9) (w 0xb4e17782288473 0xc3e2148361061d 0x220625c85170999 0xea2054c0a90439))) (q (q (w 0xf4119480b9016 0x1d163a283aa8467 0x6ee10281390375 0x202c14f829b07d1) (w 0x220e1c7831a9017 0x221611880a305fd 0x13d41fc818907f5 0x9ec1b241898972)) (q (w 0x8ec099427b86d2 0xd9608288328267 0xda61c582c7077d 0xc2a419c2ad04c5) (w 0x133c29e48878952 0x95c06b453d8836 0x14e6262853881af 0x13aa3e0c3af0f81)))) (q (q (q (w 0x108c27548898a3e 0x17042fb84669117 0x1f3602187cc8b83 0x22362e6874b0629) (w 0xc521a5c34b0d59 0x22341d2488f88fe 0x22463a58746911b 0x1e5a449c05d0451)) (q (w 0x8f4099489586d6 0x14942cd813e8267 0xfe408c83fa8b37 0x225e1e3852c8233) (w 0xc1a44cc2e70641 0x20431141338266 0x1ffe3ff83a49137 0x227625d83c70231))) (q (q (w 0xd8a3c0c78107d9 0x157c233436384ee 0x157e173830488cf 0xc1244fc4b90d69) (w 0x22442a948a18476 0x228e172888c9123 0xbea452c33b06da 0xc5a194c3270652)) (q (w 0x7cc32b4317818e 0xc140178308914f 0x1a5a455c4a91153 0x229e45386b303aa) (w 0xd1434cc69901c5 0x38a456c0a10206 0x28441848af8216 0x2841a282fe9163)))))) (q (q (q (q (q (w 0xdcc10387589167 0xd961b98364916b 0xee2227c44f0a15 0x4441dd48b785ae) (w 0x229e45386ee9173 0x114445dc25307f1 0x131c42348bd8982 0x230611d830a917f)) (q (w 0x1e32461c1750261 0x95c137478d898e 0x11341cd850a918b 0x21de20a88768a17) (w 0x111233fc67f0b89 0x8ec1ed48c7878e 0xc7c15683209193 0x233625e831e9197))) (q (q (w 0x13323bec4b90ef9 0x234625288cf8a3a 0xc7a44fc511113d 0xb9c469c31b009a) (w 0xbb400a48d5897a 0x1eec190831d0552 0x10c02584bd04e2 0x12f429084cc91af)) (q (w 0x236e21183d891b3 0xee246ec04b0641 0x115c28448df8716 0x12cc46044578a0a) (w 0x1f7625787dc9183 0xe5c3cb48e185ce 0x239612d826e91c7 0x1e5a445c4ad1115)))) (q (q (q (w 0xbac46048e78712 0x23ae1e383dc91d3 0x1db2476c3810f91 0x81c0de476d895a) (w 0x31c478c19f11df 0x21762c3885c91e7 0x12f443a88d707fd 0x1dd427e48d784ae)) (q (w 0x213e289884e91eb 0xb2447bc23b04d5 0x8ec2af48f984a2 0x23f6176831e91f7) (w 0xf5a47fc49d07ad 0x124424e83dd1186 0x240616b82729187 0x13c2474c0ab11d1))) (q (q (w 0xcdc42449038a3e 0xa5412243d187a2 0x6fa424c26b082a 0x642d549058eba) (w 0x16ae37f8015001e 0xc7418f826105a5 0x61c22c42d3898e 0xabc02282628dff)) (q (w 0x212a483c26b04e6 0x132429b484b898e 0x5400c85fe8a6f 0x2522ffc643001e) (w 0x23b2321c2eb015a 0x52476c35705da 0x14e2484c2c7059e 0x1d740de4539841a))))) (q (q (q (q (w 0x242e3a5874d018e 0x1cb6396800f10cd 0x23ea433c5870b71 0xbb444148fb8966) (w 0xd6c3c948838986 0xa6e14d824c8f27 0x1e2a338c1d50ce1 0x1e3c18a478b828a)) (q (w 0x243617388c08f1f 0x1a2a423c3c7108d 0xa4413946718ce2 0x243e14883d68d17) (w 0x20a2488c4470311 0x124c27748298682 0xd7448ac7791227 0x7cc32649178a3a))) (q (q (w 0x1e2e264878a8c9b 0x1936338864d0ce9 0x19c621482d508f5 0x211233ac5e70b75) (w 0xb9c46649198952 0x46625d8118919b 0x207a450c4b31141 0x135442f481f880a)) (q (w 0x1a2628a868890bf 0x1dca210c2870841 0x9dc41147738986 0x1f1e08187c69047) (w 0x2e605c800b0175 0x2ee1fe84950801 0x213a1fec51110bd 0x19c31644018986)))) (q (q (q (w 0x17c306484f8d56 0x21438a485f8d56 0xce41a082748e2b 0x193404e87f09237) (w 0x48e09181b28fe3 0x16fa2cdc64d0b35 0x1d2c48245bf8a2a 0x224407149058e9a)) (q (w 0x169e39185a69123 0xdf62b585c906f9 0x6fa2e4c0b310d1 0x93a0d2c0c9034a) (w 0x11418e41818302 0x35416947238082 0x2e00b800b0712 0x183e26382570c1d))) (q (q (w 0x21a6247849d0619 0xa1e1d482870749 0x12f43bbc51b0eed 0x10fe326843e923b) (w 0x14a2292c64d0a49 0x193417145298c9a 0x85e326821685c7 0xf7a295c64d0a55)) (q (w 0x19342b943df8c9a 0x15d632685748ae7 0x14ba2b7c64d0add 0x1934298452f8c9a) (w 0x5e632681788a63 0x1eba2a7c64d0a9d 0x19340ad47af8c9a 0x210e326884282b7))))))) (q (q (q (q (q (q (w 0x1b32003c64d000d 0x5c423b464d8c9a 0x14942a1417182ea 0x150e091852580ae) (w 0x20942a180210229 0xce443e4115814a 0x31c448454386da 0x180243ec0a10d9b)) (q (w 0x1c6c00c800f002a 0x247e10b82748e37 0x131c0a1826107fd 0xdc41b685a884c3) (w 0x8f405783069243 0xc1c013826c9247 0x31c0de4925847a 0x167c1264927833e))) (q (q (w 0x10dc29e424d8b52 0x24a606383188a7b 0x24ae0df8487062d 0x89a496c1190e35) (w 0x1e7a017c02f010e 0x21e1b9810b018e 0x1e7e1b988b50631 0x199a3e9c7d3062d)) (q (w 0x5bc1e9466783e6 0x7c42ba416d82da 0x14f2497c1eb02df 0x32c3ad453d880a) (w 0x42c10e40cb8496 0x237602788dc8eb7 0x22d43ae868109f9 0x24c61b980c7040e)))) (q (q (q (w 0x1b0a353c1d50d4d 0x1eda333c6a70cce 0x22d43cf875d07ce 0x31c103893106e6) (w 0x11a410c856087cf 0x178c2f485f50c32 0x17d626784370836 0x107620f841d0f5d)) (q (w 0x1e743ac875d0d01 0x24a2340c207018e 0x36c2bf46a786e6 0x12bc42246c38996) (w 0x1e7610184d28ebb 0x1b8a2a7c0830a9d 0xcec37147b78aea 0x85a19dc3a50752))) (q (q (w 0xea2422c0c1018a 0x6543d749298dc6 0xe401b892a9267 0x14c42b2492b818e) (w 0x80c2b94531822e 0x1e8c2b042038412 0x16ec23e83ea8acb 0xd1c43047a3886e)) (q (w 0x32e09d80ca90c3 0x6160bf818507d5 0x1cc249ac04901f5 0x145435a46678cce) (w 0x8bc14582f88e63 0x24de08380568517 0x15b62b685c706a1 0x246a49cc0a10ca1))))) (q (q (q (q (w 0x81c27c4845908a 0x24f6144859a9277 0x9aa01cc039126d 0x5241ff493785ae) (w 0x103c20685fc8293 0x1460398050927f 0xd442e3859d027d 0x108c1ed40738512)) (q (w 0xbec49e82fc827f 0x1c60c1807086a3 0x1baa0c1c1b10bf9 0x10bc09840c98192) (w 0x59e33381668363 0x1fca2cec6670f9d 0x199c40845fd8cce 0x836333820c8dd7))) (q (q (w 0x3a3e7c6671039 0x199c00a400f8cce 0x663338018802b 0x214a200c6670801) (w 0x199c46b47f38cce 0x14e633385389023 0x1812333c6671211 0xa841be481d801e)) (q (w 0x235e102857290a7 0x242600780190be1 0x206431a80a70c5d 0x6400a881c927b) (w 0x3c00c858a903b 0x250e033826e9283 0x18da227c215089d 0x15ca4a2c6b1014a)))) (q (q (q (w 0x19424a3c1eb03e2 0x1a4137494983f6 0xf561e283d49297 0x194a4a6c34f0ca5) (w 0xd14337494f868a 0x12c421484ec92a3 0x6400a801a89db 0x8143fe4953801e)) (q (w 0x25020c0c24f0302 0x54484424f802a 0x2506118891e9213 0x694064817f022d) (w 0x26c0518216834b 0x4f60bf813c92ab 0x191a0bfc41307f5 0x15b24abc66b0142))) (q (q (w 0xd143c249598512 0x1dba1b2c2df06ca 0x49c3b4476f8a22 0x73c0e586c6824f) (w 0x1e16415818e8ed3 0xc5a415c2df05fa 0xa8414e82a30b82 0x1e0418b429d86fa)) (q (w 0x1c1408087848547 0x19ac16f89570c8e 0x1c161c586588b83 0x13723c0c22f0ad9) (w 0x19ac4ab87858202 0x22d43a3495b8c8e 0xd14335495d86e6 0x222a4b0c95b12bf)))))) (q (q (q (q (q (w 0x206c13549638a3e 0x157411682470bb2 0x9d406582169037 0x165c2fd40cb8e82) (w 0x1d062c081bc8bf7 0x38c0728039062d 0xe6063855b1006 0x259605081011055)) (q (w 0x63a0b4c16908d1 0x120427c4469904e 0x25a63b08967837a 0x85c01c85850dd9) (w 0x25b649580e692d7 0xdc415c82490ee1 0x10e409c83ea8ee3 0x11b42fd821c8873))) (q (q (w 0xb6431281070332 0x259432945fb856e 0xc5c08381ac92df 0x14c03382470c4a) (w 0x25bc116827304d6 0x31c16f841b0bf6 0xbe61e882f8835b 0x19aa1e8c04d1269)) (q (w 0xf4324493592ca 0x404458803912d6 0xbdc13a856d0a8e 0x31c16f822f0462) (w 0x229c2e089350073 0x81c348837706f2 0x191c3b486d9018e 0x256c0ea87250f2a)))) (q (q (q (w 0x1e5432380c705be 0xbde0ea87690db2 0x70437680370a49 0x154c083858701ca) (w 0x1d1c48586cd0b8a 0x214c43e4547818e 0x40419f834d1162 0xb7c17b866b12b6)) (q (w 0x1e5432380c7114e 0x25840ea87690db2 0x1e5432380c705be 0xbde3b481d50db2) (w 0x151c072802305f9 0x6f40ce81b7012e 0x17142ae858705be 0x31c3a385bd0f06))) (q (q (w 0x7542e086d8833b 0x15b60ca821c8a8f 0x240c2ca85750e6a 0x9d42ad81ed03ee) (w 0x22c41a680e30542 0x31c193866b0202 0x1cec38e89570c8e 0xb7c0ce895b066e)) (q (w 0x4a425a8647018e 0xc9c1a6829c833b 0x8b420c887d0d32 0xf741ec81010e6a) (w 0x1254335895711b6 0x135428a838d0a12 0x6740ff82070e7a 0x191c06382df0e3a))))) (q (q (q (q (w 0x67639d8129096a 0x22bc418881b0d31 0x674085895f12ae 0x191c06382f70a8e) (w 0x1da445381d50db2 0xa764a6819d8f2a 0x6b41df85210d89 0x3fc083862505b2)) (q (w 0x1e5449e41ad8d8e 0xdac0d642f7833a 0xa7417b84dd0e3e 0x1e5431a80c705be) (w 0x1af435d87690d62 0x244c26641ad833a 0x6b4364851d0f52 0xcdc0ce86c70d76))) (q (q (w 0x13740808652835b 0x31c16f81ad127a 0x1da435887950c6a 0x1fbc39f41ad833a) (w 0x81c36584b90a32 0x1da435881ad03fe 0x6b60ce86bb0d8e 0xa7625c85190999)) (q (w 0x1b1420c85fb0771 0x1a444b184eb06d6 0xa7426686cb0926 0x147419b84a7018e) (w 0x18d40d6894d0d92 0x1aec3b486b10f2a 0x1cfa0d6c19d0d8e 0x1b2c25c82f789aa)))) (q (q (q (w 0x14740d681ff040e 0x1da4358894d0d92 0x6b60ce86c70d76 0xb7c32988190f09) (w 0x1ac43ca8635018e 0x6b60d6819d0ed2 0x1372193c19d129e 0x42c16f8327127a)) (q (w 0x1e5431a80c7035a 0x6760ce87690d62 0x259419f83790071 0x229c335810110fa) (w 0xb7c4ad82070c8e 0xf6a01cc647018e 0x20720d6c425046e 0x672193c35706be))) (q (q (w 0xa9c131433f83ea 0x2ea1a6c26f04e6 0x60c2d9438d886a 0xf6a0c1c2fd0de2) (w 0x1cea20cc12b047e 0x29c335442583ea 0x122c24a83dc89d7 0xd9605383648a33)) (q (w 0x6722a3c1d90fd1 0x1eba19fc33f0ed6 0xb0c1d545bd8876 0x40c3ef41098212) (w 0x6722e0c807068a 0x212410845fb8fd2 0x1a4606384dc8c93 0x1a662c08337105d))))))))) (q (q (q (q (q (q (q (q (w 0x18da378c1d90c7d 0x764325473f83b2 0x179e2f387b88f0b 0xbf21c6c2470719) (w 0x1e0c0d98351004a 0x66410e47df8af6 0x1d404047ef821a 0x6cc0f8812480eb)) (q (w 0xbf43c082fa8103 0x2502092c78303e6 0x940394781845e 0x7cc0d982fd05f6) (w 0x6f42c0857b0f06 0x672039c19f05be 0x19fc3a341b38e86 0x4343bf87ee8cff))) (q (q (w 0x150c49447478586 0xb7c0f8821b0aea 0x121424081828eff 0x21120c1c1a10f02) (w 0xb7c17e82fb0462 0x11b60ca846c8343 0x173c09188450749 0x6842dc87830a7e)) (q (w 0x15ca0d0c10b014a 0xf7c0f583cf08da 0x7c4091882505fa 0x174c29f87830bee) (w 0xae41d485d90b9e 0x42c05282df0342 0x1d02091c0c50182 0xde41bb8207024a)))) (q (q (q (w 0x1962092c19f05be 0x1f141de836906ae 0x1f1438e41a1821e 0xda41c18658879f) (w 0x16e610088d688db 0x1ce1bb820700e5 0x68638e81a10c8d 0x43c0d083cf08d9)) (q (w 0x1e62087c71d0c8e 0x1dd427b41a1885e 0x12040c1843b0572 0x31416f85430246) (w 0x29408583731122 0x60e15089588247 0x294366821b0cfd 0x5ba10dc0c7033e))) (q (q (w 0x137448d8201040a 0x5be08583710ea2 0xf3e1a2810309b9 0x6ca217c4810ac1) (w 0x494039446d839e 0xcfc28e86f080e7 0x31c03941258366 0x1b4c09280a509ef)) (q (w 0x1b94270819d08da 0xcfc28e85110e42 0x86c37841258366 0x674092846d0da6) (w 0x49619f81b30a3a 0x4941b984e70339 0x19fe0d9833f0a22 0xcfc0d9851b0cd1))))) (q (q (q (q (w 0x1bc60ec81b28dcb 0x4941b287418c5e 0xcfc2888785033a 0x20bc2c047758366) (w 0xb7c2e086e48f03 0x6743ba81250cfe 0x1e8c09e87b88dcb 0x1b8c15c8569049a)) (q (w 0x173c29383a9050e 0x1e0c3a585e30ec2 0x8243bf413d8b66 0x1d842ec81eb09f6) (w 0x15542a9855d0fbe 0xbf41a8802301d2 0x150c10d8123027a 0x30406286e505be))) (q (q (w 0x1dd4052810b1122 0x229c0ce81250cfe 0x6cc19f85110cde 0x49433f87750b82) (w 0x18ba060c2df033a 0x2943a040c583b2 0x912053c19d014e 0x54c0aa88db0ce2)) (q (w 0xb5c2cc841504d6 0x49637885fa8247 0x73c09ec1f30ca9 0x82427b821a8413) (w 0x29c270819d024a 0x29e19f81b3114e 0x6cc1b281cf0ca9 0x3121a8c19d014e)))) (q (q (q (w 0xd441b9821b06ca 0x29e0d9819d014e 0x4f2062c1cf0e7d 0x5ba1a8c19d08da) (w 0x86c05288a705be 0x60c18b416f818e 0x200c17e82fb0652 0x249c2c085850f06)) (q (w 0x139c25c86b503fe 0x86c0f9836b02de 0xd444538125014a 0x13840ce82df014e) (w 0x29e06081b3067e 0x29438f833709dd 0x249c1d187808183 0xdac28481ff0ea2))) (q (q (w 0xb7c26a84b90182 0x13ba060c0a5094a 0x14240ff89270d32 0xacc0f1412586d6) (w 0x1ad20c1c4530562 0xace26a85070562 0x1ad410a81a10f9d 0x85619586588343)) (q (w 0x12b41eb81b107b9 0x8fc09783dc8363 0xcfe25688da825f 0xd4611f812b11d5) (w 0x1db419b84991001 0xd96256842309e2 0x1fe20bfc17f07fd 0x83c0b343a3846e)))))) (q (q (q (q (q (w 0x11b622488ba841f 0x83422682150a11 0x13bc21584290a72 0x144c26a868d0f32) (w 0x240984215898a 0x131609a838c8857 0x1a4c27bc1f30ca1 0x141e16388de89f7)) (q (w 0x93a284c43d0b79 0x160c3dc45278726 0x150e08586cc8a73 0xc9c1de87c50c05) (w 0x6544a3432786d2 0x24c19982f286d3 0x24e0d5853703d2 0x211a0d5c4a507f9))) (q (q (w 0x129c40641e9898e 0x4be25a812e85e7 0x1002111c22305c5 0x87c2cd42e38732) (w 0xcce20285f4843f 0x9321fec4c710c9 0x11440c142218442 0x936204841c8307)) (q (w 0x48a002c0050349 0x73427d41238a3e 0x100619b84dc834b 0x1026252851d1019) (w 0x42c063840109dd 0x1354288869f0c66 0x1a54357840903ae 0x13ec0d284a505be)))) (q (q (q (w 0x1ad43a685b4883b 0x150c457836b0aa6 0x129414e4451818e 0x32411880ca8a6f) (w 0x7fc35082f90516 0x17743a6874b0bc6 0x154c35a81a10f06 0x20c41f283e30aaa)) (q (w 0x1144457836b06da 0x135416f85430216 0x32e06386730d4a 0x1a7a0d0c1010801) (w 0x1a5431980cb0a6e 0x12e445384a50d46 0x10740d286af0a22 0x21da065c4fb03ae))) (q (q (w 0x22c4276876d048e 0x133432884930202 0x31c4ae869f05ae 0xbd428d81cd0d2a) (w 0x1d344b4428b894a 0x4040c7855305f3 0x10243518651086e 0x81c063895d0d3e)) (q (w 0xa2c35481cd0d2a 0x10060eb86328517 0x32e06584fb0516 0x12940e7877d0db9) (w 0x1b042b5428b8196 0x101c1e685ef0f4e 0x29a1e6c22f114e 0xf3c41583cd0cca))))) (q (q (q (q (w 0xdb41b883e105be 0x15542bd810b0a86 0x1af2053c0c7115e 0x30606387270182) (w 0x1b04228803d0441 0xdc408588310d96 0x5ba1e6c54306da 0xf341e7c19f127e)) (q (w 0x176406080a71052 0x42c45785530aba 0x12ec1f080cb05be 0x197a053c28b018e) (w 0xf3635d80c183e6 0xffc09a84510a69 0x29c41883c7048e 0x12ec14583cd0216))) (q (q (w 0x1b2c0b78720814f 0x29c0b7c5110e66 0x32c0ec87ed0516 0xf3616f83ce814f) (w 0x12e422883e30339 0xf3436586c10d7e 0x42c45788310aa6 0x135409243cd818e)) (q (w 0x1aec390821b0972 0x5bc25282df079a 0x32c0ec80a70fda 0xa7429a40a78516) (w 0x1ac2053c0a7094a 0x49606581cf0412 0x161c207840d0911 0x67c10d892700e6)))) (q (q (q (w 0x2574453820705be 0xf8c43c4073818e 0x3fc0c788310aa6 0x10240ce86bf064e) (w 0x1cc35d86c10a3a 0x81c27080c712ba 0x29c092854700e7 0x76431a416f8196)) (q (w 0x29c092807302de 0x1ce06581d50196 0x29e03987430d8d 0x1aaa065c3830e09) (w 0x404335412580e6 0x4920cec64702df 0x29c03986d90396 0x1cbc27080388413))) (q (q (w 0x82432380c712ba 0xd9201cc0730e7a 0x6740c785550f06 0x257438e82df0a3e) (w 0x824323873d018e 0xe603980390e4a 0x11a42a9846105f1 0x5bc0638207031e)) (q (w 0xe439a81250366 0x1cf4104872f0c8e 0x74c092403980e6 0x3a01cc039014e) (w 0xfb20b7c2cf058e 0x12c410a41b390b2 0x8564af871e8413 0x144c08781a110a1))))))) (q (q (q (q (q (q (w 0x1dec32341a18cd6 0x82410dc6d9018e 0x6840e989608413 0x1cd4355820905be) (w 0x68603980a70072 0x38a0e9c5890f31 0xa241be42098202 0xb7c415895b0652)) (q (w 0xa8406f86ef0e5e 0x15543c181011162 0x86a145c66b0412 0x86e03980a70396) (w 0x49410d80730429 0x1f401d8070842b 0x14c42781990fde 0x152c2ca826f0a92))) (q (q (w 0x91c11683a11236 0x20ac26e85590ab6 0x191c08588af1062 0xdc4377872f05be) (w 0x29c0e586d90ef6 0x8540d081250436 0x824087403b80e6 0xb7c18a85c50aba)) (q (w 0x145433581250436 0x1cc01c803b0e3a 0x13d4145810e80e3 0x49410d81cb0db2) (w 0xe401d871d0a2a 0xe60388073014e 0x31c15184851009 0x1c611f826e8077)))) (q (q (q (w 0xe4039c9390c65 0x1fba053c4fb03ae 0x43608682c302ca 0x43e28984d50ed9) (w 0x1e82053c0a70d55 0x155c4b64125887a 0x16342c8874d0e96 0x68649e803882cb)) (q (w 0x81c220885d0375 0x72e28d880c8377 0x68210ac4a50ef9 0x29c0ea80a703b2) (w 0xe427586c6814f 0x1dec4ab41a1814e 0xe60d080a70072 0x29e0cb81950ae9))) (q (q (w 0x6861ab83830779 0x8aa10dc2070d29 0xa2e00a8019001e 0xa8639e87370999) (w 0x49610181250ae5 0x1de2151c4090df1 0x135c27742f98a3a 0x13a40168132864f)) (q (w 0x133429681b102ea 0x38a099c23b088a 0xb418343298ba2 0x8721b2c2430c22) (w 0x80e101836986d2 0xdf627d81cf0e85 0xf361ac83610cb1 0x13ec1be81cf0d8d))))) (q (q (q (q (w 0xdf409e86b086fb 0xdf625d82f8827b 0xf3e1e3812b0c21 0x19f21f1c35d0cb5) (w 0x15ca1f6c22b044e 0x2222203c1ed03ee 0x103621487dd0936 0x107626a851509dd)) (q (w 0x5661018159128d 0x772028c05900a1 0x13143c740598372 0x197a101c6a7120a) (w 0x10f606388af0412 0x1c1a220c41d0e79 0xf8c220837d083a 0x107601c87ab0412))) (q (q (w 0xdf61ae837d0881 0x1c1c25d851d05ed 0x249c0ff837d0e06 0x31c20e85530e9a) (w 0x1c6a17bc0390f56 0x227c15983930356 0x32a159c7210a22 0xb641dd8273046a)) (q (w 0x10241f187030c5a 0x14c1048039087a 0x38c08380ff01ca 0x4f2072c13d018e) (w 0x934235405980b2 0x20437181810432 0xc5c18c82e506e2 0x159c08b8001007a)))) (q (q (q (w 0x15bc15085f30ac6 0x229c27087330aea 0x67c0df80390f56 0x81410080c711e2) (w 0x16842e34001924e 0x7cc01e83530536 0xe9414383a905ca 0x227c1b583150632)) (q (w 0xacc08581f10002 0x7fc17b80590976 0x176449381bf11e2 0x15ec3a6874b0bee) (w 0x15542a985590aba 0xf8401c84e101ca 0x609e819f018e 0x31c3a587610405))) (q (q (w 0x854365403d86e6 0x1aec4578553007a 0x1b1c35b84bb05f2 0xe409e80c70002) (w 0xf7c2b380048003 0x43f640058ade 0x166288880c8003 0x27c3354081895e)) (q (w 0x27c32840e58002 0x6411241178002 0x90c1208283002a 0x6062a08000827b) (w 0x73c101c0e50d8d 0x866000809f0caa 0x1a0a121c3730a75 0xa0c113424d8a3a)))))) (q (q (q (q (q (w 0x8f411a82eb05d2 0x9cc184825304b6 0x474114429b84e2 0x127417583ff0f9a) (w 0xc24183802b04ce 0x45a08ec4bb0536 0x9340c041178432 0x60600080970406)) (q (w 0x24c4043810b0385 0x160c3ea421986e6 0xdcc10388f1116a 0x45c06381810537) (w 0xa8625281ca8303 0x60401c82a30405 0x45e08b80c70536 0x1ac401e85cd0431))) (q (q (w 0x1adc12686bb0fb2 0x1b120c0c0970072 0x80c25281810396 0x19bc08bc1170002) (w 0x3940408001013e 0x404f80390cb6 0xd641b0881c8103 0x80c02c86ca81cb)) (q (w 0xe408b80810f5a 0xddc1728314822f 0x72e15c85708303 0x56414383a903fa) (w 0x191a0fec62f020a 0xe343fb4203822e 0x1f843a484fd026a 0xdcc3a6874b0ec2)))) (q (q (q (w 0x17340fe4219840e 0x18dc0cf82190b1a 0x18d445386450fd6 0x93431f83730c82) (w 0x25c01c863b0406 0xa8408b864b0002 0x12bc10180590406 0x608b80390c76)) (q (w 0x16614682ab0029 0x230208bc5750885 0x12bc211823b11fe 0xd64174830483fb) (w 0x2d41864203895e 0x6400780150452 0x12bc216813d0506 0xa3624c876c8433))) (q (q (w 0x20140df84830365 0x113a01dc03b090e 0x31c01d41b38736 0xa6e16383b88077) (w 0xee2151c0850169 0xa0c11442b3859e 0x1d2c12387d285cb 0x4d42a980bb0e9a)) (q (w 0xbde063874f01ce 0x6ce28581b3041d 0xeaa107c39b0a4d 0x27442142f98692) (w 0x63e081818e813b 0xbe2186c25504dd 0xcf437142f9857a 0x15b218ac3a9074a))))) (q (q (q (q (w 0x15c418bc407040a 0xd4e01b852a8633 0x1d21bbc2f90631 0x3c11440758596) (w 0x46c08f84448597 0xd74257840c8237 0xdf63f88406823f 0xe36139804504d5)) (q (w 0x9ca1c9c37d0411 0x25b41c9439b82a6 0x10760da8156881b 0x10f60cd852f0aed) (w 0x223a220c5950631 0xdcc06383e7116a 0x86e10d86ae87cf 0x1a92221c3870635))) (q (q (w 0x112440a444f839e 0x114606d831c8893 0x1cba234c4910635 0x294071444f889e) (w 0x113e22786d488d7 0x9dc168845b02e1 0xd541dd448382ba 0x14543b944898706)) (q (w 0x12661ab83268923 0x3d447e848b09dd 0xd5c1de84d711da 0xef63d5849881eb) (w 0xef401c80f50e25 0x3d425284ee81eb 0x1ae207ac35709ae 0xc6a1dec6b70072)))) (q (q (q (w 0xe434e449984a2 0x12661c284988963 0x24da262c4150451 0x3c39682250fe6) (w 0x1a6a26ec0150032 0xe42d544b18962 0x127418d44eb8e1e 0x13b625683dd0a32)) (q (w 0x3d2285c4c30b7d 0x122c23445278702 0x110e261844288d3 0x14de1ba843b09f9) (w 0x28c074802305fd 0x173c3c185d90aba 0x39c00f80e28a77 0x4ec125803a803f))) (q (q (w 0x1bb400f82168077 0x16342c8874d0aae 0x39c03d83a88a83 0x31c48585530b9a) (w 0x7c1a980e68a87 0x161c2ae86ed0382 0xdc413a88610bb2 0x64c2b785750a86)) (q (w 0x229410e81f903de 0xdc48f4193818e 0xdc400f80e710c2 0x155c3c486ed0382) (w 0x16442ca874d1216 0x31c45281930b1a 0x130c1c38730806f 0x3a401a81788327)))))))) (q (q (q (q (q (q (q (w 0x55a0bcc88501c6 0xae09583dd0056 0xbec01a80230445 0x88e07180e905fe) (w 0xd4e11382290635 0x1b3a2a1c1d90b15 0x1b9a2a3c6d10072 0x14844064549857a)) (q (w 0x4c2a1868c8ab3 0x150e3188017001a 0x4c00680170b15 0x79e0f3837a8ac7) (w 0x134a1bdc3870a15 0x8cc1f4420b8416 0x7cc327423387d6 0x5c2b181d50c0a))) (q (q (w 0x6a285c013001a 0x142c306401b83e6 0x360098017001a 0x4e1ad83550505) (w 0x17e21fbc2d907ed 0x254a201c1350806 0x9e413e82810202 0x33c3e1450b801a)) (q (w 0x89c140850b0bfe 0x142e006827904fa 0x142c38d810512a5 0x3413c827d0502) (w 0x89c261854c8a17 0xc822a6c00d0452 0x34114822701b6 0x10d42014563897a)))) (q (q (q (w 0x8ac3d0879b0f72 0x16343b0800d044e 0xd4a201c207043a 0xd4e25e800d06d6) (w 0x100c0cc89430c0d 0x158c2f8858b06a6 0x341138225097a 0x18342a685af0a16)) (q (w 0x26c05183de86a7 0xfe40c584588137 0x167c119440387fe 0xc122a6c5a90a17) (w 0x12a43064563896e 0xc2c4a580b48acf 0x6bc1148227044a 0x159e00685670b16))) (q (q (w 0x159c27581f50b59 0x9e413e828106a6 0x7543024567801a 0x21d22b3c60d0ace) (w 0x159c2c545698976 0x15ae0ec80008acf 0x234a2b6c38511a5 0x243c2fe45738702)) (q (w 0x2bc185458984d6 0xf140c280a8815f 0x1cb400785668153 0xb3c3338019030b) (w 0x167e12988768b37 0x230a1a3c3470755 0x4f22d0c8c10476 0xb4c190832b055a))))) (q (q (q (q (w 0xc6a169c4c705ce 0x16ae26383f90562 0x16be15782b10639 0x16d617584b710f5) (w 0x2ba2dec4a711d5 0x2b418440af847a 0x3a2dfc4b705d6 0x13122e0c7f304a2)) (q (w 0x16ac155804b0122 0xf1c30b84030b5e 0x24612b84bd113a 0x100c13b82ab0b3d) (w 0x11943ad427787f2 0x1d5c41a858d0752 0xc6c3c6836b017a 0x42c1038277093a))) (q (q (w 0x1e540e786350d62 0x19dc12b80910d26 0x1b2c36384bd08ba 0x23d423287a08807) (w 0xc403680f288cb 0x2e449e80ef068a 0xadc2e087c90ca6 0x4ac139842d09d2)) (q (w 0xd4c11f80650832 0xc6c18f88d301aa 0xc635b83bd0cee 0x8fc09585c109d9) (w 0xbb417782290746 0xdac0188797093a 0x1ac4085820708ca 0x1e5435e81cf0c6a)))) (q (q (q (w 0x1afc34284050d26 0x147436586bb0806 0x1ec425e84cd042a 0x117433b83bd0d8e) (w 0x2e6199881e80db 0x1b22077c1d90d25 0x3dc1df40f3842a 0x1efc0e4412b8b5e)) (q (w 0xfac1f48135048e 0x134c29b89328667 0x186410e816d1052 0x17a42cb85dd0f12) (w 0x207c2f685e50bd6 0x56a0b6c6df078a 0x14dc0cb81950632 0x186410e882909a6))) (q (q (w 0x17ac2f485970f12 0x1b7c36086b30bda 0xbb401843bf840e 0xf0c1d185c10722) (w 0x91c0b686bd07d2 0xef436086b30cee 0xd4a018c2f500da 0xac190805105de)) (q (w 0x6f40c88625017a 0x165c2c3821d0fde 0xf0c09a84f90c3a 0xfa41f7848508fa) (w 0x1b2c10384bd0f52 0x160c3f0402b81e6 0x121423e83e509f2 0x202c2a64051840e)))))) (q (q (q (q (q (w 0x142c2b7416d9052 0x8742698537032e 0x17642e685970ec2 0x81c36f843902da) (w 0x14401586bc87cb 0xefc01883e5078a 0x1b0435986bf0d0a 0x2474362806d0072)) (q (w 0x73c3588207099a 0x1a4c0ec80f30d96 0xbd41de84bd0f52 0x8e4312402b8d92) (w 0x3543a3881d06a6 0x1ef4438836b0722 0x9dc24e831b0642 0x81c01582570122))) (q (q (w 0x19dc34981cf0d62 0x1b1425e80f30d96 0x1b2417a83bd123a 0x42c07786348057) (w 0x233c35d402b8056 0xbd41de84bd0056 0xc82015c7a90d92 0x23842bf83910b82)) (q (w 0x22ac302403185ce 0x1ef443880d501ca 0xb9c25e86770062 0xc601586b70d92) (w 0x1adc3d489170d91 0xf9c31a402b8056 0x1ac407986cb03b2 0x1ae42b586bf039e)))) (q (q (q (w 0x1aec34986c90062 0x2405a402b8056 0x33c06d81da8063 0x2034247891080a3) (w 0x106c202884080db 0x39615c837e8123 0x22418f83310945 0x23c25140ef810a)) (q (w 0xc24185832d05a6 0x131c25982e701de 0xca41d5408f878e 0x8e63a984f281e7) (w 0xb4e36386870055 0x8e615582a70471 0xda194c4b90e71 0xb9c18d40378216))) (q (q (w 0x1d842b24331897a 0x9aa1bfc4370bc6 0xef6470823b0b82 0xffa1dfc0d50acd) (w 0x131c12b83c70316 0x12420c5c45508b2 0x18c44943e5870e 0x5b637a816c80c7)) (q (w 0x11341ca84c3107d 0xfae1e3826087d3 0x89a105c20b0f5d 0xcc446a88cd010a) (w 0xc6008803087df 0xbe182802f0669 0xc3a201c4db08ad 0x63422c430f8a26))))) (q (q (q (q (w 0x10b61e381268833 0x54c1ff82670b79 0xffe25d83c7029e 0xbf417d8289043d) (w 0x132412d8148843f 0xa2617887da8293 0x714106841907f5 0x252106c4c90126)) (q (w 0x6340e44095838e 0x51626481450f16 0xabc00c88130419 0x5c25a83c70cf6) (w 0xbbc175849b02be 0x11b400c418d85e2 0xf741ec82950862 0x12d41e38092838f))) (q (q (w 0x24e17782eb0936 0x24c0e2818d07f5 0x62049c3c70992 0xfec15784131026) (w 0x128c20b84df0cf6 0x13241e381a70126 0x57c0b18017096a 0x2540da81c682c7)) (q (w 0x79426c84df02c6 0x13240af80930946 0x24e25a81a7078e 0x2560a081cd0d55) (w 0x140c1ec84270831 0x7242518167036a 0x69c042808b028a 0xabc0498017096a)))) (q (q (q (w 0xf1c04a83fb0cf6 0x4b40db40958992 0x34c0a2412d896a 0x24c04a812d02ce) (w 0x522049c1a7002e 0xfb42c54095878e 0xf1c0978093012a 0x24c0e6868c8127)) (q (w 0x2562b385ca8127 0x34e259813d07ad 0x4b638180390e25 0x50617480310615) (w 0x1b0a036c51700d9 0x12b41d141458712 0x58e1ad82b282bf 0xfda0b3c2ed0ae5))) (q (q (w 0xe5411c418d8222 0x476254811c834f 0x45a0e2c25d0b55 0xa0c26e41178816) (w 0x4ce2538132838f 0xcca0e4c4bb04ed 0x4141bb41e58996 0x8e63e886ea841b)) (q (w 0x3a407380c312a9 0xa0e267831284ef 0x6f2159c23f07b9 0x11220efc1e103be) (w 0x8a400a85fd04be 0xc2c2da829705d2 0x9c20f0c3c7060e 0x57422d425f829e))))))) (q (q (q (q (q (q (w 0x1bac10882b10822 0x20342cc88f702aa 0x125c254879305ae 0x1ecc3d442f18ef2) (w 0x161c30c89668627 0xcce10385ed0bd2 0x1ab40ea87b30d91 0x41c0cc87fa86ef)) (q (w 0x9ac1498876820f 0xba41aa88a08527 0xfb60e786ac8747 0x1dac39d81d50055) (w 0x248418a402b8d5a 0x1e003852b042e 0xd1a10bc84b0cb5 0xdc41b682750dc6))) (q (q (w 0xb6445c433b8676 0x16e12d805a868f 0x1a021a1c10b0685 0x150419d43f786e6) (w 0x19b42ca81370f12 0x42c06381950eb6 0x5960638164826f 0x1d343a587550379)) (q (w 0x105e25388d88827 0x1c3a13fc27f0805 0x9ba0d0c7c50342 0x15b400a4403809e) (w 0x147c3e5416782ce 0xe5c1c885a68833 0x8240808826884f 0x9fe1c7827e8893)))) (q (q (q (w 0x167441980451201 0x10fc08b444d85ae 0x197401c865a822f 0x223423f87fe887f) (w 0x239c04a445586e6 0x130c1c788fc88af 0x11961ad87a488b3 0x9aa236c0d50ec5)) (q (w 0x1d140bc425584aa 0x123e0138272890b 0x9f2248c22504d5 0x49c1fa449b804e) (w 0x49e0ea82d3078e 0x16f41ec82410861 0xfd2120c3c7094e 0x12e60ea82d3042a))) (q (q (w 0x13160ea83f505a5 0x242406982970431 0x1b441308567011e 0xfec15784c50002) (w 0xf1c25d814d0c2e 0x1b5c0ea81d90cf2 0x2242514219879e 0x98417389190ace)) (q (w 0x139427480010da2 0xf3c10c83d90482 0xbcc1e384a70976 0x1b5c09381d503b2) (w 0xbbc3c8831a8113 0x159c1ff82570316 0xd441e382610976 0x14742a386d30232))))) (q (q (q (q (w 0x16f41ec82950862 0x49c17983c7094e 0x49e04484b90dae 0x53404488090a8d) (w 0xb4c1fa83c7024e 0x146c1fa408983aa 0xbcc0ea82d30112 0x6d40f088968113)) (q (w 0x12ec463823b025e 0x1a52093c3c7094e 0x75434340898112 0xb4c0fa83ec83c3) (w 0x231425842198126 0x129c11f82b30052 0x12c2120c3c70432 0x864120809501ae))) (q (q (w 0x2240e783c70292 0x35c0e7813281af 0x8641e380930976 0x22410c82a10112) (w 0x24e0fa83768113 0x1c2206bc51d0a4d 0x1d6a099c0010a3a 0x75416941498b86)) (q (w 0x9060e784c48433 0x20a437a81cb0751 0x15742ca85d902b2 0x2f41b580e30ab6) (w 0x42c24e878d0636 0x3144a282d30392 0x76436e81d504ae 0x12ec12082150a8e)))) (q (q (q (w 0x1b5c36a88a70112 0x22617a81cf0da6 0x189a04fc09f0ca9 0xadc161827100ce) (w 0x1c543de835280cf 0xe9c19b875d1152 0xdac173855d0bb2 0x19e12b806709c6)) (q (w 0x9c415483911211 0x27c03380e100a6 0x95c47084e3017a 0x1b5c00086d11096) (w 0x12ec0ec86370216 0x12a40ea82d30da6 0xfd40e780890d9e 0x60e781d505a6))) (q (q (w 0x73c00084090989 0x1ab2033c6950003 0x95c0e4408983ea 0xb4c00084f6813f) (w 0x20f2000c067039a 0x12743c640678a22 0x7260e68686818b 0x1b6a0e5c6130c6d)) (q (w 0x68e00081a30542 0x726252802b0392 0x2032120c1d10c65 0x7340d141c98392) (w 0x72428d808884c3 0xb4c0d181cf0002 0x75429a400184c2 0x2b40db40898d5e)))))) (q (q (q (q (q (w 0x2cc0ed41a38352 0x157a0e4c923060e 0x81409b42618952 0x42c453833b0aea) (w 0xdc0648524826f 0x39c495801f114e 0x1d2c2ec85870aba 0x42c0f781370b9a)) (q (w 0x142dc4037818e 0x7c4958037040a 0x161c2ae874b01ce 0x229c09b85d90b9a) (w 0x16063810b03de 0x2ec01bc05904e1 0x7643f6413784de 0x7c428442b383aa))) (q (q (w 0x13f42c188f085e7 0xc6c190836b017a 0x2ec21a8321840e 0xcee00084bb04ae) (w 0x13aa1a8c2b30c65 0x3c00a801906a6 0x13ea1a9c35f06ba 0x75e1a882b303ae)) (q (w 0x203a159c0cf106d 0x31440843518f9a 0xb4a1d3c0010372 0x1f1c32843ed8802) (w 0xfd634f869b0436 0x95c24e831b06d6 0x75c00081b91022 0x203428e84bb03aa)))) (q (q (q (w 0xfee10a80890956 0x12c20e1c8350385 0x1a721fdc1d507f6 0x5bc20a440183aa) (w 0xac0ea894882df 0x138a1fdc2d307f6 0x122400a44b98712 0xec41d985bf012a)) (q (w 0xec63b38793075a 0x11c13883b703c5 0x96c0258043028e 0x41c0fd861e808f) (w 0x24ec30e85970d52 0x24ea0a3c4cf05b2 0xb6626785530ec2 0xb6407080c70d39))) (q (q (w 0xeec13880ff00a6 0x11c05d8435028e 0x541aa8309012e 0xec43c981b904b6) (w 0xa7404481d50972 0xfec2ac840906ee 0x75c16984ab101a 0xd5400c40478002)) (q (w 0x156402380950b7e 0xfec3b384ab0f26 0xa0c350404785a6 0x52a0a3c6150c16) (w 0x1de05d82b500ee 0x24ec0a381fb0cd1 0xeb403b8435099e 0x25403585bf066e))))) (q (q (q (q (w 0x75c06f80010372 0x49c1bb880d03aa 0x2242ac800d0812 0xb1c13884ab053a) (w 0xed40c1407784a6 0x7ec32e41278372 0x25c07f80e1018e 0xb6409383090776)) (q (w 0x10c05d84350562 0x9c402980770082 0x1d9c02382c704a6 0x10241bb880d03ae) (w 0x4255829d0112 0x11e16983fb0972 0xd4408e80b30451 0x1de175849d0976))) (q (q (w 0xb3c16386670595 0xd6c129800e81c3 0xd4403b82290ad2 0x127417482eb01c2) (w 0x6e425d800d008e 0xfec16981d50002 0x13fc03c80fc808f 0x148c08981890a02)) (q (w 0x94c007836110de 0x6e4114856901ba 0x7540eb80df0002 0xba424e84ab101a) (w 0x1de00682eb05ce 0x3f612d87cd04dd 0x49e168846f1259 0x78a0a3c00f05c9)))) (q (q (q (w 0x6e4030811300f2 0x1860eb800101be 0x1842d683f70bad 0x6e406e81190896) (w 0x2240eb80df0002 0xddc0fd865e80c3 0xe74093827300c2 0x1dc12982a10a2e)) (q (w 0xbac18080fd0ad2 0x6e424e82e905ce 0x12ac40681d50002 0x342e440618976) (w 0x3411340778616 0x64403d889a80f3 0x16342e6821d0756 0x3dc07c841305ee))) (q (q (w 0x1e7c044850f03fe 0x2f40eb80010976 0x75c08581d50d3a 0xcbc1f986430d3e) (w 0x64144832b065a 0x99413380790352 0x95c12d8077046a 0x12ac0ea824704a6)) (q (w 0x1843b383370976 0x3760ea869e80ef 0x75434e80d5074d 0x3e6103845481ef) (w 0x1207ec9490d59 0x1a9435486ad03f2 0x22428883e1000b 0x75c063810b01f2)))))))))) (q (q (q (w 0x3e4044806d0002 0xcdc255880d0216 0x40eb80c703aa 0x46601e82428227) (w 0x3de06e811301ed 0x22403685110009 0x75c00083e10232 0xcdc255880d03aa)) (q (w 0xdc462400585a6 0x2374020832b0176 0x1a742c583a709c6 0xde25d876703aa) (w 0x75c01b810b0009 0x11c07b807700c2 0x75434f82d307f6 0x4da002c04705a6))) (q (q (w 0x72201bc0410096 0x42c0eb404b847a 0xba402c83f880c3 0x1661848307093a) (w 0x2241d585110695 0x154c2ae803d0bb2 0xf60eb8001031e 0xf434e82e70f79)) (w 0xadc02c80970ca2 0x184255880d03aa 0x598976 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16711999542),(2,136904701616180),(3,263407994123709836569747424195309331632810708187529220),(5,127008694263955),(6,163),(7,119860593524869),(9,1013431426489106595),(10,119860593524871),(12,119860593524883),(13,80273342496821),(15,1261025489527685125),(21,2064508),(23,340322912878049595222002457726033773895814),(24,98966248267911),(27,1040451373978804359),(28,16979255381),(29,3837386685925652897799),(30,42706500256560808296300073555656417300),(35,136904701648948),(37,990909028225056901),(40,118209580957847),(44,5050891986106195114391059762831457),(45,127007552839815),(48,16710901793),(49,950348592085876873),(51,1148557009912258743),(54,140204444623079),(56,125907370049669),(57,92369177976853),(58,932341890627543176),(60,109411205955716),(64,76473081297118850762317849),(65,12544200348019135275027),(67,4685909891718528237593),(68,17047691390),(71,571997517233660919837176782980),(72,13134644792563942072388),(73,16913473589),(74,131951194325124),(77,14942245541958624911366),(78,168797668150216573936684183444274720972806),(79,628948804444721802568881856724),(83,1842034377115516977),(84,108210667240147478122979360),(87,1098995421160874117),(88,959382182505652377),(91,116558434312327),(92,4686036006804967432262),(93,130857387475110),(96,15033172021),(98,127008828481686),(100,1396163717401862163),(101,136354543165644),(105,8707894651365021622478),(107,1139547610023682263),(110,136904231526496),(112,8302016733900568805522),(114,20937633108370245921905885530626293826),(119,609140252142318315476731732115),(121,29319845686869884097708052),(122,1153060607929073883),(124,38386973855493774115078166),(126,2064552),(131,11806488226452887248913),(132,12987016787981905371153),(134,508960090381336593),(135,140204713058533),(138,419242000432821672316397788856850294317062),(139,21103766337811040899765554716277588012),(141,15369674915),(142,9187519001181854236820),(143,1139543211977121997),(145,626471413245747492231690371241),(146,8194407950801318875091668539113504),(149,633897541733871425339575099583),(150,139104865665236),(151,125909249466501),(152,810742502202318980),(153,636377653938295084474554318944),(158,1031444175731146949),(159,1139543212245418148),(160,73752555629771149290963079),(162,123709488275639),(163,8043730788922128744582),(164,29318738738110273448755220),(165,819750800968704134),(172,122113314269304002955354144),(173,37480611379034499618013212),(175,139103590695117),(177,1153045214564884685),(178,11843201538727830822919),(179,9076811512392852275335),(180,111225344864161882049978405),(182,267919558568477607174841064820129082938210620164030496),(183,123709689479301),(184,1085498366040055973),(188,56497869158021764166160151371535556628),(189,14094708658021262041135),(191,76775866424604137023193254),(192,1540300897656692758),(194,8855419053362740609158),(197,9372026984762030350542),(198,123709823836305),(199,84628386433217747979804692),(201,1148557008301646014),(206,16644243489),(208,77380587521265141942583382),(209,1098995419214807187),(210,16711606440),(211,1153061706769506511),(213,140204713124045),(214,132506520756388),(216,76473007717332334281031812),(217,9445881516149313994914),(221,4685936917164583174191),(225,21103786620222760761853058180589027350),(226,1040455773166649551),(227,8302016736099391078512),(229,136901411913752),(233,9445881522749270032589),(235,2039832),(239,170428262178838),(240,16711491709),(242,7261635009754919340917610303512674),(243,262472306053458114634320543810),(244,130857387729111),(254,1139543212245557396),(257,139102919499972),(260,1261023840260243476),(261,519972560380954584605239971059814409551916),(262,58492522465415955934092620724577951773),(263,140202699489448),(264,1153054011597529264),(266,17114833145),(267,1040449721489588252),(268,16711491636),(269,139650191917119),(271,841829452995864751357164568580),(272,32040297760945562395926534),(273,56497869158019043824780075127055523860),(274,887298196832829572),(275,896305396087570564),(276,950348591616016516),(277,124804368744580),(281,886463599641382996314285588558),(284,77380550699847784177729733),(288,136901479956504),(290,1026937276964839556),(294,1139547610023633044),(295,119860593524904),(298,114363102429319),(303,114362498228391),(304,1121517267924459716),(305,1035945575865442438),(314,15053020595190753755202),(315,1012719580079057849254460727304),(316,923326993851793540),(317,138553499295956),(318,932334193106534532),(319,77380661402831324217827543),(320,986377388634980484),(323,1585320401457225760),(325,124809201172684),(326,1153060609002873059),(329,1026942225304125638),(333,1153045214564942031),(336,139104932995303),(337,810731505945059460),(345,118211393142937),(358,9445818456959444811983),(361,1474612),(369,9408979020803177095330),(376,42540448221153679781656253800086290601),(377,2576145827664243249198766473297973),(380,12987016787980898795549),(387,120960574849172),(390,113812607926407),(391,1148557009375371469),(393,138555177214076),(394,8276094662233603991441753449431069),(395,122113314206249756458745885),(396,53171412006152339592386521243599503389),(398,122060220711062),(400,609131486839735675079111401525),(401,17114521735),(403,1153060609204125915),(404,140754603155685),(408,1121518367436087494),(409,1616862092596797462),(413,75264155635162099684991029),(415,1139543212245663908),(417,12987070831176964505625),(419,123709958094993),(422,1035945575193837702),(424,1108012517094457479),(425,9335065932723857768561),(433,1008927827197329615),(434,1031448574247477381),(436,122113314206249756928679968),(443,16913473660),(445,1148557009174143191),(446,32038969397186930246066182),(447,124826276857169123924820030),(454,13960249479),(457,693278460969210140873755639814),(461,114362364010661),(465,125909182669013),(467,1121523315238043798),(478,76473007681313984837451938),(479,968356942006222961),(484,15436906723),(486,1139547059999383758),(487,1040457422299537541),(488,999908529421893767),(490,13134550211474074664996),(493,129757741613220),(495,1823994134176776196),(497,1139534415614607388),(498,77078356133924276428005582),(499,4685936918815998140441),(500,1148557009375387855),(501,1040457422433755271),(502,136900472373272),(503,75263823593770421912248452),(506,628941247625110833635070296089),(509,136904701542452),(510,8523395679381877997718),(511,1121523316177576073),(512,136903560437846),(513,107763347816583),(515,222108462727197),(516,139104932913377),(518,3813849425608848524208861178863111227425628182),(520,1135037413527748780),(521,15237402456538739040278),(522,13960265861),(523,1121528813736173783),(524,9335137992517187403981),(526,6678514081137148731528),(528,37783433336941040001228877),(530,16913465397),(531,1026943325017047140),(533,810742502202318983),(534,1139537714687090857),(535,14093884491596093177907),(536,1135039063399170220),(537,1144045712428294318),(540,108203030288100962167349295),(542,33853833920188962826453008),(543,139102583947292),(544,71115989949248703876587916557384155165),(545,1148541614467727558),(546,125909249728676),(548,2287612453866694688788),(550,633898146381262188588589179040),(551,876598),(552,122060220711095),(555,1080987620056645764),(556,140202431144086),(557,1144045712428351662),(562,123709353992340),(563,14130714927699797540944),(564,134705074331846),(565,10330559516384881221654),(566,123709488226451),(577,9372031483412244439205),(578,479174070493839378320782106385083955093524),(583,114362363846789),(584,7674737336459633672324),(588,1108009217821393103),(589,7637681711578803675270),(600,139102583947432),(625,127008492937429),(627,17046683701),(630,76473007699328382340202660),(632,1153060609002873052),(643,140752589652175),(646,140754200223957),(652,135805055565988),(658,2435051291319650533380),(659,1153060607929049303),(660,1769950938648330244),(662,1121526064957112516),(663,1751958533056086060),(664,32040297616812779986280454),(665,3318039),(667,14093884491595690663998),(668,11474446833129337110590),(669,13023815693936053395461),(670,38388006967746293205024816),(671,3547445),(673,1335320),(674,3318025),(676,111225344864159682825822285),(677,3481873),(679,56494056015493839418056447216622551044),(680,4685720720192743718944),(683,3449113),(685,3514649),(686,3547417),(688,14093884496544566927422),(689,990909030104334517),(692,75264155684695099590377606),(696,14942340130748496445506),(698,1842030525603495980),(700,11252991316006586122306),(701,3416373),(702,1711498158918287452),(703,1108007568553975958),(707,3547447),(708,76171329727819428086202564),(715,3547457),(716,132506252263560),(717,1080987620258488526),(720,8449568151446926557316),(721,3318087),(722,2793793),(724,14610298737421724516418),(727,131406069620886),(730,117111143178387),(733,14093884496544566927454),(734,1121523316177797284),(735,120960574726291),(736,981902929958592674),(746,3579082725449997352992),(750,3416421),(751,136355616866513),(752,3481957),(753,3383655),(755,13245334264205454065726),(763,3481969),(768,1008886589873487968),(772,140754468937959),(773,3416445),(774,136349240836228),(775,127008694296791),(779,1121523316177813670),(784,9335065928322052685958),(788,125908377272456),(796,1085493419378909320),(804,633898146307475206246034358448),(806,14647012062339038109700),(826,13245334269153927553118),(836,140204712927445),(837,130305886814344),(839,13134969048988400787554),(840,227807264501402406704774324244),(879,4685909893919564873760),(880,13154451537),(884,38388006895683750760792096),(885,77380550699847784177729740),(886,1396149973036507155),(889,9408979024651468054709),(890,12987079838376621940768),(895,1144046262788145329),(903,981902380337037398),(913,122060220211335),(917,16913317990),(924,140754200477925),(929,2031669),(933,3383639),(934,3383607),(936,25691961310803128658108438),(939,1860056471401062422),(940,12655038443398636167190),(942,1139531666433941652),(943,1148539965200285846),(944,3383679),(945,123709488226454),(946,1098995421160833157),(947,117112082702469),(948,12282306612),(951,1148557009912496348),(952,34155954870289456265691158),(953,633902378470248625024578281678),(955,139104933036273),(956,140754200477909),(961,3416405),(963,1589840494832894014),(964,3514721),(969,1099002018432434381),(970,1253428),(971,14899929223),(974,210015244632123),(976,4685968442362444513312),(981,16980549716),(983,262470492037476332793191841836),(984,16980549684),(985,2064437),(986,136354408882380),(987,2292174757820739162940200808988716),(988,14093884491596093440062),(989,13758939272),(990,135254360342663),(992,9335178535359395651745),(995,38386973864499874327928857),(1003,1153054011731746992),(1006,139102516822221),(1009,1013430327111630998),(1010,1148541614467629206),(1011,9150693064279865262230),(1012,10200981528),(1016,14942159953224739758086),(1018,1396185707164639270),(1021,1441221703438303264),(1022,1396149973036736550),(1030,140754200461543),(1033,1099010815599329485),(1035,16912924726),(1039,13208440776058035019846),(1040,1531305793096949828),(1041,138553499295951),(1042,11363577184513824161817),(1043,154485544845344),(1044,12987016787981436035104),(1046,118210855485468),(1049,1035950524204638342),(1050,13023973324872827199510),(1052,136353871487108),(1053,1720444884831576111),(1062,118207567093831),(1063,16644120592),(1064,1148557009375428789),(1066,1148557009375109293),(1067,1117010918779699332),(1069,122408425186410819356295234),(1071,136349240860804),(1073,12986944723789791100945),(1075,2793783),(1076,1022438075987951764),(1077,118211795656837),(1078,114362967720069),(1080,135254360342735),(1081,1945608371512672288),(1083,1026937277233332422),(1087,936857587298787463),(1088,140204444647665),(1089,140202431144134),(1090,12544240884268098854917),(1091,1121513419298078868),(1092,76473782561672966145056988),(1093,9445872513900143747292),(1098,14429511775),(1100,1108003720128938134),(1102,1121527164602982497),(1103,1148557009912316094),(1104,125908847075538),(1105,29319919527921814218211350),(1107,67),(1108,1098999269653364869),(1109,1121517267790217349),(1110,3579051193653321211926),(1111,1261061223655587860),(1113,12544222866020157857817),(1115,1153054010859307228),(1118,140203236540623),(1119,130857387704535),(1120,125908377288852),(1122,127008023019656),(1123,127008962683044),(1124,129757741752484),(1125,1108003719927685270),(1126,1121518367436087446),(1128,139104933036257),(1129,1108007568553951367),(1132,1121530463808921815),(1136,139102651064525),(1137,14430101639),(1138,127006747459719),(1139,15101255815),(1140,125908376821907),(1143,1396185707164614678),(1144,1396185707164639254),(1145,11437553330685045284889),(1146,38387453493361538668937248),(1148,1085493418707820751),(1149,125908847091925),(1150,1108007568822427798),(1151,1099008066820137156),(1152,132506252247176),(1155,1076486769141743812),(1157,15237433991081979469849),(1158,125908511531156),(1161,1153060609405649116),(1162,9445872513350589186261),(1164,1121517267924459668),(1165,123314344747336099095494722),(1166,139104932995287),(1169,120960574496901),(1170,990909029970133125),(1175,224857241853998),(1176,4685968444013389733913),(1181,1720444884832075831),(1187,222108462784558),(1188,1376381),(1192,1143983581094977621),(1195,136349643087893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714383,get4 s2714383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb0c044806d0d51 0x194434e803d1262 0x7540eb80010c46 0x25c1d380bb086a) (w 0x9c408e80410086 0x20340ea805900b6 0xf606e80610956 0x16fc01e822b0ad1)) (q (w 0x40dc81d50096 0xf412d8078807b 0x11c00285bf0096 0x75400081b907f6) (w 0x540c2400585a6 0x31c08580f8807b 0xf600c803c8087 0x51a023c43b11e9))) (q (q (w 0xcf4451404b802a 0x3c4071405986da 0x1004169405b8aa6 0x654231820a80db) (w 0xeac3fd8537032e 0x42c10386f51052 0x18542e7858f114e 0x1e63c383a480ef)) (q (w 0x1406ec1f3087d 0x3de08a80e881e3 0x3e608183450909 0x185c0a6842b0295) (w 0x40dc82af08a6 0xbf2089c005035e 0xd8401e411590ce 0x7cc32e411986b2)))) (q (q (q (w 0x117c230868e823b 0x176c2a8826f0786 0x1d5c09a814f117e 0xcec0ed836b086a) (w 0x85c2718321017a 0xf840f98669105a 0x1840cf81b90976 0x1444044811d05ce)) (q (w 0x6bc04082a10c12 0x40eb800501be 0x49e0f9865a80c3 0x302030c00500c2) (w 0x1403086090a3a 0x1804047813c80c3 0x4641f583cf04c2 0xb9c1e381c503b6))) (q (q (w 0x182428e81330e32 0x75c06f80010372 0xa840068005035e 0x19840f98004811f) (w 0x80c462870e8267 0x8ec0af83ff0226 0x140d78081118e 0x10b41e381d701be)) (q (w 0x23c099889d03b6 0x75c06f80010372 0x1bda047c005035e 0x6bc15080810316) (w 0x8540eb80df000a 0x1bec20486f9113a 0x185a099c061011e 0x4cc12e82ab04be))))) (q (q (q (q (w 0x102437c81db113a 0x18404786f70df6 0x6bc04080010372 0x1860eb80df000a) (w 0x4d40df822d0229 0x185c16e80bd0b7a 0x9740e285af0226 0xf1c03080a5033e)) (q (w 0x40dc81db085a 0x75c06f8005035e 0xa8410a889d0316 0x14c40bb817e811f) (w 0x3da089c3e1026a 0x16140cc857b0ab6 0x44c3fe85510b02 0x1d440f580bf0186))) (q (q (w 0x1c44085820703e2 0x854044808f0e1a 0x67c45384bb078e 0x37c0d780810002) (w 0x18400280a50542 0xbd4078408f83ae 0x31404f40f180c2 0x3c404782f50542)) (q (w 0x2241038751017a 0x75c08586090a22 0x60308001000a 0x102400080c10009) (w 0x404980048003 0x1610a80928003 0xdda030c1d505a6 0x69c095408983c2)))) (q (q (q (w 0x23e1c383e506f6 0x18ac088838b0341 0x13f430e8597020e 0x1c2c3688207086e) (w 0xdac38887170c7a 0x3161ae84ee813f 0x1c1c103853911e5 0x1c0436786fd0c76)) (q (w 0x12f404f8039018a 0x76426682d30926 0x129428e81cf03aa 0xdac03080010112) (w 0x240421482448113 0x2402f88891116 0xab42268263075e 0x124c24a80c50246))) (q (q (w 0x4252891d099a 0xe0c00a409f8a42 0x11ec0c38432818b 0x31411b82950472) (w 0x402f89010b32 0x22404f82d70a42 0xe0c00c40c580c2 0x116c14a8161044a)) (q (w 0x10540aa87d70422 0x314419859904d6 0x236416b80610002 0x1f5a062c0890a42) (w 0xab4158859902aa 0x22429080c501e3 0x5742088210818b 0x1bac21980f7830e)))))) (q (q (q (q (q (w 0x241a089c2d710ee 0x61c10882950712 0x31425381130866 0x40308521013e) (w 0x2402089c08905ae 0xb5c23c823902aa 0x61c0898648822b 0x314253811508b6)) (q (w 0xb5c290800101e2 0x3160308089013e 0x18e408a80f708b5 0x20cc156879300be) (w 0x1de428682f1092e 0x404f80c50952 0x186044852100c2 0xc7a044c51d01e9))) (q (q (w 0x37204fc2ef01aa 0x129428e84cd097a 0x24a062c2190126 0xbac07040dd91a2) (w 0x8ec1d188a104e6 0xa6c45b803c81c3 0x14741ae808902c6 0x18406281e106ee)) (q (w 0x8dc1cd81ac80c3 0x1edc47a40c585a2 0x3c610384370376 0xd64257802f0611) (w 0x4ec1c940f589ae 0x6540cb81df02b6 0x157410e88f10382 0x194207bc5970b0e)))) (q (q (q (w 0x4ec09c855b0726 0x11f40de83f10b0a 0x3dc30e893b0902 0x36c34a821b0666) (w 0x91c35286970216 0x10dc28e869f017a 0x4351851b0d52 0x3de35685110d5e)) (q (w 0x3de07b80cf0c65 0x98a089c2e305a5 0x17640b6411587a2 0x10dc2a9855d0bc6) (w 0x4ae1ac83268247 0xc72099c2510565 0x5a41e9413781aa 0x4355413b883e))) (q (q (w 0xb5420c413d8d46 0x52e0e682d2828f 0x18ca0a6c397049d 0x6dc169414f8f2a) (w 0x2d60d780b482ab 0xb4a056c0ad05a5 0x6d416940b38166 0x57625582d282b7)) (q (w 0xb4a0afc4b705a5 0x4a41694161896a 0x58e0d781dc8253 0xb4a098c1af0261) (w 0x1bcc16940b18162 0x5de42a82d282d3 0xb4a0bfc76705a5 0x2144169418390d6))))) (q (q (q (q (w 0x61e0d781b0830b 0x202097c12f05a5 0x6bc1514081835e 0x1460d780508313) (w 0xb4a0cbc5bf05a5 0x16d416941a18ac6 0x5060d78140834f 0xb4a018c1af0061)) (q (w 0x6bc2d041a38346 0x6be20e82d28353 0x8417e84871049 0x437e41b18046) (w 0x10dc11941b58e06 0x6542a841b7878a 0x14ec41441398272 0x3c41ba885b1236))) (q (q (w 0x251c0f5892f07be 0x1b7c05f80c303e2 0x145404740f18ea2 0x7ec335408f8326) (w 0x6e603089488327 0x22f20ddc2c70b35 0x95c263831b093a 0x6fe25488d8837b)) (q (w 0x7060e3845d0079 0x71612c887f1131 0x248c0558543044d 0x150c13c41c781be) (w 0x72606f89230156 0xe242bf848f0311 0x122c0e281c90342 0xb3c11a82e70f26)))) (q (q (q (w 0xbc00c41c588ca 0x2d43b1831d002e 0x122c24988a90312 0x183200bc1c505ce) (w 0x52017c095037e 0x72612c87630fc6 0x641c0801711f9 0x440cb80850ec6)) (q (w 0x60c0174011838a 0x22ac0b1401791ce 0xb9c0088017016a 0x3ac1374011828a) (w 0x59c0e382251132 0x2ac49181c505ce 0x72200bc0df0a86 0x122c182822501a2))) (q (q (w 0x248c0558543002e 0x440e282e701be 0x8f448c860c8023 0xc242458167060e) (w 0x5e0e282e70022 0xe0447e808d0669 0x123424c80170032 0x71400883090916)) (q (w 0x11b400c401185ce 0x5e008835b06aa 0xc0c13687230935 0xc2c11e8456805f) (w 0x17041c28469005e 0xb9c006803d0376 0x5c008835b06aa 0xbc3b2827c810b))))))) (q (q (q (q (q (q (w 0x1a34128846905ce 0xb5c00b801111ce 0xbe1c28085037e 0x4c00782270921) (w 0x21416b802f002a 0x441aa835b002e 0xd5c1af85c08023 0x136c1c785048027)) (q (w 0xe401540178986 0x216252876e805f 0x221c01681750261 0x125424b85190a5a) (w 0x1b608e806c811b 0xf52055c12907b5 0x18c31440d18bc2 0xd9a075c8e90236))) (q (q (w 0xa9c025411d851e 0x12cc1eb826f0522 0x18c174849d0476 0x18e07588e90236) (w 0xcac19780ed01f5 0xa9c0268049007a 0x2bc47480951182 0x18c450828f0966)) (q (w 0x23a404a805d04de 0x8ec03184b3015e 0x23a404a805d04e6 0x18c25980af0476) (w 0x9ac02e82268093 0x3b408a404d84e6 0xcbc19588e51182 0x134164828f002a)))) (q (q (q (w 0x46c47484b3015e 0x9bc12c80631142 0x17611d804900ba 0x9bc1b38069030d) (w 0x17411382810456 0x124026828f05ae 0x18c05888a1015e 0x8ec259811b11d2)) (q (w 0xa2c21180d28093 0x54c222404d86ce 0x11c43bc842480bb 0x18c0a988c880c7) (w 0x256036871280c7 0x1ac02e849500c5 0xba41ac88c1004e 0xb5c16d82c9009a))) (q (q (w 0x8ec137826b051e 0x80c026405d8092 0x18e47c823b11c2 0x1092035c1510261) (w 0x9cc1ed84710a1a 0x243411d8027005a 0x9c1f78424804f 0x4c2013c90d0236)) (q (w 0x6b44408483018a 0x6b41398029084a 0x9c1958367023a 0x12cc008825700c6) (w 0x11da008c05d0476 0xabc1a6817100d6 0xf3404085df005a 0x109410181fd0846))))) (q (q (q (q (w 0x124323805d0476 0x1092013c0110e26 0x9e11d8027027e 0x184290808d0ef1) (w 0x146c23a402d8476 0xabc01688230846 0x41a6826304d2 0x8ec02e8011004e)) (q (w 0x204c31c83668023 0x7f40d4849d00be 0x2401881411182 0x12411d84b30022) (w 0xbac1b280b48023 0x441828307093a 0x46024823b0966 0x9e00a82c904a9))) (q (q (w 0x9ac0d082d70099 0x89c13c827d0452 0x8ec00881a70236 0x9c168838c805b) (w 0x4bc24e817e804f 0x8ec013802c809b 0xf6a013c011009a 0xb6266847102b6)) (q (w 0x1aac0558473035d 0x12540168045009e 0x46c0268281071a 0x9c17488c1034e) (w 0xb6259823b0022 0x1a7a022c0ff01f5 0x114074855d10e6 0x10401f82b70c66)))) (q (q (q (w 0xb4137805300be 0x230404b83a30092 0x684197832b066e 0x9c140838d05d2) (w 0x440d3811b009a 0x56c222402d8476 0x9c17488c1005a 0xba402540118022)) (q (w 0x1da4355402785d6 0xfe024819c805b 0x19409481a310bd 0x1063a184b30d56) (w 0x1162ca85d90419 0x6bc05984030c19 0x10c40b981550346 0xc34306404b852e))) (q (q (w 0xf340aa81a30166 0x2ac222849f0096 0x4411d84b30252 0x112025c6ab0082) (w 0x1dc402c855b0aba 0x1bbc36c80c7031e 0x1ca401686470e5e 0x25c0ad866b118e)) (q (w 0x23ec3898049007e 0x4600887350096 0x21a435581290889 0x46025823b0022) (w 0x12c00880e10e39 0x463a180410236 0x52a016c1f3029d 0x6ac107403f83e6)))))) (q (q (q (q (q (w 0x10610986ab113e 0x532022c30f041d 0x3d418d40498722 0x21c43de8049007a) (w 0xb9c33987770fba 0x12607e86ab097a 0x12e3558521116d 0x22402581bb0771)) (q (w 0x25241bb851d06ba 0x85407e404b8d56 0x654092404d8d56 0x15c40fb81ed080e) (w 0x4142e683a90572 0xf9c01f8694809f 0x12434e80010d46 0x7cc3ca403f8d56))) (q (q (w 0x1abc01f802c80bb 0x1944025869f009a 0x1f0424988d0805b 0xd7409581bb0782) (w 0x117401684a90a3a 0x174328404b8d56 0xf9c02ec633009b 0x12434e80010d46)) (q (w 0x12c34f86950d56 0xb41b0820e8097 0x1aac02586af010a 0xfc02086ae8097) (w 0x12c35582410ca2 0xbac4928228807f 0x93c01887dd1066 0x12400086730a0e)))) (q (q (q (w 0xd74355851d005a 0x7440a5812b0376 0xfc34f851d049a 0x117435584a90096) (w 0xf9c02286ae8063 0x1a7435580010d46 0xc4354802d0092 0xd744898776805b)) (q (w 0x12a434a802d0d3e 0x1aac01886a90a36 0x1ddc25f804d0c66 0x3f435580310d52) (w 0x11f42f181e4805b 0x86c06d81ff0b76 0x1a7427a843709fa 0x13f40d2821a8063))) (q (q (w 0xfe355843709ea 0x1bd4414804f0ca1 0x1a6c34b86a50216 0x147439c4041805a) (w 0x1ab434e86ab097a 0x2524016869b005e 0x114020869e808b 0x186c3b0878900ba)) (q (w 0x146c278403f807e 0x1aa4355804181fa 0x1dbc07e403f807e 0xfc35786ab094e) (w 0x1261c4869c807f 0x22da01fc03f0279 0x3dc18d404b8a3e 0x2524026c4bd063e))))) (q (q (q (q (w 0x1ce401f836b093a 0xefa027c6ab097a 0xc7c4698051025e 0x104354803f06d6) (w 0x14602786ab097a 0x1c42c4802909d9 0x1a2a030c23f094e 0x1841ee85c10052)) (q (w 0x2254114823f0a5a 0x13c02882ef05da 0x19cc35584a70082 0x3f2014c03f06d6) (w 0xa601680290962 0x22cc026822d11fd 0x1dc03c878306d6 0x133435484e9086e))) (q (q (w 0x425e891d0d46 0x1a9434a821b0d56 0x194408584f5066e 0x12b4258869b09c2) (w 0xb41cf802904f6 0x88a014c6ab034a 0x17201fc2ff050a 0x20840aa40298052)) (q (w 0x3f428883288083 0xa601486af0d56 0xb434d803901f9 0xa4022869e8073) (w 0x11648e80fc8053 0xdd42a4813b0f5d 0x17dc054879d06de 0x165c2f187610062)))) (q (q (q (w 0x1a942ec85cd0ba6 0x1a8420283c50d2e 0x4f2018c4370052 0x1aa401486a1080a) (w 0x173c2ee8030809b 0x28408086908063 0x13e017834f05be 0x1142024c0390091)) (q (w 0x6ec02483b90026 0x6e4356851d01ae 0x12601c869d0ce6 0x6dc21c85a3080d) (w 0xc7414c80bd0666 0xf141dc801306a6 0x35c0dd8389086e 0x1abc4a486ad0a3a))) (q (q (w 0xa435086730d4a 0x13435480010d46 0x1a5432880390d3a 0x23c07e40498092) (w 0x401c869d0092 0x1dcc1b1876e8093 0x4288827f094a 0xe434e8399097a)) (q (w 0xfb2028c02d01fa 0xb435781f307ea 0x1e0c0bc405d8ca2 0x1cc03b812300c3) (w 0xe434b86a50c66 0x13401486a1078a 0x414016869b068a 0x435186950ca2)))))))) (q (q (q (q (q (q (q (w 0x1a7c354805d06ea 0x1e5402480510d5e 0x182028c65103e6 0xe9409185e506ea) (w 0x744319807302da 0x19c35784370062 0xe434e86970d4a 0x1a8400086a3078a)) (q (w 0x3f402686a90052 0x414016869b068a 0x14432880490d3e 0xa601c869d008a) (w 0x1aaa016c35706a5 0x19d440f40298052 0xe606885b68063 0x110a022c7690051))) (q (q (w 0x864014404984ae 0x14623384f8809b 0x67c09c820701e1 0x50c014405d8216) (w 0x18e094802880c3 0xa2033c0110e49 0x73c014406b83b2 0x238407a85c080e3)) (q (w 0x74a039c25905ce 0xe5401e407789aa 0x55c0144079871e 0x22616b81ba8103) (w 0x6f2046c4a50625 0x22c0774097872a 0x2a608d83bc8117 0x6c2055c10b0291)))) (q (q (q (w 0x1a401440a38146 0x17e02f802880d3 0x3e2014c0650051 0x6c02640658142) (w 0x20ec21e401b8c1a 0x8144138276815f 0x8dc24a87e68163 0xc7a062c3db07b2)) (q (w 0x20e406287b50916 0x3161ed8237047e 0x23640ae81f50119 0xd4420a801a811b) (w 0x7a41e3818b0556 0x2ea068c257098e 0xdfa05dc25b00c2 0x34e3b087b9109a))) (q (q (w 0x207a06bc0bd11dd 0x2334123836b0bce 0x20206dc4bd1132 0x20940c881350242) (w 0x161c29f87fb0fea 0x1da070c19f0b2e 0xd5c0e040778f62 0xe1416640eb86be)) (q (w 0x3be146833e81db 0x6400a800f0035 0x560538274801f 0x3a00cc4a102a9) (w 0x29e09980cf08b2 0xf64116849f0081 0xc92020c16107b6 0x96406c80b70032))))) (q (q (q (q (w 0x2de08182f88033 0x220c04b87bb0079 0x8a201ec25700d2 0x1f940b782ef006e) (w 0xde30782570092 0x144c03b8017001d 0x184040401787d2 0x26c05f88ae8093)) (q (w 0xc6a03bc8a707be 0x130c470807900e6 0x3a03cc00d05ce 0x2544383408186b2) (w 0x102c49d844e812f 0xdd4023409b881e 0x1e8415c8014808f 0x33e0f582f311ea))) (q (q (w 0x36636c82150db9 0x19342bd87830145 0xda405580b10b1e 0x15c42d480150f5e) (w 0x7ac1a083391236 0x5608581f1014a 0xce400a8375019d 0x56103810b0682)) (q (w 0x22a43da807310ad 0x1eac00682e711c2 0x101403340ab8e06 0xd1405540678e52) (w 0x1952055c3370cd6 0x1ac317801500e2 0xd1432b86650cd2 0xcdc48e8085012e)))) (q (q (q (w 0x22a00ac0ab024e 0x23ec042c00f0792 0x62405a88cb11c2 0x2464455806b05ce) (w 0x12f4252801505ce 0x1ecc19b80ab0002 0x22e1c8800e802b 0x232c47d82350109)) (q (w 0x22ac2548189016a 0x417382611232 0x23441bb4085897a 0x540fa80c1097a) (w 0x25e23f8560802b 0x51c29380ed001d 0x543a1400f8a3e 0x2ae0fd873a802b))) (q (q (w 0xc92028c43700a1 0xe92058c2ef01aa 0x17640ac882910b6 0x2d62ad855d0b2a) (w 0x15c3c185cf0211 0x14cc06680030106 0x153a001c0350a8a 0x163c2bd87830146)) (q (w 0x11ac01a800302b2 0x29408580b501d2 0xeac17080e48007 0x176417d8829074a) (w 0xd62aa855d0f06 0x8a202bc00d0c41 0x340894083801a 0x2d600685c08147)))))) (q (q (q (q (q (w 0x6ca009c00d0025 0x3403940cd801a 0x36006803680e7 0x1e0c3b0809705f5) (w 0xa4a01bc5550aa6 0x21b430640138026 0xc8c053809f05a2 0x1a603484c30732)) (q (w 0x91c05e8333103d 0x12f4103832101b6 0x143204bc43705ce 0xaa4198409f8a46) (w 0x80c08c80a9016a 0xb9c3ee823b11f6 0x40f98662814f 0x109c03940a98e86))) (q (q (w 0x25c3ee80a70642 0x49c21b84bd05ce 0x38430e40738e86 0x3a402e80530136) (w 0x229c08580a5006e 0x5403987e9040e 0x21c408c8084806f 0x139a029c2e7097a)) (q (w 0x24c06080a9006e 0xc36740378e86 0x229c36980530007 0x5403881cb01b2) (w 0x14e188844f0e86 0x18dc36e80030da5 0x14c04f8071114e 0x1d0c1888037089e)))) (q (q (q (w 0x1d0c25e80dd002a 0xc0f986688007 0x20a001c743000a 0x1ac001401585de) (w 0x247404940038e86 0xc2001c7430006 0xc6267824906f2 0xdcc38e835d068d)) (q (w 0xd74025403786d6 0x47c065404b825a 0x2452025c12d0096 0x143374053894a) (w 0x4331865507ce 0x1ac317400580e2 0x19743a180050e86 0x1606081f30006))) (q (q (w 0xbc1f1851d00a5 0xc1bb843f0cba 0x7d40f980050e86 0xa402f801a8007) (w 0x7600e801a800b 0x202007c35d001d 0xbbc002405386c2 0x2241c4831b04e2)) (q (w 0x17612b84c70c1e 0x342035c3970115 0x4dc00d400b8016 0x8f405a839711c6) (w 0x1d74185835900a6 0x1c647084af05ce 0x132022c0030089 0xd24220404d8006))))) (q (q (q (q (w 0x31c0c780f30ab6 0x13400840738216 0xc3ca86468023 0x20e00187948103) (w 0x1e0c305857d0081 0xafc08b40418006 0xd0c49d817b015e 0x16042e786150ff6)) (q (w 0x1b7c1ba80410b1e 0x81c0f781f90dd2 0xc26780630216 0xcfc24e80c48083) (w 0x18c020873b0846 0x1c4c39780110e06 0xd1400187350086 0x2aa020c0110e06))) (q (q (w 0x1cd4020873d021e 0x20433588a70db2 0x22cc2d283188083 0x149429d80231052) (w 0x82407480bf0186 0xc62011c3450216 0x15742ca85d91052 0x8e08580230ab6)) (q (w 0x43401182b9008d 0x1b7c3358957068a 0x1c0c06f810b040e 0xc7a021c72f0022) (w 0x5425140478942 0x560018161025e 0x11c00a849d0ebd 0xe64261873b09aa)))) (q (q (q (w 0x44381802f0e26 0xa411f86e0802b 0xa605e883901e6 0xe6401480190029) (w 0x58401787130986 0xd1406f895700c6 0xc00887030cd6 0x42c39e866b03f6)) (q (w 0x1b6404088a70086 0x1b200ac04d0082 0xc0564019805e 0x10600180b28053) (w 0x57a021c00302b5 0xc0b440478006 0x216001817680db 0x60a044c0030145))) (q (q (w 0xc0c2408b8006 0x25e00181968127 0x18a003c003000d 0xc00b40638006) (w 0x20c02686468007 0x20e026871c802f 0x147c077409b802a 0x26c20b873b00c6)) (q (w 0x26c20b819280c7 0x13c335406380c6 0x1343818713009f 0x18e00b80630022) (w 0x18c04fc04d0e69 0x28e02686d880c7 0x35c069406380c6 0xb2052c2070e9a))))))) (q (q (q (q (q (q (w 0x6440c6811100ea 0x41c3fd884f0c5a 0x1f2016c0df033a 0x1fa03ac2bb054a) (w 0x1d40f3806f0582 0x1bc02a821e80df 0x3ac0c6862d0332 0x23bc05e80c30ec6)) (q (w 0x1ee4240847f09a2 0x1e0c2a586ed0ac2 0x163c2c9874d0ec2 0x19ac4ab819d0b1a) (w 0xc4439d8207005a 0x1ca40c9872f01be 0x229c00883cb0e06 0x26c0268063002a))) (q (q (w 0x18c22e800b002e 0x1c0a005c09b09ea 0x4b202ac011009a 0x2c0c9802b0032) (w 0x2e02680550022 0x23c00cc1930055 0x1cf4006806308ba 0x1c4c00a871d0016)) (q (w 0x5602780808017 0x13400887030016 0xeaa005c0450146 0x154c2d985cd007e) (w 0x1402180488023 0x11c04b83090036 0x22c3cb801a800b 0x1c4470802900d6)))) (q (q (q (w 0xfe38987030032 0x6e01480410035 0xea410e807b01cd 0x1d5c41a858d0aa6) (w 0x218a014c10b040e 0x101c3d783df0a76 0x1061a2810b03da 0x1ebc061822f1159)) (q (w 0x1060fb81ed0082 0x1e0c2ab878900c9 0x10e2c785910b2a 0x1042bb80230335) (w 0x10c10e817b0a5e 0x1d8437681ed03ee 0x1f1c1ba80110e9a 0x1b7c3358957068a))) (q (q (w 0x81c04080df0216 0x1b6439787250e3a 0x11400588a7007e 0x2c3924011809a) (w 0x60414f85788047 0x1d641d4819b050e 0xa40b5817d106a 0x21c49882070216)) (q (w 0x31c45383730e5e 0x1b62014c0110102 0x134014803f808a 0x21c0e189308053) (w 0x441b9810b018e 0xfc04082070052 0x22da008c083009a 0x3c28f82d70026))))) (q (q (q (q (w 0x134392400f8016 0xe2400740138016 0x6e00d8056801f 0x254008800f0055) (w 0x254008808d0326 0x12c00c400f813e 0x134008800f0622 0x5a007c04d0e6a)) (q (w 0x3c008802b005a 0x1d8421780a48053 0x81c00780290b1a 0xb602e87288053) (w 0xa636c80110052 0x4401484050059 0x64c0058725001e 0xa604a804d008a))) (q (q (w 0x6643ab80370c59 0xdf407184490aa6 0x10dc1e283330872 0x81c3978013114e) (w 0x3c0ce866b018e 0x1b6400d803301be 0x12016c0110052 0x1eec15580270dfe)) (q (w 0x13d412d80bb04e2 0x17c004800f08ba 0x1ca4033802c800b 0x3c026801b000a) (w 0x1600b801106ba 0xf4c2d880250a51 0x177416280c90122 0x18540cc84210b0e)))) (q (q (q (w 0x24ec29e80510c3a 0x133c008839f040e 0xf1421b80310836 0xa400780b90496) (w 0x4600280188013 0xac39584050011 0x440008817001e 0x600988a7000a)) (q (w 0xa4188812d0031 0x104a000c04d0002 0x11400040058442 0x33402980928003) (w 0x1cea004c513010a 0x439e871300da 0x22140108038801f 0x3a406180770462))) (q (q (w 0xd1418b80350412 0x1cbc453866b0142 0x42c38184050db2 0x1cd41f0808f0e3a) (w 0x8c00b800f0112 0x4389873d0e76 0x44021866a8023 0xf84044808f0e3a)) (q (w 0x1cf439780170046 0x3c38187130e76 0x2439e400f8002 0x460008311025a) (w 0xc643f882bd00e5 0x1a009c10b062e 0x82400f82f90132 0x16442ca85570f12)))))) (q (q (q (q (w 0xec33580590026 0x1cbc453810b0ee2 0x1cd420280c7005e 0x5c36c873b0022) (w 0x1c72003c023001e 0x4b439e80070d12 0x439d800f0622 0x1cf2003c0450326)) (q (w 0x4323871300d2 0x1c01e8728801f 0x3c323873d0e26 0xc00c400f8002) (w 0x1cf40038729088e 0x72001c0010e26 0x30c1fe807700c2 0xe640588209017a))) (q (q (w 0xd140218317006a 0x340da871d12ae 0x1cbc453825700f2 0x1ca426086d90e4a) (w 0x1cd4389873d000e 0x37c0ce866b0006 0x1cec0058001001e 0x2400c40038326)) (q (w 0x16a004c0010e7a 0x1032005c0c71216 0x17342c3855d0e96 0x272006c0c70bb2) (w 0x7dc2ba400f82ca 0x814100800d062a 0x1ca005c10b0016 0xe841b88319001e)))) (q (q (q (w 0x31c02c83490016 0x814485400b8216 0x42c1d285cd001a 0x17540ca800c801f) (w 0x12008c10b0756 0xaf418c858d02ca 0x42c06380590022 0x101a002c00f06e2)) (q (w 0x81400680b70ae2 0x2c0078371000a 0x19ac02c80ab09c2 0x42c06380070e5e) (w 0xc04080090e6a 0x6d2002c8a70db2 0xc0408005009e 0x2aa002c0070db2))) (q (w 0x1c7439e866b0d12 0x1b62000c001000a 0x1c00081b5002a 0x2680450006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h32 h44 h58 h59 h64 h78 h79 h92 h100 h108 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714383 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1554 32),(R Z2645 u116 116),Z3854⟩,⟨Z404,(R u101 Z1898 101),(R u57 Z2925 57),Z4000⟩,⟨(R u32 Z789 32),Z2148,Z3246,Z4120⟩,⟨(R u21 Z1142 21),Z2409,Z3574,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z38 1),(R u37 (R u1 Z1672 1) 37),Z2770,Z3899⟩,⟨Z472,(R u37 Z1969 37),(R u121 Z2944 121),(R Z4026 u20 20)⟩,⟨Z883,(R Z2220 u108 108),Z3307,Z4140⟩,⟨(R u57 Z1245 57),Z2437,Z3647,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z116 65),Z1755,Z2824,Z3934⟩,⟨Z516,Z2027,(R u121 Z3036 121),Z4044⟩,⟨Z971,Z2340,Z3341,Z971⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2487 u108 108),Z3721,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z180 100),Z1811,Z2866,(R Z3953 u78 78)⟩,⟨(R Z586 u28 28),(R u57 Z2070 57),Z3158,Z4083⟩,⟨(R u85 Z1065 85),Z2372,Z3488,(R u85 Z1065 85)⟩,⟨(R u30 (R u21 Z1452 21) 30),Z2594,Z3780,(R u30 (R u21 Z1452 21) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1562 32),(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨(R u65 Z440 65),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4010⟩,⟨Z795,(R Z2166 u108 108),Z3260,Z4124⟩,⟨(R u85 Z1166 85),(R u79 Z2415 79),Z3602,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1703 65) 101),Z2793,Z3905⟩,⟨Z484,(R u101 Z1986 101),(R u121 Z2975 121),(R Z4030 u20 20)⟩,⟨Z924,(R u37 Z2287 37),Z3319,(R Z4151 u60 60)⟩,⟨(R u121 Z1271 121),(R (R Z2460 u44 44) u64 64),Z3665,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1782,Z2838,Z3938⟩,⟨Z528,(R u100 Z2043 100),(R u121 Z3040 121),Z4048⟩,⟨Z982,Z2344,Z3390,Z982⟩,⟨Z1393,Z2537,Z3752,Z1393⟩⟩,⟨⟨(R u100 Z187 100),(R u100 Z1851 100),(R Z2881 u64 64),(R Z3957 u78 78)⟩,⟨(R (R Z591 u28 28) u44 44),(R u121 Z2096 121),Z3198,Z4088⟩,⟨(R u21 Z1077 21),(R Z2381 u78 78),Z3506,(R u21 Z1077 21)⟩,⟨(R Z1496 u94 94),(R Z2615 u59 59),Z3789,(R Z1496 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1597,(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨(R u65 Z447 65),(R u101 Z1934 101),(R u121 Z2933 121),Z4016⟩,⟨(R u79 Z812 79),Z2170,Z3291,Z4129⟩,⟨Z1182,(R u79 Z2421 79),Z3616,Z1182⟩⟩,⟨⟨Z87,Z1732,Z2803,Z3921⟩,⟨Z501,(R u101 Z1998 101),(R u121 Z2979 121),Z4034⟩,⟨Z930,(R u101 Z2316 101),Z3325,(R Z4157 u60 60)⟩,⟨(R u30 Z1293 30),Z2469,Z3690,(R u30 Z1293 30)⟩⟩,⟨⟨Z139,(R u100 Z1796 100),Z2849,(R (R Z3943 u20 20) u78 78)⟩,⟨Z547,(R u100 Z2049 100),(R u57 Z3117 57),Z4055⟩,⟨Z1027,Z2353,Z3428,Z1027⟩,⟨(R u92 Z1430 92),(R Z2562 u58 58),Z3760,(R u92 Z1430 92)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2899,(R Z3981 u20 20)⟩,⟨(R u30 Z690 30),(R u121 Z2109 121),(R Z3208 u94 94),(R Z4098 u60 60)⟩,⟨(R u85 Z1103 85),Z2387,Z3522,(R u85 Z1103 85)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z2620 u59 59),Z3823,(R u32 (R u30 Z1511 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u30 Z1608 30) 32),Z2753,Z3884⟩,⟨Z460,Z1958,(R u121 Z2939 121),(R Z4021 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2195 u44 44) u59 59),Z3296,Z4133⟩,⟨(R u32 Z1202 32),(R u79 Z2427 79),Z3620,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z1751 100),Z2813,Z3927⟩,⟨(R Z508 u78 78),Z2019,(R u121 Z3026 121),Z4040⟩,⟨Z954,Z2330,Z3331,Z4164⟩,⟨Z1341,(R Z2482 u108 108),Z3715,Z1341⟩⟩,⟨⟨Z173,(R u100 Z1800 100),Z2856,(R Z3948 u78 78)⟩,⟨(R u79 Z556 79),(R u100 Z2055 100),(R u121 Z3138 121),(R Z4062 u60 60)⟩,⟨(R u21 Z1044 21),Z2361,Z3436,(R u21 Z1044 21)⟩,⟨(R u92 Z1440 92),(R Z2589 u116 116),Z3764,(R u92 Z1440 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1890 101),(R Z2910 u116 116),Z3986⟩,⟨(R u79 Z767 79),(R (R Z2138 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),Z4115⟩,⟨(R u21 Z1130 21),Z2399,Z3551,(R u21 Z1130 21)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z2641 u116 116),Z3830,(R u32 (R u30 Z1515 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1557 32),Z2646,Z3861⟩,⟨(R u1 Z421 1),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57),Z4002⟩,⟨Z790,Z2161,Z3252,(R Z4121 u60 60)⟩,⟨(R u21 Z1143 21),(R u79 Z2412 79),Z3575,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1677 1) 37),Z2790,(R Z3900 u20 20)⟩,⟨Z474,(R u37 Z1972 37),(R u121 Z2945 121),(R Z4027 u20 20)⟩,⟨Z903,(R Z2221 u108 108),(R Z3314 u96 96),Z4143⟩,⟨(R u57 Z1248 57),Z2439,Z3649,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z117 65),Z1758,Z2829,Z3935⟩,⟨Z520,Z2031,(R u121 Z3037 121),Z4045⟩,⟨Z972,Z2341,Z3351,Z972⟩,⟨(R u92 Z1369 92),Z2488,Z3722,(R u92 Z1369 92)⟩⟩,⟨⟨(R u100 Z182 100),Z1817,Z2869,(R Z3954 u78 78)⟩,⟨(R (R Z588 u28 28) u44 44),(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z4084⟩,⟨(R u85 Z1066 85),(R Z2377 u78 78),Z3491,(R u85 Z1066 85)⟩,⟨(R u85 Z1487 85),Z2604,Z3784,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1566,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨(R u65 Z441 65),(R u37 Z1913 37),(R u121 Z2930 121),(R Z4011 u60 60)⟩,⟨(R u32 Z796 32),(R Z2167 u108 108),Z3261,Z4126⟩,⟨(R u85 Z1168 85),(R u79 Z2417 79),Z3613,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1704 65) 101),Z2794,Z3908⟩,⟨Z489,(R u101 Z1987 101),(R u121 Z2976 121),(R (R Z4031 u20 20) u60 60)⟩,⟨Z925,(R u101 Z2304 101),Z3321,Z4152⟩,⟨(R u121 Z1274 121),(R (R Z2461 u44 44) u64 64),Z3666,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1785,Z2839,Z3939⟩,⟨Z532,(R u100 Z2044 100),(R u121 Z3041 121),Z4049⟩,⟨Z983,Z2345,Z3395,Z983⟩,⟨(R u92 Z1422 92),Z2541,Z3756,(R u92 Z1422 92)⟩⟩,⟨⟨Z188,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2883 u64 64),(R (R Z3958 u60 60) u78 78)⟩,⟨Z593,(R u121 Z2100 121),Z3205,Z4090⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2382,Z3517,(R u30 (R u21 Z1078 21) 30)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z2616 u59 59),Z3791,(R u32 (R u30 Z1501 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u79 Z1598 79),(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨(R u65 Z450 65),(R u101 Z1936 101),(R u121 Z2935 121),(R Z4017 u20 20)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z2191 u44 44) u59 59),Z3292,(R Z4130 u60 60)⟩,⟨(R u32 Z1190 32),(R u79 Z2424 79),Z3617,(R u32 Z1190 32)⟩⟩,⟨⟨Z88,(R Z1735 u36 36),Z2804,(R Z3922 u20 20)⟩,⟨Z505,(R u101 Z2000 101),(R u121 Z2980 121),Z4036⟩,⟨Z932,(R u101 Z2320 101),Z3326,Z4160⟩,⟨(R (R Z1312 u28 28) u58 58),Z2471,Z3707,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z141,(R u100 Z1797 100),Z2851,(R Z3944 u78 78)⟩,⟨(R u79 Z550 79),(R u100 Z2050 100),(R u57 Z3118 57),Z4056⟩,⟨(R u92 Z1029 92),Z2354,Z3432,(R u92 Z1029 92)⟩,⟨(R u92 Z1434 92),(R Z2563 u58 58),Z3761,(R u92 Z1434 92)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2901,(R Z3982 u20 20)⟩,⟨Z693,Z2112,(R Z3210 u94 94),Z4100⟩,⟨(R u85 Z1106 85),Z2388,Z3524,(R u85 Z1106 85)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z2632,Z3825,(R u32 (R u30 Z1512 30) 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 (R u30 Z1609 30) 32),Z2764,Z3885⟩,⟨Z463,(R u37 Z1959 37),(R u121 Z2940 121),(R Z4023 u20 20)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2217 u108 108),Z3301,Z4136⟩,⟨(R Z1205 u20 20),(R u79 Z2428 79),Z3632,(R Z1205 u20 20)⟩⟩,⟨⟨(R u1 Z101 1),(R u100 Z1752 100),Z2814,Z3929⟩,⟨(R Z511 u78 78),Z2021,(R u121 Z3027 121),Z4041⟩,⟨Z956,Z2332,Z3333,(R Z4165 u60 60)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2483 u108 108),Z3716,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z1801 100),Z2858,(R Z3950 u78 78)⟩,⟨(R u79 Z557 79),(R u100 Z2056 100),(R u121 Z3143 121),Z4063⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2366,Z3437,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u92 Z1441 92) u96 96),(R Z2590 u116 116),Z3775,(R (R u92 Z1441 92) u96 96)⟩⟩,⟨⟨Z372,(R u101 Z1891 101),(R Z2911 u116 116),Z3992⟩,⟨(R u79 Z772 79),(R (R Z2140 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),Z4116⟩,⟨(R u21 Z1131 21),(R Z2404 u15 15),Z3564,(R u21 Z1131 21)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z2642 u116 116),Z3832,(R u32 (R u30 Z1516 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1558 32),Z2648,Z3866⟩,⟨(R u65 Z434 65),(R u37 Z1906 37),(R u57 Z2927 57),Z4004⟩,⟨(R u32 Z793 32),(R Z2164 u108 108),Z3258,Z4122⟩,⟨(R u21 Z1144 21),Z2413,Z3578,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u101 (R u65 Z1692 65) 101),Z2791,Z3901⟩,⟨Z475,(R u37 Z1973 37),(R u121 Z2973 121),(R Z4028 u20 20)⟩,⟨(R Z906 u20 20),Z2222,Z3317,(R Z4145 u60 60)⟩,⟨(R u57 Z1251 57),(R (R Z2458 u44 44) u64 64),Z3661,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1763,Z2832,Z3936⟩,⟨Z521,(R Z2033 u36 36),(R u121 Z3038 121),Z4046⟩,⟨Z980,Z2342,Z3357,Z980⟩,⟨(R u92 Z1372 92),(R u57 Z2490 57),Z3724,(R u92 Z1372 92)⟩⟩,⟨⟨(R u100 Z183 100),(R u100 Z1845 100),Z2878,(R Z3955 u78 78)⟩,⟨(R (R Z589 u28 28) u44 44),(R u57 Z2076 57),Z3186,Z4085⟩,⟨(R u85 Z1073 85),(R Z2378 u78 78),Z3500,(R u85 Z1073 85)⟩,⟨(R u85 Z1490 85),Z2610,Z3786,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1592,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨(R u65 Z443 65),(R u101 Z1932 101),(R u121 Z2931 121),(R Z4012 u60 60)⟩,⟨(R u32 Z797 32),Z2168,Z3262,Z4127⟩,⟨(R u85 Z1170 85),(R u79 Z2418 79),Z3614,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1712,Z2796,(R Z3915 u60 60)⟩,⟨Z495,(R u101 Z1995 101),(R u121 Z2977 121),(R Z4032 u20 20)⟩,⟨Z927,(R u101 Z2310 101),Z3322,Z4155⟩,⟨Z1282,Z2464,Z3668,Z1282⟩⟩,⟨⟨(R u65 Z129 65),(R Z1787 u36 36),Z2840,(R Z3941 u78 78)⟩,⟨(R Z538 u15 15),Z2045,(R (R Z3099 u108 108) u116 116),Z4052⟩,⟨(R u92 Z1017 92),Z2347,Z3417,(R u92 Z1017 92)⟩,⟨(R u92 Z1424 92),Z2557,Z3758,(R u92 Z1424 92)⟩⟩,⟨⟨Z247,(R (R u100 Z1866 100) u108 108),(R Z2885 u64 64),(R Z3959 u78 78)⟩,⟨(R u92 Z603 92),(R u121 Z2102 121),(R Z3206 u94 94),Z4096⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2383,Z3519,(R u30 (R u21 Z1081 21) 30)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z2618 u59 59),Z3792,(R u32 (R u30 Z1503 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u79 Z1599 79),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨Z455,(R u101 Z1937 101),(R u121 Z2936 121),(R Z4018 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2193 u44 44) u59 59),Z3293,Z4131⟩,⟨(R u32 Z1191 32),Z2425,Z3618,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u100 Z1749 100),Z2806,Z3923⟩,⟨(R Z506 u78 78),Z2009,(R u121 Z2981 121),Z4037⟩,⟨Z936,Z2325,Z3327,(R Z4162 u60 60)⟩,⟨(R u92 Z1328 92),Z2477,Z3708,(R u92 Z1328 92)⟩⟩,⟨⟨Z152,(R u100 Z1798 100),Z2853,(R Z3945 u78 78)⟩,⟨(R u79 Z551 79),Z2051,(R u121 Z3132 121),Z4059⟩,⟨(R u92 Z1032 92),Z2356,Z3433,(R u92 Z1032 92)⟩,⟨(R u92 Z1435 92),(R Z2565 u58 58),Z3762,(R u92 Z1435 92)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 (R Z1888 u5 5) 37),(R Z2906 u116 116),Z3983⟩,⟨(R u79 Z751 79),Z2117,Z3211,Z4102⟩,⟨(R u85 Z1109 85),Z2390,Z3525,(R u85 Z1109 85)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z2636,Z3826,(R u32 (R u30 Z1513 30) 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2765,Z3886⟩,⟨Z470,(R u37 Z1960 37),(R u121 Z2942 121),(R Z4024 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2218 u108 108),Z3302,(R Z4138 u60 60)⟩,⟨Z1235,Z2429,Z3637,Z1235⟩⟩,⟨⟨(R u1 Z104 1),(R u100 Z1753 100),Z2815,Z3930⟩,⟨Z512,Z2025,(R u121 Z3028 121),Z4042⟩,⟨(R Z957 u20 20),Z2333,Z3337,(R Z4166 u60 60)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2484 u108 108),Z3718,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z176 100),Z1808,Z2859,(R Z3951 u78 78)⟩,⟨Z562,Z2064,(R u121 Z3144 121),Z4064⟩,⟨(R u85 Z1060 85),Z2367,Z3439,(R u85 Z1060 85)⟩,⟨(R (R u92 Z1443 92) u96 96),(R Z2591 u116 116),Z3776,(R (R u92 Z1443 92) u96 96)⟩⟩,⟨⟨Z378,(R u101 Z1894 101),(R u57 Z2923 57),Z3996⟩,⟨(R u79 Z775 79),(R (R Z2141 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),Z4117⟩,⟨(R u21 Z1133 21),(R Z2406 u15 15),Z3570,(R u21 Z1133 21)⟩,⟨(R u30 Z1525 30),(R Z2643 u116 116),Z3833,(R u30 Z1525 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1560 32),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3868⟩,⟨(R u65 Z437 65),(R u37 Z1907 37),(R u57 Z2928 57),Z4008⟩,⟨(R u32 Z794 32),(R Z2165 u108 108),Z3259,Z4123⟩,⟨(R u85 Z1159 85),Z2414,Z3579,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1698 65) 101),Z2792,Z3902⟩,⟨Z478,(R u101 Z1985 101),(R u121 Z2974 121),(R Z4029 u20 20)⟩,⟨Z922,(R u37 Z2278 37),Z3318,Z4147⟩,⟨(R u121 Z1265 121),(R Z2459 u64 64),Z3663,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z126 65),Z1765,Z2837,(R Z3937 u60 60)⟩,⟨Z522,(R u100 Z2042 100),(R u121 Z3039 121),(R Z4047 u60 60)⟩,⟨Z981,Z2343,Z3359,Z981⟩,⟨(R u92 Z1375 92),(R u121 Z2516 121),Z3746,(R u92 Z1375 92)⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z1848 100),(R Z2880 u64 64),(R Z3956 u78 78)⟩,⟨(R (R Z590 u28 28) u44 44),(R u121 Z2093 121),Z3187,Z4086⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2379 u78 78),Z3501,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1493 85),Z2613,Z3787,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u79 Z1595 79),(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨(R u65 Z446 65),(R u101 Z1933 101),(R u121 Z2932 121),Z4014⟩,⟨(R u79 Z810 79),(R Z2169 u108 108),Z3263,Z4128⟩,⟨(R u85 Z1171 85),Z2420,Z3615,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1729,Z2797,(R Z3918 u78 78)⟩,⟨Z500,(R u101 Z1996 101),(R u121 Z2978 121),(R Z4033 u20 20)⟩,⟨Z929,(R u101 Z2311 101),Z3323,(R Z4156 u60 60)⟩,⟨Z1288,Z2465,Z3670,Z1288⟩⟩,⟨⟨(R u65 Z130 65),(R Z1788 u36 36),Z2841,(R Z3942 u78 78)⟩,⟨(R u79 Z545 79),(R u100 Z2048 100),(R u57 Z3106 57),Z4054⟩,⟨(R u92 Z1023 92),Z2348,Z3427,(R u92 Z1023 92)⟩,⟨(R u92 Z1429 92),Z2560,Z3759,(R u92 Z1429 92)⟩⟩,⟨⟨Z262,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2893,(R Z3960 u78 78)⟩,⟨Z618,(R u121 Z2106 121),(R Z3207 u94 94),(R Z4097 u60 60)⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2385,Z3521,(R u30 (R u21 Z1085 21) 30)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z2619 u59 59),Z3794,(R u32 (R u30 Z1504 30) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1601 u96 96),(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨Z459,(R u101 Z1939 101),(R u121 Z2937 121),(R Z4020 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2194 u44 44) u59 59),Z3295,Z4132⟩,⟨(R u32 Z1197 32),(R u79 Z2426 79),Z3619,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u100 Z1750 100),Z2811,Z3924⟩,⟨(R Z507 u78 78),Z2011,(R u121 Z2982 121),Z4039⟩,⟨Z953,Z2329,Z3328,Z4163⟩,⟨(R Z1339 u94 94),Z2481,Z3712,(R Z1339 u94 94)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u100 Z1799 100),Z2855,(R Z3947 u78 78)⟩,⟨Z554,(R u100 Z2054 100),(R u121 Z3137 121),Z4061⟩,⟨(R Z1038 u116 116),Z2358,Z3434,(R Z1038 u116 116)⟩,⟨(R u92 Z1436 92),(R Z2588 u116 116),Z3763,(R u92 Z1436 92)⟩⟩,⟨⟨Z336,(R u101 Z1889 101),(R Z2908 u116 116),Z3984⟩,⟨(R u79 Z756 79),Z2135,(R (R Z3232 u59 59) u64 64),Z4114⟩,⟨Z1129,Z2394,Z3545,Z1129⟩,⟨(R u32 (R u30 Z1514 30) 32),Z2639,Z3829,(R u32 (R u30 Z1514 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 (R u1 Z1666 1) 37),Z2766,(R Z3896 u78 78)⟩,⟨Z471,(R u37 Z1961 37),(R u121 Z2943 121),(R Z4025 u20 20)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2219 u108 108),Z3304,Z4139⟩,⟨(R u57 Z1239 57),Z2435,Z3645,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z115 65),(R u100 Z1754 100),Z2823,Z3931⟩,⟨Z515,Z2026,(R u121 Z3029 121),Z4043⟩,⟨(R Z959 u20 20),Z2336,Z3339,Z4167⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2486 u108 108),Z3719,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z177 100),Z1810,Z2863,(R Z3952 u78 78)⟩,⟨Z565,(R u57 Z2067 57),(R u121 Z3150 121),Z4082⟩,⟨(R u85 Z1062 85),Z2369,Z3452,(R u85 Z1062 85)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z2593 u116 116),Z3778,(R u30 (R u21 Z1449 21) 30)⟩⟩,⟨⟨Z379,(R u101 Z1895 101),(R u57 Z2924 57),Z3998⟩,⟨Z777,(R (R Z2143 u44 44) u58 58),Z3245,Z4119⟩,⟨(R u21 Z1140 21),(R Z2408 u15 15),Z3572,(R u21 Z1140 21)⟩,⟨Z1553,(R Z2644 u116 116),Z3841,Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
