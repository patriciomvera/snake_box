import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2715603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033262176) (lf 57349) (lf 57349)) (lf 11658630518499585720364) (lf 53332690051105) (lf 3490073)) (node (lf 12147925125) (lf 1613893) (lf 1941613) (lf 3195229)) (node (lf 810742502202318980) (lf 6376005711) (lf 1153054011731607728) (lf 98965710602256)) (node (lf 62126769446957) (lf 188022797295686) (lf 9445872510601273245884) (lf 12080300084))) (node (node (node (lf 10000343173) (lf 16644882534) (lf 10000343173) (lf 10000343173)) (lf 16980091061) (lf 9445746397715736690848) (lf 3375413)) (node (lf 12684894357) (lf 47834057990151) (lf 132507057627309) (lf 3457381)) (node (lf 96768366002312) (lf 53331750412305) (lf 1859795) (lf 12080021528)) (node (lf 132503030800529) (lf 53332555817045) (lf 141304359002305) (lf 126456722931776))) (node (node (node (lf 92918464454789) (lf 139654889193596) (lf 92918464454789) (lf 92918464454789)) (lf 17114341567) (lf 13134568226422339960868) (lf 3522881)) (node (lf 1318945) (lf 118761216065672) (lf 140203907735783) (lf 3375473)) (node (lf 4094042157) (lf 132505178579089) (lf 17181909236) (lf 12080021539)) (node (lf 1387141674136125476) (lf 14832853205) (lf 141303419248833) (lf 1925187))) (node (node (lf 6493974569610265067656) (lf 1441187618913386528) (lf 130857387704518) (lf 3211601)) (node (lf 417827) (lf 5436448837) (lf 62129722499121) (lf 3375485)) (node (lf 7449485359) (lf 1531274456545771588) (lf 16846119099) (lf 1597608)) (node (lf 8254890043) (lf 53332690001999) (lf 3416479) (lf 15772319828)))) (node (node (node (node (lf 286727) (lf 138553498501216) (lf 286727) (lf 286727)) (lf 139101174472891) (lf 1585320401457348640) (lf 3178789)) (node (lf 116560313360516) (lf 11953940561512599404548) (lf 68727060930637) (lf 3318163)) (node (lf 1324083581831888902) (lf 7449862223) (lf 1007667) (lf 9664380944)) (node (lf 97318524493969) (lf 16711950553) (lf 1720444884832075838) (lf 12080472116))) (node (node (node (lf 13221601413) (lf 16108052592) (lf 13221601413) (lf 13221601413)) (lf 69823350956091) (lf 15504023779) (lf 3506485)) (node (lf 990895282853200012) (lf 15503843527) (lf 9298240007368015970476) (lf 3408231)) (node (lf 483375) (lf 12396644407632502292496) (lf 16980582645) (lf 14227767320)) (node (lf 1466419) (lf 68725987057749) (lf 141304358904033) (lf 16644571200))) (node (node (lf 9731940485) (lf 1564847) (lf 1099004218327990436) (lf 3260741)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 140203907735727) (lf 3482023)) (node (lf 7315365933) (lf 132506252353681) (lf 2056315) (lf 14227767331)) (node (lf 1387141674136010772) (lf 15101305045) (lf 9482770506746634698944) (lf 16107724912))) (node (node (lf 7674638256168252850312) (lf 1153027620231151792) (lf 1071983720075411622) (lf 3424597)) (node (lf 55528894341157) (lf 7315497029) (lf 13577312605488510795824) (lf 3473789)) (node (lf 11879702695) (lf 1531274456545656852) (lf 1711436586065690684) (lf 15302197348)) (node (lf 12685107355) (lf 69825364418639) (lf 3383707) (lf 139652204838996)))) (node (node (node (node (lf 1089541) (lf 15772450916) (lf 1089541) (lf 1089541)) (lf 106115557138605) (lf 141302345490649) (lf 3162411)) (node (lf 153933305774088) (lf 15369674949) (lf 110016382146554406048989228) (lf 3473761)) (node (lf 15503581351) (lf 14966972615) (lf 1666398938913718322) (lf 9664552976)) (node (lf 132503030849681) (lf 6241869907) (lf 1153061709118554334) (lf 138550545711156))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953575611) (lf 55531981545509) (lf 3211583)) (node (lf 1319055) (lf 14564335815) (lf 62129856897103) (lf 3228009)) (node (lf 1532077) (lf 14027448465) (lf 16980549861) (lf 15435874328)) (node (lf 1482931) (lf 12839366271999406669900) (lf 141304224751841) (lf 14228676692))) (node (node (lf 11610988677) (lf 1581121) (lf 61029808365639) (lf 3342663)) (node (lf 12953329809) (lf 1925325) (lf 8855513644349823500462) (lf 3391859)) (node (lf 12684992677) (lf 6107603027) (lf 8523833435) (lf 876579)) (node (lf 1098977826827436180) (lf 139103053717709) (lf 3187075) (lf 16913031292))) (node (node (lf 29138736029715) (lf 565315) (lf 893035) (lf 3359063)) (node (lf 95119098552453) (lf 14832738501) (lf 141303419363505) (lf 3383707)) (node (lf 16040583343) (lf 8117540287063797563540) (lf 141304224653533) (lf 16107503728)) (node (lf 1548349) (lf 15101321435) (lf 3358995) (lf 876630)))) (node (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 139101174472877) (lf 9445746397716005191888) (lf 3309867)) (node (lf 155037179789339) (lf 125908377182341) (lf 132507057823949) (lf 3228003)) (node (lf 792726454291169416) (lf 16040714383) (lf 2007219) (lf 138548129792016)) (node (lf 106114751766673) (lf 14967087323) (lf 1148555359906676926) (lf 116561118134336))) (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 1581247) (lf 59930162274341) (lf 3375425)) (node (lf 1564827) (lf 118761216065732) (lf 69826438291535) (lf 3211631)) (node (lf 1925307) (lf 16174948557) (lf 16443547829) (lf 2031640)) (node (lf 33538661834789) (lf 12839492374438441812044) (lf 141304224555201) (lf 15033983072))) (node (node (lf 13892722831) (lf 35738221944865) (lf 13208364209916567142438) (lf 3260747)) (node (lf 15100813457) (lf 1794243) (lf 62129856946257) (lf 3187075)) (node (lf 15906218125) (lf 14698586323) (lf 16980599003) (lf 17046683683)) (node (lf 1466535) (lf 9298167940976811344076) (lf 3260675) (lf 123159530176596))) (node (node (lf 46730922074117) (lf 1614019) (lf 1941739) (lf 3490135)) (node (lf 125905424130181) (lf 15906480269) (lf 141303419117745) (lf 3506559)) (node (lf 35737416622097) (lf 9003002018649834291348) (lf 9445872513900345131196) (lf 105565196386356)) (node (lf 35738221977645) (lf 17114587355) (lf 3375385) (lf 16912449622))))) (node (node (node (node (node (lf 155653) (lf 15772418144) (lf 155653) (lf 155653)) (lf 11658900736126696767532) (lf 53332689952801) (lf 3522841)) (node (lf 14295408773) (lf 55531042086981) (lf 68727060930661) (lf 3277149)) (node (lf 1026915284316102788) (lf 7449747535) (lf 1153054011597390000) (lf 105562780467216)) (node (lf 62126769446929) (lf 15101272277) (lf 2089087) (lf 123157382692916))) (node (node (node (lf 11074084997) (lf 138553901154406) (lf 11074084997) (lf 11074084997)) (lf 16980091053) (lf 9445746396616225063072) (lf 3391797)) (node (lf 846764701211852940) (lf 56630687883271) (lf 139104127590605) (lf 3506533)) (node (lf 96768365985928) (lf 62128917192781) (lf 1859763) (lf 12885426200)) (node (lf 132504104607889) (lf 68725987057755) (lf 141304358969585) (lf 12885778496))) (node (node (lf 9731907717) (lf 1564859) (lf 1099008066820260036) (lf 3547567)) (node (lf 35736342700049) (lf 118761216049288) (lf 132507192058063) (lf 3408241)) (node (lf 7315267629) (lf 16175079633) (lf 140754200461528) (lf 12885426211)) (node (lf 1387141674136125460) (lf 16980353243) (lf 9482770506747171700960) (lf 1597547))) (node (node (lf 7674566190327676371080) (lf 141300197744817) (lf 130857387704486) (lf 3293521)) (node (lf 811043) (lf 6241787981) (lf 62129454063665) (lf 3391869)) (node (lf 4228243495) (lf 1531274456545771540) (lf 2072701) (lf 14228455508)) (node (lf 4228341811) (lf 69825498701911) (lf 3449251) (lf 131955623329876)))) (node (node (node (node (lf 9518817198302440767492) (lf 139653010145376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685107381) (lf 1585320401457250336) (lf 3195173)) (node (lf 1261025489527668744) (lf 14295867589) (lf 68727060930605) (lf 3375457)) (node (lf 11745435815) (lf 14027448519) (lf 811091) (lf 123154966773776)) (node (lf 132503030849705) (lf 136354476007636) (lf 1720444884831944766) (lf 15772057652))) (node (node (node (lf 11074183301) (lf 2031723) (lf 11074183301) (lf 11074183301)) (lf 69823350956079) (lf 1053968771944571074) (lf 3522869)) (node (lf 990895282450497676) (lf 126457663250626) (lf 9298226494919463764140) (lf 3424615)) (node (lf 876591) (lf 12396716465226540220432) (lf 16712114405) (lf 704536)) (node (lf 3959857203) (lf 68725987057741) (lf 141304358904001) (lf 138551351017536))) (node (node (lf 112709673787525) (lf 17114325167) (lf 1099008066820014244) (lf 3162439)) (node (lf 1319057) (lf 1695949) (lf 140203773452495) (lf 3506545)) (node (lf 11879686309) (lf 8855446076609906966672) (lf 8523849851) (lf 704547)) (node (lf 846776247694688404) (lf 139103322218701) (lf 9482770504547611443392) (lf 2031683))) (node (node (lf 7674638256168252833928) (lf 1153027620231151776) (lf 62129454243941) (lf 3473749)) (node (lf 55528894275589) (lf 7315628109) (lf 13577312605488242360368) (lf 3506557)) (node (lf 12819243183) (lf 119311307530389) (lf 1711436586065559612) (lf 15436415078)) (node (lf 16845873339) (lf 12913153249393756520526) (lf 3178761) (lf 15033172054)))) (node (node (node (node (lf 1409359877) (lf 131956697071716) (lf 1409359877) (lf 1409359877)) (lf 12953559221) (lf 141302345490641) (lf 3195179)) (node (lf 153933775577096) (lf 14295801989) (lf 110016824881924623630434348) (lf 3490145)) (node (lf 126455515512999) (lf 16040714439) (lf 2056437) (lf 15771762704)) (node (lf 106114751766697) (lf 8255152219) (lf 1153061709118554302) (lf 139650057355316))) (node (node (node (lf 2617319431) (lf 17046683755) (lf 2617319431) (lf 2617319431)) (lf 12953575611) (lf 59930430971973) (lf 3277119)) (node (lf 1564833) (lf 14564253833) (lf 62129856897071) (lf 3309933)) (node (lf 1925293) (lf 132506252353743) (lf 16980549845) (lf 876568)) (node (lf 12550840499) (lf 12839492374438441861204) (lf 141304224751809) (lf 704579))) (node (node (lf 13758472325) (lf 35738356260913) (lf 13208364209916567371846) (lf 3162443)) (node (lf 15100813457) (lf 1695939) (lf 9372026984762365821102) (lf 3506547)) (node (lf 11611185293) (lf 5704933395) (lf 8523833403) (lf 16107044899)) (node (lf 9002857884217955877012) (lf 14832804045) (lf 3195139) (lf 17046683715))) (node (node (lf 46730922074131) (lf 581699) (lf 909419) (lf 3408215)) (node (lf 125905692598437) (lf 15906480325) (lf 132507191877809) (lf 3408255)) (node (lf 16040452239) (lf 9003002018649834406036) (lf 141304224653501) (lf 2031784)) (node (lf 35738222026805) (lf 140202833862863) (lf 3391763) (lf 1925206)))) (node (node (node (node (lf 4630683653) (lf 15435915366) (lf 4630683653) (lf 4630683653)) (lf 16980123837) (lf 8302034753247350751392) (lf 3326251)) (node (lf 1532059) (lf 8412670172895966150788) (lf 132507057823917) (lf 3375461)) (node (lf 96768366002340) (lf 8781650092566125265038) (lf 2056419) (lf 139647641436176)) (node (lf 132504104607917) (lf 14967070931) (lf 141304359002361) (lf 12885606464))) (node (node (node (lf 13745036271623) (lf 139654083887216) (lf 13745036271623) (lf 13745036271623)) (lf 17114341567) (lf 13134568226422340206660) (lf 3408193)) (node (lf 14966841499) (lf 972891882010476680) (lf 69826438291503) (lf 3285391)) (node (lf 128655344124076) (lf 14027432081) (lf 16443416757) (lf 16912449560)) (node (lf 33538661834773) (lf 123709890978005) (lf 141303956250849) (lf 15301640259))) (node (node (lf 44532435656713) (lf 1441187619047702576) (lf 13208364209366475784230) (lf 3293515)) (node (lf 15101075617) (lf 1925339) (lf 62129856913489) (lf 3219847)) (node (lf 1433647) (lf 119860996235458) (lf 16980598971) (lf 12080971828)) (node (lf 1564839) (lf 1826911) (lf 3293443) (lf 125358553464916))) (node (node (lf 46732801155093) (lf 1630403) (lf 1958123) (lf 3539287)) (node (lf 99517413499013) (lf 8707854109071898083468) (lf 1153054011731837136) (lf 3539327)) (node (lf 62126769446959) (lf 1540282755446358086) (lf 9445872513900345000124) (lf 12080144436)) (node (lf 68723839311925) (lf 17114587343) (lf 3408153) (lf 17046683734))))) (node (node (node (node (node (lf 286725) (lf 131956428636256) (lf 286725) (lf 286725)) (lf 106115557187765) (lf 53332555735073) (lf 3195163)) (node (lf 14295670933) (lf 55531042021381) (lf 62129722662989) (lf 3293533)) (node (lf 1026919682631049348) (lf 6375989319) (lf 1007715) (lf 13087408144)) (node (lf 11216124826914795126800) (lf 136904298930389) (lf 69827243663455) (lf 125356405981236))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 9298023808194401697964) (lf 6913040483) (lf 3424565)) (node (lf 990879889287708812) (lf 12027664488512300269574) (lf 139104127590573) (lf 3539301)) (node (lf 385069) (lf 53331750395921) (lf 1728691) (lf 548888)) (node (lf 8855234388183685070992) (lf 68725718605909) (lf 141304358969569) (lf 15772155968))) (node (node (lf 11342520453) (lf 17114325179) (lf 1099008066820260004) (lf 3178821)) (node (lf 53328528744465) (lf 745549) (lf 132507192058031) (lf 3441009)) (node (lf 4094009381) (lf 15101206673) (lf 16712106200) (lf 548899)) (node (lf 1387137825643986964) (lf 123709890928845) (lf 9482770506747171700928) (lf 1925315))) (node (node (lf 7674638247921714299016) (lf 141300197728433) (lf 127008761233574) (lf 3375445)) (node (lf 1351717) (lf 7315529805) (lf 13577312605488510992464) (lf 3416479)) (node (lf 7449468967) (lf 1531270608053633044) (lf 68727732019293) (lf 1376342)) (node (lf 4228341787) (lf 69825498701903) (lf 3514795) (lf 16644735060)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 139100906021045) (lf 1585320401323032608) (lf 3326245)) (node (lf 1261025489527668744) (lf 15369609413) (lf 68726792429645) (lf 3408225)) (node (lf 127005338443943) (lf 14966989007) (lf 811059) (lf 125353990062096)) (node (lf 106114751783057) (lf 1794139) (lf 1720444884026638398) (lf 131953475846196))) (node (node (node (lf 13221666949) (lf 2031851) (lf 13221666949) (lf 13221666949)) (lf 1432179870104240174) (lf 1876069) (lf 3178813)) (node (lf 990895282853150860) (lf 14564253893) (lf 1957999) (lf 3457383)) (node (lf 10994736881380318609442) (lf 15101206735) (lf 16712114389) (lf 15033171992)) (node (lf 3557187603) (lf 68725718556749) (lf 141304358772929) (lf 139650862661696))) (node (node (lf 11611021453) (lf 2089151) (lf 1892455) (lf 3227975)) (node (lf 1581217) (lf 1679555) (lf 140203773452463) (lf 3539313)) (node (lf 12685025453) (lf 1728595) (lf 8389615707) (lf 15033172003)) (node (lf 1098981675319574692) (lf 15101305037) (lf 9482761497348356702400) (lf 2031811))) (node (node (lf 10109185075051814354963) (lf 1153027620231053472) (lf 197919140266084) (lf 3490133)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 13577312604388730732592) (lf 3539325)) (node (lf 16040468655) (lf 121510599237781) (lf 14020088513050138345532) (lf 1376363)) (node (lf 16845889723) (lf 12913288357932669026382) (lf 3211529) (lf 15301640278)))) (node (node (node (node (lf 2483101701) (lf 16644866148) (lf 2483101701) (lf 2483101701)) (lf 139101174472885) (lf 141302345474265) (lf 3244331)) (node (lf 1261025489527668744) (lf 15369543813) (lf 110016824868412175078228012) (lf 3514795)) (node (lf 97318121824421) (lf 13893165199) (lf 2007267) (lf 131951059927056)) (node (lf 97318390276241) (lf 6376087635) (lf 1153061709118423230) (lf 12885450816))) (node (node (node (lf 4764803079) (lf 17047576702) (lf 4764803079) (lf 4764803079)) (lf 140200686117051) (lf 59930430971941) (lf 3326271)) (node (lf 1826977) (lf 14564335813) (lf 69826572574799) (lf 3342701)) (node (lf 1532079) (lf 123709085573265) (lf 16980549813) (lf 1925144)) (node (lf 1532083) (lf 12839492374438441861196) (lf 141304224686305) (lf 1597526))) (node (node (lf 918828891648401540) (lf 35738356260897) (lf 13208364209916567371814) (lf 3195211)) (node (lf 15101075617) (lf 1794255) (lf 9372022478413690945710) (lf 3252619)) (node (lf 15906218149) (lf 6107619411) (lf 114248139091603012690067514) (lf 2031651)) (node (lf 1098981675319459988) (lf 16980353237) (lf 3227907) (lf 17047249022))) (node (node (lf 46732801122323) (lf 680003) (lf 876643) (lf 3424599)) (node (lf 99517145063557) (lf 15906611405) (lf 141303419347153) (lf 3441023)) (node (lf 8781505959783715618958) (lf 9002984002601856041108) (lf 139104127525053) (lf 16912810108)) (node (lf 68723839311931) (lf 15101321423) (lf 3522835) (lf 16107044950)))) (node (node (node (node (lf 4630814725) (lf 15772467302) (lf 4630814725) (lf 4630814725)) (lf 12685058221) (lf 9445746397716005191840) (lf 3211569)) (node (lf 1794203) (lf 1630279) (lf 139104396091597) (lf 3391845)) (node (lf 792726454291169416) (lf 1712209) (lf 2056403) (lf 286744)) (node (lf 106114751733905) (lf 9224371956933029675162) (lf 141304359002353) (lf 123158187999296))) (node (node (node (lf 13745036271621) (lf 16913465468) (lf 13745036271621) (lf 13745036271621)) (lf 12953575599) (lf 13134568226422340206628) (lf 3440961)) (node (lf 1826959) (lf 114362498449544) (lf 110620845065368920025317422) (lf 3309935)) (node (lf 1417261) (lf 132506252353741) (lf 141303956283609) (lf 17046683672)) (node (lf 29140480991253) (lf 139103322218715) (lf 141303956250817) (lf 15302418532))) (node (node (lf 44533509398537) (lf 1441187619047702560) (lf 127008828350631) (lf 3342667)) (node (lf 303139) (lf 1053962173398220994) (lf 62129856716849) (lf 3309947)) (node (lf 3288719399) (lf 1744981) (lf 17114816731) (lf 12886278208)) (node (lf 12752142502) (lf 53332690034775) (lf 3326211) (lf 126458065109076))) (node (node (lf 46732801122309) (lf 1728707) (lf 1925347) (lf 3359067)) (node (lf 125905692565637) (lf 1695823) (lf 1153054011731837104) (lf 9663873040)) (node (lf 62125695688721) (lf 188022797295698) (lf 9445872513899808129212) (lf 13087703092)) (node (lf 68723839311917) (lf 1843297) (lf 3424537) (lf 125359358771296))))) (node (node (node (node (node (lf 155655) (lf 16644833376) (lf 155655) (lf 155655)) (lf 12953559227) (lf 1585320401457348688) (lf 3326235)) (node (lf 117110136283269) (lf 11953868503918561476612) (lf 62129722662957) (lf 3211615)) (node (lf 1368103) (lf 7449731143) (lf 1007699) (lf 116557896908816)) (node (lf 106114751783081) (lf 16711885013) (lf 1720444884832075870) (lf 126455917625396))) (node (node (node (lf 10000375941) (lf 16107044971) (lf 10000375941) (lf 10000375941)) (lf 1564735) (lf 106993846205060452603936802) (lf 3473717)) (node (lf 990895282853200020) (lf 12027736546106338197510) (lf 8855504637150434525356) (lf 3359079)) (node (lf 483373) (lf 62128917192721) (lf 1126034062429536434) (lf 1597464)) (node (lf 8855301943827497320592) (lf 53332555767885) (lf 141304358969537) (lf 131954281152576))) (node (node (lf 11342585993) (lf 17114325179) (lf 1062975421309026468) (lf 3227973)) (node (lf 53330676293657) (lf 745551) (lf 140203907735759) (lf 3457393)) (node (lf 7315234853) (lf 16174948497) (lf 17181909208) (lf 1597475)) (node (lf 11363464594523139899412) (lf 139103322218709) (lf 9482770506747171569856) (lf 16107044931))) (node (node (lf 7674638256168252850316) (lf 869299194305052832) (lf 130857387475110) (lf 3391829)) (node (lf 29140078338053) (lf 6241755205) (lf 13577312605488510992432) (lf 3441021)) (node (lf 7449600047) (lf 12544200348022960848916) (lf 1711436586065690716) (lf 15033761888)) (node (lf 12819341499) (lf 69825364451415) (lf 3547567) (lf 138552693194836)))) (node (node (node (node (lf 1589380) (lf 15301697636) (lf 1589380) (lf 1589380)) (lf 16980091067) (lf 141302345490653) (lf 3227943)) (node (lf 153933775577108) (lf 13758931077) (lf 68726792429613) (lf 3440993)) (node (lf 15503532199) (lf 16040730831) (lf 679987) (lf 126453501706256)) (node (lf 132504104607919) (lf 6376104027) (lf 141304358887615) (lf 16644472884))) (node (node (node (lf 13221798021) (lf 16912449643) (lf 13221798021) (lf 13221798021)) (lf 1432213954964701230) (lf 59930162520101) (lf 3277117)) (node (lf 1319067) (lf 13356277897) (lf 69826572574823) (lf 3506535)) (node (lf 1433773) (lf 16174948559) (lf 16712114357) (lf 15301640216)) (node (lf 11289668610479358230546) (lf 105181121531399715726983244) (lf 141304224751857) (lf 14227767363))) (node (node (lf 13758505101) (lf 17114325167) (lf 61029942616135) (lf 3293511)) (node (lf 1843361) (lf 1794253) (lf 131407143362735) (lf 3359091)) (node (lf 15906250925) (lf 5839167571) (lf 8389615675) (lf 15301640227)) (node (lf 1098981675319574676) (lf 16980386013) (lf 3162371) (lf 16912449603))) (node (node (lf 1220629) (lf 1153027620096835744) (lf 1925227) (lf 3539285)) (node (lf 99517413531813) (lf 15906513101) (lf 141303419363565) (lf 3359103)) (node (lf 16040452263) (lf 9003002018649834406084) (lf 1711436585126035516) (lf 1925288)) (node (lf 9224227824150620029082) (lf 140202833862875) (lf 3326217) (lf 15435874390)))) (node (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 12953559213) (lf 141302345474257) (lf 3260715)) (node (lf 155035032051730) (lf 117111747289221) (lf 139104396091621) (lf 3539297)) (node (lf 92919941079177) (lf 16040845519) (lf 2007251) (lf 16644177936)) (node (lf 132503030833321) (lf 104576584825608357357961242) (lf 1153061708313116862) (lf 13087801408))) (node (node (node (lf 4765048839) (lf 16644964464) (lf 4765048839) (lf 4765048839)) (lf 12953575599) (lf 57731139018789) (lf 3350935)) (node (lf 1269903) (lf 14564237449) (lf 69826572574767) (lf 3162479)) (node (lf 1925295) (lf 15101206733) (lf 16443547861) (lf 16107044888)) (node (lf 1482805) (lf 12839492372788973043788) (lf 141304224686273) (lf 15033172035))) (node (node (lf 11745239183) (lf 35738356162593) (lf 13208337187768711561254) (lf 3244363)) (node (lf 12953329809) (lf 1925327) (lf 1974385) (lf 3449251)) (node (lf 15906349229) (lf 5839151123) (lf 17114833147) (lf 16912449571)) (node (lf 1564851) (lf 16980353229) (lf 3252619) (lf 14227783764))) (node (node (lf 29138736029701) (lf 811075) (lf 1007723) (lf 3473751)) (node (lf 125906229469349) (lf 14832738445) (lf 141303419347121) (lf 3473791)) (node (lf 1450033) (lf 9003002017000365523092) (lf 9445872513900345131228) (lf 17047027838)) (node (lf 68723570860085) (lf 17114603743) (lf 3277077) (lf 2031702)))) (node (node (node (node (lf 9463472261) (lf 131956831289446) (lf 9463472261) (lf 9463472261)) (lf 139100905971885) (lf 9445746397716005126304) (lf 3227955)) (node (lf 12684845205) (lf 56630687948871) (lf 139104396091565) (lf 3424613)) (node (lf 92919873962120) (lf 62128917192783) (lf 2056371) (lf 1376280)) (node (lf 132504104607913) (lf 1810525) (lf 141304359002337) (lf 125357211287616))) (node (node (node (lf 1188959098322862084) (lf 17047683198) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 140200686117039) (lf 13134550210374361710628) (lf 3506497)) (node (lf 999903581619568782) (lf 118760544960648) (lf 110621361578709332567638062) (lf 3342703)) (node (lf 3288703013) (lf 123709085556881) (lf 140754200461528) (lf 1376291)) (node (lf 33538661720085) (lf 15101305051) (lf 141303956119745) (lf 15436636262))) (node (node (lf 97316510998665) (lf 1441187619047604256) (lf 131407143297191) (lf 3178833)) (node (lf 319523) (lf 1679437) (lf 62129722695761) (lf 3342715)) (node (lf 4228259887) (lf 51132995510293) (lf 17114816699) (lf 1376323)) (node (lf 4228358203) (lf 69825498701915) (lf 3350935) (lf 14227955796))) (node (node (lf 10182981059645083369476) (lf 1859779) (lf 2056427) (lf 3178845)) (node (lf 125906229436549) (lf 5436465223) (lf 1085498367919390896) (lf 11275468816)) (node (lf 35737416605713) (lf 188022327492678) (lf 9335178535360133824700) (lf 116560312827956)) (node (lf 68723570810925) (lf 53332690051153) (lf 3473689) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdea2aac4770aa9 0x15fa421c29f07c2 0x211e0f8884587aa 0x21262fe86d70d1d) (w 0x72e0e5851903a9 0x3ee04080fb043a 0x75604080f50395 0xdf2425c54b0b15)) (q (w 0x54c051484d869e 0x8fc09d484f82a2 0x141c2c54235846a 0x2146372869c847f) (w 0x19c41c048538d86 0x215604985f90bd2 0x15f62c085130af9 0x19c22c0c07b0385))) (q (q (w 0x1b9437148578de2 0x159c42dc68d10b3 0xeac42fc40910bb 0x14542254861891a) (w 0x18240764447888e 0x112e00585cf0ba2 0x1622304c52308c5 0x215c2fc4863895e)) (q (w 0xfc416e486586fa 0x143c1be486787ea 0xde428b837090d3 0xde628e837286e3) (w 0x15da435c5330aee 0xd8a436c5330aae 0x1bc4377486f869e 0x1b0a439c6e110e3)))) (q (q (q (w 0x13942b3887590b2 0x16cc2d8879c90ef 0x20242df87aa90f3 0x8f409d487b90f2) (w 0x109422942338466 0x1e3c1c3877e847b 0x1ea41c3879890fb 0x1ce41c3872890ff)) (q (w 0x1ce41c4872c9103 0x155c2d0857a9107 0x221e3788664910b 0x3543d448898ce2) (w 0x1b3c288488b900e 0x1b9431d46cf8bd2 0x169c2cd87aa911b 0x21042d987ac911f))) (q (q (w 0x1b6c32a488f911e 0x224e2ab857a9123 0x1bbc44ac6f10d15 0x14fa44cc40b112f) (w 0x16942a3489b8a52 0x227e36b8624913b 0x18fc2f286930815 0x20fc2d087a89143)) (q (w 0x19da2d0c88f107a 0x199a451c6ad0d92 0x229e34688a58dca 0x22a62f086230389) (w 0x103244ac8950ce1 0x22ae33385e10d1a 0x1192456c89506f5 0x1a5434948af821e))))) (q (q (q (q (w 0x22c644686228d27 0x19a2459c54b0b0d 0x141c2c348b58dae 0x22e636c862c916f) (w 0x15e245dc28b06dd 0x228413048bd8aae 0x3dc408813a9143 0x1bc431c48bf81de)) (q (w 0x181636d86049183 0x1bbc2f4863904bd 0x1b82462c5891187 0x64c09d48c78de2) (w 0x232e14583709193 0x23361cf84810afd 0x1e42467c6f10d81 0x1514468c52f0a52))) (q (q (w 0x14a429987e491a7 0x235e37286c291ab 0xb2430c86890cb5 0x14bc3ad48d9825a) (w 0x237607781ca91b7 0x186e09685df0c35 0x237e11085350af5 0xdca470c4af0b19)) (q (w 0xb02471c3d50a66 0x4ea176c2bf05da 0x1b9431148e58296 0x1f363e6800e91cf) (w 0x23a61eb849d0af9 0x19b4475c6950c51 0x1a84364866a91db 0x23c621f836511df)))) (q (q (q (w 0x73a479c10f08cd 0x91409d48f58442 0x230646086ee91ef 0x21da461c8c30b19) (w 0x152c24184af08d6 0x22ae455836891f3 0x150247dc6950cd9 0xea439d48fd8b36)) (q (w 0x240637886a691ff 0xd92481c5510b15 0x186409649058a1e 0x233e46786ee8c33) (w 0xc4c26a49078b12 0x242e11f837c9213 0x2436091815509f9 0x23d60d8853511e9))) (q (q (w 0x1b9a487c19f0241 0x1b5c373489f913e 0x244e1e988ca9223 0x15a248ac10f0ec9) (w 0x169c3f4491790e6 0x223437149198f32 0x246e0878762911b 0x1ae248ec2910891)) (q (w 0x1ae625e82c91122 0x1b5c33a491f8456 0x248e1bd86f51243 0x1752492c5570b21) (w 0x2c30a89278daa 0x11240aa84a89253 0x554091492b8886 0x4ea496c4a9029e)))))) (q (q (q (q (q (w 0x195a106c20d043e 0x249e164800b124e 0x15aa42ec85d080d 0x24c6206892f90b6) (w 0x1c7a499c2991255 0x1b5432b4935821e 0x24e60d881d0926f 0x4ea49dc3e306f5)) (q (w 0x162a107c20f0446 0x177c2ee493d912e 0xd84285843a8bbb 0x177e2f086670d3a) (w 0x1be434ec693080d 0x250642b86e0927f 0x23d24a1c6950cf1 0x95442549458102))) (q (q (w 0x1b8437a84090ad6 0x19d42f485e30d16 0x152c1a7837b0ce2 0x152c2b549478752) (w 0x216e42d840c9293 0x972456c8ad0811 0x21ba458c1c31162 0x24bc204494b80f6)) (q (w 0x14040a784fa925f 0x253e44a8408929b 0x1504289824d0b25 0xe1c29f495188be) (w 0x246a4aac52d12a7 0x12aa4abc53f070e 0x4ea4acc4fb129a 0x22342b4495b8abe)))) (q (q (q (w 0x257e0fd826112bb 0x1fa24b0c3870ec5 0x179c3014963870e 0x255c296891a8c07) (w 0x9b410b823292af 0x259e066896584de 0x4ec119820704d5 0x25ae193840a92d3)) (q (w 0x1b9a4b6c52f0a81 0x141c1b1496f916a 0x1794373866d0ad6 0x179631286290bc6) (w 0x2a312c0cd04d5 0xd8a2eac5d70baa 0x1b9c28785e30cd2 0x175e2f2856b0386))) (q (q (w 0x1dda334c52b0885 0x25464a8866d821e 0xd3c1b188891275 0x25ce18e84fa92e3) (w 0x1ec4a889710ec9 0x255c08783a9053a 0xbbc2554951926a 0x15aa4abc4fd0a02)) (q (w 0x236c2a0497583e2 0x175a4a8c10f12a2 0x1afa4bbc07b03f6 0x120427f49798c36) (w 0x25f6174856692f7 0x7324bfc10f0eb5 0x43409d49818362 0x261604d80a89307))))) (q (q (q (q (w 0x4b22f3c5e70c55 0x17940e149299252 0x7ec03d85e58a12 0x1d743ad897792ee) (w 0x26263bb85a7130f 0xd8a30ac6150259 0x159a4c5c56712de 0x199437083630a0e)) (q (w 0x263e282843a931b 0x4ea32bc6570591 0x82c09d4205840a 0x264e3d28991843a) (w 0x1b1a446c88d0add 0x265634886c78d92 0x20624cbc40d09da 0x20e24ccc8170b36))) (q (q (w 0x20ea4cdc59b0b46 0x266e4cd88410b5e 0xfe44cec09d0739 0x1b942fd499f8aba) (w 0xac0e749a18c46 0x26960a881ce9347 0x7ba4d3c07b0389 0x129422249a98136)) (q (w 0x26b6284858a9357 0x173e2e885cf0015 0x99a4d7c10f0ee9 0xac00749b18472) (w 0x26444d9c981039e 0x8ec2c949b58362 0x1ec4b88988936f 0x251a4dcc52f0752)))) (q (q (q (w 0x26e446d494787c6 0x43c3b2810f053a 0x26ce0d889b291b7 0x199c2f085fb011d) (w 0x11fc4ad466786c6 0x16641cd835a92b7 0x5440ed895b0a4e 0x26cc333806f1272)) (q (w 0x4443ad835d0362 0x117422f827b021e 0x31c1d4834f11b6 0x1e4c08889b48737) (w 0x236c13d839b106a 0x20d44da87928737 0x1e944da877888bb 0xe6c088845d0b4e))) (q (q (w 0x1ada1cdc8db04f6 0x136425e82011172 0x77c23881670606 0x159c42585870292) (w 0x1b8437a84070ad6 0x19d42f485e30d16 0xf8c4a3893b0ce2 0x113414e839b0a96)) (q (w 0x269a1cdc34f0752 0x262222ec0dd01c2 0x6dc03d8971021e 0x24541d4829d0736) (w 0xe6e49a89af12a2 0x99a22fc28106c1 0x43c3ae45e381a2 0xfa35bc39b0b66))))))) (q (q (q (q (q (q (w 0x19b22e8c5d10bd6 0x17e404748b98b36 0x22e449d86710bd2 0x1ec063829d069e) (w 0x17f636b85fc8bd3 0x236e04788b98c7a 0x24520f7c1b503dd 0x251400745e98bd2)) (q (w 0x1adc2f4897f04f6 0x24ea2f4c9350736 0x194a35bc3e3129e 0x164a2e8c2c90ba2) (w 0xd3c49d49158aae 0x25462948540926b 0x25424bfc5090b0d 0xe6e48d839b0bd2))) (q (q (w 0x17a62f086230385 0x112248dc3870a89 0x9342cc49898532 0x26ce03b8094935f) (w 0x1b8c0e185090ad5 0x70a2f0c5e10c46 0x188e047860111d6 0x23ae1c088950815)) (q (w 0xdc248dc52d1235 0xf8c3bb49b58532 0x246c1cd49b98eca 0x26ee29685448737) (w 0x25e24dec4830acd 0x59c28884bd01c6 0x13640fb81bb0606 0x161c42584710292)))) (q (q (q (w 0x1b4c2b3856b080e 0x1a54370868b0dea 0x19d433c86f10dae 0xd3c49a89710ce2) (w 0x19c61f183a90a96 0x19d624581ff0ad1 0x1a1a33cc4e104c1 0x892448c2c91122)) (q (w 0x14bc2a241e983d2 0x25c637589bc926b 0x139a102c2110409 0x1d9a108c587119e) (w 0xfdc2c849798712 0x27060878766937f 0x270e1cd85470712 0x9824e2c96f06c1))) (q (q (w 0x16944e048db91b6 0x19b61cd89c30cda 0x7144e0c50d0879 0x190c36b862b0d3e) (w 0x139a315c6ed0dce 0xd6c2934907920e 0x11fc16d847d0f8a 0xdfc28584529387)) (q (w 0x9bc0cc8234938f 0x15c03449c984d6 0x273625785869397 0x161c4e7c8cf09d5) (w 0x274e36b86f493a3 0x7724eac42908c9 0x5340d249d78a32 0x2766136826b02da))))) (q (q (q (q (w 0x2602488c9110d3d 0x276e0d889a39346 0x2226426888906c5 0x277610382170275) (w 0x1a9a4efc3f70b29 0x120c22a8569118e 0xe242a246a7884a 0x6cc08181cc918f)) (q (w 0xc4c26941318262 0x12e425d88d893c3 0x2796214846293c7 0x1aac27386d70d89) (w 0x12bc35346c588aa 0x120c36249e78a96 0x139a4f4c425095e 0x63c4b449eb90a6))) (q (q (w 0x114a4b2c9650336 0xcdc21149698a0a 0x15b24f7c3cb13db 0xa0c246836712de) (w 0x1a7e36b869e8adb 0x1aaa477c8ef0875 0x221c377496f93a6 0x221e2a589d08ddf)) (q (w 0x219e3be878b10cd 0x9ac137819b0465 0x1ab636486ac93a3 0x15a24e9c3cd0845) (w 0xa7423449f18906 0x1b243504469895a 0x1b2629585448d43 0x9b24f9c5bb0a8d)))) (q (q (q (w 0x66411949f582d2 0x7724fbc26b04de 0xd341bf49f98222 0x27f611d81dc93f7) (w 0x27fe01080230395 0x28063f184af0fb9 0x732472c16b11c9 0x2a501c5150a46)) (q (w 0x89c13545dd8bba 0x63c1024a0583e2 0x8dc4fa81dc940f 0x26de28989b693eb) (w 0x9bc13682370409 0x23de12588f69413 0x742505c3430a05 0x772506c53901fe))) (q (q (w 0x92c2c98a0f82de 0x109422a4a118aae 0x26964d281d09427 0x1b8e37188d709cd) (w 0x772320c6430c81 0xd2403548d7844e 0xc6e02c831a8693 0x28460d88a110419)) (q (w 0x1aaa50ac96f0b19 0x82409d46ab8dae 0xd3c44442198432 0x222648b884a8daf) (w 0x256a48bc3890a8d 0x285e2cb85950992 0xa2416489370c8d 0x28662418489126f)))))) (q (q (q (q (q (w 0x281e5048a0713a1 0x256c09d82470b29 0x135623d84d49413 0x1342155c27b0555) (w 0x9fc21544d188f6 0xd6e13e835a8857 0x134a14dc2790535 0x11e425344d388f6)) (q (w 0x12a623c84a8894f 0x2422255c4790955 0x14bc4c0490988f6 0x24e629789389437) (w 0x245a4f0c47b13c1 0x11c424a4a1d8b76 0x124e2388492892b 0x422248c4710921))) (q (q (w 0x3840d740df81be 0x6be13882888213 0xa9a144c2730549 0x11cc25f42a584e6) (w 0xa1e1388286854f 0x109a25ec4730979 0x374076442788ea 0x11d629b891c81db)) (q (w 0x262225fc5311355 0x65c486491d8a6e 0x24b623c892c921b 0x27a24c4c0d113ed) (w 0x11ac4f349ab88d6 0x15b61d6856c93cf 0x24ca423c533108d 0x11c450c49338a6e)))) (q (q (q (w 0x278e23989e293d3 0x112a353c46b0d4d 0x176c005444b81ba 0x174e2e9800a8bb7) (w 0x1b2005c5d90015 0x17cc03645d98be2 0x1b62fa806c8be3 0x4b22f9c6110259)) (q (w 0x185c09645f58c26 0x42630f8108825b 0xb22308c6530591 0x196416446138caa) (w 0x187e32d82c88c2f 0xe5a164c65d0591 0x1a6421343978cfa 0x194e3688510884f))) (q (q (w 0x1552288c6d30a21 0x1b742aa46558dbe 0x176637885d88aab 0x17c21cbc6f1072d) (w 0x1b9432945f18dca 0x180634a86008ca7 0x192a036c64300d9 0x1b642f946438db2)) (q (w 0x184636c86108be7 0x1a02305c6db0c15 0x1b6c2e9464b8db6 0x17d636d85f48ba7) (w 0x183a309c6db0c25 0x1b54323460f8daa 0x193636a864c8c8f 0x42232cc6d50d61))))) (q (q (q (q (w 0x1b5421341098daa 0x192635d8648884f 0x4b2005c6bb0015 0x1aec30b412d8d76) (w 0x193e344864e8c2f 0x1a1232dc6890cc5 0x1a242ed465d8d12 0x187e344861e8bb7)) (q (w 0x183231ac6370c69 0x18dc303460d8c6e 0x17be31b85ee8c0f 0x3a31bc7c5001d) (w 0x9f400742d385a6 0x9e613c800e84fb 0x3a331c747001d 0x9ec007467d8f86))) (q (q (w 0x9fe13f800e84f7 0x3a166c2cd001d 0x1d8400742d985b2 0x1a163de800e8d03) (w 0x3a344c7b1001d 0x1f4400746958f2e 0x1ac63ea800e8d33 0x3a35dc7c9001d)) (q (w 0x1efc00746d18f6a 0x1b56393800e8da7 0x3a36cc7b9001d 0x1c1400746db8efa) (w 0x3600682dc801f 0x109a16ec52f13b5 0x9c44f4442781c6 0xdc4149827c8dbb)))) (q (q (q (w 0x1b7e29983c706e6 0x1b960d681ab1251 0x1bc6416800d0f99 0x147425381570af5) (w 0x14cc1b9837105e6 0x1e1a382c3c710d6 0x742393c78d095e 0x1d860d8874781ea)) (q (w 0x43c231477d8a6a 0x1ec611b826c8f2f 0x4c40d9802b0399 0x1ed632282868263) (w 0x216421e85050acd 0xd4449347b990a2 0x24140e1435386a6 0x175a3dec8e7114a))) (q (q (w 0x155c2ca45d78bca 0x6cc09881ce8bcb 0x6640c6813a8263 0x1f0e11382668f7f) (w 0xb223e2c3df1205 0x13923e4c31f0646 0x233427647d1890a 0x6cc4d447d5881a)) (q (w 0x233630186cc90d7 0x240e30f86b30929 0x1022493c8970811 0x13aa494c3a107be) (w 0x2c2fb49db895a 0x27a617a857a8017 0x114a45dc3d11175 0x1a5250cc425095e)))))))) (q (q (q (q (q (q (q (w 0x10e42764a1f801a 0x20d400686b09443 0x124021806a9447 0x289e198806a944b) (w 0x28a60248043001a 0x1032515c3230819 0x152c4f84a2d8752 0x28c63f387db145f)) (q (w 0x170a100c62d0401 0x28ce13782670476 0x28d624183a90f71 0x15aa51bc4770acd) (w 0x28943e64a398a9e 0x57c0b085889477 0x9d41388360947b 0xcac308865e947f))) (q (q (w 0x290e0d881ce9483 0x1852522c24d0bc9 0x28da084c1e30212 0x5042b741e388e2) (w 0x291e0fa8a38946f 0x284a005c00b00fd 0xd4a0b0c16102ba 0x28fc1b183690506)) (q (w 0xc14184845286d3 0x2926212843a947f 0x85629a82151301 0x292e23b84730b0d) (w 0x293611485530b15 0xaf2527c2eb0875 0xc0c2c34a51868e 0x972529c3e50816)))) (q (q (q (w 0x10bc3674a558452 0x263c2b4442f8aca 0x295e01782788acb 0x28da52cc00d0d09) (w 0x18040474a378286 0x287e3d28a1e94b7 0xa6a52ec5530b11 0x16744494a5f944a)) (q (w 0x187c359849094c3 0x12f635f84bc8923 0x118a359c1f514a9 0x1b4235fc4c50222) (w 0x28ea52ac7f3001a 0x18cc1174a3b8196 0x299628d859894c7 0x25ce256848112e5))) (q (q (w 0x972526ca4d11b1 0x252533c5fd0c7a 0x156c2bf48b99172 0x16ac11a8a1694d3) (w 0x29b6488843a94d7 0x29be24682e10ace 0x192538c4ad0b0d 0x4ea058c06b0162)) (q (w 0x156c232846102de 0x15f42bd849f0a36 0xcbc19c86f094e7 0x4c60f5813094eb) (w 0x40a0f5c9271095 0x40e297898105ba 0x24ba493c4c508cd 0x257412e4a778a96))))) (q (q (q (q (w 0xf941ef861e92bb 0x29ee452836494f3 0x102245ec59b1179 0xc942064a7d8752) (w 0x66c0c7813a94ff 0x254424840a8337 0xea424185de9503 0x2a0e2a685668bbf)) (q (w 0x7f4245888d04c1 0xbb414d82be911b 0x10ae23e842a85db 0x2a1616080250571) (w 0xd8a543c29b0571 0x2892544c409114e 0x27a445e4a8b8196 0x102444b8586917b))) (q (q (w 0x27a62638958912f 0xf4624e83d110d9 0x21b6264824f0b25 0x27e2081ca110205) (w 0x26440e74a8d8492 0x55450d4a8f810a 0x155c50881030af2 0x18f2081c52f0b36)) (q (w 0x97a508ca130d56 0x7f41304a9182c2 0x28fe51f840a9527 0xd8254ac0370511) (w 0x10ec28386a311f6 0xb86170848d14de 0xc0e18182ff08a5 0x7c0334a3f947e)))) (q (q (q (w 0x5fc130401f80d2 0x2a6608581dc952f 0x118a54dc4c108c1 0x19b62c184610cda) (w 0x151a54ec1fb0ad1 0xcb42104a9f8b7a 0x21da551c3f51543 0x842552c4af0a96)) (q (w 0x226a108c4af0a96 0x21644f8489b8b62 0x16942a14aa78de6 0x2aae18882aa9553) (w 0x241e241854b120d 0x111a556c5b50aed 0x169c2a14aaf8902 0x2ac642b837c8a87))) (q (q (w 0x29b42b74ab38d16 0x1022536c1fb0906 0x215c4264ab39566 0x2ade2d18546956b) (w 0x265a55cc32709d9 0x103255dc183064e 0x24442b74abd932a 0x2afe2838ab29223)) (q (w 0xc7415e4ac1925e 0x173c32281ae9587 0x216e42d856e8c8b 0x2b16230839b08c5) (w 0x19a2563c5a30a81 0x5a40304ac98852 0x5c45074acb80ae 0x2b362d78540941f)))))) (q (q (q (q (q (w 0x259a567c31709a1 0x2212568c2070f7e 0x1022442c21b07aa 0x10a4562493d927a) (w 0x2b5603d836295a7 0x114a56bc4b50b0d 0x254256cc3811146 0x14ac5664adb8b66)) (q (w 0x233e46784e495bb 0x262256fc4af139a 0x1efc1334ad195a2 0x169c2ca4ae181a2) (w 0xe0c148836e95c7 0x215c48089c695cb 0x2b9e55a85f8938f 0x2132574c8ef06c9))) (q (q (w 0x2045064aeb87b6 0x1094235843c95db 0xf741aa8ab295df 0x28dc1304af18746) (w 0xd0c2104a3783fa 0xe3c1ca836295e7 0x296e52d8628872b 0x2bd61b7802d06e5)) (q (w 0x2bde1bb8a570395 0x70a57cc4ad15a5 0x13242cb48ed91da 0x20c149837095f7) (w 0x2bfe1a2841a95fb 0x2c0626582a908c1 0xdd2581c4c10b21 0x55408043758522)))) (q (q (q (w 0x2c1e10981ce960b 0x165a584c3f70b2d 0x2112585c4c707f6 0x2a1454348458a66) (w 0x2a1e2148474950b 0x1a92586c5e70385 0x18840e14b0f8bce 0x166c2f24b118d9e)) (q (w 0x2c4e1cf83668bcb 0x129a58ac52b158d 0x214c2724b1785e6 0x14ac29f48538876) (w 0x2c6e067841c9633 0x9c413a807b06c9 0x2c7e1488442963b 0x22ea1bac53706e9))) (q (q (w 0x3144b548bb8a66 0x2c8e19b841a9643 0x12a2592c29106e1 0x10a42244b2782b2) (w 0x2cae1fa841a9653 0x2212476c8ed06c9 0x55c25448858a66 0xe761df839c965b)) (q (w 0x1632597c6c709d1 0x13c0354b319132 0xcbc28043418682 0x2cd6083811a9667) (w 0x14842248b050885 0x43c08f4b378a2e 0x2cee32082609673 0xdba566c5291599))))) (q (q (q (q (w 0x231a59ec3c70a66 0x41c22d4b3f8a56 0x6c40378b069683 0x2d0e022811e960f) (w 0xaea5a2c1fb04b9 0xccc4f44b478086 0x1a224f4c5a90596 0x21aa5a4c7e1001a)) (q (w 0x5b42694247848e 0x3dc0d981cc90d7 0x7360c388c88367 0x232615c83130555) (w 0x2d2e175838f0591 0x217a5a6c4c108cd 0x4025a7c3a90a96 0x10a44574b51805e))) (q (q (w 0xc6e198831a96a7 0xea45aac54b112d 0x4ec1078a6896af 0x1d403e85dc94d3) (w 0x1cd400686d496b3 0x2d7647b891496b7 0x2d7e414800d0d75 0x2d8601580210231)) (q (w 0x1342372c6e50385 0x27d25b1c1730632 0xf8c48549f58a3e 0x155630f85549217) (w 0xd3c5b2c3a91565 0x2da6040866296cf 0x23a5b5c3891551 0x5345b04a6794ce)))) (q (q (q (w 0x2dbe29788c696db 0x198a5b8c0390125 0x2da449c873f01ea 0x1cfe11b8a988cc7) (w 0x1d1e29d80870e8d 0x2da607a8021023d 0x1d525b9c0390245 0x4444f246638cc6)) (q (w 0x22de45b837c93cb 0x11525bac4c11229 0x16fc48b4a15942a 0x152c1f189cc96ef) (w 0x152c1f1858696f3 0x2df62d3896c96f7 0x21ba5bfc3870e91 0x434493486f8752))) (q (q (w 0x14dc1488376924f 0x2e0e28a84629703 0xafa599c4c71665 0x246c3a44b858556) (w 0x13043364b878eaa 0x2e2e0da81dc9713 0x152c36786e113e1 0x16942dd87590ea6)) (q (w 0x1d325c6c0e301c2 0x23ec1b183a916d6 0x1d0403d834f0c52 0x1d0422e852b0cc6) (w 0x11725c7c71d0cc6 0x117633187410c42 0x169c1d489770e85 0x1d045b585410e9a))))))) (q (q (q (q (q (q (w 0xe2429f4b918cc6 0x152c5c787589727 0x38c070845d0d9e 0x11765c3871d069e) (w 0x16fc5c681fb0e85 0x16525c6c6630e82 0x1d6411c85a715d6 0x38442b86cf0a96)) (q (w 0x144c5c3834f01c6 0x198c3a081fb0e86 0x2e365c6891695d7 0x152c5758b910eb1) (w 0x19942f386cf038e 0x1d341d483630cde 0x38422e874f171a 0x1ec1a780e301ba))) (q (q (w 0x2e1c38e86630e82 0x564253445d8eaa 0xe9c515474f85f2 0xa7418e82b895d7) (w 0x25443aa4b878502 0x1f225c6c45d0eae 0x25ac205803f0bde 0x18043498551012a)) (q (w 0x71431086290d9e 0x38438e807b018e 0x38c06e8009000a 0x1d041a787510e8a) (w 0x1d641f187530cc6 0x16c43a685b30e86 0x11743ab859b0b5e 0x2dfc002c755171a)))) (q (q (q (w 0x143a485330a8a 0x272a002c45d0eae 0xc3421140098312 0x3861f1840881bb) (w 0x108a071c2e3076d 0x24ea186c3430706 0x117652982ff0a0e 0x1d522f7c1b51351)) (q (w 0x11a445b4005800a 0x145433644698702 0x198e2d184c10a82 0x175a002c0050e95) (w 0x1d060fd871d8752 0x13f4281830f09a9 0x127419e85028e87 0x1d164b789cc867b))) (q (q (w 0x1d2606c83451449 0x2c9a13bc277084d 0x2c7439242f985f2 0x1d2e2ce8b74884f) (w 0x2d2a3a6c53715c9 0x14e40d9475188e2 0x1b7e1c186de8367 0x22f23a9c46b1431)) (q (w 0xb5c4f447558aae 0x1d6623889028eaf 0x2a3a45ec2e314dd 0x14ec57b49038a76) (w 0x22360c0888c9277 0x1d52170c3ad05c1 0x11c38b47558b36 0x3bc10a496f8ee6))))) (q (q (q (q (w 0xe841d382c8842b 0x237c28f81ce93d3 0x14cc1ea80850442 0x28663a780ac91bf) (w 0x3ac0e24a6f8afa 0x19160028644951f 0x10fa572c3450845 0x107a57bc1c5161e)) (q (w 0x9342ca4b0f8686 0x2b9e573808e963b 0x106252cc81114b1 0x37a593c3430706) (w 0x1a1c1f64b4b8066 0x121421d43ed8c26 0x1a1e15683728877 0x191416483a506c1))) (q (q (w 0xd825bac0050bba 0x216445283ad12fa 0x2dfe266846692fb 0x2bba5c6c4cd0b31) (w 0x3400749119222 0x37420e4b8f8e26 0x24962cd892481bb 0xea420388951099)) (q (w 0x5740b284ea9723 0x2b5e2838ad682cb 0x1d625cac10f13f9 0x50e27284eb0286) (w 0x2a5a44cc8991399 0x273c2c64a978186 0x2d1e1498b46939f 0x2e5e2a883e70b0d)))) (q (q (q (w 0x2362328c6510549 0x2e6600283e707d2 0x322c0c1ab0b01 0x291219fc33f066a) (w 0x14841bb4b9b8b3e 0xb8c2044b9d8a2a 0x144f14b9f8816 0x173e00285ce93c7)) (q (w 0xd4a2e9c0050ba5 0x142ee4353800a 0x175600285d48bbb 0x18622edc0050bb5) (w 0x1430d4619800a 0x185600286148c37 0x17d22f9c0050be5 0x1409645f5800a))) (q (q (w 0xda60028368825b 0x2362526c0051499 0x1408448d9800a 0x2e002800a8213) (w 0x2d62372c0050dc9 0x16bc3f14005800a 0x2e7c1644b598fce 0x2e8e30b86829743)) (q (w 0x5fc46c40e381c6 0x2b3439d4ba59482 0x2ea62148796974f 0x2eae0aa814b09fd) (w 0x1094257846b1429 0xfc2e785ea942b 0x185430780de8b9f 0x2eb61f4858c8bd7)))))) (q (q (q (q (q (w 0x194c1b483930aa9 0xe845444369914a 0x3436c455587ba 0xce427d4baf9006) (w 0x177416444fb893a 0xf5c1e18b5a9763 0x48402286d49767 0x484011811a976b)) (q (w 0x5640ab80ac976f 0x184433f83b082af 0x70c00c844a82b3 0x3f422340198382) (w 0xf841ee865681fb 0x112e47b85988763 0x2c7a33fc3891005 0x2c7e23e84790a6e))) (q (q (w 0x1dba5dcc9a30c6d 0x19341524bbb821e 0x14a42bc42a58cae 0x2efe2a58862977b) (w 0x2ef2483c4af120d 0x2425dec47908fe 0x25d41354bc18c06 0x2d5c37980c110b2)) (q (w 0xea42a583e316f6 0x122c46c49758fe6 0x1a7634e86ca9787 0x2b0a365c5a70b25) (w 0x16cc5de4ac3853a 0x44e08981dc977b 0x2f1641489ab1061 0x20b25e3c1b10225)))) (q (q (q (w 0x11fc23d82390d96 0x25fe4bf81c28d97 0x20c4416821b1779 0x2ebc4ba87e0977b) (w 0xb442a38389070e 0x20b425782db05ae 0x67c41486cb106a 0x25d65de82390ede)) (q (w 0xea41f180c5112d 0x16fc3f087f3175e 0x11ac408882d163e 0x12bc16d82d705a2) (w 0xf8c52a4b1f8a96 0x16fc5d78327110e 0x12bc16d82d705a2 0x20d4414882d163e))) (q (q (w 0x1b2c5de897516b6 0x1dbc0ce819f171e 0xb6c16b82d102ee 0x11f45dd846285af) (w 0xb5c40e86cb88f6 0x19462ee865085af 0x1e5a443c29d0701 0x15da3cbc47b08fa)) (q (w 0x25d623c847f0a52 0x2c7e2228b510885 0x11125a8c3570ca5 0x4e409b8811117e) (w 0xb0a45fc47d08f2 0x6c40ee4b8f808e 0x204429c88be9777 0x31c0618328917f))))) (q (q (q (q (w 0x2f2629488fc977b 0x1bc06080bb014d 0xf641d485d70812 0xff416d82d10fc2) (w 0x25541ed883103f6 0x7ec12d863f0d26 0x16443c58225044e 0x11fc099896d0b26)) (q (w 0x1e940bb813908f6 0x2ee5e4883105ae 0x291c1ee816711b1 0x1ba412f840909ce) (w 0x1a8431d868d0d86 0x47c072843d146a 0xb8418f80470fe6 0x10942358483132e))) (q (q (w 0x31c3c5888d117e 0x5dc3e0846f12ee 0x20a43d286cb103a 0xb5c05d85a3034e) (w 0x1f841d48133026e 0x20b45e488311236 0x16944df40bb8e6a 0x11ec23f80bb1006)) (q (w 0x6c44e140bb905a 0xe2441641378a5e 0x7cc0fc861a834f 0xb8603d8ae685a3) (w 0x4de09b83e30f16 0x1e9440180c70fe6 0x20d40d387e105ae 0xe1c39a882d0176)))) (q (q (q (w 0x9c05340bb905a 0x18dc1cf81a78152 0x1f8405980b912ee 0x77441882250f16) (w 0x1464294852f0a5a 0x1e9409c81330a8a 0x4e64ba88308267 0x4ca1ecc46b120d)) (q (w 0x1cd416b882d0176 0x4ce1d489768177 0x4e61cf83a90271 0x97a05dc0bb0edd) (w 0xe942b34637818e 0x9344ef488d8a9a 0x11e408a8444920f 0x1dba4bac0bb08fa))) (q (q (w 0x12cc46c48bf917e 0x149c1b5835a932f 0x11fc2a281b11272 0x14bc08a847d05b6) (w 0x200a08ac0bb105a 0xb6e3f083890266 0x1e94294852d1062 0x4543c5882d05ae)) (q (w 0x20b42a385410e6a 0x1a34070883486d7 0xd8c41888a51792 0x1e94063882d12ee) (w 0x4543c5807b05ae 0x3863f9834f0e6a 0x12bc2358a1104c1 0x15fc41a882903e2))))))))) (q (q (q (q (q (q (q (q (w 0xea44188bc90b5e 0x11e423f80e1073e 0x204405d810702ee 0xdac416853d12ea) (w 0x1e9406386cb103a 0x1f82070c73505ae 0x38641680e1070e 0x16ec2d88bc51069)) (q (w 0x2044070880316d6 0x20740bb853d12ea 0x2ec41681070d96 0x14ac4ba40e186d6) (w 0x1514416447f905a 0x26ac41440e181c2 0x200c2d285bb106a 0x14b441887e10266))) (q (q (w 0x11fc40880e10a52 0x4543c5873506d6 0x207416b87a502ee 0x20b405d81070d96) (w 0x58c46c40bb8ede 0x11541918303177e 0x21c41a881ff03ee 0x10942578aa51202)) (q (w 0x26344c585d708d6 0x11bc5628139103a 0x204424187c108fa 0x2ec27e88290a56) (w 0x26dc41a854b08f2 0x1ec294883108f6 0x1f844b6878b0e6a 0x151c33f85410a5a)))) (q (q (q (w 0x19fc099873481c3 0x1e2c2a380e10f4a 0x20c429687e112da 0x1f82070c5410a52) (w 0x1bd4490891b109a 0x16cc41883e316f6 0x200c562881d095e 0x20a423e847b0b7e)) (q (w 0x3842d388350b7a 0xf8c17041158fe6 0x246c09b87e08273 0x1cd4063859b106a) (w 0x16c440181150f4a 0x48a09bc7f301c2 0x1c4c577804701ca 0x216c37383270d3e))) (q (q (w 0x246c3f083a90ade 0x20c405d84830ede 0x11ec336881d026e 0x31c2d1882908fa) (w 0x1e9407085a51006 0xb5e45f8735022a 0xb860f881b11771 0x246c3f042d785ae)) (q (w 0x1e9416b878b0266 0x1cd409b8831022a 0xb5e07085a51006 0x1a3442c82e11291) (w 0x172427f831d081a 0x11ec1fe80c70752 0x1e9407080bb08f2 0x20c441a8735022a))))) (q (q (q (q (w 0xb5c48d87e1026e 0xb6a16bc5450cfe 0x4dc41887351236 0xb5c3c581150f4a) (w 0x2cd44f342d78a8a 0x1e5c0e4881d01ca 0x15a43b786ed0bce 0x20a441a84830a96)) (q (w 0x1ec40185bb0b4a 0x20443f081fb0266 0x14bc295852d0f16 0x1e9407080bb05ae) (w 0x1cd409b8831022a 0x3861138bbe8177 0x12bc2a58aa70b11 0x4de1f18406822b))) (q (q (w 0x27c4273825310c5 0x1ab442c86c10dee 0x12bc24186a91202 0x248c4e642538a96) (w 0x2efc460825a85af 0xb8611c826c85b7 0x161a1a8c1ab0381 0xb221b5c3e50972)) (q (w 0x8a452e446f87d2 0x11ee1c18afe88f3 0x102420583a30f91 0x153c0fb856888fb) (w 0x13fe2a589cc88ff 0xed2336c0c71689 0x106a33fc6170d06 0xb9c33f46cb8706)))) (q (q (q (w 0x1cd60bd86188e27 0x26c23b7c345083d 0xb8c276478b8426 0x8ac11486188f2f) (w 0x1f061a7897c8f4b 0x111a3f0c0831369 0x141422a42af855e 0x200e25789cd0fe7)) (q (w 0x1152408c3ab14fd 0x20b240ec16302ce 0xc0427540bb8176 0x20434248298612) (w 0x20c61fb8b9a905b 0x177441ac2a306fd 0x25d63d28bac917f 0x25f61418a4f06c1))) (q (q (w 0x22ca4c6c3930d9d 0x26d61f4837b060e 0xaf403483150555 0xaf41a1838a937f) (w 0x34c21149c3857e 0x28d6126874a9423 0x287a527c48f0ad1 0x15a253fc3bf079a)) (q (w 0xb9c3224aa58a9e 0xc1400b89368c8b 0x21341ca837f0122 0xd3c1b1836505ce) (w 0x152c3e082c8872b 0x722553c3e707d2 0x80a59ac1f901d2 0x7f45274b45824a)))))) (q (q (q (q (q (w 0x2a960fa8aa4949f 0xc1e17f830709c9 0xa7c2578b97126d 0x2eb611c826a9737) (w 0x2ee62a981df0b15 0xed43418649035d 0x2ec47b464985ce 0x125617584948d07)) (q (w 0x23de1d683a50cad 0xd4224bc497088d 0x19141b2435183ee 0x78432a464586c6) (w 0xbac3cb41e18726 0x1956414838f0cfe 0x16523cbc1b90d9d 0xc141bf48298476))) (q (q (w 0x1c941a780050592 0x2f1628d8442800b 0x4ea11ac0bb0469 0x2ec119413b8176) (w 0x24ce05d89328467 0x255a4b3c0bb12cd 0x2ec10749578176 0x264605d8990841f)) (q (w 0x812495c0bb1255 0x2ec4ee42058176 0x256605d895893bb 0x281a4e8c0bb13a1) (w 0x2ec4724a078176 0x262605d898891cb 0x83210cc0bb0431 0x2ec504420d8176)))) (q (q (q (w 0x3605d800c9413 0x27224fbc0bb13ed 0x2ec3df49c98176 0x29ce05d8a728f7f) (w 0x29aa514c0bb1451 0x2ec4814a6b8176 0x66e05d819a9207 0x2592081c0bb0205)) (q (w 0x2ec57049658176 0x2b4605d8ad095c3 0x7325aec0bb16b9 0x2ec53441cd8176) (w 0xcfe05d833e94d3 0x260a225c0bb0895 0x3436d40bb8176 0x2f2e18283ec9307))) (q (q (w 0xdfa100c5f30401 0x256c2f745f3853a 0x28cc0c38193039a 0x8d2519c0cd0482) (w 0x2f36135826f0326 0x99a5e7c683142d 0x2f4e1198bd1839a 0x9b25eac00d0d01)) (q (w 0x7325ebc235039a 0x2f66137826b0462 0x82410c81cd0f61 0x1bc47a420997b2) (w 0x1ec64368a088433 0x47a436c24f15f5 0x1240184afb81f2 0x2f760fd856e97b7))))) (q (q (q (q (w 0x7025efc03506fd 0x7e430c4be18a12 0x1e0a5f2c1f317c7 0x15aa5f3c72d00f6) (w 0x109421f4be197c2 0x1cdc03d878c97d3 0x2fb603d872e97d7 0xaa415e4bef8f0a)) (q (w 0x93c5c64bf18662 0x161518004971b 0x119c18e817713b5 0x276e08782bd176e) (w 0x11025f9c1a10241 0x1a0c54c4bf58906 0x8760d8821d1326 0x92c341899111b9))) (q (q (w 0xea41d683ec91bb 0x85c5eb4993871e 0x85e2d68bcd040e 0x2dc107818900c1) (w 0x2f3602480a5015a 0x24a030c05700c1 0x65c09d4bd78076 0x7cc1b44bf78316)) (q (w 0x10942ea81ad0386 0xda64528365050a 0x260210bc0cf042d 0x2fee29c8bf981ee) (w 0x2ff612482430275 0x2f425ffc0db0411 0xc4c2c84bd18136 0x1b3a2c8c2ab0622)))) (q (q (q (w 0x2a3c2ee843103c2 0x7861b281c50386 0x25aa218c0ef1301 0x6241074c018192) (w 0xcec027806b015a 0x24b417782bc9807 0x301e04086d4980b 0x1912604c94306f5)) (q (w 0x7140f08c0b803a 0x1ffc5a987fc83c3 0xd940f08362981b 0x303e0bd825a83c3) (w 0x13f6260819709f9 0x1b4a608c2851761 0x43c0ee4c13915e 0x2f465e880a6982b))) (q (q (w 0x29c5e9c09b17a5 0xbdc0ce8054982f 0x8cc60b80a304ce 0x72c07780f517a6) (w 0xbde2dc8bfe80ab 0x2a625ffc55b0275 0x3ec54cc99117fa 0x1b6260bc1b103aa)) (q (w 0x1e42ee477d8efa 0x9fc6094c1980e6 0x306e25b85889827 0x2144452842512f9) (w 0x2d4c4f08ba8983b 0x16d4199841e983f 0x28f651e825a8667 0x139a610c19f12cd))))))) (q (q (q (q (q (q (w 0x1144ed4c23896e 0x30961bf86d5053a 0x83c19e816d09f5 0x17d4318822c867b) (w 0x2edc082811a984f 0x30ae12188e49853 0x30b606f860f0cad 0x2772617c3f116b5)) (q (w 0x2f665ec82e1030e 0x14bc0e789a51531 0x305c3e68a998362 0x53402281189863) (w 0x2e442780510146 0x46636d81dd17fa 0x279c427ca1d0f19 0x1c9c1298a129867))) (q (q (w 0x2cfc3c28a1d0f1a 0x464083810f0f0e 0x30c4393c78f019e 0x27842314c3580de) (w 0x30d428c88c6986f 0x30d60378c310f1e 0x30d44038a990f05 0x231a61cc3e300de)) (q (w 0x30c43c78c3b91a2 0x1e0c3be8808987b 0x1bc1f18c39187a 0x165428988c68efb) (w 0x1e3c3c985a5049a 0x7543e64c319862 0x77408589911873 0x23760d8883f11ba)))) (q (q (q (w 0x169448b4c3d96de 0x2372620c78f187f 0xa0415e4c439532 0xc4c1878045188b) (w 0x1e3426886a90bbe 0x1e142d184ad1426 0x144c29585950b32 0x1e1c3c785e50f22)) (q (w 0xd6c16a84d08bbf 0x117a16ac5270b32 0x1443738031116a 0x15244ad89bd01e2) (w 0xd74216842b05aa 0xbe401842d5869e 0xa5407c8031888e 0x1e3416a878506b7))) (q (q (w 0x177c02285410b46 0x41c085810f0db6 0x17943c883a903ba 0x1e0c3c78793049a) (w 0x52c09d42d59862 0x1145db811f02da 0x10ae36d81b503b2 0x166222fc99509d5)) (q (w 0x93416a851f0856 0xb561ed8c430f26 0x1f32215c06f0efa 0x1bc54c451f982e) (w 0x305e12481dc8efb 0x147a621c20d0216 0x30d461d477d8efa 0x1c8261ac77d0f1e))))) (q (q (q (q (w 0xd3c1d48ab3018e 0x32c5e686da9877 0x25ac1cf8701008e 0x1a2c39080c71566) (w 0x1bc1a7884d10ae 0x311e3c88acd0f1a 0x311a624c9431099 0x10ac61a87831876)) (q (w 0x2d9261ac77d0f1e 0x30f439e880b018e 0x42c0ee824b1082 0x237429781cf1322) (w 0x2d960d8834f11ea 0xfdc6184c3d80de 0x2342618c79300de 0x2d9c3c84c4796ce))) (q (q (w 0x31c62385410b36 0x1e4c61887830e42 0x10ac61a8c3d0f1e 0x1ea41098c388857) (w 0x3342df8bd896cf 0x30d61f187831863 0x77c0b381490401 0x212c459856b0ace)) (q (w 0x15020a4c54b0752 0x8063c885b311a2 0x312437586f90292 0x1de461a8c310f06) (w 0x23723bec77d0f1e 0x8743d648dd80de 0x237429781cf0426 0x2f6210ec06f0362)))) (q (q (q (w 0x1e4c2d388dd819a 0x8743c78c3d8ef2 0x10c210ec42b0efa 0x7741248bfd1322) (w 0x6c44c8810b0857 0xf8c5c844318a5e 0x231c15e86d9063a 0x295c13d81dd022e)) (q (w 0x14bc0d8811797fa 0x42c5ff477d81de 0x1a6413e81dd0a4e 0x1df45ffcbfd04fe) (w 0x2042188a1b01de 0x147c29781b11532 0x2d9616a8b648efb 0x774293810b12b5))) (q (q (w 0x2ff4358827f04fa 0x6c42188a1b01de 0x2d94623c0810a5e 0x2ff228fc51f0efa) (w 0x15023bec1db16da 0x45c5ff4b658b76 0x311c077852f0362 0x2a6404084311436)) (q (w 0x46a08bc51f16ce 0x8940a8c151029a 0x1e3c29481db03ce 0xf8c1d486d68a3f) (w 0x2d9e6198a998f06 0x1b5c1d48c3f0f05 0x2d9c16a879316db 0x275c083810f0f0e)))))) (q (q (q (q (q (w 0x14ac46887850a3e 0x2ffe0f882510f1e 0x76c08cc0b30231 0x25aa0ebc11703ae) (w 0x1c0444ac84d112a 0x1e0c0c483e3018e 0x1e343c788c7176e 0x2b3439086db1867)) (q (w 0x45c3c782250276 0x544623c1b504a2 0x87408b8bff03ba 0x1c9c54c4c4b83ae) (w 0x76410787910e4f 0x45c10e8c4b0216 0x54447e82249533 0x5463c781dd036a))) (q (q (w 0x1b5c1d488c70f05 0x544085820f0f22 0x75c54c82d50f26 0x45c3c7821d17fe) (w 0x13cc15e41d784a2 0x8962d185930b22 0x166429e83fb1709 0x120c36284ad0b26)) (q (w 0x48c0bb82250f1a 0xac2128b670f26 0x1b6c3c38021005a 0x7743c28107021e) (w 0x146429588d10a3e 0x8960f8878f0a26 0x13ce1ae877d0111 0x147e0a68b610111)))) (q (q (q (w 0xd7427981dd188e 0x45c12881d7044a 0x13dc2e444f3843a 0x2cfc22385410246) (w 0xb40158b670f0a 0x1b6c3c387910042 0x41c085810f041e 0x7c43c7858309e6)) (q (w 0x45c12881d7044a 0x147c34144f3843a 0x2fa0a8c35d02a2 0xf6c225851f96c6) (w 0x168c3c183a90dae 0x5344ad854116d6 0x1e44010802b0246 0x43c0ed820f0db6))) (q (q (w 0x13cc3c981510216 0x75c050809f044a 0x94408b878f043a 0x146408c89d6813f) (w 0x1b6c02880a28143 0x45c5fe80b90166 0x62c5db4051813e 0x3c45a140b39866)) (q (w 0x1b6c059813b0233 0x1440ee81b50e42 0x2342028c1170142 0x1e4c3c780a196da) (w 0x1e442cd88928167 0xe7c46387830752 0xb543c980b30dae 0x1e3c10e80510167))))) (q (q (q (q (w 0x200a028c09f022e 0x19dc4a186ad0df2 0x1e0c1f1884d02a3 0x150456685b10f1a) (w 0x1e3c39388d10f22 0x43c0ec87870166 0x1e3c10e8051020e 0x2d0a028c09f022e)) (q (w 0x1441ae80890056 0x26a45fb4089822e 0x23443c289ab0f1a 0x2ce0bb85130a56) (w 0x1be456688030f19 0x19dc4a187910d5a 0xf8c36b884d0752 0x1e1c05988c70f06))) (q (q (w 0x177c3c140b38f1e 0x1e3c05083db1882 0xdfc561840c8143 0x199445288570d1a) (w 0x1e4406383a906c6 0x15045b5859b0f06 0x48c05987930142 0x84016802b0e42)) (q (w 0x43c0ed81d90db6 0x14404481070216 0x1e3c10e834f013e 0x46436d4051822e) (w 0x27e00885da8113 0x522050c3db1639 0x199447d88710dd6 0x1502059c3a906c6)))) (q (q (q (w 0x2cc10041498b66 0x30f46188c350f06 0x1502059c779069e 0x14405941d78b7a) (w 0x14610e81170f1e 0x25b2059c43117f5 0xaac15e41179332 0x2ce059811683b3)) (q (w 0x27342c38af90f0d 0x80607984be822f 0x2fca10ec87513e1 0x84c02a4225808e) (w 0xb56262846280ab 0x91a218c3bf0de1 0x1bc2123c13b12b6 0xa0c33f44c587ea))) (q (q (w 0xcce1fa833289e7 0x14f609d819500d1 0x1c5a2c8c3f90de1 0x31438b45df8306) (w 0x1df625789688e4f 0x6cc50184bf0275 0x47c0918169041a 0x8364c789bc8367)) (q (w 0x2efa123c991048d 0x21d637084bf90e2 0xb2c185829b0585 0x3dc0d9429b85da) (w 0x4340c4811a8367 0xe4083811e85db 0x23f65e0867a9127 0x242036c09900d9)))))))) (q (q (q (q (q (q (q (w 0x5b45da49698072 0x26ae2cd896c931f 0x23aa54cc673117d 0x2b0e1f0831f053e) (w 0x209258ec3a90ccd 0x5225b3c7a10b4e 0x75434a4b6b8a5e 0x2f0a5b5c22116d6)) (q (w 0x16c448b4b6d8912 0x23be4778360970b 0x23bc47d850512e1 0x2b8a4b8c48306c2) (w 0x159a571c3db0482 0x23bc47d85050dd6 0x23be246828306c2 0x2c6a5e0c4c70de1))) (q (q (w 0x2f0e2d88b1b879e 0x10c25f9c0db17b1 0xa342234431879a 0xfcc3784bf78932) (w 0xfec2c84bff87de 0xef41e589828b23 0xd940de843e877b 0xf2e45288510ca6)) (q (w 0x6b41f488bf0ea1 0x1994075842f109a 0xd944788ae90ce6 0x10942a5834f0796) (w 0x1143e643cb80f6 0x10be1bf829d1386 0x270e0e484391539 0x19ec33985e710b2)))) (q (q (q (w 0xa042178ae983f6 0x1ce403d89770796 0x1443e5834f06ba 0xa92217c83f0a96) (w 0x21341bf83e9006a 0xd3c2fd86730122 0x21644e187bc9863 0x15b41d28c3111ce)) (q (w 0xd3c39c807b12ee 0x10bc2a581fb0f96 0x16a441f881500a2 0x270e1158a3c885f) (w 0x72459a80eb0dca 0x18ec379866f0bce 0x25da51ec3650f7a 0x213418387391326))) (q (q (w 0x1ba442b86c706fe 0x120c1a789f10dc2 0x30ce02887cb03f6 0xdfc42683071325) (w 0x188431388570d8e 0x1ec4bb89938386 0x1f2c61985090e72 0xd3c028848303f6)) (q (w 0xfb2619c583106e 0x1b1c1bf884d060e 0xd3c37086e910ae 0x2a742848992986b) (w 0x1ec0fd834f186a 0x1444bb83a5075a 0x10bc61985c49327 0x10be128883d102a))))) (q (q (q (q (w 0xdea611c17b1845 0x1b945cc88d90542 0xa860e181ab1846 0x15b43de83cb1861) (w 0x308e1d2834f0a96 0x18a415f860112d1 0x10e41bf81c9053a 0xd3c611828115d2)) (q (w 0xe240fd854b12ee 0x1443e385a51076 0x22fc23749698b76 0x11be1a78c31109a) (w 0x179c42b81c3035a 0x1bb4370885901d6 0xe944b485690c56 0x1cdc2a589770ada))) (q (q (w 0xd3c5f587c71076 0x7ec2dd85a5036e 0x3094398496980a2 0xd3c5fa8aef0502) (w 0x1a7c37088570906 0x27c437486c70dce 0x1cc25fac73d0a96 0x145436788af084a)) (q (w 0xa745fa8545037a 0x1b8442b834f06fe 0x1ec441807b13e2 0x30d2367c05103f6) (w 0x2cd41d282850542 0x1b3c4c5856d06ca 0x215c45a86c7084e 0x1b8437386e90bce)))) (q (q (q (w 0x7ec1a789f10dda 0x1cf2213c0510906 0x109c2a587d31326 0x16941fe89690906) (w 0x22bc5468c36884f 0x19cc41a46cf821e 0x1ec1a787bd147a 0xb0c18582aa906b)) (q (w 0x25a6140830b857e 0x1143678823106a 0x146442087cf0d32 0x16ec1c488c70a2a) (w 0x19fa5fac5a500a2 0x1b3c4118753053e 0x25f446385150a32 0x240435088fb06c6))) (q (q (w 0x70c31086270c52 0x2fd428485050aa2 0x21043e783fd069e 0x20e439d805100f6) (w 0x10bc2d284270b76 0x23c43cb866492fb 0x1144b4879786ca 0x1b3c41184250d32)) (q (w 0xd3c46385150a32 0x1ec1c485a50b76 0x25f421784270e76 0x224c50948f180a2) (w 0x39430189010122 0xd9457b866f0cca 0x224e282850900f6 0x25a61f4829f15b1)))))) (q (q (q (q (q (w 0x176456cc85708dd 0xd8c04c8665114a 0x25a4164867f0c0e 0x12bc44982850506) (w 0x145428c86cf1046 0x1f3c1fe834f118e 0x20e439d805100f6 0x21042a885050a12)) (q (w 0x16ec4be81f311e2 0x14421784270b4a 0xafc17e82aa884f 0x1a140088045126e) (w 0x2c322ecc2810f76 0x19cc237866f035a 0x1a143de83650022 0x145428c86cf0bb2))) (q (q (w 0x16ec3dd8389118e 0x1cbc4bb83a5075a 0x169440c8bed03f6 0x109c40b834f00a2) (w 0x13dc2234427885e 0x11407c82950246 0x13de0618716885f 0x17660bb81a111b6)) (q (w 0x160c2e2842f0f99 0x111a3ddc42704a2 0x1f34449c0f9052a 0x1f2c4c9848111e3) (w 0x20fc2d488370e72 0x20f421383fd0f76 0x25f619b86f08f77 0x213257bc8690385)))) (q (q (q (w 0xe52586c37f1796 0x18a442b860111f6 0x17ec0484bcb8c42 0x2fb600e80150f7a) (w 0x109e3dd8b3f084d 0x20f440381330e71 0x21323ddc42700a2 0xea41f189491282)) (q (w 0x2aee0648aba9283 0x3940618a5b0391 0x13e41a381230e16 0x2ba41bf829d057a) (w 0x1b6461180450502 0xd3c2e4880b0a96 0x109c3db81fb04a2 0x264a27cc05112ee))) (q (q (w 0x160c2d188050906 0x109c3db87bb09f2 0x6dc5f387fd0e5a 0x1cc227cc051084e) (w 0xd8c61283dd000a 0x22d4363837f109a 0x1b8437386e910ae 0x120c4b88bdd0502)) (q (w 0x250439e85a30e6e 0x23bc028813303f6 0x2502002c34f0752 0x3945774bf583f6) (w 0x4cc002872e984b 0x163dd805109f2 0x276c41182a306d1 0xa0414e8699008a))))) (q (q (q (q (w 0x1b1c4cd836506fe 0x195c47388a510ae 0x17e42ff83e307c2 0x23c57383a70bf6) (w 0x155440b87cf0cce 0x31c028834f00f6 0x109c00288090e76 0xf8c57340058f76)) (q (w 0x31c09c805086d3 0x172421786d88273 0x224c36c442f84a2 0x1cb44c9848109f3) (w 0x10bc2c18b15100a 0x109c3db87bb000a 0xb2c17781d8885f 0xa544498b39125a))) (q (q (w 0x2c5436a80f9008a 0x7ec09989410e7a 0x1443dd8005085e 0x24dc008869883b3) (w 0x10be3e7834f1086 0x10bc41185f316a5 0x17e4452885706ca 0x199c04783a70bf6)) (q (w 0x155403d842d069e 0xd3c39d807b018e 0x764404800500a2 0x2e40534005884e) (w 0x42c5db40b997a2 0x2e40ecc26513ba 0x2054241898b073e 0x1f34022883706b6)))) (q (q (q (w 0x9945e980a886b7 0x42c4ee44278326 0xaea217cb6104ce 0x105421880bf062a) (w 0x109c5e9840f082e 0x9c217819304ca 0x1f34022835b005a 0x1ce403d85c10472)) (q (w 0x222c2d6883f0a96 0x14028834f0f52 0xafc19682aa805b 0x262c1e582810586) (w 0x1e7c36784830f42 0x2cfc28a8519008a 0x1e541a785450d2a 0x1eb42a5807b0f4e))) (q (q (w 0xe9446c42bb8712 0xaec3914315875a 0xb42df85a50b76 0x109a016c00500a2) (w 0x76405c8267004e 0x262c066839f004f 0x1ff205cc6d90472 0x2e424084831126)) (q (w 0x202c402854b0db2 0x1e745f385a70b7a 0x6dc1a7802d100e 0x20f2016c00500a2) (w 0xb6002802d10f6 0x15ac42581f10f85 0x19cc4a188590df2 0x2acc426819f0182))))))) (q (q (q (q (q (q (w 0x160c2a583e30b86 0xea43d483fd069e 0x67451240b9907a 0xaee0f88a3283b3) (w 0x120424188931029 0x1f3437582bb0ade 0x1ce403d836311f6 0x20f41d483fd069e)) (q (w 0x2e441f85ab106e 0x143d48051005a 0x1c8c03d86d68173 0xea402887ad07c6) (w 0xaee01680050f56 0x13421adc0050e45 0x186c2cc815b061e 0x153c0ff82bd13b6))) (q (q (w 0x15bc14082c90a92 0x120c4b888ef137a 0xa5460243cb808a 0x1141e5879f1126) (w 0x1e9c3ca824d0d2a 0x19ac36380b90b46 0xea41b188fb0dd6 0xd3c01680050f56)) (q (w 0xf841ee829d00a2 0xaec426837f07b6 0x1ec1b1866510ae 0x1eac1d48051069e) (w 0xaee002835b005a 0x1bf21adc5bd0e6d 0x30418e832703b2 0x1cf41f18ab31722)))) (q (q (q (w 0x7661d4834f0daa 0x152c5bd84d91315 0xd6a1e5c3a9069e 0x2e415d85a703b2) (w 0xf2c20341d9805a 0x199445288710d1a 0xd6e1d4834f06c6 0x1b5a0ecc1d90e75)) (q (w 0xea441d83cb87c6 0xf8c1ad440f80f6 0x314193840c86b7 0x105e15b8446882b) (w 0x14ac07285450246 0x120c2848819038e 0x7c42b7856b0902 0x674068823904ce))) (q (q (w 0x103c1ad84150e36 0x23ec2f3868d0dd6 0xea41b1866f114a 0x1a62207c07b069e) (w 0xe7c11c80cd004e 0x16841f1807b0dae 0x169c2de81d9081e 0x1402880b90576)) (q (w 0x98c5c54005805a 0x7c27b4027839a 0x2f43e68ae70bb2 0x33c1a18b0f07b6) (w 0x7ec03d8977073e 0x3a4150402d80a2 0x18ac57485e70d8e 0x27c461186ed0dd2))))) (q (q (q (q (w 0x1ec0fd834f0906 0x25dc1d283ad0a96 0x1b8442c8ad88173 0x70c24081ad153a) (w 0x2e440a8bcb1126 0x7ec3e587cd0022 0xe941d6854b00f6 0xb441b805112ee)) (q (w 0x1574483402d907e 0x107c19683370de2 0x25dc1cf83f7019e 0x20f40028807005a) (w 0x4cc02887a90e72 0x20f402887a90e72 0x2e619c8502805b 0x2f601680051841))) (q (q (w 0x766016800517e5 0xb82131c0e51671 0x1c5c150c19d01a2 0xd8c452868d082a) (w 0x20dc0ec88070752 0xb439c807b017a 0x20f40028051069e 0x8ac0bf8b98805b)) (q (w 0x299c46d8ae70452 0xb40028916817b 0xfc41e68b5a82ff 0x2bca0ecc4210846) (w 0x14ac2a042bb8712 0x21344518a12881f 0x7741ed84ad020e 0x144c12685950b26)))) (q (q (q (w 0x43c39844218a32 0x1cf4126842103ba 0x1504441851917ea 0xb400280510a8e) (w 0x14016840f0e5e 0x2a9c43444278e46 0x4457488bf08de 0x6b41d286d9106a)) (q (w 0x152c2b68b1112ee 0x7ec03d834f1016 0x109402881330f6e 0x1401685410842) (w 0x1b640788bfc885f 0x91612288e48863 0x77415984311671 0x10bc3ff810f115e))) (q (q (w 0x151c2a085150a32 0x144099802d000a 0x103c02881330ffa 0x101a217c005005a) (w 0xf8c5bd898b12e6 0x10c61d4834f0a96 0x1e9a237c4210f59 0x11bc2a58431137a)) (q (w 0x21c4207879f0a82 0x1bac452868d0cca 0x1e741d4836311f6 0x9143d64431869e) (w 0xacc5bd8b390242 0x2b1445781dd095a 0x15042a385150a32 0x21c421887a1021e)))))) (q (q (q (q (q (w 0x1e741d483630cca 0xd3c213807b085e 0x5fc016800500a2 0x2102213c73b048b) (w 0x5fc40484210272 0x142a087ab084e 0x4820bfc02d048a 0x7741598b391856)) (q (w 0x208c0878421915e 0x150428a851902fe 0xb412280050a8e 0x5fc207881682ff) (w 0xb60168005048a 0x20a44db810b159d 0x5fe28c851313fa 0x43c45782b30241))) (q (q (w 0x5fe5ca817e848b 0x16016800511b9 0xb62a0851902fd 0x2ec20bfc9dd04d1) (w 0x30b2134c2a3053e 0x25a45cb82a302c6 0x30743a988e11006 0x19cc1a78425095e)) (q (w 0x250c37c86770d5a 0x741b24427909a 0x239c45281c50c8a 0x3240c1825e885f) (w 0x11be02c80688863 0x22941b284f306c5 0x13de1418c1089e7 0x17060ca81890275)))) (q (q (q (w 0x201a29ec0090a79 0x1ea42d085b907c6 0x1b42e945d98ac6 0x2a3c01f85ed0c0a) (w 0x23b433781f30bce 0xa142e8406d86ca 0x244061806d0506 0x1ec27985fb011e)) (q (w 0x14243cb8a3c80db 0x1b40d684f70a1a 0x1ec0028563069e 0x2f7c04844f780a2) (w 0x13cc286c5fb0ce6 0x1f2c2b1834f09ee 0x14439c85d900f6 0x167c41f83e707d2))) (q (q (w 0x17b2279c005100e 0x5401f80ed0c16 0xfe04780910186 0xd941b180030c91) (w 0xfc2fd88a5085e 0xd3c0e189a703f2 0x1f3201fc07b1796 0x1c5c1a282bd052a)) (q (w 0xdfc0618039053a 0x180c42b808f0122 0xd8a217c66f0cca 0x10bc2e8c3650e26) (w 0x1f2c2b1834f085f 0x14439c85d900f6 0x167c41f83e707d2 0x13cc40a8005100e))))) (q (q (q (q (w 0xf42ed87a489e7 0x70c0f980988ba7 0xa142ee81ad0be2 0x239c452860706ca) (w 0x23c33385fb13d2 0xd3c063807b0f96 0x1ce41ee83e100a2 0x26600284f30bb2)) (q (w 0x10e446c817b09d9 0x2cd40e189a703e6 0x14543ea45ed80f6 0x56c0bd88af041e) (w 0xdfc46c8821053a 0xd942f681ab117e 0x215c3638697166a 0xffc4f488e7114a))) (q (q (w 0x17e42ff8603074e 0x404786670bf6 0x1f2c1a78099000e 0xf741f0805100f6) (w 0x155c2ec8739018e 0xf8c41f859d106e 0x26ba04cc00509e6 0xffc3638143095a)) (q (w 0x23c33385ff074e 0x1ec3e58563069e 0xf741f0805107b6 0x155c2ec8739018e) (w 0xf8c41f859d106e 0x26604c800509e6 0xed425a865d12e9 0xca451043b58e26)))) (q (q (q (w 0x95412b865b0392 0xb1c2a8858b0f4a 0x2cd41b28283076a 0x179c45286c70df2) (w 0x19cc33b89430186 0x213436b8ae70cf6 0x1ec0028563069e 0x7e44bf425780a2)) (q (w 0xb9c38983b5096a 0x250c45286f906ca 0x213436b8bcb0ce6 0x158c163c07b069e) (w 0x16d441b825700a2 0x167c41f85b90f52 0x1ce404c8005100e 0x2ea441044f38f96))) (q (q (w 0x15445cb89cd095a 0x229449083948be3 0x1bec37986f50c06 0x95c40a84f30be2) (w 0x16d441f87a9106e 0x14403859f0b72 0x14439c807b0f96 0x5e446143958132)) (q (w 0x167e0638ae689e7 0x1ce403d8099072a 0x31404645f380a2 0x482303c03912de) (w 0x12d43084027804e 0x80c21c862d09ca 0x70c4d38bb9028a 0x1f0c4d6414580f6)))))))))) (q (q (w 0x101438b819d028a 0xd9457380c1018a 0x179c45286c70df2 0x19ec33986771286) (w 0x1b5c42683a70742 0xe5410d807b0f96 0xd3c02880990e72 0x16dc41b85630b42)) (w 0x51600285f30f52 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9297920179767735935061),(4,7674633757517434462344),(5,25389877416323669033009156),(6,119860593524869),(7,9664757776),(12,6247229765882061438279230744051718),(15,7674638256168252850309),(19,1157531218449055880),(22,9445881520549575270569),(24,623994323798500117755466940549),(31,11327819764938919069062154810039256537724822429702),(40,6235476935654773530676),(42,869294245227528340),(48,6494042131851214160008),(54,92797499525529997612981911531388724046613263616778246),(68,810743052025249844),(76,636376139828978503962292052053),(79,1824030971037630470),(80,140754603163743),(88,936845489248239752),(89,9187293793157100044388),(92,1153054011597365424),(93,1040433780048076967),(94,1416241614287347694560132736710065642056876049),(110,9445746396616225054880),(111,161631296610310),(112,14094172729670303096935),(113,2515281262251981731508037960171586),(118,1315106069726666756),(125,12148121733),(126,1062975419295572101),(129,9408979025202096021672),(132,32038858743756181790359570),(137,1035932379846656168),(138,38388006967746293205024828),(139,63475687685751986537701670216299954228),(140,95119098560645),(150,1806001728584532012),(152,9261364528668149719208),(153,4612122914324849532953),(155,12987079838376689066064),(156,3428041691827482367688912876871705),(157,12483674284),(161,500916249433740747871160036878566971506754),(162,636376139828978503962694705237),(164,139104933019841),(168,103670075013913113367658534),(171,1067474069577007252),(172,262472305979671137239970709570),(176,13208337187768912715823),(178,13577312602188096593959),(191,1153027620231053486),(205,132504104681649),(211,990895282853200005),(215,1459221259950268420),(217,1139536611954204808),(229,103366241058964),(230,106115355779241),(234,103366241099909),(235,136905574195393),(236,77379554463061319026475032),(240,37728802559536495684825740673371315235551763906566),(241,208915598762076),(244,9298023808193998979227),(245,38388006895683750760792096),(247,1126004373065261210),(256,1139536614974136489),(258,106115557138606),(260,1153060605781156000),(262,7708197100478707265419444872773700),(263,16980091054),(264,314474553079800153585719427120),(266,1139516820744937641),(267,140202833617065),(268,16980025365),(270,13614260143428863828028),(274,132502493905041),(281,12953575596),(282,140200686117036),(286,13208364209916567396422),(287,1720444882952806462),(290,1040455773300588713),(291,140199880671404),(297,888879336213870784220666568769),(299,15438527295453012996924935869834771971681964007449),(305,127004935520293),(308,2150190460839210870385628521054212),(315,218259904036963),(316,1613956),(317,1630340),(318,1728644),(319,1859716),(323,1459212463857246212),(324,1468220762757849094),(333,8412688191693192757380),(336,140750441750673),(338,262474119257666047147430658054),(339,13503584177088541343790),(341,15436726471),(343,1062975419496824969),(349,9445854494552758141088),(355,95044010363630345908744457918604089869112295089938457),(356,15053020595190753755202),(358,1679492),(360,15089914069593136472110),(361,1695876),(362,1085494518957334694),(363,314473646385412919117069566022),(364,1794180),(365,314474553079777614144354091056),(366,136901815607429),(368,140750441808032),(374,1040427732532756625),(379,139103321989289),(380,138554573168781),(385,13208337187768711651407),(387,13577312604388730724423),(389,126458334314632),(390,9445818456959310536864),(394,2535563671855448907461402672087084),(397,1071978770998018193),(409,9335137992517053178016),(414,9445872508951267483837),(415,1013429776952729733),(416,8892253978219376681096),(420,72846082459336082153635976),(424,1387177408666705956),(425,262468981064678267941168398340),(429,38388006967742993730805780),(436,38386973832974674923036692),(437,14093884496543895789647),(440,990910679573102740),(442,1031443076219551892),(444,9261364524272049627284),(458,636376139828978503962359160917),(459,124826092304153396034289690),(461,1121523314164293729),(462,9224385468831423414426),(472,119687567288493311217205314),(474,285857938287773657948827920787178386273595109281374252),(478,9335065932723052249140),(485,4685909894469455093780),(488,9445881522748665798861),(492,38388006967746293205024816),(502,311992929976338370547801489474),(519,17181909221),(522,12987016787981905371153),(523,1062975420704784521),(528,8523413694878556954790),(531,21103786607845476321400636187920212034),(533,1098977826827477158),(535,1520406955236685086660641118506085290637869705205513396244),(536,11806425167262682431505),(541,107598567378292548068548676),(547,129757741613220),(549,1148555359906676908),(558,7748752081750438496603893685411872),(559,13023910283276955811888),(564,945889561695021247654955565143),(567,7674777876553801015432),(570,125909249728676),(572,1720444884026400827),(573,8302034753247149031569),(574,8276094665860639745236720700375072),(575,1711436585125765173),(584,2271899778577775274351287710793772),(585,13429788193594314162220),(586,13429788191944442880044),(587,1139543212245418148),(595,1080994217999302828),(596,1135039063399170220),(597,1135037413527748780),(606,15053047628335000698926),(607,15237582630763826569278),(610,1117016417613070540),(616,1080995317645164718),(617,1144046262788145326),(618,1144045712428351662),(633,314470018906806646047871598609),(635,126472415526295751518454600817845854922452153795813382),(636,1062975421174587488),(637,1153060609002946765),(638,77380661380311127124451497),(639,14093884498193834369118),(646,15348082927575582801927),(648,1927607717301207090),(655,72544367756494956485935258),(670,62871005569952444725706888),(673,1148554810553467073),(682,29319808824936074953621524),(690,940942028867007175288410374204),(694,309521885785468468857410125844),(702,1153060608667254972),(704,11363577188362718978073),(712,140204377366732),(719,29319919505400516070023188),(720,141295700901952),(736,102266461036689),(743,2435051291319650533380),(744,56494705102122083274512523221138948116),(745,172881056005580874663032708443925809012742),(746,1787965337157812228),(747,4612100396326377136148),(748,9482766000938252165184),(749,1823994134176776196),(750,1842008532686258180),(751,1116971880008917041),(752,15385147558008749203476),(753,869299194305052817),(754,1148557009912316094),(755,3547445),(756,1878034033519509524),(757,3910970977696532979718),(758,151401886744994261248789195720736163375212359741561224382416044057),(759,137451705696443),(760,7748494556071662395017915429249111),(762,1769972931565568044),(766,3449113),(768,3514649),(769,3547417),(770,3219739),(771,10331293649307993055252),(772,130857387319462),(774,3350821),(775,3252519),(776,14352044320389790793794),(777,14499618272979467206722),(778,1783483730447679532),(779,14794766178158820032578),(780,1819512527466643500),(781,1842030525603495980),(783,14942340130748496445506),(785,2213848007115335213076),(786,140750441922748),(794,3350847),(795,11806353092076257017881),(800,3547457),(801,3187015),(803,3252549),(805,3219805),(806,3252551),(807,3318087),(808,30830486412040401280090116),(809,1878068121400131634),(810,61147003104703472210778589161245392944),(811,14610298737421724516418),(812,3252585),(817,140204444623079),(819,3394583760613008416788),(820,1121526064957112516),(822,96718677692073663508422681),(824,314474552673922235021151223861),(826,14020088513050473570349),(828,96718235024267886302036000),(830,1081451),(831,307041169819187842248950251586),(832,1376388),(833,17114325164),(834,15301902436),(835,73752592523266994566897812),(836,14228160596),(841,3514721),(842,12885983296),(844,16912515196),(846,1661881595122647120),(847,3449189),(848,3481957),(851,309521886228302928163606331430),(853,3449191),(854,3481959),(856,17046732926),(857,11806488233050628382752),(859,38386973855493775927328800),(860,2271904730338006202848682145497134),(861,16107208816),(863,132506655146159),(866,279807698323500495343442067494),(867,3481969),(868,16711983320),(869,8302034753247149424800),(871,9372026980363782209705),(872,1081430),(873,15436120166),(874,1081368),(875,423388948346871828),(876,15033466976),(877,12080676916),(878,37783101318059662709923844),(879,139103322153108),(881,14056927951404959334448),(882,51177427936563469212387987540404125700),(887,3137877),(888,136354073264332),(898,633901773527669425848832401556),(905,307041169819187842248950194242),(910,4612122914324513988628),(915,1116971878934913049),(922,122105677222655503525879852),(927,106114818891945),(928,4612122914324849532948),(929,77380624486822979638263982),(930,13245334269153927553118),(931,959366238378991749),(932,123706870472837),(933,1148557009375518910),(934,1031448024491663570),(935,131957302001805),(936,15053034108739421585474),(937,13208440776058035019846),(938,9408979025203169960124),(939,9408974517204422500559),(940,307042076661112988414421516332),(944,1098977826223325317),(951,9445746397716004733073),(958,108203546882508916916019270),(965,106115020226720),(978,14905541226988472623148),(984,9445881521099398430892),(986,1747442840008957956),(988,126035128867289459990429732),(990,15384967400829514850324),(991,106115355779217),(992,15385147574503235821645),(994,1720444883154198590),(996,123314603042287727034376258),(998,2031748),(1000,111225344864159682825683021),(1002,4103816276144165912669568846023497614201585696),(1008,1031445275444158597),(1017,13208422760010325221414),(1025,945894393560867997995703713830),(1032,12987070831176427241489),(1038,13208337187768711503919),(1044,1153061709118423233),(1046,125356473491556),(1048,17114833121),(1057,12618036870511105556559),(1058,1139548160517644476),(1059,1139548160517644349),(1060,2892057),(1061,1720444885033271358),(1062,188022797295701),(1063,1121520014353891380),(1064,3416421),(1065,279807698323500494243930701892),(1066,3468379737510031597576),(1067,3383639),(1068,3416445),(1069,37782916796576829731733536),(1070,37783433354953239219109968),(1071,37783433354953239219109920),(1072,37783433323428041827393568),(1073,14093884496544566927422),(1074,154487692648530),(1075,1013432525396541492),(1076,188022797295667),(1077,1144046262788145329),(1078,1153061708514443439),(1079,12544348973408069525524),(1080,3383679),(1081,3137917),(1082,14056991010046415265854),(1083,309521886228302930912586989648),(1084,1157564209166024768),(1085,1157562001754161216),(1086,119309091897396),(1087,119309897203776),(1088,14563311640),(1089,14563409944),(1090,140204712829121),(1091,188029843783767),(1092,38388007008281438160666684),(1093,136350247157824),(1094,1711436585126027349),(1095,1157562001888608320),(1096,12950091770787864870978),(1098,34155733495849773271613457),(1099,38387896273767753061204000),(1100,314473646385412920766806753312),(1101,139104932864216),(1102,140204444491992),(1103,3121461),(1104,29319919473864323226796064),(1106,3416405),(1107,2892117),(1108,1878030185027371028),(1109,29319845709414273399390228),(1110,29319919527919614859722784),(1111,127008761233577),(1112,19647332235247982129446932),(1113,1720444885033402462),(1114,3449173),(1115,14094852773213029253207),(1116,1445673074249859080),(1117,1139529467276443853),(1118,37783433336941040001228877),(1119,1012738319093439253098075930628),(1120,3137857),(1121,38387453479834795660148768),(1122,38387896273750158727315488),(1123,16712106209),(1124,1076486769275961540),(1125,990910679573176468),(1126,3023129),(1127,14130714927699797540944),(1128,136905640345652),(1129,136903694188596),(1130,16980549716),(1131,11946737727),(1132,262470492037476332793191841836),(1133,2398346971950310694932),(1134,17181450409),(1135,140754468642997),(1136,14093884491596093440062),(1137,1139529467276443796),(1139,3416373),(1140,1153060609002676412),(1141,3579091736498750930976),(1144,136355281412265),(1145,130857387475113),(1146,16980025492),(1147,119688268305299409180672066),(1148,38388006967746293205270608),(1149,3514709),(1150,188567922049032),(1151,1134960438653132824),(1152,3383655),(1153,117110136520878),(1154,1531270607113969684),(1155,140754603163873),(1156,1144045712428294318),(1157,14094852773212156780606),(1158,9445818464102981640328),(1159,1085473624411127944),(1160,309519165960709828213360525348),(1161,118761551667348),(1162,1153061709319880894),(1163,17181909217),(1164,9482747966750613733440),(1165,2040021),(1166,1031448573777313925),(1167,172882053839387668386208036979474164097087),(1168,3449175),(1169,1724930340168548422),(1170,1148557009912447198),(1171,1085494517078286505),(1172,12987079838376621940768),(1173,76171329727819428086251716),(1174,9298240007366002417800),(1175,37783433305411993916112928),(1176,37783433305410893599178784),(1177,76171182104325592368906373),(1178,16711876789),(1179,262473514794756239832709087236),(1180,136901345706132),(1181,8117526774614171492500),(1182,38387896215219308503482400),(1183,1724931989905834064),(1185,3514711),(1186,16980025477),(1187,38388006895679902000398401),(1188,1711437685778513980),(1189,12544200349122673680409),(1190,1153054011731607725),(1191,1544788004811014176),(1192,17181942009),(1193,140754200461525),(1194,17181909205),(1195,77380550699847784177467564),(1196,77380550699847784177729740),(1197,140204578291884),(1198,37783433354935644885319712),(1199,37783433354935644281241632),(1200,136903761657940),(1201,1144051209113419860),(1202,140753663172768),(1203,17181450416),(1204,38387453524891685071020111),(1205,12987016787982039646225),(1206,17181909173),(1207,16644120592),(1211,4612100396326712680473),(1212,136903761657952),(1213,1085498366040080493),(1214,1117016417277452494),(1216,134153036538020),(1217,981897982156111924),(1218,990895284665188492),(1219,58035080926042198874169369),(1220,140750441906321),(1221,37783433354950489835978772),(1222,15237452008780970213426),(1223,1076456529551736856),(1224,12685058222),(1226,3023201),(1227,18777597050402363529304283675741339692),(1228,9482747975546707083364),(1229,1157562001888608368),(1230,1126021967399051474),(1231,140202498285778),(1232,2531609),(1233,1098981675319574661),(1234,1098977826827509908),(1235,11363577184513824161817),(1236,1126004373065261234),(1237,140204713124021),(1238,1720444882952634419),(1239,140204511707358),(1240,106115489988768),(1241,10330415389651463372805),(1242,115465033918169381509677135),(1243,1153061708783009985),(1244,139649251811423),(1245,16711876821),(1246,14020088513050473963612),(1247,69520909356178135445545096),(1248,13134568226422339821604),(1249,115464222261428487545389103),(1250,1715922041267961924),(1251,15237506058024617959494),(1252,9445881489759759761553),(1253,7674638264415596716168),(1254,14093884496544566927454),(1255,314470926191642825358326612016),(1256,1153054008711544992),(1257,9445746394416664912032),(1258,127008962560166),(1259,16443228326),(1260,633897844481704544924962390160),(1261,7464498722291024517483742903541864),(1262,12953559214),(1263,1153061709118447806),(1264,1144046262788087982),(1265,314470321470415540720478142508),(1266,130857387729071),(1267,38388006967746293205008422),(1268,123314344747336099095494722),(1269,13171484235866900856880),(1270,9445746396616225038496),(1271,9445872500154570481824),(1272,14020088513050473963580),(1273,136905372737752),(1274,1153059506269577376),(1275,1153027620096704657),(1276,127006345150639),(1277,188030649032774),(1278,140200686010534),(1279,103366240837765),(1280,8855473099851636269140),(1281,124807187701924),(1282,1153027618216861757),(1283,1153054008711487648),(1284,1153061707238981804),(1285,1153054011597529264),(1286,1031423832416747653),(1287,16040476847),(1288,9445746396616225063057),(1289,13208364209916567396390),(1290,38387564200851427920691238),(1291,9445881516150320775340),(1292,72544293960510362747142292),(1293,136901815607460),(1294,16712081633),(1295,981897982156210240),(1297,1144034165945630846),(1298,936845490254913669),(1299,7637744768020833730696),(1300,8043699247229109936261),(1301,12987016787981905797152),(1302,12987070831176964505632),(1303,14020097521898996146236),(1304,940910600596194861120471334972),(1306,140204713058535),(1307,114859759342597481028755488),(1308,1711436584052031547),(1309,136353401929873),(1310,11602029736067659083385934140875356967766721724422),(1311,886471457437845056170932953120),(1312,277330608654923736974124138512),(1313,134153036538004),(1314,140754603188446),(1315,1711436584052072507),(1316,13134568226422474448964),(1317,210015244607582),(1318,519972560299795235629690440237428496515116),(1319,14020088513049668362285),(1320,1085476375001964680),(1321,115465402853049207104331808),(1322,119860593524822),(1323,1613989),(1324,1026940575633997924),(1325,169876694179860),(1326,1720444884026376251),(1327,564564738657337358001124933777),(1328,9408979022454189686972),(1329,1801509124409081902),(1330,1148548762098712766),(1331,2398355985746635202580),(1332,9335151509363248971948),(1333,1148550411030372524),(1334,2535581006341135292622127065735221),(1335,633901773527669423098173849748),(1336,1720506457818873950),(1337,633901773675301928532467826876),(1338,136355616866513),(1339,38388006895683750760775712),(1340,122408425186410819356295234),(1341,1878047779361161236),(1342,12987070831177568526368),(1343,1013431426019229760),(1344,29319919473846178935898120),(1345,1711436585126035547),(1346,8412688191693260423366),(1347,127008962683044),(1348,29319919527918515347783700),(1349,114361021636741),(1350,15503605935),(1351,11363649242107861958661),(1352,7261894951168312449307894763348000),(1353,11806479192864883843104),(1354,1468220762757849127),(1355,11806208974138261053457),(1356,1030089729150913121985339998212),(1357,1148550411634622662),(1358,14020088513050138124341),(1359,136905372664001),(1360,9445746397715736682656),(1361,1153045214162182304),(1362,1711436585125814331),(1364,1148554810553540824),(1365,15436865735),(1366,76473782561672966145056988),(1367,125907236061293),(1368,227055460081746),(1369,3579091739247999860768),(1370,227055460081749),(1371,140204444623064),(1372,111225344855152483302244369),(1373,34156139369260889183625233),(1374,1661881594988331040),(1375,4538335942979625869344),(1376,37782510954696409709248544),(1377,4169428084752130891808),(1378,1121527164602957921),(1379,140204444647665),(1380,1121526065091354820),(1381,6457112614906776092808),(1382,16980582641),(1384,17181450385),(1385,1121527164602982497),(1386,12544200348022960726041),(1387,14093884491595489370191),(1389,16980582593),(1390,139104932995301),(1391,314473646385435442613838397520),(1392,869299194305134737),(1393,1148555360644636767),(1394,9445746396616224669841),(1395,3468379745756368805908),(1397,12987016787981436035104),(1398,125906229543045),(1399,13134590746619634556964),(1400,563003285842878496),(1402,9003002018649834406021),(1403,103374521194786397276774420),(1404,1121523316177100897),(1405,1031417234541576325),(1406,120960776315013),(1407,8302034753247350358161),(1408,140203236540623),(1409,9445881521099398504670),(1410,1067452079008948356),(1411,134153372082197),(1412,1153061708313141438),(1413,1153061708514320574),(1414,56827052665887519546088331729502306370),(1415,9445818456959444811936),(1416,36875853429412795251048468),(1417,12544781312374891642900),(1418,140204444623077),(1419,1080994217999245484),(1420,140754200338648),(1421,1153060607929073880),(1422,37782510914158511813500948),(1423,73753182891143742128226472),(1424,12987016787982039588881),(1425,8302034753247350726816),(1426,1031445275444158612),(1427,9445818456959444811989),(1428,1099005318040944804),(1429,8302025743848535875744),(1430,1135039063399170237),(1431,15680241429891399680048),(1432,38387453493361538668937248),(1433,1153061708514320560),(1434,11363649248705133256724),(1435,8449559153044570308740),(1436,127004935749768),(1437,1950094376806252576),(1438,9335065929974743187652),(1439,16711983329),(1440,13208620918393862373446),(1441,92919873962117),(1442,11658900736126696767535),(1443,7969952820925654245509),(1444,981901280825409620),(1445,161631296610313),(1446,1148550411634393254),(1447,38388006945224996063715360),(1448,15385134050510213890067),(1449,127008962560169),(1450,38388006954232195318513696),(1451,38388006954232195318456352),(1452,9482747966750479745108),(1453,119860593524760),(1454,1153061709319880876),(1455,1080983771162443888),(1457,131957436235919),(1458,136905574195425),(1459,9482747976646218530880),(1460,815244452427899013),(1461,1139547607070482496),(1462,2535581007852476998544656895000622),(1463,16711950517),(1464,153940822065177),(1465,96768365985801),(1466,3791296842547965798877896812522907600360095748),(1467,16711950529),(1468,115457101809203891151839319),(1469,14093884498193632993367),(1470,140204444229813),(1471,1148544911861473446),(1472,1031445275242807444),(1473,134706148204710),(1474,16980582625),(1475,118752692199493),(1476,1148554810352263394),(1478,1148555359436914863),(1479,972891881876037777),(1481,140754200461537),(1483,1720444884026613847),(1484,2576128491667288936085707345477676),(1485,4259615215139240487698559814562109314013085700),(1486,1022438075987951764),(1487,1585320401457225760),(1488,8276094660117651752209828521984032),(1489,12876304794493026664514),(1490,152464114477142015958780054190553332850734),(1491,136905371910168),(1492,130857387729065),(1493,1085498366040055973),(1494,140750441906336),(1495,1008926177124515936),(1497,139103053660184),(1498,96768366002200),(1499,96768366002309),(1501,12752167078),(1502,101552757571491348361781273),(1503,14093884498193834369086),(1504,9408956502806651158732),(1505,1139547610023706840),(1506,1130537662728151236),(1507,1035932380047982760),(1508,17114833145),(1509,765078984502325472203953610772),(1510,626464157034201377931365777541),(1511,1153061708514443436),(1514,119860593524904),(1515,1261025489527644167),(1516,140750441750688),(1517,7231862348606625349765),(1518,14020088505352482988085),(1520,114859316620739711664037924),(1521,122105418783588687846744110),(1522,14905446628856040955950),(1523,1008905279020638229),(1524,13134550211474074664996),(1525,1080962874132307989),(1526,25691887514810838002335749),(1527,1026919677798555669),(1528,1040445326530584712),(1531,132506520756388),(1532,1099004215777730729),(1533,125906699329705),(1534,1564844),(1535,1148554259522642124),(1536,12987016787982039916561),(1537,626464158362407490232370995336),(1539,12147925016),(1540,1932095923027591238),(1541,56494218272293881969218881507607855110),(1542,8265033150663676952672),(1543,11806425149670295044143),(1545,108862993629286),(1546,127006345150633),(1547,11946811558),(1548,15089819494548301324294),(1549,14093884496544566591535),(1551,9372026980363983503529),(1552,140753663172777),(1554,13134824936549372452965),(1555,3910998008641085620268),(1556,8412526042313049579686),(1559,1013432525530955800),(1563,76775645023140105271230630),(1564,136352059793577),(1565,445696196653691592624480722996),(1567,17114800353),(1569,1139514621721723049),(1570,114362497957957),(1572,235851553103957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715603,get4 s2715603 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715603 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c2101c07b0b3d 0x3040628717033a 0x5c18f89368be7 0x17cc305c08d0816) (w 0x180c452868b06ca 0xe8433d867310ae 0x1b5c41b884d074e 0x80c3d485b70436)) (q (w 0x18ae1a7807b0f96 0x1ce404c8395028a 0x29ba04cc00500a2 0x291441f4145841e) (w 0x60c55c439587c6 0x19161eb8c028c5b 0x2c0c26084fb0b21 0x93c48a44fb8aae))) (q (q (w 0x233432a4649899a 0x30c0c1808f0cce 0x107c41b83450e2e 0x158c1a783db161e) (w 0x1ce403d80990f96 0x33c00283cf00a2 0xcf4474465b900e 0xccc58783f10de2)) (q (w 0x20da199c0cf079e 0x20fc32d833304ae 0x2643e580051062 0xda219ec8070e72) (w 0x197603d865b818e 0x4e639c81390679 0x1e5e52283db0b3d 0x2640028139107e)))) (q (q (q (w 0xcf4028873900f6 0x7c459d86cc8273 0x1564257857b09d6 0x60c5a986f11042) (w 0xac419683370186 0x1dbc20f8717063a 0x33c1e785311636 0x20c441f8333106e)) (q (w 0x1bc425188f08563 0x26415883f507e2 0x1409c88150e72 0x302c0e44139900e) (w 0xac647388a50f7a 0x128c1468bc50aed 0xf6c1ca433d8a62 0x4e4275c203072b))) (q (q (w 0x14439c8099000a 0x1b3606682088273 0x1404c81390f52 0x12bc51e8c0c8133) (w 0x139414e82590b0a 0x1b1c286837f0caa 0x199433588a510ae 0x19fc1b282e305d6)) (q (w 0xfa43db834f0e26 0x1cb40db8be707ce 0x166c2d788051016 0x158c04c887b0b62) (w 0x173a12cc051000a 0x70c0e481ad17da 0x229428685e70f6e 0x1cb433786030122))))) (q (q (q (q (w 0x1440db8be706c6 0xd3c04c80050b62 0xfc28488628b0b 0x161412a84f7181a) (w 0x21c4286837f053a 0xd8c33288a510ae 0xfa43db834f04b2 0x30c0db8be707ce)) (q (w 0x16bc402880b0e5a 0x1442cd856310f6 0x96604c80050b62 0x199c2fd871314f5) (w 0x1edc1a78259011e 0x6dc5f383e707d2 0x16c42cd880b0e5a 0x14400285630132))) (q (q (w 0x12b45d487fe84b3 0x250c37c8b97139a 0x1edc163884d0aa2 0x14439682570ffa) (w 0x20143db856310f6 0x16c42cd880b0b5e 0x95e12c8099000a 0x9661f1859b0e79)) (q (w 0x1b3c107851b0fa9 0x2364412815b02f6 0x6a40d681ab117e 0x14a42f68285166a) (w 0xe9c4cd83dd0b5e 0x1f4c33389e907fe 0x17fc36388e707c2 0x17e442b86030d2e)))) (q (q (q (w 0x23c2fd88a506ca 0xd3c2b1888f018e 0x166c028825900f6 0x26412b83e3000a) (w 0x12cc0d58be289ef 0x441281e10562 0x50c0d78b530006 0x191c14e84f71332)) (q (w 0xec430f836506fe 0x239c45288570d8e 0x17e42ff83a707fe 0xd3c04786670bf6) (w 0x1f4c4cd83dd07c2 0x964063807b0b36 0x2641f1888f00a2 0xe12b80050ac6))) (q (q (w 0x774154886b0c11 0x3c40178bfd13b6 0x2ed436a80451686 0x166c2138731021e) (w 0x1b1c39280050b5e 0x264001884d0cee 0x2ea44c78c1e835f 0x2bec36a41e1821e)) (q (w 0x7843988803020e 0x6bc5f786fd008e 0x16bc2cd8051036e 0x19dc35680050132) (w 0xc42689430df2 0x2642d78736835f 0x30040d741e1800a 0x215c345825703c2)))))) (q (q (q (q (q (w 0x16cc3918003109a 0x1cc20d7c0050132 0x2d0c59c81071006 0x1b540208bcd0056) (w 0x19dc35686fd0196 0x78460089430df2 0x95c36b839f000a 0xc42688570d16)) (q (w 0x2642d98723035e 0x117c60041e1800a 0x1cf212cc3270306 0x264002859b03c2) (w 0x2b2408282ec83c3 0x15cc111820f0092 0x2d6c04e80a7014a 0x2fc45d980cb0c8a))) (q (q (w 0x80c0f040a7808e 0x80e02882570006 0x2ce434a802b1799 0x14144b442b1808e) (w 0x12bc4e684270286 0x31438182b10f42 0x1a2c3ca840b0182 0xe841d3839f0d82)) (q (w 0x1e9c55a866506c6 0x1ec04c85b30b5e 0x95c028834f03c2 0xc42689430df2) (w 0x142b182030b42 0x156c12189a88287 0x21ac107813b0c12 0xaa409081950312)))) (q (q (q (w 0x109c15e87a10736 0x23430587030072 0x50c18e8405064e 0xa0434585f90f2a) (w 0xd8c1d083a706ca 0x16bc3d38ab50cca 0xc10185630b42 0x26400285b30b36)) (q (w 0x1441a781e100f6 0x83c539400384ae 0x25440024143924e 0x2542002c0030132) (w 0x231c40241e18006 0x2e5a101c529159a 0x213416389430df2 0x95e1fd8a088487))) (q (q (w 0xb1e27289950815 0x15e45d984a504ad 0x95e2ab820f0af6 0xfec5ad8bb30679) (w 0x95c12785e507f2 0x29c456242578a52 0xcf60668bac85db 0x1e821d0c8fd1099)) (q (w 0x1be44e6858715f2 0x109e1f1884d1286 0x7860f08adb0eb9 0x7860f08adb0f45) (w 0x1c8a27bc4c308cd 0x26a409d457995b6 0xe7c15887028b0b 0x2b9c36b80c1018a))))) (q (q (q (q (w 0x912158c07b07c6 0x1d722d0cc1f02da 0x2bc05542b18562 0x235c4d640ab815a) (w 0xac43d040af8352 0x47a158c57915b6 0x39400a8b9b1682 0x1ab437c81c506ca)) (q (w 0xe9c2848505114a 0x19cc33b89430072 0xe8436b8bcb084e 0xf8c3ca834f109a) (w 0x15e43cf84af00f6 0x16bc3d3846b0eba 0x2b6c0f082b112a2 0x1de45b5875c83c3))) (q (q (w 0x25420f0cadb03c2 0x7862b181e1111e 0x14a40f088790a81 0xac64d0809083c3) (w 0x14a40f081490f45 0xa5407f844883c3 0x109e0f087388743 0x118a2bcc1cd0241)) (q (w 0x3e459445e5899a 0x1a3420345ed852a 0x240443888028c17 0x19560b689e48c8b) (w 0x1dca33fcc3708c9 0x772366c1e10d9a 0x6c408782150466 0x201c2f98ae6842b)))) (q (q (q (w 0x9a2f9c07b0b72 0x201c03d810f0c0e 0xdf433d86030b72 0x1e3a013c34f0ee6) (w 0x109c3b98027042a 0x208436681e10bb2 0x17cc3b9402783c2 0x1b342ec84270f1e)) (q (w 0x11ac40a421583c2 0x14d43b9809917f2 0x16dc41b882b042a 0x86c0f080270d9a) (w 0x26615484f6804f 0x179c3de84370391 0x13f210ac67b0ce6 0x2ec2f24427893e))) (q (q (w 0x9c3d440bb8276 0xf0c2bd402783c2 0x127e24f813a83c3 0x4ea0c8c1911395) (w 0x13245ae44f78bde 0x2912111c20f0446 0x52c28144c98b22 0x19a458f8445056a)) (q (w 0x15641e1857e856b 0x161c11489e289fb 0xcc403145038b16 0x146c2a482ec8b6f) (w 0x17664f58aee85db 0x1c7c3bb8797004d 0x179432e871e8bcb 0xfc45ea45e5804e))))))) (q (q (q (q (q (q (w 0x33c58d89ef01ba 0x17943b38389079e 0x179403d871e8bcb 0x9c32e87668bcb) (w 0x16c42cd871f0eee 0x2ff427b45e58bca 0x2f52252c57f094a 0x2b4c39844f787f2)) (q (w 0x9a2f9c4ad095e 0x125459746078cb6 0x167c01344958d22 0x10744f788668cbb) (w 0x1d6a1decaa3077a 0x6ac46c45e58bca 0x1b3e0bd8be48d9b 0x1bc42c884cb135d))) (q (q (w 0x1c4e2ab83c307ae 0xbea3cbc4b1132d 0xa341eb833b009e 0x20c4403404f8946) (w 0x1eee06488a08947 0x1d523e1c5e50ee5 0x6c43a347558a52 0x1f562958b928e8f)) (q (w 0xe8215dc5bb0575 0x9d41a943a18a72 0x94e235825286a7 0xb229cc2730ca1) (w 0x1674111402d8b4e 0x194613889368447 0x2db2152c2730549 0x9cc134480388e2)))) (q (q (q (w 0x1e5e239879684d3 0x17622aac3550aa9 0x14ac15a45d988d6 0x129629884a4856b) (w 0x24ea1a9c35316e9 0x14d41ea81cf0a4a 0x152418c221010a 0x166c12b4055819a)) (q (w 0x129610784a484af 0x20ea41ac0cb1799 0x1dda433cacd1792 0x16c45c948799792) (w 0x223e113863690f7 0x1ffa449c29d0571 0x196c3b348a1970a 0x21e438f8027170a))) (q (q (w 0x23640bd863690f3 0x21a40ee83e1044e 0x7244d381f30352 0xe9c2aa8b35086e) (w 0x17e442b88e70cce 0x22941b286010c7e 0xd3c063808f0bf6 0x2ea421485a09147)) (q (w 0x43c39e88a31032 0x20cc3c9880b0006 0x150443385450fa6 0x9c2948bc9159a) (w 0x229432883648b43 0x219e2fd83a70022 0x20cc04786670d62 0x11ac2aa865d07c2))))) (q (q (q (q (w 0x209439e8003018e 0x166c4cd88331016 0x14a41a785630a82 0x21e45c285a1004e) (w 0x15f42ad849e8b43 0x311224fc20f0af6 0x22943888365008e 0x1bcc18e8327053a)) (q (w 0x292c413889905ae 0xf8c1a784771036 0x4ec267886a88ef 0x2ff40ee81b50c12) (w 0x1b645a18bb701e2 0x158c12144cf821e 0x15c427c4609804e 0x7740d4803e89f3))) (q (q (w 0x4ea01fc2490216 0x129428d855b0402 0x143427c803f0403 0xf9c1f485d1114a) (w 0x1edc1a785630c12 0x1ffc23587fd095e 0x142c18acd099e 0x150410180271002)) (q (w 0x235a01fc5290c0e 0x136c09d858d036a 0x48420581950312 0x250c023868b0df2) (w 0x2254426870110ae 0x1e2402883e3021e 0x3e45a144f98f1a 0x80408586db0ae3)))) (q (q (q (w 0x2a243c2839f0c13 0x1e3427c878708d6 0xf8c0638051159a 0xd3c01f87830f12) (w 0x98a01fc027170a 0x2bc37e81c5008e 0x179c34586f91802 0x213433d88571286)) (q (w 0x2be39b83e3021e 0x98e1f1839f0dad 0x80408585710da9 0x1cc4235872f04c6) (w 0x9c3998005015e 0x1bf2057cacd0e6e 0x1a2c0158c01014e 0x1b5442b8b43005e))) (q (q (w 0xf8c013810f109a 0x2ba017cacd0e6e 0x220c2a240a7807e 0x2bc0538720815f) (w 0x168443c8529007e 0x29e087842a807f 0x2cc0d8846b104a 0x20cc56680511076)) (q (w 0x26ac0db85290ac6 0x2b344a286ba8167 0x163426d805084c7 0x1a2c37c840b1496) (w 0x89c42688571286 0x6dc0d8810f03ba 0x2514369442b87c6 0x11ac23b805089b7)))))) (q (q (q (q (q (w 0x23d45fd84db105a 0x9c06381b70442 0x3dc2b9841688ef 0x11da0d9cbfb0366) (w 0x31c56682630856 0x133c4504263804e 0x1440d987fd08d6 0x200456685450406)) (q (w 0x14a405982630a82 0x2ce5c289ab036e 0x1cbc23580a70e61 0x151439b80510366) (w 0x2e9c39981b10a82 0x2cc0db85290ac6 0x1dda01fc879007e 0xa0458940a79552))) (q (q (w 0x3744f78c2e8167 0x6ce1e780cf1636 0x127446482f10aed 0x93426489150672) (w 0xfc2ab859d09f6 0x80c1b4883e8407 0x80e01380c7007e 0x98e013803f09d5)) (q (w 0x1b1c46c817b09d1 0x199c2ff83a707fe 0xf844d784ad011e 0x31c2aa834f07b6) (w 0x2b9c178c1f303f2 0x31c389857f0902 0x1f2c303883f0aae 0xfc01381f11056)))) (q (q (q (w 0x23c4338666879f 0x11ac31583e10f9a 0x15541a783cf1042 0x20ac09c8263018e) (w 0x98e01f8027106e 0x5ec47385810c35 0x236c2fd89e90302 0xd3c1f0808f0cce)) (q (w 0x31c57383cf818e 0xfc013882b0f96 0xfc101883704c6 0x16741ca859e8407) (w 0xfc013865b107e 0xbc4219836484c7 0x2b9c2fd83cf114a 0x20dc303883f011e))) (q (q (w 0x4e43e5834f04c6 0x144c013882b018e 0xfc1018531102a 0x1ce41ae88070716) (w 0x16d41994203807e 0xfc3c787c30406 0xa0c2a883b484c7 0x229437c83650b16)) (q (w 0x1b5c12a86731286 0x9561a78ae7109a 0x80c1fe882b0f96 0x158c13188370f86) (w 0x1ce401381f9107e 0x14e2178c03f0f1e 0xdfc0368333835a 0x229400888570a1a))))) (q (q (q (q (w 0xfa42e887cd0cca 0x1f2c1a782f107ce 0x1f0c10183fd1056 0x9c41f8563089a) (w 0x1b601f87390f1e 0xa1637982850f79 0x179c28683330385 0x442e8866f114a)) (q (w 0xf9c1f487cd06fe 0xd3c0368215109a 0xff441581390f96 0x158c22687c30406) (w 0x1ce43c78027107e 0x17b43e6406d807e 0xfc3e1806d102a 0x1f0c10183fd0946))) (q (q (w 0x1312036c03f0f1e 0x1f2c12142f187e2 0x20ac09c846b07fa 0xfc0138563095e) (w 0xf9c1f4842e8487 0xd3c2b1883f0486 0x11ac40a83fd0f96 0x20dc41580270272)) (q (w 0x1b441084a3007e 0x1ce43e1820307fa 0x1b601f82630f1e 0xd9412a82e71731) (w 0x22940fc81f306c6 0x56c1bf8673042a 0x22bc231829d13c2 0x158c251883f021e)))) (q (q (q (w 0x11ac41087cb069e 0x20dc41580270272 0x14542988815007e 0x80c1fe826300da) (w 0xfc39c87c30f1e 0x4e6436849e80db 0x1dcc03682211871 0x1ad4249403f807e)) (q (w 0xfec265831a80db 0x90e1f98aa08407 0x1dcc01f82190bc9 0x98e02c85b684ab) (w 0x107a18dc4b71185 0x80a199c0cf05e2 0x1ec3c942038552 0xfc4a8859b0e7a))) (q (q (w 0x14423587868717 0x1ec06384f90f12 0xbc2358730876b 0x9541da8733035e) (w 0xfc2d78beb004e 0x2fbc5f3838b12a2 0xe7c55941af807e 0x166c3c983e30c12)) (q (w 0xd3c03d80c7081e 0xe2e12a8027007e 0x17021dac3e31099 0xf3e0ee8121036a) (w 0x9a41cf8323080d 0x41c085845b0402 0x14141138047079e 0x161c4708b970dfa)))))))) (q (q (q (q (q (q (q (w 0x1ab434586f91802 0xed433b88571286 0xbc5f587310be6 0x1cf41f18541159a) (w 0x1c8412b807500fa 0xfc294838b0e66 0x2f9c0d78255004e 0x33c1de4027807e)) (q (w 0x16c401f807b0712 0xe240d9402f804e 0x9e013802f0b62 0x14a452181b11885) (w 0x954013803f00de 0xbe10c803e804f 0xfc3c7807b0e71 0x186a013c02f004e))) (q (q (w 0x2caa017c18102f6 0x109c341403f865a 0x2ac20d7c59d0e96 0x113c1bd41b387c6) (w 0x146c28a857a8433 0x148c0da80ba84ab 0x2ee087868303ba 0x6212bc171183d)) (q (w 0x247a00cc12703e6 0x292c11f858714a6 0x141c34b86fb173e 0x9c3b1412784ea) (w 0x9d6432808e847f 0xe2e0d68a5b0389 0xc6e3d2831b0c31 0xc6a1dec35704e9)))) (q (q (q (w 0x1b9218dc1f303f2 0x105e59a81c901d6 0xdf218dc6cf0635 0x1dca20fc61f0722) (w 0x10ae11f84279236 0x106a217c7a504b9 0x117c205445b866a 0x11de424808e88bf)) (q (w 0xa6448e802b06e1 0x1f8c51a87e88057 0x117622e840a8927 0x128e1c183451421) (w 0x97a23dc0cf08f5 0x97e3d2825d0d9e 0x2b2262c38315c9 0x18a264c0490106))) (q (q (w 0xcfe04e80b7067e 0x70c25b841f17c9 0x22dc56b8409173e 0x21c40d9869710d2) (w 0x17e430188e710ae 0x1fa41f1808f0bf6 0x2b340638bc90fc6 0x1f7c3f287d90f32)) (q (w 0xe5225bc0270f5e 0xe5601388d50a82 0x17e442b887108d1 0x1ea441f80c7011e) (w 0x15ec1ca85570a82 0x43c01388d504aa 0x934485883e84ab 0x17e44388857044e))))) (q (q (q (q (w 0x49a1cac0c7011e 0xf8c1be84d706aa 0x49e3d4883f0b96 0xc9c38b80471069) (w 0x13a406585de88d3 0x166425284ad1432 0x11a420583db171a 0x6bc41b85570106)) (q (w 0x298a234c7cd0902 0x133e0bd812d825a 0x1b1c23444db827e 0x23c30186970bfe) (w 0x49c2ab857f018e 0x17e43018857072a 0x246c3d480c7011e 0x235422683d504aa))) (q (q (w 0x49e21584b7004e 0x9560e1850f04e9 0x299a0b5c16b0275 0x6bc41b88db09b6) (w 0x9540d583e3107e 0x31c41581c90386 0x49c0f8891b0f52 0x23a093c42b096e)) (q (w 0x9563d481af818e 0x4760aa814f0239 0x18a4300891b04a9 0x201a093c4b7024e) (w 0x49e25b81271236 0x49c3c7887d0a89 0x22da093c02711aa 0x119c42b8871095a)))) (q (q (q (w 0x23ac205829d0d16 0x2d4593425587c6 0x25f205ac3c7061a 0xafc16183590552) (w 0x1f34149804515ea 0x21ec3f283c70706 0x10ac093802711aa 0x6d40e68bb6824f)) (q (w 0x43c11c81dd0f9a 0x9c46a814904eb 0x1e92093c42b024e 0x221c233430d8302) (w 0xe562838587095a 0x21c442b83e30366 0x9fc13d88ae8367 0x2ff40788b388857))) (q (q (w 0x95c5d444698856 0x124067833e84af 0x12de5f28416867f 0xc3612e830d04c1) (w 0x2ab221fc017087d 0x127624e88bb0a3a 0x97c186812517c9 0xc3608781b284bf)) (q (w 0xdf226dc1ab0385 0xe5642b8871072a 0x49c394891b0e71 0xd141614127804e) (w 0x72409f826089d7 0x11c23744f983f2 0x14161c1870489f7 0xdda286c3831649)))))) (q (q (q (q (q (w 0x146c28e88af055a 0x14843438b9c8a63 0x14cc0a1849f0d7e 0x1bc282414387aa) (w 0x49c03783c70a1a 0x9c3f28807016a 0x32c0048144816b 0x25bc4a186f90be2)) (q (w 0xc7418f861f083e 0x2e7c205825f0e2e 0x18e4345840912d6 0x20dc1ea830d018e) (w 0xf8c41587cb0f52 0x2d4093806f0286 0x2601387e50ee6 0xdda05ac06f0dbd))) (q (q (w 0x2d42e5414593f6 0x2d609380090b06 0x2d605a80270fc9 0x2405a85b5100d) (w 0x83c277857e816b 0x148416a8463083f 0x107c23342d58a3a 0x238c29882ad124e)) (q (w 0x43c1ea82d506ee 0xff42e5806f0a66 0x1dcc01387e50b06 0x260938009016a) (w 0x1e3c00482750ee5 0x15641ac899c8013 0x246c00440b587aa 0xf3c0bb888e84eb)))) (q (q (q (w 0x300401c87070242 0x18e42fc868b0126 0x1f640d983e3018e 0x150443d810f16b2) (w 0x9c2b182750f32 0x2600485290292 0x2401382750ec5 0x5260f08b488013)) (q (w 0x20fa0f0c87d11a5 0x47425342758012 0xa2c5bf820f108a 0xddc4718b81055a) (w 0xadc1ea85570a66 0xf54299837711c6 0xade1458376823b 0x1334029820f0155))) (q (q (w 0x2c04231827b0de2 0x4742908359115e 0x1bc3b983d5021e 0x9c3f28275024e) (w 0x83c27784fc8157 0x26449384671446 0x238c1bb82ad0516 0x14cc087814305aa)) (q (w 0x1bc3bb83d5146a 0x240558a35024e 0x9c05584d70926 0x2ae48d80998012) (w 0x47626583fb1249 0x47410787550291 0x166c2ab85290c92 0x2401380ab0fd2))))) (q (q (q (q (w 0x9403140098132 0xd541be40298052 0x1ce2055c3e70133 0x14cc2a2411d8012) (w 0x9c394811d1102 0x186c25e411d8012 0x239c42b8af6824f 0x50e04785fb0bf2)) (q (w 0x2cf20a4c52503b9 0xfec27b420f8a3a 0x27342838ab084eb 0xede5d183b685ab) (w 0xfee258829f0479 0x107e438885708b9 0x177222ec4af172d 0x11ba233c07700e2))) (q (q (w 0x167409c446f8662 0x15604280548273 0xaf2111c22314c1 0x6e457744938522) (w 0xb5643882d4893f 0x10fa253c00d04f9 0x110221fc9b301d6 0xeda220c015002e)) (q (w 0x1272258c409173e 0x12761c183c70a66 0x3225ec359133d 0xe0219cc32f0672) (w 0xd5c1be44f78546 0x141606c8afe89fb 0x62286c2a3138d 0x8c40f740198356)))) (q (q (q (w 0x14960ce85e283df 0x23a298c10f1775 0x120c5a7453380f6 0x42c0cf817e8a73) (w 0x20242dd883882ff 0x116e1fa845a8ab3 0x1e022b8c0d30edd 0x8243b94573804e)) (q (w 0xe1410487628aef 0x3542dc85771136 0x15de01387648413 0x1d8a104c2f70412) (w 0x9c5a442f78aee 0xf0425e457794aa 0x24c009808e897b 0x15fc2ab85ca8027))) (q (q (w 0xd422b457b8afa 0x5e40bd8a408afb 0x161e19187d08aff 0x241a2c5c5bd140d) (w 0x94496458d8b4a 0x11245828668804b 0x7ec12d459b8a56 0xfae44883ea84b7)) (q (w 0x27b22cfc3cd1645 0x2a5422945a1878a 0xe8c54145b188aa 0x21444e08a8e8b6f) (w 0x139a2dcc0eb11ce 0x11ac257854b043a 0xd7c2b7421d8906 0x60c061826086bf))))))) (q (q (q (q (q (q (w 0x1cc03c85da8b83 0x11840b784d28ba3 0x19342d8446588ca 0x14ac49545df8cae) (w 0x17c61c387cc8bcb 0x17c41b7852d0f99 0xd2a2f9c27d04f2 0xd2e15c82bf008e)) (q (w 0xb4c13d827909ae 0x17cc1e48681059a 0x17943e645f18be2 0x9e413f84d714b2) (w 0xb3416c85f10aee 0xb435845f385a6 0x4cc4c58a1f0a96 0x2ebc36a83a900f6))) (q (q (w 0x17cc24187cd0712 0x29541a7868109ae 0x17c42bb86990d12 0x17ce16982cd05b2) (w 0x7ec2e080c31171 0x1b54007869500f6 0xd2c01c804716ee 0x1a642f986f1057e)) (q (w 0x1a042f886890aee 0xb6413d827909ae 0xd2a15fc2cd05a6 0x9ec13c84d716de) (w 0xafc36d82cd05a6 0x1a142358c128697 0x1a242bb80510bca 0x9fc26b834b070e)))) (q (q (q (w 0x295413d82790cfa 0xafc16682d305b2 0x44a15fc6810f9a 0xdfa09ac13503da) (w 0xcec15e41ed8a0e 0x40401182bc8697 0x24ac221815505de 0x70c03e80ec8be3)) (q (w 0x3b60f981ab0382 0x17ce212881d1521 0x181e5af800d057d 0x108c1f78609866e) (w 0xe242d2841d01ba 0x18ae1548a8481bb 0x1926473885917c1 0x20fc326c91b0fd1))) (q (q (w 0x19761d5840c8cb7 0x4bc0a581550e85 0x1a1e06b8a268cfb 0x1a32367c5bd081d) (w 0x126422146d38c92 0x1b7e0c689dc8933 0x215c37681ed0acd 0x27c2382c6210bce)) (q (w 0x1ba40e087118a12 0x2bbc35286a10bce 0xe144dd41c18906 0xf04343800c8e27) (w 0x2f5c0c2468787a6 0x18642fa85db0c3a 0x616130825d02be 0x29605281e90159))))) (q (q (q (q (w 0x71a056c52b1651 0x1a842f386e90e22 0x71e2418aef0d4a 0x15341d687970d89) (w 0x120c4f8856f08fe 0xdca0f4c46b084a 0xf2436543738782 0x50409f81c88beb)) (q (w 0x2e625080b88283 0x1c02250c3e314ed 0x18aa30ec2c3008e 0x118423282cb061e) (w 0x87450283d8861f 0x89c43a856888cb 0x5dc137826d03e2 0x9be2a5848308ca))) (q (q (w 0x1d4a232c9d90b25 0x28fc2ef462b84a6 0x15cc3c845df95d6 0x1a962d789528ae7) (w 0x9ba0f0c57303c1 0xbcc012426f81aa 0x9607c84450892 0x21c44de81170f09)) (q (w 0x152c346868b10b2 0x11ac524411783c2 0x2a22365c4830ae7 0x18923a1c3a9069e) (w 0x1d2e3c785a70482 0x27744b381870eb5 0x1d2e3c785a70e96 0x1d5656285150a89)))) (q (q (q (w 0x30a23b7c6c90f1d 0xaa44f0886b025e 0x1d5428a830f0736 0x11ac3c385451236) (w 0x1d2c3c7876f0f0a 0x1e02154c4d70eb6 0x1514296877f00a2 0x1e3c3ad82a90f12)) (q (w 0xaa454f878c8553 0x16f461042a98f1e 0x63c4ee430f8f1e 0xc3c3ad439b93a2) (w 0x1d5662486f8861f 0x21f43c083e31096 0x1d2c3c9878f03c2 0xbb42f7476f8552))) (q (q (w 0x289437c82650f7e 0x1dbc11386db1892 0x2b44203831d019a 0x1c8408b84150e02) (w 0x1e4c1f1887d0752 0x1e343c081e10e96 0x45e154878f061e 0x45c3c3875509fd)) (q (w 0x1e3443e878107c6 0x1e3c0f082a9061e 0x1e0a08bc74b0f26 0x45e3c7811716ee) (w 0xaa617086df13ed 0x1662176c4770819 0x52c05d430f8a3e 0x2ce43c98121080f)))))) (q (q (q (q (q (w 0x236223bc30d021e 0x14842f2451f9086 0x17961c383750522 0xd8c36dc01b0ca1) (w 0xdc2f546df86c2 0x177e49485de8e03 0x14e147805305f5 0x1b7e1a783dd0dbd)) (q (w 0x1d2e129846b0479 0x26123b7c9dd04cd 0x1f0e0c687bf13ba 0x15921e8c59d07a1) (w 0x134a2b2c85110b2 0x190c32f417182e2 0xbfc0c183290512 0x1d2c56f8211006e))) (q (q (w 0x12bc235825308aa 0xa26241854b084a 0xfa43d282eb0c3d 0x22cc2c485690ad6) (w 0x179c43886ed172e 0x107a2cec54b0c42 0x5340b5441f87c6 0x2da449c416b83ce)) (q (w 0xa1a0f3c0f5021e 0x12c17d4643802e 0xf24262404b852e 0xb141d9429781b2) (w 0x5c423142c58772 0xe84215868085f7 0xafc35d43b38852 0x5ec0c0812c8773)))) (q (q (q (w 0x1ca4013872a8857 0x1f9401387f6898b 0x57c17288d88cbf 0x291c130825d0ade) (w 0x3fc15f42e5946e 0x59c45940ff8396 0x26c05f46bb9096 0x1d2e3e1806a817f)) (q (w 0x1a9224cc52b0931 0x144c09846a58a52 0x4d60da81348263 0x1f0a093c473024d) (w 0x1c41c540d781ae 0x38e17180e28717 0x4ae5d2812b0afd 0x1e42172c1e305c9))) (q (q (w 0x2d4a2bfc73b00f6 0x55c052479184f6 0x17b41dc40a585f2 0x1f0e0cf811a82af) (w 0xd841b181e30db5 0x86610c88b28db7 0x2a5a27dc1a109f5 0x16f44b647d183fa)) (q (w 0x15341c7856a9037 0x1bd4490837c903b 0x20d61f189cd105b 0x1122424c54b1379) (w 0x2e742244865852a 0x112629b80f90532 0x1423585590a8d 0x14ac40b83fd105e))))) (q (q (q (q (w 0x1fe41c4852d0fce 0x11a460a45598eea 0x16942dd82fa88d3 0xe242a3810f182a) (w 0x11a628c846885f7 0x208c23480450d31 0x231c234c7750ab2 0x219e0bb811a8ab3)) (q (w 0x2bf2014c0590051 0x2741ce48698792 0xd641dd874c873b 0x1f9c42687f88777) (w 0x14923a6c1d70a5a 0x23844ee8719044e 0x250c34586f91642 0xf8c39f884d10ae))) (q (q (w 0x1a62292c5591012 0x1fe42928523004a 0x246c29587e70e76 0x210441c846b102e) (w 0x7341224025805a 0x146429181b50a8a 0x3141938254839b 0x1fe402387190e76)) (q (w 0x73460a82310af2 0x21040128823021e 0x15644048839005a 0x2edc33e8104804b) (w 0x8c60cf89fd0f86 0x8cc046867d16e5 0x180c4b2817f0182 0x21041f1874d0cf6)))) (q (q (q (w 0x1f9c2bf85591012 0x8c439d87f90a5a 0x67c54f8515048a 0x1b3c40d81d70a32) (w 0x5fa292c0250b7a 0x91411885250476 0x2a7c0cf85150a32 0x16f4367881b03ae)) (q (w 0x2845734025804a 0x1cec2bf87f9018e 0x25b4289852d0fce 0x156440485a3158e) (w 0x180c34b841e8a4b 0x156441e45798bf2 0x19f607c81228aff 0xd2a39fca8d1321))) (q (q (w 0x274187434b851a 0x27d40d2409d8aba 0x9b4135814d08ca 0xfe42ca414d8476) (w 0x12cc27441a58aba 0x23643ac846d02f6 0x183427c865901da 0x239c363863f0762)) (q (w 0x18041d383ff13d2 0x14cc33385fb0bfe 0x15541a787cf105e 0xf8439d807b018e) (w 0x20e43d5857f1012 0x20243d580c715ce 0x9439d807b0afe 0x103a076c775107a))))))))) (q (q (q (q (q (q (q (q (w 0x20bc40b80ed0006 0x1c62076c775107a 0x215c3458b210542 0xf8c3ba873b109a) (w 0xa135c57f1012 0x20e4417826b004a 0x20f2135c83d0eea 0xb4420426d95c6)) (q (w 0xb63ba883d04d6 0x269c0d4824d1829 0xc341b28841086e 0x17ec2fc88e7114a) (w 0x31c23588230a66 0x3b401687ab000a 0x20241a7882f1072 0x1cec03d87750afe))) (q (q (w 0x14941b48840805b 0x20f42bf8809018e 0x3b6016873b00f6 0x12b404680391219) (w 0x5fc50980c10466 0x19dc30186ad12ca 0x205c012884d0cf6 0x6dc28c8231020e)) (q (w 0x145412288230d9e 0x16f42a3819f03ae 0x3b43d5807b005a 0x9639d883d0eea) (w 0x941f1826d1081 0x15fc40481d70a26 0x3b43d5802d107a 0x7840408698804b)))) (q (q (q (w 0x1a62016c83d004a 0x23440f0802d0ec2 0x963ba883d004a 0x7440f880e51221) (w 0x1972016c483039e 0xf841ee82c90f92 0xf8c35d40ed88fa 0x8c62d48b2682ff)) (q (w 0x28b2135c6110f69 0x2e44c1426d818e 0x2c2c50b81a5032e 0xc4c17d40b98b46) (w 0x145428c88af08c6 0xa8608783890a8a 0x1e1c2358b3f0f09 0x1dfc3ad80510542))) (q (q (w 0x44a150c7890e26 0xa844274113941e 0xbee06789d28543 0x2e0a150c2a10f01) (w 0x1872186c545021e 0x8c23a430f863a 0x2a4a1b4c521166e 0xc3a1d3c61b0302)) (q (w 0x45c3bc826d082a 0x1dfc1d4875b0502 0xa843c181e11376 0x1de40638b70861f) (w 0x10de1508783022e 0x1d6c14084770615 0x10dc3c082a10f06 0xc3c34b868b0c06))))) (q (q (q (q (w 0x10cc1f18b4e8617 0x1b2455b87850f26 0x45c3bc80c703c2 0x1dfc02882a10f06) (w 0x1e243ad87811376 0x275a185c30b0f1a 0xc3408785c90b1e 0x1e1a186c5450a8e)) (q (w 0x1b2418687850d96 0x7842b181170d3e 0x1d6c3c6830b0542 0x24042f983a6861f) (w 0x1e2423585730d36 0x78424181170ef2 0xe9c1868786874f 0xc2c2b18483154a))) (q (q (w 0x3b4373863d0eb6 0x31c0f0878d0d1e 0x1e0418787890ef6 0xa843c181170ef2) (w 0xc343648784861b 0xd844538a7c861b 0x1e4c1d4834f07c6 0x15142968ab70efe)) (q (w 0x45c3bc80c703c2 0xc2c3c082a10f06 0x1904359430b861a 0xc3652688d90df6) (w 0x18e431f8693083d 0xc2e1858720861f 0xf8c4a3844f16ad 0x45c61d8778874f)))) (q (q (q (w 0x21f4150878303c2 0x1cd2219c30b0f02 0x1b1c1b184e90ba2 0x1a3434881fd114a) (w 0xc8c2448aeb10b6 0x2c7221bc0c70752 0xd3c21b82c91832 0x1b7a21bc3dd018e)) (q (w 0x24c43738323116a 0x10dc2a781f5148e 0x10de06383a908d6 0x1e3405cc24d0171) (w 0x113c21983db086e 0x1e4c3bd82a3053e 0x1e243ad8051074e 0x21f43c08721018e))) (q (q (w 0x1de415087830616 0x1e4a219c1e1022e 0x1d6c02883a70172 0x10cc45683db0f12) (w 0x1de439080c7069e 0x21f41d48781022e 0xa843c181e10616 0x1a2c57586de8173)) (q (w 0xf843398857114a 0x2e43c6846b06fe 0xd3c1d48433115a 0x1c843ad8051018e) (w 0x1e0c0f081170ef2 0xc2c3c0887d0542 0x22405d40518f12 0x1443c3875b021e)))))) (q (q (q (q (q (w 0x31c1a786b70f26 0x1e0443e83a90e42 0xa843c181e10616 0x2d5a044c1170ef2) (w 0x7742c7879307c6 0x145429184ad0a82 0xa7408788af11e6 0x1d6c02887870112)) (q (w 0x21f43c08721018e 0x1de415087830616 0x1463c781e1022e 0x46c59c814f055d) (w 0x43c5a980bb01e6 0x2e62ab85cc8113 0xfb205dc0cf0be9 0xf2411841178602))) (q (q (w 0x8c6022867c83c3 0x16b410b82a90299 0x85e1d186b8829b 0x9aa05dc3f70175) (w 0x35c030401b8036 0x124342406193ba 0x236460d849081af 0xa8642585890612)) (q (w 0x262c45284d90c15 0x1da2154c3a906c6 0xcd403186850082 0xf3452c8059019e) (w 0x2fa06bc0d7077e 0x6663df81990466 0x43c0ee808904ad 0xabe3be89cc84af)))) (q (q (q (w 0x941d48b070795 0x1fd43f1883b004e 0xe1c2c58b7d100a 0xc2649a852f0712) (w 0xc2e3fc80250fcd 0x1dc2184c30900a1 0x20c1dc433597b2 0xfb61f187f4874f)) (q (w 0xea41f686d70fe9 0x20ec48d87e300f6 0xcd42d988390b4e 0xc2439b8b77100a) (w 0xcd62a588888613 0x1c72170c5bd05c1 0xe6c17043ed80f6 0x33418482e18b7a))) (q (q (w 0x17ec28788a88613 0xe6e03d8533163a 0x912219c3e30e85 0xf8c55944378a2a) (w 0xe72236c3a9069e 0xf2420e439d87e2 0xf161e288ca88ef 0x11f6021804900c1)) (q (w 0x2d42248c309106d 0x13542804525835a 0xf161c183c489ab 0x1e2a280c47f11b1) (w 0x1440cf8555819a 0x15540c78bc68aff 0x1441d9818f8472 0x63e0c780508b17))))) (q (q (q (q (w 0x15540cd81311351 0x2a3410282390362 0x12442bf858b031e 0x1dd2098c0510362) (w 0x134a02ac30b00aa 0x22ca0c7c5bd0b4e 0x7cc2c0419b9246 0x1dd412286c889a7)) (q (w 0x10a4562840f09e2 0x103c27882448aab 0x295c22244f18852 0x2b1429584ef0cd2) (w 0xa5413c44458852 0x21c45bd87d68aff 0x2a7429386e106b2 0x3409d854b0ac2))) (q (q (w 0x1264240849b0cb6 0x14ac2bf8ac90b36 0x130c35f8b89095a 0x4cc2148ac509e2) (w 0xad224cc3b300a2 0x12640da813b0936 0x2b1427886bf088a 0x13c438f83b30852)) (q (w 0x1b242aa8429158a 0xa6417a8ac8856b 0xee4214802b1266 0xa662548b1e8057) (w 0xee2222c6d30811 0x4cc3f142b5856a 0x1c7a24cc7371072 0x1d8c02884c38266)))) (q (q (q (w 0xad41c385ed0616 0xbdc1d9852b0d92 0xad42f68790856b 0xe1c36442b58a56) (w 0x13c436442b5856a 0x10a4562875d09e3 0x21ba293c6cf056a 0xe1c015455580f6)) (q (w 0x1d72015c3b3023a 0x21c45bd87ad0112 0xac3cc85550cca 0xecc028811d0f56) (w 0x1c8c2148ac5095a 0xae15a85270f36 0x1f5c38480c50735 0xea438289a68113))) (q (q (w 0x39403280890ec6 0xa74056830b0566 0x120417982ef05f2 0x2c7c14c89d50352) (w 0x19540888173141e 0x16cc364852b025e 0x246c1d98051081e 0x2dea032c429158a)) (q (w 0xa54169408990e2 0x1940c782cb1256 0x149c2148ac50a56 0x196015840f0b66) (w 0x17c2056c1cd04ad 0x19c414a8865053a 0x113439e872b0daa 0x1cec1d980510852))))))) (q (q (q (q (q (q (w 0x16cc05685a70a56 0x246c0328729081e 0xae293802b015a 0x257c31d85090bd1) (w 0x2b62848a9c80cb 0x2022088c9790d91 0xac08841738ab2 0x44644f8a9c8057)) (q (w 0xac5d484f102ad 0x101c59c402b8a56 0x91418982b310d6 0x55e08788af08c6) (w 0x2ff4087811904fd 0x15140ab8523182a 0x151c2c781708233 0x22bc23181570626))) (q (q (w 0x43c08c851513ae 0x55e4a783808233 0x97a0b8c4c9057d 0x2bf415f418f94f2) (w 0x15341ee885e8353 0x9165b78050839b 0x70a12bc1190e3d 0x7ec28785070222)) (q (w 0x2b605681c28223 0x19bc47d85e70dd6 0x16343bb425f83f6 0x120c54e8a2f0a92) (w 0xf6c1be429983f6 0x25dc1cf841b0567 0x1bfc06c83450eca 0x1b8432088570b82)))) (q (q (q (w 0xe2408882990dda 0xa6624181fb00f6 0x1d8c1c283c90351 0x1d7214cc7690532) (w 0xac08c829916ee 0x36c0a6425784ae 0x95e12b8244829b 0x95c14ccb850ab1)) (q (w 0x2a12bc1190ee2 0x180c009808f109a 0x1a2c42b84fd0d2e 0x27e2005c0c70812) (w 0x26440e742b58496 0x8de11b89f885df 0x257a179c1190ee1 0x14240d5895d099e))) (q (q (w 0x120c0fd81c3166a 0x98423f802e85f3 0x1a4c31d86ed01da 0x31c31488e70bce) (w 0x1774076431383f6 0xe6e48d8762870b 0x6c416e82370409 0x19941548088840b)) (q (w 0xf8c1a7855500f6 0x4743b240898a96 0x10544c486fe846f 0x7c43bb868d0b4e) (w 0xfb40448987114a 0x1c7c1d481b70aaa 0x8dc3ba891b0ec6 0xbcc08c81b70eca))))) (q (q (q (q (w 0x1d8c29c8774846f 0x26e43bb891b05ee 0x1bc17742a98ed2 0xd3c1d486670767) (w 0x1dd41cd871f0362 0x31c1548103056a 0x1d9438f81b10a5e 0x1d7410286808207)) (q (w 0xac11b80510206 0x95c3b382f30232 0x15b405e41038232 0x1edc3968be70186) (w 0x7ec2a581b71002 0x8943ec870b069e 0x2b340b9810f1236 0x1ff43f586631016))) (q (q (w 0x2f63b381030056 0x75c54f819f086d 0x40c3b380bd0f3a 0x1d9c0f386d8817b) (w 0x40c50e80bd00a2 0x10244308216817b 0xf8c5bd817f083e 0x1a4c37088710a96)) (q (w 0x146421041198dd6 0x43c2a085470a2a 0x1eb41e5879a83af 0x8161d4813300f6) (w 0x1e6c43786ef16f5 0x85e099807b0f5a 0x135c184871f0ec6 0x2e240eb896d00a2)))) (q (q (q (w 0x2f428a8ac5095a 0x40c294852d0616 0x8962c1820483af 0x1cfa0ebc1d70a81) (w 0x1a5402882dd0362 0x1eac05e85a3040a 0x40c0eb85bd0b5e 0x40c0eb85bd0f32)) (q (w 0x75c2de87231236 0x20434442058206 0xf2c04086d0846f 0x73a12bc3a900de) (w 0x95e12b81b10e7e 0x6c44fc823705dd 0xd403f808c8553 0x185c15285f70002))) (q (q (w 0x248427e838105fe 0x6cc12a86f50bf2 0xaa411381db1096 0xf8c063886115e2) (w 0x1ca43ef87af0fb6 0xc2c2a582570fae 0xac22681b71236 0x40c0eb85af017a)) (q (w 0x2304425407f840a 0x9561f181db8cda 0x50c03b80710309 0x8a4186830f0af2) (w 0x293c1d182550456 0x31c4308119125e 0x1f7c3d787db07c6 0x7ec2a587d70e52)))))) (q (q (q (q (q (w 0x215c1da872a8233 0xea4099856b0dc2 0xc2c2a581fb0232 0x2f426b802b089a) (w 0x81408181d70b5e 0x1fe48d807f00a2 0x1b844388b7b0e55 0x152c0fd83a90ad6)) (q (w 0x12b42978051040a 0x1454562852d0e52 0x16bc185807f017a 0x40c0eb807f0a5a) (w 0xc2c10b8118830b 0x2b1402884ad030a 0x1fc28a852f0a5a 0x135c015844d040a))) (q (q (w 0x168c2de85af017a 0x1fa2015c10303ae 0x14405e81331376 0x1eb426b899b126a) (w 0x75c2de85a30056 0x168c015873d0206 0xac4b1810303ae 0x1fe08181d70b46)) (q (w 0x4cc02881e70d61 0x1eb439e877700fe 0x16f42d1802b1336 0x40c26b80bd03ae) (w 0x9c43780248057 0x2661ee809880ff 0x120c42888590419 0x40e0c187ba817b)))) (q (q (q (w 0xdca08cc6750a01 0x2534341418586b2 0xf341df860683af 0xa0c4e289bc83cf) (w 0xe1c3eb4205875a 0x85e1c3830a841b 0x9561e183d70c0d 0xb8212bc1330fad)) (q (w 0x90c0f342a5819a 0x3761c485a501ba 0x10443644243819e 0x170438742a9881e) (w 0x28ba15ac0470e62 0x9a2170c4ff10e6 0xe941bd8219050a 0x144bb81ad042a))) (q (q (w 0x2d7c1a782df1622 0x1ec1fa83f10fea 0x1443f1842503f6 0xaa449a891b1026) (w 0x20ec1c4854b0e6e 0x207c18488270f4e 0x15641ed8c3f0056 0xe2436487ec800b)) (q (w 0x26ec1548a30842b 0x24845178215109a 0xf6c37986f510b2 0x8562ac8389000a) (w 0xfd415a82ab0581 0x203451786ed0c82 0xac10a89cd0552 0x104c1c4800507b6))))) (q (q (q (q (w 0x8562ac854b122e 0x2e3a10cc93500a1 0x17042b9871b0502 0x1bb437386410d3e) (w 0xdc0ae85ea850b 0x8f450984e7006f 0x188431389010d8e 0x14241d681c30f2e)) (q (w 0x27c44468aa50ade 0x1ec0e380e9050a 0x1fa4028846b0906 0xaa448d89351032) (w 0x85441287d31066 0x1401589170826 0x5761c48559187e 0xaa439782e10e79))) (q (q (w 0x30fc015815d0e62 0x576002855907b6 0x15640ae81fb0431 0xdc108415d8712) (w 0x19d423f87531426 0x1aac028848308d6 0x1bd449a879f10b2 0x12bc27f82a90de6)) (q (w 0x1e843d187ad0a96 0xac0ae838916ee 0x142ac83db187e 0x15941af81c2800b) (w 0x8f201bc8e710b2 0xeb418a8797060e 0x120c2b78aa5111a 0xb8c3cb415d88d6)))) (q (q (q (w 0x1210ac4e709da 0x152c4af4005970a 0x4bc2558a0a8553 0x2a144ac890902da) (w 0x2874002412f8686 0x193c09f87a4800b 0x16c45df8aef09ce 0xc0c438869f0d8e)) (q (w 0x21dc37086e70dd2 0x12bc12984251092 0x4fe2a5846b0906 0x3820b6c30507d5) (w 0x41c37089d710e2 0x1cbc0fd89e713e2 0x2bc297852b00a2 0x152c1fe802b0e62))) (q (q (w 0x1c8c1c4889b0ab2 0x27cc39b40af96ee 0x29b2057c389015e 0x1cf2070c42508d6) (w 0xda057cc3f015e 0xde24188590e22 0x47c0bb810703d1 0xd140238123050a)) (q (w 0xdc31d85c10e36 0x1ec0e380e501d2 0x1fa4235848303f6 0x206423480511076) (w 0x24d44f98b851236 0x1f4c3d686c90a8a 0x2ddc61f802b104a 0x219a0e3c0af0712)))))))) (q (q (q (q (q (q (w 0x7a64f3821d020e 0xd1420d80b30585 0x2ce15a870f01a6 0x11ac2b98b8709c9) (w 0x1a7c05984af0c56 0x1704088825f0dce 0x152c03d848313e2 0x2ce0fd863b0d86)) (q (w 0x2d7c16180290535 0x167c1ce8345008e 0x23c06080c30e2a 0x14ac28b851300f6) (w 0xac1c480b30bf6 0x15a421c89048053 0x229442c81c90386 0x152c03d802911ce))) (q (q (w 0xfc303402983f6 0xe7c067839d0b3e 0x2ce0fd88591292 0xd1406980d70835) (w 0x2cc31d85c10e1a 0x14ac50e80291026 0x7ec1c485130a2e 0xe2400285450ab2)) (q (w 0x145e180af038e 0xc3cd40058712 0x14ac3cf846b0a8e 0x1e843d187a7118e) (w 0x27cc5bb83890056 0xe2410c8389000a 0x70407281e88007 0x1f745c2855903f6)))) (q (q (q (w 0x1e645b780510056 0x1b243ed400596ee 0x27cc1c487e3000a 0x1c4c0e380030712) (w 0x152c1a788348007 0x121c07485d8800b 0xea41b040298302 0x29c3b340b3869e)) (q (w 0x35e0a780fc814f 0x107207ec21300a1 0xe2455182a503ce 0xbea088c5bf01aa) (w 0x4441f88bd5066e 0x16fc06a83891546 0xe1c002876281ab 0x446015876b0eca))) (q (q (w 0x1d9a0e3c93f09fd 0xa943b880d50222 0x1d941c3823e8223 0x1892088c1110eea) (w 0x2df402883ed03e2 0x9c3ba871f0482 0x1ddc2d380d50ece 0x4463b289610222)) (q (w 0x8e457081350bdd 0x1d9c01583ed03e2 0x31410c86ff01aa 0x1c7c06a87670222) (w 0x79e2d389c8826b 0x12bc2a589b9112d 0x1dac0f381e98eee 0xea415287710056))))) (q (q (q (q (w 0x79e09a80d50ece 0x3543b383ed01f9 0x79e0f3871f03e2 0x4d401581e90ed5) (w 0x1dc406a87670752 0x9042324135854a 0x4d42d385430a26 0x33408882a503ce)) (q (w 0x1d8c2968542826b 0x14fa0f3c111026a 0x20c34041e98222 0x26f43b485e50427) (w 0x1d945bd86f310b2 0xac3b584af0ac6 0xe7c3bb854b0ee2 0x3543b382a507a6))) (q (q (w 0x8fe0f381350ec6 0x179442886cb0ed1 0xa045bd86f31226 0x12bc2b183710eca) (w 0x84c3b8802b0ed6 0xa9406a87670222 0x79c3bb81350ec6 0x1a5c2ef40d5847e)) (q (w 0x12bc2fc86031202 0x16cc29481e88223 0x225a09ac0d50eea 0x268c02841e78a0e) (w 0x8fe256897a83d3 0x1daa120c81d05c9 0xac26f84d90a1a 0xe041ff87730ace)))) (q (q (q (w 0x17e442c885703da 0x2f43b442858bf6 0x6c354838706ea 0x142c1a784570ec6) (w 0xe0445f83ff069a 0x1d7c3b687c90646 0x2a94117429b80de 0x12bc26e84d90c6e)) (q (w 0x216435684590966 0x19ec33986770c82 0x1dca117c7c90c6a 0xcc003822f0536) (w 0x1db401a8285011e 0x1dca117c0c70ebe 0xad63b5829b8056 0x7c407f422f845e))) (q (q (w 0x3fe028806f0ed2 0x215c42c81ed0ad1 0xbbe13086390c76 0x23c17781fb01fd) (w 0x1dac23580c7050a 0x1dc426f84e30536 0x8bc0494035806a 0x31c1518af1050a)) (q (w 0x615a8001063e 0x24c14282a30569 0x31c26b8001006a 0xb5c14688928003) (w 0x29c1f8854b17aa 0x14ac1fe841b007e 0x3fe1c48772806b 0x7ec042c08500a1)))))) (q (q (q (q (q (w 0xe1c489422f8eba 0x6ac0af851e850b 0xe8c33682610a1e 0x215c31f81c309f2) (w 0x17e430088e70bc2 0xa3606381fb0bf6 0xcaa109c2130509 0x24c136803b0002)) (q (w 0x215c33086030d16 0x17541bf86130cf6 0x1cc13483e10762 0x199c5788ab300f2) (w 0x1db43af871f018e 0x1dac16f81350eba 0x1dd41d4834f0056 0x63b282130ec6))) (q (q (w 0x1fc3378603035d 0x1e63b281350eba 0x178203fc1fb0bad 0x6be2fd828d0756) (w 0x1dac3b6875f010a 0x8bc3b2875d0056 0x4d403780790ec6 0x1d74063806f011e)) (q (w 0x84e3ba871f026a 0x8be191848910b5 0x14bc0d889a5179d 0x1b340e1426d8b46) (w 0x974130815f09f2 0x15341d1892e84bb 0x4d4261875c850b 0xa8c005871e851b)))) (q (q (q (w 0x1d7c13a8777128e 0xac3b581350eba 0x1d8c14683a907b6 0x1d9400087751236) (w 0x55c151800a84eb 0x1dd41d4839a8017 0x1d74063871e851b 0xc9442d429b826a)) (q (w 0x15742cc42ef891a 0x2acc1248a0f1372 0x261c29781b10766 0x1c7c09a834f00f2) (w 0x14b40c240798eca 0x1d8a179c0790ec6 0x2f54179838700f2 0xcbc0eb8b0a80f3))) (q (q (w 0x1da20ebc4c70b46 0x6c4016868115da 0xb6297802b0ed6 0x1dc2179c135130e) (w 0x2acc4dc82f303ae 0x1e43b2834f0e3e 0x84c13a828d0536 0x2c2a0ebc7750002)) (q (w 0x6c17c42f38b46 0x11ac0e6831314da 0x17943b484250906 0xac3b5876d0ebe) (w 0x1dc4117876305fa 0x12843bb824d05e6 0x1c7c09a875d03f6 0x9d4000807903ae))))) (w 0xa3414d87650426 0x18eea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135044006570106933),(1,16711950505),(2,38388006967746292936794197),(4,1139537711398051865),(5,17115778072222881965201009075024035865),(6,119860593524869),(7,9664757776),(9,153933775577093),(12,762601289780547599211818008582),(13,262470492258846274375257702421),(15,7674638256168252850309),(18,138546787311701),(19,16979255381),(20,34156213151735781605679149),(21,2040039),(22,75262310749051458631376988),(23,15089945617330784911409),(24,623994323798500117755466940549),(26,186344840991359768994928734849620777456405984391651410),(27,1032479775865302696978226315317),(31,1013430876934627488),(37,71334740884036637108084869),(39,139103590523025),(40,1474612),(41,1062970472298815621),(42,138551418593404),(48,66498041373285356730941576),(50,6510963000425403027725480324497428),(54,15053101672080754704428),(63,4612100396326712680468),(66,14295408692),(68,314474553079750604642761220121),(76,188022998655063),(78,77077876473537965256589472),(79,1824030971037630470),(80,140754603163743),(82,623994324093756124721187127444),(83,9187577545774966227040),(85,188025011920983),(86,940927521757171778295085572116),(87,16711950360),(88,936845489248239752),(89,12544348973408069525572),(90,139103120875733),(92,77682892880257378365997248),(93,140202833780944),(94,126035128889807458127282244),(95,999903583431557262),(106,136902151045245),(107,1031432078687051909),(110,1148554810285105312),(111,161631296610310),(112,309519165776233375327597371445),(113,307041169708493863709477290050),(118,8276094665860639745236720230613024),(125,12148121733),(126,12953559092),(127,15101272232),(129,34155733495845923638968337),(132,32038858743756181790359570),(136,3133427582613444021527793220651792040836218912),(137,1076486767530885288),(138,38388006967746293205024828),(139,311992929976338370548002816066),(140,4237311749177297981555786200275051154778791982),(142,139103724535895),(147,33854018585804027250196524),(149,18611342099260499994968268333807779889),(150,4649056922773817245740),(151,42540448221151261524202166818721923276),(152,12952928308),(153,4612122914324849532953),(154,16711688360),(155,12987079838376689066064),(156,9408979022454189703388),(157,12483674284),(159,2576175538829649066693219435855937),(160,1387137825576951828),(161,28412966764657727915630612),(162,846824739463723367325563019334),(164,14161526950),(166,140203840512193),(168,103670075013913113367658534),(171,3579091739247999762464),(172,262472305979671137239970709570),(174,284383377088762633030765248297158144730067910848266284),(176,13208337187768912715823),(178,13577312602188096593959),(181,12819341489),(182,262472306053458114634186285122),(184,8117526762517664243825),(185,138555176222816),(191,14093884498192760496175),(194,1098998720098902164),(199,435582533445409076593525453312685498605600),(200,8892267488468502978696),(204,8191223660772641087630),(205,38388006954230545581228102),(210,140754602909886),(211,990895282853200005),(212,120960776314993),(215,3133424859191373293143475735843297000618663956),(217,15238051027666000945239),(224,37783101291044111051563044),(227,314474553079777631738687881296),(229,103366241058964),(230,37782916796576830470152224),(234,103366241099909),(236,77379554463061319026475032),(237,314474552489441271389002047513),(240,1148550411231936725),(241,208915598762076),(243,38387453493361539474415648),(244,1098981675117879348),(245,38388006895683750760792096),(246,188024743452742),(247,1126006022332702874),(256,1139536614571491497),(257,140203236384913),(258,37783433377473435775156301),(260,16980385985),(262,136903760986196),(263,9335183028513058496708),(264,314474553079800153585719427120),(265,1135044006570532961),(266,500914421643819640010615308132436888911916),(267,138555176984700),(268,16711876660),(270,38388006967746293205008432),(273,1148557009576927452),(274,58033125377500208051953689),(279,37783101264017566625923104),(280,125905893924997),(281,12953575596),(282,140200686117036),(283,116560380469332),(286,13208364209916567396422),(287,1085481871217647725),(288,517282369375194297971451155817807286337568),(289,140204444614881),(290,16711950388),(291,140199880671404),(297,108505778346419773397311553),(298,139104328851662),(299,64077680562490220864774169),(300,34156213156237184156049425),(301,11806479192865823432752),(302,3568538477255042852988783921808678113652244500),(303,12581242467601325924372),(305,932333093527847048),(308,262474421489161483201370275844),(309,262470492258846274375257702404),(310,9408961006405137375380),(311,633893309312483261971052683365),(314,1135044010261676129),(315,218259904036963),(316,1613956),(317,1630340),(318,1728644),(319,1859716),(322,4612122919274396745760),(323,1459212463857246212),(324,21104030014091578386176649453187465281),(326,1135044006570106973),(331,140752589594769),(332,16711950460),(333,136900472741921),(336,34894767858756870265132534910787480476180216758316),(338,16712081601),(339,13503584177088541343790),(340,38388006945207401125904416),(341,15436726471),(343,945894393560867997995703713862),(344,169876224376840),(345,188031454339154),(346,1376358),(347,9003002017000365596820),(349,1121528813467713696),(351,1081457),(354,1567320846489067604),(355,279807698323500492044639010848),(356,15053020595190753755202),(358,1679492),(360,15089914069593136472110),(361,1695876),(362,15237582624166085640279),(363,314473646385412919117069566022),(364,1794180),(365,314474553079777614144354091056),(366,136901815607429),(368,38388006967746293205286972),(370,517282369375186869726752533728843304239136),(374,3579082725447983898644),(375,309515538777373061912037949457),(376,136354543165644),(377,1148554810352066750),(379,16980279464),(381,1153045214162190541),(388,16711688304),(389,16913170556),(394,2535563671855448907461402672087084),(397,8194407950801318875095517702299680),(409,9445849982156702089420),(410,4686036004055584063548),(412,132505782591621),(414,17181450428),(415,1013395138041413765),(416,8892253978219376681096),(420,72846082459336082153635976),(421,1031437027898433672),(424,1387177408666705956),(425,462804790350093481308189430282135533568004),(429,38388006967742993730805780),(436,69218862436280206116585609),(437,14093884496543895789647),(442,1031443076219551892),(444,9261364524272049627284),(450,479138344104290253687573984152316280881156),(453,238710573607624723),(458,15238051027666000920663),(459,124826092304153396034289690),(462,137454054760658),(464,125909249466501),(467,16107872405),(472,119687567288493311217205314),(475,307041169708493863709275947074),(476,1966212),(477,125909182669013),(478,3468379716618840866835),(482,123709353992340),(485,4685909894469455093780),(487,855776849074200712),(488,1148557009375371469),(492,38388006967746293205024816),(509,108203030288100962368938063),(519,17181909221),(522,12987016787981905371153),(523,51177428023221085793878941840464576518),(531,1745064),(533,38085332759438776219418673),(535,1000352270494106844473351045152),(536,11806425167262682431505),(537,38388006895679902000087060),(541,107598567378292548068548676),(543,7221231096757792477544315527307269),(544,13134568226422339477509),(546,309514329740872973494287368224),(547,129757741613220),(548,8449599694786327117957),(549,1148555359906676908),(557,8302025743848468381841),(558,14093884491596093415511),(559,279807698175895012607363776544),(563,15089733919008555704326),(566,4686035998007800537120),(567,932341890627543176),(570,125909249728676),(571,9445746397715736731808),(572,1720444884026400827),(573,1013431976714739857),(574,8117436691074872647813),(584,16107708528),(585,1031441426616467592),(586,60487033805847047212695403383126097964),(587,1139543212245418148),(588,76171182027701718755057717),(590,1139543211977121997),(591,881447464110555515214675484723),(592,38388006895682650913603616),(593,1153045214430666897),(594,1139548160047939758),(595,119860929085644),(596,1135039063399170220),(600,58488547095799759462919609156178034720),(603,67132261031769992436841700808414363654),(606,17114554581),(607,15237582630763826569278),(610,16980279320),(612,8117526762517664243845),(616,1080995317645164718),(617,11363577191111498047513),(618,633902075796026815506279694510),(621,1387141674538803220),(629,1013428676568686728),(633,314470018906806646047871598609),(635,1540287703718486023),(636,96725429056282854917668884),(637,8892267506061293125777),(638,188022797295635),(639,14093884498193834369118),(641,63473212966837899587181743815665393708),(642,1013431976714764433),(646,15237506058024617959431),(648,1927607717301207090),(658,15385134050510213914643),(664,127006345175209),(665,1261054628464951321),(670,62871005569952444725706888),(682,102763306790158905553362969),(684,138555177050236),(696,1153045214564941969),(699,1139530566720929996),(700,10367642179909597126688),(701,5132063721736688662495436910100668),(702,108202698242201282962071559),(704,11363577188362718978073),(706,9224227824150016016556),(707,111225344864159682825822285),(712,140204377366732),(718,51344007512730298545539453113579569196),(719,1013431976446238880),(720,9445746394417000456352),(731,1711436585126076507),(732,126034501659974902866935813),(736,11806425149670160539665),(743,2435051291319650533380),(745,172881056005580874663032708443925809012742),(746,1787965337157812228),(747,4612100396326377136148),(749,1823994134176776196),(750,1842008532686258180),(752,15385147558008749203476),(753,869299194305052817),(755,3547445),(757,3910970977696532979718),(761,886461786031288140784654999584),(762,1013431976244936864),(766,3449113),(768,3514649),(769,3547417),(770,3219739),(771,131956026753228),(772,1080987620258488526),(775,3252519),(777,14499618272979467206722),(778,1783483730447679532),(779,14794766178158820032578),(780,1819512527466643500),(781,1842030525603495980),(783,14942340130748496445506),(785,2213848007115335213076),(789,38388006967746293205090369),(790,111225344855152483302383633),(795,11806353092076257017881),(800,3547457),(801,1459212463857246217),(802,124826276857169123925016614),(803,3252549),(804,15385147558008749203492),(805,3219805),(806,139654687866964),(808,32040223973969267557703684),(809,1878068121400131634),(811,14610298737421724516418),(815,16980574420),(822,96718677692073663508422681),(826,14020088513050473570349),(828,96718235024267886302036000),(831,9372026980363782176934),(832,1376388),(835,547233879785268486219259510917),(836,14228160596),(841,3514721),(842,12885983296),(844,16912515196),(846,1661881595122647120),(847,3449189),(848,3481957),(850,139104932995285),(851,309521886228302928163606331430),(853,3449191),(856,17046732926),(860,2271904730338006202848682145497134),(861,1720444885033271343),(866,279807698323500495343442067494),(867,3481969),(868,16711983320),(869,13134644792563942072388),(872,1081430),(874,1081368),(876,15033466976),(877,63145226128563981892316692146670911564),(878,37783101318059662709923844),(881,14056927951404959334448),(882,51177427936563469212387987540404125700),(888,136354073264332),(896,3911029531088892821543),(915,1116971878934913049),(928,4612122914324849532948),(930,13245334269153927553118),(931,117110136447109),(932,123706870472837),(933,66498594793621966526972040),(935,131957302001805),(936,15053034108739421585474),(937,13208440776058035019846),(938,210562785665109),(939,9408974517204422500559),(944,1098977826223325317),(951,869299193499730080),(971,279808000370424893023302664236),(978,14905541226988472623148),(984,9445881521099398430892),(988,126035128867289459990429732),(990,15384967400829514850324),(991,106115355779217),(992,15385147574503235821645),(994,1720444883154198590),(996,123314603042287727034376258),(998,2031748),(1000,11806479192864682352657),(1002,140754200338657),(1008,1031445275444158597),(1017,13208422760010325221414),(1025,309519165997544756919495245870),(1032,12987070831176427241489),(1044,1153061709118423233),(1046,210562785665106),(1048,16980287669),(1057,12618036870511105556559),(1058,1139548160517644476),(1059,1139548160517644349),(1060,14020097521898996146268),(1061,1720444885033271358),(1062,188022797295701),(1064,3416421),(1065,279807698323500494243930701892),(1066,3468379737510031597576),(1067,3383639),(1068,3416445),(1069,37782916796576829731733536),(1070,37783433354953239219109968),(1071,37783433354953239219109920),(1072,37783433323428041827393568),(1073,14093884496544566927422),(1074,1099004218327728261),(1076,123709555384453),(1080,3383679),(1087,119309897203776),(1088,14563311640),(1090,140204712829121),(1093,136350247157824),(1094,1711436585126027349),(1099,38387896273767753061204000),(1100,314473646385412920766806753312),(1101,139104932864216),(1102,140204444491992),(1103,3121461),(1106,3416405),(1109,29319845709414273399390228),(1112,19647332235247982129446932),(1113,1720444885033402462),(1114,3449173),(1115,14094852773213029253207),(1118,37783433336941040001228877),(1120,3137857),(1122,38387896273750158727315488),(1127,14130714927699797540944),(1130,16980549716),(1131,11946737727),(1132,262470492037476332793191841836),(1133,2398346971950310694932),(1134,17181450409),(1135,140754468642997),(1136,14093884491596093440062),(1139,3416373),(1141,3579091736498750930976),(1144,136355281412265),(1147,119688268305299409180672066),(1148,38388006967746293205270608),(1149,3514709),(1151,1134960438653132824),(1152,3383655),(1153,117110136520878),(1159,1085473624411127944),(1161,118761551667348),(1164,9482747966750613733440),(1165,2040021),(1168,3449175),(1174,9298240007366002417800),(1175,37783433305411993916112928),(1180,136901345706132),(1182,38387896215219308503482400),(1185,3514711),(1186,16980025477),(1187,38388006895679902000398401),(1188,1711437685778513980),(1189,12544200349122673680409),(1194,17181909205),(1195,77380550699847784177467564),(1197,140204578291884),(1198,37783433354935644885319712),(1206,17181909173),(1207,16644120592),(1211,4612100396326712680473),(1213,1085498366040080493),(1216,134153036538020),(1221,37783433354950489835978772),(1222,15237452008780970213426),(1224,12685058222),(1229,1157562001888608368),(1234,1098977826827509908),(1239,140204511707358),(1241,10330415389651463372805),(1242,115465033918169381509677135),(1243,1153061708783009985),(1244,139649251811423),(1246,14020088513050473963612),(1247,69520909356178135445545096),(1249,115464222261428487545389103),(1254,14093884496544566927454),(1255,314470926191642825358326612016),(1258,127008962560166),(1259,16443228326),(1262,12953559214),(1263,1153061709118447806),(1265,314470321470415540720478142508),(1267,38388006967746293205008422),(1268,123314344747336099095494722),(1272,14020088513050473963580),(1279,103366240837765),(1280,8855473099851636269140),(1281,124807187701924),(1285,1153054011597529264),(1286,1031423832416747653),(1287,16040476847),(1289,13208364209916567396390),(1290,38387564200851427920691238),(1293,136901815607460),(1294,16712081633),(1298,936845490254913669),(1300,8043699247229109936261),(1301,12987016787981905797152),(1303,14020097521898996146236),(1308,1711436584052031547),(1309,136353401929873),(1313,134153036538004),(1316,13134568226422474448964),(1319,14020088513049668362285),(1320,1085476375001964680),(1326,1720444884026376251),(1327,564564738657337358001124933777),(1330,1148548762098712766),(1331,2398355985746635202580),(1332,9335151509363248971948),(1333,1148550411030372524),(1338,136355616866513),(1342,12987070831177568526368),(1343,1013431426019229760),(1344,29319919473846178935898120),(1347,127008962683044),(1348,29319919527918515347783700),(1349,114361021636741),(1350,15503605935),(1355,11806208974138261053457),(1356,1030089729150913121985339998212),(1357,1148550411634622662),(1358,14020088513050138124341),(1361,1153045214162182304),(1365,15436865735),(1367,125907236061293),(1369,3579091739247999860768),(1373,34156139369260889183625233),(1374,1661881594988331040),(1375,4538335942979625869344),(1376,37782510954696409709248544),(1377,4169428084752130891808),(1379,140204444647665),(1381,6457112614906776092808),(1382,16980582641),(1384,17181450385),(1386,12544200348022960726041),(1389,16980582593),(1390,139104932995301),(1391,314473646385435442613838397520),(1397,12987016787981436035104),(1398,125906229543045),(1399,13134590746619634556964),(1412,1153061708313141438),(1414,56827052665887519546088331729502306370),(1416,36875853429412795251048468),(1418,140204444623077),(1419,1080994217999245484),(1420,140754200338648),(1424,12987016787982039588881),(1430,1135039063399170237),(1431,15680241429891399680048),(1432,38387453493361538668937248),(1433,1153061708514320560),(1434,11363649248705133256724),(1439,16711983329),(1442,11658900736126696767535),(1443,7969952820925654245509),(1445,161631296610313),(1446,1148550411634393254),(1447,38388006945224996063715360),(1450,38388006954232195318513696),(1451,38388006954232195318456352),(1457,131957436235919),(1458,136905574195425),(1459,9482747976646218530880),(1467,16711950529),(1468,115457101809203891151839319),(1469,14093884498193632993367),(1472,1031445275242807444),(1483,1720444884026613847),(1486,1022438075987951764),(1487,1585320401457225760),(1488,8276094660117651752209828521984032),(1489,12876304794493026664514),(1493,1085498366040055973),(1502,101552757571491348361781273),(1503,14093884498193834369086),(1504,9408956502806651158732),(1508,17114833145),(1511,1153061708514443436),(1514,119860593524904),(1515,1261025489527644167),(1517,7231862348606625349765),(1518,14020088505352482988085),(1523,1008905279020638229),(1524,13134550211474074664996),(1531,132506520756388),(1534,1564844),(1535,1148554259522642124),(1539,12147925016),(1540,1932095923027591238),(1543,11806425149670295044143),(1547,11946811558),(1548,15089819494548301324294),(1554,13134824936549372452965),(1555,3910998008641085620268),(1572,235851553103957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715603 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa34000802d00a1 0x2a016c2130eea 0xb43b8826d1372 0x1d7c38f800100a2) (w 0xac3b581350eba 0xa34109876504ea 0xb7402840018536 0x87415481f10017)) (q (w 0x1a0459f87690906 0x9340d2402d8ed6 0x3be077805080f3 0x1420d2c1d100a1) (w 0x73c02840fb81f6 0x7460e98050839f 0x1420e5c1cb00a1 0x20402841d383aa))) (q (q (w 0x21e04380508103 0x1420eac52f00a1 0x14ec02841d78a6a 0x3d607a80508427) (w 0x1420d8c1b100a1 0x3dc028420b8416 0x4060db810081ef 0x142082c1b70209)) (q (w 0x87c028421d8442 0x8864c08050843f 0x142136ca1b00a1 0x26440284275928a) (w 0xa6e49c8050851b 0x142154c96d00a1 0x269402842dd93fe 0xbfe506805085f3)))) (q (q (q (w 0x142181ca0300a1 0x240c02843079486 0xc3e5768050861b 0x142189c8df00a1) (w 0x6dc5f3432b8e8e 0xcde6038050865f 0x142123c24700a1 0xe84028435f9062)) (q (w 0x260db800886c3 0x4721b8c53100a1 0x6dc052411d836e 0x6de0db8368814b) (w 0x1421b4c76100a1 0x8dc028405580aa 0x1f9401587dc80a3 0xf041e98606846f))) (q (q (w 0x166405c859686e7 0x8dc01387ee8173 0xe865a387cc8737 0x2f2196c32d0c11) (w 0x223418a88d90506 0x134205ec48310b2 0x1942e04315941e 0x1960fd80c30306)) (q (w 0x14240e1889f02b9 0x1b0c35481c101d2 0x5760fd846b006e 0x183c0458b4b0af9) (w 0x179c2c084170c2a 0x5ec0ae8a9d0dda 0x109403d848304c2 0x17ec31d81c101d2))))) (q (q (q (q (w 0x7ec23580370d52 0x7fc07481c0806f 0x5761d5822e8117 0x2b647388590159) (w 0x92117c4910f4d 0x3dc2234025804e 0xb0e19c82c28767 0x11401081b706e9)) (q (w 0x1f8413e40218522 0x6de148853706de 0x110c27a89550f99 0x14dc13d827f0572) (w 0x84161427d8522 0xa440db83c104fa 0x129c1b082d28043 0x244c1ba81850a42))) (q (q (w 0x860108537010a 0x16620c2c359094d 0x217a0dbc7b109de 0x8fe2a58897047e) (w 0xe1c3b9832b0f99 0xf6c0db427d8042 0x1a4c3368409044e 0x1bb4375883f0c82)) (q (w 0x7ec0638bdd0942 0xe645e041b78902 0x8d42d58a6b0b26 0xae60d18a3a846b) (w 0x217c18e80c50e2e 0x20fc2a583e310ba 0x126c0db87a9046a 0x11d4223851b0902)))) (q (q (q (w 0xd74440829117ee 0xe7c3fb8383100e 0x841c383d5107a 0x28a408041b784fa) (w 0x31438b84fb0346 0x68e3788a750182 0x215c27b838b013d 0x59c09386190202)) (q (w 0x7dc0ff819f0d16 0x8fc204893d112e 0x1f2c26b81a30942 0xf8c2a580e51056) (w 0x27e37882fd14ea 0x30406280670e2d 0x2eac0a9823f0632 0x29d4378809f0296))) (q (q (w 0x20fc1f183c107a6 0x67c3b94067873e 0xf041e986f11666 0xd7444080670b56) (w 0x9f43fb8383100e 0x841c383d5107a 0x28ec38b4067836e 0x179c1a8812b1022)) (q (w 0x5dc18e82e50dda 0xf841ee8261081a 0x1924222863b0d1a 0x19c43f81fb018e) (w 0xf5441e81b701ca 0xd7444084d7073e 0xe0c403882b0f96 0x9f401083870fee)))))) (q (q (q (q (q (w 0xe1c07c87cc80cf 0x841c387730042 0x1c5c1a382b8813f 0x201c1ae8881018a) (w 0x3960108383070e 0x40601083870ee5 0x49e0fd81af011d 0x1f2c1ae888110fe)) (q (w 0x1fdc1c188071056 0x20f4543882104fa 0x1bc0108387092e 0xa4404f8475173a) (w 0x8c43e6406780ce 0x4040cf8021070e 0x3943d4406780ce 0x22044038067018e))) (q (q (w 0xd7401083870706 0x181c02785c48043 0xcb414b845b0176 0x1c5c1c183bb0792) (w 0x1ea406380c3100e 0x19e06087390042 0x201c1c188690f99 0x66418883a0813f)) (q (w 0x39619880591476 0x20dc07283730351 0x1c5c03380c10042 0x39639c809f018a) (w 0x40642b8871116d 0x20dc1dc847d02e1 0x1c5c03380c10042 0x52e39c809f018a)))) (q (q (q (w 0xc44051805f0925 0x1efc0cc82070136 0xdb419880591476 0x304010814b06e6) (w 0x27c062871700ce 0x1dca02fc0e50e72 0x1f32033c7cd008a 0x2cb4072c1d1010e)) (q (w 0x15d4072414b85ea 0xecc23a85230296 0x84148853701ee 0xf8c2578b5481cb) (w 0x39607287728297 0x2e743b980f708e9 0x3960728291010a 0x84033892d11e1))) (q (q (w 0x1d2a07bc3d30ee6 0x11243b9415381a2 0x3dc01083b90106 0x1a4c009838481ef) (w 0x250c27b81678c02 0x66600887cc82e3 0x68e1f184af116d 0x22da0d7c3d501ed)) (q (w 0x6de438885707c6 0x20c0b781491701 0x1f34252824d135e 0x20fc07b8557035e) (w 0x215c43881a30107 0x27c02f808f0bf2 0x244108021106e 0x1ce407b80e50fee))))) (q (q (q (q (w 0x1be45cb83b68293 0x2acc3458943173e 0xf8c257810106fa 0xd3404181019586) (w 0x20840d7806f1702 0x27c2b187f70012 0x20dc3e5882b00be 0x1ce40a4835d0042)) (q (w 0xb52041c0f701ca 0xf545c0414987c6 0xdf4047834d00de 0x1f2420586970c06) (w 0x8441b805f1056 0x1f2c0cc84fd0bba 0x3dc004882109ee 0x27c3fb808307b6))) (q (q (w 0x215c04c873901ca 0x181a004c09f0fee 0xd7402783b7071a 0x124c18885630042) (w 0x3dc033882b0f96 0x2c8438b8b9f0812 0x1a2c205831f063a 0xf6c02f87390012)) (q (w 0x27c01088370106 0x167437686748013 0xd2027c54b0bce 0x34c1a28765069e) (w 0x1bec32085c10dfe 0x25241d487670712 0x1d8c27f86f310b2 0x91201ac71f084e)))) (q (q (q (w 0x401a876703f6 0xd62b1875d0ee6 0xd601a80d50ee5 0x1d8c01a80250ec9) (w 0x16ec3ea4035884e 0x2b74000876700bf 0xd601a87710ee6 0x109c3b982f70001)) (q (w 0x1dcc2d287d48107 0x1ddc04fc0830ece 0xb201ac2b5006a 0x1dc437f81830186) (w 0xac1c482bb0a0a 0x1c7c016c1350eba 0x33c3b1802507b6 0xbdc3b980010ece))) (q (q (w 0x1d9404f8777084e 0x7ec1204035806a 0x1d544e6409f8602 0x29c2a5802b0ed6) (w 0x1d9c3b9852b01fe 0x109c3b180250106 0x21643e086da81ab 0x396012834f114a)) (q (w 0x262c38f807b0431 0x218c23c822b1006 0x10b43af80e50de6 0x1d741a78035073e) (w 0x12bc012854b026a 0xfa41f3802b0ed6 0x14ac07f80a701aa 0x1d9c21387630ee6))))))) (q (q (q (q (q (q (w 0x17c3b840358106 0x20c3b38773006a 0x43b940358eca 0x1da423582b48003) (w 0x98202fc771006a 0x4ba02dc05b00ba 0x17601585bb0eae 0xefc09783ef0831)) (q (w 0x2f52041c343059e 0xbec01a842700ba 0xd407f83430106 0x1dcc2dd802b05ee) (w 0xe7c016405d884e 0xb240678c191316 0xf9c1f482050546 0x90c3bb854b0c56))) (q (q (w 0xd3c3af876d07b6 0x4d43ae802b0ed6 0x1743b884830ee6 0x1d9401280350ed2) (w 0x2f2016c4270ec6 0x5ec0c0808383ea 0x84417083fb0de6 0x120c12984af1166)) (q (w 0x90c3bb40a7804a 0x1d7c3b6802d014e 0xac3b580350ed2 0x1d8c3b981350eba) (w 0x17c3b88765084e 0x1d9a016c71f00ba 0x109c17b802d0002 0xb6442865e8003)))) (q (q (q (w 0x1d4a01ac1870001 0x1d3c054405d8e8a 0x156c1ea88450136 0x402087cc80bf) (w 0x2a61b88000814f 0x285205ec0f30001 0x5ec38040d5820e 0x2072c45508a6)) (q (w 0xea411b40ff821e 0x43e226802b107a 0x4d63f480270ff5 0x2a220b7c0030001) (w 0x233c2c4418783ce 0x2b3400583b88333 0x44429941a3843a 0x446063842508d6))) (q (q (w 0x9840bb82310da1 0x83408887ed018e 0xc3f585290a8a 0x1fec0d18adb0f36) (w 0x2b343fa80011792 0x1ecc01587ef0e56 0x2fc29e41af8fe2 0x61c198805907b6)) (q (w 0x42c100839f04aa 0x2fe0658047079e 0x3ce07981950245 0x11c0798bfd017d) (w 0x61c24a840a817f 0x1a441748b2e81e7 0x63c4f48aeb1156 0xb4435a80f307ca))))) (q (q (q (q (w 0xc9c0c184310456 0x6bc0fc80bf0e12 0x1ec06384af0ac6 0x151410681110fda) (w 0x1e6c00187eb0a52 0x2f243fd81a315b6 0x1cac56687f50002 0x1fc43d9802b0fde)) (q (w 0x18f42fe8532817f 0x31c2a2820d017e 0x429480030fd6 0x1cac0d18adb0f36) (w 0x2fe07a80008007 0x72a079c1230001 0x3bc00040f581fa 0x43608680008223))) (q (q (w 0x2052059c0b30049 0x237400041238012 0x16fc2d3880a831f 0x47e08f80008347) (w 0x29720d7c90f0001 0xac3f741d183be 0x774085828c83bf 0x8c56541e78362)) (q (w 0xbe436a82470092 0x7540ee83370536 0x1bf439c824d0362 0x2c22100c0c10192) (w 0x7542d283690226 0x9340d880810e72 0x44e100872d0daa 0x9343b381e703a5)))) (q (q (q (w 0x144c11042018db2 0x91c2d480ef13be 0x7740e9810b0772 0x412681b103ce) (w 0x3be08980c70402 0x2a6077824d0151 0x12416e833f0145 0x1bf4063870a8147)) (q (w 0x30c064872c81df 0x8c56581dc8193 0x6940248bfd051a 0x754011c2f9039e) (w 0x6c439c83370daa 0x75404080228227 0x44c06388070db2 0x3040d880c901de))) (q (q (w 0x15c1a2801e8047 0x44e50e83b8803f 0x7740b4801f0f9a 0x28a00fc1b10492) (w 0x7545b240a38102 0xa3405187cd0772 0x7e01180c1003e 0xcdc36a83690001)) (q (w 0x1c52051c73903aa 0x77408389e7143a 0x1c342ac8bfd03e2 0xbfc13a80fb03d2) (w 0x754007870f0102 0x30c38b871b0056 0x2a40d8801f0146 0x444110400f8046)))))) (q (q (q (q (q (w 0xee435286f0803f 0x1a6416682d905a6 0x1a6416c85768047 0x8e01182d3059a) (w 0x2d9a051c3430659 0x21402840a98056 0x32606480ee80a3 0x92077c9470049)) (q (w 0x10cc01241698aaa 0x79e1c185a083a7 0x1ae2044c0890049 0x9c413541e988e6) (w 0x6e138801a8403 0x2e2102c0490d0d 0x7ec05640b98056 0x81e1f18c48815b))) (q (q (w 0x9204ec3f90139 0xe8c0e6420d88da 0x8462a589c2839b 0x40a030c0d100c1) (w 0x64c00040d1864e 0x64e0ca80008207 0x20cac1970001 0x67400040f181e2)) (q (w 0x6760cf8000832f 0x20cfc1a10001 0x624000418b8316 0x11e02380008313) (w 0x2020c0410001 0x3e4000410b8216 0x116022800081f3 0x208dc11b0001)))) (q (q (q (w 0x11c415040018242 0x40601281008243 0x1f320d0c04714a1 0x9ec23042199236) (w 0x1ac413f83b90982 0x88608589dc843b 0x8c606187d1085d 0x1b6211ac2bf0611)) (q (w 0x8d434a8133143a 0x86434483b90046 0x73a11ac7cd0daa 0x74c250806f03e2) (w 0x7540d88ac70d62 0xee401183a9046a 0xafc1848695018e 0x8e36a81130db2))) (q (q (w 0x1f3401182190d11 0x3641a440238da2 0x71206cc049033e 0x5603b8091002a) (w 0x47c0ee80f10465 0x44e015873081e3 0x7160ca818b0275 0x86637c86af055d)) (q (w 0xc607c82950061 0xe5207ac08501e9 0x6d4078423581fe 0x40c01a81050276) (w 0x3c607f8001023e 0x136a027c4af009d 0xc141be410583ee 0x3fc4ea411f86fe))))) (q (q (q (q (w 0x8fe05f8022836b 0x46a120c0bf0db1 0x1b9208dc1dd02d6 0x722003c00700e2) (w 0x3a421e416b8562 0xf8c27b40e9891e 0x360068022848b 0x32123c38308ed)) (q (w 0x79c12383f307de 0x53c0aa80f28493 0x75c10f801e82ab 0xbe01782c8803f) (w 0x320ebc3911319 0xa0c21d405980b2 0xc60228030843f 0x178a12ac0110401))) (q (q (w 0x884000426b832e 0x8860cb804704d6 0x1aa10ec0450439 0x136065804d0326) (w 0x93c02b818902e9 0x28aa035c4cd021a 0x157c0f7410d8756 0x6343df80b713ba)) (q (w 0x2c606680b100c6 0x3ca05bc1f71471 0x620bac04501f2 0x164034401993e2) (w 0x1660cf80cb0682 0x1942034c0bd01e5 0x179c27c40bd803a 0x18fc12e40f38c82)))) (q (q (q (w 0x6362fd860111ce 0x1ef40e48b350179 0x16438b40bd91ce 0x48a02cca7512de) (w 0x2192091c82108d6 0x1eaa0c9c52b01f2 0x6620f7c79d0752 0x23fc3944199895e)) (q (w 0x411380d4849f 0x35602381970442 0x97632287010431 0x122c33a81410dc5) (w 0x1c5c0cb8a3a8283 0x972138c31d064e 0x1a4c2a9848702be 0xb1c22f8b310d16))) (q (q (w 0x11ac257840b1132 0x124020806084bb 0x1032020c0cd0992 0x18fc34b8409013e) (w 0x17ec300860310b2 0x111c06b84a880c3 0xa5407c809f82ea 0x9d61ce800c81af)) (q (w 0x13aa13dc9770fb1 0x2cfc3ed427d808e 0x1fc401587dd027e 0x4fc59f870c84ff) (w 0xd9c140827d0e1e 0x170403d81c30a1e 0x179c32087f10056 0x252437388b50dda)))))))) (q (q (q (q (q (q (q (w 0x226c1fe817303f6 0x226c1fe817304fe 0x1f740998822827f 0xbac173885282e7) (w 0x2aa071c3b701c6 0x20fc22e86f51242 0x1f2c07140ab8fee 0x12bc3fb80251056)) (q (w 0x250c421427d884a 0xa7c02e82190a0e 0x2ac13e427f87c6 0x20f4104880704fe) (w 0x2440a87f7107e 0x2084091883d0cbe 0x1fdc41e811d0cbe 0x10fc2ee40ab8f52))) (q (q (w 0x1f2430188510a4a 0x1bec37982a3080a 0x273402e842515be 0x20ac3e588210246) (w 0x1f941d183e30a96 0x120c3fb883f0112 0x1a2c590896e84fb 0x241f1823501e2)) (q (w 0x1fdc41f80890fca 0x1f94004881504fa 0x20dc41f87f70112 0x143406f845484fb) (w 0x183c08c86e11202 0x58c25f40df8cae 0x5f410a86c50d82 0x152c06f8129024a)))) (q (q (q (w 0x4961d283ad095e 0x179c082814111b1 0x69a094c1190dda 0x40c09d87cd0136) (w 0x26e11c89dd04ce 0x26c01a81750f99 0x4ee41684fe8137 0x50606d839f0135)) (q (w 0xb5a0bec8070f52 0x214a0d3c29f07d2 0x66210ac2e705c6 0x1c5c194826b044e) (w 0x4a40ad89dd024a 0x184c0ac866100f6 0x152c3fb882b0f96 0x120c2358425042a))) (q (q (w 0x172094c83f095e 0x5662a5829f07d2 0x1bcc428849f0ca5 0xf9c1c8845d05c2) (w 0x120c21281590252 0x1ea43fb817d102a 0x201a094c83f0a96 0x3c20a0c27d0282)) (q (w 0x20840a0817d80ce 0x2ac3d4827d0252 0xeba055c739106e 0xbac10a41299746) (w 0xe3c1f181288283 0x192c3304129804a 0x18dc0618329058a 0x8ac0bd85f302ca))))) (q (q (q (q (w 0x1b1c0d58a130bd6 0xa8c32086530d56 0x1bec37986f50dee 0x15441c8845d00ba) (w 0xa4012812901c6 0x4a625784250282 0x17410c85071811 0x85614f83e90333)) (q (w 0x48c00488150252 0x20f408e865f1042 0x1ce43fb882b0f96 0x50406f4129907e) (w 0x48c257842508ba 0x1fdc41587cb1042 0x1b8443884830a96 0x201a06fc83f145e))) (q (q (w 0x37c07f81b30946 0x21c42e082110e2e 0x28bc37686e10c82 0x158c1cf80f7102a) (w 0x37e3fb883f03f6 0x1e9405e80e71531 0x72401781ad05b6 0x7ec02784d30386)) (q (w 0xb2430f834f00f6 0x19cc1598570809f 0x1ec03280ad0e2e 0x4cc40387f7069e) (w 0x96a032c7390fca 0x6ac01781211182 0x122c13b87a51622 0x187c02780650906)))) (q (q (q (w 0xd3c1d683a511ee 0x1f2c06f87e500f6 0x17142a5839f1056 0x20fc0fd82510ac6) (w 0x2ac09487390fee 0x21343f24065906e 0x24844f8881501ee 0x22cc37986f510b2)) (q (w 0x152c03284b507d2 0x2ac094856303f6 0x1963fb883f106e 0x188412284670385) (w 0x8b40b182d502a2 0x273447085090aa6 0x82440383e30f96 0x2ae3fb883d0f52))) (q (q (w 0x119c2ea80eb0391 0x179c490824509fa 0x2f61f186fb0dea 0x82440387cb0156) (w 0x2ae3fb883d0f52 0x23840e88b450459 0x18cc31783e3095e 0x9fc41587cb0c2e)) (q (w 0x20f43d48209100e 0x1a4c138813681bf 0x82440380df0df2 0x18cc055883d0f52) (w 0x1f2c32b86170592 0x2440a827f1056 0x1ea410488070cbe 0x161a055c7f7107a)))))) (q (q (q (q (q (w 0x28ea06fc3230d3a 0x86c02f831d0f7e 0x3143498717026e 0x117444b86f90182) (w 0xf8c41b84af0aa2 0x2ac0048209100e 0xf8c004881501be 0x1ce43d48209100e)) (q (w 0x12bc32f812300ca 0x1fdc41e811d1042 0x22c202fc83f106e 0x18e4284850d08ce) (w 0x30c0c185c1118a 0xf1c23d40ab895e 0x39e1ed83e3100e 0x13dc0b28467096d))) (q (q (w 0x179c49086c70652 0x1bec37a86f7017a 0x1c5c07388e1142a 0xb2433087a50156) (w 0x1f2c32b86130c3e 0x2440a80291056 0x1fdc41f84af0cbe 0x17d405a80a28157)) (q (w 0xf6c1f18807019e 0xc6c5de89ce816b 0x1e940f9802f016a 0x184c30f80ab0cc2) (w 0x12bc014882b0f96 0x197c0048815042a 0x6a2017c7f7107e 0x2d406f88070706)))) (q (q (q (w 0x1ce4091802f07aa 0x12bc32f8009102a 0x1fdc08e8821107e 0x17c41b883d00ca) (w 0x17ac1158c0e805f 0x211c1c1820e8157 0xf5424082810af6 0x7c40dc8aef17d2)) (q (w 0x194c15181ab0156 0x1094014805d1426 0x21443558009102a 0x1bec37986f50c82) (w 0x15441f3835508ba 0x12bc02f8251005e 0x197c46a88210246 0x20ac41e8025023a))) (q (q (w 0xa63fb883f106e 0x5f2017c94b0fc9 0x19fa02ec56301ee 0x2dc46c815b01fe) (w 0x21c43758429136a 0x199447d881510ae 0x262c1b184830916 0x1743f2807b069e)) (q (w 0x1fdc39c882b0f96 0xa42a5883700ca 0xa202fc821107e 0x1763d4882100ba) (w 0x1f9403d834f1315 0x1fdc02f848900ba 0x152c41b80650e72 0x1763d4883f0052))))) (q (q (q (q (w 0x8b43188605012d 0x13f442586bb03ca 0x1b8442b8871072e 0x1fdc1aa83e70a96) (w 0x212c35d8c2680bf 0x15aa04bc3e710e2 0x2ae41f854b00be 0x3dc40a805f1379)) (q (w 0x199202fc54b0ac6 0x1f9403d8363012e 0x2ac0fb81ff00be 0x1ce4415805d06aa) (w 0x20fc01480650fee 0x74100405d906e 0x23e43658aef117a 0x48c40a8483084a))) (q (q (w 0x158c415835d01ee 0xfa4017844d0a96 0x21c445a869f09fe 0x763fb86e10dce) (w 0x26c1e680d70f99 0x1f9404488071116 0x74424881501ee 0x1743d485630e72)) (q (w 0x20fc3fb80650052 0x2b543f2402f906e 0x2164424881501ee 0xd5422e86f3114a) (w 0x1fdc39c805d005e 0x20fc014856300ca 0xbc4123402f906e 0x6cc40380d303ce)))) (q (q (q (w 0x7202ec7f701fe 0x1f9402e882108ba 0x21c42e0871712ee 0x171437686e10c82) (w 0xbc12881fb1292 0x20fc03280290ac6 0x7641b87390fee 0x3c2014c51306f1)) (q (w 0x7407b8583043a 0x1fdc410811d0f52 0x25bc0cb8000805f 0x1a3420a871701fe) (w 0x1f940878169114a 0x47441b8739005e 0xbe3d487f71042 0xbc02ec14d100d))) (q (q (w 0x20f2017c7a9003a 0x922016c7a9005a 0x17e40385ad1116 0xc9c0628abf10b9) (w 0x16b406d824880cb 0x8043654097900e 0x23c2fd88510b72 0x153c08c409b8906)) (q (w 0x1a8425987970dd2 0x10942418a4910a6 0x16e42fd89b28157 0x2ac00d82010c86) (w 0xada05ec4830116 0x191c05e40d3874e 0xf8420083ff0762 0x48c1ae882b0f96))))))) (q (q (q (q (q (q (w 0x1fdc2b180f7102a 0xb41d583a3106e 0x1ce400e802f089a 0x36e561809a81af) (w 0xa1a06fc0410f99 0x191c04686cb0882 0x195c301885108ce 0x1a5c34682a30592)) (q (w 0x31459088eb1586 0x35c06f8717064e 0xd743d4882b0f96 0x3dc40a84830246) (w 0xe8c41b87f70ac6 0x11341cf802d0756 0x23639c801d005e 0x6c0b886a31491))) (q (q (w 0x2b0c24180db00e2 0x1ea4046805e81af 0xea402e405f803a 0x1ea4016805f0fca) (w 0x9543e6405f803a 0x1f2c04d84030156 0x22c1f083dd1056 0x54a046c8370fee)) (q (w 0x1f3419880430092 0x1bc417680c50e2e 0x20dc04682df0646 0xee40208716811b) (w 0x1f2c00d80ab064e 0x1134091835d1056 0x1fdc04583e107ba 0x6fc3dc4041906e)))) (q (q (q (w 0x120c086885b0d1a 0x124058409b8646 0x2c63e683310086 0x1bc404d80c50e2e) (w 0xd74046804105be 0x205425e844d0246 0x2aa020c8370012 0x314176809b0036)) (q (w 0xdcc0588717064e 0xd7441587cb0082 0xf741f0844d0246 0x2440a87f70116) (w 0xb402f87a9106e 0xbe39c801d005e 0x37c0cb82050f99 0x120c032871712de))) (q (q (w 0x20dc3fb8009102a 0x17c017802d0f52 0x1ea404b8739003a 0x88438b402d803a) (w 0x7411d8837082a 0xd8c452868d0f52 0xd3c02f873900f6 0x1743fb802d0fca)) (q (w 0x1bc2016c01d0f52 0x132c289851d01a6 0x93425e80b90b2a 0x12a017c3fd07b6) (w 0x1bc41dc80a50676 0xe9c25e82030196 0xe7c01780d10e2e 0xff412885cd003a))))) (q (q (q (q (w 0x1ce409987e503f6 0xb43fb811d107a 0x28ea017c821106e 0x1c5c320826102ee) (w 0x15bc18e83270dda 0x2054241802f10b6 0x7ec09987e50012 0x20dc410811d107a)) (q (w 0x1ce401680c70fee 0x18fc2f984b6805f 0x180447389010a1a 0x10604785fb0bf2) (w 0x1abc14989430289 0x9a41ea823d0772 0x104037807700e2 0x1fdc41587cb0c3e))) (q (q (w 0x205422688370246 0x1061ae88d50012 0x1041918abd0b0d 0xf744d784ad01c6) (w 0x48c41587cb07b6 0x20f42ab8815084a 0x2b0c226800906ba 0x1063fb8837018e)) (q (w 0x6ec205867915dd 0x194c345808f037a 0x215c320860310a2 0xe4404c867b0ce6) (w 0x2b0c21283b70726 0x179c00a404b818e 0xd5c34b82690c06 0x2acc204850f06aa)))) (q (q (q (w 0x56063804b02ae 0x4c27e862d0b9d 0x180c42b86c70126 0x1a5c34586910546) (w 0x12141918b9f11d6 0x20ac3e58041002a 0x48c1ae87f7018e 0x2440a844d106e)) (q (w 0x143400381668027 0x1b8437581630bce 0x2a74353895d0dda 0x16542cb8549095a) (w 0x20ac3e583db049a 0x22c24187f7018e 0x1e0fd81c101d6 0x1c56083ab01ad))) (q (q (w 0x7340fd882b0f96 0x173406387f70906 0x2440a80130ac6 0x94441b835d0246) (w 0x92003c44d07fa 0xbc00387e50266 0xb400e87390fee 0x12f405180ba800f)) (q (w 0x260038807003a 0x299c46d81ab0855 0x53c4ad40138c46 0x2d8c02b8053135e) (w 0x12413180630de2 0x28c3e687490086 0x934061809d0e2e 0x160c41b882b0026)))))) (q (q (q (q (q (w 0xfdc1cf81fb00f6 0x1fdc0128977019e 0x47c3284015900e 0x17ec3398091002e) (w 0x1ec12f80ad06ca 0x25dc1d283ad069e 0x3e43e64017804a 0x12040da82ad088e)) (q (w 0x1fdc4158815002e 0x13a408b8380802f 0x28ec15e8177053a 0x19cc36184ad0502) (w 0x2b44ad844b06ca 0x25bc026806b04be 0xd1428280170906 0x5400980c30e2e))) (q (q (w 0x160c41b882b0f96 0xe941d6834f00f6 0x25dc1fb839f03f6 0x7440387f7004a) (w 0x1f940168739000e 0x3343b740078012 0x4e0628bd68013 0x8c0858045035d)) (q (w 0x1c0ce82390012 0x5fc0f440098f52 0x17e42bc8871036e 0xf442c88138802b) (w 0x760638126802f 0x3fc1268a6508c5 0xb600384c107b6 0x1d440a382110c35)))) (q (q (q (w 0x2b4438863f020a 0x17e430088e70bc2 0x7ec048816b0bf6 0x1f3405380d8805f) (w 0x6540aa8a0a8083 0x20fa021c5a9179e 0x23541ea80b50272 0x1fdc41e80250cbe)) (q (w 0x7ec0c6404987b6 0xeb403d808f0097 0x3643e6404d92ee 0xf9c02680c30e2e) (w 0x1ec1f4802f0072 0xf6c06785f50fca 0x1fdc1f188070686 0x1ce400480070092))) (q (q (w 0x12a017c7cb1056 0x1f2c04780610756 0xf841ee80c71056 0x1fdc39c80490012) (w 0x10d4229404b800e 0x4b41538a9d06a2 0x9a40bc86bd03da 0x19b41308a970c3e)) (q (w 0x215c480863f0756 0x180403088e710b2 0x31c0fd85fb0bf2 0xeac1774053884a) (w 0x14c04940578592 0x1f2c02c802d1042 0xf7406384d71056 0xbc41f84bd07c2))))) (q (q (q (q (w 0x1f9401088150fee 0x1c02480090266 0x1ce4025807100ee 0xec2338056805b) (w 0x12c016805900af 0x1f9401084bd102a 0x31c1ee83e10266 0x1ce43fb882b0f96)) (q (w 0x24003804903f6 0x10a016c02f107e 0x20fc00383db00ce 0xb60168807005e) (w 0x24017c0c70285 0x10e01687f70e72 0x113c168806d0879 0x2e5c1bd81b90976))) (q (q (w 0x10241db835503ae 0x214442b88710d2e 0xc942fd85f90c06 0x9454080950642) (w 0x1260fc80c7084a 0x1c5c025c19f1475 0x135c5408049063a 0x1c0108815005a)) (q (w 0x1f2c4158043018e 0x20f408e88210cbe 0x12639c80090fee 0xe343e285d300b1) (w 0x9145cf8409076e 0x15e442b88710d2e 0x20ac3e585f90c06 0x13ca02ec0c7004a)))) (q (q (q (w 0x176c30a87a50976 0x12a01ec03d0baa 0x174047404b868e 0x31c1de80070092) (w 0x208402181f9005a 0x243fb883d023a 0x88c41f40438e72 0x9446a80070086)) (q (w 0x20f432f83d50fee 0x16d424e83328087 0xf5402188070686 0x10e003883d0cbe) (w 0x10c0fd802d005d 0xbe39c87f70012 0x7ec39c81430fed 0x10e004802d0086))) (q (q (w 0xbc40380410e2d 0x1ce402180c3000e 0x2645d0402f8012 0xa8c42b869708ce) (w 0x21542fc86030af2 0x190402d40418126 0xa741be88eb0cf6 0xe41bb82bd069a)) (q (w 0x10e14982788073 0xd6453a803900b1 0x1f2c020804306ee 0x31c037802d1056) (w 0x1ec3f283d511aa 0x1fdc08e8821005e 0x1c39c8009107e 0x16401d803c8073))))))))) (q (q (q (q (q (q (q (w 0x1f2c021837706b2 0x7cc02083d51056 0x20ac3e5803903f2 0x1c038806f005a) (w 0x1ec3f288d5018e 0x1fdc08e8821005e 0xe639c8009107e 0x6cc2ed86390461)) (q (w 0x208400a80ff0026 0x4e063882b0f96 0x56475832100ad 0x1f2c00982690082) (w 0x1c403b84d71056 0x152c43081fb050a 0x2406387f7107e 0x1f940108815005a))) (q (q (w 0x20f439c802f00f6 0x12c38b80070072 0xbc42fa4013800e 0x201c1a183c5019e) (w 0x1f9403780070026 0x4e39c802f00f6 0x1c46a83d5002d 0x1ce4017807b0fca)) (q (w 0x2a6c41040178026 0xa2c14e829f173a 0xbf419086f111d6 0x208407f8b4c8073) (w 0x24c42a8053053a 0x2b041cf803900ae 0x1bc26b882b0f96 0xa142c1807100ee)))) (q (q (q (w 0x20543fb80c7005a 0x5c41e81fb0042 0x1f9425e80590012 0x4c39c802f00f6) (w 0x5442a4009800e 0x2ffc0f04015850a 0x4c0048807078a 0xbc037807b0fca)) (q (w 0x2c32003c739000e 0x1fc33983ad074a 0x26012834f015a 0x246c3cc8adb0fcd) (w 0x246c5e487e68027 0x20a418b8314802f 0x15042898519136e 0xac3cc89190043))) (q (q (w 0x2ddc003402d9236 0xe00187f8805f 0x1c00180250025 0xe648d80068027) (w 0x40434583550961 0x5c09a83e30292 0xe6c3d787df1586 0xc01287e70056)) (q (w 0x1f6400980c7000e 0x1c00180250072 0x9426287e68027 0xe400980070006) (w 0x9448d87e28027 0xa6400380130006 0x169c0c74013800e 0xee054818e802f))))) (q (q (q (q (w 0x604096854f0031 0x98427b84fd02be 0x179c42c88570cda 0x1a5c346868b0c82) (w 0x1c0200cc1fb018e 0x4544f3822b0452 0x206201ec08b0c56 0x95c3f540418d92)) (q (w 0x1260b987fe8087 0x159c36880110db9 0x1a341f283df10b2 0xc9c20a81871156) (w 0x8e41108709018a 0x461d4854b095e 0x443fd85a70041 0x1ec01587ef0026))) (q (q (w 0x1e6c00380390fae 0x22401d40118fd6 0xee01587dd0f42 0x35411980690fb5) (w 0x1c1c0cb80470442 0x273437c86931642 0x1fa2025c54b07c6 0xec3cc804b005a)) (q (w 0x5c110871a805b 0xd2c04f40538472 0x8c14e829501f2 0x139a02bc04706fe) (w 0x87c3cb88d902c2 0x109423585b701d2 0x1c0c02b879f0906 0x78c05b80530f2a)))) (q (q (q (w 0x1a343758843082a 0x215c48086a10d8e 0x199433588a511f6 0xd3c04481690752) (w 0x158c003803b005a 0xb600880130072 0xd413281030b09 0x64c0ba851b0a46)) (q (w 0x11ac0924035831e 0xd43fe8483084a 0x20043db83e90db2 0x1ffc11c82210e16) (w 0x1ffc1a7813b0056 0xd436c403b8056 0xec4c584830ffa 0xd3c197854b0472))) (q (q (w 0x202c0d18020806b 0x1f643ce802b006a 0x4c0038011005a 0x21241a940118072) (w 0xc8c15188a510b2 0x1f40e382d70de6 0xf8c0d38b7b00ea 0xd3c2a584af06b6)) (q (w 0x5c39140218752 0x1ccc08980210e7a 0x1c9439580390e52 0x4439680070026) (w 0x1ebc3ef801c8023 0x5e00980390266 0xc43ed846b0179 0xec41ff86470046)))))) (q (q (q (q (q (w 0x7ec063815d07c2 0x1f7c3d7801700de 0x10c01585630092 0x1c00881330072) (w 0x1f6a010c0130746 0x160c17085c9081e 0x1fcc08c402d8ac6 0x5ec26e84e109c6)) (q (w 0x1bac357803304c2 0xc7c0b888550c7e 0x64076840b08ce 0xe8c1348021005a) (w 0x7ec063815d04a2 0x1ebc00b807100ee 0xac2b180490fbe 0x4409980390086))) (q (q (w 0x8a010c0070026 0x6c07087db0062 0x7ec0ae83dd07c2 0x843ef801700de) (w 0x1c01585630092 0x4cc01c80c70086 0x102200bc0130022 0x840a580170032)) (q (w 0x1c01585630092 0x1ebc3ef8043018e 0xe400980110266 0x3e414a8aae802f) (w 0x20043db86d90012 0x152c0d3804e8033 0x25dc1d283ad069e 0x2624180088037)))) (q (q (q (w 0x6c00480190ff9 0x1edc40087d9065e 0xac0218049002e 0x4401c8563000e) (w 0xe439440178026 0x1cb400887410033 0x3092010c013002e 0x1b9c37e8bdb0d3e)) (q (w 0x3845ee8abb0502 0xc4397848308d6 0xea42b18023008a 0x4c089802100de) (w 0x5c3968019000e 0x126411780118022 0xe40098563100a 0x1e6401780118022))) (q (q (w 0x2ddc39140178072 0x141455582c08043 0x4941cf8703008e 0x1e8c3ca81a71316) (w 0x1094241807b069e 0x152c364879f08d6 0x16943d6839d0146 0x1e8400980170a8e)) (q (w 0x144c5bb879b0056 0x1c1c485450a2e 0x4400380210022 0x30401b87ec802f) (w 0x1fec2d280dd1632 0x1fbc3f887b30026 0x1cac01c87d70056 0x440038389002e))))) (q (q (q (q (w 0x18ac0b682888043 0x4fc3f683ad074a 0x1f5c1c480210d92 0x1ecc3f887ef0e56) (w 0xff401c80070056 0x8600980170022 0x7ec364803d0fb5 0xb63ef802b0fba)) (q (w 0xe2401682430fd1 0x167c33982b2805b 0xe74241800d015a 0x144c28b880d007e) (w 0xac2a286c9019e 0x203c00d402f8712 0xf6c16b82e104e6 0x145c1ce80a30836))) (q (q (w 0x33c2a286c90a26 0xe240fd854b005e 0x25dc1cf807b069e 0x1f4c00480408037) (w 0xff403d85470b4a 0x2444e88328013 0x2bc1c4802d0036 0x4401c80070042)) (q (w 0x1e9a004c013002e 0x10e40e4401796ee 0x1bcc2ce80ad0f7a 0xe941d6850313c6) (w 0x109458881ab0bae 0x6e1a7854b03f6 0x6c59a889f149d 0xe74051841b07b6)))) (q (q (q (w 0x2cfc28985171026 0x209c3e383890a8a 0xe7c2a5802b103e 0x7ec067807b0bae) (w 0x1fd401c87e3002e 0x4400480070026 0x4c121883a8027 0x1cdc00880070012)) (q (w 0xa943cd40098012 0x1f5a008c0070012 0x287402140138072 0x1c00180090022) (w 0x1e62008c01306ba 0x2426b83091236 0xa940044013800e 0x2844264017800e))) (q (q (w 0x1eb442b8ac70a26 0x1e741b182250cca 0x94013800903de 0x5c008807b069e) (w 0x108a010c0070026 0xe241a18aa314fe 0x5c0038009019e 0xf2c3ce40178042)) (q (w 0x16ec2de87ad03de 0x9c03d80170b46 0x4400480070026 0x1c1c0cf8a8a8027) (w 0x9a44758015063a 0x50c011807700e2 0xf8c2a5828510c2 0x31c0fd87af0fbe))))))) (q (q (q (q (q (q (w 0xaac14782bc802b 0xce41798045001a 0xac03c824d0046 0x1f6400a87e9001b) (w 0x1f6c3f387dd0712 0x2b342a0840f0a5a 0x24008802b0a8e 0x19ea00ac013000e)) (q (w 0xa7c00d837b01e6 0x20043fe804d07d2 0xd7401580490f6e 0x4cc03d834f004e) (w 0x25dc1d28007081e 0x4400a80250026 0x5e0038009143a 0x2400dc00d1015))) (q (q (w 0x4400a80250266 0x287400b80070026 0x135200bc0070012 0x11c0cf819108de) (w 0x30401580c9068e 0x1c0048583143a 0x6a00bc013002e 0x940998017143a)) (q (w 0x1c0048011002a 0x246c18540158026 0x1c00480150b5e 0xac48d8048802f) (w 0x9841b5812a8037 0x19ec4a186410df2 0x1c413488eb0702 0xa142a5801d00ee)))) (q (q (q (w 0x8a40fd84a10756 0x1f7c3d783e303b6 0x4426b81330072 0x16bc2dd801b002e) (w 0x1c0098009002a 0x12e414f819a803b 0xd3c1d2804d07d2 0x200448d87d904f6)) (q (w 0x4c00d801d0f6e 0x1c00a85bb0b5e 0x4600b80110012 0x67c1a38a250db1) (w 0x4406080c70192 0x2400a85bb0026 0x4cc3264011800e 0x16ec008899b1016))) (q (q (w 0x1c00980150b46 0x64008c00909ae 0x22d414080b28027 0xa7406486e70342) (w 0xea4077820d1292 0xc2439181fb0e5a 0x94003800909ae 0x56008872b0026)) (q (w 0x5e0038009143a 0x2400b8b150e79 0x5e00380110e5e 0x4bc16580cf03b1) (w 0x542dd83430712 0x9c1ae802b0e7a 0x24008872b0026 0x4600b842d000e))))) (q (q (q (q (w 0x2400885a30019 0x8243cd4007800e 0x3608581dc8013 0x9d2004c0090ff1) (w 0xf1401f8029030a 0x4606783c90706 0x1442009c00701e9 0x7f4228822b0212)) (q (w 0x7ac5ab8073040e 0xf8c0e984a101de 0x1c1a780c70a96 0x5e0128002802b) (w 0x3ea00cc0070349 0x1c0e7401b800e 0x8600381ca803b 0x21a013c0070109))) (q (q (w 0x1c0ea4029800e 0xbe0038212805b 0x82a018c0070361 0x1c1364033800e) (w 0xde003828c806b 0x2a01cc0070535 0x1c154400b800e 0xf600382f88077)) (q (w 0xc1a01fc0070605 0x1c07e4041800e 0x116003830c8087 0xc4a024c007061d) (w 0x1c1af404d800e 0x14e0038054809f 0x14202ac0070261 0x1c0404051800e)))) (q (q (q (w 0x16600380be80af 0x442007c007001d 0x1c00f405b800e 0x176003823e803f) (w 0x8a003c0070481 0x77c3fb405780ae 0xc4024802280bf 0x1261d480148047)) (q (w 0xa400cc0590031 0x8cc1334029805e 0x170c0ce8043019a 0x4c021833d00b6) (w 0x297a009c5830ac6 0x7202dc9bf0682 0xb449781f100ae 0x1b42030c0310a96))) (q (q (w 0x42c60b400b8016 0x1fdc018800b006e 0xc401487cc8017 0x18e41e865f0053) (w 0xf42b18a0f12ad 0x8c0c58031005e 0xf60188027008a 0x5434582351041)) (q (w 0xf43f283a914fa 0x20ac41b87a9018e 0x1ce403185630b8e 0x5600583e30b06) (w 0x2b343f1403d9236 0x5400b803d0616 0xf8c007806080c7 0x18639187290752)))))) (q (q (q (q (q (w 0xcd40e28a0f12f5 0xc40f88033006e 0xcc028801c8067 0x1be4349840b063a) (w 0xb400583e31096 0xdc00e40338062 0x89c0ee80570216 0x11b4018802d0066)) (q (w 0xce0058061018e 0x67c1a3804700b5 0x11b406080c50e06 0x2c03080330f32) (w 0x1cda019c0230056 0x207c3d387e30092 0x18c01e8033104e 0x15400580150056))) (q (q (w 0xce0118814802b 0x135c2e5804d1079 0x943f28583002a 0x235c19a403d8016) (w 0x9c085801d03e2 0xcc2418031008a 0xf400a800b07c6 0x3c5a7401d805e)) (q (w 0xcc24187a90fca 0x2c1f1803d003a 0x85c2a3401d802a 0x11ac0cc402f8b92) (w 0x160c027802e807b 0xbe00a801d09ae 0x158c2e489550039 0x160c00a84d7005e)))) (q (q (q (w 0x42c0c48000805f 0xaf41cf8b1714d2 0x1c1c34580470812 0x96416a831d053a) (w 0x7c007825d007a 0x1e64185802d07c6 0x135c0158a010fbe 0x5c11b87db08d6)) (q (w 0xbc0058015003a 0xec00e40018046 0x135c00085630b92 0x14a000c583002a) (w 0x40098001009e 0x2b6c3f240139236 0x400580250616 0x2de408940178026))) (q (q (w 0x212437088710e72 0x8c2b1872f049e 0x2d3c5688726803b 0x170c01984830fca) (w 0x158c26b83e30b06 0x40098017003a 0x12a00fc00b002a 0x4c00b801d000a)) (q (w 0x1600580150002 0xd6c021806f0081 0x7c0168005046e 0x540008013002e) (w 0x15c01c40018016 0x60008807000e 0x1600080270021 0x15c01080590f99))))) (q (q (q (q (w 0x1f344eb8018800f 0x1c02b80370216 0x6c3e640078062 0x2874005c00717fa) (w 0x40b788370002 0xe00187f68023 0xf640fa81fd01c9 0x41c0ee822712ba)) (q (w 0x11ac21282531426 0x152c241805f095e 0x1fc43f680110006 0xe011800f0062) (w 0x9ba004c0010012 0x443f680090b7e 0xc3cd87f700be 0x1f92001c0230002))) (q (q (w 0x2600180250052 0x4f4379817b0105 0x2efc08a83d90f52 0x1c113823917fa) (w 0x1f2c415815908d6 0x1f9440a80110012 0xe0118003000a 0x19fc02c811b007d)) (q (w 0x208407f8a8d0f9a 0x4426b85830006 0x5bc00040038062 0x92c00640018006) (w 0x16401c40038062 0x400586b100ae 0xdc02e80348003 0x80030016)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h116 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2715603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4135,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1521 u14 14),Z2439,Z3437⟩,⟨(R u78 Z502 78),Z1712,Z2753,Z3743⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),(R Z2910 u116 116),Z3901⟩,⟨Z1197,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3210,(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4151 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u78 Z1545 78),Z2486,Z3563⟩,⟨(R u78 Z709 78),Z1783,Z2795,Z3780⟩,⟨(R (R Z1040 u92 92) u116 116),Z2020,(R u121 Z2942 121),(R Z3923 u76 76)⟩,⟨Z1227,Z2330,Z3294,Z4072⟩⟩,⟨⟨⟨Z179,Z4167,Z179,Z179⟩,(R u79 Z1589 79),(R Z2567 u58 58),Z3619⟩,⟨Z777,(R (R u100 Z1869 100) u116 116),Z2837,Z3826⟩,⟨(R u21 Z1078 21),Z2053,(R (R (R Z3100 u92 92) u116 116) u123 123),Z3983⟩,⟨(R (R Z1310 u28 28) u58 58),(R u78 Z2362 78),Z3310,Z4092⟩⟩,⟨⟨Z400,(R (R Z1632 u28 28) u64 64),(R (R Z2641 u116 116) u123 123),Z3690⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),Z2875,Z3873⟩,⟨(R u21 Z1133 21),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),(R Z4021 u20 20)⟩,⟨(R u21 Z1456 21),Z2387,Z3331,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4139,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1530,(R (R Z2458 u44 44) u64 64),Z3488⟩,⟨(R (R Z509 u73 73) u76 76),(R Z1735 u36 36),Z2767,Z3756⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1972 37),(R u57 Z2925 57),(R Z3908 u107 107)⟩,⟨Z1214,(R u100 Z2266 100),(R (R Z3233 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1557,(R u121 Z2516 121),Z3569⟩,⟨(R u78 Z721 78),(R u100 Z1797 100),Z2803,Z3786⟩,⟨(R u21 Z1050 21),(R Z2033 u36 36),(R u121 Z2973 121),(R Z3929 u76 76)⟩,⟨Z1235,Z2341,Z3298,(R Z4076 u60 60)⟩⟩,⟨⟨(R u78 Z284 78),(R u91 (R u79 Z1596 79) 91),(R Z2591 u116 116),Z3637⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),Z2841,Z3830⟩,⟨(R u21 Z1085 21),Z2057,Z3105,Z3995⟩,⟨(R (R Z1314 u28 28) u58 58),(R u78 Z2368 78),Z3314,Z4096⟩⟩,⟨⟨Z404,(R Z1654 u92 92),(R Z2646 u123 123),Z3710⟩,⟨Z901,(R u37 Z1911 37),(R Z2883 u64 64),Z3877⟩,⟨(R u85 Z1156 85),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),(R Z4026 u20 20)⟩,⟨(R u85 Z1481 85),Z2399,Z3341,Z4123⟩⟩⟩,⟨⟨⟨⟨Z35,Z4143,Z35,Z35⟩,Z1537,Z2467,Z3517⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u100 Z1752 100),Z2776,Z3761⟩,⟨(R u91 Z980 91),(R u101 Z1995 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3912⟩,⟨Z1218,(R u37 Z2281 37),(R Z3258 u123 123),Z4048⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,(R u91 Z1580 91),Z2551,Z3608⟩,⟨(R u79 (R u75 Z755 75) 79),(R u100 Z1849 100),Z2812,Z3795⟩,⟨(R u85 Z1062 85),(R u100 Z2044 100),(R u121 Z2977 121),(R Z3933 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2351 u14 14),Z3302,Z4082⟩⟩,⟨⟨(R u78 Z290 78),Z1606,Z2606,Z3651⟩,⟨(R u79 Z811 79),(R u101 Z1892 101),Z2855,Z3835⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),(R u57 Z3117 57),Z4005⟩,⟨(R Z1338 u92 92),Z2372,Z3318,Z4100⟩⟩,⟨⟨Z462,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3716⟩,⟨Z921,(R u101 Z1936 101),Z2894,Z3881⟩,⟨(R u85 Z1170 85),Z2165,Z3198,(R Z4030 u20 20)⟩,⟨Z1500,(R u79 Z2412 79),Z3401,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1541,Z2482,Z3524⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1758,Z2791,Z3769⟩,⟨(R Z1036 u92 92),(R u101 Z2000 101),(R u121 Z2934 121),Z3916⟩,⟨Z1222,(R u101 Z2304 101),(R Z3263 u123 123),Z4068⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R u91 (R u79 Z1585 79) 91),Z2560,Z3614⟩,⟨(R u79 (R u75 Z762 75) 79),(R (R u100 Z1865 100) u116 116),Z2823,Z3820⟩,⟨(R u85 Z1073 85),(R u100 Z2049 100),(R u121 Z2981 121),(R (R Z3937 u60 60) u76 76)⟩,⟨Z1293,(R Z2355 u14 14),Z3306,Z4086⟩⟩,⟨⟨(R u79 Z335 79),Z1620,(R Z2619 u59 59),Z3666⟩,⟨(R u78 Z818 78),(R u101 Z1898 101),Z2862,Z3866⟩,⟨(R u85 Z1112 85),(R u121 Z2096 121),(R u121 Z3137 121),Z4015⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2376,Z3323,Z4115⟩⟩,⟨⟨Z474,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3722⟩,⟨Z925,(R u101 Z1941 101),Z2905,Z3885⟩,⟨Z1190,Z2169,Z3206,Z4035⟩,⟨Z1511,(R u79 Z2424 79),Z3432,(R Z4131 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4136,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1524 u14 14),Z2444,Z3439⟩,⟨(R u78 Z503 78),Z1729,Z2764,Z3746⟩,⟨(R Z932 u81 81),(R u37 Z1961 37),(R Z2911 u116 116),Z3903⟩,⟨Z1202,(R u100 Z2260 100),Z3211,Z4041⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u78 Z1546 78),Z2487,Z3564⟩,⟨(R u78 Z718 78),Z1785,Z2796,Z3782⟩,⟨(R (R Z1041 u92 92) u116 116),Z2025,(R u121 Z2943 121),(R Z3925 u76 76)⟩,⟨Z1228,Z2332,Z3295,Z4073⟩⟩,⟨⟨(R u100 Z180 100),(R u91 (R u79 Z1591 79) 91),(R Z2588 u116 116),Z3620⟩,⟨Z794,(R (R u100 Z1870 100) u116 116),Z2838,Z3827⟩,⟨(R u21 Z1080 21),(R u100 Z2054 100),(R (R Z3101 u92 92) u123 123),Z3987⟩,⟨(R (R Z1311 u28 28) u58 58),(R u78 Z2365 78),Z3311,Z4093⟩⟩,⟨⟨Z401,Z1641,(R (R Z2642 u116 116) u123 123),Z3694⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),Z2878,Z3874⟩,⟨(R u21 Z1140 21),(R (R Z2140 u44 44) u58 58),Z3158,(R Z4023 u20 20)⟩,⟨(R u21 Z1458 21),Z2388,Z3333,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4140,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u78 Z1532 78),(R (R Z2460 u44 44) u64 64),Z3489⟩,⟨(R (R Z586 u11 11) u28 28),(R u100 Z1749 100),Z2768,Z3758⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R u57 Z2926 57),Z3909⟩,⟨Z1215,(R (R Z2272 u76 76) u107 107),(R (R Z3234 u59 59) u64 64),Z4045⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4156 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1562,(R Z2537 u81 81),Z3570⟩,⟨(R u78 Z722 78),(R (R Z1817 u67 67) u107 107),Z2804,Z3787⟩,⟨(R u21 Z1052 21),(R Z2034 u36 36),(R u121 Z2974 121),(R (R Z3930 u76 76) u107 107)⟩,⟨(R u57 Z1242 57),Z2343,Z3299,Z4077⟩⟩,⟨⟨Z286,(R u91 Z1597 91),(R Z2593 u116 116),Z3642⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1889 101),Z2849,Z3831⟩,⟨(R u85 Z1103 85),Z2061,(R u57 Z3106 57),(R Z3997 u107 107)⟩,⟨(R Z1335 u92 92),Z2369,Z3315,(R Z4097 u60 60)⟩⟩,⟨⟨Z405,(R Z1655 u92 92),Z2648,Z3712⟩,⟨Z903,(R u37 Z1913 37),(R Z2884 u64 64),Z3878⟩,⟨(R u85 Z1157 85),Z2147,(R (R Z3181 u58 58) u64 64),(R Z4027 u20 20)⟩,⟨(R u85 Z1482 85),(R Z2404 u15 15),Z3351,(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4144,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u78 Z1538 78),Z2469,Z3519⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R u100 Z1753 100),Z2777,Z3762⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z1996 101),(R u121 Z2931 121),Z3913⟩,⟨Z1219,(R u37 Z2284 37),(R Z3259 u123 123),Z4049⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u79 Z1582 79),Z2553,Z3610⟩,⟨(R u79 (R u75 Z756 75) 79),(R u100 Z1853 100),Z2813,Z3816⟩,⟨(R u85 Z1064 85),Z2045,(R u121 Z2978 121),(R Z3934 u76 76)⟩,⟨(R u121 Z1268 121),(R Z2352 u14 14),Z3303,(R Z4083 u107 107)⟩⟩,⟨⟨(R u78 Z291 78),Z1608,(R Z2615 u59 59),Z3661⟩,⟨(R u79 Z812 79),(R u101 Z1894 101),Z2856,Z3840⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),(R u57 Z3118 57),Z4009⟩,⟨Z1339,(R u78 Z2373 78),Z3319,Z4101⟩⟩,⟨⟨Z463,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3718⟩,⟨Z922,(R u101 Z1937 101),Z2895,Z3882⟩,⟨(R u85 Z1171 85),Z2166,Z3199,(R (R Z4031 u20 20) u60 60)⟩,⟨Z1501,Z2416,Z3403,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u78 Z1542 78),Z2483,Z3525⟩,⟨(R u79 (R u78 Z647 78) 79),Z1763,Z2792,Z3775⟩,⟨(R (R Z1037 u92 92) u116 116),Z2009,(R u121 Z2939 121),Z3917⟩,⟨Z1223,(R u101 Z2313 101),Z3291,(R Z4069 u107 107)⟩⟩,⟨⟨⟨Z146,Z4164,Z146,Z146⟩,(R u91 Z1586 91),(R Z2562 u58 58),Z3615⟩,⟨(R u79 Z766 79),(R u100 Z1866 100),Z2824,Z3823⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u100 Z2050 100),(R u121 Z2982 121),(R Z3938 u76 76)⟩,⟨Z1294,Z2356,Z3307,Z4087⟩⟩,⟨⟨Z371,(R (R Z1628 u28 28) u64 64),(R Z2620 u59 59),Z3668⟩,⟨(R u78 Z819 78),(R u101 Z1901 101),Z2865,Z3868⟩,⟨Z1129,(R (R Z2112 u73 73) u107 107),(R u121 Z3138 121),(R Z4017 u20 20)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2382,Z3325,Z4116⟩⟩,⟨⟨Z475,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3724⟩,⟨Z926,Z1957,(R Z2906 u116 116),Z3886⟩,⟨Z1191,(R (R Z2191 u44 44) u59 59),Z3207,Z4036⟩,⟨Z1513,(R u79 Z2428 79),Z3433,(R Z4132 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4137,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1527,Z2450,Z3443⟩,⟨(R u78 Z504 78),Z1732,Z2765,Z3747⟩,⟨(R Z934 u81 81),(R u37 Z1969 37),(R u57 Z2923 57),Z3905⟩,⟨(R Z1205 u20 20),Z2261,Z3225,Z4042⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1548,(R u57 Z2490 57),Z3566⟩,⟨(R u78 Z719 78),(R Z1787 u36 36),Z2797,Z3783⟩,⟨(R u21 Z1044 21),Z2026,(R u121 Z2944 121),(R Z3926 u76 76)⟩,⟨Z1231,Z2335,Z3296,Z4074⟩⟩,⟨⟨(R u100 Z183 100),(R u91 Z1592 91),(R Z2589 u116 116),Z3632⟩,⟨Z795,(R u37 Z1875 37),Z2839,Z3828⟩,⟨(R u21 Z1081 21),(R u100 Z2055 100),(R (R (R Z3102 u92 92) u116 116) u123 123),Z3989⟩,⟨(R (R Z1312 u28 28) u58 58),Z2366,Z3312,Z4094⟩⟩,⟨⟨Z402,Z1647,(R (R Z2644 u116 116) u123 123),Z3707⟩,⟨Z883,(R u37 Z1908 37),(R Z2880 u64 64),Z3875⟩,⟨(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),Z3166,(R (R Z4024 u20 20) u107 107)⟩,⟨(R u21 Z1461 21),Z2390,Z3337,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1533,(R (R Z2461 u44 44) u64 64),Z3496⟩,⟨(R (R Z587 u11 11) u44 44),(R u100 Z1750 100),Z2770,Z3759⟩,⟨Z969,(R u101 Z1986 101),(R u57 Z2927 57),Z3910⟩,⟨Z1216,Z2276,(R (R Z3236 u59 59) u64 64),Z4046⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4157 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1574 u15 15) u27 27),Z2541,Z3598⟩,⟨(R u78 Z723 78),(R u100 Z1846 100),Z2806,Z3789⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2042 100),(R u121 Z2975 121),(R Z3931 u76 76)⟩,⟨(R u57 Z1245 57),Z2346,Z3300,Z4078⟩⟩,⟨⟨(R u78 Z287 78),(R u91 (R u79 Z1598 79) 91),Z2594,Z3645⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1890 101),Z2850,Z3832⟩,⟨(R u85 Z1104 85),Z2064,(R u57 Z3111 57),Z3999⟩,⟨(R Z1336 u92 92),(R u78 Z2370 78),Z3316,(R Z4098 u60 60)⟩⟩,⟨⟨(R Z429 u11 11),(R Z1657 u92 92),(R (R (R Z2671 u20 20) u36 36) u60 60),Z3713⟩,⟨(R Z906 u20 20),(R u101 Z1932 101),(R Z2885 u64 64),Z3879⟩,⟨(R u85 Z1159 85),Z2156,(R Z3183 u58 58),(R Z4028 u20 20)⟩,⟨(R u85 Z1488 85),(R Z2406 u15 15),Z3352,(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4145 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1539,Z2473,Z3521⟩,⟨(R (R Z591 u28 28) u44 44),(R u100 Z1754 100),Z2778,Z3763⟩,⟨Z1016,(R u101 Z1997 101),(R u121 Z2932 121),Z3914⟩,⟨Z1220,(R u37 Z2287 37),(R Z3260 u123 123),Z4065⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4161,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1583,Z2554,Z3612⟩,⟨(R u79 (R u75 Z757 75) 79),(R u100 Z1855 100),Z2814,Z3817⟩,⟨(R u85 Z1066 85),Z2046,(R u121 Z2979 121),(R Z3935 u76 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2353 u14 14),Z3304,(R Z4084 u107 107)⟩⟩,⟨⟨(R Z296 u69 69),Z1609,(R Z2616 u59 59),Z3663⟩,⟨(R u79 Z813 79),(R u101 Z1895 101),Z2858,Z3854⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z3129,(R Z4011 u60 60)⟩,⟨(R Z1340 u92 92),(R u78 Z2374 78),Z3321,Z4102⟩⟩,⟨⟨Z469,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3719⟩,⟨Z923,(R u101 Z1939 101),Z2899,Z3883⟩,⟨Z1180,Z2167,Z3204,(R Z4032 u20 20)⟩,⟨Z1504,(R u79 Z2417 79),Z3410,(R Z4129 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u78 Z1543 78),Z2484,Z3546⟩,⟨(R u79 (R u78 Z648 78) 79),Z1765,Z2793,Z3776⟩,⟨(R Z1038 u116 116),Z2011,(R u121 Z2940 121),(R Z3920 u76 76)⟩,⟨Z1225,Z2325,Z3292,Z4070⟩⟩,⟨⟨⟨Z152,(R Z4165 u60 60),Z152,Z152⟩,(R u79 Z1587 79),(R Z2563 u58 58),Z3616⟩,⟨(R u79 (R u75 Z768 75) 79),(R (R u100 Z1867 100) u116 116),Z2829,Z3824⟩,⟨Z1076,Z2051,Z3090,(R Z3939 u76 76)⟩,⟨Z1296,Z2358,Z3308,Z4088⟩⟩,⟨⟨Z372,(R (R Z1629 u28 28) u64 64),Z2636,Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z2869,Z3871⟩,⟨(R u21 Z1130 21),Z2117,(R u121 Z3143 121),(R Z4019 u20 20)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2383,Z3327,Z4117⟩⟩,⟨⟨Z479,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3733⟩,⟨Z928,Z1958,(R Z2907 u116 116),(R Z3895 u76 76)⟩,⟨Z1192,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3208,Z4037⟩,⟨Z1515,Z2435,Z3434,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4138 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u78 Z1529 78),(R (R Z2456 u44 44) u64 64),Z3449⟩,⟨Z505,(R Z1734 u36 36),Z2766,Z3752⟩,⟨Z936,(R u37 Z1970 37),(R u57 Z2924 57),Z3907⟩,⟨Z1213,(R u100 Z2263 100),(R (R Z3232 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4154,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1553,Z2511,Z3568⟩,⟨(R u78 Z720 78),(R Z1788 u36 36),Z2802,Z3784⟩,⟨(R u21 Z1046 21),Z2031,(R (R u121 Z2945 121) u123 123),(R Z3927 u76 76)⟩,⟨Z1232,Z2340,Z3297,Z4075⟩⟩,⟨⟨(R u100 Z186 100),(R u79 Z1595 79),(R Z2590 u116 116),Z3635⟩,⟨Z796,(R u37 Z1879 37),Z2840,Z3829⟩,⟨(R u21 Z1083 21),(R u100 Z2056 100),(R (R (R Z3103 u92 92) u116 116) u123 123),Z3990⟩,⟨(R Z1313 u58 58),Z2367,Z3313,Z4095⟩⟩,⟨⟨Z403,(R Z1653 u92 92),(R (R Z2645 u116 116) u123 123),Z3708⟩,⟨Z900,(R u37 Z1910 37),(R Z2881 u64 64),Z3876⟩,⟨(R u21 Z1144 21),(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64),(R Z4025 u20 20)⟩,⟨(R u85 Z1475 85),Z2394,Z3339,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4142,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,(R u78 Z1536 78),Z2464,Z3501⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R u100 Z1751 100),Z2771,Z3760⟩,⟨(R u91 Z971 91),(R u101 Z1987 101),(R u57 Z2928 57),Z3911⟩,⟨Z1217,(R u37 Z2278 37),Z3246,(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4158,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1579 u15 15) u27 27),Z2548,Z3602⟩,⟨(R u79 (R u75 Z751 75) 79),(R u100 Z1848 100),Z2811,Z3791⟩,⟨(R u85 Z1060 85),(R u100 Z2043 100),(R u121 Z2976 121),(R Z3932 u76 76)⟩,⟨(R Z1256 u27 27),Z2350,Z3301,Z4081⟩⟩,⟨⟨(R u78 Z288 78),(R u79 Z1599 79),Z2600,Z3649⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1891 101),Z2851,Z3833⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),(R u57 Z3112 57),Z4001⟩,⟨(R Z1337 u92 92),(R u78 Z2371 78),Z3317,Z4099⟩⟩,⟨⟨Z459,(R Z1658 u92 92),Z2700,Z3715⟩,⟨Z920,(R u101 Z1934 101),Z2887,Z3880⟩,⟨(R u85 Z1168 85),Z2164,(R (R Z3184 u58 58) u64 64),(R Z4029 u20 20)⟩,⟨Z1496,Z2411,Z3359,(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u78 Z1540 78),Z2475,Z3522⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1756,Z2790,Z3764⟩,⟨Z1018,(R u101 Z1998 101),(R u121 Z2933 121),(R Z3915 u60 60)⟩,⟨Z1221,Z2299,(R Z3262 u123 123),Z4066⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4162 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1584 91),Z2557,Z3613⟩,⟨(R u79 (R u75 Z761 75) 79),(R u100 Z1859 100),Z2815,Z3818⟩,⟨(R u85 Z1068 85),(R u100 Z2048 100),(R u121 Z2980 121),(R Z3936 u76 76)⟩,⟨Z1288,(R Z2354 u14 14),Z3305,Z4085⟩⟩,⟨⟨(R u79 Z334 79),Z1614,(R Z2618 u59 59),Z3665⟩,⟨(R u78 Z817 78),(R u101 Z1896 101),Z2859,Z3861⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R u121 Z3132 121),Z4013⟩,⟨(R u91 (R u75 Z1379 75) 91),(R u78 Z2375 78),Z3322,(R Z4114 u107 107)⟩⟩,⟨⟨Z473,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3721⟩,⟨Z924,(R u101 Z1940 101),Z2900,Z3884⟩,⟨Z1182,Z2168,Z3205,(R Z4033 u20 20)⟩,⟨Z1507,(R u79 Z2418 79),Z3417,(R (R Z4130 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4150,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1544,Z2485,Z3557⟩,⟨(R u78 Z703 78),Z1782,Z2794,Z3778⟩,⟨(R (R Z1039 u92 92) u116 116),Z2019,(R u121 Z2941 121),(R (R Z3922 u20 20) u76 76)⟩,⟨Z1226,Z2329,Z3293,Z4071⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4166 u60 60),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1588,(R Z2565 u58 58),Z3618⟩,⟨(R u79 Z774 79),(R (R u100 Z1868 100) u116 116),Z2830,Z3825⟩,⟨(R u21 Z1077 21),Z2052,(R (R Z3099 u116 116) u123 123),(R Z3981 u20 20)⟩,⟨Z1305,(R u78 Z2359 78),Z3309,Z4090⟩⟩,⟨⟨Z391,(R (R Z1631 u28 28) u64 64),Z2639,Z3689⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z2871,Z3872⟩,⟨(R u21 Z1131 21),Z2135,(R u121 Z3144 121),(R Z4020 u20 20)⟩,⟨(R u21 Z1449 21),Z2385,Z3328,Z4118⟩⟩,⟨⟨(R Z484 u14 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3742⟩,⟨Z929,(R u37 Z1959 37),(R Z2908 u116 116),(R Z3900 u20 20)⟩,⟨Z1196,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3209,Z4039⟩,⟨Z1518,Z2437,Z3436,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
