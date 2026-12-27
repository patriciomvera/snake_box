import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 13826056326) (lf 3252619) (lf 141838207991812)) (node (lf 86321931657349) (lf 1540278906820018198) (lf 3473751) (lf 86321931657349)) (node (lf 1351717) (lf 13134568226422340206628) (lf 123155503644696) (lf 1351717)) (node (lf 846776247694688404) (lf 2056371) (lf 139654083887216) (lf 846776247694688404))) (node (node (lf 4764917767) (lf 6241755205) (lf 3326231) (lf 4764917767)) (node (lf 10330320810210796666888) (lf 8255152219) (lf 3457381) (lf 10330320810210796666888)) (node (lf 163831125229612) (lf 16712016101) (lf 138548935098396) (lf 163831125229612)) (node (lf 12819325083) (lf 17249018089) (lf 12819325083) (lf 12819325083))) (node (node (lf 9887797121270329483268) (lf 13893165199) (lf 3391797) (lf 9887797121270329483268)) (node (lf 52228882915351) (lf 68725718556701) (lf 3449251) (lf 52228882915351)) (node (lf 15906349229) (lf 69826572574799) (lf 139650057355316) (lf 15906349229)) (node (lf 103915996946589) (lf 141304224653501) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 1220629) (lf 1728595) (lf 3195211) (lf 1220629)) (node (lf 2214830105) (lf 69825364418591) (lf 3539327) (lf 2214830105)) (node (lf 7583703057) (lf 132507192107241) (lf 1835104) (lf 7583703057)) (node (lf 1144019321196232862) (lf 141304359002361) (lf 1144019321196232862) (lf 1144019321196232862)))) (node (node (node (lf 1089541) (lf 1477224662940811272) (lf 3350935) (lf 1089541)) (node (lf 117108257235077) (lf 16711868629) (lf 3277149) (lf 117108257235077)) (node (lf 12148056197) (lf 130307497435301) (lf 136349643374616) (lf 12148056197)) (node (lf 1098981675319459988) (lf 1126034062429536434) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 13356032135) (lf 14027432133) (lf 3293467) (lf 13356032135)) (node (lf 10404369013426366930962) (lf 53332555817045) (lf 3244399) (lf 10404369013426366930962)) (node (lf 12483674284) (lf 68727060930661) (lf 117658348077086) (lf 12483674284)) (node (lf 4094124085) (lf 8389615675) (lf 4094124085) (lf 4094124085))) (node (node (lf 113810124972175) (lf 6510223439) (lf 3375425) (lf 113810124972175)) (node (lf 855771900802187406) (lf 139103053766869) (lf 3219847) (lf 855771900802187406)) (node (lf 7449468943) (lf 132507191861423) (lf 1736788) (lf 7449468943)) (node (lf 851282596235411612) (lf 9445872513900345000124) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 46731190542357) (lf 14295916691) (lf 3342667) (lf 46731190542357)) (node (lf 6509830173) (lf 140202699514015) (lf 98965710602256) (lf 6509830173)) (node (lf 11879686289) (lf 9445818464106941382832) (lf 139653010145376) (lf 11879686289)) (node (lf 1613893) (lf 141304358969569) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630683653) (lf 745549) (lf 3383707) (lf 4630683653)) (node (lf 117110136283269) (lf 16711868569) (lf 3408225) (lf 117110136283269)) (node (lf 1433767) (lf 9003074085041038983332) (lf 98966515908636) (lf 1433767)) (node (lf 1556646) (lf 16712114357) (lf 1556646) (lf 1556646))) (node (node (lf 1677795333) (lf 6376005711) (lf 3522847) (lf 1677795333)) (node (lf 981886983818403986) (lf 51133398294557) (lf 3408241) (lf 981886983818403986)) (node (lf 7315267629) (lf 13429788191944442740780) (lf 131951999451166) (lf 7315267629)) (node (lf 8389107765) (lf 16980598971) (lf 8389107765) (lf 8389107765))) (node (node (lf 7674638256168252850316) (lf 6510223437) (lf 3522881) (lf 7674638256168252850316)) (node (lf 1318945) (lf 53332690034775) (lf 3441021) (lf 1318945)) (node (lf 11745419407) (lf 62129856946257) (lf 139652204838996) (lf 11745419407)) (node (lf 8523341871) (lf 1720444884832075838) (lf 8523341871) (lf 8523341871))) (node (node (lf 46732801187861) (lf 1531274456545771588) (lf 3391829) (lf 46732801187861)) (node (lf 88521357631641) (lf 1585320401457348688) (lf 1179664) (lf 88521357631641)) (node (lf 1482931) (lf 1007667) (lf 138553766936676) (lf 1482931)) (node (lf 6778560517) (lf 141304224686305) (lf 6778560517) (lf 6778560517)))) (node (node (node (lf 13221666949) (lf 1794255) (lf 3211543) (lf 13221666949)) (node (lf 47830836371463) (lf 16711950489) (lf 3539297) (lf 47830836371463)) (node (lf 127555161342116) (lf 8121098345) (lf 125354795368476) (lf 127555161342116)) (node (lf 991257) (lf 16443547829) (lf 991257) (lf 991257))) (node (node (lf 10268778629) (lf 7449731087) (lf 3309867) (lf 10268778629)) (node (lf 85837127663781805736230924) (lf 68725987057741) (lf 3252619) (lf 85837127663781805736230924)) (node (lf 15906250925) (lf 139104127590573) (lf 123157382692916) (lf 15906250925)) (node (lf 68723570810909) (lf 1711436586065690716) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1812111379) (lf 7583965201) (lf 3424585) (lf 1812111379)) (node (lf 2214846489) (lf 69825498701903) (lf 3383707) (lf 2214846489)) (node (lf 16040452239) (lf 13577312605488510992464) (lf 131955757547606) (lf 16040452239)) (node (lf 17114325179) (lf 1153061709118554302) (lf 17114325179) (lf 17114325179))) (node (node (lf 99516071190675) (lf 9003002017000365523092) (lf 3539285) (lf 99516071190675)) (node (lf 123705863954585) (lf 1585320401323032608) (lf 86871619387416) (lf 123705863954585)) (node (lf 1466515) (lf 2007267) (lf 2064508) (lf 1466515)) (node (lf 125358017388676) (lf 3162371) (lf 125358017388676) (lf 125358017388676))))) (node (node (node (node (lf 1106053) (lf 5436399685) (lf 3293443) (lf 1106053)) (node (lf 99516339658901) (lf 1540282755446259734) (lf 3490135) (lf 99516339658901)) (node (lf 55528894341157) (lf 13134550210374361710628) (lf 125354526933016) (lf 55528894341157)) (node (lf 1098981675319574692) (lf 1859795) (lf 139654620758136) (lf 1098981675319574692))) (node (node (lf 11208302727) (lf 7315497029) (lf 3408153) (lf 11208302727)) (node (lf 10268876937) (lf 6376087579) (lf 3260777) (lf 10268876937)) (node (lf 1433773) (lf 16712081641) (lf 139648446742556) (lf 1433773)) (node (lf 16845889723) (lf 140754200461544) (lf 16845889723) (lf 16845889723))) (node (node (lf 95118293082253) (lf 16040845519) (lf 3506485) (lf 95118293082253)) (node (lf 86441664369572614550798358) (lf 105181121531399715726917660) (lf 3473785) (lf 86441664369572614550798358)) (node (lf 3288719375) (lf 69826572574767) (lf 117661971955796) (lf 3288719375)) (node (lf 139100905971885) (lf 139104127525053) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 29139004465171) (lf 5839167571) (lf 3244363) (lf 29139004465171)) (node (lf 53328528777241) (lf 105785658223678075989245982) (lf 83572547584016) (lf 53328528777241)) (node (lf 11216124826914795126800) (lf 141303419347177) (lf 131956428636256) (lf 11216124826914795126800)) (node (lf 516157) (lf 141304359002353) (lf 516157) (lf 516157)))) (node (node (node (lf 872488965) (lf 1477237857080344584) (lf 3416479) (lf 872488965)) (node (lf 117110136316053) (lf 14430150809) (lf 3211615) (lf 117110136316053)) (node (lf 15369412773) (lf 9003074085041039229092) (lf 138548666662936) (lf 15369412773)) (node (lf 12752142502) (lf 16980582645) (lf 12752142502) (lf 12752142502))) (node (node (lf 891803995215036551) (lf 15906480325) (lf 3326235) (lf 891803995215036551)) (node (lf 87421711769747) (lf 68725987057755) (lf 3260783) (lf 87421711769747)) (node (lf 1417261) (lf 62129722662989) (lf 123155906297886) (lf 1417261)) (node (lf 8389107771) (lf 8523833435) (lf 8389107771) (lf 8389107771))) (node (node (lf 113810124955783) (lf 7583965263) (lf 3408193) (lf 113810124955783)) (node (lf 999887088878043278) (lf 139103322218701) (lf 3375485) (lf 999887088878043278)) (node (lf 11879702695) (lf 131957436039342) (lf 131955623329876) (lf 11879702695)) (node (lf 1135011022429847708) (lf 9335178535360133824700) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 46732801155093) (lf 14430134419) (lf 3391821) (lf 46732801155093)) (node (lf 2214797329) (lf 9371954918371161194702) (lf 116557896908816) (lf 2214797329)) (node (lf 16174686381) (lf 9445818463007429755056) (lf 1867876) (lf 16174686381)) (node (lf 5704884293) (lf 141304358904033) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 10000343173) (lf 181425459019852) (lf 3178765) (lf 10000343173)) (node (lf 7822122132367603810436) (lf 16711950549) (lf 3440993) (lf 7822122132367603810436)) (node (lf 11745419399) (lf 1908841) (lf 116558702215196) (lf 11745419399)) (node (lf 12752142502) (lf 16980549861) (lf 12752142502) (lf 12752142502))) (node (node (lf 1677860873) (lf 7449747535) (lf 3195179) (lf 1677860873)) (node (lf 1286173) (lf 53332555767885) (lf 3457393) (lf 1286173)) (node (lf 7315234829) (lf 139104396091621) (lf 136350046027806) (lf 7315234829)) (node (lf 8389107757) (lf 17114816699) (lf 8389107757) (lf 8389107757))) (node (node (lf 7674638256168252850312) (lf 62128917192781) (lf 3547567) (lf 7674638256168252850312)) (node (lf 18144022470673) (lf 69825498701915) (lf 3506557) (lf 18144022470673)) (node (lf 16040452263) (lf 62129856913457) (lf 123159664394326) (lf 16040452263)) (node (lf 8523341855) (lf 1720444884831944766) (lf 8523341855) (lf 8523341855))) (node (node (lf 46732801122309) (lf 1531274456545771540) (lf 3424597) (lf 46732801122309)) (node (lf 88521357631633) (lf 1585320401457348640) (lf 131951059927056) (lf 88521357631633)) (node (lf 12550840499) (lf 811091) (lf 139653278580836) (lf 12550840499)) (node (lf 55531042086981) (lf 141303956250849) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 13221798021) (lf 14631420108) (lf 3227927) (lf 13221798021)) (node (lf 10256524826167014998022) (lf 136354475983060) (lf 3309923) (lf 10256524826167014998022)) (node (lf 127554490237064) (lf 1621361844068098148) (lf 1277980) (lf 127554490237064)) (node (lf 171531867422744) (lf 16443416757) (lf 171531867422744) (lf 171531867422744))) (node (node (lf 10268844169) (lf 100949364644900102929432590) (lf 3326251) (lf 10268844169)) (node (lf 8117288054694580748428) (lf 68725987057693) (lf 3375481) (lf 8117288054694580748428)) (node (lf 12684992677) (lf 1080994217999302828) (lf 1474612) (lf 12684992677)) (node (lf 103916399665309) (lf 1711436586065690684) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1812127763) (lf 62128917192721) (lf 3457353) (lf 1812127763)) (node (lf 2214846481) (lf 69825498701855) (lf 3408255) (lf 2214846481)) (node (lf 1450033) (lf 13577312605488510992432) (lf 136353804124246) (lf 1450033)) (node (lf 12819226783) (lf 1153061709118423230) (lf 12819226783) (lf 12819226783))) (node (node (lf 117108257235091) (lf 1761367) (lf 3359063) (lf 117108257235091)) (node (lf 88521223381137) (lf 23757357155) (lf 98966247473176) (lf 88521223381137)) (node (lf 12550824083) (lf 2007251) (lf 2080894) (lf 12550824083)) (node (lf 5839118407) (lf 3187075) (lf 5839118407) (lf 5839118407))))) (node (node (node (node (lf 1204359) (lf 7047012421) (lf 3318163) (lf 1204359)) (node (lf 117108525703317) (lf 122060220809414) (lf 3539287) (lf 117108525703317)) (node (lf 12148121765) (lf 13134568226422339960868) (lf 1245208) (lf 12148121765)) (node (lf 1098981675319574676) (lf 1859763) (lf 139654889193596) (lf 1098981675319574676))) (node (node (lf 11208351879) (lf 7315496973) (lf 3244315) (lf 11208351879)) (node (lf 87971199090824) (lf 14967070875) (lf 3309933) (lf 87971199090824)) (node (lf 1532077) (lf 136355549880548) (lf 98966650126366) (lf 1532077)) (node (lf 9224227824150620029082) (lf 8523849851) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 87420906365063) (lf 16040714383) (lf 3227961) (lf 87420906365063)) (node (lf 86441664369572614550798350) (lf 105181121517887267174711324) (lf 3506553) (lf 86441664369572614550798350)) (node (lf 7449485359) (lf 1648379043718479918) (lf 123159530176596) (lf 7449485359)) (node (lf 139100905971869) (lf 9445872513900345131228) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 46731190509587) (lf 5839151123) (lf 3260747) (lf 46731190509587)) (node (lf 2214830097) (lf 140202833862871) (lf 85771570872336) (lf 2214830097)) (node (lf 11879702673) (lf 8892402629997261095088) (lf 136354475212896) (lf 11879702673)) (node (lf 4228358177) (lf 141304359002337) (lf 4228358177) (lf 4228358177)))) (node (node (node (lf 1409359877) (lf 1477237857751449608) (lf 3449251) (lf 1409359877)) (node (lf 99516339626117) (lf 16711950551) (lf 3318163) (lf 99516339626117)) (node (lf 99517413499013) (lf 8707908163813707907236) (lf 139648178307096) (lf 99517413499013)) (node (lf 1556658) (lf 16712114405) (lf 1556658) (lf 1556658))) (node (node (lf 1122313) (lf 15906611405) (lf 3522845) (lf 1122313)) (node (lf 102815008792731) (lf 53332555816989) (lf 3285391) (lf 102815008792731)) (node (lf 3288703013) (lf 68726792429645) (lf 125354929586206) (lf 3288703013)) (node (lf 68723570860085) (lf 8523833403) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 927837191354310790) (lf 62128917192783) (lf 3473729) (lf 927837191354310790)) (node (lf 999903581619609754) (lf 139103053717661) (lf 3391869) (lf 999903581619609754)) (node (lf 12819243183) (lf 139654017433774) (lf 136353669906516) (lf 12819243183)) (node (lf 1564735) (lf 2089087) (lf 1564735) (lf 1564735))) (node (node (lf 29139004465157) (lf 1744981) (lf 3359055) (lf 29139004465157)) (node (lf 6509830169) (lf 8265145767599913156766) (lf 117657408552976) (lf 6509830169)) (node (lf 16174686353) (lf 1007715) (lf 131956697071716) (lf 16174686353)) (node (lf 6778691653) (lf 141304224751857) (lf 6778691653) (lf 6778691653)))) (node (node (node (lf 13221568645) (lf 1695949) (lf 3178773) (lf 13221568645)) (node (lf 47830836387863) (lf 15101239449) (lf 3490145) (lf 47830836387863)) (node (lf 1368199) (lf 7584161893) (lf 117658213859356) (lf 1368199)) (node (lf 434201) (lf 16980549845) (lf 434201) (lf 434201))) (node (node (lf 9731907719) (lf 7449731143) (lf 3244331) (lf 9731907719)) (node (lf 51129237069845) (lf 68725987057749) (lf 3482023) (lf 51129237069845)) (node (lf 11879686309) (lf 132507057823917) (lf 138549069316126) (lf 11879686309)) (node (lf 8389107741) (lf 1144052860663316666) (lf 8389107741) (lf 8389107741))) (node (node (lf 1204243) (lf 7584096337) (lf 3375433) (lf 1204243)) (node (lf 2214846493) (lf 69825498701911) (lf 3539325) (lf 2214846493)) (node (lf 12819226767) (lf 62129856716849) (lf 125358687682646) (lf 12819226767)) (node (lf 69823216705567) (lf 1720444884026638398) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 83417800140907063963435012) (lf 1531270608053633044) (lf 3473749) (lf 83417800140907063963435012)) (node (lf 123705863954589) (lf 12986944728738600452128) (lf 136349106503696) (lf 123705863954589)) (node (lf 12148170899) (lf 1666398938913718322) (lf 1966192) (lf 12148170899)) (node (lf 55531042021381) (lf 1157564759124410592) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 1543577607) (lf 6241787981) (lf 3277079) (lf 1543577607)) (node (lf 10256777027746147745798) (lf 123159665344664) (lf 3391845) (lf 10256777027746147745798)) (node (lf 127555161342088) (lf 136905372803301) (lf 131951865233436) (lf 127555161342088)) (node (lf 12819341499) (lf 2039929) (lf 12819341499) (lf 12819341499))) (node (node (lf 684626317392527492) (lf 14027448519) (lf 3211569) (lf 684626317392527492)) (node (lf 8117414157133615939732) (lf 68725718556749) (lf 3408249) (lf 8117414157133615939732)) (node (lf 15906218149) (lf 1135039063399170220) (lf 131953475846196) (lf 15906218149)) (node (lf 139100906021045) (lf 1711436586065559612) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14161191059) (lf 132506252353743) (lf 3490121) (lf 14161191059)) (node (lf 53328528793617) (lf 69825364451415) (lf 3441023) (lf 53328528793617)) (node (lf 7583703087) (lf 13577312605488242360368) (lf 138552827412566) (lf 7583703087)) (node (lf 17114325167) (lf 1153061708313116862) (lf 17114325167) (lf 17114325167))) (node (node (lf 99516339626131) (lf 1540282755446358086) (lf 3408215) (lf 99516339626131)) (node (lf 123705863938201) (lf 1868003) (lf 116558433779736) (lf 123705863938201)) (node (lf 4094074901) (lf 2007219) (lf 136355548954736) (lf 4094074901)) (node (lf 5839052807) (lf 3195139) (lf 5839052807) (lf 5839052807))))) (node (node (node (node (lf 9798992004) (lf 1477237857751449668) (lf 3326211) (lf 9798992004)) (node (lf 99516071190661) (lf 15101255893) (lf 3178845) (lf 99516071190661)) (node (lf 15369347237) (lf 130307766132901) (lf 131951596797976) (lf 15369347237)) (node (lf 1098977826827436180) (lf 1728691) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 13355835527) (lf 100344827939109294114897932) (lf 3277083) (lf 13355835527)) (node (lf 17044376608787) (lf 1810525) (lf 3211631) (lf 17044376608787)) (node (lf 1532079) (lf 1941613) (lf 116558836432926) (lf 1532079)) (node (lf 1548349) (lf 8389615707) (lf 1548349) (lf 1548349))) (node (node (lf 96217938927759) (lf 1712209) (lf 3350935) (lf 96217938927759)) (node (lf 86441664369572614550765582) (lf 139103322218715) (lf 3187075) (lf 86441664369572614550765582)) (node (lf 7449600047) (lf 140203907735727) (lf 125358553464916) (lf 7449600047)) (node (lf 139100905906333) (lf 9445872513900345131196) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 46732801122323) (lf 14698586323) (lf 3293515) (lf 46732801122323)) (node (lf 53328528777233) (lf 123710025097375) (lf 86871082516496) (lf 53328528777233)) (node (lf 16174686383) (lf 9445818464107209818288) (lf 138553498501216) (lf 16174686383)) (node (lf 1441185969645944864) (lf 141304358969585) (lf 1441185969645944864) (lf 1441185969645944864)))) (node (node (node (lf 2483200005) (lf 1477237857751433224) (lf 3514795) (lf 2483200005)) (node (lf 117110136348821) (lf 15101255833) (lf 3375457) (lf 117110136348821)) (node (lf 125906229436549) (lf 9003056068993060733092) (lf 86871887822876) (lf 125906229436549)) (node (lf 1458342) (lf 16712114389) (lf 1458342) (lf 1458342))) (node (node (lf 1677795335) (lf 5436465223) (lf 3359007) (lf 1677795335)) (node (lf 102814874558611) (lf 68725718605909) (lf 3375473) (lf 102814874558611)) (node (lf 3288702989) (lf 13429734148748914294828) (lf 1294366) (lf 3288702989)) (node (lf 4094074925) (lf 17114833147) (lf 4094074925) (lf 4094074925))) (node (node (lf 6493974569610265067656) (lf 53331750412305) (lf 3506497) (lf 6493974569610265067656)) (node (lf 999903581619609742) (lf 1826911) (lf 3416479) (lf 999903581619609742)) (node (lf 12819226791) (lf 1974385) (lf 138552693194836) (lf 12819226791)) (node (lf 8523341883) (lf 1720444884832075870) (lf 8523341883) (lf 8523341883))) (node (node (lf 46731190509573) (lf 51132995510293) (lf 3375445) (lf 46731190509573)) (node (lf 6509830161) (lf 1843297) (lf 123154966773776) (lf 6509830161)) (node (lf 1378133375302656018) (lf 1007699) (lf 136354743648356) (lf 1378133375302656018)) (node (lf 5704818693) (lf 141304224751841) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 11074183301) (lf 1794253) (lf 3326229) (lf 11074183301)) (node (lf 47830836371475) (lf 16711852185) (lf 3514795) (lf 47830836371475)) (node (lf 96768164659336) (lf 8121032805) (lf 123155772080156) (lf 96768164659336)) (node (lf 991285) (lf 16980549813) (lf 991285) (lf 991285))) (node (node (lf 10268778631) (lf 5302181903) (lf 3260715) (lf 10268778631)) (node (lf 85837127663781805736280084) (lf 53332555767837) (lf 3359091) (lf 85837127663781805736280084)) (node (lf 12685025453) (lf 139104396091565) (lf 116560312827956) (lf 12685025453)) (node (lf 68723570810925) (lf 2072701) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1543675923) (lf 6510223377) (lf 3408201) (lf 1543675923)) (node (lf 53328528793629) (lf 53332690001951) (lf 3359103) (lf 53328528793629)) (node (lf 16040583343) (lf 62129722499121) (lf 1753174) (lf 16040583343)) (node (lf 12819325087) (lf 141304358756543) (lf 12819325087) (lf 12819325087))) (node (node (lf 86321931657363) (lf 1531274456545656852) (lf 3490133) (lf 86321931657363)) (node (lf 88521357598865) (lf 1585320401457250336) (lf 85772107743256) (lf 88521357598865)) (node (lf 1532083) (lf 2056437) (lf 2031736) (lf 1532083)) (node (lf 116561924366468) (lf 1157564759124345056) (lf 116561924366468) (lf 116561924366468)))) (node (node (node (lf 1543626759) (lf 5436448781) (lf 3293463) (lf 1543626759)) (node (lf 1253401) (lf 136354475983000) (lf 3424613) (lf 1253401)) (node (lf 127555161325704) (lf 16175145189) (lf 136349911810076) (lf 127555161325704)) (node (lf 12685107379) (lf 25233924200) (lf 12685107379) (lf 12685107379))) (node (node (lf 1155085) (lf 14966989007) (lf 3195187) (lf 1155085)) (node (lf 1302559) (lf 51132995575837) (lf 3424633) (lf 1302559)) (node (lf 12684992653) (lf 1957999) (lf 138550545711156) (lf 12684992653)) (node (lf 139100906021021) (lf 1711436585126035516) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 945853788618653843) (lf 132506252353681) (lf 3162443) (lf 945853788618653843)) (node (lf 6509830175) (lf 69825364418639) (lf 3506559) (lf 6509830175)) (node (lf 7583703085) (lf 13577312604388730732592) (lf 125359358771296) (lf 7583703085)) (node (lf 17114325151) (lf 1148555359906676926) (lf 17114325151) (lf 17114325151))) (node (node (lf 117110136283283) (lf 1540282755446358038) (lf 3424599) (lf 117110136283283)) (node (lf 1008894837821505688) (lf 13134568226422340206660) (lf 117657945423896) (lf 1008894837821505688)) (node (lf 11363464594523139899412) (lf 2056419) (lf 138554572243056) (lf 11363464594523139899412)) (node (lf 14362984647) (lf 3227907) (lf 14362984647) (lf 14362984647))))))
set_option maxRecDepth 65536 in
private def p2715732 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6060c0837d0311 0x436046810d0382 0x6020c4c1710319 0xf4a2c3c08d0212) (w 0x98c13f4589874a 0xee41b782708b17 0x163e1b783d28b1b 0x11ea2c8c4cf0939)) (q (w 0x133c266459389b2 0x64a2cbc4910b2b 0x7741ec815382a6 0xc341bc83108327) (w 0xe541d783c4861b 0x166626c84d68623 0x166e26b84d90975 0x167623d84d908dd))) (q (q (w 0xdd620884b706e9 0x123a25bc4c908c1 0x135e26b859f89b2 0x70c1e445a185ee) (w 0xbda2d1c3e5075e 0x103e227840f092a 0x11c22d2c1df0319 0x16a624885a7899e)) (q (w 0xbe22cfc59f08f5 0x11c420585ab8922 0x125624b84948b5b 0x11ca207c40f03cd) (w 0xdbc1e745af8982 0x16841e945b184fa 0x16ce1d783c68b43 0x26a2dac1050251)))) (q (q (q (w 0x22c28945b78832 0x3c406545118a22 0x1016202841e8b73 0x107e29e808b0a95) (w 0x84c21c848d08cd 0x4540c745bb8242 0x1fc0ba81848b7b 0x8dc11c85b08b7f)) (q (w 0x16c60828180846f 0x10ee09084090875 0xaa2e0c1150321 0x12e420d402b822a) (w 0x20c04285368837 0x5c40c240858a22 0x108620484208a23 0x11d2220c4cf0881))) (q (q (w 0x61223ac4a1096a 0x4440c844a1838a 0x7660ec81288a6f 0x11da2e1c5ad04ed) (w 0xf841d14477892e 0x3f4078852a8b8b 0x172626084be8b8f 0xf4a2e5c5a70979)) (q (w 0x10e409045cd8756 0x173e2e5839e8873 0x12821b5c16b06d5 0x1342250c171072e) (w 0xa9417545d18982 0xbae06f84f8854b 0x124c22cc4c108b1 0x175617b820d0ba7))))) (q (q (q (q (w 0x10d42ebc4b907fd 0x4f408f45d98002 0xcf619e81398272 0x176e0de81c30251) (w 0x84c00085d708c5 0x17762cb83bc8baf 0x61a180c36d0601 0xb5413e45df82e2)) (q (w 0x6fc0e381288bc3 0x178e26b83d2837f 0x16860e982db0b41 0x117a203c409080d) (w 0x10261098413098e 0x9c4209c37305fd 0x12762058471093a 0x6140eb813b0251))) (q (q (w 0x17960b88189030e 0x120a2f3c5930995 0x1f42504483892e 0x17ae0bb81288bd3) (w 0x16222f6c08d0941 0x137417983bd03ca 0x1044206848f0996 0x98c13e847b08fe)) (q (w 0xee20f2c2b5074a 0x1c41394411874a 0xe441d1447b856e 0x132e1d283bc88ff) (w 0xe8a26ec59705f1 0x95417c45978716 0x17c62ee82f28bdf 0x4a22cfc59f05e5)))) (q (q (q (w 0x125c22e45f38766 0x96e12d82f688bb 0x134224bc1ed04e1 0xdbc13945f58b5e) (w 0xffc00045f7877a 0x11cc13943ff8802 0xe341d14401881a 0x11ce11183b8881b)) (q (w 0x4822fcc1710305 0x10d409045d98bb2 0x17ee2fa8272886b 0x84a2fec36d05fd) (w 0x6ec094446388c6 0xdbc1de41bb8382 0x11c426682710bff 0x12d4259440b8816))) (q (q (w 0x5e00b818488e3 0xe8a259c13b0309 0x12d422d44cd87da 0x12d619c830a88b7) (w 0x108a1b8c37107a5 0xfe400046018b4e 0xadc17943f987f6 0x79616a81e487f7)) (q (w 0x1782300c60104e5 0xf622cfc2d50b3e 0x98c2f04603875e 0x181e0ef83de8c0b) (w 0x9a613481790711 0x782304c0ab00bd 0xda2305c0ab015e 0x16b423d436987da)))))) (q (q (q (q (q (w 0x17c2306c263056e 0xee2307c1b901ae 0x12dc24546118652 0x1842171c2e30426) (w 0x4ec0e5448b89a6 0xefc2fa82708277 0x74c1e944b783da 0x544026461385c2)) (q (w 0x18561608272809b 0x496091812503c1 0xc141dd85d1093d 0x5e00b85f88c2f) (w 0x1674139461982e2 0x1804050459d8b16 0xb042fd83bc8c03 0x186e03483a50bf7))) (q (q (w 0x127a30ec1010301 0x11d417f449f8982 0x130619483ba88eb 0x185e0f683290c2d) (w 0x61c0c2819d0275 0xef42e884be8277 0x17461d284bf873e 0xe7a30fc5930975)) (q (w 0x187c13f459b8b36 0x69230fc263073e 0x166c2c441a5815a 0x1876030861c8b37) (w 0x172e1cf85cb04e5 0x155a1e3c333078d 0x60a310c54904c6 0x61a311c379070a)))) (q (q (q (w 0x21bcc379070a 0x6740f04407880e 0x7660ee81d88c4b 0x72a313c2c10779) (w 0x43c0c34127824e 0xebc0c9410f8732 0x6240a7818e8327 0xec4094814f82e2)) (q (w 0x6240a786248c53 0x98c2e786148c4b 0x12ce25981868c57 0x1142316c4bd073d) (w 0x544067445188a6 0x6220a8c1db0322 0x1794312462f83b2 0x17960b88185029e))) (q (q (w 0x64e0b881930bb5 0xe2230dc2630c35 0x1c430a462580ba 0x1676131859c8c63) (w 0x184a218c4530861 0xd1c2f94633874a 0x146a1eec3dd07b6 0x16922f9c579036a)) (q (w 0x7b42b8463582e2 0x96012804c8c6f 0x177a026c3910bf1 0xe5c2d145df8722) (w 0x12d61c984b48b47 0x183a11bc2df046d 0xc5430b460f8576 0x100e20180008c2f))))) (q (q (q (q (w 0x482000c3fd0001 0x10dc09043fd8866 0x5be21f816e8243 0x84a219c45f0425) (w 0x1194109443788c2 0x117e2338212887f 0x89a109c4690425 0x11b411d422788d6)) (q (w 0xbee24d82fa8477 0x8ea217c4d9085d 0x133c113423b89b2 0x10b6229842c844f) (w 0x2219c4c70865 0x13241fe40018992 0x5be264816e87fb 0x111221bc4c9086d))) (q (q (w 0x12b425544458972 0x118625684a288a7 0x10fa090c4ad0241 0x1234214443f895a) (w 0x100e24684028853 0x10aa22fc48d08bd 0x111c20b442b888e 0x111e1c88618882f)) (q (w 0xf22232c0df0b41 0x119e19d81418282 0xecc25981cb0309 0x5d40c341cb8702) (w 0x7640c643b38216 0x9940fe83fe88d3 0x14b2132c27f0506 0xc5c2a34283862e)))) (q (q (q (w 0x72e1bb81ca88d7 0xf12236c115000d 0x1a413b446788ce 0x6040808302891b) (w 0x9dc138806106e6 0xf6a24dc5a70b22 0xb4c2e644a3875e 0x93412982128957)) (q (w 0x12b603e800684a7 0x12e60ba826b00bd 0xcc2263c07d0156 0xbca198c45f094a) (w 0x163c13944c989ae 0x124424785a70b32 0x8b41e444cf85e6 0x114021804e845b))) (q (q (w 0x13e0ea83d28087 0xef20eac3a50981 0x77c25144d98752 0x13660d584d88b43) (w 0xf4a2e6c0a90189 0xeea30cc1cf075a 0x6c00345fd8bfa 0x50e0a185cc8037)) (q (w 0xe5c0e183370b65 0x18e60d985d88b9b 0x174e17b85d3041d 0x173431dc1d907b5) (w 0x16222e6c3af07c6 0xe942f844c98992 0xb6416984628c7b 0xb661f085b285a7))))))) (q (q (q (q (q (q (w 0xf2419382a70939 0xbca24ec3af05b2 0x69c20545b3856a 0x244003449b8936) (w 0x16a4139463f80fe 0xb62321c2f30c83 0x135c1e7422d845a 0x6ec0c244d785e6)) (q (w 0x7cc2c64645811e 0x7ce2ca85a7065a 0x12fa2c6c1110315 0x17241cf44bf86de) (w 0x95417845c98926 0x192604184a08c8f 0xf621fdc0e907f5 0x98c2e543d98696))) (q (q (w 0x192e0b8818e8b97 0x18b2326c3330789 0x18b224dc1ed0936 0x8c0c7462d8b22) (w 0x193e2c9827e8047 0xdbc13f4651891e 0x194632882f28ca7 0x17c232ac5c905ed)) (q (w 0x169c31881b906de 0x6e615a82f30922 0x18c618c82550ca9 0xefa2e1c1ed0b85) (w 0x5dc0c644dd89ba 0xd0c1d685ba8cab 0x9f41ea83d3046a 0x61232bc5930b32)))) (q (q (q (w 0x3a430646598736 0x37c16b82f68c1b 0x197625d839e8cb7 0xe8a24dc3170935) (w 0x197e1f3831d863a 0xc720a9c15702a5 0xdbc327415787da 0xc7617b8465091e)) (q (w 0xbca232c1ed0919 0x8dc11d448d8bc6 0x16642c9834103f6 0x55e1c68156846f) (w 0xbe211dc08d021d 0x5d400d40e381c6 0x6e13c8181030a 0x2921fdc2d507f5))) (q (q (w 0x193e07b85e38076 0x197a330c0df05e5 0xe4c326465f871a 0x12e603c84b88c9b) (w 0xd721e3c393078d 0xeca12cc16104b2 0x63a1aec39900f2 0xf8c1e243b382f2)) (q (w 0xf161c983af0666 0x61a266c38b0999 0x61a331c08b0736 0x292332c1710732) (w 0x42c33240fd81fa 0x1e404380068ccf 0x42c0b981828cd3 0x5c4047818682e7))))) (q (q (q (q (w 0xe9426b4183871e 0x37c27344d7856a 0x3b4175466b81de 0x19c039840685d7) (w 0x102e15a840a8cdb 0x15d2058c1a10161 0x76430143198632 0x19c60ce81288cdf)) (q (w 0xd2a058c0b10195 0x17c2065c159048a 0x43a0acc2bb036a 0x68c312434b810e) (w 0x18961bd805e8347 0xe8a339c0870301 0x19de191867587ce 0xe8a33cc22b03ed))) (q (q (w 0xdc05243e987d2 0xb1610e82c48cf7 0xb620bbc1770349 0xe640b941a58716) (w 0x72e1d781ca82e7 0x8b20f9c2bd03e5 0xe6c322422d875e 0x6e1cd801a85b3)) (q (w 0xc7211bc2df046d 0xf8424e431d85aa 0x8b61f0822c893b 0x127211bc24b046d) (w 0xacc109449d8716 0xc8c26646458552 0x19fe17e83888cfb 0x125c13a866d0c89)))) (q (q (q (w 0x1a0e19183a28d03 0x137612a832909b9 0x1614342c6350a69 0x45408d453f8a7e) (w 0x11cc1384585806e 0x11ce2ca85a7057a 0x9c41de80110c71 0x18e62ca85a704e6)) (q (w 0xfe61fc841500e9 0x143a180c3010981 0x1392073c4e701ce 0x35e07380d701ba) (w 0x19c206ec1b30779 0x2ec05e8155027e 0xf3a05dc0cd0b72 0xbca066c3ab05ba))) (q (q (w 0xda2073c2f7043a 0xa2c2ad413f8646 0xa5c27f41558a12 0x15720aac1550512) (w 0xd12145c50b0522 0xd541198437094e 0xda60a282f701ce 0xd0421d864505e9)) (q (w 0xbd60a2815f06aa 0xf3e01b81150239 0x79a20ac3210ad5 0x110424a844b06d2) (w 0x12ac1ea80df0886 0x13c21b4c1d305b6 0x6540b085050076 0x150c14884fc82c3)))))) (q (q (q (q (q (w 0x554054847b086f 0x31c06285e100b6 0x123c21885a70b26 0x8e417b84990922) (w 0x163c1a2824f046a 0xf4c1d684ab07aa 0x1914267405b85b6 0x153c1f6854a849f)) (q (w 0x58402d81628883 0x6540cb80df023e 0xff4253843d02b6 0xf540a28121084e) (w 0x74c16d83d3075a 0x58614b850480b7 0x15220b1c3410ae9 0xc8c0b1824f02c2))) (q (q (w 0x514096843b00b6 0x5fc08083ad07aa 0xdc406f819506d2 0x16e0e982db07a6) (w 0x9542dd832b06bd 0x15d41a184150206 0xf54189832302c6 0xda40bf83ad0956)) (q (w 0x11c416d83d306e2 0x74c02d81e7089a 0x954207410381be 0x141c14b854a825b) (w 0x142c1f6868282c7 0x165a0bfc38f052e 0x58c0bf854f0882 0x1624081812d02c7)))) (q (q (q (w 0x74c06f82db032a 0x80c302410380b6 0x80e13a828b02ff 0x141c148817f0ab1) (w 0x103c13a8203099a 0x169c2248593032a 0x16242c781e70896 0x9542ba412d825a)) (q (w 0x4b4191840f02ff 0xb6c06f805b0206 0x16e0cb857703a6 0x30c062801f080d) (w 0x18e03680b500c6 0x7e061801f0189 0x2d6336806d8152 0x121c03182c500ce))) (q (q (w 0x8cc10984330856 0x10bc17982f701ce 0x18e22784950892 0x30a062c1970aed) (w 0x2d202cc05700b2 0x30a05ac2130856 0x109420c80a9013a 0x2d204ec3ff0002)) (q (w 0x123c17b80e70466 0x1c424285930862 0xffc25440b580ce 0x178411a81fd068a) (w 0xbdc11986448187 0x274217848f05e6 0x1cc03380710cda 0x11840f6831a813b))))) (q (q (q (q (w 0x74213820d0412 0x116400f80c70152 0xbdc24c84930862 0xb6c11a82390466) (w 0x7ac11384908207 0x4c409780e704a2 0x10ac090843f0c8a 0x4fc1454121884e)) (q (w 0x10bc24782f7048e 0x40c09080a9003e 0xcfc2c780c3013a 0x1c40a2815b073a) (w 0xf5405a807300ce 0xeb42c4857505b6 0xb6c06f84ab07a6 0x1b4201401f83a6))) (q (q (w 0x126421c84310852 0x1cc00f82f502be 0x12ac06f807100ce 0xf540a283d3075a) (w 0x9fa00fc2db03a6 0x55421b406d8132 0x442e9409d873a 0x27403683ff001a)) (q (w 0x123c218859300b2 0x57c17b84350932 0x163c06f835506a6 0xf540a283d3075a) (w 0x15d202cc2db03a6 0x1640b1806d8646 0x65403181e7003e 0x12ac2c483d501be)))) (q (q (q (w 0x74c16d83d3075a 0xbda00fc0c500b6 0x137c24a82db02fe 0x16606f801f0646) (w 0x15e202dc1950a09 0xbdc12a8575099a 0x16416d84df092a 0x92031c0df003e)) (q (w 0x3ec08e8053048a 0x152c27583650076 0x144c193835704ae 0xe9430782b50776) (w 0xbcc17b824700c6 0x137c24a81e702b6 0x2fc16d84db0b2a 0x114402c805b052e))) (q (q (w 0x37c0e9801f09c2 0x961a68364803f 0x7e0cb801f0aed 0xec40c781110251) (w 0x10940a140598702 0x18e20183ff0872 0x2a616882a90c85 0x2d612481fb040d)) (q (w 0x30e16f81fb04f9 0xfe2000c0010b6d 0x4442f540c580ae 0x40e0c8818d01f7) (w 0x3ee0c880fb08d1 0x175a090c1d907bd 0xad4330412d83d6 0x20604080a4825f)))))))) (q (q (q (q (q (q (q (w 0x802098c38b0b89 0xca425b40298052 0x95416a82f0827f 0x5162fa84968287) (w 0x9c10041558772 0x56e0f68274804f 0xbe20afc2b50935 0x73c21c41638566)) (q (w 0x98c239417f83a2 0x20601c8080839f 0x29200ac01503ed 0x5e430441f78072) (w 0x82601080c48407 0xb0a106c1b50c4d 0x84a113c43f0912 0xb7416f83a5039e))) (q (q (w 0x7bc0fd85d68467 0x91631a85308473 0x1bc15882bf0bad 0x8bc11a8358849f) (w 0x9fe0f58212845f 0x84a027c3ad009d 0xf541e982350756 0xeac11a82268517)) (q (w 0x118a11ac3d307aa 0x9c215fc2bd055e 0x44104427f84fe 0x169c2c9827104fa) (w 0xe7c30f84bd0976 0x7f411c420984c6 0x3e428741eb83d6 0xb16305805e8587)))) (q (q (q (w 0x83a127c065049d 0x2168c21d001a 0x18d429142f580ae 0x73c2dd431b8a1e) (w 0xc9e2ca84d901ba 0x6ec090c1530241 0x61c0c083770382 0x15a428b81710106)) (q (w 0x9d20a9c5010a72 0x168c31d432b849e 0x125a1a0c3e5075e 0xc321a6c2630b9e) (w 0xf6a1a9c107066a 0xd560ef85a50702 0xa6a1abc1d907b9 0x9b4177839d04f6))) (q (q (w 0xe5c0c9851086b3 0x12c05880ce86bf 0x2c6082862e8097 0x9b414d43658302) (w 0x15aa1b4c39d04f6 0x172c0308667069a 0xdc60cc84fa869b 0xd360cb834d0a75)) (q (w 0x642090c3af0241 0xf941af437783b6 0x171c161851686bf 0xe3e09085da8587) (w 0x76400381150315 0x17a42f685f9020a 0xeb61cb8171038a 0xeb41ddc19909ed))))) (q (q (q (q (w 0xadc15a82d70d0a 0x192429f43ad869a 0xad415b83ad0636 0xc121d6c34d05ae) (w 0x66428043d38652 0xe3a1eec3ad07b7 0x159c1cb85f90386 0x27c05881530582)) (q (w 0xeb41a682cf07ba 0x76407d40b182e2 0x6ec0ec858c81f7 0x54e0b883650382) (w 0x2341b2c5bd000d 0x5c40a9838f80fa 0xeb61a682c10776 0x7740ec81bb0b61))) (q (q (w 0x146c04181528777 0xd3416083ad07bb 0xeb41a08578875b 0xb3c1a682a70162) (w 0x5ac09440b18a76 0x32c1ef434182ce 0x65c05840cb819e 0xe6408585f88163)) (q (w 0x76c0eb8128869b 0x2c6058857a83af 0xbb217ac07305e9 0x90e25186030486) (w 0xe5c0e181050bf1 0xba41ec42ed8c5e 0x77c2d283550702 0x96e077825a85d3)))) (q (q (q (w 0xd5629c86670abd 0x143a05dc0ab0175 0x187c104809502a6 0x14121d6c5cb00c2) (w 0x5c42d283ad00d2 0x142a1d6c0b10b96 0x1a1ecc535012a 0x13dc1efc07d011a)) (q (w 0xfe627b83bb07cb 0x143c08684ad0775 0x63c08a83f9012a 0x5c407d85a50312) (w 0xf621fcc61f0582 0x5c407d85a50b46 0xa9c1ed861f07f2 0xdc41ac80b1075a))) (q (q (w 0x88c1d3823886e3 0x8240da83bf077a 0x27c139827100ae 0x8425e85950b4e) (w 0xe7c25d859304fa 0x16f2104c61f04c6 0xb041ee422382e2 0x159a104c53b0412)) (q (w 0xd7c2bc423985da 0x2c41ac82090472 0x11b432540b186e2 0xdc40588079010e) (w 0x7ec0f5832a8163 0x14ea104c2b104c6 0x2c62bd81970162 0x9fa11cc11106ed)))))) (q (q (q (q (q (w 0x1bc032824f080e 0x45c0a6853680cb 0x4b2089c5db0226 0x75c2c6412d83de) (w 0x5c42c3810d0376 0x15e4250851a84ff 0x60405685b48563 0x3d40a881bb017a)) (q (w 0x2b633385190a5a 0xf4205ec1990a09 0x7b40bf832f0686 0x9bc06e83270822) (w 0x117c25285990b2a 0x1a06ec3a5039e 0x15428d852f04fe 0x14bc05d800681eb))) (q (q (w 0x3d403a80090a36 0xb0c04f82cf0cf6 0xa9c16082d505c2 0x12ec13180dd04e2) (w 0x105c16f82dd0b4e 0xe7c25e80bd0466 0x2b41aa40098162 0x9d431582a703da)) (q (w 0x169c13180090b96 0xb54167839f097a 0x292004c0b105c2 0x131422e820f005a) (w 0xb0c113821d073e 0xa0400e820a80eb 0x117425d859303fa 0x9bc03a824f098a)))) (q (q (q (w 0xb8416a839f04c6 0x2f405882df05ba 0x176c288401d8012 0xe5c07c8151015b) (w 0x199c1aa86370a5a 0xb5416780bb83da 0x9c400480bd05c2 0xe7c25e85a7003a)) (q (w 0x64200ec2630162 0x2ec13a40dd83ae 0x169c1318009003a 0xb54167839f097a) (w 0x2605e80b105c2 0x75a00ec62b0a35 0x170408a8117026e 0x1c085834d006e))) (q (q (w 0x4140eb40bb8ae2 0x1c2ed85c10bf2 0x2ec1cb808700f2 0x2ee11c8079010e) (w 0x42c1a680370225 0x2ec29a852d000e 0x9d40f6808700f2 0x12f42d3826300c2)) (q (w 0x184041801d073e 0x2c41708009003b 0xafc31c4009817a 0x166c04d81d10836) (w 0x186425e8633074a 0x98c13e80210b32 0x187c1cf84bb0b26 0xd4418240bb8162))))) (q (q (q (q (w 0xa2c0a382fb068a 0x84415080cd06ea 0x1d4107816f08a6 0x1074210840504e2) (w 0x1bc006800f0832 0x169c000809b03de 0x131422e84bd0b22 0x9f401085990c32)) (q (w 0x30c30f80570176 0xe7c25d859304c6 0x36004809f0162 0x9c406282d10469) (w 0x74c1d5812d00ca 0x12f42d3800d0c26 0x84262845d0b32 0x187c02b80bb04fa))) (q (q (w 0x12ec2c982630186 0x2404f80b1073e 0x3e177829a801b 0xe7413d826d001a) (w 0x19ec01c8006801b 0x14b2032c0f9014a 0x402a80650cce 0x82411a4001813e)) (q (w 0x19631981d3012e 0x3c01083550002 0x9d411081ef03da 0x9ec136800d0b96) (w 0x166425e85a7073a 0x12ec2c9826304fa 0x2c4004861f073e 0x1664032801c8003)))) (q (q (q (w 0x12ec2c9827d0042 0x98c13a82210c3e 0x172c1cf84bd0b4e 0x41ac80b100c2) (w 0x65c29d80bd0012 0x261a1835a8003 0x160a006c6550251 0x53c0dd400f82a6)) (q (w 0x5c40078391030a 0x42bb400f8002 0x18bc03085e4803b 0x5c42bb83910966) (w 0x1942032c0610002 0x9b414e406f81be 0x19429d407584f6 0xfec15b864080cb))) (q (q (w 0x6d42fd409b84c6 0xf7c2f240b1874a 0x5c41e6818f022a 0x3a05dc01d0722) (w 0x3e0b880bb071e 0x15e413180b10a35 0x17431483888177 0xd34049810505fa)) (q (w 0x2ec2ed8447009a 0x63c08a85e50cd2 0x19413683cd029e 0x3c00e839102e2) (w 0x1040fd840880bb 0x8941d381330502 0x134c05c83bd077e 0x11dc019842d0b26))))))) (q (q (q (q (q (q (w 0x1854300847908de 0x141428d80e10582 0x176c09d403384c6 0x2c0194041830a) (w 0x180423c842d0172 0x38404a82c10c2a 0x98c282852f0a36 0x2e2bd81df0af2)) (q (w 0x21c005403380f2 0x69c2ed803306ca 0xe440c4814f0082 0x68c003400b82e2) (w 0xd3408282fd0252 0x1040058447009a 0x6240a7818f022a 0x741c8800f00ba))) (q (q (w 0x19ea005c17100ca 0x2c29d400f81e2 0xce08384b48017 0x612020c2d700dd) (w 0x5d403e80ab0c4a 0x59c1a4836680bb 0x16b2032c5db0786 0x10a037c49704aa)) (q (w 0xfc43264043806a 0xccc18f830a8127 0x188c25a8128812b 0x47c0a585db02e6) (w 0x5141de40ab8236 0xe401b80068177 0x20c0dd8180806f 0xadc074806e8187)))) (q (q (q (w 0x3162b085750a36 0xc2a066c5a90285 0x3d60c083790782 0x19e2055c10b0155) (w 0x66187830b0032 0x10a089c3e108fd 0x5fc32b404382d2 0x4b623a82708237)) (q (w 0x4b423b836d0915 0x2d2099c32904e2 0x19205ac23708aa 0xc8423f406584ba) (w 0xc7c01b80aa8277 0x7b4096414586ba 0x260ae8008825b 0x2c0a5c29900b5))) (q (q (w 0x6540054151803a 0x40e0eb810282a7 0xb5426585e70b15 0x15842bd815d856a) (w 0xe942bd41678362 0x5be13182b50176 0x8426882f50801 0x98c0f2801f0996)) (q (w 0x15ca0b9c2b50362 0x59c2b0817302de 0x59e04f800b0362 0x59a0aec17302b9) (w 0x4cc2ba416782a2 0x98c15a83e703da 0x5ce16b866082df 0x59c2b5816f0ac1))))) (q (q (q (q (w 0x14020b3c01d02a2 0x59c0058151032a 0x5760d8815c82df 0x14341f3813f0a0d) (w 0xad40d8826302ba 0x654281800b032a 0x74005816702de 0x5260a485ba827f)) (q (w 0x15e204dc0710135 0x5442b0413f827e 0x206078808082cf 0x5e430680070a36) (w 0x15d429785a504aa 0x8ac01c833c82df 0x5e4187830b000e 0x5ba01cc585070a))) (q (q (w 0x5be07d81070b0a 0x79c139801100c5 0x114421885a70816 0x25c04c83a70752) (w 0x6e42f884990922 0xb5c06f812f0082 0xe40c681cd02de 0x197c07d812b020e)) (q (w 0xe3419082630af6 0x7409f82b50362 0x2c0b3819502ba 0x54413d826d053a) (w 0x7b409940118af2 0x3ec09182e88073 0x9cc2d482f08083 0x4be14c850480c7)))) (q (q (q (w 0x1692099c3210819 0x5742b0413f8702 0x5ca0aec57b0016 0x14bc15a840b0922) (w 0x7b40ae85a50ac2 0x1a0c1be800b0362 0x16920aec01d0022 0x5742b5416f86fa)) (q (w 0x576008801d0266 0x15842ba82b50071 0x4cc2b5815d04c6 0x54c0a88011003a) (w 0x5a408b40118af2 0xe601d80dd020e 0x2520a8c17d003d 0x24e1c9809306fe))) (q (q (w 0x15820a9c1d90485 0x57600e801107de 0x7416a83e10af5 0x13c20bfc15d0022) (w 0x18428281a38c9e 0x7c2ba825b0a5e 0x4400e83ed02fa 0x164c247800b02ba)) (q (w 0x81a0bec17f0b16 0x123c12d41b983fa 0x8413e85930346 0x18413180bf05ea) (w 0x54428281cf8a5e 0x4400e83ed0aea 0x5f4005817f02ba 0x7461f6857482fb)))))) (q (q (q (q (q (w 0x5220f2c011003a 0x6bc06383d5049a 0x7c0e9831d009e 0x10541e7404f81be) (w 0x1dc0f68169000e 0x40c28d84f10102 0x13c282852f0346 0xadc00e81e504b6)) (q (w 0x5742ce82a90566 0x164c24784850862 0x169c13a848309be 0x98c0bf858b08fa) (w 0x1752027c17d0016 0x1542e980a903d6 0x13c4003802d01de 0x98c327800f014a))) (q (q (w 0x204078817f02ba 0xf3c09a8584805b 0xb403b80070742 0x40c28d808104aa) (w 0x57404d801d02ba 0xcc4004402d8016 0x934203843b03ea 0x12bc13a82f704a6)) (q (w 0xacc32b846f091e 0x2a426781af0352 0x7c0e98099012e 0xedc005826301be) (w 0x1560bf815d0022 0x154282802d0a5d 0x4400e83ed0aea 0xf842bd804f02fa)))) (q (q (q (w 0x2c0ca801d0022 0x13e14c8560805b 0x1ac28282d5003a 0x13c28240558016) (w 0x2c035801d009f 0xe2c03683a280ef 0x2a60168011003a 0x169c22d81b90d01)) (q (w 0x7b4131847d0902 0x162c0a881ce818f 0x15ac0f680b5018e 0x154005806b0266) (w 0x1dc12a801d005a 0x2c03585050152 0x117c095811a80ab 0x14bc15982a90206))) (q (q (w 0x169c248865b0286 0x7b413a80b508de 0xb400e81330ad6 0x59c12a82d500aa) (w 0x54a02ac2630152 0x127423381c7042e 0x196c0378491054e 0xebc020852f01be)) (q (w 0x15ec28d81ed04aa 0x4cc1d1856b00da 0xe2c131827b0cfa 0x2cc062404185de) (w 0x19f409980410ad6 0x740b382ef04c6 0x4602a802d0022 0x9ca00ec1bf0791))))) (q (q (q (q (w 0x1822016c263019a 0x10600383850706 0x19ba02ac1770251 0x152035c33706c2) (w 0x1561e5833903ae 0x32a006c1d70019 0xe2c116406d83be 0x1de0b8834a80df)) (q (w 0x1aa04ac3930129 0x14025406b86c6 0x12e0918120800b 0x152032c3f100c9) (w 0x8ac0fc40558726 0x9e4184801b0006 0x6141c083cb070e 0x23c0c08397059a))) (q (q (w 0x3cc0214003838a 0x1610c80048037 0x4a2021c1bf00a9 0x10c1bf83b10066) (w 0xc4c00840438472 0x2a62bd813100ab 0xe8c05ac3ef0539 0x27c1c5827b04da)) (q (w 0x7441d140c580aa 0x31e02a838b062a 0x14ba065c1570ae9 0x1244021c65b0086) (w 0x123c02140cd8b4e 0x9d410286050b26 0xb428d82a7019a 0x15413182550136)))) (q (q (q (w 0x15ac065853b009e 0x2a400880c5018e 0x3d405180b4805b 0xe2c055810b0276) (w 0x15ac06380108087 0x154136827b0086 0x146a016c577005a 0xe8a021c53b00e2)) (q (w 0x1d41f780110626 0x1542cb40718716 0x204020803280eb 0x10c297800f0206) (w 0x3e038802d00c2 0x15ac00781510ac1 0x2a40168575062a 0x44189807507da))) (q (q (w 0x3e03882990a76 0xb4030838b0bc9 0x15dc02a800f0226 0x4629d8197001f) (w 0x3a016c3970159 0xc5c2b5403386d2 0x10e00780010083 0xdfc1e380650435)) (q (w 0x24c04a82c70596 0xcc1f880430216 0xc6400040118022 0xc42007c00f0022) (w 0x461ca83af0282 0x124067823f00a5 0x10e0a681288067 0x761ca82cd0039))))))))) (q (q (q (q (q (q (q (q (w 0x1261ff809904c9 0xcc06482a5019d 0x67c1c44033808e 0xf1400882fd0392) (w 0xe5412182c904ce 0xd1c1e4801d075e 0xe5412186030592 0x12200ec1d9075e)) (q (w 0x14f2023c265012e 0x4400e4049848a 0xb2008c54107c6 0x143a00ec53d083e) (w 0x11b2029c4e50c9e 0x14c01c808900f6 0x15ea01cc50f09ca 0xc0c1b6862f0c26))) (q (q (w 0x118c023856b03e2 0x198c259862d0202 0x166429d808b02e2 0x39c0cb83950b26) (w 0x11e32e82f70492 0x166430982b10021 0xa9c177827b076e 0xa84042865d017e)) (q (w 0x65c0078047055a 0xc9408e401185e6 0x7401d81650222 0x761ce800f09e6) (w 0x48c08880dd0a5d 0x4429d808b005a 0xbdc12a8257003a 0x13a2008c5c9032e)))) (q (q (q (w 0xe00185250c9e 0x3bc0cb808500a6 0x3c00880df01d2 0x65c0a2853a8023) (w 0x14f420f8666803b 0x3c0cb801d0c62 0x11e06f801d8022 0x65c04280030071)) (q (w 0x7402380e901de 0xb2001c00f0022 0x1b2008c5250116 0x7616784f101ee) (w 0xf8c2d085cd0a49 0x440b8804a805b 0x96400e40118a4a 0x181c261833f08e2))) (q (q (w 0xb5c02482cf073e 0x65c008802d075e 0x15ec00182cf05ae 0x664282800305aa) (w 0x14ea008c0410007 0x44408c401d832e 0xd340de85db0682 0xc4c008801d0216)) (q (w 0xc6400140118006 0xa5428240038022 0xe0cc80030ac2 0xcea008c091021d) (w 0x1bc183813d00d6 0x11fc0c9804d034a 0x7e0d8801e803b 0x9610a82290049))))) (q (q (q (q (w 0xed2016c23d0401 0xad417840398432 0xb9c07c8004808f 0x12608a8116800b) (w 0x12e1b7836d0259 0xb0424d40558772 0x1ae045865880cb 0xbe2037c08301f9)) (q (w 0x18f2038c2510572 0x12c0aa407585aa 0x1ee2fa84648097 0x20615a82630c85) (w 0x17ba042c5dd05e1 0x5ec02f40898922 0xc401783fe80bf 0x16442ca85fc805f))) (q (q (w 0xca4209815a8063 0x24e2c885a703da 0x10e0ce81370085 0x144a04ac0e902b1) (w 0x11a42f24097836a 0x14aa04cc1710966 0x16fa04dc4ef01b6 0xf8400e40a98736)) (q (w 0x961158024803b 0x1dc0858585000d 0xc4c29d804106ba 0x6642828001032e) (w 0x2ae09181268003 0x1842056c25102c5 0xc2a440b5874a 0x98c0ad4003801e)))) (q (q (q (w 0xcb415e8154818b 0x37c16d848c818f 0x124405640c983a6 0xaec07140ad83e6) (w 0x9e12080268197 0x262066c2b70a9d 0x72c29d40cf86f6 0x38e15a827281bb)) (q (w 0x1762040c2d50101 0x6dc0d681470042 0x19440338073091a 0x167c1d2807509ae) (w 0xad413182d50102 0x19e111853a8043 0xd5a039c1890a75 0x4289408185ca))) (q (q (w 0x42a440e78a2a 0x144a07ac55701e7 0x155a07bc2b50576 0x17d402a40038006) (w 0xca418a804a80ab 0x3e615a82630097 0x119207ec1b30875 0x15619482c100aa)) (q (w 0xca42c885950601 0x43e23f853a8207 0x212089c3df0a25 0xc2042c2ab074e) (w 0x12a018c32903da 0x134424f82ff06e6 0x3261d280c88097 0x2d208bc1b50c35)))))) (q (q (q (q (q (w 0x81a025c3290096 0x12c422b824b045e 0xf4c0d3861c816b 0x7b42c880310126) (w 0xc540254031862a 0x40c248404b83da 0x15618a80548127 0x14ea00bc0170a75)) (q (w 0x20c29d408f811e 0x40e0ba853a8107 0x46e23c84d50bed 0xb0408d842d0171) (w 0x4760e0853a8173 0x14ea082c1050a75 0x43429d4121830e 0x49e0c2853a821b))) (q (q (w 0x14ea045c08b0a75 0x23429d412b8302 0x1f603e853a811b 0x14ea03cc0790a75) (w 0x21c29d407f80fe 0x246048853a810f 0x14ea096c3910a75 0xe6c29d4131872e)) (q (w 0x4ee1cc853a826b 0x14ea084c1090a75 0x42c29d413d82e2 0x5060e1853a8217) (w 0x14ea0a1c5f90a75 0x6ec29d404d809a 0x51e2ef853a828b 0x14ea0a4c6350a75)))) (q (q (q (w 0x179429d414d8bb6 0x54e317853a82a3 0x14ea0a7c14f0a75 0x131c29d41558c46) (w 0x56616c853a82af 0x14ea0adc63f0a75 0x8ec29d415d8972 0x596334853a82c7)) (q (w 0x14ea0b3c6630a75 0x199429d41718cce 0x5de0c1853a82eb 0x14ea03bc0770a75) (w 0x192429d415f82be 0x5f6325853a82f7 0x14ea0bfc3e50a75 0xd3429d405d80ba))) (q (q (w 0x60e1dd853a8303 0x14ea0c2c31b0a75 0x1ac29d40c38186 0x7600e853a80d7) (w 0x14ea037c06f0a75 0x26429d40a98152 0x61e1ef853a8133 0x14ea008c0110a75)) (q (w 0x19429d41898ce6 0x33e067853a80cb 0x14ea089c1130a75 0x60c03940318062) (w 0x3f60d580fc8327 0x147a007c00f0af1 0x16f40b240e781ce 0x68e04c819f827a))))) (q (q (q (q (w 0x286050806102e9 0x11a0bac19d0319 0x4240c4404784aa 0x46402181908313) (w 0x3342904191822a 0x40c09040cd81ee 0x125c2a8410380f2 0x17442e784bf0ae6)) (q (w 0x145c06984ee834b 0x54a069c0d70a56 0x57c29640d7823a 0x49c035813b0a4e) (w 0x20c0a4813d01ae 0x14cc096809881af 0x5ec041857901ae 0x35e1e68149030a))) (q (q (w 0x37c06b814905d5 0x5fc0c940d781d2 0x414024411d89ee 0xd40c581d902d2) (w 0x36c271811d022a 0x4f40a484f901aa 0x2c1478514806b 0x14a2024c5130a2e)) (q (w 0x14ac293800b051e 0x30c189804901aa 0x5a4082811f02ce 0x54c01d813d0246) (w 0x12601a814901ae 0x21e068808703ed 0x60c096813501cd 0x34a06bc0730132)))) (q (q (q (w 0x1e40c180d7051e 0x524043800700e6 0x35427340d380ce 0x52402480d301ca) (w 0x42994035806a 0x143a024c5290a4e 0xd407080d90292 0x43403e8006806b)) (q (w 0x63c0a98183022a 0xd609e803500e6 0xa3c07380d50091 0x13aa024c2950532) (w 0x34e27684f50002 0xaa011c13d0045 0x39c07280d3008a 0x8c05282990116))) (q (q (w 0x344002828f03fe 0x59405240058092 0x39432780d28057 0xa5414c828f01ce) (w 0x124002802b0146 0xdc037400581a2 0x1404180cf0406 0xde0eb80728057)) (q (w 0x149c29482830015 0xec06980db0a66 0xa5414c802b02e2 0x2940028083051e) (w 0x1606880050106 0x1a005c66b0135 0x33c011c0230406 0x542015c083014a))))))) (q (q (q (q (q (q (w 0x193c2774045825a 0x21c015851701ca 0xd92015c00501a2 0x4f4295802b00f2) (w 0x146a015c087000a 0x14a024c0e90106 0xac02480ef01d2 0x178c011800a80a7)) (q (w 0x12405280cf00a6 0x21c00280d10056 0x145c04185e28047 0x2fc06a80df0016) (w 0x1606880050046 0x2f2005c01b03ad 0x1f4236401b800a 0x8e022818f011a))) (q (q (w 0xd409e80eb09ea 0x4540bf402b8036 0x1162848045031e 0x1401a813d0056) (w 0x112015c01b0166 0x2cc0028035027a 0x4f401140458036 0x1740034023806a)) (q (w 0x76c0eb8145021a 0x2c039403580e6 0x3640118533006a 0x2e00d802b008a) (w 0x53400dc1050285 0x1600285048047 0x2c00280e10a35 0x2e0ad8112800b)))) (q (q (q (w 0x3a015c3eb0101 0x840074035822e 0x1160bc82c48043 0x17a024c13d00d5) (w 0x5ac08f4053815e 0x17e0cf817080bb 0xda035c10502a5 0x10c08c4037820a)) (q (w 0xcd41b5406f8316 0x4c01e4081863e 0x53c0118152810f 0x50400d40238262) (w 0x4ec2b5401b8262 0x8c2bc815f0346 0x26e2a480bd032e 0x41403280c30a2d))) (q (q (w 0x17c0a9814f0abe 0x2f40cb80230af2 0x1b2011c09b0a8a 0xa3c05e405f827e) (w 0x152401180010aae 0x176082805c8047 0x169c2ca85ff01c5 0xa44282406d856a)) (q (w 0x28e15a85488137 0x2962bf82b50a95 0x15aa051c0a30af1 0x12c2a440af862a) (w 0x15da025c57b0ad6 0x5205fc05b0522 0x41c08f830d004a 0x56091816b066a))))) (q (q (q (q (w 0x16542c986530779 0x963238491091e 0x1522019c03b0065 0x2fc2ab403b852e) (w 0x954306803a81a7 0x15d42bb805b01a6 0x152201dc5610a36 0x15da02dc00f0526)) (q (w 0xee0ca803b025e 0xd62a480350af5 0x34e2bb819502c1 0x155c06ac00f0a91) (w 0x152206bc0d3017e 0xe8a06cc56101f2 0x17a06dc3cd07ee 0xb3c16b852f01e2))) (q (q (w 0x164c0f5827c80bf 0x124424780570816 0x11c012808500c6 0xc8406d857b00be) (w 0x36412a856b071a 0x28c2a486210a0a 0x34c1db803b0aee 0x155c2b080d70362)) (q (w 0x1522012c0bf032a 0x942ba403b81a6 0xca012c5770296 0x13c400681d702da) (w 0x7c06880ef0a5e 0x197c00a857b0042 0x155c01d800f04da 0x9419182ef017e)))) (q (q (q (w 0x7e2bb81950a0a 0x5cc33a816f0a5d 0x102c1d284910af6 0x7c2b581ed0176) (w 0x9419182b504c6 0xec00781b10aee 0x4ca00fc0bf0aae 0x7c027402187e6)) (q (w 0x15e200fc577032a 0x65c00f40038006 0x63408881e0803f 0x5e413583b300a6) (w 0x4403f8006804b 0x7c09e806702e2 0x4e40aa830a8023 0x42c08f813b026e))) (q (q (w 0x3c2ab4033803e 0x11e00f81208077 0x1ca027c01f0219 0x7c0934053803e) (w 0x17e00f812a80af 0x1e2031c01f011d 0x7c03f4073803e 0x1fe00f809080f3)) (q (w 0x4b2042c01f0335 0x7c098408f803e 0x2ee00f81348123 0x4f205fc01f0275) (w 0x7c02640d1803e 0x34e00f8144809b 0x43a06bc01f028d 0x7c0a640d9803e)))))) (q (q (q (q (q (w 0x37e00f814e81b7 0x372070c01f02ad 0x7c0ac40dd803e 0x5e00f801681c7) (w 0x58a072c01f02b9 0x7c0bb40e7803e 0x1de00f807681d3 0x542075c01f02f9)) (q (w 0x7c06140ef803e 0x7600f801c8187 0x262054c01f0151 0x7c0324099803e) (w 0x33e00f80ce80cb 0x1f2005c01f0015 0x7c041407d803e 0x22e00f808a8107))) (q (q (w 0xc2078c01f030d 0x7c0464031803e 0x28600f80a0811b 0x42207cc01f0215) (w 0x7c0024107803e 0x41600f8104800b 0x602081c01f0205 0x7c0b84109803e)) (q (w 0x12600f80488217 0x6a086c01f0311 0x7c02e401b803e 0x1ae00f806a80bb) (w 0x19a01bc01f006d 0x4414e401f803e 0x36c088818e80cf 0x43e08480d10af2)))) (q (q (q (w 0x54094819d00a5 0x1dc08180068227 0x141403bc0f9017e 0x197c0894103803e) (w 0x32400685268227 0x151400a855101ee 0x6642a6828d0cbe 0x2c05980ab0022)) (q (w 0x42c07c831f0322 0x14a00ac3b70212 0x3dc16a84c9039a 0x8432f85450aa2) (w 0x542a181990a9a 0xc7c0c8800b0166 0x42c07c80110a96 0x40c08780050212))) (q (q (w 0x560cc81028017 0xfd429980810019 0x4441db83cd0192 0x42407c831f00de) (w 0x282006c56501a2 0x304053802f805e 0xa8c231800d05c6 0x2dc1238231043e)) (q (w 0x124421680cb0b66 0x1b405c811b0846 0x69c2b2851f056a 0x40c002810b00c2) (w 0x9ec00a810f0016 0xc7c037811101a6 0x44c08480d101f2 0x4418f806f0222))))) (q (q (q (q (w 0x3608480f901a2 0x304053802f08c5 0x92405b85310546 0x32c2d985a500e2) (w 0x108c24883f7085a 0xc8406c851d0236 0x15f407880a500da 0x344008800d0ac6)) (q (w 0x18408481a701f2 0x40c1db80050216 0x7c00a810f0016 0xd4c0ba8128801b) (w 0x13442d7827703d2 0x42c03081a70996 0x444069851f0582 0x34407c831f00de))) (q (q (w 0x97c043402f8212 0xfac015808100ba 0x15f418f802f0b06 0x42c00f800d051a) (w 0x2c081809f021e 0x27c033400d802a 0x1a015c103001a 0x42c06880e700fa)) (q (w 0x5600a8576805f 0x3c413180b10a39 0xfa40c885590b02 0xac00a83210042) (w 0x2fc087800b001a 0x42c030810901f2 0x3600885488017 0x15da010c0df01b5)))) (q (q (q (w 0x1b4044402b8332 0xdbc106405d856a 0x1b62d385950c2a 0xf4013802d00a1) (w 0xf5c01982850026 0x42402980fb0086 0xe0c06c801f00ee 0x4405f810b0032)) (q (w 0x2e401f80f90642 0x3fc087805d0a2e 0x44406d83f70b4a 0x5419080d900de) (w 0x69c07c80d1001a 0xd3c08580610212 0xbc03b80050016 0xa3400a400b803e))) (q (q (w 0x1dc033800b8016 0x42407c83210322 0xd428d400d802a 0x341f481030aae) (w 0x541908191005e 0x3e400880bf0016 0x434003400b8212 0x684072801f001b)) (q (w 0x37c0928129033a 0x2f41e6801180a6 0x1e403f80068027 0x2ec00f8099002b) (w 0x33404b81a48033 0x6c23580c30a9e 0x75c00580df020a 0x6405e83cd00a6)))))))) (q (q (q (q (q (q (w 0x41c02340138026 0x262013c0bb00fe 0x7c013800700f2 0x344009854d0176) (w 0x642a240138aae 0x34c00640138026 0x37c04180cf008a 0x7c1e680bd00a6)) (q (w 0x6840828128801b 0x1c03980e500be 0x3340d2402d821a 0xb40d380db0af2) (w 0x2f402980df0082 0x9b41e6801f001a 0x13c0eb400d8016 0x344070818d000e))) (q (q (w 0x34009402f803e 0x145c0328578801b 0x7c01680d301b6 0x140406f80530abe) (w 0x4c00681990016 0x17a006c5570aee 0x2a4003807f020e 0x7c07880ee8027)) (q (w 0xb600683cd011e 0x23c1e6806301dd 0xd601b804c8067 0x25416984450109) (w 0x27428184f7015a 0x2c00283a5073a 0x67401c8028806f 0xa141c4805301d6)))) (q (q (q (w 0xb3c2968261006a 0x34404a80c90162 0xf342a3851900d2 0xe9406682fd011e) (w 0x25428d40298016 0xe603d84ca806b 0xa42a485f30a36 0xa442bc80cd006e)) (q (w 0xa6016800d0512 0xde0c781150029 0xe2014c0290aad 0x145c01cc1b50582) (w 0xa442a28501005a 0x342a9855f0512 0xa601485790016 0x155a01ec00b0ad5))) (q (q (w 0x170a01fc00d0136 0x146c2a482b700d2 0xfc076857504aa 0xa400c803d0cfa) (w 0x362b0802d001a 0x122001c27b0005 0xc284854d0042 0xe0068579001e)) (q (w 0x146c06880df01c5 0x3e1d282d5012a 0x28c26481e300e9 0xa600283b705aa) (w 0xe0068003001e 0x3e13d809f053d 0x44408a80db0025 0xc007800c8027))))) (q (q (q (q (w 0x3e33e85788007 0x4e0688013031d 0x3e001800f0afe 0x3c2bc867d0a95) (w 0xc006827b0076 0xb540198034801f 0x3c001800d074a 0xa6014800c805b)) (q (w 0x15e2007c00f005a 0x69c04940138026 0x2bc02b810105ee 0x18c06880e904aa) (w 0xf407680950a36 0x5841d2808f05aa 0x3c00680130016 0x35400640038006))) (q (q (w 0xc014400d8006 0x3ba001c561001a 0x3606880bb006e 0x2f4007c28f0005) (w 0xa600585550027 0x1554014828d0add 0x140a014c00b0006 0xc0008547052a)) (q (w 0x60cc800b0052 0xa61f9832301b1 0xc2b680010ade 0x16433f40018016) (w 0x6c00b800704d6 0x2c04880d1003e 0x3c40128006802f 0x37c069401b803e)))) (q (q (q (w 0x6c083808d00be 0x44282401b879a 0x8400b4011879a 0x1ec1de40178af2) (w 0x642a681b50582 0x66400b83a50a3e 0x46000801b0022 0x5c2a680390a3d)) (q (w 0x4c2848287005e 0xc0008011051e 0x600180290aae 0x3e000800f0ab1) (w 0x400781990a0d 0x3c146857c801f 0x600180010ab2 0x32007c0610189))) (q (q (w 0x3cc0004011879a 0xc01480110aee 0xa3c28240018aea 0xaa009c5570006) (w 0x4c2ab8003051a 0x2f414a80028027 0x15dc009827b01ea 0x4c02d8002802f)) (q (w 0x3c06b4003802e 0x185c26881010b5e 0x84c00480fd03aa 0x2bc15780b50962) (w 0xca40f68031018e 0xe941e6856b0096 0x152413180010006 0x2c00980170022)))))) (q (q (q (w 0x1c06e82688003 0x141404580988007 0x8c2bd40078176 0x1632003c001000e) (w 0xa004c0d103ba 0x1a001c0bb002a 0x16f400140078332 0x24068802701c6)) (q (w 0x1e00385768007 0x95415a806d0b55 0x2c2b6855f0a32 0x34c035804c801f) (w 0x1542004c009000e 0x1372006c001001a 0x152c2a38097019a 0x19dc00180090a9e))) (q (q (w 0xbf4047800d003a 0x460058005000e 0x15d2000c0010af5 0x1c000808f0cee) (w 0x3c03080988027 0x95417c84910062 0x2406685790026 0x9b4000801d0cee)) (q (w 0x1404782ef0022 0xc2a44005800e 0xe00582fd001a 0x141401e80550a35) (w 0x15e400985610532 0xc000801d0012 0x7000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2715732 : (runProg 5 (evenMask 217) (s2715732,get4 s2715732 0) p2715732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h51 h58 h59 h64 h75 h81 h91 h96 h108 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4003 u51 51) u115 115)
  have u84 := (R (R (R Z4027 u20 20) u51 51) u115 115)
  have u32 := (R (R (R Z4072 u51 51) u96 96) u115 115)
  have u33 := (R (R Z4089 u51 51) u115 115)
  have u97 := (R (R Z4090 u51 51) u115 115)
  have u53 := (R (R Z4148 u51 51) u115 115)
  have u117 := (R (R Z4149 u51 51) u115 115)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1814 u97 97) u100 100) u115 115),Z3322,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z496,(R (R Z2194 u44 44) u59 59),Z3721,Z496⟩,⟨Z883,(R Z2563 u58 58),Z3931,Z883⟩,⟨(R Z1335 u92 92),(R u121 Z2941 121),Z4164,(R Z1335 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1910 37),Z3430,(R u1 Z103 1)⟩,⟨(R Z587 u44 44),(R u37 Z2284 37),Z3780,(R Z587 u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u84 Z2688 84),Z3959,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1487 85),(R u108 Z3095 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1997 101),Z3564,(R Z270 u5 5)⟩,⟨Z737,Z2348,Z3861,Z737⟩,⟨(R u85 Z1111 85),Z2814,Z4049,(R u85 Z1111 85)⟩,⟨Z1543,Z3199,Z1543,Z1543⟩⟩,⟨⟨Z459,Z2064,Z3663,Z459⟩,⟨(R u32 Z789 32),Z2401,Z3886,(R u32 Z789 32)⟩,⟨(R u32 Z1202 32),Z2886,(R (R Z4134 u51 51) u115 115),(R u32 Z1202 32)⟩,⟨(R Z1603 u96 96),Z3291,(R Z1603 u96 96),(R Z1603 u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R (R u36 Z1840 36) u44 44),Z3328,Z35⟩,⟨Z500,(R u108 Z2252 108),Z3746,Z500⟩,⟨(R u84 Z923 84),Z2586,Z3937,(R u84 Z923 84)⟩,⟨(R Z1340 u92 92),(R (R u121 Z2945 121) u123 123),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1932 101),Z3447,(R u65 Z130 65)⟩,⟨(R Z643 u5 5),Z2330,Z3821,(R Z643 u5 5)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2764,Z3971,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1501 32),(R u57 Z3112 57),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z335,(R u36 Z2016 36),Z3614,Z335⟩,⟨(R Z771 u75 75),Z2361,Z3868,(R Z771 u75 75)⟩,⟨(R u21 Z1145 21),Z2842,(R (R Z4117 u51 51) u115 115),(R u21 Z1145 21)⟩,⟨(R Z1547 u96 96),Z3207,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z472,(R u121 Z2100 121),Z3670,Z472⟩,⟨(R u32 Z793 32),Z2428,Z3901,(R u32 Z793 32)⟩,⟨(R u84 Z1220 84),Z2910,Z4140,(R u84 Z1220 84)⟩,⟨Z1712,Z3296,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1875 37),Z3341,(R u1 Z44 1)⟩,⟨Z505,(R u108 Z2259 108),Z3759,Z505⟩,⟨(R u91 (R u84 Z967 84) 91),Z2593,Z3944,(R u91 (R u84 Z967 84) 91)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u121 Z2976 121),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u36 Z156 36),(R u37 Z1960 37),Z3467,(R u36 Z156 36)⟩,⟨(R Z669 u69 69),Z2336,Z3827,(R Z669 u69 69)⟩,⟨(R u21 Z1080 21),(R Z2778 u53 53),Z3977,(R u21 Z1080 21)⟩,⟨(R u32 Z1513 32),(R u121 Z3138 121),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z403,(R u36 Z2022 36),Z3619,Z403⟩,⟨Z777,Z2383,Z3876,Z777⟩,⟨(R u85 Z1167 85),Z2862,Z4123,(R u85 Z1167 85)⟩,⟨(R u32 Z1562 32),(R (R Z3233 u59 59) u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z478,(R (R Z2138 u44 44) u58 58),Z3708,Z478⟩,⟨Z804,(R (R Z2456 u44 44) u64 64),(R (R Z3911 u51 51) u115 115),Z804⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u57 Z2925 57),Z4146,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u36 Z1728 36),Z3304,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1895 101),Z3424,(R u65 Z70 65)⟩,⟨Z530,(R u108 Z2268 108),Z3764,Z530⟩,⟨(R (R u84 Z1037 84) u92 92),(R u36 Z2664 36),Z3953,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R u121 Z2981 121),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩⟩,⟨⟨(R u84 Z181 84),(R u37 Z1974 37),Z3524,(R u84 Z181 84)⟩,⟨Z697,Z2343,Z3854,Z697⟩,⟨(R u85 Z1106 85),Z2797,Z4041,(R u85 Z1106 85)⟩,⟨Z1519,(R (R Z3179 u58 58) u64 64),Z1519,Z1519⟩⟩,⟨⟨(R u1 Z411 1),(R u36 Z2030 36),Z3654,(R u1 Z411 1)⟩,⟨(R u32 Z783 32),Z2390,Z3881,(R u32 Z783 32)⟩,⟨(R u85 Z1171 85),(R Z2880 u64 64),Z4129,(R u85 Z1171 85)⟩,⟨(R u91 Z1592 91),(R Z3259 u123 123),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨Z488,Z2168,Z3715,Z488⟩,⟨Z810,(R (R Z2461 u44 44) u64 64),Z3919,Z810⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u121 Z2932 121),(R (R Z4152 u51 51) u115 115),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z1761 u97 97) u100 100),Z3317,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1819 36),Z3325,(R u65 Z19 65)⟩,⟨Z497,(R (R Z2195 u44 44) u59 59),Z3722,Z497⟩,⟨Z901,(R Z2565 u58 58),Z3932,Z901⟩,⟨(R Z1336 u92 92),(R u121 Z2942 121),Z4166,(R Z1336 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1911 37),Z3433,(R u65 Z117 65)⟩,⟨(R u108 Z606 108),(R u37 Z2291 37),Z3797,(R u108 Z606 108)⟩,⟨(R u85 Z1060 85),(R u84 Z2691 84),Z3960,(R u85 Z1060 85)⟩,⟨(R u85 Z1488 85),(R (R Z3100 u92 92) u123 123),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z287,(R u101 Z1998 101),Z3569,Z287⟩,⟨Z747,Z2353,Z3862,Z747⟩,⟨(R u21 Z1132 21),Z2815,Z4114,(R u21 Z1132 21)⟩,⟨Z1544,Z3204,Z1544,Z1544⟩⟩,⟨⟨Z465,(R u57 Z2067 57),Z3665,Z465⟩,⟨Z790,Z2408,Z3895,Z790⟩,⟨(R Z1205 u20 20),Z2896,Z4137,(R Z1205 u20 20)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z3292,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u36 Z1842 36) u44 44),Z3331,(R u1 Z36 1)⟩,⟨Z501,(R u108 Z2253 108),Z3752,Z501⟩,⟨(R u84 Z924 84),Z2589,Z3938,(R u84 Z924 84)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R u121 Z2973 121),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨(R Z139 u75 75),(R u101 Z1937 101),Z3449,(R Z139 u75 75)⟩,⟨Z645,Z2332,Z3822,Z645⟩,⟨Z1076,Z2765,Z3972,Z1076⟩,⟨(R u32 Z1504 32),(R u57 Z3117 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z344,(R u36 Z2017 36),Z3615,Z344⟩,⟨(R Z772 u75 75),Z2369,Z3873,(R Z772 u75 75)⟩,⟨(R u85 Z1156 85),(R (R Z2855 u115 115) u117 117),Z4120,(R u85 Z1156 85)⟩,⟨(R Z1550 u96 96),Z3209,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨Z475,(R u121 Z2106 121),Z3672,Z475⟩,⟨(R u32 Z794 32),Z2429,Z3907,(R u32 Z794 32)⟩,⟨(R u84 Z1221 84),Z2911,(R (R Z4141 u51 51) u115 115),(R u84 Z1221 84)⟩,⟨(R u36 Z1723 36),Z3298,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3372,(R u65 Z63 65)⟩,⟨Z507,(R u108 Z2261 108),Z3760,Z507⟩,⟨(R u84 Z968 84),Z2647,Z3950,(R u84 Z968 84)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u121 Z2977 121),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1961 37),Z3519,(R u36 Z159 36)⟩,⟨Z671,Z2340,Z3829,Z671⟩,⟨(R u21 Z1086 21),Z2790,Z3978,(R u21 Z1086 21)⟩,⟨(R u32 Z1515 32),(R u121 Z3144 121),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z404,Z2025,Z3620,Z404⟩,⟨Z779,Z2385,Z3878,Z779⟩,⟨(R u85 Z1168 85),Z2866,Z4124,(R u85 Z1168 85)⟩,⟨(R u32 Z1563 32),(R (R Z3234 u59 59) u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨Z479,(R (R Z2140 u44 44) u58 58),Z3710,Z479⟩,⟨Z805,(R (R Z2458 u44 44) u64 64),Z3914,Z805⟩,⟨(R u121 Z1268 121),(R u57 Z2926 57),Z4147,(R u121 Z1268 121)⟩,⟨Z1729,Z3307,Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3425,(R u65 Z71 65)⟩,⟨(R Z533 u27 27),(R u108 (R Z2270 u100 100) 108),Z3773,(R Z533 u27 27)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z2669 u20 20) u51 51),(R (R Z3954 u51 51) u115 115),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u28 (R (R Z1418 u20 20) u27 27) 28),(R u121 Z2982 121),(R u28 (R (R Z1418 u20 20) u27 27) 28),(R u28 (R (R Z1418 u20 20) u27 27) 28)⟩⟩,⟨⟨(R u84 Z184 84),Z1983,Z3525,(R u84 Z184 84)⟩,⟨Z719,Z2345,Z3858,Z719⟩,⟨(R u85 Z1107 85),(R Z2802 u117 117),(R (R Z4043 u51 51) u115 115),(R u85 Z1107 85)⟩,⟨Z1532,(R (R Z3180 u58 58) u64 64),Z1532,Z1532⟩⟩,⟨⟨(R u1 Z417 1),Z2031,Z3656,(R u1 Z417 1)⟩,⟨(R u32 Z785 32),Z2392,Z3882,(R u32 Z785 32)⟩,⟨Z1182,(R Z2881 u64 64),Z4130,Z1182⟩,⟨(R u91 Z1596 91),(R Z3260 u123 123),(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨Z489,Z2170,Z3716,Z489⟩,⟨Z814,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3923,Z814⟩,⟨(R u121 Z1280 121),(R u121 Z2933 121),(R (R Z4153 u51 51) u115 115),(R u121 Z1280 121)⟩,⟨(R u36 Z1770 36),Z3318,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u36 Z1821 36),Z3326,(R u65 Z25 65)⟩,⟨Z498,(R (R Z2222 u75 75) u123 123),Z3724,Z498⟩,⟨(R u84 Z920 84),(R Z2567 u58 58),(R (R Z3933 u51 51) u115 115),(R u84 Z920 84)⟩,⟨(R Z1337 u92 92),(R u121 Z2943 121),Z4167,(R Z1337 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u37 Z1915 37),Z3445,(R u65 Z126 65)⟩,⟨(R (R Z612 u75 75) u92 92),(R u101 Z2317 101),Z3816,(R (R Z612 u75 75) u92 92)⟩,⟨(R u85 Z1062 85),(R (R Z2694 u100 100) u115 115),Z3964,(R u85 Z1062 85)⟩,⟨Z1496,(R u57 Z3106 57),Z1496,Z1496⟩⟩,⟨⟨Z331,(R u101 Z2000 101),Z3583,Z331⟩,⟨Z748,Z2354,Z3863,Z748⟩,⟨(R u21 Z1133 21),(R (R Z2829 u51 51) u53 53),Z4115,(R u21 Z1133 21)⟩,⟨Z1545,Z3205,Z1545,Z1545⟩⟩,⟨⟨Z466,(R u57 Z2080 57),Z3666,Z466⟩,⟨(R u32 Z791 32),Z2414,Z3896,(R u32 Z791 32)⟩,⟨(R u84 Z1214 84),Z2908,Z4138,(R u84 Z1214 84)⟩,⟨(R u32 Z1609 32),Z3293,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u36 Z1843 36) u44 44),Z3333,(R u1 Z37 1)⟩,⟨Z502,(R u108 Z2255 108),Z3756,Z502⟩,⟨Z926,Z2590,Z3939,Z926⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u121 Z2974 121),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z141,(R u101 Z1939 101),Z3458,Z141⟩,⟨Z647,Z2333,Z3823,Z647⟩,⟨(R u21 Z1077 21),Z2770,Z3973,(R u21 Z1077 21)⟩,⟨Z1507,(R u57 Z3118 57),Z1507,Z1507⟩⟩,⟨⟨(R Z352 u69 69),Z2019,Z3617,(R Z352 u69 69)⟩,⟨(R Z773 u75 75),Z2374,Z3874,(R Z773 u75 75)⟩,⟨(R u85 Z1157 85),(R (R Z2858 u115 115) u117 117),Z4121,(R u85 Z1157 85)⟩,⟨Z1553,Z3211,Z1553,Z1553⟩⟩,⟨⟨Z476,Z2117,Z3680,Z476⟩,⟨(R u32 Z796 32),Z2430,Z3908,(R u32 Z796 32)⟩,⟨(R u84 Z1227 84),(R u57 Z2923 57),Z4144,(R u84 Z1227 84)⟩,⟨(R u36 Z1726 36),Z3301,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1889 101),Z3412,(R u65 Z65 65)⟩,⟨Z519,(R u108 Z2262 108),Z3762,Z519⟩,⟨(R u91 (R u84 Z970 84) 91),(R u36 Z2659 36),Z3951,(R u91 (R u84 Z970 84) 91)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R u121 Z2978 121),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩⟩,⟨⟨(R u84 Z173 84),(R u37 Z1970 37),Z3521,(R u84 Z173 84)⟩,⟨Z678,Z2341,Z3830,Z678⟩,⟨(R u85 Z1103 85),Z2792,Z3979,(R u85 Z1103 85)⟩,⟨(R u32 Z1516 32),(R Z3155 u117 117),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z406,(R u36 Z2028 36),Z3652,Z406⟩,⟨(R u32 Z780 32),Z2388,Z3879,(R u32 Z780 32)⟩,⟨(R u85 Z1169 85),Z2869,Z4125,(R u85 Z1169 85)⟩,⟨Z1569,(R (R Z3236 u59 59) u64 64),Z1569,Z1569⟩⟩,⟨⟨Z480,(R (R Z2141 u44 44) u58 58),Z3712,Z480⟩,⟨Z807,(R Z2459 u64 64),Z3915,Z807⟩,⟨(R u121 Z1271 121),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4150 u51 51) u115 115),(R u121 Z1271 121)⟩,⟨Z1732,(R Z3313 u96 96),Z1732,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u37 Z1907 37),Z3427,(R u1 Z90 1)⟩,⟨(R Z536 u27 27),(R u108 (R Z2271 u100 100) 108),Z3776,(R Z536 u27 27)⟩,⟨(R (R u84 Z1040 84) u92 92),Z2684,Z3957,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u85 Z1475 85),Z3052,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z189 u100 100),(R u101 Z1985 101),Z3546,(R Z189 u100 100)⟩,⟨Z720,Z2346,Z3859,Z720⟩,⟨(R u85 Z1109 85),(R Z2803 u117 117),Z4046,(R u85 Z1109 85)⟩,⟨Z1533,(R (R Z3181 u58 58) u64 64),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z441 65),Z2045,Z3658,(R u65 Z441 65)⟩,⟨Z786,Z2394,Z3883,Z786⟩,⟨(R u32 Z1191 32),(R Z2884 u64 64),Z4131,(R u32 Z1191 32)⟩,⟨(R u91 Z1597 91),(R Z3262 u123 123),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z491,(R (R Z2191 u44 44) u59 59),Z3718,Z491⟩,⟨Z816,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3929,Z816⟩,⟨(R u28 Z1300 28),(R u121 Z2934 121),Z4162,(R u28 Z1300 28)⟩,⟨(R u36 Z1774 36),Z3319,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u36 Z1839 36) u44 44),Z3327,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z499,(R u108 Z2250 108),Z3742,Z499⟩,⟨(R u84 Z922 84),Z2580,Z3936,(R u84 Z922 84)⟩,⟨(R Z1338 u92 92),(R u121 Z2944 121),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),Z1931,Z3446,(R u65 Z127 65)⟩,⟨Z619,Z2329,Z3820,Z619⟩,⟨(R u85 Z1066 85),Z2753,Z3970,(R u85 Z1066 85)⟩,⟨Z1500,(R u57 Z3111 57),Z1500,Z1500⟩⟩,⟨⟨Z334,Z2011,Z3613,Z334⟩,⟨Z749,Z2358,Z3866,Z749⟩,⟨(R u21 Z1144 21),Z2841,Z4116,(R u21 Z1144 21)⟩,⟨Z1546,Z3206,Z1546,Z1546⟩⟩,⟨⟨Z469,(R u121 Z2096 121),Z3668,Z469⟩,⟨Z792,Z2417,Z3897,Z792⟩,⟨(R u84 Z1215 84),Z2909,Z4139,(R u84 Z1215 84)⟩,⟨(R (R u32 Z1630 32) u64 64),Z3295,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u36 Z1844 36) u44 44),Z3337,(R u1 Z43 1)⟩,⟨Z504,(R u108 Z2256 108),Z3758,Z504⟩,⟨Z929,Z2591,Z3940,Z929⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u121 Z2975 121),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u36 Z150 36),(R u37 Z1959 37),Z3460,(R u36 Z150 36)⟩,⟨Z650,Z2335,Z3826,Z650⟩,⟨(R u21 Z1079 21),(R Z2776 u53 53),(R (R Z3974 u51 51) u115 115),(R u21 Z1079 21)⟩,⟨(R u32 Z1511 32),(R u121 Z3132 121),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z400,Z2020,Z3618,Z400⟩,⟨(R Z775 u75 75),Z2382,Z3875,(R Z775 u75 75)⟩,⟨(R u85 Z1166 85),Z2859,Z4122,(R u85 Z1166 85)⟩,⟨(R u32 Z1557 32),(R (R Z3232 u59 59) u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨Z477,Z2135,Z3707,Z477⟩,⟨(R u32 Z797 32),Z2435,Z3909,(R u32 Z797 32)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u57 Z2924 57),Z4145,(R (R Z1256 u17 17) u27 27)⟩,⟨(R u36 Z1727 36),Z3302,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1891 101),Z3420,(R u65 Z69 65)⟩,⟨Z525,(R u108 Z2265 108),Z3763,Z525⟩,⟨(R (R u84 Z1036 84) u92 92),(R u36 Z2661 36),Z3952,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R u121 Z2979 121),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩⟩,⟨⟨(R u84 Z175 84),(R u37 Z1971 37),Z3522,(R u84 Z175 84)⟩,⟨Z694,Z2342,Z3833,Z694⟩,⟨(R u85 Z1104 85),Z2794,Z4039,(R u85 Z1104 85)⟩,⟨Z1518,Z3158,Z1518,Z1518⟩⟩,⟨⟨(R u1 Z408 1),(R u36 Z2029 36),Z3653,(R u1 Z408 1)⟩,⟨Z781,Z2389,Z3880,Z781⟩,⟨(R u85 Z1170 85),Z2875,(R (R Z4126 u51 51) u115 115),(R u85 Z1170 85)⟩,⟨(R u91 Z1591 91),Z3247,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨Z486,(R (R Z2143 u44 44) u58 58),Z3713,Z486⟩,⟨Z808,(R (R Z2460 u44 44) u64 64),Z3918,Z808⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u121 Z2931 121),(R (R Z4151 u51 51) u115 115),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z1760 u97 97) u100 100),(R Z3314 u96 96),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u37 Z1909 37),Z3428,(R u1 Z99 1)⟩,⟨Z565,(R u108 (R Z2274 u100 100) 108),Z3778,Z565⟩,⟨(R (R u84 Z1041 84) u92 92),(R u84 Z2686 84),Z3958,(R (R u84 Z1041 84) u92 92)⟩,⟨(R u85 Z1478 85),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨Z247,(R u101 Z1986 101),Z3555,Z247⟩,⟨Z724,Z2347,Z3860,Z724⟩,⟨(R u85 Z1110 85),Z2806,Z4048,(R u85 Z1110 85)⟩,⟨Z1536,(R (R Z3184 u58 58) u64 64),Z1536,Z1536⟩⟩,⟨⟨(R Z455 u75 75),Z2057,Z3661,(R Z455 u75 75)⟩,⟨(R u32 Z787 32),Z2399,Z3885,(R u32 Z787 32)⟩,⟨(R u32 Z1197 32),(R Z2885 u64 64),Z4133,(R u32 Z1197 32)⟩,⟨(R u91 Z1598 91),(R Z3263 u123 123),(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨Z495,(R (R Z2193 u44 44) u59 59),Z3719,Z495⟩,⟨(R Z826 u96 96),(R Z2562 u58 58),Z3930,(R Z826 u96 96)⟩,⟨(R Z1313 u58 58),(R u121 Z2939 121),Z4163,(R Z1313 u58 58)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z3321,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2715732 ok2715732)
