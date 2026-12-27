import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2733369 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473729) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893777) (lf 4362592315) (lf 123709823778976)) (node (node (lf 92918464454791) (lf 3539315) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 98531217821735768159698950) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 10469859356) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 16040845519) (lf 17114783959)) (node (node (lf 6107389979) (lf 139650862661696) (lf 6107389979) (lf 6107389979)) (lf 101716973658265) (lf 53332555702301) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 1466531) (lf 140200686117039) (lf 130307497435301)) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (lf 483375) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (lf 11879702673) (lf 1008921229322190992) (lf 16980598971)) (node (node (lf 85837127663781805736230924) (lf 17046683715) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107379) (lf 16980353229) (lf 3522841))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (lf 125905424130181) (lf 106115557105825) (lf 9076870068535266394278)) (node (node (lf 113261375774854) (lf 15771762704) (lf 113261375774854) (lf 113261375774854)) (lf 4094009381) (lf 6241755205) (lf 16040927409)) (node (node (lf 5838659591) (lf 13087604776) (lf 5838659591) (lf 5838659591)) (lf 417811) (lf 1761367) (lf 139104999932092)) (node (node (lf 4228079639) (lf 139653010145376) (lf 4228079639) (lf 4228079639)) (lf 35738221977629) (lf 6376087639) (lf 3424553))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (lf 88859811084653856798556166) (lf 1613893) (lf 16712016101)) (node (node (lf 12013707411) (lf 10201423896) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 5436465223) (lf 1666398938913718322)) (node (node (lf 88520954929289) (lf 126455917625396) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 6241869851) (lf 1148555359906676926)) (node (node (lf 4362346521) (lf 17046683755) (lf 4362346521) (lf 4362346521)) (lf 106115557138605) (lf 53332690051153) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 8523358271) (lf 1876069)) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 963883583311200390) (lf 16980484325)) (node (node (lf 12147925139) (lf 11274616867) (lf 12147925139) (lf 12147925139)) (lf 35737416622121) (lf 6510223439) (lf 136905708339384)) (node (node (lf 102265051635858) (lf 15033983072) (lf 102265051635858) (lf 102265051635858)) (lf 136902151184553) (lf 12839492372788972978204) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3277139) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 35738356260913) (lf 1062975421309026468)) (node (node (lf 918828891648401540) (lf 85771570872336) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 1925325) (lf 16040911023)) (node (node (lf 1677910023) (lf 15436374118) (lf 1677910023) (lf 1677910023)) (lf 12953460909) (lf 12470404365078690807826) (lf 9372081034554964132026)) (node (node (lf 121506572230797) (lf 126458199326806) (lf 121506572230797) (lf 121506572230797)) (lf 12819325083) (lf 9298167940976811278492) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (lf 8412526040113757855906) (lf 869299194305052832) (lf 9076870067985174806694)) (node (node (lf 7674566190327676371080) (lf 85772107743256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 14027432133) (lf 130857723298000)) (node (node (lf 117657878806662) (lf 126455112319016) (lf 117657878806662) (lf 117657878806662)) (lf 1482805) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 10551816850932691550222) (lf 16644866148) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 68723839311901) (lf 8523604047) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3178861) (lf 13745036271623) (lf 13745036271623)) (lf 127005338427527) (lf 15369609413) (lf 1117020816129425576)) (node (node (lf 14161240211) (lf 139648178307096) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 6375989319) (lf 2023603)) (node (node (lf 101715094446217) (lf 138550545711156) (lf 101715094446217) (lf 101715094446217)) (lf 846776247694688404) (lf 16846135515) (lf 3187075)) (node (node (lf 6510092321) (lf 139654889193596) (lf 6510092321) (lf 6510092321)) (lf 139101174472877) (lf 1585320401457348640) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (lf 1008894837687255184) (lf 516155) (lf 13134568226422340206628)) (node (node (lf 756688309476966532) (lf 3441021) (lf 756688309476966532) (lf 756688309476966532)) (lf 128105521160329) (lf 7047094281) (lf 16980484269)) (node (node (lf 99516071190661) (lf 12885426211) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 6510223377) (lf 2056315)) (node (node (lf 119859250946194) (lf 15436636262) (lf 119859250946194) (lf 119859250946194)) (lf 1116998273120764072) (lf 16980353243) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 1441187619047604256) (lf 13208364209916567371846)) (node (node (lf 5301739535) (lf 105562780467216) (lf 5301739535) (lf 5301739535)) (lf 1925295) (lf 1794243) (lf 140203773452495)) (node (node (lf 47830433718279) (lf 2031779) (lf 47830433718279) (lf 47830433718279)) (lf 11879653521) (lf 14698602707) (lf 1711436586065690684)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 9224227824150620029082) (lf 6510338139) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3375461) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 565315) (lf 7047274537)) (node (node (lf 7674638256168252833928) (lf 98966247473176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 14832738501) (lf 130857454665904)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387137825643986964) (lf 1108007568553951430) (lf 1720444884026638398)) (node (node (lf 10551960982613844475918) (lf 15772467302) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 68723570745373) (lf 140202833862871) (lf 3309867))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 1035923583015338118) (lf 1630279) (lf 876643)) (node (node (lf 29138736029715) (lf 98966515908636) (lf 29138736029715) (lf 29138736029715)) (lf 7449468943) (lf 7449731087) (lf 1859795)) (node (node (lf 828750302635278484) (lf 117660629778496) (lf 828750302635278484) (lf 828750302635278484)) (lf 170428463464486) (lf 14698569883) (lf 3260675)) (node (lf 53330676293661) (lf 139100905971869) (lf 123710025212065) (lf 3473719)))) (node (node (node (node (lf 872488965) (lf 3539273) (lf 872488965) (lf 872488965)) (lf 417827) (lf 8523341871) (lf 130307766132963)) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (lf 8560118005452542083208) (lf 1477237857751449608) (lf 1957999)) (node (node (lf 10537312389) (lf 1597603) (lf 10537312389) (lf 10537312389)) (lf 106114751783081) (lf 15101206733) (lf 8523833435)) (node (node (lf 51131384569883) (lf 2031683) (lf 51131384569883) (lf 51131384569883)) (lf 1531963) (lf 15101304989) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3178845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 106115691389089) (lf 13208364209366475784230)) (node (node (lf 113811198713999) (lf 123154966773776) (lf 113811198713999) (lf 113811198713999)) (lf 1417261) (lf 5436448837) (lf 16040960233)) (node (node (lf 5838659603) (lf 17046986878) (lf 5838659603) (lf 5838659603)) (lf 434227) (lf 14765670548) (lf 139105067180253)) (node (node (lf 8117288054694580748428) (lf 15033262176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311931) (lf 69825498701903) (lf 3211559))) (node (node (node (lf 10134610055) (lf 3506533) (lf 10134610055) (lf 10134610055)) (lf 6912548903) (lf 1614019) (lf 128108608659625)) (node (node (lf 5570256915) (lf 117657945423896) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 14832738445) (lf 1007667)) (node (node (lf 1261025489527685128) (lf 13087703092) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996995749) (lf 1108007568553853078) (lf 140203773386943)) (node (node (lf 2214830097) (lf 2031723) (lf 2214830097) (lf 2214830097)) (lf 139101174472891) (lf 1008928926708973774) (lf 3244337))) (node (node (node (lf 1677860873) (lf 3359091) (lf 1677860873) (lf 1677860873)) (lf 26940786647049) (lf 5839052807) (lf 1925347)) (node (node (lf 29138736029701) (lf 117658213859356) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 14027448463) (lf 17114800375)) (node (node (lf 1269787) (lf 12885778496) (lf 1269787) (lf 1269787)) (lf 1396149972701069334) (lf 68725987057755) (lf 3416479)) (node (lf 53330676293649) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 69823350956091) (lf 6913040483)) (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (lf 92919941079177) (lf 127008023109831) (lf 68726792233005)) (node (node (lf 99516071190675) (lf 16644276252) (lf 99516071190675) (lf 99516071190675)) (lf 16040452239) (lf 14966972559) (lf 16577781975)) (node (node (lf 10404369013426366930962) (lf 14362001475) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614280873) (lf 68725987057693) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 1859747) (lf 105565935583406) (lf 1062977070778040516)) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609442) (lf 1695949) (lf 13503584176538449985582)) (node (node (lf 1677910035) (lf 15301640227) (lf 1677910035) (lf 1677910035)) (lf 106114751766697) (lf 1728595) (lf 17114816731)) (node (node (lf 88521223397525) (lf 17047249022) (lf 88521223397525) (lf 88521223397525)) (lf 12685107355) (lf 14832738461) (lf 3244315))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (lf 125906229502117) (lf 7121298999747529801888) (lf 8781695141208057757862)) (node (node (lf 82209907429036952849072136) (lf 16644177936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315234853) (lf 7315497029) (lf 15906709713)) (node (node (lf 118207768879251) (lf 117659019165736) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 1540282755446358086) (lf 1139548160517701820)) (node (node (lf 6375858203) (lf 126459138850916) (lf 6375858203) (lf 6375858203)) (lf 68723839311925) (lf 8523604059) (lf 3457321))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 96218610196615) (lf 6778626117) (lf 15638241449)) (node (node (lf 10403111059) (lf 15771828248) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 6376005711) (lf 2056439)) (node (node (lf 101715631349911) (lf 12080472116) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163571364) (lf 6376087635) (lf 1148553160883421374)) (node (node (lf 6509830169) (lf 17047576702) (lf 6509830169) (lf 6509830169)) (lf 106115557138589) (lf 53332689952801) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 4362592303) (lf 55531981545509)) (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289445) (lf 1035941177349128326) (lf 15906676941)) (node (node (lf 86321931657349) (lf 11275624488) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 6510223437) (lf 16712122552)) (node (node (lf 119857237680274) (lf 15301640259) (lf 119857237680274) (lf 119857237680274)) (lf 136902151184537) (lf 15101305051) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 11806208975238779502624) (lf 1062977070777794724)) (node (node (lf 918828892453707908) (lf 10939924496) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925293) (lf 1695939) (lf 17114718415)) (node (node (lf 204823) (lf 1335403) (lf 204823) (lf 204823)) (lf 11879686289) (lf 1761491) (lf 2072701)) (node (node (lf 121508719730843) (lf 14362173526) (lf 121508719730843) (lf 121508719730843)) (lf 16845889723) (lf 1826911) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (lf 8412490009117514285188) (lf 869299194036617376) (lf 1908841)) (node (node (lf 7674638247921714299016) (lf 10200834072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 14832771277) (lf 130857723297968)) (node (node (lf 1253401) (lf 11275165736) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 12617996332616565440534) (lf 1720444884832075870)) (node (node (lf 10551960966120767406094) (lf 138553766936676) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 33538661785629) (lf 123710025195735) (lf 3195179))) (node (node (node (lf 22541666164743) (lf 3309933) (lf 22541666164743) (lf 22541666164743)) (lf 783718705347707014) (lf 13758931077) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 10469269532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 7449731143) (lf 2056419)) (node (node (lf 101715631349897) (lf 139650057355316) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163456660) (lf 14832853147) (lf 3195139)) (node (lf 35736342732825) (lf 139101174472861) (lf 12986944728738600452128) (lf 3359031)))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (lf 1008911880453062800) (lf 8523341883) (lf 13134550210374361710628)) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 1477237857751449668) (lf 15906480301)) (node (node (lf 10268876933) (lf 12886237248) (lf 10268876933) (lf 10268876933)) (lf 11215908654132681343016) (lf 15101206735) (lf 8523849851)) (node (node (lf 1286173) (lf 876611) (lf 1286173) (lf 1286173)) (lf 1116998273120764056) (lf 14832853149) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 1441187618913386528) (lf 13208364209916567371814)) (node (node (lf 9961593105863934074886) (lf 9664225296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532067) (lf 1925339) (lf 140203773452463)) (node (node (lf 5838675991) (lf 16912449571) (lf 5838675991) (lf 5838675991)) (lf 12953460881) (lf 14430134419) (lf 1711436586065559612)) (node (node (lf 121508719730837) (lf 139652339056726) (lf 121508719730837) (lf 121508719730837)) (lf 1548349) (lf 53332690001999) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (lf 3154452519) (lf 581699) (lf 7047258153)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 15906480325) (lf 129757943038128)) (node (node (lf 10330320810210796666888) (lf 139649252048936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363464594523139899412) (lf 999917328870719638) (lf 14093884496544365527102)) (node (node (lf 10551960982613441822734) (lf 16644882534) (lf 10551960982613441822734) (lf 10551960982613441822734)) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3326251))) (node (node (node (lf 1677795333) (lf 3309935) (lf 1677795333) (lf 1677795333)) (lf 1384489) (lf 5839118407) (lf 1007723)) (node (node (lf 29139004465171) (lf 105563585773596) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 14027448519) (lf 1859763)) (node (node (lf 828746454143238280) (lf 123158187999296) (lf 828746454143238280) (lf 828746454143238280)) (lf 170428463464470) (lf 16846119067) (lf 3293443)) (node (lf 35736342700049) (lf 139100905906333) (lf 123710025113761) (lf 3506487)))) (node (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (lf 811043) (lf 1040447) (lf 130307766132933)) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123400) (lf 1477237857751433224) (lf 69826438291535)) (node (node (lf 12147990677) (lf 14362001443) (lf 12147990677) (lf 12147990677)) (lf 11879702697) (lf 123709085556881) (lf 8523833403)) (node (node (lf 51129505521685) (lf 2031811) (lf 51129505521685) (lf 51129505521685)) (lf 4228358203) (lf 139103322218701) (lf 3424537))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 106115691323553) (lf 131407277777095)) (node (node (lf 113811198697607) (lf 125353990062096) (lf 113811198697607) (lf 113811198697607)) (lf 3288703013) (lf 6241787981) (lf 16040960209)) (node (node (lf 188423) (lf 98967321215016) (lf 188423) (lf 188423)) (lf 3959857203) (lf 14094467220) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 15772418144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 6510338127) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (lf 56627600613383) (lf 1630403) (lf 16712016103)) (node (node (lf 82814444134824463330082835) (lf 123155503644696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218125) (lf 15906480269) (lf 811091)) (node (node (lf 1261025489527668744) (lf 117659824472116) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916265447589) (lf 9076798001593970114710) (lf 1148555360443678942)) (node (node (lf 4362346525) (lf 2031851) (lf 4362346525) (lf 4362346525)) (lf 103916399665309) (lf 1144037465621479630) (lf 3309873))) (node (node (node (lf 2751602697) (lf 3391859) (lf 2751602697) (lf 2751602697)) (lf 10920940892388331929636) (lf 6912794631) (lf 2056427)) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (lf 11745419407) (lf 14966972615) (lf 16712130791)) (node (node (lf 1946378259) (lf 15772155968) (lf 1946378259) (lf 1946378259)) (lf 106115288703145) (lf 53332555816989) (lf 3449251)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 123709958095008) (lf 3375425))))) (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 4362592303) (lf 15504023779)) (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (lf 128104447402149) (lf 118211393151111) (lf 13429720636300764741676)) (node (node (lf 10268876947) (lf 138548935098396) (lf 10268876947) (lf 10268876947)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 136905775456441)) (node (node (lf 102814874558611) (lf 14362894422) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 68725718491165) (lf 3383707))) (node (node (node (lf 78582687194285503361908741) (lf 3342667) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1351717) (lf 139650796044462) (lf 1062977070778040484)) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (lf 1433773) (lf 1679555) (lf 17114718439)) (node (node (lf 1677910035) (lf 15302156388) (lf 1677910035) (lf 1677910035)) (lf 11879686313) (lf 6107619411) (lf 17114816699)) (node (node (lf 121506840682651) (lf 123159664394326) (lf 121506840682651) (lf 121506840682651)) (lf 16845873339) (lf 16980353181) (lf 3391773))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (lf 125906229436549) (lf 869299194305118384) (lf 9076843046387410583718)) (node (node (lf 97317584773257) (lf 138548129792016) (lf 97317584773257) (lf 97317584773257)) (lf 7315365933) (lf 7315628109) (lf 15906709681)) (node (node (lf 118207768879239) (lf 123156577386536) (lf 118207768879239) (lf 118207768879239)) (lf 12148170899) (lf 1540282755446358038) (lf 139104060407996)) (node (node (lf 6375858199) (lf 15301697636) (lf 6375858199) (lf 6375858199)) (lf 35738221912093) (lf 6376054863) (lf 3506473))) (node (node (node (lf 7305658333200028598407) (lf 3506535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338443943) (lf 6778560517) (lf 136904835899561)) (node (node (lf 12013723795) (lf 16644243480) (lf 12013723795) (lf 12013723795)) (lf 3288719375) (lf 7449747535) (lf 2023651)) (node (node (lf 88520954912905) (lf 15772057652) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163571348) (lf 104576584825608357357961242) (lf 9408965512754617893054)) (node (node (lf 4362346513) (lf 16913465468) (lf 4362346513) (lf 4362346513)) (lf 139101174472885) (lf 1585320401457348688) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (lf 123708011454609) (lf 69823350956079) (lf 59930162274341)) (node (node (lf 684626317392527492) (lf 3391869) (lf 684626317392527492) (lf 684626317392527492)) (lf 128105521160357) (lf 4765294601) (lf 15906676909)) (node (node (lf 99516339658901) (lf 12080021539) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 5436448785) (lf 136905708339384)) (node (node (lf 119859250954395) (lf 15302418532) (lf 119859250954395) (lf 119859250954395)) (lf 136901614182553) (lf 139103322218715) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 1441187619047702576) (lf 1892455)) (node (node (lf 1140973575) (lf 92368640737296) (lf 1140973575) (lf 1140973575)) (lf 1433763) (lf 1794255) (lf 17114718383)) (node (node (lf 5838675991) (lf 1925283) (lf 5838675991) (lf 5838675991)) (lf 106114751733905) (lf 1794259) (lf 68726792364093)) (node (node (lf 103914654638229) (lf 15772336214) (lf 103914654638229) (lf 103914654638229)) (lf 12550824091) (lf 53332690034775) (lf 3440927))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (lf 8412526037914533249156) (lf 869298094524989600) (lf 7047274597)) (node (node (lf 7674638256168252850316) (lf 10939990040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 15906513101) (lf 1071986469257216176)) (node (node (lf 18143619768341) (lf 15771959336) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125476) (lf 122609976631447) (lf 1720444884832075838)) (node (node (lf 10551960982613844508694) (lf 139653278580836) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 68723570810925) (lf 140202833862875) (lf 3244331))) (node (node (node (lf 1677795335) (lf 3211631) (lf 1677795335) (lf 1677795335)) (lf 1035923583082487970) (lf 15369543813) (lf 893035)) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (lf 4228243471) (lf 5302181903) (lf 2056403)) (node (node (lf 6789122479188201341064) (lf 12885450816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3422871575) (lf 16846151899) (lf 3227907)) (node (lf 53328528777241) (lf 103915996946589) (lf 1585320401457250336) (lf 3408183)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (lf 303139) (lf 8523341883) (lf 13134568224772871192612)) (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (lf 8560118009301034123428) (lf 1477224662940811272) (lf 139104127590573)) (node (node (lf 12147957909) (lf 548899) (lf 12147957909) (lf 12147957909)) (lf 11215841098488869093392) (lf 123709085573265) (lf 8389615707)) (node (node (lf 33537051025429) (lf 1925187) (lf 33537051025429) (lf 33537051025429)) (lf 1116994424494424216) (lf 15101305037) (lf 3293461))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (lf 88255274378863047984037892) (lf 106115691421857) (lf 13208337187768711561254)) (node (node (lf 96216999387271) (lf 13087408144) (lf 96216999387271) (lf 96216999387271)) (lf 1925307) (lf 1053962173398220994) (lf 140203773255855)) (node (node (lf 188435) (lf 16912769148) (lf 188435) (lf 188435)) (lf 7084346957107568115856) (lf 14832672917) (lf 14020088513050138345532)) (node (node (lf 121508719730829) (lf 125359358771296) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026805) (lf 69825498701911) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3424613) (lf 11208302727) (lf 11208302727)) (lf 56628003282983) (lf 680003) (lf 15638257893)) (node (node (lf 1543675923) (lf 10201096216) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 13758931085) (lf 1007715)) (node (node (lf 1261025489527685140) (lf 105565196386356) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136010772) (lf 1108007568553951382) (lf 140204578824415)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 140202699612375) (lf 3178801))) (node (node (node (lf 2751537157) (lf 3342703) (lf 2751537157) (lf 2751537157)) (lf 26940786663461) (lf 6912860231) (lf 1941739)) (node (node (lf 15944596496389) (lf 10469531676) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 14966989007) (lf 1728691)) (node (node (lf 828750302635278472) (lf 125357211287616) (lf 828750302635278472) (lf 828750302635278472)) (lf 170427658059798) (lf 9224371956933029675162) (lf 3326211)) (node (lf 53328528744465) (lf 7084401006900703232156) (lf 123709890896033) (lf 3522871)))) (node (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (lf 1351843) (lf 8523341871) (lf 130307766132901)) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 647245) (lf 69826438291503)) (node (node (lf 12147925125) (lf 14362632278) (lf 12147925125) (lf 12147925125)) (lf 106114751783057) (lf 14027432081) (lf 17114833147)) (node (node (lf 51131384569877) (lf 16912449603) (lf 51131384569877) (lf 51131384569877)) (lf 4094124083) (lf 123709890863261) (lf 3473689))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1006706695) (lf 1006706695)) (lf 99517145063557) (lf 106115557171377) (lf 128108608413863)) (node (node (lf 95667176464518) (lf 126453501706256) (lf 95667176464518) (lf 95667176464518)) (lf 4094042157) (lf 7315529805) (lf 16040960177)) (node (node (lf 5838659591) (lf 105564391079976) (lf 5838659591) (lf 5838659591)) (lf 3557187603) (lf 120960373522580) (lf 139105000063196)) (node (node (lf 8117414155484147122316) (lf 16644833376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860085) (lf 8523620447) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (lf 6912598055) (lf 1728707) (lf 15638257833)) (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 88520954929301) (lf 123157382692916) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447573) (lf 1794139) (lf 1148555360443678910)) (node (node (lf 6509830173) (lf 16912449643) (lf 6509830173) (lf 6509830173)) (lf 139100906021045) (lf 1144036915530088654) (lf 3326257))) (node (node (node (lf 2751668233) (lf 3473779) (lf 2751668233) (lf 2751668233)) (lf 10920940888539839889416) (lf 56630687948871) (lf 1941613)) (node (node (lf 10182728842672787832836) (lf 125354795368476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452263) (lf 16040714439) (lf 16712130775)) (node (node (lf 3959660571) (lf 16644571200) (lf 3959660571) (lf 3959660571)) (lf 106115288703129) (lf 68725718605853) (lf 3457285)) (node (lf 106113677893785) (lf 1564735) (lf 1013431976714698912) (lf 3408193))))) (node (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 532543) (lf 8634112179769926238370)) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (lf 101716705222823) (lf 127008023044231) (lf 13429788191944845393964)) (node (node (lf 10537312403) (lf 139648446742556) (lf 10537312403) (lf 10537312403)) (lf 1450033) (lf 1712209) (lf 16712122600)) (node (node (lf 120407060603027) (lf 15033172035) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 12839366271999406604316) (lf 3490055))) (node (node (node (lf 10000343173) (lf 3391821) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 1581121) (lf 1044961022799544484)) (node (node (lf 774704907479523460) (lf 83572547584016) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417379) (lf 1794253) (lf 16040911055)) (node (node (lf 47830433718291) (lf 15435874339) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 5839151123) (lf 16846119099)) (node (node (lf 103914386186389) (lf 125358687682646) (lf 103914386186389) (lf 103914386186389)) (lf 12819325107) (lf 139103053652125) (lf 3440925))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (lf 6641602578041397330052) (lf 869299194305118368) (lf 9076870068535266164902)) (node (node (lf 6493974569610265067656) (lf 139647641436176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234829) (lf 100344827939109294114897932) (lf 15906513073)) (node (node (lf 83573018345606) (lf 125355600674856) (lf 83573018345606) (lf 83573018345606)) (lf 837768498751226002) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 6375858191) (lf 15772450916) (lf 6375858191) (lf 6375858191)) (lf 68723839311917) (lf 8523604055) (lf 3522857))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 127004935774343) (lf 11953940561512599404548) (lf 16712016041)) (node (node (lf 12013756563) (lf 138548666662936) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 5436465167) (lf 2023635)) (node (node (lf 101715631349909) (lf 16644472884) (lf 101715631349909) (lf 101715631349909)) (lf 828761849185206420) (lf 14967087323) (lf 3162371)) (node (node (lf 6509830161) (lf 17047683198) (lf 6509830161) (lf 6509830161)) (lf 106115557073053) (lf 12986944728738600452128) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3375433) (lf 1597575) (lf 1597575)) (lf 864779649611399312) (lf 8523358271) (lf 13134568226422340206660)) (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104447385737) (lf 5436399625) (lf 16980484301)) (node (node (lf 10537345173) (lf 12080930868) (lf 10537345173) (lf 10537345173)) (lf 35737416605713) (lf 53331750395921) (lf 16712007864)) (node (node (lf 981886983818403986) (lf 15435874371) (lf 981886983818403986) (lf 981886983818403986)) (lf 864792845361676440) (lf 123709890977949) (lf 3358995))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (lf 55528088969221) (lf 1441187619047702560) (lf 61029808136231)) (node (node (lf 3154255887) (lf 98965710602256) (lf 3154255887) (lf 3154255887)) (lf 1532079) (lf 1925327) (lf 16040714415)) (node (node (lf 1677910023) (lf 2031651) (lf 1677910023) (lf 1677910023)) (lf 12953460905) (lf 1728659) (lf 1711436586065690716)) (node (node (lf 121508719763613) (lf 16644751446) (lf 121508719763613) (lf 121508719763613)) (lf 16845856923) (lf 69825498701915) (lf 3490079))) (node (node (node (lf 79187223900077411688054791) (lf 3539297) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8412526040113556504708) (lf 1597507) (lf 57731273498665)) (node (node (lf 7674638256168252850312) (lf 92369177608216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 14027432077) (lf 130857723101360)) (node (node (lf 13745439023113) (lf 16644374568) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136125460) (lf 135804653068487) (lf 1720444884831944766)) (node (node (lf 10551960982613844508686) (lf 15435915366) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 68723570810909) (lf 123710025162959) (lf 3260715))) (node (node (node (lf 2751537159) (lf 3244399) (lf 2751537159) (lf 2751537159)) (lf 1035920284480454790) (lf 1026932878448541828) (lf 909419)) (node (node (lf 15944596496403) (lf 92369446043676) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 7449862223) (lf 2056371)) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228177943) (lf 14967070875) (lf 3252619)) (node (lf 35736342732817) (lf 139100905971885) (lf 1585320401323032608) (lf 3424567)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (lf 319523) (lf 516143) (lf 13134568226422339960868)) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 1477237857080344584) (lf 9298226494919463764140)) (node (node (lf 99516339626117) (lf 1335363) (lf 99516339626117) (lf 99516339626117)) (lf 11215908654132681342992) (lf 14027448465) (lf 8389615675)) (node (node (lf 51129237069845) (lf 1597547) (lf 51129237069845) (lf 51129237069845)) (lf 1116998273120665752) (lf 16980386013) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (lf 88255274414894044026257412) (lf 106115691389105) (lf 13208364209916567142438)) (node (node (lf 113809185431687) (lf 117657408552976) (lf 113809185431687) (lf 113809185431687)) (lf 1053944579064430754) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 5838659603) (lf 17046683683) (lf 5838659603) (lf 5838659603)) (lf 1466419) (lf 14765670596) (lf 1711436585126035516)) (node (node (lf 6936696433977169445004) (lf 126458870415456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026781) (lf 6510338135) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3457381) (lf 13355786375) (lf 13355786375)) (lf 2751782919) (lf 811075) (lf 136904835916005)) (node (node (lf 1812111379) (lf 13087473688) (lf 1812111379) (lf 1812111379)) (lf 12684992653) (lf 15906611405) (lf 1007699)) (node (node (lf 1261021641035644936) (lf 12080144436) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973740181) (lf 1108003719927611542) (lf 140204578693311)) (node (node (lf 2214830105) (lf 139653412798566) (lf 2214830105) (lf 2214830105)) (lf 106115557187741) (lf 140202699579599) (lf 3211569))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663433) (lf 6912925767) (lf 1958123)) (node (node (lf 29139004497941) (lf 13087506460) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 16040730831) (lf 1126035161941164210)) (node (node (lf 828750302635262088) (lf 126456722931776) (lf 828750302635262088) (lf 828750302635262088)) (lf 170428463366166) (lf 1810525) (lf 3350935)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 123709958095056) (lf 3277117)))) (node (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 1368227) (lf 140200686117051) (lf 128108474179749)) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (lf 385069) (lf 745551) (lf 69826438094895)) (node (node (lf 6641530511650192507012) (lf 15033172003) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460911) (lf 15101206673) (lf 16980599003)) (node (node (lf 85837127663781805736280084) (lf 16913031292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819341499) (lf 139103322218653) (lf 3490073))) (node (node (node (lf 1543577607) (lf 3342685) (lf 1543577607) (lf 1543577607)) (lf 125906229469349) (lf 106115557171361) (lf 9076870068535266394310)) (node (node (lf 113259362508934) (lf 9664552976) (lf 113259362508934) (lf 113259362508934)) (lf 7315267629) (lf 5436448781) (lf 16040927441)) (node (node (lf 712727) (lf 11274838056) (lf 712727) (lf 712727)) (lf 483379) (lf 14765555860) (lf 139105000063164)) (node (node (lf 8117414157133615890572) (lf 138553498501216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977645) (lf 69825364451415) (lf 3408169))) (node (node (node (lf 11208417415) (lf 3408231) (lf 11208417415) (lf 11208417415)) (lf 6912532487) (lf 1859779) (lf 136904835915945)) (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 1695823) (lf 679987)) (node (node (lf 101715094462613) (lf 125356405981236) (lf 101715094462613) (lf 101715094462613)) (lf 101716973625493) (lf 6376104027) (lf 1148555360443547838)) (node (node (lf 2214797329) (lf 16913358972) (lf 2214797329) (lf 2214797329)) (lf 139100906021021) (lf 1843297) (lf 3375413))) (node (node (node (lf 84122371432583) (lf 3506547) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 10182836931262867980292) (lf 126454307012636) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226767) (lf 13893165199) (lf 17114783975)) (node (node (lf 6107144219) (lf 138551351017536) (lf 6107144219) (lf 6107144219)) (lf 136902151184565) (lf 68725987057741) (lf 3482023)) (node (lf 123705863938201) (lf 4362592315) (lf 123709957996704) (lf 3440961))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x76c4f5c407085d 0x27be23b854293db 0x27c623e85b30a85 0x1d0c4f9c5a51205) (w 0x211a4fac3b30782 0x17a44fbc79b110a 0x27ee389874e93f3 0x108415b49fd8836)) (q (w 0x1b5c3a7441f883e 0x214e447885293ff 0x1e5c3c2882b0a91 0x16dc501c1591403) (w 0x281e26a80a8940b 0xd92504c5b70a91 0x28361f18a0b86fa 0x283e38085d70aa1))) (q (q (w 0x203c508c89b1055 0x194424b85491427 0x1b741ba4a1588ee 0x1e0443187f30c6a) (w 0x152441888330efe 0x1dfe23b865104b2 0x1e5c50bc89b0fd5 0xce40aa83731433)) (q (w 0x28762de89fc9437 0x211450fc88f1119 0x15fc2f4872f1443 0x1c40004a238cfe) (w 0x94c1b84a2580d6 0x1f3411a82a30832 0x1db43b4876f0f66 0x552513c0010ece)))) (q (q (q (w 0x2dc0654a298266 0x1d6a05bc4b50156 0x11ba515c6e70dda 0x14dc29c8689006a) (w 0x28b6296871f0e7a 0x28be0d180df0311 0x6fc518c3a30321 0x28443cb4a338372)) (q (w 0xdca51bc545146b 0x1fcc51cc74f0db2 0x20cc3bd8781113e 0x1b7c2a24a3b905e) (w 0x28fe3768538947b 0xce41b94a418e7a 0x1c7439e4a43827e 0x291e3808554948b))) (q (q (w 0x222c524c89b1131 0x1c4c2e387330e9e 0x293609f85469497 0x154e2a986e70ab1) (w 0xf042acc0f7069d 0x4b45044a4f8dbe 0x25f41c6893c9413 0x294e371873c94a3)) (q (w 0x1d023d2c88f0f49 0x45429c4a558e3a 0x1f8c44287a694af 0x296644787fc8f4f) (w 0x1c3c52dc38b14a1 0x297e3448a4494bb 0x1e24530c8891039 0xe1c4a74a638942))))) (q (q (q (q (w 0x210a528ca5114b6 0x299644c8a5b9136 0x21e43704a678bda 0xe144a748798f0a) (w 0x22143f14a698702 0x29ae1c1870e8fc7 0x29b643188771061 0x20aa537ca170fbd)) (q (w 0x29c62a18a5b94b6 0x200c425c84d1095 0x1f8253ac5ed14e7 0x212c2f54a7794b2) (w 0x29ee42285ea94f3 0x29f63bc87e106a1 0x233c469838911c9 0x1b5c3a54a7f94a2))) (q (q (w 0x24ec1c689669503 0x1c7439f4a6994d2 0x2a16204874e9507 0x1fea543c89b0ff5) (w 0x4544784a89942e 0x2a3637483649517 0x1132547c323056d 0x1fac1b84a91865e)) (q (w 0x1be437e89b29527 0x2a5e08a893a952b 0x1d1254cc11512cd 0x1bbc39f4a9b8d12) (w 0x2a7e5448430953b 0x25a23d4c7810f51 0x8fc14e4aa1822a 0x1f4442088229547)))) (q (q (q (w 0x1c2a552c2a30942 0xd141b24aa78dfa 0xcbc2224aa98212 0x1a2435686ca9557) (w 0x2abe1f28740955b 0x1f4a558c3b30e81 0x14e23e9c2a30eee 0x27fc2a14ab38a56)) (q (w 0x2ade36e8612956b 0xada55cc3f10e81 0x29944fe4abb8e42 0x43c5454abd8bd6) (w 0x2afe2d285389517 0x1f82560c2c9056d 0x266c00a4ac3911e 0x1a3c3a2499b9262))) (q (q (w 0x17b2563c5a7158b 0xfc41b24ac98b6a 0x2a1c44c4acb8236 0x1c22566c431150f) (w 0xe0c3844acf8df2 0x2574105895495a3 0x2694105897095a7 0x87410f829895ab)) (q (w 0x2b6633e874495af 0x217256dc2cf056d 0x2b7e4288add9136 0x1b22570c7190e9d) (w 0x2b7c31a4ae38d12 0x2b9e2cd85f695cb 0x1c2a3e8c7d10545 0x167c55c4ae98df2)))))) (q (q (q (q (q (w 0x159c26884b495d7 0x2bb62ff860109f6 0x2bbe19182390539 0x2264578c9ff0a89) (w 0xa6a415c7851056 0x52415b805f0632 0x2bbc56b80e50686 0x2bbe2c181a095af)) (q (w 0x1132579c2d50d95 0x10ba57ac1fd07d6 0x1fac1ba4af79512 0x1f8c4484af98f0a) (w 0x2bee44288908fc7 0x1cca57ec7e30e65 0x285c4454aff8b06 0x1c4c204873306e2))) (q (q (w 0x2c0e20483709603 0xdc2582c7fb085d 0x2232583c40915ee 0x2c262178a5994b2) (w 0x2c2e3f0888f0f7d 0x1ffa586c10b02ed 0x20d2587c7c1110a 0x2c463fa854b0f06)) (q (w 0xd32393c7270ded 0x2c4e1e7858315fa 0x2c561e081f1160d 0x21b258bc1e90bd1) (w 0x298635084a114c2 0x20cc55a4b19881a 0x1fcc3bd8781113e 0x10242da83710fde)))) (q (q (q (w 0x1e06442882e8ef7 0x1b7c5428543113e 0x1dee2da877b0db2 0x10c2417c6fb0e0d) (w 0x204a55ac1e9081e 0x2c6e4238813910a 0x2c7e2f68b1d8932 0x1fba590c71d0eb5)) (q (w 0x2c8e44f87ef910a 0x229a592c74f06e2 0x220c3b64b2780f6 0x2cae00087cd1653) (w 0x1f02596c3ef056d 0xf7459647c1910a 0x2cbe20789fa965b 0x12840008b29103d))) (q (q (w 0x1de444687329653 0x2cce51087329663 0xce41a64b358bde 0x2ce64468730966f) (w 0x150a59dc6d50c21 0xce41b84b3d8b6a 0xf7c1f982b6967f 0x2d06116861287e7)) (q (w 0x17b45a1ca650e9d 0x1dd25a2c40f0b7a 0xd1407547758eee 0x1e1444c8a1c8eef) (w 0x87c1354b479116 0x228c42585e49693 0x20ca5a5ca1d0b7a 0x2d3e3f98b4d909a))))) (q (q (q (q (w 0x8b413d4b518a86 0x2d562048b3e96a7 0x1b2a5abc71f0ded 0x141c3684b598cfa) (w 0x2d76389873296b7 0x1c4c2de841b1649 0x2d8651085ee96bf 0x2d8e11686530c25)) (q (w 0x10ba5b2c88b0e65 0x2da62f48b6794e6 0x1222538ca710bd1 0x2db627d8b6b88b6) (w 0x1cca5b7c3b30891 0x29dc2174b719612 0x17a25bac34f16e7 0xb3c3644b779666))) (q (q (w 0x296c2f44b798da2 0x15225beca0916f7 0x1c8c2ec4b7f969e 0x1b245bc86969703) (w 0xbcc143826a9707 0xa1e39282b684d7 0xdd25c2ca590e61 0xce42a48b87969e)) (q (w 0x13cc3684b898266 0x122622d84891717 0x28160f1812d1409 0x205a59cc7791671) (w 0x1e0c3d04b8d909a 0x2d7a5c7c15b0f43 0x18f44174b918672 0x1dbc3b680008c7b)))) (q (q (q (w 0x2a4e3c28a929727 0x2e5617c82f30889 0x16f44fcc9f902b5 0x1a5a5cbc07d03c6) (w 0x2e6636586d1099a 0x17a25cdc653092d 0x1dc0ac4b9d8b7a 0x2e860908376973f)) (q (w 0x2e6a393c5310e4d 0x1f4c43a4b9b80fa 0x2e9628888ae9747 0x1fd23e3c7830f8d) (w 0x2c6c24a47f58f06 0x1e0c3f44ba78bde 0x1fa659582a28f07 0x2e9a595cb1b0bdd))) (q (q (w 0x1f341514ba78a22 0x2ea636e83708f9b 0x125a5d5c6d50c1d 0x207c2504bad80fa) (w 0x2ebe1ea82b6903f 0xfb61f683db056d 0x18925d8c2a90845 0x223c3cc4bb38d12)) (q (w 0xb441244bb58fc2 0x214c3df4bb786b6 0x2eee16883649773 0x2a7e2048a9f1605) (w 0x1e7440ac8771029 0x2efe36c8a84977b 0x1e143f588991606 0x7dc2f688430f0b))))))) (q (q (q (q (q (q (w 0x2f063ff84309133 0x2f0e03e80791159 0x2f160ad89f70bdd 0x2f1e3b7876d1449) (w 0xdda5e4c6950c49 0x28640ad4bcb8256 0x2f3e37d8708979b 0x2f460fb81ed11e5)) (q (w 0x5625e9c6d90e9d 0x1d9c0004bd59432 0x106c5e547678ed2 0x1f0e43b87c28ed3) (w 0x28d42a34bd78f3a 0x7b42f44bd99452 0x2e1e5c3854697b7 0x28a25eec1330672))) (q (q (w 0x19ec1434bdf83c6 0x2f860978158850f 0x1dbc3b68a250002 0x1dbe442879a8edb) (w 0x101c1bb479b8ffe 0x16d45bd8b3c944b 0x2f9638e875c97c7 0xd42135c21f04d5)) (q (w 0x2fa60ad8be7976a 0xdd25f5c07302b5 0x6742f44bed8672 0x3b42bb853897df) (w 0x14f4230849497e3 0x2fd6236862697e7 0x1b325fbc6df0a8d 0x1f40ac4bf98c42)))) (q (q (q (w 0x1c4c2048b7097f7 0x2ffe095815897fb 0x9f2600c0f902b5 0x2be2601c22d0ca6) (w 0x2bdc59f4c058256 0x302604e80cc980f 0xd3c605c6d90e65 0x1de43f0888d181b)) (q (w 0x152452d85ec8ef3 0x22365de81588fc3 0x300a5dec5b70fc1 0x16d44a94c0f80fa) (w 0x2e3c4274c119286 0x30325c7c5e901da 0x203a606c8950fce 0x2140644c139136))) (q (q (w 0x305e44d87bc982b 0xc4446247eb8fd6 0x306e1c6870e9833 0x126260ec25116bd) (w 0x101c59f4c1f80ce 0x2dce5b9834c9843 0x308e1e781dd16ed 0x1552612c38d0e19)) (q (w 0xeb437b4c278a56 0x142c2f24c29875e 0x305604d8c149857 0x23ca1fbc3a307ed) (w 0x2d3c2a34c2d879e 0xe143864c2f86f2 0x2ebe1f08bae9863 0xdda619ca6f069d))))) (q (q (q (q (w 0x14fa61ac4311512 0x14ac29d4c3788c2 0x30ee0ea842e9873 0x184261ec5c71509) (w 0x1c3261fc3510dba 0x13343654c418716 0x2f545e54c438da2 0x1024622c12b17ab)) (q (w 0x31265eb815a988f 0x1522625c07d04fd 0x18c2626c4770b8e 0x2eba627c5470db6) (w 0x31462258447063a 0x165c38586e70a6d 0x1cfc30e836298a7 0x1c3c38586e30dd2))) (q (q (w 0x315e330870898ab 0x111c2268327083d 0x1bbc164836298b3 0x112a62dc2cf0e7e) (w 0x3b40a94c5d863e 0x5f40bf8aa482a7 0x3186442889e98bf 0x1bec631c65b0e11)) (q (w 0x195c302864498cb 0x1acc15b4c678df6 0x2bee57d885498d3 0x1542635c5cf0aa1) (w 0xdaa636c5310b96 0xada637c44d0592 0x1132638c3d707ce 0x92c1b14c738652)))) (q (q (q (w 0x113263ac2a90686 0x1a745524c77840a 0x1b6c31a4c798d36 0x31f6509849698f7) (w 0x4440bb802906cd 0x32062e389fc98ff 0x20c41bc86df0a95 0x1b641bc4c838fe2)) (q (w 0x21dc44f87f10ea6 0x32164308863110a 0x1b7442688650c69 0x20ce2a38c2f1066) (w 0x320a639c3e118e5 0x320e20d813f0b8e 0x2152642cc850c65 0x2bec3084855910a))) (q (q (w 0x321e34082290e6a 0x2182644c67d0e7d 0x21dc4314c6198c2 0x322e28985fe90c7) (w 0x17fa1e8c3d1190d 0x17ea643c5130b9e 0x2172646c5cb0b1e 0x2bc62f4c17982e)) (q (w 0x2b405787e8991f 0x7340e8817d02f6 0x11c43244c9183b2 0x32561fe89fa9927) (w 0x5c242bc87710ad 0x1c3264bc175004e 0xd9264cc6fb0cae 0x1a2439f4c9b8dde)))))) (q (q (q (q (q (w 0x2b0617a8ac0993b 0x11341b2836b0686 0x213440b8498993f 0x328608a853a902f) (w 0x1bfc32486eb0eb9 0x317620f8c5c9947 0xd9a652c6a50eb5 0x14ac6504ca78de6)) (q (w 0xbde17b875c9953 0x2655c4db0155 0x25c62f47758eea 0x32b60ec819f0342) (w 0x1902657c25913a5 0x17442a94cb18dfe 0x20ce23b88329967 0x1d7265ac2af07f1))) (q (q (w 0x180c3194cb78d32 0x2eee5dd83669973 0x18a265dc5d1148d 0xc0a44cbd8d12) (w 0x2d342a54cbf800a 0x201c4024cc19146 0x330e28f80d0900b 0x18d2662c02f037d)) (q (w 0x1d72663c4770c06 0x304c24b4cc9850e 0x2214430485d90ba 0x22162cb853890c3) (w 0xada609c5ab0bf5 0x18fa665c3e907b2 0xac29d4ccd8c0a 0x1b9c0898177199f)))) (q (q (q (w 0x1ec640387b099a3 0x30f2403c7130e99 0x1ab41434cd38e26 0x1d7a66ac7630ebe) (w 0x1b64388837307fa 0x334c2078acc99af 0x33663758628959b 0x19d439f4cdb8e7a)) (q (w 0x111c1b28c9f0dde 0x1b8c3b14c9f87ca 0xd140a447618ec2 0xbc169824a8ec7) (w 0x281e0188a0699bb 0x9ba66ec21d19b9 0x87c136426f843e 0xd1e110834684db))) (q (q (w 0x1ada394c67b0e51 0x116c24546b78cee 0x181e22f86068917 0x9c2237c45908dd) (w 0x19d434b4271843e 0x92e10e824a8d2f 0x932123c21d048d 0x874127424d843a)) (q (w 0x92610e8248849f 0x1c1a5dbc21d176d 0x1bf43864cdf8dfa 0x2b0610e8ac099c3) (w 0x1a1a506c10d1419 0x19b434246878cda 0x98610b82608d0b 0x119a294c4550a51))))) (q (q (q (q (w 0x114c240446788a2 0x1a8e33786a28903 0x8d2350c66f0d41 0x85411b4235842a) (w 0x30560fd8c14846f 0x3132663c64d198d 0x4fc5124c4d825a 0x316e1f78c5a99c7)) (q (w 0x31d2576c45915d9 0x7846234c758566 0x28b62588a2c988f 0x31e2611c5831845) (w 0x3c05b4c798cde 0x2b5e1bd8ad6816f 0x2513c215144d 0x1dac00047738ee6))) (q (q (w 0x63b880008ed7 0x13a012c77d0049 0x1e3c06d404f8f0e 0x1dc63e482a281b7) (w 0xa8a3bec7cb0545 0x206c25042a38f9e 0x1e3e40e84a08f0f 0x12823e4c8210941)) (q (w 0x209425047cb9046 0x131e41384c68943 0x1592294c8290a51 0x21ec3704565906e) (w 0x206e44086e08f9f 0x1b8240ec87f0dc1 0x226c3d546e190fa 0x36e44d80da8f57)))) (q (q (q (w 0x1592263c88f098d 0x223c3e74565911e 0x1e3643b878c8f9f 0x1e7a012c8770049) (w 0x21343d7479f909a 0x13e426804e8f5f 0x1e1a3b8c8870ee1 0x22243b54787910e)) (q (w 0x1df6444877c8ed7 0x1ed23c7c8890f1d 0x220c40647b59106 0x64388000901b) (w 0x1f22151c8710545 0x21043c547c990e2 0x1e5642087948f17 0x20f2405c8411015))) (q (q (w 0x21043b948219082 0x1f2e42087ca8ee7 0x523eec7f90fb9 0x117400a44ab8956) (w 0x116622c801488bb 0x523fcc9970029 0x116c00a444f889e 0x117e22f801488b7)) (q (w 0x52252c4a50029 0x250400a44b18962 0x20964c680149047 0x52413c96f0029) (w 0x268c00a4829933e 0x20f64c28014906f 0x52420c9910029 0x262400a484d91ae)))))))) (q (q (q (q (q (q (q (w 0x21de4ac801490e3 0x5243dc8b50029 0x4c25a401591ee 0x21f648c84b48027) (w 0x12d2004c0090969 0x24b443e400f801e 0x181e1118606896b 0x113a3fcc92b0ff1)) (q (w 0x88c22f444f922e 0x208e485882288bf 0x209a412c9251049 0x24d441448279226) (w 0x20de49c88369053 0x210241ec91d1079 0x233442648419252 0x21c64908870909b))) (q (q (w 0x21ea43bc90f10ed 0x23b400a487b9156 0x21f62538a2c802b 0x2da43fc1e91689) (w 0x8b461f40b78006 0x3c004845c9103 0x14bc51586ab1107 0x290c544842a910f)) (q (w 0x8b430b4889880e 0x8b455b834c911f 0x221c2e988829137 0x14bc29686750d1e) (w 0x220e2cb85391482 0x221e1e083c31209 0x22ae19e833b0fd1 0xd9c5dd80290495)))) (q (q (q (w 0x2b0c429889a916b 0x3c009899a9137 0xdca46bc9db0012 0xdca47bc407027e) (w 0x24b645289198fea 0x4fc19c841b1902 0xd0c34683f89283 0x329c1b583670c4a)) (q (w 0x1b224acc663047e 0x1d024b7c68b0a32 0x106c521498585b2 0x2eec1fc83649313) (w 0xd9a4c6c6ef0e4a 0x265e11f8991868a 0x267e08281131045 0x108a4d1c47712c1))) (q (q (w 0x1c74590875f0602 0x149c23c8b92945b 0x131a55bc5450a92 0x161423180990a1a) (w 0x8f41b344c78cfe 0xf0c1e488f08a1b 0x30fe28985f6968b 0x14bc22c4c818ba6)) (q (w 0x73464781d099cb 0x2222058c1d10162 0x30cc52148898782 0x323e2038c338672) (w 0x112a673c12b06e5 0x118429e4ce98842 0x33b6587827a99d7 0x10ca677c33706e5))))) (q (q (q (q (w 0xbfc0634cf18766 0xcc1b14cf385ea 0x31d663a834319eb 0x2aea595cb2b0935) (w 0xb3e3a28741059e 0x2aee12a825b0fd1 0x33ba67bc71d0ebd 0x31d41b24cef8256)) (q (w 0xc7415b4c758686 0x4945c94327864e 0x2b862d78ae099f3 0x56a67dc6ed0aad) (w 0x96465c4cfd81ea 0x34062d885e899ff 0x340e0ac836f04fd 0x1fa2594c1251651))) (q (q (w 0x9f41b8822f067e 0x85c10a827a9a0b 0x276c19388c29a0f 0x1e8468143279262) (w 0x1ac3ba4d038f8e 0x29942f44d0980e2 0xcfc092837294cb 0x95c12987d30eea)) (q (w 0xa0413f822f0452 0x34361a083729a17 0x34246854d0f824a 0x16bc2f44d099a1e) (w 0x34463808cf69a17 0x9fc1b6860b0f9d 0x235a1b6c1590502 0x3444280860b8baa)))) (q (q (q (w 0xdca689c70117ca 0x1c843a04d158dbe 0xf4c15187f69a2f 0xf4e00087928547) (w 0x343c00f80ff025e 0x340c0ad81590502 0x1e4e3e387a10fea 0x2aa3fbc57b1a15)) (q (w 0xdc2374d0b89aa 0x49407781549a33 0x340c5e387cc9a37 0xf1421883ff080a) (w 0x1f1c68388050866 0x34625e3c7a11a36 0x96431a4d0389a6 0x106c2de87509a33))) (q (q (w 0x42408e844e9a37 0x347e68484a09a3b 0x34863fa87c71a11 0x1d02691c11b0a71) (w 0x1c745418d1309ae 0x135c2c888d69a4b 0x349e38e8a830e82 0x1dca694c11d0a71)) (q (w 0x4c4134d2b81de 0xdc2696c009001e 0x95c1ba4d2f8db2 0x34ce04e80c69a63) (w 0x2f8220ac4150e9d 0x18444914d3580d6 0x33e269bc2150436 0x29243cb4cf9825e)))))) (q (q (q (q (q (w 0x1ec40e64d398e9e 0x28e269ec8a51a77 0x213c42187f51492 0x19cc39889dc9473) (w 0x3b429c4d3f8cda 0x1354018846e9a83 0x350e08d81bf0a7a 0x1cca6a2c6730e5d)) (q (w 0xb9c3a64d478e2e 0x3b40ad4d4985c6 0x35361cb836a9a97 0x1ac0ac804904f9) (w 0x1a1a6a7c7c70f42 0x12f4343c78710d2 0x1a1a6a8c66d057e 0x1f52343c2bf0cda))) (q (q (w 0x355618b8d538ee2 0xdd26abc0210c2d 0x1e843fa815904ee 0x3566010815a84ef) (w 0x356e22984511735 0x1e846aec07d17fd 0x358636e86349abf 0x12826aec1e31ab9)) (q (w 0xdda3eec3170fba 0x9f26b1c2e305c2 0xb8c1b84d65845e 0x35163368d449acf) (w 0x35a610b821504f9 0x35a26b5c2bd0e6d 0xee46a34d6d80fa 0x35c635286ce9adf)))) (q (q (q (w 0x19fc25c8bab0e5d 0xf4e1e980fe9757 0x17a26a6c2251a99 0x12c31a4d7383c6) (w 0xb9c1708cb88097 0x13a427786309aeb 0xf4c03e815a89d3 0x35660388d589aef)) (q (w 0x56c0ac80d50ee9 0x12a13cc279045e 0x2e4c3ec404b8092 0x35e635286d08fb3) (w 0x9f26bdc6030c1d 0x8bc6ab4d7d80fa 0x35fe284881e9aaf 0x360626084c50c2d))) (q (q (w 0x2e4c41d80ef0b11 0x9da6c1c81f0f92 0x1b743388d591652 0x1a1c69b86110c2e) (w 0x9de3d08d4f1b02 0x19c61b486ef0e81 0x19ce339866f0e95 0x1a1e201871b0e9d)) (q (w 0x2ca617182e503a1 0x2ffa69bc6a50ec1 0x180c0254d4f8f42 0x361e295853c9b0b) (w 0x1d2a6c4c07d0931 0x362e2dc85ed09ca 0x363634082bd0e61 0xf4a6c7c403085d))))) (q (q (q (q (w 0x139c2f64d9181aa 0x364e01b845889cf 0x36561dc8401085d 0x365e1b7872d085d) (w 0x72617182e50391 0x3632172c5110935 0x9f26c6c6811676 0x1a441254d9984b2)) (q (w 0x367600f827c9b37 0xa026b5c2bf1ad5 0x10c26cfc22f00e2 0x101c2184da18816) (w 0x56c0248d909b47 0x3696683827f02b2 0x20a26d3c79f02a9 0x4ac0aa4da9823a))) (q (q (w 0x36b636a8d8a9b57 0x56c14080ed1a99 0x36be28485ec9a9b 0x36c6295811b0a79) (w 0x36926c9c21d1b25 0x1f1c6a64db39b3e 0x3536139814b0f42 0x1a82696c97b1a59)) (q (w 0x1c6c3a64db590de 0x36e609583749b6f 0x16a26ddc5b10941 0x2c826dec53b09a2) (w 0x1a445414dbf8d56 0x31d415b4dc187de 0x1f2c43586849b87 0x371e43a86a09b8b)))) (q (q (q (w 0x3726240880d103d 0x2e726e5c9f702b1 0xee46c74b9d9096 0xc2418687d09b1f) (w 0x24007883c9b9b 0x126a6e7c9ad0026 0x36ca58dc5ed1636 0x10cc3ff876f0f82)) (q (w 0x1fec524874e9b67 0x356406a80fe9ba3 0x1f4595815902b6 0x213c3d083490326) (w 0x287c6b78dcd0f2a 0x24bc4ec85ef108a 0x35bc52c8d9481ff 0x35662d88795954a))) (q (q (w 0x29646c74dd38a16 0x2c3c13f4a599ade 0x365c13e4dd58862 0x56c6c8822f1aae) (w 0x1f1c4298d3502b2 0x206440888050f42 0x36c4230807d0936 0x15dc2c185e11206)) (q (w 0x36464cc892f0692 0xf24427880513d9 0x3fe2f780ff1206 0xdbc3e68d651725) (w 0x3fc2718dd29acb 0x27644978309061a 0x26bc4be8d911332 0x94c6dc40ff9392))))))) (q (q (q (q (q (q (w 0x1b6438a86810f2a 0x287c5d587330e6e 0x1fec3fe8a1710a6 0x36923cac4e30866) (w 0x11943d087c7178e 0x1f42f78b2b109e 0x94c2028dd49757 0x1e541e38d59178f)) (q (w 0x1f45d584e30a16 0x24bc1a48d9101fe 0x27244d7899913b2 0x1dbc5ff40ff92fa) (w 0xee41ff842f0ffe 0x36cc1e387d08f2b 0x1f2c3ca8dcd178e 0x118403e8b1b0a12))) (q (q (w 0x15e4481811b1b0e 0xd242bb85830afe 0x2eae4cc89d9125e 0x2eac2f48d5f109d) (w 0x25f44d789c901fe 0x1e546e68d2081ff 0x1f2c250849b1032 0x15fc20485b90bc2)) (q (w 0x37323cac07d0af2 0x20143c987cb1b1e 0x2a1458d88a50a12 0x1c46ab80249757) (w 0x2e4c25c84bf045e 0x212c6878d350bde 0x22543fa87a110aa 0x1cbc44b88911126)))) (q (q (q (w 0xc343e68aa50cfe 0x19fc25044bf8612 0x287c3e0872f1a12 0x1fec3fe87ff142e) (w 0x16e42d784bf0862 0x12fe52c84090e26 0x215625f8a651509 0xdda448c3c91205)) (q (w 0x224e203812b0fea 0x3fe4e4865301fd 0x353252cc805085d 0x156a678c80519e2) (w 0x2c742f74d098a56 0x10341e287d0963b 0x353621884330806 0xedc6abcdd1085d))) (q (q (w 0x20e4201871b0b12 0x361a6acc787154a 0x213c23087a11a96 0x1d3a6a5c5ed1636) (w 0x1246c14d5f914a 0x5640ad8d9f04fe 0x35343ff876f0f82 0x1e1c3e588390b12)) (q (w 0x2a926a6c07d0ca6 0x2cb46e146878d0e 0x1b3c265873c9b07 0x175c17a88d70d1e) (w 0x1ab4590875d0baa 0x1c0438e8dc11b06 0x360e4f289db1262 0x36463b787ff085d))))) (q (q (q (q (w 0x1e8440f8d0f0ed9 0x213c23284630fea 0x1f432985ef1656 0xc341848d588edb) (w 0x2b2c3fa8cee9ab3 0x15ec5708903114a 0x26644ec892f1ab2 0x360c4f3840913ca)) (q (w 0x1f0468f4acb84e6 0x1fec3ff8ae1142e 0x2b2c6788431114a 0x15dc6a584bb0a12) (w 0x194c4cc89d9125e 0x25f4204807d1392 0xe5c6c189e70b7a 0x1dca565c2730296))) (q (q (w 0x1c6c1518dcd01ea 0x56c184830d150a 0x29242178d0f1a6a 0x20143fa87a119e2) (w 0x2b2c2f4884f1086 0x360c4f384090b7a 0x52c329807d072e 0x276449782730692)) (q (w 0x25f44d789c91332 0x29243a840ff81fe 0x10c454387509597 0x2ca678c40f19df) (w 0x2efc1b94d1f8f12 0x22325dfca171492 0x36c4230849b0256 0x15dc2c185e11206)))) (q (q (q (w 0x144428587dc9ab3 0x211c6b58d630bde 0x1e5c3b78a1f142e 0x16c42dd81590f32) (w 0x109c4cc89d90256 0x192465747dd80fa 0x194c6ac87dc995f 0x33523eec07d1392)) (q (w 0x35c44e94d59883e 0x1cbc12c85070cfa 0x211c66b827f0bde 0x1dbc50f8a170f86) (w 0x5643cc87970f3a 0x95c2318dc899af 0x9fc24d849904b2 0x5643ce87c3102a))) (q (q (w 0x194c09585b10b76 0x305c13f4d7180fa 0x274c12c8cff1b07 0x335a6cbc6990d4a) (w 0x1f740958d710bc2 0x2724329899913b2 0x16ac6ac832900fa 0x276c4f389af0e02)) (q (w 0x27923eec0ff1262 0x16ac6ac87dd1b82 0x26bc38089db1262 0x126a3eec0ff13ce) (w 0x144466bc79d102a 0x4ac4618d7182b2 0x36c46a184610402 0x160c481852b07c6)))))) (q (q (q (q (q (w 0x1b5439a4d9f8aee 0xafc15d82bd0c22 0x1e3a6d2ca1f10a6 0x10443eb81cd0302) (w 0x142c6d28d55062e 0x2ca42f385110a12 0x1e5c3b787ab108e 0x367c09581590f32)) (q (w 0x109c4cc89d9125e 0x60603e89c90ca6 0xca418f841f1991 0x235c24186489993) (w 0x1d6c34986eb0e46 0x1c044ed89311ab2 0x36ce37685369b4b 0x134c26b841f0eba))) (q (q (w 0x17542eb88d70d26 0x141c4e986cf1b4a 0x9fc2f3825104b2 0x1e743b787c3108e) (w 0x1c043298d971992 0x367c5ff893113b6 0x1f44e486530302 0x370420f8d248303)) (q (w 0x1f740c089e507ca 0x26bc4ed893113ce 0x119424b418181fe 0x184c5dc827c8fbb) (w 0x1204692c60304b2 0x16f40c04d97892e 0x144410088c29b3f 0x14ac6a583e31a86)))) (q (q (q (w 0x352e2bb85831206 0x1a0417784131ac9 0x1cbc3a589fb024a 0x287c5248d3502b2) (w 0x211442187a10f8e 0x367c6a585e9109e 0x26644ec892f0e26 0x272432980ff135e)) (q (w 0x12026a5c18100fa 0x2b7467f880d1a6a 0x210c3a4881f0f42 0x17bc3b68463109e) (w 0x1f43298b1d1656 0x5623b6c5af0b72 0x1c4420d812b1a72 0x34e603e85770e82))) (q (q (w 0x1f42f38d4f109d 0x1e2c43986a09a9f 0x94c36c80b30ea6 0x1da41b9804504b2) (w 0x1eac50b8a4903a2 0x106c09581590f2e 0x35962888509008b 0xf946cf8d391a9e)) (q (w 0x1f40c08d4b13ca 0x13ac31a40ff81fe 0x964301864f19fe 0x1a8c1148ba28303) (w 0x33fc13e833f082e 0x2b743e18db906ee 0x4ac3cb879d142e 0x28643b44ba384b2))))) (q (q (q (q (w 0xbf415b4d3982b2 0x1bac39086450c7e 0x352e3a287410d22 0x96469cc12b1a71) (w 0x367e5918a1c9a9f 0x78c07f4da58ed2 0x14ec268846e81ff 0x140848dc38a72)) (q (w 0x2c265848b5c9b93 0x51a6e8c7210e7d 0x15542a880611b92 0x27ea6e9c6fd0a56) (w 0x28646874a6594ca 0x376635486469baf 0xadc59686910e7d 0x154403081469bb7))) (q (q (w 0x1c4c5bb4ddd8aaa 0x1bda6f0c5bd1bbf 0x15dc5c747578eae 0x11ba5c7c5370a76) (w 0x14ec2688de38012 0x52c6e94de58a72 0x1d6c37586409ba7 0x18fa6f3c65b0d4a)) (q (w 0x1a9431e875b0dd6 0x219a6f3c65b1bce 0xf245b84de98fea 0x2e142174b718b06) (w 0x16e42d787ca970b 0x194c3ca84be9bd7 0x34d413c827c897f 0x9e63d087c71a42)))) (q (q (q (w 0xdda3cac309178d 0x16bc40f4bc79432 0x37341b64ded8b72 0x1b7c19f87a10f8e) (w 0x2b8459288a5113a 0x2264284881f0e32 0x118c67c87731bda 0x4bc092865308ca)) (q (w 0x34121b6c40917aa 0x1e4c3fa87c7061a 0x1db424d85811032 0x49432987950a16) (w 0xdb42048bd5025e 0x8bc40c8d969bdf 0x12844068cf904f2 0x16e42d78def1bda))) (q (q (w 0x10245ea812f0ca6 0x8a4682427986da 0x1fd43e388530c26 0x2c94452889d0dba) (w 0xaf45524d058e9e 0x1c6c38c8b07153e 0x14242858d050db2 0x4bc1b682791132)) (q (w 0x1e542048bd5024a 0x375c0ac42798ca6 0x35da54fccf91726 0x10bc687815b17de) (w 0x20143fa87a11096 0x2c7a5f7c8a51146 0x1d4440f84eb0a12 0x2a7c6f68bef15c2))))))))) (q (q (q (q (q (q (q (q (w 0x1024329846508c6 0x29246db8dcc953f 0x2e6c40c880f1a42 0x21cc40686a10902) (w 0x194c6f58ded0942 0x12062d785b90812 0x1e4c429827504ed 0x126c2c088191022)) (q (w 0x16bc240850b0eda 0x96432987950b72 0x9de13c8257153e 0x212c55287f70545) (w 0x1d4415b88a30732 0x1b4434886990d52 0x10c415e83070da6 0x374c07f42a3885e))) (q (q (w 0x211c27381d08903 0x5643cb876f0f56 0xc445e044e78256 0x139c0ac80450ede) (w 0x2a4c3de40458256 0x1db6587842a89cf 0x184a3c9c4071889 0x85410d8d691772)) (q (w 0x20665658842901b 0x2e3a565c3fd1889 0x196c66f4b0f8a56 0x17a40cc88fe971f) (w 0x211c08d81cd085e 0x1dbc6f287ab0ffe 0x196c0ac89d10f2e 0x17542eb8cdf0256)))) (q (q (q (w 0x275a5dcc52b0b56 0x2ee62038bb9171e 0x27ea5e0c8a50ea1 0x1145dc4bef9492) (w 0x1e4c12c84070b56 0x6045d1404581fe 0x196c3cb897715ba 0x24440958cdf02b2)) (q (w 0x359458d497992f2 0x194c2d58b0f08c2 0x25d4329897912ea 0x120403e80ff008a) (w 0x12061f88ac6808b 0x180c12c8d830c69 0x1e7c0a849798c9e 0x5625d1c7f3161f))) (q (q (w 0x2f5e13f8bb997ae 0x1d92622c5770bd1 0x160c2f44d0589fa 0xca418f82b69a43) (w 0x19ec3ad89e29acb 0x88410e83629aef 0x35de33b8d769b07 0x107a6cbc5111179)) (q (w 0x1bbc1b34dd39b82 0x37be1bf8aa69baf 0x17b2022c0ff008a 0x1d726f8c15b13ee) (w 0x526f9cb770e22 0x11326fac11b023a 0xccc4604df78666 0x1160f180449bf3))))) (q (q (q (q (w 0xdca42ac71310a9 0x1b646fdc7fb142e 0x116a6fecb71085e 0x4246fa4dff8212) (w 0x2efe2048bbe9beb 0x3692303c6790c0d 0x96461a4e0184b2 0x380e084853a986b)) (q (w 0xd92702c2591ba9 0x96413d4cf599ea 0x32261d98c889c0f 0x1d2a704c53308b9) (w 0x298c0594e0b8e26 0x1444284850b0aba 0x11c427d84990bb2 0x1a942d5864703a2))) (q (q (w 0x1eac40a89a91bce 0x94412c825304ae 0x5645ea87970f3a 0x260c2ef812b080e) (w 0x1be403e81f71356 0x38363558b8294c7 0x1d72707c09f037d 0x16845224e118d5a)) (q (w 0x298c4b84e138d1e 0x11407f89a70ca6 0x38562308d2494c7 0x7dc70bc2590f25) (w 0x196c4d4897100fa 0x298e0228a6301fe 0x386608d83ed06c9 0x2dc403e84bf1755)))) (q (q (q (w 0x15e42bf87130812 0x12fe0fb865310aa 0x12fc1b68257153d 0x26ac4c1891b0692) (w 0x26cc4d3807d03ee 0xdb6022897114c6 0x1a1c2f4830d1a99 0x200c524884b15c2)) (q (w 0x142428582a30ff6 0x26a454f8b1b0a0e 0x9dc13c825904ae 0x260c48d891d135a) (w 0x1f43ca89b11356 0x10240fb89a70ca6 0x298c4d9834906da 0x9e213bc04512e2))) (q (q (w 0x9dc32d89a904b2 0x260c48d80ff0692 0x269c03e81f71356 0x1144b88a631366) (w 0x9e62de8cf084ef 0xda2151c6f90e0d 0x38044d4436d8a6a 0x11438486fb152a)) (q (w 0x12fe07f827706fe 0x1bd41128e150a79 0xf8c08d836506d6 0x1e562bb858311f2) (w 0x356435685ab1be5 0x11141d983e1175e 0x21543608cc890ab 0x24744d686f91596)))))) (q (q (q (q (q (w 0x36944d9485586fe 0x1f43ca825910aa 0xdfc325865b1352 0x9dc0f189a7097e) (w 0xd8a25fc0ff008a 0x1ba439f8cf51b36 0x1fac13e47958dc6 0xf943ca870a90ab)) (q (w 0x11413984bf1362 0x11607f827706fe 0x368207fc07905c9 0x19fc30742e58616) (w 0x101c1b9430b88c6 0x11c42a844bf8256 0x2a7e269846e94c7 0x2b2e28485bb0bd9))) (q (q (w 0x21aa274c4e90bd9 0x101c6fe480b9016 0x101c0e84bab8256 0x354c18a4cf18256) (w 0x101412e83709a9b 0x33e412f83749aa7 0x366e3e887cd0ee6 0x368627284e10c61)) (q (w 0x21c41344e989d2 0x21b43514da58102 0x114c22884929be7 0x385618784329bfb) (w 0x289270dc5d50aa1 0x1a643194a258256 0x18fc31e86409c3b 0x1cc270fc6f90c7b)))) (q (q (q (w 0x13f42454e218786 0x17b231dc63b1c47 0x17aa712c1f50a22 0x1f3c44e450f8a1e) (w 0x13640d880aa9c4f 0x32406782cd005a 0x107c1f08c6e8363 0x31be2cb853e859b)) (q (w 0x1cf2714c6890e79 0x1a946644e2b8d86 0x18ec3ad4e2d8dfe 0x38c61d1818e9c5f) (w 0x22b2719c0570915 0x11dc58f4e358a22 0x288651085ea9c6f 0x151271cc6d70a89))) (q (q (w 0x2a0a71dc5e914b6 0x1ab466584450d7a 0x1c4c61146bd97ca 0x2cc444e4c238b7a) (w 0xf3c4fd8e3d8e26 0x1a443a24e3f8b06 0x390e36b8b769c83 0x3916085808502ed)) (q (w 0x1f82723c5b71c75 0x13ec2454e4988ee 0x14cc725c5570aaa 0x19843874e4d8dfa) (w 0x31cc20f84469c9f 0xdc30f824a9ca3 0x5c402981769ca7 0x395e36b8e3a9cab))))) (q (q (q (q (w 0x2d8439b4e5996ee 0x396e5dd824a96c3 0x31ec4f74e5d86ce 0x1a3412186249cbf) (w 0x398e30286249cc3 0x208a732c52b0aad 0x1af2733c11d0212 0x141c3674e699ba6)) (q (w 0x39b623b85489cd7 0x2952737c6f918ad 0x39ce1f58e718b4a 0x18f25a1cb430bd1) (w 0x39d637d86570c0a 0x1dd273bc6c50889 0x128455b81270262 0x29b43184e79903e))) (q (q (w 0x294c62b4e7b8a92 0x29b431a4e7d8d12 0x3a0623085369cff 0x394a741c6f919ed) (w 0xc7c2224e539776 0x284456e8c4e9d0b 0x3a1e2cb8744989f 0x38ea630cc610e99)) (q (w 0x15e42d68e898a4a 0x35ae6b584329d17 0x8641b84e8d878e 0x4cc2a34e8f842e) (w 0x125403c88b29d23 0x114422985070a3e 0x2a461bd8a909d27 0xd3a74ac6050ded)))) (q (q (q (w 0x369c3f34e978672 0x155274cc34f1b4f 0xd429c4e9b828e 0x7ac5fe40358a6e) (w 0x3a7e10585fa9d3b 0x22943d8841b0399 0x17ba750ca1d0b7a 0xcb44594ea383da)) (q (w 0xcb603380790536 0xdac1b283451b25 0x3a9e19c88f69d4b 0x552754c0f702a9) (w 0x3a9429e4eab83ee 0x56403e893e9d5b 0x347429c4eaf8706 0x3ace25f896c9d63))) (q (q (w 0x171c75aca3b0a95 0x3ae606f844e9d6f 0x3aee2da84091475 0x199c4c78d19127d) (w 0x115c229864b0cb6 0x114c5264ebd90c6 0xd475c4a4d88aa 0x15c62b585710a72)) (q (w 0x330275fc6991ce9 0x114c09f8cd30b8e 0x114c7484cc188aa 0x1ab43b04ec188aa) (w 0x3ae60898eb89d87 0x2932762c51f0bf9 0xd140c74ec79422 0x1bfc6524ec98686))))))) (q (q (q (q (q (q (w 0x34ee69d8834994b 0x3b2e52685b7027e 0xce41e1887916c9 0x28ca5b2c45708aa) (w 0x113c0c5803103fe 0x2960528a329d9b 0x2654227818b0012 0x3b460ff818a9d9f)) (q (w 0x4fc22a84531d6d 0x114c69d854a9d6f 0x174c3b04d3b88aa 0x113a76ac6ab1da7) (w 0x144c76bc0130012 0x3b6e0fe818a9db3 0x91a76ec7030aad 0x18c44c74edf85aa))) (q (q (w 0x1d12770c6990d4a 0x114c68c4ee387d6 0xfac3a04ee588ae 0x3b6628c8ed89dcf) (w 0xdac1a2823d089d 0xdec1b54ee986ca 0xd0c0c84eeb847e 0x16943a14eed86d2)) (q (w 0x3bc61f4873e9ddf 0x1d0234ac6950e3a 0x4642274ef38b42 0x246441a4ef581be) (w 0x28c651887409233 0x3bde38e818b0b4a 0x4cc59e85b51475 0x62a77cc45508a6)))) (q (q (q (w 0x260c29580350b4a 0x2684204844f1df2 0x1bb45184ef79dee 0x28c62278597006a) (w 0x151c329889b1059 0xecc0908957127e 0x6fc0b78385071a 0x114422a845302ee)) (q (w 0x7542038eca9df3 0xc44c58ef91df7 0x14fc4c1846d0056 0x62c08985a51566) (w 0x28c44c38ef711aa 0x2d02518c44f02f2 0x64277bc45708a2 0x25b277ec7410e42))) (q (q (w 0x28c62b889991462 0x11442298079174d 0x3c061bf8cf49dff 0x15c42d283eb1df9) (w 0x14542ff4efd9462 0x2aae1c48aaa9e07 0xd44782c78310b5 0x114411686151e0f)) (q (w 0x24fc64e898b08ae 0x185639f867d1556 0x185251aca3502a9 0x111a30ac33901ee) (w 0x185446a838b1db6 0xebc1d48f0112ae 0x23d40c783ad0746 0x15c42278a311dfa))))) (q (q (q (q (w 0x31404746159332 0x111422381731556 0x28d450440c58716 0x255c4c18a3181ee) (w 0x7742298365154e 0x13ec2ab4a358256 0x260c37e8aab8aaa 0x1e5c5088a091db7)) (q (w 0xdfc4ab80f702aa 0x31446a812b146a 0x114c2cb898703ba 0x141d4818511ea) (w 0x39c07180e901be 0x3164ca84d70026 0x6161c5820b02e1 0x111c22682f515b5))) (q (q (w 0x63251ac995122e 0x2b6e1c58a3503fa 0x28d651a81a50319 0x2f6277ec6fd0aa9) (w 0x2f6622a845303da 0x2f64784c597130d 0x23d25ecc13301ee 0x255c76d8bd90b4a)) (q (w 0x2b6c46a8a3506fe 0x1cfc26b8013018a 0x38c07489950e82 0x4ac51c85e8818b) (w 0x4a51ac1f7080e 0x38c07489951556 0x268256dcef30dfa 0x23d454181f117c6)))) (q (q (q (w 0x166c2d384d7130e 0x1d0422a84530aee 0x2f661c283648b4f 0x1d6c30c86b10c0d) (w 0x1be454186f70e0e 0x29c45f185ab1342 0x3a40f4845508a6 0x67a30cc57701ce)) (q (w 0x3c223d3c34f0f4e 0x169c00987410c32 0x3144b68adb1306 0x1f7c1a740c5932a) (w 0x3a444245a790f2 0x13ec2ed461981be 0x3adc4c185550aae 0x3a420486191342))) (q (q (w 0xd9230cc9a101c6 0x16845594adb86fe 0x339e19c8ce697c7 0x1fb275bc38b154d) (w 0x3adc46a8ce70f9e 0x3b6e19c845708aa 0x152c41a87f51485 0x3b6c4c1813f0b8e)) (q (w 0x25b456d89570836 0x1c4438e89a10c32 0x115422980c50dc6 0x632062c0e701be) (w 0x293230cc3a307d6 0x23dc3f98edb969a 0x6341f889570672 0xa02779c96d0746)))))) (q (q (q (q (q (w 0x196c7264f098f7e 0x260c07186fd0e0e 0x185406286191de6 0x1e9a062c9990ae2) (w 0x185619c83cf01ee 0x2aca30cc4d10a75 0x14e23d3c52b1b7a 0xcc414d46198c32)) (q (w 0x1f403c893f1166 0x5640338ebd1d5e 0x36f66de85389de7 0x1e8441882511de5) (w 0x115474888350266 0x34743d3898308a6 0x160c0bc861512ae 0x23d44c381ed133a))) (q (q (w 0x3bcc6058b869de7 0x3a444168a1f0266 0x1e9c4c1845308aa 0x7b430a89571a3a) (w 0x267447a89870b06 0x3b2456d47a782f2 0x1e9c1d983c912da 0x5e430a89571a3a)) (q (w 0x261c0f6899d0b06 0x2e9c45947a791ea 0x11442298067010a 0x36f4074818a974f) (w 0x1e9e3d388d51d72 0x2145d381f91165 0x3bec0a4816e974f 0x113c77a8179174e)))) (q (q (q (w 0x1b825d3c52b1306 0x255c38983391d7a 0x2ba46208a0d1342 0x1b9c22b84550716) (w 0x3be44c54d1d8dea 0x14fc236802b0062 0x25b477d8ba70aee 0x5e429589831a3a)) (q (w 0x113c77a80c5133a 0x3c141a64ba79332 0xce41e1822d16c6 0xe144b6893f12ae) (w 0x262c0bb838b071a 0x14ec0d2846d0056 0x115c2288ba70a72 0x3bd44cc80c5133a))) (q (q (w 0xa8c4d04ba7889e 0x184c5ae864b1a3b 0x1f943c18857112e 0xf0c22b8451069a) (w 0x141c19880d09d93 0x7dc77f88b30bde 0x35bc2028d4c9de7 0x201450f842f0866)) (q (w 0x8c4779884f108a 0xf0c1c782731d92 0x264c48a83490672 0x23540fb8eff084e) (w 0x3be477689569df3 0xac0d281a90356 0x15dc236898b1b26 0x14ec5d3899d0a72))))) (q (q (q (q (w 0x15c406287a71dea 0x3bb64c3844f1332 0x10cc1838ebd0539 0x3bcc4278849100a) (w 0xf0c764822d127e 0x3bb41b589570672 0x11b40158d931316 0x15dc0d581a9034a)) (q (w 0x113c77a85390a76 0x2e9c46a81f7133a 0x15c44cc80c50f4e 0xc1c14b41a9930e) (w 0xd342198251044a 0x255c19c83c317ba 0x1f4386893f1d5e 0x1e0c40288311d7a))) (q (q (w 0x20d43d0815900ce 0x7dc22984551d22 0x3b9449f4ec98266 0x14ac76489829ddb) (w 0x23544ce81a90dce 0x266406287a7174e 0x1d720d4c9870ae2 0x26841fe875f0a02)) (q (w 0x1f3c3fa871306e6 0x3a4419c8835105a 0x3c04004813312ae 0x14ac0d585a31306) (w 0x14fc37386ed0dea 0x11544ca84530a76 0xe2449f4ec988ae 0x3af46ad870d1de7)))) (q (q (q (w 0x260c7488831102a 0x115422986e70a56 0x255c1288bdc9df3 0x24fc1c48ee90532) (w 0x20c440a8ebd1ab6 0x3bee22a84531d22 0x3af46ad8ef319c1 0x1c4c3704d5b902a)) (q (w 0x2ba44ab89a10672 0x115c22a83891dd2 0x20444298ef68dc3 0x1143298b9b12ae) (w 0x260c6ad86e1127e 0x262c22884531df6 0x356e2418a0e8dc3 0x3be429c81ab0dc1))) (q (q (w 0x11b40158d931316 0x26740d4896d1d92 0x2e9c46a844f1dea 0x15c44cc80c50f4e) (w 0x175c77e41a9930e 0x1b8472389828dc3 0x4ac0f18ea11342 0x1b844c14ba788aa)) (q (w 0x2c24723cecb1342 0x25b40f484070786 0x2e9c46a81710716 0x14e42bb80e302f2) (w 0x3a847234ba781d2 0x25b409581e3080e 0x255c5ec8adb11aa 0x6ac0d28013174e)))))))) (q (q (q (q (q (q (q (w 0x38c07385390c32 0x1e9c77a81a901d2 0x26642b88179132a 0x39e4c380c5133a) (w 0x25b20d4c6511dc9 0xce44ab47a783ee 0x37ec2174ba78f9e 0x3b263338eec9c8f)) (q (w 0x3b2e1c581fd02e1 0x301a774c3110861 0x3bb62038c078786 0x24fc4c5838d18ad) (w 0x3bce37c81a90c9a 0x335276cc9951db1 0x7fc0c682a90752 0x3bd648b8ed90bfe))) (q (q (w 0x37c07486190025 0x14e277cc9950316 0x3ae42cc8ecf01d2 0x3bd42e98ef903fe) (w 0x14fc0748ecc9d9f 0x3a675c85990a72 0xf3c43c87fb13d9 0x6144ab896d0672)) (q (w 0xe8c06f80e317b2 0x23d40c6818b075a 0x1c4c22b845501d2 0x267476780df9342) (w 0x3a437c80de81d3 0xe2c38740df933a 0x101c5a88a4281d3 0x115422985d11306)))) (q (q (q (w 0x389c59741858b56 0x16ac0c289a10e26 0xeb619c845708aa 0x3144cc857101bd) (w 0x2e345cd40df81ce 0x262c5a8cee510ca 0x114c3338661127e 0xdfc5d34b9b88a2)) (q (w 0x218c4508b2f12da 0x1c4c22b845510be 0x255c1d6896c9143 0x3b9449f83830712) (w 0x2e6c38785ab1142 0x1bec32d87069143 0x2286450898f1737 0x24fc772807d10b9))) (q (q (w 0x1c3c6328667131e 0x2ff242ec45108a6 0xdfc4b68ba78792 0x15dc47a861512ae) (w 0x17fc2fb81d5034a 0x228442e81a582f2 0x195c41746159db2 0x2286099854a90bb)) (q (w 0x39c4cc85710c29 0x3144ce80df11aa 0x115422988a08c2b 0x389e20d8ce69143) (w 0xce440d8eb98fea 0x206e389845708aa 0x3b3638386fd1305 0xdfc3874ecf9142))))) (q (q (q (q (w 0x228c597896d1deb 0x206c4ab8ecf169a 0x1c3a767c64b0b56 0xce440e4ef98c96) (w 0x2076389845708aa 0x6967678ed90349 0x1852767c5950a7d 0x15c4062899d034a)) (q (w 0x266407380df11aa 0x266430a864b0e1e 0x6964cc8d1d018b 0x1c441fe8ee10eb9) (w 0x1fd43e7886306e6 0x114c41a882d1062 0x192c37c845708aa 0x115422981331d22))) (q (q (w 0x23d42cc8ab28ae3 0x3c1a30ac0ed01ee 0x24fa770cef7045a 0x262c7708ef78cce) (w 0x15c44c186150cc2 0x255c19c81a50c96 0x3144d080df11aa 0x263a073c99901ce)) (q (w 0xe0c49f865b16a2 0x192c2288453154e 0x21945a68e90834b 0x263a30ac45508a6) (w 0x260c30a865b1d92 0x1be4383864b034a 0x18560f08158834b 0x262c5a8c6610e0d)))) (q (q (q (w 0x268437c80e7034a 0x266406f88d5018a 0x9644498866818b 0x263a06fc64b1dca) (w 0x1842aa40e78cb6 0x3b9407340618aa2 0x125c40780e795ba 0x1144229807d034b)) (q (w 0x181a449cef70c96 0x43c0c78c290cc2 0x121c242800f0c32 0x14ac03085570ade) (w 0x265444988d5028a 0x224e37e80c50016 0x10c2614c4850aa5 0x182764c40703d2))) (q (q (w 0x1fca772c6fd0a56 0x101c0e68ef78f5e 0x3aca77dc12b097e 0x224c66f4eb38712) (w 0x3bfe02f85569127 0x25b2780c5190c01 0x7541028d3b080e 0x1bec6f34d3b827e)) (q (w 0x207640e89569bcf 0x1e9e757837f0f4d 0x39d270fc6a51c3d 0xd744424e758d4a) (w 0x1c3c37186e70e82 0x1892783c5970e0e 0x1b9439f835b86b6 0x1a24383870f0dc6)))))) (q (q (q (q (q (w 0x46c7184f0b8cc2 0x38c62cb8a411d0e 0x180463781a30315 0x38c434786c308de) (w 0x165c001800b10fa 0x38c64c38f0b1e0e 0x1b8c23784d30e79 0x165c3858c531e17)) (q (w 0x1b9c30d870698a7 0x11ba786ca4118de 0x31bc787c6890d1e 0x1d02788c5971482) (w 0x1c1c08f86e3034e 0x3b8449f8667071a 0x255c4c58c530c9a 0x314e78880ed0b2e))) (q (q (w 0x2a6c1d181a7031d 0x165c43e8f1118a6 0xce44c380030016 0x63e4c78e3112ae) (w 0x15bc27a8519001d 0x5620d3c5fb0c02 0x16640c54c5380f2 0x38c64c3800b0ad6)) (q (w 0x33044d086f919a9 0x6244b682a90752 0x3b440ff820b0ade 0x34ec0c54189922e) (w 0x62e0bc85ab0ade 0x20540c58e930bed 0x62446a8e911062 0x63c4ce8e31034e)))) (q (q (q (w 0x2c22a899508a6 0x224c0628983130e 0x9645ee41899736 0xe244ab88d5127e) (w 0x1154229837f0716 0x63e12c877a8317 0x69e0d48edb10c9 0x1a6445983310da1)) (q (w 0x124c31885070a22 0x34ee22b845108a6 0x23540fb813302b1 0xa6c0c5838d12da) (w 0x1b4434c863904a2 0x144445983310102 0x115c22985070922 0x3af469d88350f42))) (q (q (w 0x2934418881510c6 0x3bcc56489a08317 0x25b40fc807911aa 0x2b26198832f1166) (w 0xea45aa844512d9 0x8ec15b89570746 0x26841288263047e 0xe34779829b053a)) (q (w 0x19344c58995122e 0x8fc5ee89568753 0xe24196829d04a2 0x38c6033845508a6) (w 0x3a9c4ab87a71545 0x23540998e3112da 0x12540338ac90752 0x34ec326898b0316))))) (q (q (q (q (w 0x20544318ebd1086 0x20c450887f50f42 0x69c49f8a4d106a 0x260c062845108a6) (w 0x6245cd898f1126 0x6262da8b2e818b 0xa6a0c5c0ed069d 0x2afa0d3c083070e)) (q (w 0x1e9e29583a9821e 0x1d02449c3b3158d 0x1bb40304a4d8dda 0x3bdc1b94aa38dc6) (w 0x33044ce4ac9839a 0x31606289989983 0x34ee10283e30375 0x101c718c1e1085d))) (q (q (w 0x1b4a768c3b31d27 0x3c76c4edb865e 0xd1429980ea9db3 0x17da770c1430206) (w 0x14bc29c4ef38ba2 0x27f652489fc9e23 0x112a76bc00f1dad 0x3c4e18d829505f2)) (q (w 0x3b626e8c6891ba1 0x3b5a76cc513132a 0xbd43674995932a 0x30a60a28c289daf) (w 0x19c0b74f158b9e 0x172c2e789949e2f 0x173439185749e33 0x13d427b87609e37)))) (q (q (q (w 0x2d963898b649e3b 0x262609f8b111311 0x133429b86ed0e79 0x82c2ff4f1f8992) (w 0x3c8e2ca85f69e43 0x1772792c6670e1d 0x2ba425384a3154e 0x2f8a793cf23070a)) (q (w 0x26742ee8aa702ce 0x82c4b683ad030a 0x165479389570c02 0xeb625384a31e46) (w 0x1bf45f1c6670e0d 0x228409989189e4f 0x3c9c1c749198672 0x260c795caa71e53))) (q (q (w 0x6144d084091232 0x266446a8349084e 0x1dc5d141858b56 0x2a9c1c4893f19ce) (w 0x24644c14ba38256 0x295248cc5ab1746 0x106c4d08ae9087e 0x22cc47a80f71232)) (q (w 0x6144b6820d040a 0x166c2fb860103aa 0x6164cc83ad11aa 0x17444c185710e0d) (w 0xce440d89a10df2 0x16542fb899d1332 0x26641d688d5030a 0x2a9c57485dc830b))))))) (q (q (q (q (q (q (w 0x15c625384a306fe 0x18643738eaf0e15 0x18040ea815501da 0x4cc41a87a10b2a) (w 0x17761d688d51142 0x3aba073c64b01cd 0x78449f80e70f2e 0x2a9c38383830256)) (q (w 0x25b42ee89830dfa 0x16ac1d688d50ae2 0x196c0d4898e81cf 0x255c0738f22875b) (w 0xe3a073c999030a 0xdca0c2c1ff040a 0x26244d045718812 0x115422985cd0bbb))) (q (q (w 0x174c2ee481b8b56 0x1154229881b132a 0x177678c89830b56 0xddc1d684091a39) (w 0x20d441887f510c6 0x25b412c81331142 0xe141bf893f11aa 0x260c2ee89570706)) (q (w 0x33022eec5ab1e32 0x337c4d089831e0e 0x23544b680df0546 0xe0c1c2837f127e) (w 0x1dc5e68db881bf 0x83447a88b301ee 0x24fc1c7818504b2 0x23544ab833903aa)))) (q (q (q (w 0x26745b289a0830b 0x25b42bb85970546 0x26640c283891143 0xe2c450418592ae) (w 0x6164ab8999030a 0x24fc0d48adf16c5 0x61433086671316 0x17dc2ff80df12ae)) (q (w 0x263c22b84510bba 0x37e4cc80e71736 0x2ba44c18c831341 0x6a412c8863154e) (w 0x37c3878667127e 0x26642298b9b131e 0x3ac440e89a081bf 0x12545c6852d1e36))) (q (q (w 0x162c062845108a6 0x39e06f850700fa 0x12520c2c53100c1 0x6144c18e911426) (w 0x1154229807d01ce 0x39e06f850708a2 0x37f224ac64b0e0d 0x260c2838ec7101e)) (q (w 0x113a2eec0df030a 0x14b401a8539020a 0x235424a85dd0b16 0x37c76c899901ce) (w 0x12562c5857481cf 0x39c06286e30dce 0x3b62073c0df1db2 0x1c7c71545dd8b1a))))) (q (q (q (q (w 0x37c38385dd1db2 0x20764cc80e7133a 0x177406285751db1 0x267440e86e30dce) (w 0x1c1a073c0df01ce 0x9644c786fb075a 0x20c43fa886306ee 0x4fc20d854b106a)) (q (w 0x260c4ca85cd1342 0x39c2d58f1909ea 0x37c4cc845508a6 0xe0c40d895681cf) (w 0x2f8c4cc45dd9e4a 0x3b6240dc0e7127e 0x1b8c06f80c5092a 0x2652062c81b0dce))) (q (q (w 0x260c06284f50bba 0x39c49f881b0dfa 0x37c28c80df1332 0x37e1e1834c818b) (w 0x2f02073cadd0c69 0x299c3a844958fea 0x206e38e8c9c8bbb 0x260c4d085b513dd)) (q (w 0x21945a68eb715d2 0x196c49f898f075a 0x11541c5870f0cce 0x268240ec0c5130e) (w 0x1c2c4c186f90ef6 0x3144c38453154e 0x263c12c881d12da 0x2d8c4ab83850cb6)))) (q (q (q (w 0x115c1d6885f10a6 0x19844c58667127e 0x43c55943ad88a2 0x22861d6870688af) (w 0x1bec4d0818f131d 0x261c22988a10df2 0x24fc40e896d018a 0x3b341d6870f071a)) (q (w 0x75450143ad875a 0x25b4197832d0896 0x1be44d085b51d76 0x11545ee82510e12) (w 0xce41b983fd08a6 0x29ac4ab88350fea 0x261c76088311d7a 0xeb446a8133018a))) (q (q (w 0xcb604f80d0818b 0x3acc062481d8a3a 0x1fd453589570672 0x3b044188ebd106a) (w 0x263a062c3ad11aa 0x31449f81a9105e 0x3b0441888631d7a 0x1c22062c3ad11aa)) (q (w 0xfc454d41a986fe 0x3160628ecc9143 0x1f4062864b0349 0xeb446a845108a6) (w 0x24fc33380c4834b 0x13dc36540c5834a 0x24546a641a58da6 0x3144cc43ad9326)))))) (q (q (q (q (q (w 0x114635786ca818b 0x10ba46ac2730cd1 0x16dc2f448f583e2 0x24662458550922b) (w 0x18642d484ad0ace 0x261e08a8ab292db 0x188a4c4c5310aa9 0x14da4c5c6271dbe)) (q (w 0x4541b3498f8b2e 0x265625385da9327 0xd9a4cec3110855 0x1d6a4d0c23f0206) (w 0x174c6df4a138ba2 0x2d8e1e1842e95bf 0x2d9625185131c19 0x38225d1ca3d06e9))) (q (q (w 0x1c0c2a98555090e 0xc6618c8a8e9783 0xfcc354831b0d95 0x1bfc31f4a8f8e8a) (w 0x190c3818b6a979b 0x157c2504bdd8c82 0x1bfc3234cc1898a 0xdc1234d1d8d4a)) (q (w 0x36fe31182d11a9b 0x1cf43758dfd8c4a 0x314a704c6891536 0x2132706c1f50266) (w 0x238c004800f0026 0x4cc51e83729c57 0xada757ca11142e 0x1d0439e82d9073e)))) (q (q (q (w 0x3841ab83469d63 0x3ace0eb8ea886af 0x386a455c8ab069d 0x2bfa70dc7010a62) (w 0x17b257fc713079e 0x8d275ec51103ce 0x1dcc3da81411a62 0x1cda3dac7d10f9a)) (q (w 0x2b0c1e6834d0586 0x16d45784d31943e 0x11dc3bd4ec18812 0x1be437d8937124e) (w 0x86406f477b842e 0x29b42a440df842a 0x2dda536c477198e 0x552763c5830792))) (q (q (w 0x11dc5024d919b22 0x39c3fd4ecd80fa 0x85c23b863481cf 0x4742864ed98436) (w 0x3b7e0ed842e8a1b 0x33a78cc67d0c21 0x55278dc51f0412 0x2a042a24f2383c6)) (q (w 0x82c08a8c9e9503 0x1a3c5414f2d86fa 0x3cc62cb89869e5f 0xd9a799c64b1db1) (w 0x4cc1ba4f358dea 0x3ce633387089e6f 0xdd279dc07d0f25 0x1bfc5f24f3d827e))))) (q (q (q (q (w 0x2a9a7a0c6a51e7f 0x11c46594f43870a 0x2c0c31a8121126e 0x85c50b8add06ea) (w 0x35f2659c21b0432 0x1c1c3258cb30f7a 0x85410b8b8f124e 0x24441c189090dfa)) (q (w 0x2e3e1c288cb06fe 0x9dc659c66119bd 0x232c5c7891f0a82 0xe0c484837f070a) (w 0x2e3e591874c84ef 0x112a13bc277154d 0xc1c4658d7d8416 0x35a468383fd00fa))) (q (q (w 0x219c3fa87c71d1e 0x192c3338ed91212 0x246c63289270e1e 0x2c0c49b4d0784ee) (w 0x244410c821715d2 0x3ccc4934d079a0e 0x218c3878d698cb6 0x9dc48d8d070fe2)) (q (w 0x249c3288ed89a0f 0xe0c48487070df6 0x4cc1ba87f110c6 0x9dc48d83851196) (w 0x3a3e10c82171a0e 0x1f0c747864b1ad9 0x232c09983750fe2 0x341c1c183851212)))) (q (q (q (w 0x9dc48d8219042e 0x86410b8f3c9a0f 0x1fd413b891b1d1f 0x196c4938ed910ce) (w 0x3cce32582771236 0x3cda7a2c3850e15 0x264a79bc219042e 0x249a7a3c70d0dd2)) (q (w 0x229476c874b1d7e 0x16d43f887f510c6 0x1c4c2da874a9d7f 0x3d2e7998ef49e93) (w 0x3ccc1c2877b0e19 0x9dc48d8d07123e 0x24227a6cf4b1222 0x1e7c0ac807d15a2))) (q (q (w 0x3cdc0fb87f30ef6 0x24447a688cb0266 0x341c48f8f331e96 0x1d8213bc2771236) (w 0x9946ec477b9c3a 0x37663fa8f3c9a0f 0x2f7632184f317b9 0x2eba70ec6a51731)) (q (w 0x31767288c7318ba 0x23aa13bc277125d 0x3b40878353079e 0x9dc48682150432) (w 0x3946330892286a7 0x3cce32084fd16d5 0xdd448f8ebf08dd 0x4842cc802b0c96)))))))))) (q (q (w 0x5dc30c870f126e 0x14ec5748ecb0a72 0x24bc0fe8219042e 0xe2c497491f9222) (w 0xf3c4758911123e 0x8541a980df069a 0x24343e785231586 0xd4e10c821b04ee)) (q (w 0x247e13b80df1219 0x242475fc3891e71 0x3b6449386fb1ada 0x1fc443187c3125e) (w 0x86410b813306ea 0x1d97 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,128450877253388956818538501),(26,14765670533),(34,8412530502476195242009),(37,13208337187768711176199),(39,129659876868988179732037639),(48,1108007568553951367),(82,544759511306622050728527675525),(88,3189150858733424164177580376735061221264506897),(91,38884340957047103400135936313234882695),(98,67),(109,124824616366432827151122451),(111,1387177409069359139),(115,11843278126314204741670),(116,136904768495769),(127,12101532540045589946385),(169,10330847735215691055112),(192,1612345298226110505),(194,1108007568822427783),(196,14093884498192760496193),(197,1387190602873348146),(199,38387195238940657773453353),(210,129757943029936),(211,70124818773587398310961287),(212,1121531562716307637),(216,66800826099900788803485832),(228,10551758312384275628054),(282,10773348923201055662084),(283,10773348927599370608644),(291,810742502202318980),(292,1026919682631073957),(293,1026915284316102788),(294,1026919682362613892),(295,1026919682631049348),(304,10847144907794660253702),(309,101716705206406),(310,126455515512999),(311,126455112851590),(312,126455515504774),(315,1482787),(316,4685968444011913281568),(323,1148555905367113890),(337,17114800360),(358,5172593863207279797479064707793044),(359,76473192157747075364536482),(370,1441187618040840209),(379,9408965512751396298927),(389,13134644787616005505101),(396,8633945523490613698722),(403,1116998822943662096),(406,62871706577752443885592712),(419,102266662445202),(425,15385273676944418463779),(427,102266997989525),(429,71335183677961894706487477),(438,8154348193072454975652),(468,139102315061401),(470,20251647521559262446026768),(488,2535603289261842429467073706270749),(489,163423802475829895813851561988),(502,8633927506343123763357),(505,9335106447525364908189),(507,9298023808193998979227),(522,1720444884831944763),(527,9408893426020367302818),(551,80273342496835),(552,1062977069301235887),(555,120960708747417),(556,887298196832829572),(557,896305396087570564),(558,950348591616016516),(559,124804368744580),(563,1459221259950268420),(567,125358017388676),(576,139101979713693),(580,8781695131860396802182),(581,126457663250566),(586,1400689310483333182),(592,15053020595190753755202),(594,923326993851793540),(597,932334193106534532),(600,986377388634980484),(602,119860593524899),(607,170428664791065),(611,15385147562957692182545),(627,163281637883942),(628,886471457437845056170932953120),(646,828761849185247365),(647,106389051217826614702506001),(660,1801489334743490578),(681,122060220711062),(684,11363464594523139842073),(690,126035018123768025208995866),(696,1396185707835703318),(723,36875853429412795251048468),(750,38387453493361538668937248),(771,15436906723),(773,9408956492909435797708),(778,1261043631469543432),(780,14094540948),(797,131407277514886),(798,9187586565073144701154),(824,9335043396581295685780),(825,210015244607582),(834,1639370194458083372),(835,4259615213975922570278424086425014243451830306),(842,1148557008569901229),(843,1135037413527748780),(848,1648378493358686254),(849,1648386740299874350),(859,1144045712428351662),(862,631425893670486598187381883042),(880,9408960992110681120918),(915,9076816018191838306482),(916,1144052860663316666),(939,77078097816453000413569202),(944,140203706269886),(945,963869838073323654),(947,14351864145614343290884),(948,170432825442329),(949,14499438098204019703812),(950,10957658747848140128288),(951,3449113),(952,14352044302795457003554),(953,14942159955973048942596),(954,15089733908562725355524),(955,7748447747163028619411),(956,15385147558008749203476),(957,886442145340542819275419435046),(958,14499618255385133416482),(959,463922444504473622),(960,3449175),(961,3547445),(962,1860056471401144358),(963,14352044320389790793794),(965,3318031),(966,3481873),(967,14499618272979467206722),(969,292754868647698440),(970,76473671809121789301661864),(973,2629913),(975,3514649),(976,3547417),(978,3416349),(979,139102650605721),(980,3514653),(981,3383583),(983,3514655),(984,3547423),(986,28317776298909169624835091371251501652261040439300),(992,3449129),(993,3481897),(995,3547433),(996,14794766178158820032578),(997,14942340130748496445506),(998,14610298719827390726178),(999,1878068121400131634),(1000,14905446625006743552034),(1001,15089914065743839068194),(1004,11252811141231138619396),(1006,12101532542244747280389),(1008,29319919505397767626555414),(1009,3121461),(1012,2150098843603384418178676142686212),(1013,2548009),(1015,3449143),(1018,3547447),(1019,12987079838376621506589),(1020,80273342496875),(1026,3547457),(1027,1720444885033402430),(1029,2990405),(1030,3837377668280098250760),(1033,3449161),(1034,3481929),(1035,1932101420115869704),(1036,1589840494832894014),(1037,140204712960188),(1038,7563957791726800871560),(1039,14610298737421724516418),(1040,3318109),(1041,756685010740740136),(1042,1026900988382969956),(1043,864771401797632064),(1044,1134987379439861884),(1045,15237582613719651172374),(1047,16712007911),(1049,31435871731117794429026326),(1051,1143994578694602878),(1054,963850593599782998),(1056,1035908187637710950),(1061,3514721),(1062,684627416702812184),(1065,3416421),(1066,11474343210751126437896),(1067,3481957),(1070,16711999717),(1072,3449191),(1073,3481959),(1080,1008886589873487968),(1083,810728206269186100),(1084,1860053722890649650),(1085,657604719426961424),(1086,16980345051),(1087,572024229395562561),(1088,881506399244266231986032812052),(1089,1148557008301211796),(1090,139103322128532),(1091,1134992872366907445),(1092,3210026231941520687133),(1094,1481701871268839432),(1095,107598382910851808959569961),(1096,1116978477883990077),(1097,139101979516989),(1100,38386973864497125750259737),(1101,126034354072493372836585513),(1104,1139536614571548829),(1109,419245489656327939787882393938688118669316),(1114,68915560935102388437680265),(1130,1117020816129425449),(1131,136354073264332),(1146,11806353092076257116189),(1147,170430141308978),(1162,1585320401323089952),(1164,74357424408490929508958342),(1167,169333179818019),(1174,210560637878294),(1184,69827377684533),(1196,623990997887383082222459519124),(1206,41875671909507474378996829068725485702),(1207,1071984270032773325),(1212,3800484181232660586504),(1218,1139548160584810669),(1219,120960708944025),(1220,1108007568822427798),(1221,70126147164355531113824388),(1222,631425591623309979134427627668),(1223,139103322128580),(1224,828761848245551251),(1225,828761849185206425),(1226,1144037465621381325),(1227,8449437547607555735699),(1229,136349240836228),(1230,96716463925156081215733777),(1231,756688860038086696),(1232,69217792390006045798506643),(1233,1035926876180766772),(1269,175926223011872),(1270,175926223011869),(1271,1540287703718486098),(1272,12618036870511105556559),(1273,139104865722396),(1274,76473782579684604398510133),(1275,2892057),(1276,29319919527889374464344072),(1277,1720444885033271358),(1278,227057674985566),(1279,1720444882952806462),(1280,1265563178176659478),(1281,28412966809682178847457288),(1282,436896997308571656),(1283,108313439240333),(1284,1540284404713701401),(1285,7121289988699581522068),(1286,869294245831483545),(1287,1148536116574019782),(1288,3383639),(1289,9408965512754617917655),(1290,31133308234813112372609032),(1291,3383607),(1292,2547993),(1293,2287634973514098982932),(1294,210015244755041),(1295,3416445),(1296,14056855885013754445856),(1297,37783433323428041827393568),(1298,170428664692761),(1299,3456788386828941772213592664506104151971774468),(1300,1261055726567235604),(1301,140203706269907),(1302,9408979023552426016954),(1303,102265387180181),(1304,240186664340723270208700227606),(1305,66498963579883003948712076),(1306,4685909895569302102041),(1307,1265563178176757782),(1308,1589840493758890006),(1309,1544804497485185046),(1310,1540282755446104086),(1311,16846127252),(1312,139104060407956),(1313,170430141284405),(1314,140204713017564),(1315,1148539965200285846),(1316,3383679),(1317,4686035995259021279292),(1318,139102986592444),(1319,11363568183911840456729),(1320,101715093749800),(1321,139104798736604),(1322,140204712886460),(1323,120960373399705),(1324,1950094376940568608),(1325,2892119),(1326,1121523860832256040),(1327,140204712960220),(1328,274854729019115366590001463342),(1329,1108007568553951303),(1330,38388006895683750760792096),(1331,1724931989905735712),(1332,101715093651496),(1333,136904768397481),(1334,3800484194429417340950),(1335,2548021),(1336,29319919527919614859722784),(1337,2892097),(1338,1445708813008764960),(1339,2629941),(1340,15827743316089871400992),(1341,15348127970173423058976),(1342,1878030185027371028),(1343,101709120864280),(1344,115465033918161135642271766),(1345,140204713017532),(1346,1720444884831944769),(1347,3137857),(1348,2629943),(1349,84122639171612),(1350,1112492474403037332),(1351,5132034008153136093906886458622109),(1352,869298094323605664),(1353,227053312294950),(1354,136905774579798),(1355,756688860037414952),(1356,136349710721076),(1357,139103590645948),(1358,139104060145843),(1359,130307430326404),(1360,1134991228737126452),(1361,138003609215111),(1362,2150158270771006118241827568320546),(1363,16711868600),(1364,103366442524819),(1365,1108003719927685270),(1366,9408979015856314253487),(1367,1139548159443738805),(1368,139104999931965),(1369,14765711508),(1370,1441221706257014832),(1371,983027757818548724375484547076),(1372,1139548159443640477),(1373,17614360195764927671581866039235985412),(1374,38388006895683750760939552),(1375,139102315061396),(1376,1053947328648847525),(1377,3416373),(1378,139102986543292),(1379,139101979771037),(1380,3468267136524231065622),(1381,193520556695584),(1382,4686035992508765700128),(1383,140204444549304),(1384,1121531562716209321),(1385,6641553030194527731764),(1386,7895931627206777421888),(1387,4746658316117371903496272915652744),(1388,139102986403949),(1389,9187347846801680384148),(1390,3383655),(1391,1148557009711014095),(1392,1720444883154198590),(1393,1139541563179573456),(1394,13171443699621292458022),(1395,1139534415682732237),(1396,17114800312),(1397,1139548159779184797),(1398,8634089650774794084512),(1399,703187724824897537175839735820),(1400,115465033918152339079282710),(1401,1071984266475577509),(1402,9334921797191997825177),(1403,1400655222401368096),(1404,227052506890262),(1405,3121509),(1406,1391681012522254396),(1407,14020097521897922011165),(1408,38388006873149807557754918),(1409,1396185707835703334),(1410,1855518784765788192),(1411,4685765761686709780512),(1412,38388006873149807692054560),(1413,2531625),(1414,6789122481387425824901),(1415,15827450544176243048456),(1416,11474298200046573240342),(1417,37783433305389451108974621),(1418,38386973733877892142907421),(1419,1585320401457348673),(1420,21103746043025664075431042373938323519),(1421,31435650401713008196976648),(1422,31435650392705809076453384),(1423,31435650401713008331194376),(1424,1148557009711120606),(1425,3137847),(1426,4686022485557972975654),(1427,684626310949175305),(1428,10551960975468025610262),(1429,31435650392705808942235656),(1430,9335106447525834768546),(1431,1720444885033271361),(1432,1878069772278267964),(1433,1589839396126556220),(1434,37783433305410893599178784),(1435,169328817643556),(1436,1878069772278399036),(1437,13134635782615975370788),(1438,12618144956902162448454),(1439,170428463489062),(1440,107598235323386771133603881),(1441,38387896215219308503482400),(1442,810733703222796349),(1443,209465488941153),(1444,95668787273862),(1445,572025878663102544),(1446,3514711),(1447,2810167),(1448,16712122597),(1449,89464348029142593159110694),(1450,1396185707835727910),(1451,9335160511064878760114),(1452,130857454403693),(1453,130857454403665),(1454,1711437685778513980),(1455,572025878662758438),(1456,37782916796576829731733536),(1457,11806479192865823432736),(1458,77078319213415630957715663),(1459,1589806406750928928),(1460,29319919527907518889558048),(1461,117661570228358),(1462,122609909424262),(1463,869299193499615293),(1464,37783433305396048984014877),(1465,19647332235247982129479712),(1466,19647332235247982129446932),(1467,37783433305411993916112928),(1468,130857454665901),(1469,1544788004811014176),(1470,29319919527919614054105113),(1471,1400671166997774358),(1472,9408970004258610659534),(1473,76171108339870595209101516),(1474,37783433354935644885319712),(1475,3210102802481169088534),(1476,3468379737511440990233),(1477,1071984268556165296),(1478,3514697),(1479,1400689311288770622),(1480,572025878662783014),(1481,14647012050793696116740),(1482,869298094524981415),(1483,4685909894466367594516),(1484,76171108339870595208839340),(1485,2040039),(1486,1932114065640620064),(1487,10330361346455935041553),(1488,170434436251686),(1489,12618969113984703447062),(1490,810727104274112564),(1491,4686035995257544638493),(1492,170430946590758),(1493,37782510824074424638218265),(1494,12101532525202183102489),(1495,8633945525140149616802),(1496,105565935485101),(1497,1139538264443338916),(1498,2531609),(1499,1026924631305814181),(1500,1337586683192983560),(1501,828761849185280148),(1502,3579060207452397240342),(1503,1860056471401144342),(1504,8523395679379461947524),(1505,92368640614409),(1506,29319845686869884097691656),(1507,154485544763414),(1508,9335097462319832473764),(1509,170428463366169),(1510,9408911461862038323398),(1511,136904768807096),(1512,864776896871931929),(1513,1720444882952634419),(1514,2287567419519688425480),(1515,257506036793998641153001570312),(1516,9187325324955051303060),(1517,12986944728738600034329),(1518,71939646596776409890603142),(1519,1261061227816362004),(1520,1261025489527570439),(1521,16712122537),(1522,1148557009711120574),(1523,1265540635704983572),(1524,16020111946448387969286152),(1525,1261025489527668741),(1526,170427859386390),(1527,1860056473481756734),(1528,14093623317),(1529,99140034721629315506159624),(1530,1044961022799282309),(1531,1540278906014556182),(1532,71939646587759314225987749),(1533,1261030437799796758),(1534,4686035995257544867872),(1535,153933775577096),(1536,10330415389651463372805),(1537,10920927384338228887560),(1538,227052506890265),(1539,4611978786491584528416),(1540,62870636653085369849487502),(1541,1711436584052031539),(1542,15790975927630359339028),(1543,10920927384338228887577),(1544,9371909852130196578344),(1545,123709823385695),(1546,7674552683927042113669),(1547,2941225),(1548,9297807599670038765609),(1549,136904768299161),(1550,752170965148639282),(1551,1477256001304002630),(1552,170428664815654),(1553,572025878662783005),(1554,1121531562716111001),(1555,135254830145686),(1556,999917328669024391),(1557,1585320401457348685),(1558,7084252354570109820981),(1559,26297162157932335048474646),(1560,1121531562716209305),(1561,391847256468660244),(1562,31132238211055851418157078),(1563,14765162565),(1564,14430011540),(1565,1441240395807178812),(1566,1720444884831887425),(1567,123709958095055),(1568,1121531562716307609),(1569,130857454641328),(1570,1585388571379613728),(1571,571992889354297352),(1572,1337586683192967176),(1573,10920940892388331929625),(1574,1540300898461999129),(1575,124825649627337670324174870),(1576,579414276066945884368210755729),(1577,1261025489527685137),(1578,9335174023510947725493),(1579,136905708314808),(1580,631420149317281386353048944785),(1581,1139511872942645421),(1582,77077654945955001257967776),(1583,2150128559605231334346751276720155),(1584,1616862093402554430),(1585,136905708331192),(1586,16711999672),(1587,1121523316177813670),(1588,77077839598069161934553250),(1589,9076811512392852299974),(1590,1108009218089869510),(1591,139103322013844),(1592,8633945525139679756445),(1593,869295895300382880),(1594,8412562077158187901096),(1595,8301904131263823216797),(1596,2576140873485644109582156943425570),(1597,13208337187767704928294),(1598,1544791851490902024),(1599,6789217068524942598277),(1600,140202833838287),(1601,1909596066832498726),(1602,2576138397908276708165766120521750),(1603,123709488226464),(1604,139104999022653),(1605,123709957988512),(1606,1013430327111319709),(1607,391848905736101908),(1608,389300641935207681905832887036390227976196),(1609,9076870067985174544455),(1610,1720480069539831902),(1611,828750302635278469),(1612,136904701681848),(1613,1130506872912519316),(1614,139105000005820),(1615,76471679362599595298521236),(1616,115461875736729),(1617,9408911461310067622054),(1618,140204511650014),(1619,1022418282630906004),(1620,118210654806169),(1621,1067447680156934276),(1622,3166850113202627131669033295454383770093912081),(1623,614092617205123017508533903399),(1624,9408911461862038323366),(1625,16711983319),(1626,9298023808193663434908),(1627,1148555360443285615),(1628,13208364209916567396390),(1629,1148541614467727510),(1630,1139536614974324900),(1631,14362534021),(1632,123314455468334038047637570),(1633,8301827554674377588872),(1634,66497856797758229383905413),(1635,1612345298226176038),(1636,77078097870502242115002530),(1637,9335106449725394895010),(1638,9076870068535266418886),(1639,115458654150789),(1640,1112490273768939653),(1641,1720444885033214017),(1642,9408947485158747242658),(1643,1265568675265019912),(1644,1130533264211607716),(1645,9335115476717939490980),(1646,125355601207437),(1647,16712007895),(1648,136904768676024),(1649,170430141308966),(1650,950367834143244420),(1651,170428463489049),(1652,9408708773486836179104),(1653,120960373129285),(1654,11843278096073809510436),(1655,38387453479834795660148768),(1656,10551960984263111942158),(1657,7047444454062500708488),(1658,846777897163571333),(1659,1148557009710989502),(1660,14647012050794166018052),(1661,1130538760830238870),(1662,10330320812410021150725),(1663,13208364209916567396393),(1664,1585320401323122720),(1665,130307430326437),(1666,77078245480477032680317118),(1667,9076843046385531347113),(1668,1108007568553853078),(1669,887303695062114436),(1670,170428463235091),(1671,170428463259667),(1672,1148557008100319422),(1673,9408979024651467980990),(1674,170429872848918),(1675,139102986404027),(1676,13208337187768711561257),(1677,210015244632161),(1678,1148545463832068262),(1679,14462598659849064669190),(1680,12987070831177568092189),(1681,120960373399709),(1682,31435871794160491221516296),(1683,1148557009845076156),(1684,120960373399685),(1685,1002751380351690879196421210116),(1686,981897982156210240),(1687,170432557203494),(1688,15385147558008279416877),(1689,53199119357155448965939336),(1690,1261030437799796743),(1691,140203236507838),(1692,571978045544669192),(1693,68010194790009567702106260),(1694,14130629332913497522198),(1695,208924121587772),(1696,14765670421),(1697,68916889231285583149793437),(1698,208915598762076),(1699,1711436584052031547),(1700,1720444884831576111),(1701,5132058766953921801512386387476642),(1702,887308094182588581),(1703,4685936888025981329416),(1704,37480722203630075017445425),(1705,1396172513696170031),(1706,262462633281657466569179283472),(1707,38387896201692564689485856),(1708,77078097852481246535712930),(1709,1148544913002610895),(1710,153938137784345),(1711,1945624866200469566),(1712,13208337187766832357414),(1713,170427591024662),(1714,1053948428160475298),(1715,1396143375564267558),(1716,1612425571433373731),(1717,940931148534558564588571697184),(1718,1333122667058061337),(1719,1711436584052072507),(1720,257520847131386074894451220488),(1721,1585320401457348633),(1722,13208337187768912715823),(1723,135255702618238),(1724,1148545463832150192),(1725,13134568226422474448964),(1726,8301904132363334844569),(1727,119687567288490562035482690),(1728,13134550210374026240036),(1729,103366442524835),(1730,13208337187768912502791),(1731,120960709066900),(1732,12101532530699875459097),(1733,115465402853049207104331808),(1734,940942028866989159237143601188),(1735,11806488233050628382752),(1736,19647332235236435579551764),(1737,108312969494662),(1738,1441220604597854240),(1739,1035907085978312785),(1740,10920940922624901677064),(1741,3456759802610970293227335504126470134083764228),(1742,89464347758918367367462917),(1743,170982581968993),(1744,13208337187768711651407),(1745,175926222913568),(1746,7084310912915574169664),(1747,1391629878721429524),(1748,9297974246605583335548),(1749,153933775577108),(1750,115465402853036562720612384),(1751,1585320401457242144),(1752,990910128676315293),(1753,16846127300),(1754,1783486482179801134),(1755,1720444884026376251),(1756,170427658059801),(1757,123314344747337198137344066),(1758,9298167939327006572692),(1759,584377824689863841435209760933),(1760,140204712566957),(1761,125358419640452),(1762,269902968788186869195566759980),(1763,1837529677708247086),(1764,125358419910803),(1765,1589788262325731336),(1766,122105418783587037975224354),(1767,981902380337037398),(1768,139103590383803),(1769,77078356106882335416688802),(1770,257511175503540295367743766536),(1771,1130504673687797908),(1772,238050106294310),(1773,76473782516606729610182818),(1774,9076798001593969737874),(1775,38388006895683750760775712),(1776,4686035998008135876640),(1777,8634103167071704154309),(1778,8634103167071972606100),(1779,140204444541150),(1780,2941239),(1781,122408425186410819356295234),(1782,119688342092277903713206338),(1783,136903627645109),(1784,29319919473846178935898120),(1785,1765480330611507246),(1786,99515802632220),(1787,869298094524858513),(1788,129205569724432),(1789,176475777417238),(1790,71335183677961894706446504),(1791,7342619381939397771396),(1792,4686036001307006148633),(1793,115461875736723),(1794,257522660409570153030435995656),(1795,10920940922625371480100),(1796,9335097462319429877928),(1797,1720444885033402462),(1798,1261061227816362001),(1799,66498484090639526938181777),(1800,1148555360443285679),(1801,17114833101),(1802,11806208974138261110801),(1803,3800322035702082773000),(1804,70728949664524332602507421),(1805,140202431144134),(1806,631425590996300850455075225772),(1807,1148554809748283618),(1808,14020088513050138124341),(1809,131407076188294),(1810,1585320401456799761),(1811,170432825565209),(1812,139105000005852),(1813,981897982155882520),(1814,9408893446911222489250),(1815,77078245480483081000902790),(1816,1441187619047702553),(1817,126457663250569),(1818,756683908745666600),(1819,257522661590305910379017142280),(1820,1540298698834763798),(1821,29319919527919614859411478),(1822,1724948484660625468),(1823,38388006895683748747452445),(1824,139102986404013),(1825,37782510954696409440813088),(1826,6789122481387425898629),(1827,2398355985747843219478),(1828,31133418946813199999303702),(1829,9076834030390988685446),(1830,9187514494829219438726),(1831,16711983288),(1832,136904834842659),(1833,576939604692820297115325735060),(1834,828750302635262087),(1835,37178048044889095121666070),(1836,309514329740872988338164072470),(1837,564556275180358766082617671812),(1838,68915560935102388437680260),(1839,886468435123296017398301769766),(1840,1044961022799421613),(1841,1062977070912282788),(1842,135254360244374),(1843,815243901531111464),(1844,631425893670486598186979205282),(1845,130857722839121),(1846,1540287703718486038),(1847,140204444524728),(1848,140204712624285),(1849,140204712665245),(1850,140204444541157),(1851,8744806135767129096376),(1852,465523892125557326400555437714272176775172),(1853,272378244514564324466885181462),(1854,1139547610292125880),(1855,12654934865557425012774),(1856,14765670469),(1857,1148557009912316094),(1858,869299194305118383),(1859,139104060448956),(1860,29319919527921814218211350),(1861,4612122917624860639254),(1862,114859759342597481028755488),(1863,20804460579),(1864,1540278906820018201),(1865,175926223011865),(1866,9224480049372071608498),(1867,169328817643540),(1868,18135842874288826065534996),(1869,74357129229057800092663942),(1870,38388006873149807557582873),(1871,1013431976714576025),(1872,4686035998004109066262),(1873,12986944727638283100185),(1874,7268863942938726662278),(1875,170430141308981),(1876,10330415389651731947542),(1877,10330613566177009647636),(1878,66498668558093459783843974),(1879,1860038328989499417),(1880,76473782516625421978943650),(1881,1261037034668236822),(1882,38386863152508585948725270),(1883,136903627645081),(1884,238052790673433),(1885,12655038445049581412374),(1886,193520556818449),(1887,136905708019881),(1888,115465033918153988346748950),(1889,140202632265903),(1890,1013431976714305681),(1891,37783433305411992103944221),(1892,175928370536496),(1893,869251908525907993),(1894,463924093771915289),(1895,123708817047700),(1896,175934544551961),(1897,1148548761964372158),(1898,140202833731774),(1899,1071986467646464175),(1901,1062977069368484009),(1902,1040449725517054102),(1903,1441187619047702557),(1904,968373436022988947),(1905,1139540462862344349),(1906,136904097587335),(1907,1139548159443738781),(1908,11806208975237504303121),(1909,8449478083853298245780),(1910,562985691106295840),(1911,1139548160517439645),(1912,1139548160517480621),(1913,1148541614803312848),(1914,136904768495797),(1915,2547999),(1916,16711614569),(1917,3468280647323113177113),(1918,1121518367436062870),(1919,9076766473646993891463),(1920,123709823754400),(1921,1013431975841890449),(1922,2924853),(1923,1139547610493493429),(1924,15348159470078624301064),(1925,9335165015764084760708),(1926,76473745600622027148517524),(1927,139104127328388),(1928,14765162643),(1929,70124818809619494066225312),(1930,1013428127551135879),(1931,720660063086346249),(1932,13135149190774271000612),(1933,8301827550826086908040),(1934,140201759989950),(1935,139102986576077),(1936,1013431975909269657),(1937,1261061223655587860),(1938,16711614633),(1939,16711868585),(1940,9187446928192774242456),(1941,1121514517601616024),(1942,9335065917328211591321),(1943,140204712763580),(1944,1139534415212748953),(1945,609136625549358436973200851078),(1946,950360688592978068),(1947,170430141063193),(1948,136905707946153),(1949,292756518317850649),(1950,170430141186086),(1951,1148557009174192318),(1952,140204712976574),(1953,136903627546777),(1954,136905707921561),(1955,9187523484988124463257),(1956,14093884498193632993367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733369,get4 s2733369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192c76cc3890e1d 0x20bc4934f4b925e 0x3d2c4848651125e 0x247c4888ecb0c96) (w 0xd4e56183531196 0x249a48ac1e31229 0x194c32889231cea 0x192c38483891212)) (q (w 0x37c4884e758df2 0x9dc486892f1cea 0x247a73ac713126e 0x2ba449b491f9586) (w 0x1f0c6b64ecb8e26 0x3d2e09983750fe2 0x2424765838b1196 0x39d410c82170cce))) (q (q (w 0x232c7a589089d97 0x3b2c3848c410712 0x85c37c891f1222 0x39d438989370432) (w 0xd4e1a9892f1586 0x3a3a48fcd690545 0x24da1a9c3530fda 0x1e0c1a64c4196aa)) (q (w 0x2b661d98ad89ad3 0x1d0473ac5a511d5 0x3dc73a8e089d1f 0x1f432981571246) (w 0x1fcc3e1879f1ada 0x242479b81330fe2 0x24341c583891196 0x35b61a9893304ee)))) (q (q (q (w 0x3b2e2da84771711 0x3a3a6b6cd6d0e1d 0x2b0c1a683b30782 0x1be449b8b030fda) (w 0x85410c82170dc6 0xd4c4998277121a 0x24de3838d6d1222 0x30da581c6ed0a79)) (q (w 0x29f43df4c3781da 0xecc73a874494fb 0xd441a6867d01ee 0x85c6ec4d6d8c22) (w 0x247c6204dd98432 0x24441a687df142e 0x1c2c39f838b0766 0x86410b86e70dda))) (q (q (w 0x19f443383531266 0x86c6ec885b0c22 0x243449b864b042a 0x285c79e491f84ee) (w 0x14ec07683510fbe 0x216c3098461123e 0x85410c82171bb2 0x243449b864b0436)) (q (w 0x214c6b6491f84ee 0x232c79b87ed1586 0x86c10a8219123e 0xd4c4998277121a) (w 0x24dc72889370c96 0x247e2d2874086a7 0x221249bc6ad1995 0x24ba526c597149a))))) (q (q (q (q (w 0x13d4300435386a6 0x35b638c87ce9883 0x2cf26ecc4bb0b11 0x13866c584e10dae) (w 0x18d270fc65b1c3d 0x215c13e8613091a 0x1f7c3f28add0f86 0x85e10d8215042e)) (q (w 0xf040768abf11d5 0x37c1a683511266 0x196c4918927042e 0x86466f864b0cc2) (w 0x14ac13b890d042a 0x242206fc3531236 0xd4c48d80df1e4e 0xd4c793891a81bf))) (q (q (w 0x1184076853a8437 0x1f410b880d06a2 0x196c4658923124e 0x337c75b864b0cc2) (w 0x244410d89090a56 0x243410a821901be 0x37e1a9891b04ee 0x1ada10ac38b0e15)) (q (w 0x85e36586d309ee 0x86634785190da5 0x82410dc51f0bfd 0xd4e295888484ef) (w 0x24ba406c3eb158d 0x135423740df81be 0x23ae0898dbc9197 0x3bf2484c3b30899)))) (q (q (q (w 0x1bfc631490d8a56 0x18f637d863c9223 0x3c7a370c52b0dc1 0x1be43af491b8996) (w 0x249e3368cc09247 0x3d1a497c3811341 0x19746834933870a 0x21f62c8887c9343)) (q (w 0x2632444c1db1111 0x784678498d8e3a 0x33060058e4c98c7 0x2d92172c1e505c9) (w 0x7c45b84b65895e 0x9e60f4827896e3 0x3492678c1e11df5 0xaec6c64d078c9e))) (q (q (w 0x2a3e32e8a8e9a4b 0x190e32186e50c8d 0x33fa323c345125d 0x14bc6e4492f8c9e) (w 0x36363308e0899ff 0x34aa5a0c6031681 0x2282695c0df01ea 0x340c29e48a18b3e)) (q (w 0x2ae433887450dda 0x19c62d2811b07e2 0x1fa255cc07d164d 0xb8c1cd80d50096) (w 0xdd413d8351069a 0x1fd43e38783167e 0x1fa606f82590672 0x1fa413d82bd0699)))))) (q (q (q (q (q (w 0x96419c87c70f06 0xbbc273827a857b 0x24bc12c864f1aea 0x12c06a877289cf) (w 0xd4430983750042 0x1ef45618853142e 0x180c06283390f7e 0x37c12c864f045a)) (q (w 0xaf400d83508043 0x12e06283390f06 0x12c42d848d0c25 0x1f44010827d0097) (w 0x180c12c864f0c6a 0x19bc116833909ce 0x12a15ec0df125e 0x18d413e892f0cde))) (q (q (w 0x12e30182590c9e 0x19c2246c23306a1 0x19c62d283f11536 0x11bc3f4c4d30e89) (w 0x263c2cb811d06ba 0x234c0228973110a 0x25c47a1852b154e 0x17dc2838498964f)) (q (w 0x1dfc43285ab171a 0x11dc12c8133198e 0x25ca5c6c59700fa 0x25d43258b8d140a) (w 0x25dc3308b2708ee 0x199c49e807d0cb6 0x394c4c94b2791a6 0x1c2c37386e91942)))) (q (q (q (w 0x2c9c5c6c385022a 0x16446964b278cce 0x1a9c5968d4b0b42 0x2e8c12886430d52) (w 0x1e5c37d8a171422 0x280c0ac897708e2 0x25ec489807d0efe 0x25cc2db867117a2)) (q (w 0x337c4b881331e0e 0x28445d14d03964e 0x340c49e4ba3942e 0x331c4ba4d0391a6) (w 0xa6c14e8251047e 0x2d6e34c8b5a9a5b 0x180c3268e7b0932 0x3694084899712ea))) (q (q (w 0x22c41988d2d00ce 0x1e8440a88631c1a 0x11dc2a488351062 0xe0c56886fb12ee) (w 0x25c42db81331a06 0x2c9c7838cdf12e6 0xe1438748b191a6 0x151a458cb271162)) (q (w 0x11dc593c527024e 0xd4478286129a07 0xc541d687d89a5b 0xe741b843ad81be) (w 0x2ea4319439b8736 0xdc30f846e873b 0x45465086190fb3 0x22d4041845c9753))))) (q (q (q (q (w 0x22d610e86f50052 0x180c318c4770c61 0x1a441f787449a97 0x37262e882769b4b) (w 0x151a704c1270a89 0x37a41ba4e0d88ee 0x4746ff4e4d998e 0x1c04298855a9bff)) (q (w 0x8de15d82369ca3 0x394e0a1810302e1 0x396e08a8e5b1325 0x25b273ac20b02ed) (w 0x32fc1498baf04ca 0x5cc6de84410966 0xc0038177006a 0xf8c1f286e90112))) (q (q (w 0x1bd408a823d06d6 0x37824b6c37d0a1a 0x16a429e4de18b06 0x3a3e25284b108b2) (w 0x3bee2de85b71365 0x3a3a77ec5111695 0x22d610e8115116a 0x2bc252dca5b0a91)) (q (w 0x3c1e09f85c70836 0x1d7c29686b50bb1 0xa4a78fc6f70eba 0x191c67f4f3784c6) (w 0x45472a88710c8f 0x1bd45d48ad69e7b 0x1b9c5d44ad786d6 0x110414d82930e16)))) (q (q (q (w 0x2b5c5ec4f4786fa 0x51402f89bd1e8e 0x191c438808302e6 0xdf408a89bb1e7a) (w 0x1bd46e1464792da 0x454775836515af 0x2d2c4f34bd986fa 0x1bc429585111e3e)) (q (w 0x160c5d486e70dda 0x276c4f28903056e 0x81c21a8f471186 0x454142828f02ee) (w 0xf541f283e106fa 0x2f641ac821d07c6 0x22d2142c96d0c8e 0x25b41be829b034e))) (q (q (w 0x69e11f83e307ca 0xa3e220828902ed 0xa3c11f8cff034d 0x2e620d3c11506fa) (w 0x29744ed82b705fa 0x8fc142828f034e 0xdf42138115043a 0xf541f283e104e6)) (q (w 0xada0d3c96d17b2 0x12cc04183191e6e 0x1bd41a28dbd1d1e 0xf8c0d383670442) (w 0x2f641f083e507aa 0x69e4b6837d022a 0xa160ee81e71151 0x1bfc324867718d1))))))) (q (q (q (q (q (q (w 0xbf662085fa851f 0xc6628c859d0bf9 0x10b221ac1f31c29 0x191e20483391bf6) (w 0x22a6084899719fd 0x22d602980570aa5 0x25b620d813f06ed 0x265e09685c10a89)) (q (w 0x2ea628d85150011 0x18525ecc6f10a79 0x12ec2f44c41825a 0x37c6484c698bda) (w 0x317e06f8c5e9923 0x31e2656c0df1959 0x37c55d4c7981be 0x1d9e06f87669577))) (q (q (w 0x1daa000c0df0001 0x37c3ba476b81be 0x2e4e06f8b928eeb 0x1f423b9c0df0ee5) (w 0x37c05847d181be 0x1f4e06f87d28163 0x1dc23e6c0df0f99 0x37c3be477181be)) (q (w 0x2ade06f8ab68efb 0x2a92343c0df0d0d 0x37c6e64aa581be 0x355606f8d549b9b) (w 0x33e21e9c0df07a5 0x37c6cd4cf981be 0x37ee06f8e789b37 0x1ed2455c0df1155)))) (q (q (q (w 0x159c2ec40df81be 0x38562848aa48f6b 0x208a718c40f1c61 0x118c3074e79820e) (w 0x42c4cd4e8f954a 0x7a45ba4eeb8202 0x3c7e20785bd17a6 0x1eee3b987bb04c1)) (q (w 0x37643e4c7c91075 0x73c02187749077 0x3ec0cb80f3039a 0x73402181ce9e6f) (w 0x20e479b8dd88087 0x31a427284a10f0e 0x1eac33785e90bda 0x1396401884b0ff6))) (q (q (w 0x1f426ecc5670bb5 0x3142724f378ee6 0x27ec5708f1f085e 0x16f4207875103d2) (w 0x269c116894289cb 0x3cf628888c49e3f 0x22927a3c6b70d99 0x103c2728a5994b2)) (q (w 0x6440de44e583d2 0x14019802f1e97 0x8d43b987b69e9b 0x1ede37c8b20846b) (w 0x3d3e37c86fb13ad 0x4c004800f10e1 0x1dd42504f519376 0x10cc1ff8dcc9ea7))))) (q (q (q (q (w 0x7c46904f55885e 0x31de6388c769a43 0x2cfa7abc2010891 0x97434e8419171e) (w 0x1fa626887e8971f 0xce47acc22d06a1 0x2f927aeca7f1eb7 0xa414a4937926e)) (q (w 0x82c3004f5f8536 0x1e1c41c85869ec3 0x2f0424585528b0f 0xd3c00f82348f0f) (w 0xabc1fa4235869a 0x16b440f4839854a 0x2a244f64f638b66 0x3d9e20383731ecb))) (q (q (w 0xdca649c2511925 0x1cfa7b4c3390266 0x19027b5c6750cf6 0x8b41404f6d8caa) (w 0x3dc608a83649edf 0x10927b9cf6b13bd 0x276c15a82b115d2 0x96459f4437886e)) (q (w 0x4e40a08f529eeb 0x2f2e12c8bca9eef 0x188c3128ef51a99 0x19e433a82ab0cc2) (w 0x3de60ef81589deb 0x246277acef513b5 0x3dee37e8ee50a56 0x18c277acef5138d)))) (q (q (q (w 0x1be43ae4f7d8dba 0x3e061be89929eff 0x19dc21b8f7f13b5 0xef43e844378cf6) (w 0x184401084e7058a 0x2b0c4298add069a 0x8b413d87bf0f7a 0x259412c833913be)) (q (w 0xc1c21e837f1ed6 0x3bd432786030cd6 0xb1415e4021929a 0xce47ba834d0826) (w 0x1ef456e8a171586 0x8b43df88530c22 0x278c21ec64f0c06 0x381c77a894d086e))) (q (q (w 0x3bd43278307045a 0x2a9c6e744e7929a 0x8425484af0966 0x2e34387402193b6) (w 0x11dc03e89788cd7 0x12bc254866b1c56 0xc1c4a680210966 0x1d2465c4b8d9dea)) (q (w 0x285c56e8ba306ee 0x4cc03b827f0f7a 0x276a3a4c2590c9e 0x1e7c7594b8d971a) (w 0x96421e827a9c0f 0x2e344b28f83845a 0x253477a864f060e 0x37e25c6c43713c6)))))) (q (q (q (q (q (w 0x25941be8e2b0e92 0x278c0108b8d09ce 0xc1c4a68ef5086e 0xcbc25984af0952) (w 0x10de10686008043 0xce41408b0b0699 0x196c4e844e7845a 0x19e433b863d0042)) (q (w 0x1d72010c02113a2 0x844ed47498dfe 0x2e3609985488043 0x18f26e3c7d31b8d) (w 0x19e433b89db0cb6 0x18946a686229bf3 0x19e433a82ab1a9b 0x3bd629387ce8cf3))) (q (q (w 0x5ca7c2c1390a89 0x15227c3c143020a 0x31027c4c5b51d76 0xf0c7b94f8b80fa) (w 0x16642fe4f738766 0x29245e983709f1b 0x345668a8e909f1f 0xd27c8c52b131d)) (q (w 0x1d127c9c5970a56 0xb143084f958b3e 0x1c0450942c18582 0x1d72509c6770cf6) (w 0xac433b867b0846 0x276c37c8021056a 0xed41df87d2856b 0x29244ff89ee9f2f)))) (q (q (q (w 0x29dc2164f999422 0x3dcc095864694ef 0x844bd830712ca 0x276c15a89e314d6) (w 0x191c60d88e28c8f 0x193c7c1464793b6 0x26ec2da889894d7 0x26b436485070a3e)) (q (w 0x238c38388998dfa 0x29ac4b2870f070a 0xc1c33a8677138e 0x96415882ab066a) (w 0x844bd8df913a2 0x19dc44c4f83929a 0xe1447187070cea 0x9647c186790e1e))) (q (q (w 0x25346fc89d112f6 0xac401082ab066a 0xcec19e8aba8cf3 0x191e32386789133) (w 0x19e60fb807d1ba9 0x2a9271bc5b51c6d 0x3e6e1dc8f83878e 0x397a323c64713b5)) (q (w 0xa8c4ed4e5f88ee 0x10c2323c64713c6 0x4fc3bf4f9d83ee 0x35866b083709f3f) (w 0x7847d0c12d1405 0x1f41c288e29f47 0xc1c535897912ca 0xad44f18df913a2))))) (q (q (q (q (w 0x11dc33089c7129a 0x3e966fc89d10c8e 0x1fd41048ba102e9 0x19c03e886711c6) (w 0x9642048979198e 0x278c4bd83071f4a 0x271c19a894d056a 0x8415584770cc2)) (q (w 0x37e44e886470562 0xaac0c789ba8557 0x37e44e8897b08ee 0x844a682b513c6) (w 0x3d0c53589648557 0x278c6fc89d1060e 0x19844e3894d056a 0xaae15589ad0c8e))) (q (q (w 0x9fc3de8a171795 0x238c03e82590812 0x25ec183894d0556 0x192c6fc89d10042) (w 0x199c15a89e30c8e 0x1ba41b140218c8e 0x155c719816e8557 0x8601089da8563)) (q (w 0x397a15ac0631dfd 0x21d2323ca1115ba 0x18c2454df98fa6 0x1fec50b8c209c67) (w 0x3e9656e892e9dff 0x1b2a57bcaf71ed1 0x3e9e01086750cee 0x3aec51e892d0ea1)))) (q (q (q (w 0x3ea62da81330812 0x2c927d5c3c309c9 0x3aec7c48a3d0c5e 0x4cc2048fa90b6a) (w 0x3ea63338fa68c5f 0x9641a686470fbd 0x16d47d4894d045a 0x3ea619c8fa70c96)) (q (w 0x27447d485971375 0x19d439e83b318ca 0x26b437c89e30cf6 0xf944b2870b0dfa) (w 0x19847d34f6b9ed6 0x3ea47b589c69f53 0x292464a844a9ed7 0x1f471b880f03aa))) (q (q (w 0x11dc4a685071b12 0x19d433b86670d9e 0x16d47d3864b0042 0x203c60f8174992b) (w 0x238c3238121040e 0x148464a82590efe 0x1b3c23b894d0a0e 0x12bc25486770cce)) (q (w 0x277c32580210cea 0x1bec4e88fa71ed6 0x1bf44d685b50bbe 0x12a638586f913c6) (w 0x18d403d881710c9 0x141c28f82591182 0x199c3678477129a 0x192c01086750cee)))))))) (q (q (q (q (q (q (q (w 0x12a44dd86031f4e 0x1bec37e89d1135a 0x1b6c31844a98e16 0x227c3c0886113de) (w 0x2c92318c5b51e92 0x110c3e883fd1bd6 0x271a40bc3b3077a 0x12a67d384a90cc2)) (q (w 0x277e7d386671299 0x19ec37c85d90eb5 0x177c25984af0cee 0x12bc0c789e2895f) (w 0x11dc4ef84a912f6 0x3e9c32d89d1135a 0x1ec1888978895f 0x26ec28f88c10967))) (q (q (w 0x25ec4d68477095e 0x196c4e889df0952 0x1b3c7d38661138e 0x2a9c01086750cee) (w 0x12be08781708953 0x31024efc477031d 0x24b23cdc4310f36 0x2cbc51d892d947a)) (q (w 0x5d260fc4090266 0x96442a4c9580fe 0x238c7ba822d00fa 0x192c1bf838b12ca) (w 0x199c4a683fd0952 0x19844e3865b13a2 0x3dcc21748559f4e 0x213c022880512ca)))) (q (q (q (w 0x7dc58f85ed08ee 0xff46bb85ab0c96 0x141c32d89d10cc2 0x25ec01086750d9e) (w 0x1c144f1875d10aa 0x1f433b867b0952 0x3d267d38667129a 0x26b40f984771f41)) (q (w 0x26ec28f8a131182 0x35dc2d5807d1e92 0x253401086750d9e 0x25ec32d89d10cce) (w 0x1c144f1875d10aa 0x19dc33d8fa70952 0x284e537834c935b 0x8b47b983391eea))) (q (q (w 0x26b4471838512ca 0x27444e3885512f6 0x199c32d8661129a 0x1c144f1875d07fa) (w 0x19dc33d8fa70952 0x2156116834c8cf7 0x259412c843d1805 0x13924d6c4a906fe)) (q (w 0x38dc02289651ee6 0x1b3c283864b03ee 0x25ec01086750cee 0x271c471807d135a) (w 0x253432d89d10cc2 0x278e33d8fa70cce 0x7cc6bbc4091c09 0x26ec28f88c10622))))) (q (q (q (q (w 0x1f44d6897b13c6 0x1b3c4a689d1138e 0x19dc333865b0cc2 0x3e9c32580210cea) (w 0x122a010c8e30cf6 0x8b4509405d80ba 0x27444e38f750ceb 0xe344a6865b0cc2)) (q (w 0x3e9c7b9867b0812 0x259419c838b12f6 0x862548021070a 0x366a254c3fd1795) (w 0x33e43e6467781e2 0x230601982468cf7 0xd32471c5b51719 0xcfc1b8494d8676))) (q (q (w 0x16e434d874a92cb 0x141c2388d8892f7 0x21a63b88868935b 0xa024ddcdcd0865) (w 0x1f5a4e3c229061a 0xc54039806d0ed6 0x8601089da93a3 0x2e4a4edc4031b6d)) (q (w 0x2e4a4f1c7cd04ae 0x4c43ba4db78a4e 0x7dc5b14e37824e 0x2f6e2c18bda96c7) (w 0x3d2620684030fa1 0x3dae5248a111e0d 0x23da7b9c6d50c65 0x3e9e2db813f147a)))) (q (q (q (w 0x9d459f4fa99422 0x44c0b94275885a 0x3ebe331824e9f5b 0x3ba2257c1fd095d) (w 0x15dc2f74fb183f2 0x3ed60a087749f67 0x55a7dbc6810e61 0x1d327dcc12d00fa)) (q (w 0x8dc13f4fbb8812 0x3d044b5423784fa 0xefc11883549f7b 0x3ede1e38fb69f7f) (w 0x10526cec01b1b39 0x89c51344158e36 0x2f32513c22d0672 0x3f0632a86a50c0a))) (q (q (w 0x1f324a6c3bd1299 0x25a2200c4010816 0xdf41b5440b94be 0x3f163448ee29f87) (w 0x3f1e11383cb06a9 0x12827e4c6a50e91 0x130c34245c58b8a 0x18143528f6c8987)) (q (w 0x1bc24b4f6d8dfe 0x1bac3114fcb88f2 0x3f3e32a86229f9b 0x111a686c1391a19) (w 0x841be820b059a 0x6740cd842e859b 0x3f3e3028fce8337 0xada20fc021083d)))))) (q (q (q (q (q (w 0x8405b42b78042 0x2bb60108aec816f 0xfca5ccc0211731 0x841f643f38042) (w 0x2ebe0108bae87db 0x2e0a638c02118e1 0x845604b838042 0x332e0108cca9583)) (q (w 0x3142596c0211659 0x840044c518042 0x31660108c588013 0x3a167c021059d) (w 0x84009400f8042 0x33260108cc88027 0x37926edc0211bb5 0x846ac4de58042))) (q (q (w 0x378e0108de29ab3 0x39a270cc0211c31 0x8435e4e698042 0x35960108d648d7b) (w 0x374a62ec02118b9 0x847164dd38042 0x3ac60108eb09c5b 0x2ea2547c021151d)) (q (w 0x8470e4ba98042 0x31de0108c769c3b 0x24a2010c021126d 0x87c49289391eda) (w 0x3f461f18446926f 0x1f427e9c00910ed 0x4c4144fd5880a 0x4c00788409faf)))) (q (q (q (w 0xf8420f4fd98012 0x3f4e0078fd29fb7 0x3c4c5d74fdd8026 0x4c4114f13847e) (w 0x180c3084fdf8012 0x1ba41a18a2c9fc3 0x3f9604d80389fc7 0x3f5e004800f1fad)) (q (w 0xd3411a82bb0859 0xed41df87d09fcf 0x3fae1e488ee9fd3 0x6ea7f6c6030c25) (w 0x1a40ac4fef81c6 0xc6c19282b680d3 0x3fce0968eb29fe3 0x17627fac4fd0eb5))) (q (q (w 0x3fde67b8be50a02 0x24009800f0029 0x159638a85649ff3 0x3fee1df82310699) (w 0x9827efc00f1fbd 0x326c557426185d2 0x3ebc14d4c9b87ca 0x144c2fe4faf8526)) (q (w 0x11dc63e85429ffb 0x3f363448fcc98fb 0x19127ffce290cc6 0x197c5e746459e66) (w 0x2f2611d8bc8979f 0x235a800c6a90c81 0x146c46b50038b1e 0x39fc74850058a2a))))) (q (q (q (q (w 0x3a4628f86009cff 0x317a803c6af0d9d 0x78c71d4c5f89e2 0x402e02a899aa013) (w 0x1892806c0791185 0x31f2807c6890cc6 0x1be479c4c7d8b56 0x2240418828a023)) (q (w 0xd9c3748708a027 0xdaa80ac23f0cca 0xdca1f6c10d07da 0x1be456850178fda) (w 0x406e73789e8a033 0x40762c7859d0025 0x562804c5b72011 0x80c7624cd799ae))) (q (q (w 0x2c841808eb09d8b 0x1be438e8e831d63 0x1ac437f8b20a03f 0x400e2ce9002a043) (w 0x408e2e685d311ad 0x3f4e2c7901d1fa5 0x1fd44318f7d06e5 0x1a6470688351062)) (q (w 0x1be47418b2107fa 0x407634c86429efb 0x2c5a812c4791ea5 0x29cc2194b178b6e) (w 0x318465c4a738bde 0x40a61798270a04f 0x1a12815c6650e19 0x2e4c200486990d2)))) (q (q (q (w 0x40b617f844a8803 0x38aa817c38d1e49 0x7840aa50318b3a 0x1e5c50b8ea6a067) (w 0x7f4638844ca06b 0x87410f8294a06f 0x40ee20d8f68a073 0x11f623f847d1ea5)) (q (w 0x125a7a9c4712039 0x35b444e501d803a 0x16342cd88d69adb 0x40fe27b88d6a07b) (w 0xada2b8c3390ae1 0xffc7ea50418d22 0x2dbe1fe8b6e9fab 0x5520c1c18303a5))) (q (q (w 0x4b481941d38f2e 0x410e1f98740a067 0x12a807c21d201d 0x8ac513504595ba) (w 0x9fc3f58f74944f 0xbd416747eb87fa 0x196c33089c2a08f 0x21443e39044a093)) (q (w 0x180c116861110b6 0x1a5634a841ea08b 0x33da360c6c11991 0x33de38e875d0a02) (w 0x25521d3c3a70ded 0x7d45cf504b9162 0xdfc1f28794973f 0x413e1bf870aa09b))))))) (q (q (q (q (q (q (w 0x360c734505192d6 0x2202829c37f07ca 0xd42440c35515b2 0x1a4420f5055944e) (w 0x41665da8156a0af 0x3d0482bd0571505 0x417628885e6a0b7 0x12a79fc6b31e7d)) (q (w 0x8b43f887c310c6 0x1e563ca8e68a0bf 0x2ab64a38aad12a5 0x2660d080991959) (w 0x6861a482730729 0x332c1f4841f1e7d 0x32b65da8354872b 0xada6e8cdd11ac9))) (q (q (w 0x18f435486a7096a 0x1a44375871f0e42 0x52c1c7463d8d1e 0x1b2a830c4271e7f) (w 0x3dd2831c6910596 0x419e2049065a0be 0x3dd2822c64f2089 0x193c7f0506994de)) (q (w 0x41ae35786c89fc3 0x10bc836ca8717a5 0x3272837c409160e 0x1a2437186e51bfa) (w 0x7ac47d4dfd8cc2 0x3d4e1288f52a0e3 0x1d3c3a5840318f1 0x398e32a8e62a0e7)))) (q (q (q (w 0x56283acb4f0a89 0x7fc300507780d6 0x41ee1cf83f4a0f3 0x18a2558c7111561) (w 0x3abc3cb507d85a2 0x4206113834ca0ff 0x642836d06d16e9 0x2f4c1a750838ade)) (q (w 0x1fec3fe8a491586 0x1bc13f4bd3885a 0x421e03f899aa10b 0x3942685c0311a15) (w 0x193c5a04e518baa 0x403e111900e9683 0x40524cbc525132d 0x196c31e50158706))) (q (q (w 0x11f6229847c8c7b 0x12a789c37b1e25 0x764058404b845a 0x3ab40018a9e8163) (w 0x1d0c37a853d0c42 0xdac2d283650dde 0x11ba756c3f10236 0x134c387861b006a)) (q (w 0x165c39e86e70a6e 0x352a844c70b0dc6 0x4b48044d4b8c9a 0x304e0ea8c12a013) (w 0x26d231fc4f30c7d 0x1c84820508b93be 0xfcc820c7410e8a 0x423e35786d0a11b))))) (q (q (q (q (w 0x852848cc6512c1 0x1f0c02550938df2 0x424c4a9509595ba 0x2c8c5215093927a) (w 0x42660f088e4a12f 0x55284dcde90c69 0x2be43cb509d83d6 0x427e775817095f3)) (q (w 0x2322836d06d085d 0x2e1a850c1f103ee 0x39fe0998e7f0dba 0x237a7c7ca171f1d) (w 0xbe47b650a384b2 0x2140b750a59e82 0x4fc83a896ca14f 0x194441950758b8e))) (q (q (w 0xe7c211483384b2 0x1fd44318d60a153 0x354a6b0c8351062 0x1256204869d092a) (w 0x36fe3028dbf1cc5 0x403c344859f151d 0x2cb468b82b6a157 0x24e43528cb09a2f)) (q (w 0x1d02658c21f0446 0xf0427250ad8dd6 0x42c6207906ca15f 0x42ce819812d146d) (w 0x42d649d865312bd 0x27fc3a58d8b1631 0x213c4528c690ce6 0x2fa2339c4550dae)))) (q (q (q (w 0x22023a5c07d045a 0x22061168ac310a6 0xd4251bca3702a9 0x49c51b4b199b4e) (w 0x28040aa4a378a4e 0xd5411988aa9403 0x36fc54d48ab9f7e 0x3f7a5f4c6550d12)) (q (w 0x3b8a6c5c5910b42 0xe5452a4dbf8b4a 0x42de019853e9f7f 0xb3e224831d059d) (w 0xc7638e89851489 0x2322476c5a511d9 0x4640df491f923e 0x411c22649858136))) (q (q (w 0xb541275047888e 0x235a7afc2951ebe 0xada85cc5910b42 0x18f43a050bb85ea) (w 0x42f671889e68c7b 0x29543888c3d13cd 0x1c1a85fc5970e82 0x2f3a860c6fb0cbe)) (q (w 0x16847fc50c38712 0xf143e84ff98b22 0xf2c3e850c5876e 0x132423743cb8776) (w 0x432619d834ea18f 0x2a02865c5270f75 0x3d4e4718ba31ea6 0x432a866d0c112f9)))))) (q (q (q (q (q (w 0x3abc5d185450832 0x432e09980c51422 0x40cc3cb8a1711ed 0x10ca866c339219a) (w 0x433e1df83550576 0x4cc5088a491ea5 0x1fd46af4f538b6a 0xff43888f690b8e)) (q (w 0x165c49882cf0e82 0xfac7f98902859f 0x5540ea88c3059e 0x4cc0ab80790266) (w 0x3dac3cb42cfa186 0x2f7c4de42cf859e 0x12348654bdf859e 0x238c32c804d1392))) (q (q (w 0x2b0c5088f531746 0x16d45ef87990f2e 0x9cc099862d137a 0x3da2026c2cf0672) (w 0x7b41fe81551432 0x165c85c89bd19ee 0x1bfc7398fbf1206 0x430c498804d13ce)) (q (w 0x2bda026c133219a 0x259a167c40703c2 0x3ee2026c04d2182 0x238e4a787f30f3e) (w 0xe3c632897d1d4e 0xf646b24bdf809a 0x279c471903a9abf 0x238e49885971f7e)))) (q (q (q (w 0x104c2a2852720a9 0xdd412b80c50b6a 0x33dc85c42578672 0x95c4f386ff1f7e) (w 0x285c5088f6907fa 0x4cc3cc87971586 0x26f4791893113b2 0x134099894f11c6)) (q (w 0xe5482d48e397be 0x238e5cd88e297bf 0x259c316838f2121 0x4142791c04d11c6) (w 0x243c2cb8fbf1e0e 0x196c7a94f6b8df6 0x16dc75783fd1f7a 0x28445248f6b12ba))) (q (q (w 0x24ec7918fb90f2e 0x13602688e312ce 0x2392471c4b71549 0xf0448f404d809a) (w 0x2e6c026491f8766 0x3c8e2d29042809b 0x12d4007801308b1 0x14f27a9c46d08d2)) (q (w 0x246f1801308ba 0x3d7a6f1c4b5001e 0x118c8124f6b8636 0x150a7dec49b0932) (w 0x36d2229c45308aa 0x15245408ab709d6 0x1b423c8a0288ab 0x36d609890768a87))))) (q (q (q (q (w 0x27fa7dfc1310a85 0x1154540854505de 0x2a3c1328f6a88ab 0x27fe32e90ab211a) (w 0x42fa547c1331d81 0x2724116834d0766 0x26f44ff894f17d2 0x2b0c5a688a5151e)) (q (w 0x15c43f687f30fea 0x24c4481897d0b4a 0x259c099833901ee 0x37a4ffc04d0726) (w 0x1d0206fc22d044e 0x2fa61f585a5147e 0x13407680f71206 0x2bc24ffc96713fe))) (q (q (w 0x10242b88ebb1646 0x292422a4f6b8b6a 0x18f46df44559422 0x27fa31ec5a507d6) (w 0x7cc62949ff9736 0x10bc2018dcca04b 0x14b47a9503b8866 0x31419c80dea087)) (q (w 0xba617487ba81bf 0x3abc1d987fb1d25 0xff42d5874112fa 0x3d0465285a51ce6) (w 0x27fc4f389030e3a 0x1365cd804d01ee 0x1eee25184a70bb1 0x259a4ffc5a11fb9)))) (q (q (q (w 0x16444ff404d809a 0x1365cd804c93ff 0x16fe2df85250a89 0x3143b3879101f9) (w 0x2e4c09e8ab681fb 0x1e462938f84827b 0x31a42f687f71afd 0x13602688e49aff)) (q (w 0x3e1620c8253167d 0x263a026cb9b0099 0x4c25a845d08b2 0x21f428c800f0012) (w 0x41462cb860105fa 0x41564a788551391 0x10bc3fd8a171485 0x3b4675505b8782))) (q (q (w 0xd52675c8811136 0x1dca61bc89b186e 0x263a83bc0f301f6 0x2c2c1aa50ab88de) (w 0x41de83b83ca9617 0x215253bca7710a9 0x2b0c7ac50c18672 0x290c56487ed032a)) (q (w 0x290a865c13f0672 0x27cc3a046758cea 0x3f824f9c3b30782 0xaf2866c67d10a6) (w 0xe144aa50d195ba 0x432c50950d38716 0xce42d581dd1486 0x1ac467b8b2107fa))))))))) (q (q (q (q (q (q (q (q (w 0x24c437f83951a4e 0xe561168e731206 0x552509c2591745 0x4cc19c825915f2) (w 0x240c2918abea197 0x293a55fc54501da 0x3fcc85987991586 0x2ed474b50b381ee)) (q (w 0x3c7429050d582aa 0x179a86cc6d121af 0x39ae2bb873b1cd6 0x436e29b8035153d) (w 0x87c1118b6d0c91 0x2afc0aa4b6d801a 0x1fcc3cb8b4d1fe6 0x4fc0f18f691d5e))) (q (q (w 0x148c6a08c32957f 0x290c3f98b4d0a8a 0x98c7d74ff3827e 0x14e408281651336) (w 0xe1c2224165806a 0x3dc74c50dd865e 0x3a6619c813303da 0x2b0c5088a3d069d)) (q (w 0x3acc51ec7990f2e 0x2a6c37690daa1bf 0x43862d28ee30e82 0x39aa51eca3d02a9) (w 0x290c7f987f31096 0x7741d985b50836 0x35941f5890313ce 0x24c466586a907b2)))) (q (q (q (w 0x16d420d8abe8d53 0x9447af4abf91ca 0x1b2c3fa868906f2 0x42e42f386a7109e) (w 0x10927afc65d0aee 0x1bb4390869102ca 0x14447af87410e8a 0x81c4618339027e)) (q (w 0x43741c383fd089a 0x16d41a4832f157e 0x438448181dd13ce 0x3ec7e341658d52) (w 0x1a84436876b0efa 0x11c36b875305e2 0x7442a4854509da 0x2b0c3d78b4d114a))) (q (q (w 0x1fcc3fa817b02fa 0x4fc5218ac90fda 0x253c436c3390836 0x438448181dd02ca) (w 0x279c2da89d91332 0x284a0b2c6a90c5a 0x381c3f946a9827e 0x432a509c13f1ed2)) (q (w 0x39b255fc0f703da 0x3292703ca11027e 0x1c745ef86a516da 0x2dfc5214f5f8dfe) (w 0x21b2865c41b027e 0x23da436c5b503ba 0x2dfe19c813f16fe 0x25f44e990e188ee))))) (q (q (q (q (w 0x26845619054a1c7 0x108c23887ed214a 0x25f419c8b7f1486 0xe7c7a083fd0dfe) (w 0x1c744be89f31e82 0x11e41d649a1a1c6 0x3ec7fd88551922 0x323c56187af1652)) (q (w 0x1fcc444817b02fa 0x290c56489030fda 0xce409f840716fe 0x1d0464e85a51392) (w 0x26642db81e91342 0x1c744be89f313b2 0x26867cf893a875b 0x37321b6c36d0c51))) (q (q (w 0x13b402380b30f16 0x7340e8854902fa 0x10ac3d78b4d0622 0x1aa467187fb0fe6) (w 0x11e203813f04b2 0x295a276ca171f51 0xa3e27d828f0de2 0x24c4147887d11ad)) (q (w 0x1c746528dc11c26 0x2392147cf4105f2 0xbd4735828f17f6 0x1ab402389d31e82) (w 0xecc1ee8b2d05be 0x7742db893113b2 0x1e5c09f86711206 0x25f44a784ed1086)))) (q (q (q (w 0x1a8c1e28df8851f 0x7440be82f1008e 0x218c3d7892f039a 0x96467187f10fe6) (w 0x108a023c407027e 0x1bcc1a1864905f2 0x1b141358d1c8d53 0xa428888c30196)) (q (w 0xd9466e824b0006 0x2392135c50706d2 0x9ac0768a992066 0x329428184fb0d52) (w 0x11c4e986ff1e82 0x1aac2bb89c90bce 0x2a0c52a8c9d09be 0x1e5c421828f1a4e))) (q (q (w 0x16dc4ec894f09da 0x1d1c338890303ba 0x25f44b38dc10e3a 0x9ae29284a0808f) (w 0x7343c8817f1f79 0x5c3d88a111026 0x92c4278843108e 0x272434885e70ca6)) (q (w 0x1cfc26f851100f6 0x106c09f88c3193a 0x81c37785772172 0x327c1b28c9b06d6) (w 0x27644cc837d022a 0x240c0ee85b71262 0xa3e4a783e50ce2 0x74434e869b1a3d)))))) (q (q (q (q (q (w 0x1ebc45287530ed6 0x149c038806b00ee 0x34e43f987f50dae 0x106c12c8bcb20ea) (w 0x1e5c5fd406b825a 0x1e2e20d86a99d5e 0x19c448181dd0b6e 0x253c14788e5025a)) (q (w 0xa941548424851f 0xfa420f802093e7 0x2a6629686f68043 0x2ca61108223096a) (w 0x326e37c802120ad 0x3c516845d074d 0x2ca42ec80130012 0x20ca1d3cff70e3a))) (q (q (w 0x3fcc4b0893b027e 0x20e42d283a90a46 0x199c1d9839f0846 0xff45cd86f90e0e) (w 0x424a64fc7b70b56 0x2d3472f4cdda1c2 0x3dd43f887f310c6 0x337666e8d1f84b2)) (q (w 0xf0469cc7df10a9 0x23fc4a4904909da 0x192c19c8cdd12ee 0x26844b04cdd8cce) (w 0x327c3a085a519ba 0xe9c35587b70b56 0x21f43038ff707fa 0x1c1c5cd86670cc2)))) (q (q (q (w 0x1c743a385df0a82 0x14f24d0ce130df2 0xfd40028107153e 0x291437b83a1068e) (w 0xe9c2c8852d063a 0xe3c6328e6f0c0e 0x150470986f90e3a 0x1bda1d3c9a10bbe)) (q (w 0xc7430383f50742 0x3fdc2c8852d14be 0x20e4854871d1e82 0xe860028a9e863b) (w 0xd5e1ab83470a7a 0xd5c37b8b9b0c0d 0x291451685d90a5a 0xc742d283df14be))) (q (q (w 0x177c2a083a72022 0x284a18ec71d0df2 0x3fe47fb8e2b07fa 0xc743a085a50b22) (w 0x1be438e85df0a82 0x1b3a18ec9a11c26 0x24f21abc6910596 0xf7e68f83a7a1c2)) (q (w 0x252482484ed1a71 0x192c19c83df12ee 0xbd4368865b0cce 0xecc1cf83fd0846) (w 0x13d42d586f919ee 0xf7e18e86ab0f6e 0xfd61a080d719e1 0x17664778e99119d))))) (q (q (q (q (w 0x1dfc47f8e9911bd 0x40aa2ecc5d9027e 0xa945d84a2d8712 0x4fc3bf83a69763) (w 0x14f40708346874f 0x436c39e4c9f8dee 0x347e23b90ca99bb 0x381c3ef4d3992a6)) (q (w 0x25226e0c33910aa 0x3d3c47f89cf10da 0x347e68f89cc9c0f 0x347a72fce770e7d) (w 0x3bec7038d391b82 0x397c1d98dc18a82 0x397e37180c50716 0x8b439f90cd0fd9))) (q (q (w 0x34e468f83b31eea 0x3bec3718e071b82 0x31472f83fd0a82 0x1b9c1d4870f1736) (w 0x8546fe838b042a 0x237482f896c9a3f 0x284a6e0c25911d2 0x27144364a138836)) (q (w 0x233a4e2c9cd11fa 0x284e4a988ef1426 0x241c035c1e300d5 0x3142a08efb157e) (w 0x21b44644abf9b82 0x21b606288e111d2 0x3dc7598bb51eb1 0x37043c589069b83)))) (q (q (q (w 0x3bec099833903c6 0x2afc43689c50a82 0x25223c5c0c51426 0x1ac46e486d9a72) (w 0x150477d9045139a 0x78c354406b818a 0x275c46f813f0836 0x3b8c33e886d00d6)) (q (w 0x3bec3c585a50c7a 0x37f4383406b8a82 0x347c035863d8cc2 0x7b46d38f5880d7) (w 0x1aa64e188ff01ee 0x285c50882571d5d 0x95e3cc87971586 0xe9a3c5c2e11aa9))) (q (q (w 0x21521d3c5411df6 0x21b619c90451912 0x27166638c171805 0x3dc509ccad02b5) (w 0x4cc7264abf8782 0x3b9a60bc8e90672 0x3b2c46e4c898b4a 0x2e8c0e94cad939a)) (q (w 0x3fec1ff867683a7 0x1e843c18f691d56 0x280c41a80730fea 0x4cc0fb83390a92) (w 0x1b9c66e467788ee 0x223424c4d398dc6 0x3ffc38f8f52911b 0x1b6c84d4da79c52))))))) (q (q (q (q (q (q (w 0x3ee25c3cb8706ea 0x95e09985b504ae 0x2e1c2d586df1ef9 0x11dc12c877f0ca2) (w 0x233c534870a9b83 0x1dfc5cd88de9c0f 0x16dc1a48e07027e 0x19aa3bfc6f91e8a)) (q (w 0x1dfc474466b870a 0x1be4829477f8cd6 0xcdc54c8fde9c0f 0xff4351837309be) (w 0x34ac3fa8be510e6 0x29b441a869905d6 0x150c2a48e7b1402 0x11dc06281330e3a))) (q (q (w 0x180c326862d0c0e 0xbd45564543928e 0x32746c58b2d19ee 0x150c3048a5f0cc2) (w 0x370448588ef0b6e 0x2f4470986f90e3a 0x1dfc70381330ce2 0x21ce5cd89488a87)) (q (w 0x1f40ac84ed0f2d 0x22c43388bd110e6 0xa8a439ce070266 0x387c4944a998cc2) (w 0x150c4394aad8446 0x1b7c5c345438efe 0x134c29f4bd19cfe 0x1c2c62a904c9b83)))) (q (q (q (w 0x22c462ac3e506fe 0x387e009811e9c0f 0x223a72fc20b20a1 0x1bb433e853d08c2) (w 0x1b7478c873c911f 0x165c67588550dda 0x1d02675c22d10a6 0x33ac1d98e87111e)) (q (w 0x214c2cb888101da 0x378c0048e1e9103 0x180417e887d0a32 0x397c2cb83eb087e) (w 0x352c5ad8d88911f 0x6560ca8f5896b7 0x1b3a675cf0506a9 0x230429e4e1f8a02))) (q (q (w 0x359480348c18c52 0x32921ecc3d91996 0x2b0c4404e6b8b9a 0x230c207899c9103) (w 0x2676828820903aa 0x282a73bc259198d 0x9446574a0b822a 0x17dc27d813f06ee)) (q (w 0x1fec28986af142e 0x279c207899d11ae 0x1bc429683b30d1e 0x293452088830dce) (w 0x345c4a7811514ae 0x26762cb8da51262 0x293611784650c25 0x332c8204caf8ca6))))) (q (q (q (q (w 0x3a6609990d49cff 0x16847a84eb381ee 0x114415b4ecb8b22 0x1bac3908bc91fe2) (w 0x3b4a228c6630d12 0x171c8654bc98842 0x29043478de29dcf 0x14342374de390fa)) (q (w 0x165c01a90aa9e0b 0x4fc58885709efb 0x38a42288da69623 0x3cda6d3d00f08a3) (w 0x4cc5e84f9f867e 0x2f427d4c25917a3 0xbf27dec25908ee 0x1ad45e44ff38416))) (q (q (w 0x2f262918e0c8d6b 0x31027fbc0dd023d 0x26da7fcceaf0f2e 0x2f9c7dc4fff84b2) (w 0x7ac1168abe97cf 0x3634375835a9f73 0x1a247148e7d1536 0xecc0c5435b8cc2)) (q (w 0x4fc19c8e4c8317 0x39da73ec21511a2 0x39f44aa888110be 0x39f68448a7f04b2) (w 0x401e46f8e5f12ed 0x401c73e837f1161 0x165c69c90891736 0x1a3c3768f7c9163)))) (q (q (q (w 0x223c73ece870e82 0x1bb44c7488f8b2e 0x3a1c3a08a9f200f 0x254a808c35d023a) (w 0x320a588d0451622 0x96473b904190c6 0x11dc588893b12d6 0x413618888889623)) (q (w 0x25244b088bd11fe 0x19f42fb85ab1622 0x2904291851315be 0x7fc0b388851bc6) (w 0x34e41c790510412 0x2e6c21390890b2e 0x1e0c48f83549623 0x3f847be885b0dda))) (q (q (w 0x414e116867d0d1e 0x1f9423088571681 0xecc37688ab0a6e 0x2aea455ce870e7a) (w 0xcf418888b3117e 0x271c140827d0676 0x32c3c18ab9069a 0xc41d9850310b6)) (q (w 0x17dc7f080170056 0x19f43628a9f0e82 0x290463786ed0a26 0x34e438388851bc6) (w 0x22043df822d0b2e 0x22fe83090889167 0x144c2308c7d0bed 0x22146f18c6f0a46)))))) (q (q (q (q (q (w 0x140c0654ab98b2e 0x342c2fb820f0056 0x144c17e86c5153e 0x165c6f18a4118de) (w 0x378e2cb901098fb 0x378c63ecda518f9 0x22ec82688fc9fc3 0x4046828820903fe)) (q (w 0x263c2d5852313dd 0x125c28384610bee 0x1e7450888151b12 0x2ae4076815b0f2e) (w 0x404446e81e100fa 0x11dc4af888f12ea 0x165c69c87072092 0xdfc7f0498fa112))) (q (q (w 0x1c1c4c786710cd6 0x251c84485971a72 0x36263718706931f 0x3f862cb86611c52) (w 0x3c362cb8f0d1109 0x3a1c3a0861b200d 0x12d422e50078b2e 0x1d048038d88a023)) (q (w 0x41fc81950078b2e 0x32c1075055880e 0x1e0c43650578a06 0x4082830ce7710ce) (w 0x1b7c70650218ba6 0x19d283ac13f11ee 0x171c7fc46758672 0x11c468a507f8812)))) (q (q (q (w 0x1e5c3218a171422 0x4cc5ea815904a2 0x426e6d28d169a2b 0x3ef27d1c5c71f45) (w 0xf943ca50a98ca2 0x19d620386748f2b 0x23fa834d06910d9 0xecc1e087410b4a)) (q (w 0x3732855c94910aa 0x7b446f50cb8f96 0x75c0ac50cd91fe 0xb7c86250db8266) (w 0x1f2c6d28d171eaa 0x31a428485770af6 0x345e0f885ed0bd2 0x17ba6d2d0c51ea9))) (q (q (w 0x10c27aac50b0b02 0x369420290e38612 0x126c6a882809b4b 0x1dcc11780750c2e) (w 0x126e3e584631f96 0x4fc51d892d15e1 0x24b62da86178836 0x28ee2768843162d)) (q (w 0x23ca578c40d21c5 0xd8429e4d5183ba 0xc8415b436199b6 0x36ce6d9874099b7) (w 0x2f226c1cd83121d 0x4dc09e4bc98242 0x1f242c44137956e 0x114c3c88fb4827b))))) (q (q (q (q (w 0x33f60388cfc8f93 0x17b27dac0711801 0x13865248a1109c2 0x3f2e1e2830d0865) (w 0x125a404c7671011 0x27bc23b85231d02 0x438e0f188d29d03 0x273a20ec41d0ea1)) (q (w 0x37ca872c66f1a96 0x352c663878f05d6 0x3c8c47f478fa1ca 0x43964bb892903e2) (w 0x1dd2754c1331d51 0x188a873c0f901e2 0x188a874c4cd0992 0x3d4c004800f08be))) (q (q (w 0x21f448d84f70026 0x1a241978edb0d96 0x258473b895e9db7 0x11dc5d650eb9276) (w 0x230683e88c0975b 0x43122b8c1330ae1 0x171c30b507d9a56 0x3b7e1e08edea18b)) (q (w 0x38223eec0730fb9 0x165c2284e098a4e 0x418c83d4451a01e 0xdbc31b500f8d56) (w 0x1dca1b7cadd189e 0x426a31bcd2b17d6 0x2b3a5f5c2b3055e 0x259a627c94f14fe)))) (q (q (q (w 0x418e4e489d3208a 0x313e0a58c4f0546 0x253c49d8d1f1279 0x41144aa4d1f928a) (w 0x418c074897712ea 0x253a627cc4f1a3e 0xb8c83b5063a0c6 0x3dd45a98f5910aa)) (q (w 0x1fd43e3878300de 0x36fc43389c51206 0x193c73b82590672 0x253c4e9896712fa) (w 0x1b8c830406f9392 0x29744bb897512aa 0x31403780e90e0e 0x1be627866d0cfa))) (q (q (w 0x7c420483c116d1 0x2514608895311de 0x275c82289cc94bb 0x41de822908a989f) (w 0x422e1e081f116e5 0x26dc4e188ff045a 0x2974627840920ee 0x25aa627c5410672)) (q (w 0x25844ae893b13be 0xea42bb8c4f20ef 0xa8c38386e71a72 0x21b2627c06f20c6) (w 0x219c4f387830e3a 0x274c4b38e7713be 0x418e4de89c9129e 0x41844da89df1399)))))))) (q (q (q (q (q (q (q (w 0x43941168b72a1db 0x3d3c4db89c30812 0x150419c8a5d21da 0x20e483b86e3084e) (w 0x1cfc1d485770766 0x1c1c37186e71a72 0x313c33e90630546 0x25d2037c06f084e)) (q (w 0x854869897720c2 0x1c7437c8ae92126 0xe9c4bb4c4f8e8e 0x1bc3348c4f00d6) (w 0x41843718214874f 0xe9c4db89b512e6 0x1bc3348c4f1a3e 0x25ac12c9040874f))) (q (q (w 0x258449d89a321d6 0x1bc3348c4f074e 0x313e4d08944874f 0x26844db90611369) (w 0x26844ae4d1f8e3a 0x1bc3348c4f1a3e 0x2b824d0c3a7084e 0x3dda627c5251ada)) (q (w 0x3f7c119846309be 0x19f434786111af6 0x297268fc6031296 0x29762a085770b4a) (w 0x29743a2818b1481 0x1f7c4288c4f1a3e 0x180c2048f6b1f32 0x2524608894712a6)))) (q (q (q (w 0x62e19c8541128a 0x20143b981f11b49 0xea44338075120e 0x50409c8e77138a) (w 0x2e1c4e689e10dda 0x11dc12c89df21da 0x2a1252ec339018a 0x1f9452488571676)) (q (w 0x1ce46a04b3b8fbe 0x2cec8558f590dda 0x1ce611683390cfa 0xecc41c90e516d1) (w 0x1cf439f85770b4a 0xf046b44b3b884e 0xea454288ff114a 0x1ce459d86ed0e22))) (q (q (w 0x275c11684090b6a 0x1ce619c8a5d1386 0x96473b8de916a9 0x1ce44db89b51382) (w 0x192c83b80c50316 0x26841d3806f10fa 0x326c2d5892280df 0x23bc0f680f71402)) (q (w 0x242c4a7871d1ce6 0x11dc0358133127a 0x253c4a488cf127a 0x23720c5c06f128a) (w 0xe9e3288fbd20c2 0x237c73981330d51 0x1c741d389b712ee 0x1ac46943a78672))))) (q (q (q (q (w 0x19447de88e511b6 0x26dc03589768d53 0x62c1d386a913a6 0x42a449d406b80de) (w 0x25841d3c8d10317 0x1ae037806b0d53 0x247a39ccc9b0d79 0x17a42ec88431d5e)) (q (w 0xff42bb85a50b6e 0xf7c0f48cf714aa 0x109c37c871d063a 0x25147de88da863b) (w 0x2b3c325831d136e 0x1bc8318427071e 0x125433b431d80d6 0x251c4678c1112a6))) (q (q (w 0x3142a089491296 0x305c65643df8672 0x3daa2ecc25913be 0x275c46f86778266) (w 0x236a1efc3df0bb2 0xf7c4db89452152 0x1aa4037806b063a 0x1dc43ea406b80de)) (q (w 0x2c4449e406f862a 0xc7672f894f128e 0xf7e4be88b112e9 0x2204188807b1e11) (w 0x17664e488c3045a 0xf7c2ec8b11131d 0x4144104831d0ca2 0x954455431d9cbe)))) (q (q (q (w 0x3b4663905304b6 0x22c444088b310be 0x233c46e88e10ca2 0x3142cb831d11ca) (w 0x223c49e431d80d6 0x1aa64a79089117e 0x204442f831f16b5 0x19a44be88811cfe)) (q (w 0x11dc2cb89311392 0x304c74046698ca2 0x1e64408882d02b6 0x263c55c888101da) (w 0x22ae03e86510b2e 0x19a444087991f15 0x1aa432888ab1392 0x25da18ec31d00d6))) (q (q (w 0x270c844888f1622 0xc76035831d13a6 0x42244478b1112a9 0x1ac18e896712be) (w 0xc7633588ce80d7 0xa3c4f34669929e 0x24c41be8795051f 0x11e1a480468d53)) (q (w 0x25f4023818f13cd 0x11dc4de88e50d52 0x1dfa354c06b0cd2 0x19ac70388db031e) (w 0x1ac23b86690d52 0x253c3278fa8831f 0x19a60c784771392 0x3e222a1c54312a5)))))) (q (q (q (q (q (w 0x25142a186a98266 0x3ea22a1ce0708ee 0x63c33485430ca2 0x3b020c7c47700d6) (w 0x275c3cb8ebb1492 0x4334099887302b2 0x274c33588df0ce2 0x237c03e89b71c0e)) (q (w 0x1ac4a489d30cd6 0x3aec71c418f831e 0x150e2da81330c5e 0xf7a317c4031549) (w 0x1ac472899d1cbe 0x274c4e4864f031e 0x27243278fbd129e 0x1c1a1efc9d3129e))) (q (q (w 0x31546f18d3918fa 0x19c41ef90890cd6 0x1ae0c7859700d6 0x253c4b3839502c9) (w 0xeb449689e682cb 0x27244b3806b02ca 0x15047af828e82cb 0x10bc5588a84831f)) (q (w 0x213c42188051492 0x123c4e3428f8812 0x29243e08b3d0d0e 0x201433985091422) (w 0x17b463487fb0ffe 0xb7c1478d170fee 0x16d40f886532136 0x3694570849a851f)))) (q (q (q (w 0x214c52488130272 0x211c51c88050f8e 0x137c42788451086 0xa3c2bb90b90bd2) (w 0x27644cc872b0812 0x240c0f886531262 0x11c4f385b50ce2 0x2724316818f12fa)) (q (w 0x26f40358165129e 0x59651c8c44808f 0x11c0c7cb9b00d5 0xa3e5458176808f) (w 0x259a1cac40912a5 0x25f4104899d0bb2 0x27243298e5f20a2 0x3b4485f43ad929e))) (q (q (w 0x1e5c3cf8a491006 0x23944a7897d1f16 0x11e023818f075a 0x3d7c1d6d0c513cd) (w 0x63c0358541008e 0x1ae1e18b84808f 0x15421efc65b0545 0x1a9c666448f8a56)) (q (w 0x784207806a8937 0x160c1e78b7680d7 0x94c4f145d983da 0x19ce33e8e208cd3) (w 0x2e4c40f857d01f9 0x37c1a6477f818a 0x1e5619c87f50f06 0x1e6e20381e10f35))))) (q (q (q (q (w 0x3e43348cf906e9 0x409a423c33901e2 0x359220cc41904ba 0x2d6439a487387aa) (w 0x15d41d18a2e9103 0x163438f852d110a 0x16342fd871f0e82 0x88411186f68aeb)) (q (w 0xfa61f48e408b1b 0x14ac7c9811f1109 0x300c17082809157 0x35ea458c22d00fa) (w 0x13f436748b390a6 0x15443788648917f 0x1c0459046498e06 0x13cc007848a923f))) (q (q (w 0x24b628c8fdc9247 0x3d824c7c5cf1e05 0x2b0c74b499d8a32 0x278e2e585749343) (w 0x1cf4517c6e319f5 0x2a16001814694bb 0x2f32558c07d1b95 0x55255cc6b10906)) (q (w 0x2f42567c1590036 0x338a588c25f08fe 0xf40208c631dee 0x2b3c0ac83d30083) (w 0x13b482a879707ea 0x33a590c1330b6e 0x434c4b34b3b841a 0x3f040318f6c967b)))) (q (q (q (w 0x3d4c2ca853696b3 0x2f361e6908096b7 0x305e1228ca717e9 0x2da2627c11b1565) (w 0x318e0ed85b70b06 0xc4403d876d0501 0x38342b1878e8edb 0x214c5088add0616)) (q (w 0x22343cc879709c6 0x180c3168a0302b2 0x18aa2b1c4770c9a 0xd3c11286d90ce6) (w 0x3d1a339c3c306aa 0x383263ec4a30992 0x1e5c5618a11149e 0x293e07b909d0f32))) (q (q (w 0x32b62eb85d51fb9 0x40e24c5c6611315 0x19844924ccd865e 0xa8c203906919f7) (w 0xe3441188270e3a 0x1c553838510ee 0x345e5568011001a 0x1fb4561885519f5)) (q (w 0x208c1e183391842 0x1c1c28877071a 0x24d41518011001a 0x208c55682591a2e) (w 0x444138aa7071a 0x2092556c00d000e 0x2e6c330884120ca 0x2a9c1c6882319be))))))) (q (q (q (q (q (q (w 0x24e42048f4310ee 0x1c0088827155a 0x37a473b4aad801a 0x242a67dcf751843) (w 0x345e2048cfb205e 0x87411083851325 0x209c68b89389a3f 0x347c43b8aad123a)) (q (w 0x345e0088007001a 0x4e403a83c30f29 0x24d420283ff10ce 0x33ec73b8e4d138a) (w 0x208c19c8259031e 0x24ac68b8ae9071a 0x1824556891d104e 0x1c0068d1f10ee))) (q (q (w 0x196c32247958022 0x87c3ca89290df6 0x344988aad0446 0x1bec7998c668c8b) (w 0x88c330821f001a 0x3dd412f8fe68f2b 0x1fd43c18b551a1a 0xce43988897100a)) (q (w 0x1be449c84090e26 0xf0c3ca884116a2 0x189433e8689126a 0x87432289250cc2) (w 0x247441389170446 0x24c468f8877155a 0x19160088007001a 0x1a247314795919a)))) (q (q (q (w 0x24963918b28922f 0x24ae111821d0c49 0x124e6d084750925 0x32f2556c61908dd) (w 0x3c92111c223043a 0x3adc3ca4b298716 0x22947834c67919a 0x1fcc3fa891d169a)) (q (w 0x444118f7518ce 0x24e420d800d000e 0x23343ca838b15d2 0x319e3ca88cd1652) (w 0x266a531c5ab14c5 0x34008800718ce 0x32f6279848a98cf 0x243c4668f810f29))) (q (q (w 0x319e110821d18ce 0x345e48783e51b05 0xdf410e82211325 0x16ec2f24d1f921e) (w 0x243c6fa83689a83 0x12b425389249ad3 0x16342568728924b 0x14ac15986fd1ef6)) (q (w 0x1f7c84a87e49adb 0xdcc5448f9c9b07 0x36862cc853e9513 0x1ca2613c5d1184d) (w 0x16341598d6d0b96 0x35a22c6c6fd0a56 0x8841d983c30792 0x17ea394c21d001a))))) (q (q (q (q (w 0x3a4a6b4c5cb0b16 0x16646274d6d900a 0x16542c584b4989f 0x17443808e9a9bc7) (w 0x388637e85509c0f 0x38e619c83c31c8d 0x343c1b9806d1f3d 0x1dbc3f78159159e)) (q (w 0x111c560844c8fdf 0x39062e88e209583 0x3092731c5990a6d 0x197e37d804d0cbe) (w 0x182740c5cf00c1 0x7945664e9b8b96 0x3aee36b8546959b 0xe7c152842107f1))) (q (q (w 0x10de28f84369d83 0x3b46042807f1079 0x3bde04180891079 0xf4a3b5c0f10ed5) (w 0x34360628d0d1ed2 0x1f6630c87d90a75 0x302c42a4f0386d6 0x19aa605cac3143e)) (q (w 0x2ab46504f07a05e 0x3c1e783896a955b 0x279c4b583831e49 0x16cc2398a029e13) (w 0x142c2bf85ee9e67 0x126e241849a9e8f 0x192c5cd8fbd13ad 0xb5410b4f5f8e0e)))) (q (q (q (w 0x3d3a10bc2a50592 0x1c2c4d982c9a152 0x26ca7b5c953154e 0x3d7e3ec852b1ebe) (w 0x254c7b5835f0e0a 0xb261648a9486bf 0x3c244a9835f0e0e 0x279c4b58f0711d2)) (q (w 0xb247af870686bf 0x29f413e4f0792a6 0x93432b89d704b2 0x3c1c32580ed0066) (w 0x89419c82c90e0e 0x195e4a9807d0692 0x23a253ec1eb157d 0x9645f646578cae))) (q (q (w 0x2fb65cd89d6957f 0x2f9a32bc65713cd 0xdc85b4be78672 0x3c2633082169e0f) (w 0x80406884f9018d 0x3d7e85489d689f3 0x96423b813f170d 0x3a454a864b0672)) (q (w 0x32644eb89530e16 0x3dae1a4824d0716 0xdc29d86e70e15 0x3dae1c58f6b0226) (w 0x91c126885d1e11 0xf0c5b94f098692 0x96423b8b869eef 0x169476f89069f03)))))) (q (w 0x3ddc50b89e90ff6 0x26cc0f4840711ee 0xdc783853b0a56 0x89419c8f090226) (w 0x7c4cf6b1302 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,9408979023550479835298),(18,128450877253388956818538501),(26,14765670533),(32,3468379734760782635015),(33,10551960982613844508679),(34,8412530502476195242009),(35,139103523110999),(37,13209201878897367883817),(38,1139537711398584407),(39,129659876868988179732037639),(46,126457663250575),(48,1108007568553951367),(52,10330320810210796642311),(53,38388007008281436214435865),(55,32038674262801896899411984),(76,386578382959305066761281567925472304726033),(82,544759511306622050728527675525),(88,47522051017484428944849675546773340177),(91,4422080338314117699579800034803847),(98,67),(109,124824616366432827151122451),(111,51509734987502575367690101888523583492),(115,11843278126314204741670),(116,136904768495769),(126,1033125766064871882756),(127,12101532540045589946385),(155,14648255077280830210052),(158,307041169708493860410606764060),(169,10330847735215691055112),(178,66797837443603829191082006),(192,1612345298226110505),(193,47525620721578902731620965680362438670),(194,1108007568822427783),(196,14093884498192760496193),(197,6641584527903524552729),(199,1139547610224590935),(202,762601591827481013987880181787),(205,11806335077677747380245),(208,1116994422614433833),(210,129757943029936),(211,1008912431551160473),(212,1121531562716307637),(216,66800826099900788803485832),(228,10551758312384275628054),(233,28412966665566990771601428),(266,136905708019865),(267,1144041864137384101),(268,1139538264174731440),(269,123709957603473),(273,139103590449315),(282,51177306242105847302383458256748167174),(283,6004316231099598000573751083728900),(291,810742502202318980),(292,1026919682631073957),(293,1026915284316102788),(294,1026919682362613892),(295,1026919682631049348),(299,314468810091766570104551317524),(304,10847144917140509089798),(309,123314344702294604793872450),(310,126455515512999),(311,126455112851590),(312,126455515504774),(314,792375319292019495444523851813),(315,123709957546129),(316,572017632325673008),(322,85771571437601),(323,1148555905367113890),(327,6789122479187261030428),(337,17114800360),(341,1112492474403037348),(344,4990042279903893563844248003068052),(346,1108003719927357575),(347,102266259734690),(350,108202661339683947062591529),(352,13134550210374361653293),(356,1121532105357336601),(358,631417429234187251788138356884),(359,391848905736101913),(370,175926222905361),(372,252559717614711136174987067396),(379,9408965512751396298927),(382,123709823770784),(389,13134644787616005505101),(396,1013431975707672733),(398,1121495824292184088),(403,1116998822943662096),(406,62871706577752443885592712),(419,102266662445202),(425,139103322169492),(427,1139541561568633005),(429,1139547610292125864),(431,139649050722356),(432,626468994951359375359136473269),(438,584376917884796147473245946020),(439,124825649627337670324174911),(458,1144006668691431464),(461,170428396429350),(462,108210298332288151586324518),(464,130307430326419),(467,6641584554842633461812),(468,139102315061401),(470,17047683159),(485,14905446626656480772125),(488,2535603289261842429467073706270749),(489,19949194611137382822494212),(492,76473265890690621108625570),(495,17114800359),(500,139102986444973),(502,55617266207344130883035289),(505,1139514621251829917),(506,423374100778622995),(507,9298023808193998979227),(512,262463238002884740209226858500),(517,9408870922864898834484),(522,210015244501051),(524,38387896273771601955954735),(526,1720444884026638383),(527,1148524020670759074),(538,11806208974138261053457),(539,123709823656081),(542,10957937993567776972841),(551,80273342496835),(552,139103590686889),(553,188022797295683),(554,1022576859608056048777880059908),(555,120960708747417),(556,887298196832829572),(557,896305396087570564),(558,950348591616016516),(559,124804368744580),(563,1459221259950268420),(567,125358017388676),(574,262474421489161483201370275844),(576,139101979713693),(580,8781695131860396802182),(581,126457663250566),(582,11363649242107861958661),(583,135254830145734),(585,108210962388052657274740804),(586,4685936917165254262831),(589,9076843046387612049615),(592,15053020595190753755202),(594,923326993851793540),(596,1396220894757855257),(597,932334193106534532),(599,869295893689606294),(600,986377388634980484),(601,3800484181233801437201),(602,119860593524899),(607,170428664791065),(609,1639370194458026028),(611,15385147562957692182545),(624,1022644862607760090003017424928),(626,572010483352567861),(627,31435797822528365793714184),(628,886471457437845056170932953120),(630,227055661408321),(636,62569032400989367489888392),(646,828761849185247365),(647,106389051217826614702506001),(660,1801489334743490578),(673,4685936918815998222361),(681,122060220711062),(684,11363464594523139842073),(689,20937876489859058136802284616439480328),(690,126035128804232467466305562),(696,11437553330685716373529),(698,139103322226907),(707,262472305979671133941301526556),(710,76776087826064868361560227),(723,36875853429412795251048468),(735,1540300897656692758),(738,123314344738327250707513410),(748,37783433305411991298613273),(750,38387453493361538668937248),(771,15436906723),(773,9408956492909435797708),(778,1261043631469543432),(779,8523595863),(780,14094540948),(791,21103644591356310488466182758950354988),(792,38388006954236044213231703),(795,1002816059063645395572853194758),(797,131407277514886),(798,1139547610291798184),(799,74357719601440902302277839),(801,1071984270166769830),(802,12886237337),(803,15237479035876493942822),(804,8781690632659889864870),(811,9371702684901761335349),(815,9335174024609922359383),(820,262463237744544753136515039236),(821,136901345738905),(824,16980025501),(825,7708078290577981584557795260669972),(826,3726634151795065528361),(827,4685909891719199367193),(828,257520847020840731086673985561),(829,262463237744553761984097738756),(834,1639370194458083372),(835,519972560299795235629690440237428496515116),(842,9408979014204631015586),(843,1135037413527748780),(848,1648378493358686254),(849,1648386740299874350),(852,4685909891719535009817),(858,1148541613930717359),(859,1144045712428351662),(862,77078356160925530878050466),(864,9408947491206262562978),(880,1148554808607236246),(915,9076816018191838306482),(916,89618586804285),(924,77078356174465467019624610),(932,1148555359906750654),(933,30527332525343723378384916),(939,77078097816453000413569202),(944,140203706269886),(945,963869838073323654),(947,1751936540138848260),(948,170432825442329),(949,118779396986059571631013892),(950,257511175503594338563137994769),(951,3449113),(952,1751958533056086060),(953,1823994134176776196),(954,1842008532686258180),(955,7748447747163028619411),(956,15385147558008749203476),(957,886442145340542819275419435046),(958,1769972931565568044),(959,20771337599837721755763337266649415684),(960,3449175),(961,3547445),(962,1860056471401144358),(963,67103316016394208050987140),(965,32038895664264827327799312),(966,3481873),(967,59487618077575848663061454480952885314),(968,188022797295635),(969,292754868647698440),(970,12886237208),(973,391848904930566152),(975,3514649),(976,3547417),(978,3416349),(979,139102650605721),(980,3514653),(981,3383583),(983,3514655),(984,3547423),(986,1008928926910300366),(987,1148557009912447198),(989,123160269340877),(992,3449129),(993,3481897),(995,3547433),(996,15090976935049859096580),(997,14942340130748496445506),(998,1783483730447679532),(999,1878068121400131634),(1000,1819512527466643500),(1001,1842030525603495980),(1004,128107198849172),(1006,12101532542244747419653),(1008,29319919505397767626555414),(1009,3121461),(1012,139101979844796),(1013,472924530878593241725456924680),(1015,8539156906375245376196367035342870),(1018,3547447),(1019,12987079838376621506589),(1020,80273342496875),(1026,3547457),(1027,1720444885033402430),(1028,1463706163987136516),(1029,2990405),(1030,139101979811997),(1033,3449161),(1034,3481929),(1035,79404835863499279313840742156118049657828328587091958154358259750),(1036,1589840494832894014),(1037,140204712960188),(1038,7563957791726800871560),(1039,14610298737421724516418),(1040,3318109),(1041,756685010740740136),(1042,1026900988382969956),(1043,864771401797632064),(1044,1134987379439861884),(1045,15237582613719651172374),(1047,16712007911),(1049,3800421137435886690326),(1051,1143994578694602878),(1052,864795044384989340),(1053,2515281262251981717995589676318748),(1054,963850593599782998),(1056,1035908187637710950),(1059,65969227100266819955268136196873854997),(1061,3514721),(1062,684627416702812184),(1065,3416421),(1066,11363649245956354228265),(1067,3481957),(1070,16711999717),(1072,3449191),(1073,3481959),(1076,32947139744644019507281964),(1078,93096623288784281955377193),(1080,1008886589873487968),(1081,869298644079485090),(1083,810728206269186100),(1084,1860053722890649650),(1085,657604719426961424),(1086,2072795),(1087,572024229395562561),(1088,940906369503238031822543355964),(1089,1148557008301211796),(1090,139103322128532),(1091,1134992872366907445),(1092,391848905266298909),(1094,31435023104301719850500104),(1095,9335079445720085242036),(1096,1116978477883990077),(1097,139101979516989),(1100,2150190453584401461496005454520324),(1101,126034354072493372836585513),(1104,1139536614907093149),(1108,101167217844371),(1109,76472860093831350999777426),(1112,89464348029142593092001817),(1113,15385071003415039746116),(1114,122060220211335),(1119,1062963875161890992),(1120,4787215711312213245700122248380584),(1125,125357547167876),(1130,1117020816129425449),(1131,136354073264332),(1137,507587455961990950708201242668),(1141,76170591758966837843533957),(1142,139103053307932),(1146,11806353092076257116189),(1147,170430141308978),(1156,869295894964731965),(1158,136904097587350),(1160,140204444541112),(1162,1585320401323089945),(1163,139103724937380),(1164,74357424408490929508958342),(1165,16980254925),(1167,1148557009174118615),(1169,1035947775090065607),(1170,140204243116195),(1171,15053034108739421585474),(1173,129757943210147),(1174,8302016732800855998516),(1175,1612349146651205673),(1177,1121523862712123545),(1179,89618654216292),(1184,69827377684533),(1190,1387177408666705956),(1196,623990997887383082222459519124),(1202,170428463538214),(1206,170432825843750),(1207,1071984270032773325),(1212,3800484181232660586504),(1213,14093884496543895789647),(1218,8117414157133615865989),(1219,120960708944025),(1220,1108007568822427798),(1221,75264081897717705106325636),(1222,77078282130749907755303060),(1223,1013428127551193233),(1224,828761848245551251),(1225,828761849185206425),(1226,1144037465621381325),(1227,188022595969049),(1229,136349240836228),(1230,1013430876196315289),(1231,756688860038086696),(1232,229252201357332),(1233,1035926876180766772),(1238,12102005474083972915225),(1245,1000352269719158943043914375200),(1250,31133566489221897969254408),(1251,89464348029149190027550728),(1256,1338760365869130634451910846971913),(1261,1720444884026400827),(1263,4685936918815998222377),(1265,139103322202327),(1269,175926223011872),(1270,175926223011869),(1271,1540287703718486098),(1272,12618036870511105556559),(1273,17047216301),(1274,76473782579684604398510133),(1275,2892057),(1276,29319919527889374464344072),(1277,1720444885033271358),(1278,227057674985566),(1279,1139532215585505332),(1280,28412966809682178847457300),(1281,28412966809682178847457288),(1282,436896997308571656),(1283,108313439240333),(1284,1540284404713701401),(1285,869298094323679385),(1286,869294245831483545),(1287,1148536116574019782),(1288,3383639),(1289,18135842811238431282331656),(1290,31133308234813112372609032),(1291,3383607),(1292,2547993),(1293,2287634973514098982932),(1294,210015244755041),(1295,3416445),(1296,14056855885013754445856),(1297,37783433323428041827393568),(1298,170428664692761),(1299,51510160965148391581751650419803832326),(1300,1261055726567235604),(1301,140203706269907),(1302,1121531562514981033),(1303,138003139313814),(1304,240186664340723270208700227606),(1305,66498963579883003948712076),(1306,4685909895569302102041),(1307,3468379716618840866835),(1308,1589840493758890006),(1309,53332488675393),(1310,232759023736076107084845989908),(1311,16846127252),(1312,139104060407956),(1313,170430141284405),(1314,140204713017564),(1315,1148539965200285846),(1316,3383679),(1317,4686035995259021279292),(1318,13134550210374361489413),(1319,31133049881308641494245398),(1320,101715093749800),(1321,139104798736604),(1322,140204712886460),(1323,120960373399705),(1324,1724914395572043808),(1325,1589822351347335190),(1326,9335115471769801638038),(1327,140204712960220),(1328,274854729019115366590001463342),(1329,1108003719926767687),(1330,38388006895683750760792096),(1331,1724931989905735712),(1332,101715093651496),(1333,4685936921012739637289),(1334,3800484194429417340950),(1335,2548021),(1336,29319919527919614859722784),(1337,29319845686888028388589600),(1338,1445708813008764960),(1339,250083535267882063511752671273),(1340,15827743316089871400992),(1341,15348127970173423058976),(1342,2398315440155648008200),(1343,101709120864280),(1344,115465033918161135642271766),(1345,140204713017532),(1346,83573018345605),(1347,3137857),(1348,29318849481635007637430294),(1349,84122639171612),(1350,1112492474403037332),(1351,115465033918153988346748953),(1352,869298094323605664),(1353,227053312294950),(1354,136905774579798),(1355,756688860037414952),(1356,17114800357),(1357,139103590645948),(1358,139104060145843),(1359,130307430326404),(1360,1134991228737126452),(1361,138003609215111),(1362,262470492037476332793191841836),(1363,16711868600),(1364,103366442524819),(1365,1108003719927685270),(1366,8412661153049374523524),(1367,1139548159443738805),(1368,1589793210597842966),(1369,14765711508),(1370,1441221706257014832),(1371,119998505593084561080893444),(1372,9408884439714182652111),(1373,2150190453584585897409895756611588),(1374,38388006895683750760939552),(1375,1396172512890789910),(1376,7121289991448763343008),(1377,3416373),(1378,139102986543292),(1379,139101979771037),(1380,3468267136524231065622),(1381,193520556695584),(1382,4686035992508765700113),(1383,1261025489527685125),(1384,1121531562716209321),(1385,6641553030194527731764),(1386,7895931627206777421888),(1387,125356339265668),(1388,139102985756733),(1389,9187347846801680384148),(1390,3383655),(1391,1148557009711014095),(1392,1720444883154198590),(1393,1139541563179573456),(1394,13171443699621292458022),(1395,1139534415682732237),(1396,17114800312),(1397,1139548159779184797),(1398,1013424278723928224),(1399,703187724824897537175839735820),(1400,11806488200064071442464),(1401,1071984266475577509),(1402,9334921797191997825177),(1403,26296534932603932594405401),(1404,154484739457046),(1405,3121509),(1406,1391681012522254396),(1407,14020097521897922011165),(1408,38388006873149807557754918),(1409,138003474841748),(1410,1855518784765788192),(1411,4685765761686709780512),(1412,38388006873149807692054560),(1413,1337602078234935316),(1414,6789122481387425824901),(1415,15827450544176243048456),(1416,468430991934038023),(1417,37783433305389451108974621),(1418,38386973733877892142907421),(1419,1585320401323089985),(1420,16020111946448387969302548),(1421,31435650401713008196976648),(1422,31435650392705809076453384),(1423,31435650401713008331194376),(1424,240186664193203371809869889561),(1425,3137847),(1426,4686022485557972975654),(1427,1540278906014343187),(1428,136902151053465),(1429,31435650392705808942235656),(1430,1139514621721690274),(1431,1720444885033271361),(1432,1878069772278267964),(1433,1589839396126556220),(1434,37783433305410893599178784),(1435,169328817643556),(1436,1878069772278399036),(1437,68009752068149049088393352),(1438,833264897378222132),(1439,170428463489062),(1440,13134545706772720951337),(1441,38387896215219308503482400),(1442,810733703222796349),(1443,209465488941153),(1444,95668787273862),(1445,572025878663102544),(1446,3514711),(1447,2810167),(1448,16712122597),(1449,89464348029142593159110694),(1450,1396185707835727910),(1451,9335160511064878760114),(1452,140203236565127),(1453,8449622215535994978509),(1454,1711437685778513980),(1455,572025878662758438),(1456,37782916796576829731733536),(1457,96718677692073663508422681),(1458,9408974512256620175567),(1459,1589806406750928928),(1460,29319919527907518889558048),(1461,117661570228358),(1462,9076870067984973611171),(1463,869291495843684413),(1464,4612235510912603635741),(1465,19647332235247982129479712),(1466,19647332235247982129446932),(1467,37783433305411993916112928),(1468,130857454665901),(1469,1544788004811014176),(1470,29319919527919614054105113),(1471,423386198426787893),(1472,9408970004258610659534),(1473,9298230997419579539660),(1474,37783433354935644885319712),(1475,31435871731111196553953302),(1476,3468379737511440990233),(1477,1071984268556165296),(1478,1540282755446259737),(1479,572024229797994543),(1480,572025878662783014),(1481,1787965337157812228),(1482,869298094524981415),(1483,4685909894466367594516),(1484,9298230997419579277484),(1485,2040039),(1486,1932114065640620064),(1487,10330613552982870114321),(1488,170434436251686),(1489,1860038328989302806),(1490,810727104274112564),(1491,4686035995257544638493),(1492,1013429776952729733),(1493,37782510824074424638218265),(1494,99135754595085518851350553),(1495,869298644079460514),(1496,12886466733),(1497,1139538264443338916),(1498,2531609),(1499,1026924631305814181),(1500,1337586683192983560),(1501,828761849185280148),(1502,3579060207452397240342),(1503,1860056471401144342),(1504,8523395679379461947524),(1505,92368640614409),(1506,29319845686869884097691656),(1507,154485544763414),(1508,1540347081171722327),(1509,1396172513494769689),(1510,11363757328498919055401),(1511,136904701313193),(1512,3837386685926659637273),(1513,314465182133603519358027825172),(1514,2287567419519688425480),(1515,257506036793998641153001570312),(1516,124809335308436),(1517,12987070831177568067609),(1518,71939646596776409890603142),(1519,1148557008704118946),(1520,1261025489527570439),(1521,16712122537),(1522,1148557009711120574),(1523,3209972182148117110804),(1524,139101174210708),(1525,139102986395829),(1526,139654687866982),(1527,1860056473481756734),(1528,14093623317),(1529,99140034721629315506159624),(1530,1044961022799282309),(1531,1540278906014556182),(1532,71939646587759314225987749),(1533,1261030437799796758),(1534,4686035995257544867872),(1535,153933775577096),(1536,10330415389651463372805),(1537,10920927384338228887560),(1538,227052506890265),(1539,4611978786491584528416),(1540,62870636653085369849487502),(1541,126035128835757662777286697),(1542,15790975927630359339028),(1543,10920927384338228887577),(1544,9371909852130196578344),(1545,123709822853153),(1546,7674552683927042113669),(1547,8560320675683117465733),(1548,9297807599670038765609),(1549,136904768299161),(1550,752170965148639282),(1551,4686035996358532931609),(1552,1400676115739762729),(1553,572025878662783005),(1554,1121531562716111001),(1555,1148553160010948758),(1556,999917328669024391),(1557,1585320401457348685),(1558,7084252354570109820981),(1559,26297162157932335048474646),(1560,1121531562716209305),(1561,391847256468660244),(1562,31132238211055851418157078),(1563,8458527442281703817503829112725540),(1564,14430011540),(1565,1441240395807178812),(1566,1720444884831887425),(1567,123709958095055),(1568,1261055728781828104),(1569,130857454641328),(1570,1585388571379613728),(1571,571992889354297352),(1572,1337586683192967176),(1573,10920940892388331929625),(1574,1540300898461999129),(1575,123709488013469),(1576,58337681387915715420618897),(1577,1261025489527685137),(1578,1139547607875887272),(1579,136905708314808),(1580,77076142290422957662797969),(1581,1139511872942645421),(1582,9408708773487171616928),(1583,2251609932265689667761881548546063),(1584,1616862093402554430),(1585,37782510923156367232958493),(1586,16711999672),(1587,10939588632),(1588,1585320401457225760),(1589,9076811512392852299974),(1590,1108009218089869510),(1591,139103322013844),(1592,869298643609600157),(1593,869295895300382880),(1594,8412562077158187901096),(1595,68009198625294443101831325),(1596,314470321470415540720478142508),(1597,13208337187767704928294),(1598,628944875140655633598753669294),(1599,6789217068524942598277),(1600,140202833838287),(1601,1909596066832498726),(1602,2576138397908276708165766120521750),(1603,123709488226464),(1604,139104999710877),(1605,123709957988512),(1606,1013430327111319709),(1607,391848905736101908),(1608,47522051017481406482645613344060481540),(1609,9076870067985173766183),(1610,6789122479188201316487),(1611,828750302635278469),(1612,136904701681848),(1613,9408979025199747293346),(1614,139105000005820),(1615,619044376919515665840421159092),(1616,115461875736729),(1617,9408911461310067622054),(1618,140204511650014),(1619,1022418282630906004),(1620,118210654806169),(1621,1067447680156934276),(1622,9408843898519966613556),(1623,1603336999258103813),(1624,127558852305022),(1625,16711983319),(1626,9298023808193663434908),(1627,1148555360443285615),(1628,13208364209916567396390),(1629,1148541614467727510),(1630,126457864577158),(1631,14362534021),(1632,1121522765482082451),(1633,8301827554674377588872),(1634,66497856797758229383905413),(1635,1612345298226176038),(1636,9408947493955041632418),(1637,1139516821281816738),(1638,1044941228771451043),(1639,115458654150789),(1640,1112490273768939653),(1641,1720444885033214017),(1642,9408947485158747242658),(1643,31435023095294520595759112),(1644,1130533264211607716),(1645,837766849014022289),(1646,1139548159980830930),(1647,16712007895),(1648,136904768676024),(1649,170430141308966),(1650,950367834143244420),(1651,170428463489049),(1652,9408708773486836179104),(1653,1607818055877165076),(1654,11843278096073809510436),(1655,38387453479834795660148768),(1656,423374102456385561),(1657,7047444454062500708488),(1658,846777897163571333),(1659,1148557009710866622),(1660,1787965337627713540),(1661,3800484190579449045033),(1662,10330361346456203501573),(1663,15302303891),(1664,1585320401323122720),(1665,1540287703248216083),(1666,77078245480477032680317118),(1667,3800484180132679155720),(1668,1108007568553853078),(1669,108313439338637),(1670,767549120781034768296862334980),(1671,170428463259667),(1672,1148557008100319422),(1673,9408979024651467980990),(1674,589329584920166268652518318088),(1675,1139516820946182196),(1676,13208337187768711561257),(1677,210015244632161),(1678,1148545463832068262),(1679,106113812078644),(1680,12987070831177568362525),(1681,120960373399709),(1682,114861087508177387602190381),(1683,1148557009845076156),(1684,120960373399685),(1685,14942159953224739758086),(1686,257522057164172478927826354196),(1687,170432557203494),(1688,15385147558008279416877),(1689,53199119357155448965939336),(1690,1261030437799796743),(1691,140203236507838),(1692,139104798671068),(1693,68010194790009567702106260),(1694,14130629332913497522198),(1695,208924121587772),(1696,1585320401323032655),(1697,68916889231285583149793437),(1698,208915598762076),(1699,1711436584052031547),(1700,1720444884831576111),(1701,1612349146651205719),(1702,71335183677961894102401192),(1703,4685936888025981329416),(1704,864776896872185889),(1705,1396172513696170031),(1706,32038895664264827462058000),(1707,38387896201692564689485856),(1708,9408947485158948569250),(1709,1148544913002610895),(1710,153938137784345),(1711,1139516821281841314),(1712,12654934865555545899046),(1713,170427591024662),(1714,106115355779234),(1715,1396143375564267558),(1716,123709756727456),(1717,940931148534558564588571697184),(1718,238048629981209),(1719,1711436584052072507),(1720,257520847131386074894451220488),(1721,1585320401457348633),(1722,13208337187768912715823),(1723,314468205850118609733897420808),(1724,1148545463832150192),(1725,13134568226422474448964),(1726,8301904132363334844569),(1727,8032705751221024315005588545470493),(1728,13134550210374026240036),(1729,1391668916484743209),(1730,13208337187768912502791),(1731,120960709066900),(1732,16846364904),(1733,1139532215585407016),(1734,9335174023513095176360),(1735,11806488233050628382752),(1736,19647332235236435579551764),(1737,108312969494662),(1738,1441220604597854240),(1739,1035907085978312785),(1740,10920940922624901677064),(1741,421967749342159459622477478531062644752388),(1742,10920940888539839766533),(1743,170982581968993),(1744,123708212748436),(1745,175926222913568),(1746,122113314174702018139258909),(1747,139103590645929),(1748,9297974246605583335548),(1749,153933775577108),(1750,115465402853036562720612384),(1751,1585320401457242144),(1752,990910128676315293),(1753,139102986469564),(1754,10330568516987066195975),(1755,14647106653327127003140),(1756,170427658059801),(1757,123314344747337198137344066),(1758,9298167939327006572692),(1759,139104060186781),(1760,130306893521044),(1761,125358419640452),(1762,269902968788186869195566759980),(1763,33551602663459632861003820),(1764,1148541614467260561),(1765,1589788262325731336),(1766,14905446628855839596585),(1767,981902380337037398),(1768,9335083931727190958242),(1769,9408978994413287415970),(1770,257511175503540295367743766536),(1771,1130504673687797908),(1772,1144037465621504206),(1773,9335178503470605254818),(1774,9076798001593969737874),(1775,38388006895683750760775712),(1776,4686035998005988163613),(1777,123709890871459),(1778,1026940575902449812),(1779,140204444541150),(1780,2941239),(1781,122408425186410819356295234),(1782,119688342092277903713206338),(1783,136903627645109),(1784,29319919473846178935898120),(1785,1765480330611507246),(1786,99515802632220),(1787,869298094524858513),(1788,1652879341253935148),(1789,56826646987983072070380302455355416580),(1790,9335174033409303806120),(1791,896315842521899142),(1792,4686036001307006148633),(1793,115461875736723),(1794,257522660409570153030435995656),(1795,77077323003655157993062534),(1796,1540282755445891091),(1797,1720444885033402462),(1798,1540287703248683030),(1799,66498484090639526938181777),(1800,1148555360443285679),(1801,17114833101),(1802,2150175605558518084890695901233196),(1803,3800322035702082773000),(1804,6789217068525882196125),(1805,140202431144134),(1806,77078319204407881946759340),(1807,1062972121566273712),(1808,1121518367436062918),(1809,131407076188294),(1810,1585320401456799761),(1811,170432825565209),(1812,139105000005852),(1813,981897982155882520),(1814,1148544911525945506),(1815,77078245480483081000902790),(1816,1441221704109490201),(1817,126457663250599),(1818,756683908745666600),(1819,15089828501747556081668),(1820,4611978786491584479254),(1821,29319919527919614859411478),(1822,1724948484660625468),(1823,38388006895683748747452445),(1824,9408960997608574828742),(1825,37782510954696409440813088),(1826,6789122481387425898629),(1827,2398355985747843219478),(1828,31133418946813199999303702),(1829,9076834030390988685446),(1830,3800484190578643615766),(1831,16711983288),(1832,1148538315932745878),(1833,7932928713543084351635),(1834,828750302635262087),(1835,37178048044889095121666070),(1836,309514329740872988338164072470),(1837,68915560935102388437721220),(1838,68915560935102388437680260),(1839,139103321989273),(1840,1044961022799421613),(1841,123709152592029),(1842,135254360244374),(1843,815243901531111464),(1844,77078356160925530475372706),(1845,1148555359436939483),(1846,1540287703718486038),(1847,140204444524728),(1848,140204712624285),(1849,140204712665245),(1850,8301904129062719357064),(1851,1612345298226176041),(1852,6198813155830516449320),(1853,272378244514564324466885181462),(1854,1139536065151598780),(1855,1139531664957227170),(1856,9076811512392852299911),(1857,1148557009912316094),(1858,869299194305118383),(1859,139104060448956),(1860,29319919527921814218211350),(1861,4612122917624860639254),(1862,114859759342597481028755488),(1863,3969679664935341329451999059053977205614166060),(1864,123709823385745),(1865,175926223011865),(1866,9224480049372071608498),(1867,169328817643540),(1868,3210003713942310035476),(1869,9076811514592211124359),(1870,38388006873149807557582873),(1871,1013431976714576025),(1872,4686035998004109066262),(1873,12986944727638283100185),(1874,7268863942938726662278),(1875,170430141308981),(1876,10330568523584135995417),(1877,10330613566177009647636),(1878,139100570427549),(1879,1860038328989499417),(1880,631425893818114609917518667938),(1881,3210003713942310068249),(1882,38386863152508585948725270),(1883,136903627645081),(1884,238052790673433),(1885,1540298698364862486),(1886,193520556818449),(1887,136905708019881),(1888,9408974489714014150812),(1889,140202632265903),(1890,1013431976714281105),(1891,37783433305411992103944221),(1892,175928370536496),(1893,1139533865859792992),(1894,463924093771915289),(1895,123708817047700),(1896,7895895594564756512854),(1897,1148548761964372158),(1898,140202833731774),(1899,1071986467646464175),(1900,136904768495785),(1901,1139538264443068585),(1902,1040449725517054102),(1903,1441187619047645213),(1904,968373436022988947),(1905,1139540462862344349),(1906,136904097587335),(1907,69824827408437),(1908,11806208975237504303121),(1909,1116979029519540358),(1910,562985691106295840),(1911,1139548160517439645),(1912,1139548160517480621),(1913,1148541614803312848),(1914,15385134050510213890067),(1915,7895967656007152246870),(1916,16711614569),(1917,139652338819167),(1918,572025878663102481),(1919,176475978768422),(1920,123709823754400),(1921,8597128597636841382036),(1922,68916298876926230265217193),(1923,14765301893),(1924,9372067478121718251573),(1925,9335165015764084760708),(1926,1139547610292166804),(1927,139104127328388),(1928,14765162643),(1929,574473396352883877372050555040),(1930,1013428127551135879),(1931,720660063086346249),(1932,13135149190774271000612),(1933,8301827550826086908040),(1934,140201759989950),(1935,8412679160296561352741),(1936,1013431975909269657),(1937,1139548156356477085),(1938,16711614633),(1939,16711868585),(1940,9187446928192774242456),(1941,1121514517601616024),(1942,9335065917328211591321),(1943,140204712763580),(1944,1139534415212748953),(1945,29319661214925547374821384),(1946,950360688592978068),(1947,262463237744553761983627837444),(1948,136905707946153),(1949,292756518317850649),(1950,1134986279256858705),(1951,864792845361676313),(1952,140204712976574),(1953,136903627546777),(1954,136905707921561),(1955,1585335794821341216),(1956,14905541226988472623148),(1957,544759510679549845812714553484),(1958,66498963705999737574629509),(1959,136905774579814),(1960,1008926177124515936),(1961,125908712800453),(1962,1585320400316006429),(1963,7121298999746992775313),(1964,11363649242107862130708),(1965,1387164214124421140),(1966,93094113860532469279948820),(1967,9371981886633818791961),(1968,1013430876397641881),(1969,119687567288493311217205314),(1970,170978420686877),(1971,292766964483596310),(1972,1396163717401845785),(1973,628948802710444098224143712309),(1974,140203236565158),(1975,89464348029142593159110664),(1976,846777897163571353),(1977,13208422760010325221414),(1978,1396172513494868009),(1979,37781330218939061262123040),(1980,1261021641035620360),(1981,1121522765952377038),(1982,1139536065151516876),(1983,1148555360645005502),(1984,3837386685925317484566),(1985,20771337592410081520240230993746149422),(1986,1396185707030372393),(1987,968375085223272584),(1988,628948801788093377140902076469),(1990,1013431975908999325),(1991,1860056471401119782),(1992,139103322169540),(1993,139103322169477),(1994,1139540463197847709),(1995,15089914069593136472110),(1997,2535563670948496279326200072478766),(2000,3468379737510031597576),(2001,4685864846377076596744),(2002,1860047126156582953),(2003,1540401503373287489),(2005,572025878662881333),(2006,828746454143139973),(2007,455616342612931225477283119236),(2008,11806353092076256960529),(2009,1585388571379499040),(2010,10330415394599735599109),(2011,14020088513049668362285),(2012,30527775260712291088408584),(2013,1720444884832075841),(2015,423386195876323335),(2016,140203236565190),(2017,7121289988698641997972),(2018,1139536614571647133),(2019,11363433064927097757716),(2020,140204511649982),(2021,11806208965891655467037),(2022,1139548710005153988),(2023,129757876101316),(2024,7121298997548305088669),(2025,68010231742057156204273716),(2026,1819512527936544812),(2027,1135026966690889852),(2028,1035947774888738918),(2029,9408708777335999340706),(2030,981897982156111924),(2031,981897982156013608),(2032,139104932896993),(2033,9408979010356273127603),(2034,59243416400319521383055493),(2036,14905446628856040955950),(2037,6198808639032118452264),(2038,13134550211474074664996),(2039,66497856775238581576958099),(2040,102266461036706),(2041,1013430876330533017),(2042,9408965512753544028359),(2043,6641530511650326749316),(2044,3468379734763265794056),(2045,11363649248705133297709),(2046,1013431976714690720),(2047,1035951066040311847),(2048,9076843046387410395302),(2049,1117016417478754461),(2050,1117016417277452433),(2051,1139547610292166844),(2052,436899747228958745),(2053,1116984526607818884),(2054,136349105725449),(2055,5172640916716389715016800422756508),(2056,65894242622850078675615876),(2057,9297920205609078169724),(2058,1121522213444722836),(2059,228702579736598),(2060,1148554809747873961),(2061,9298280535363259711612),(2062,12101532525202183069701),(2063,9408979025201693687970),(2064,1148557008704381135),(2065,1148554259522642124),(2066,1261043631469543441),(2068,126455716831366),(2069,1121531562514907305),(2070,7121271971552091701391),(2071,16711491737),(2072,68010231796101449700802584),(2073,1261055728781828116),(2074,154487222706229),(2075,58337459990954185596313753),(2077,1000352270494106844473351020576),(2078,1139547060267884750),(2079,1117024113858846924),(2081,125908243038405),(2082,486445391383273513),(2083,76472675527315822027751584),(2084,136904834859108),(2085,1139547607807819828),(2086,3210026231941050900497),(2087,136905708019893),(2088,16980385952),(2090,423386198090915860),(2091,37056449636267300702109818100082901128),(2092,1391626030229389320),(2093,3210026236889658556445),(2094,12986944728738600058897),(2095,1400676115739484201),(2098,463926291117547561),(2099,4685936921013544984617),(2100,76473781926588441193521193),(2101,1062977069368598703),(2102,314465182133603519358027694100),(2103,4685896368825353682976),(2104,8264843959344669401113),(2105,63473212966837899587181743815665393708),(2106,1540401503775940673),(2108,1013430876397346969),(2109,7084410015749225414812),(2110,2150098845719558013830939430526982),(2111,572004985794142216),(2113,122608030015634),(2114,10920940892388331929607),(2115,9150274191577006022788),(2116,139104932864184),(2117,29318849481636657039179805),(2118,1139531663682060445),(2119,1044949476652220591),(2120,1121497474365440052),(2123,210562315698229),(2124,136349642924065),(2125,1139531664151920802),(2126,10330469431197724491796),(2127,74960189938588396257722502),(2128,702645111263600673),(2129,1035911479930707992),(2130,1148557008704413871),(2131,5903647236803349586053),(2132,56630687637529),(2134,139103456428220),(2135,572010483352510493),(2136,38386863053417298377572372),(2137,3468379734762661847065),(2138,1026919682362122292),(2140,139104865722574),(2141,860289795288826018),(2142,11807060257823269552153),(2144,1387164214594281513),(2145,136904701386921),(2146,1040471),(2147,125358352932996),(2148,1387141674538803220),(2149,2150158270771006118245676664365097),(2150,8486204919017993150497),(2151,96725429056282854917668884),(2152,124825391359385098214801449),(2153,1121498022309003316),(2154,2213847997219260776468),(2155,9408848398821059182736),(2156,631421359682109179315149471888),(2157,1261055726365909000),(2158,869299194304995481),(2159,232759023736076105435578548244),(2160,463922444504670261),(2161,864774697848930337),(2163,15089733919008555704326),(2164,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27042cb8f071e11 0x3dd45f64f099f12 0x2cdc3ef8407142e 0x260478489e90786) (w 0x8944a986571ed6 0xce47bb465793ce 0x40bc4f34bed880e 0x3b458c4f098cae)) (q (w 0xce437382250fb2 0x2c627b5ca950266 0x337c58cc9b30266 0x2a9c58c4f898672) (w 0xce41128f89051a 0x14243f04b1991d2 0x2be40ac4f898b66 0x18e257cc06d04be))) (q (q (w 0x2a2436d886305ce 0x354c2028c2f0fe2 0x337a31cc13304ba 0x1d02146caa7051a) (w 0x101c57b83b31b12 0x78414689b30cce 0x93a146c5a511d2 0x1c7c16a8a2d1e9a)) (q (w 0xfac6df86e30e42 0x169414689811912 0x3c2432b834913ce 0x3b42308d2c851b) (w 0x27343ec85370c06 0x1b9c112864b0cca 0x6cc2264a2d8672 0x3dac51681d50fb2)))) (q (q (q (w 0x3ce43738ed90516 0xe2447490c313ae 0x26040f08bec8367 0x89414689e90366) (w 0x3c24474865713ce 0x75c07b8b188367 0x3c240d9890711d2 0x6ce4f3835f0cae)) (q (w 0x248a145c6631db5 0x17ec2ff858b0b2a 0x159c27d8f52851b 0x1c0c2958bc10aae) (w 0x13f4280855286bf 0x248e03e8d988caf 0x207c5c9806d17c1 0x1b40248158945b))) (q (q (w 0x1f45dc8c029513 0x168c2c980089633 0x1c0c2418c6a9773 0x2f863018d2c9783) (w 0x6da5f6c5951e01 0x642071c0dd01c6 0x380a0c8c1bf0ad6 0xef43344c2f8a5e)) (q (w 0x36266958da498d7 0x1f5c09880690629 0xb8c3e8877d0ee6 0x6fa034c433085e) (w 0x35921fbc1b907ee 0x417c1ba4c7598ea 0x119a6ccc33904b2 0x8b45f044678972))))) (q (q (q (q (w 0x223c79483928973 0xdec19782948727 0x380e2c9853897c3 0x180c5a0825915c9) (w 0x360c42a4ae58c9e 0x11b47f24edb8672 0x36860878da09e13 0x3ce629781090a71)) (q (w 0xce40f580f716e9 0x2cbc277874c9e9b 0x3cc0248a490efe 0x391c2c287fb003e) (w 0x2ff42178f7716ea 0x3d343898339160e 0x27a27a6c3c90812 0x3dae57489c12112))) (q (q (w 0x35844318c7b0a95 0x254412c86511906 0x152e23b813f0b8e 0x1bec4ea902f0836) (w 0x25fc75b870b1362 0x254467d89b098f7 0x3c9455389cb13aa 0x10248448e4f1736)) (q (w 0x3392641c5df1ed6 0x39540bb85390056 0x33960ff85991b42 0x1ba430c8f051941) (w 0x25a480a870b0dce 0x2a868448c831542 0x2a84641866b12d1 0x42247b58c7b2112)))) (q (q (q (w 0x7947744aa18bbe 0x1a2c33186d298f7 0x35860a185569907 0x3ba625184ad0b51) (w 0x3f726efc5b51bbd 0x3c162b384f50996 0x14e2558cab10bd9 0x3dae2bb85831516)) (q (w 0x3b3a7c5cb3d0e15 0x38f45974ecf88d2 0x3e668698e3d968a 0x25b260dc6651835) (w 0x25ac4ad8cd31646 0x96433082a319be 0x21744b08c1b1276 0x3e7627985529647))) (q (q (w 0x173c17e85f702c6 0x3ea603d8d769f3f 0x19840748b2312a9 0x2c8c31e89689647) (w 0x16740524b239836 0x308467140a5894e 0x3ef62458e409837 0x1b4428183030181)) (q (w 0x147c13b80851e36 0xc1838311115e 0x3186630892e8607 0x180401cc1670071) (w 0x92426984d709b6 0x9265c18b790d92 0x147c45781e51f51 0x135c0b586009e37)))))) (q (q (q (q (q (w 0x3c6c5c186c90492 0x193c1c6872b0606 0x29a42048c610d32 0x25ac38980e912aa) (w 0x257c5cd89610546 0xd2124c70f1646 0x25a438386e70b2e 0x11c4ad42498492)) (q (w 0x18040b580388607 0x2edc26984db099a 0x122a01cc7410e7a 0x18040b185570cb6) (w 0x1bb412487050006 0x3e7c4f18fdd0072 0x2c8c550838d0606 0x278c7ee851912d2))) (q (q (w 0x2a841c683031f3e 0x258201cc9691646 0x1ec238848312f2 0x58c45785530622) (w 0x5ae64385cf0412 0xe64b485970071 0x29a4591816b12bd 0x174c645416ba1a6)) (q (w 0xe4566896b0607 0x13360b5895b21a6 0x5bc2ff85030361 0x6c625680851752) (w 0x6c445783110999 0x5ac65f90d314d2 0x2e6c73b89608363 0xc4421587fb15ba)))) (q (q (q (w 0x8240ff88af168a 0x5ac4ad81b103aa 0x2c8c2038a6912be 0x25820b5d0d30072) (w 0x1f045cd827f04b2 0xc4403d842b0ffe 0x8240ff88af168a 0x101c534864b03aa)) (q (w 0x6c686980390492 0x79432d8e0512c1 0x101c325831100f6 0x42c0528fd2899b) (w 0x39dc4ad44db800a 0x2e6c56e8dc912c2 0x2c8c4af842b0ff6 0x76c01c8b45080e))) (q (q (w 0x13647ee470591e2 0x9dc28f85cd01a2 0x2c244b58705060e 0x136c4788b4503b6) (w 0x6c426688af010a 0x29a4869840702d6 0x5ae2bb80390492 0x147c0bb802d01a1)) (q (w 0xc444578209010a 0xb6183902f1276 0x2d145748bfd12d5 0x15dc01c81d503fe) (w 0x2d1458441b182d6 0x144c45784db03ca 0x15dc01c85ff04ee 0x39145a244d9881e))))) (q (q (q (q (w 0x201463d842d115e 0x13642d5874f114a 0x24ec01c8713081e 0x2ba44b54039a05e) (w 0xb40d8803909b3 0x2a9c65f402d82d6 0x177c0168ad3192e 0x268c75a402d82d6)) (q (w 0x3e2c4ad8409027e 0xd437385230a56 0x16ac124865b005a 0x5ae26688ae8073) (w 0xe474f827712aa 0x40bc49d8249005a 0x3f74391875a8073 0x32042fb85190d7e))) (q (q (w 0x2b4c104816a8363 0x17347ee85190c02 0x25ac37c8c810362 0xb4817893b0072) (w 0x25e2016c5df0492 0x196c4b089a300f6 0x40bc49d8b2312be 0xe645783110546)) (q (w 0x24ec3008ad30412 0x25ac2ef902f0a32 0x174c7ee859512b6 0x5ae4b585cd0ba2) (w 0x6c612c8c2112d9 0x25840d8902f1275 0x25a47cc870b0df6 0x2c8c4af85970b32)))) (q (q (q (w 0x9262bb816b0b56 0x173c266c5951fb9 0x926124895b0ace 0x2b3226dc2091d21) (w 0x6c44b046fb8622 0x256c37d8b3d18ca 0xbf428c8fdd0b96 0x5ac591895f0c02)) (q (w 0x136c457902f1276 0x2a1c63d46fb8492 0x106c37d8ad3165e 0x24ec0b585ab0bbe) (w 0x92426d88af205e 0x290454f853e82d7 0xb4591905102ce 0x5ac4b48aa10492))) (q (q (w 0x5ae0a18876805b 0x256c57481b112d5 0x257c6328961154e 0x6c6817893b1646) (w 0x24ec01682770071 0xe60d890d3205e 0x25ac566804712d1 0x434c1888b230072)) (q (w 0xb413b88af0362 0x2e8201cd02f1276 0x11c43de8553142e 0x96403d897904fe) (w 0x2e6c66f89610c96 0xc44203803912b6 0x24ec45781b121a6 0x2c8c4af902f04ee))))))) (q (q (q (q (q (q (w 0x5140b5402d805a 0x5ae51c85ea8073 0x16443db85d71fb9 0x3cbc54187410d72) (w 0x1c743d38bb120f6 0xe3a0d8c96919be 0x6c479542498cce 0x6c64b4890f1936)) (q (w 0x17547ee85a119b9 0x32cc0d88e8319ee 0x25a438e86f90a56 0x3abc42189148363) (w 0xa8c333818e8bd7 0x63e0d8895b12d2 0x403c64e41b18816 0x27fc67b86950cc2))) (q (q (w 0x1be448781b10b4a 0x63e0c789690e3a 0x32b20d8c301056d 0x3e943cb440b9886) (w 0x1a561c481551276 0x318235cc84b10b1 0x219c3fa82591a5e 0x43144ad46fb925e)) (q (w 0x23442a189548e0b 0x24561398a690712 0x3c940238dfd18ad 0x18f4023496d92d2) (w 0x24544b0497992d2 0x25a44b689790cbe 0x256a32fc18f12d6 0x3f7248ac65f1e4e)))) (q (q (q (w 0xc08f496d8a2e 0x33042458de512f3 0x14ac37e85571556 0x192c2388d189507) (w 0x25844af860319be 0x4845fd879715ba 0x2e6c31e887d1506 0x24ec47881ed0296)) (q (w 0x25a432f895b122a 0x14ac6228034959b 0x370a569c65f12b6 0x16ac5698b099fee) (w 0x1e844278acd0aa2 0x21f4541812117f6 0x7b42958b9b0c7a 0x256c37e89690296))) (q (q (w 0x23c448a893b0cbe 0xd420381649507 0x25540f881210072 0x14ac47886fd042a) (w 0x256c54188d10b7a 0x5960c7896b0cbe 0x176c253863d08dd 0x24540c789690bbe)) (q (w 0x2aac4ff8537006a 0x25a42958165121a 0x59632f895b0dfa 0x14dc01a8a9f1b7d) (w 0xe720c7c52b0b4a 0x18f210ac7f510c2 0x3cfa1cec969122a 0x256c37e870b122a))))) (q (q (q (q (w 0x234231ec4270cbe 0x256c0b2863d0f4e 0x255231ec9690cbe 0x5941ce863d031e) (w 0x5964b4865f12b6 0x256a1cec5131259 0x9cc02390890726 0x25a40b2895d005a)) (q (w 0x34e45f143938c12 0x24ec32fc5970c7b 0x25744b486090726 0x3f844b4439382ca) (w 0xe4c4af816512ba 0x388465e85fe82cb 0xe4e37e85cf1d02 0x17ea48ac59d1fb9))) (q (q (w 0x24b664383191fa6 0xe724ffc02d1e51 0x2a0e2fd86010b96 0x2344566c1d717fd) (w 0x172c48a4ad3805a 0x814643892d1506 0x2a0c64384cc922b 0x38844d685fe899b)) (q (w 0x234426685cb0a62 0x17443bd44cd805a 0x106c1ba896b0dba 0x2e6c4b08bcb04b2) (w 0x285c26684390256 0x1e7440a879715ba 0x1f448a88f115a6 0xb446883891276)))) (q (q (q (w 0x18ec72044cd93fe 0x17fa3bdc6ed1546 0x192c26649158872 0x26b61518ae9125b) (w 0x1bf4553892d0e0d 0x2344333818a925b 0x24b44ad8961005a 0x24b44ad818b1db2)) (q (w 0x62e4b0802d11a2 0x1b4c36882d90361 0x108470841b1873e 0x2a0e360844c93ff) (w 0x2b4e37c890f03fa 0x244449d8ecd12c1 0x2344591c9670cce 0x259c37c870915a6))) (q (q (w 0x25741028a8295a7 0x1be4384890f15a6 0x1b042254a8392ce 0x1be4384820515a7) (w 0x2a0c638842112ce 0x2c8c3844b45921e 0x2d144ae89670df2 0x23440fe8ad29647)) (q (w 0x259c37c87091646 0x243c5418c710842 0x179659985e48e13 0x19a2384c70912b5) (w 0xf7c4b04a83867e 0xe2449d895b2152 0x259c384838b11a2 0x12a465b892e8e13)))))) (q (q (q (q (q (w 0x102a254ca1715ba 0x1a946f38e2d0cb6 0x8c3b9440b921e 0x18d43e880ff08f6) (w 0x1b741a082bb1aaa 0x20541ba892304fe 0x105c50b8add0f86 0x2f543cb879d0822)) (q (w 0x96403e8bfb0ca2 0x109c4b189570256 0x25740f1840b12c2 0x3fe4b38709135a) (w 0x3fc49d8389154d 0x40da07fc9670e12 0x1c3c360870999d2 0x3fc4688b3d03fa))) (q (q (w 0x259c37c8427121e 0x1c260fe870881ff 0x38ba487caa712cd 0x32b470d8723030a) (w 0x59439586191b7a 0x2b4e66f852b0df2 0xcfc35183d11bf1 0x12a41ba81810e22)) (q (w 0x1a541778a1715ba 0x257c5ea87970c06 0x1984076807d17f6 0x337c569812b0c96) (w 0x5942c1874712c6 0x234407f88f103da 0x1be44d6895d0716 0x25841c4893b04b2)))) (q (q (q (w 0x3fe4b3890f0816 0x2ba41c4838b074d 0x256c4b383df12c2 0x38044b040ff81fe) (w 0xe2449d81651736 0x3fc4b5838b11a2 0x85444f418192ce 0x256a10ac74d114a)) (q (w 0x259c0b28631154e 0xe9e07f896b0302 0xc2c4f787c904d5 0x21944288b4d149a) (w 0x16d473b864714da 0x257c3018aa712b6 0xe9c34d870f0cc2 0x5944b1895704b2))) (q (q (w 0x3fc4b5818112ce 0x9ae0c089672122 0xe9e07684611871 0x6044b38ef904d5) (w 0x9ac792893a84d7 0x25aa0c0c9670302 0x1332135c0ff0c2e 0x21748618c65216a)) (q (w 0x259c0c0895d0316 0x256c2e3826a8303 0x3fe07f896b0302 0x60618f8ccb1ba1) (w 0x3842aa856d0ded 0x39437b40e181ba 0x14e429d856906be 0x1814381852b01c2))))) (q (q (q (q (w 0x396381849a81c3 0x62e7a9868b1f9d 0x155a070c00501c1 0x21dc08f84870072) (w 0x32b4523426b8e06 0x386c0c2848a86bf 0x1cc0368b9287a3 0x3f045ac8b6a8817)) (q (w 0x12a6381848e8937 0x283a266c5bd1579 0x162c4ae456d9456 0x15b21cec95d073a) (w 0x1c1a30bc4f709e6 0x259c37c875b0d7e 0x21fa2b4c5691e0a 0x3fc4aa839d0a0e))) (q (q (w 0x5942b4896b0e26 0x334c0b2456992ce 0x25b2323c8431492 0x29a234ac4cb0ad2) (w 0x3c7438583fd1f62 0x191c402896b0df2 0x3f7407f8955109e 0x259c265839d0ad2)) (q (w 0x141c0fc85ef11a2 0xe7407f89550aee 0x191c34a88ae8c8f 0x1a5637e848e8c8f) (w 0x259c782864712b6 0x132c2b48fdd09e6 0x1be40c4896a8c8f 0xff4686418982ca)))) (q (q (q (w 0x5645678f1d00da 0x2a3c099896b02aa 0x1e843fa85a90326 0x210c5248a11109e) (w 0x7dc28385770bde 0x13cc34a895b0c8e 0x3fc4aa8f051fba 0x132c1ce85df0ad2)) (q (w 0xe764b381650e56 0x1a522b4c9f11549 0x172c7bd464789e6 0x128c4ca46bf895a) (w 0x243e1998f568f93 0x25b635585d7123d 0x3562072c65501c9 0x121c76e49958e02))) (q (q (w 0x27bc6db881e935b 0x333a526c5b50d36 0x16ac58f4abd8226 0x2b4e2ab855508e2) (w 0x22bc55384b314d1 0x122c77484ff182a 0x2584395814508e2 0x14ac01a839d1736)) (q (w 0xb407f895502ca 0x259c61c846d12be 0x2e92259c0390226 0x25ac28184cd182a) (w 0x159c65685db0b52 0xe740f484b30aa2 0x1cac30c895d0aee 0x1bf4016803512aa)))))))) (q (q (q (q (q (q (q (w 0x14ac4b380ff02ca 0x2a9201cc0390226 0xccc068439d8b62 0x180c07344b3840e) (w 0x29a44af89ed04b2 0xa8c553864b0cc2 0xf2437e855708e2 0x3fc4aa81651516)) (q (w 0x43c089826b12c2 0x25ac1af8619020a 0x39e4b3852b0072 0x9ae5458dd90a71) (w 0x9ac0c98e3d02c9 0x25747b580e70e8e 0xb44aa8aab0b56 0x3fc0b286fd121a))) (q (q (w 0xe6295803912ce 0x1e5c20785bd17dd 0x484333893b17f6 0x7dc66f8165121a) (w 0xe4468892d12ba 0x41ca073c0ff12aa 0x213c4e385e90af2 0x1e743d08a490f86)) (q (w 0x9ae3898a230f2e 0x2aac29c85671bc9 0x2fec0ad812101da 0x24ec4af807d04d6) (w 0x2e6c333866112c2 0x1bf40b2852b12ae 0x25740fb8cdf0c96 0x255401c88d1125a)))) (q (q (q (w 0x39e07385ab01fe 0x1a5a135c7c908dd 0x37422d435f85b6 0x37634a8ee5121a) (w 0x25e2266c5bd1ae5 0x39c4b3492d8016 0x7d60fa8c5281cf 0x25e638e8eb10ebd)) (q (w 0x14ac01a80dd1565 0x2e4c565881e9447 0x30258fc1230252 0xa8c4b54b2385fe) (w 0x9243854b3381ce 0xe44b380ff1666 0xe6073896b0e02 0x292073c4091f61))) (q (q (w 0x2960ff80050216 0x2cce4a8838d11cd 0x13823b5c0f90ed5 0xb2c85d44e18b6a) (w 0x3dc47c42cb873e 0x202c2334b3d91b2 0x8c161860d0986 0x1836316878e8987)) (q (w 0x29323c7c1f11d8d 0x152423285251b0a 0x2184185861313de 0x227444f88530f02) (w 0x18c423b86030b6a 0x119480e46138c9a 0xc2c0248525149a 0x331c4f78d4b0a92))))) (q (q (q (q (w 0x16d423b86130c9a 0x204c3c0889d10a6 0x126301889f10c2 0x11965b584fb1a09) (w 0x100609181290801 0x2d5a309c3391b71 0x79445c46318a62 0x21867a986229017)) (q (w 0x227e08281130955 0x27be2c585951fbd 0x1cdc17184bd1549 0x3a346b78433085e) (w 0x263e106898e897b 0x293667e8db51725 0x38525a2c701184d 0x31a42f485ed0af2))) (q (q (w 0x2dae7a38aa496af 0x9861b9826106e9 0x1cc2245c48b0aad 0x10b61e3842d057e) (w 0xbbe4fd82ef1c15 0x2e862c5859511ad 0x3b125d2c5971d95 0x47460b4ba98b3e)) (q (w 0x14c62988e9a976f 0x185a5f1c5331ac1 0x46478446178bae 0x2eb63288bac97df) (w 0x15b20d8c2cb0361 0x13d4323456d8bae 0x2ffe3378dc68c8f 0x2ab260ac4d318f9)))) (q (q (q (w 0x11cc7c44aad822a 0x248e3288922982f 0x2ada25cc64f0971 0x114c09b4ab788a6) (w 0xd861b08744826f 0x20ea0e9c13303a5 0xf2463144538976 0x17ae2db85ea8977)) (q (w 0xac241dc6511f01 0x4bc57c42b19556 0x2660ec809895f3 0x39aa25ecd450979) (w 0xf1c21a4c218e46 0xa1c1798640886b 0x1412143c6ff0dd6 0xa9465a42f38a26))) (q (q (w 0x1c542af87328a0b 0x334c5438e30984f 0x311615d8610950f 0x156213dcd6704f5) (w 0x5144384559879e 0x336464e4c538286 0x360c59b4c618d12 0x1c042e8806098c7)) (q (w 0x102452c8fba98fb 0x41c7884c8b83d6 0x32b61bf8fd0820f 0x11ba65ac2031d21) (w 0x173c61f47e98fd2 0x332e2078d56996f 0x119e24c8467092d 0x3f5a667cf4502c9)))))) (q (q (q (q (q (w 0x3366265858b0a26 0x22241888e911189 0x14e44d8810f120a 0xbf47eb852d0b96) (w 0x25fc0a58b330bf6 0x2a841c289690716 0x231482689b099bb 0x8242f98905121a)) (q (w 0x146466e81ff02c6 0x25fc0a58b3319b2 0x2a841c289690716 0x337663289d499b3) (w 0xd24151824915d1 0x17fa124c4270296 0x2434553816319b2 0x1f9a674c8e70ba2))) (q (q (w 0x32cc4e54b0f961e 0x17fa697c22d1a0b 0x185c48a4d458c2e 0x162c31d8fd70ec2) (w 0x3b943838aa70b2a 0x9244bf8a230d2a 0x9262e886fd126a 0x1c941b48bb107f1)) (q (w 0x1d6c3b087d90dde 0x3b94627863b1bfe 0x1bf449a852b0d2a 0xa8c0b28def0ba2) (w 0x2542124cce90492 0xce45ba49159e4a 0x352e793895099d3 0x15c43f98b4d1899)))) (q (q (q (w 0xa8c41789e913aa 0xe0c4b4838912fe 0x24545998d4b1362 0x3fe2417c9510cce) (w 0x222248ac40700fa 0x241648282091832 0x3dba599cb9b13a9 0x33ec5994c198ca6)) (q (w 0x2cca6a5c409105e 0x152c4ea4d61a152 0x9cc6a589cb10ba 0xe144b48409105e) (w 0x21762cc85fa8a97 0x20bc2a58d6111cd 0x239c8548cdc8a97 0x152e417854b1542))) (q (q (w 0x3f5a66ec07d20fd 0x18042e985cd0b2a 0x24126a5ccd90bfe 0xe2c4bf8d4b03fe) (w 0x1be4667882f0e16 0x25fa482c2491362 0x27a44d8838b0a96 0x1802482caa1120a)) (q (w 0x2aaa6a5cab302ce 0x3f5c5e0839302c6 0x33646a5858b0b2a 0x241437e8aa10a56) (w 0xe4c09588e68727 0x321c35f8fd6920b 0x26c2550cb9b17da 0x2752550caa10a96))))) (q (q (q (q (w 0x26c41ef8cd9a152 0x2a84124c9e90492 0x2a861c988e7105e 0x3b434a85f10a71) (w 0x1e7c31a815108e2 0xddc3f887f310c6 0x27544e582590c06 0x337c3258b9b0cc2)) (q (w 0x152c4d8852b120a 0x1f455081d50812 0x9241c988e7105e 0x9261c988e7105e) (w 0x248a2a5c6991705 0xdd43f887c31a5e 0x37bc4b483390256 0xe4c47390a91362))) (q (q (w 0x20bc12c824912fe 0x202423342499666 0x119e45490128727 0x9d63fa880504e9) (w 0x1e5c3d0884f09c1 0x18d609f883a89c3 0x1832404c3111ba9 0x20be5088add13e2)) (q (w 0x24cc373823d1559 0x69c3338959184a 0x2794482c3810492 0xe8c28282b692b3) (w 0xd143bb8aa91776 0x19ac4f243a38a5e 0x31fa3bbc9590a0b 0x28ea4accabd0dea)))) (q (q (q (w 0x1fc41449698aee 0x50c41449f1810a 0x1bd472d4aa1828a 0x27544f28c99155a) (w 0x2cce1c289e4955b 0x2e0e296858b14ad 0x30964df824913c9 0x1a5a63fc2f50669)) (q (w 0x186e36786d10c36 0x28ac5d8853b18fe 0x174c35582770ec2 0x119c0bb4c7f8a26) (w 0x2ab2233c1150702 0x30bc2db8461142a 0x256455088291362 0x39540bb812100ce))) (q (q (w 0x2544612811502e2 0x27c2233cb3308ce 0x10bc46283b31552 0xe8a462cc251f62) (w 0xe8e79c8aa9035e 0x338429581af1e05 0x84c27689b1130e 0x23143fd83a313e2)) (q (w 0x24d4213840713ca 0x119c0ea8c250bbe 0x454599817312a2 0x119c0fe87768747) (w 0xe8c4bf4777822a 0x404c0b943a38eee 0xe8c08a83811152 0x159c6328f7a8703))))))) (q (q (q (q (q (q (w 0x3a940d78ee91b7a 0x261c654852b028a 0x58c61285df022a 0x39221d1c4670702) (w 0x16dc48281fb1e7a 0x2f3c1d189d51362 0x4840b1850513ca 0x75461281150702)) (q (w 0xa479a438188ce 0x31721d1c115157a 0x14cc65d446786fa 0xce425c45058286) (w 0x1dde6b2844c8a67 0x32ba462c07d13f1 0x43144b549058db6 0x42a44b0891112b3))) (q (q (w 0x3fc0a58273071e 0x27c62da8c1e9223 0xcfe1dc833f1c8d 0x285c5088bf706e5) (w 0x11ae235853e93f3 0x199c50ac2a312b1 0x2ab61958cda9543 0x24ec016891111a1)) (q (w 0xe44ad402d9542 0x140a3402d805a 0x7a42de8b429543 0x2f3e389840f1667) (w 0x2fde29580dd1b85 0x256a64cc6670545 0x32644b549119222 0x257407f895513e2)))) (q (q (q (w 0x59401c895b005a 0x32ec488893a9977 0x28544ad49118072 0x96460d4a158072) (w 0x256c07f89551837 0x12461e4cbb8072 0x257c65d8960987b 0x196e50a86610cb6)) (q (w 0x2d0c0ea81f1051d 0x1c4c2da84091ed6 0x3264386896b0dce 0x196c49d8a690cce) (w 0x234407f895502ca 0xe44ad80671222 0x29ca147c02d12ba 0x196e0f883c90b06))) (q (q (w 0x3fc4aa84ed101d 0xe44ad802d12ba 0x5bc5a68bc89277 0x39dc54588650a76) (w 0xa8c0fd866112be 0x125c2888461115e 0x268c328893b0932 0xb44ae83df12c2)) (q (w 0x29a4147803912b6 0x2564478891111a2 0x1c12432c03912b6 0x14bc29d47058072) (w 0x22bc042807f10ee 0x126424b851108c2 0x24ec4b089a30ca2 0x5a4382896b07be))))) (q (q (q (q (w 0x256c016895d10ca 0x2344534828f0072 0x30f44b047059222 0x255c4b1871318ca) (w 0x1c1407f895502ca 0xb44ae803912b6 0x13664af870509b2 0x1c4c2048f6b1665)) (q (w 0x39bc386896b0dce 0x257438284d90cc2 0x3fc4aa8165005a 0x2c5a26cc91111a2) (w 0x2cc2382c5b714b6 0x2c5c53888450dae 0x16d469048658b6e 0x1be4451896b1096))) (q (q (w 0x3fc4aa81650312 0xe44ad802d12ba 0x21de385818989b2 0x1cda457c40911e9) (w 0x1f1c50f827d0986 0x257c73b886710be 0x126424b87070cc2 0x25844d1865104b2)) (q (w 0x377c4b5893b07be 0x160c43b8a690312 0xa3c26c81f10792 0xe44ad891111a2) (w 0x25540b2802d12ba 0x1494538402d81fe 0x218c30640398b5a 0x2bec6bd40ff9062)))) (q (q (q (w 0x12483986811f6e 0x12632687130b6a 0x3a8a0b2c5831641 0x42c85341898b06) (w 0xf2425e85ee8217 0x2b3c23e428f8b06 0xb44b343df8a92 0xa3e0f8828e805b)) (q (w 0x9c216dc2db1955 0x13fc02e427180aa 0x33c26780aa80bb 0xf8416582ff19e6) (w 0xdf46fb40ab975e 0x81c0818ed10156 0x31440868111123a 0x2ae1be891d040e))) (q (q (w 0x126622388730895 0xcbc1f2818118e9 0x69c33589ae8987 0x69a267c91d1e5a) (w 0x217e54884d98416 0xf841978f131731 0x39d467f8ef690e7 0x21cc3318115034e)) (q (w 0x2ebc26c844b0602 0x133c1be891d10be 0x1c4c58941a7865e 0x1fd43e3827a8603) (w 0xf6439f427b84a6 0x119e233802c87b3 0x3a7a26cc5d31ff9 0x2ebc016485f8b9a)))))) (q (q (q (q (q (w 0x21de5818c8890e7 0x36a2468c3e50059 0x195473048f18212 0x4ec07e49118c0a) (w 0x2dd4723801f026a 0x101c19c801f9eee 0xe961d282b69277 0x2cda4aac2eb17fd)) (q (w 0x182a13ac78304ea 0x1654235460b8bae 0x25660a289ac92af 0x2a0a4adc98d0059) (w 0x242476d495d8682 0x205a484ca6b060e 0x2e3c18382bf0cfe 0x29ac12c90451db6))) (q (q (w 0x113233fc7130672 0x35521f2c3e50986 0x3c455d407780ee 0x3e141cd80768987) (w 0x3b6c13e866d057e 0x4114535843d20be 0x1de12c822d0c9e 0xce412c905f1b71)) (q (w 0x205e66f89428737 0x36e24afcd9f1c4d 0x1b5c5a1496194de 0x21724b1c5b51c76) (w 0x17544c4485d840a 0x3a9461c49678e02 0x68e0d183b092d7 0x1a5a19ec33d1de9)))) (q (q (q (w 0x159c30043b189ae 0xccc59d498d8bfe 0xf9c0c881b69347 0x28e15480a30323) (w 0x3d2a0dbcddb0059 0x15cc1d7853d0742 0x239a1d0c1bd0dda 0x3fa481d43af8702)) (q (w 0x9244df457395e2 0x1ae389806a942b 0x152252dc07d14f9 0x38245264a6f96f6) (w 0x1ac4241856c94e7 0x29f62078bd28adb 0x2a0e1168ac3186d 0x2a4654185771815))) (q (q (w 0x2bee2c18e570f1d 0x55436b878f07a5 0x213c3d08e3b159e 0x17a44218a111c12) (w 0x305c40f4b1383ee 0x2c5e078814f0816 0x190a598c5a51565 0x298c4464b338a02)) (q (w 0x1f456981211562 0x16f453a8ab494c7 0x116022802c94eb 0x42c2558c1e317f5) (w 0x40c43004ab583c2 0x2bcc5cc498d931a 0x2bce28387e095a7 0x190a59dcbb90069))))) (q (q (q (q (w 0xb2321c6a70906 0xb6434b4ad195a2 0xd14084836896f7 0xce41168d2c971f) (w 0xe1479a85389733 0x2f262958536975f 0x370a5e9c1332139 0x2ee42354b3b9676)) (q (w 0x200c6b5446b8012 0xf1c3cc879f143e 0xcfe1ff833e9773 0x11e60a084790a91) (w 0x17962bc87150bc9 0x302e1e181e91275 0x4fc61bc4071c8d 0x31960908e46987b))) (q (q (w 0x3141b9895d06ed 0x1ac63588ed298eb 0xa7c1848a770d09 0x13bc3e58a6110d6) (w 0x2cbc3a6855f098a 0xb04747429f8e62 0x2d7469f829e8583 0x1c4c13a8897114a)) (q (w 0x9d61e18339018a 0x31aa14fc96b0059 0x2d0a184c0c5079a 0x1a162de841b03ba) (w 0x1d3662c8fdb18a1 0x380a435c1211555 0x102413a496b8a5a 0x29de08788ee84eb)))) (q (q (q (w 0x1d0a13ac72b04e9 0x16442968e9506b2 0x7a453a4b438e3e 0x31462d288f894eb) (w 0x32c2635c0092021 0x209c438883d0d52 0x258a354c47108b6 0x3fac4a84cab8812)) (q (w 0x336e3d081529977 0x3cd2679c5d117ed 0x34a6694811d1e0e 0x23e2696ccbb1279) (w 0x1e5a697c9710792 0x2efc3cb4d3f93f2 0x1bbc3ec83689a97 0x32aa515c75b1456))) (q (q (w 0x1852655c13303ee 0x7845ea46158256 0x31d650b8c749ac3 0x31aa6b3c4711945) (w 0x15ec7444c6b801e 0x1c4c5b84d6b8b5a 0x20642f44d6f8812 0x30045da848c9033)) (q (w 0x1e7c0ab448d80e6 0x3e42464bb58fe6 0x3d640a68374891b 0x1efc3de8ac3142e) (w 0x1efe03e83391806 0x22926b9d0591eb1 0x1c46b94d7b9d72 0x1e7c6d5407181f2))))))))) (q (q (q (q (q (q (q (q (w 0x102a6c2c5590fce 0x35ca6cfc15901e2 0x3c41844d7380fa 0x4ac0f18d731632) (w 0x2b0c86043098672 0x1c45fd87990612 0x1c619c812b03c6 0x3a5a184c4071c71)) (q (w 0x562398c7310fc6 0x70c06d47e38816 0x8ac06f8ab70a4e 0x3143e6884717ce) (w 0xdd41298f691422 0x36e19c8133142e 0x37e07b90590ab1 0x70e07b83cf0e61))) (q (q (w 0x36a115c1d721a9 0x12fa06dc339179a 0x1d82129c7df142e 0x174437c875f0ef6) (w 0x1dee1c1802c8a4f 0x211e38984071709 0xe0e1c181091321 0x38e24c8c8051c61)) (q (w 0x10245ba4ab78812 0xa8c4a94b198672 0x11c2d2835a97cf 0x228c66982491ae7) (w 0x2e6c4a48c4d169a 0x22b45e18d709b53 0x2fdc7728aa09ae3 0x19840a5890b121a)))) (q (q (q (w 0xf344278b569543 0x105c20890d50f42 0x3b450d895102aa 0x379401681e31c26) (w 0x175c1bf89451fbe 0x14ac55385d10baa 0x16ac330894b127e 0x11842d185369b57)) (q (w 0x128426f84931fbe 0x1f3c19e85250eea 0x3dfc37687110e46 0x3da42ac83fd11de) (w 0x2ba41bf802d0672 0x2524588894b127e 0x218c18587dd1736 0x1fd43c18853102a))) (q (q (w 0x1a6441a882d1062 0x11dc4a88e7b0a92 0x192c6d58943008e 0x252433089470c06) (w 0xb219ec5ab1736 0x150440b43e387c6 0x205e2ea8fde8927 0x233c249812b0679)) (q (w 0x2e45c04dab9d6e 0x356435683051efe 0x94448783e718e2 0xce47b4837507fa) (w 0x2e619981330df2 0x2e4016837f0e99 0x1e840fa88ad0402 0x242c50488350fea))))) (q (q (q (q (w 0x4cc5cd894908ee 0x39ea05cc9451286 0x73418581d118be 0x1fbc42887ad0b6e) (w 0xf8422283fd13f2 0x254412e86030572 0x1ce45e889471ab2 0x192c33086c1067a)) (q (w 0x252c49f81a906fe 0x7b409986f91216 0x1eb65cd894908ee 0x7b43d68a310059) (w 0x11dc4a280b911de 0x250c0998b9b1292 0x2f0c0ea821a8173 0x25441e780df21aa))) (q (q (w 0x1c2c330833d111e 0xd2419c80f70e0e 0x2e44a181330df2 0x86c827802c8437) (w 0xdfc62e421b8df2 0x1c1c19e885c8f5b 0x4cc05c821b11de 0x1c2a05cc9430df2)) (q (w 0x1be421380b914fe 0x124c55088ce8173 0x2e605c8eb71b56 0xb210dc71b0f99) (w 0x85c312433d86fe 0x315c33086e51a9a 0x1f247bd44939736 0x11c4a18b9b1fbe)))) (q (q (q (w 0x28c60028a848fdf 0x21f43f78aab1612 0x63c553852b06fe 0x11c4a186fd1d6e) (w 0x1fbe30489510172 0x1b4c36584f71b15 0x19841ad86890302 0x242c4a887ef128e)) (q (w 0xdfc4af802c8fdf 0x2e44a9842714fe 0x250a3f7c7ef128a 0x254c3f78aa7218a) (w 0xd6c44747ef8172 0x1fbc542c37f0b2e 0x321c5f68fde9543 0x250c1028c8d1703))) (q (q (w 0x2d342ac8c4d11de 0x389c3f687f31586 0xb419c8aa112a2 0x25242138a7f06fe) (w 0x1fbc05c89531736 0x19c4d18bc286ff 0x30ca2acc1d71406 0xb46e183cf01da)) (q (w 0x1564467866b19a2 0x17fc2cc850311de 0x1c2c373851305fa 0x2e6c4a484770836) (w 0x4fc05c89530b8e 0x25447278aa71286 0x15663f7837f2112 0x180401a90c70a6d)))))) (q (q (q (q (q (w 0x1c2c373855913de 0x15663f7837f1c9e 0x8344678bc31405 0x4fc2ac81d50416) (w 0x2a9c4a184770b8e 0x2e44a98b9b1292 0x14da05cc37f0fde 0x15664f7837f9ea6)) (q (w 0xa365cd828d0d29 0xb234ac7f5167d 0x35ec68d466b8cd6 0x268e05c894e8fdf) (w 0x2a8637687231b79 0xcb2619c10f0c31 0xb2196c2010666 0x3e40ab4c5799ea))) (q (q (w 0x174c4f74c5f80e6 0x17ea668c5ff0c02 0x144c4f78fdf0b9a 0x111a67acbed19a2) (w 0x32f268dc44b1abe 0x27460480c700ae 0x309c25e40c780ba 0x302608c8e78897b)) (q (w 0x25b44bc8e13102d 0xd7a40bc7011216 0x1b4436780cb0cc2 0x31fc4a9435f955a) (w 0x32ec47781db17fa 0x18642bb89ef0b32 0x253c05c8539127a 0x3d32613c72b0a56)))) (q (q (q (w 0x268c49e4c7f83b6 0x23bc4a98c7f1977 0x2a5c4cf810f18fa 0x309e295894b184e) (w 0xb408d8d2d1b21 0x3b4395812b156e 0x2c6255bc4270836 0x2adc4678a970786)) (q (w 0x29dc4674ab781da 0x29de55b81e103b6 0x32ea55bcc4f0059 0x5145a24a7794ee) (w 0x267c1e18c8f1286 0x24f44a980ed152e 0x250a627ca771346 0x4743308cf320ea))) (q (q (w 0x252457482a3071e 0x253c50b8a111736 0x4ac0f081550f2e 0x3b44858c4f119e) (w 0x29dc4d1893d12a6 0x46e08d802c94ef 0x24f43958d2d0786 0x3b40958d90989f)) (q (w 0x29dc4a281e9080e 0x32ee4d18c4f127a 0x233c3fe89a1152d 0x7a46278cbb085e) (w 0x24f42038a77128a 0x3f7a4d0c0ed1346 0xdcc09089671556 0x250c29587010c32))))) (q (q (q (q (w 0x268e20389a111ee 0x15dc4c38fa71285 0x285c4d186d90e66 0x292450e89531422) (w 0x3a5c50f88cf005a 0x3d144a749a39586 0x1ccc2bb8a570dce 0x1fec50b88f70db2)) (q (w 0x101c21787fd143e 0x29dc613894294ef 0x1ff45618e97005a 0x268c4a28407085e) (w 0x233c21787fb0ffa 0x166c78049a3880e 0x311253bcc871fbe 0x34ac3ed83150d02))) (q (q (w 0x1e5c428842b2066 0x34b420389f90ff6 0x1e45e1820311de 0x2c445e8856304ba) (w 0x2e449e893f0266 0x180c4a881d508ee 0x171254bcb9b1292 0x97c05887750b82)) (q (w 0x393418784c70f5e 0x3ec07987ed0fe6 0x3a9c203813f1112 0x251c45688ef191e) (w 0x33d4330820903fe 0x25244a5893f0e0e 0x24f41e186f91736 0x2ba453483390172)))) (q (q (q (w 0xc3e28c8ae68163 0x131e3448f531f9d 0x17163568ed70eb9 0x254429589a10c31) (w 0x7dc49f8b20915b 0x250c5ed80b9127a 0x284470483de95cf 0x2b9c42788430f42)) (q (w 0x12dc0998e8b1296 0x24f40fb8b9b1292 0x25442db89430172 0xb418e88ad1286) (w 0x22343268946863b 0x102c29e85e108d2 0x3aec40f85230e66 0x24fc60b8e0d0a92))) (q (q (w 0x340c23b84b71296 0x192c234867287bf 0x2b0c40a8497128e 0x1e643ce80230466) (w 0x102c07c8c011426 0x24fc250881f1c6e 0x8ce1e184b71296 0x7dc1e1813307bd)) (q (w 0x25242d180b9127a 0x15e401c43df9736 0x17862058c008073 0x19ce250881f1c6e) (w 0x1f8a573c5b31b5d 0x212c573881f0ce6 0xf7c44b88950f42 0x12dc4a5893f1a06))))))) (q (q (q (q (q (q (w 0x24f40fb84770072 0xf7e5cd89490172 0x19ce0aa8b1702b1 0x2b9c33981270465) (w 0x28443d08a1f1086 0xe41ef8835105a 0x12dc4a5893f08ee 0x24f40fb8b9b1292)) (q (w 0x645c942338172 0x2bbc09881271ec6 0x1ea40aa815b17b6 0x1de46068799108a) (w 0x15a200cc58301ee 0x10cc36f833b05c6 0xd3c867857916c6 0x2b0c3bc8a111006))) (q (q (w 0xf0c3cc87970f3e 0x8cc0768a2903ee 0x24fc0fb801911de 0x12dc5cd89491296) (w 0x6605c893d0786 0x2e449e83c31345 0x38d43f041278032 0x28cc06a85b703f6)) (q (w 0x135401d847701fa 0x168c235853f1046 0x128c5cd89490326 0x3b430c852f094e) (w 0x11dc53840d5919e 0xa3a098cb931ec6 0x28444028a1f1086 0x151c2d98835105a)))) (q (q (q (w 0x11fc01f803914e2 0x23bc2c180f30262 0x6c30c852301aa 0x252c49f812701da) (w 0x252425b80b9127a 0x219200cc0191736 0x6e05c893d0786 0x11f438a85ad0f1d)) (q (w 0x160c07980fb0036 0x24f45cd89491296 0x20bc407401b8172 0xe43268049092e) (w 0x11842348477128e 0x6c47785a30a7e 0x24fc07686190a46 0x12dc05c893d1296))) (q (q (w 0x49c00c8b9b1292 0x254418e81e91286 0x6645680b9127a 0x6e05c81e91279) (w 0x254201cc10d0059 0x17541e840499342 0x2a645fb40d5895a 0x1c943ad410d9216)) (q (w 0x6c4858d7106be 0x13fc27e81210c8e 0x11b44a3864d0056 0x175c2958a0f021a) (w 0x118406a8fdf0dc2 0x12437e8c391292 0x19aa00ccb9b0032 0x64c00c88cf1816))))) (q (q (q (q (w 0x2e6c4a880d51b7a 0x1bf42ef80b9127a 0x30c200cc0490a56 0x2f3c4a8401b9e06) (w 0x2acc2bb80b9127a 0x6600c89530092 0x29c2086c3450059 0x2a3400d41279c86)) (q (w 0x49c46783b314d2 0x29c453785230266 0xb45cd894908ee 0x1c3430f8e5c8037) (w 0x14fc37386f5024f 0x29a45d78d2914ae 0x49c79a4131805a 0x1bd4373853f1a52))) (q (q (w 0x2c5c50141278a72 0x15e45bb4233947a 0x15dc00d428f8e2a 0x2e449e81e90262) (w 0x11fc589401b8b6e 0x5942db81e914de 0x24fc00d88cf0266 0x24f40f48b9b1292)) (q (w 0x11f4119401b8172 0x25244a5893f0afe 0x3e4078828f1736 0x2e449e83c3147a) (w 0x594721900882cb 0x16dc1e181e9025a 0x21920b2c0b9127a 0x7a45cd894908ee)))) (q (q (q (w 0x2e449e801b0786 0x8cc2c1893a8467 0x7a400d83c302ca 0x644a180b9127a) (w 0x255a00dc9510092 0xdf401640498226 0x8ce11c802c82cb 0xb211cc349068d)) (q (w 0x283401642e3870a 0xcee1b1802c863b 0xb21a2c3670059 0xf54016434786ca) (w 0xd8e1f0802c86bf 0xb208ac1150059 0xdac016436586d2 0x47e1a4811e86cf))) (q (q (w 0xb208bc1170059 0x42401641038206 0x446088802c8213 0xb21aec35d0059) (w 0xdec016411d823a 0x8f611e802c86d3 0xb21b5c34907f5 0xd0c016435986b2)) (q (w 0xdee1ed802c8687 0xb21bec3dd0059 0x90c016423f847e 0x916122802c8487) (w 0xe421c2c349071d 0xd24123438f8692 0x9361a4824c848f 0xb2127c349049d)))))) (q (q (q (q (q (w 0xfbc016439187e2 0xf56639802c87a3 0xb21edcca90059 0x2eec01643dd98b6) (w 0xf86596802c87bf 0xb21f7cca70059 0x36c401643f18ec6 0x11ae6a1802c87f7)) (q (w 0xb223ec4810059 0x399c016447f99fe 0x129e70c802c8903 0xb2256cdf50059) (w 0x39a401644b795d6 0x151e62e802c89ff 0xb22b4cdd30059 0x34ec016461f95b6))) (q (q (w 0x19ce752802c8c8f 0xb236fcaaf0059 0x3d0c01647159dc2 0x1e3e798802c8ec7) (w 0xb20d4c1a90059 0x264c016450d8a1a 0x20be1a48d8c901f 0xb2432c9870059)) (q (w 0x24cc01648a19142 0x24ce729802c915b 0xb2338c6710059 0x37fc01648a99152) (w 0xaae155802c92af 0xb241cc3491071 0x3f8c01642cd859a 0x264e1a48fae930f)))) (q (q (q (w 0xb24d1ca8d0059 0x406401643ed87da 0x28a6756802c941b 0xb2519c3491bf9) (w 0x31540164a0b9416 0x29be1a48c9e94af 0x223a1b6c36d0059 0xd24460488f8692)) (q (w 0xd861b0802c9183 0xb2538cbeb0059 0x2edc0164a8da136 0x262e1a4898a955f) (w 0x3fda026c3490099 0xd244554adb8692 0x2bae7e1802c9157 0xfda589cf710059))) (q (q (w 0x328401643f78692 0x2c866f7802c962f 0xb2596cbe10059 0x2aa40164b77985e) (w 0x2c261a48b089553 0x24b25d7ce610059 0x2e0c016492d8692 0x2ede656802c9707)) (q (w 0xb21c0c3810059 0x3cd40164bbb9bae 0xe8e1d1802c97c3 0xb21d7c3af0059) (w 0x126401643e587ca 0x133e267802c8933 0xb2055c0ab0059 0x2e3c01641a7834e))))) (q (q (q (q (w 0x23c6478802c971f 0xb2488c9110059 0x1d340164beb9e8a 0x2d0e5a1802c8e9b) (w 0xb25fbcd290059 0x348c0164a2b9456 0xe0e1c1802c9803 0x124a3d6c7ad0059)) (q (w 0x49c01643498692 0x49e09f8308805b 0x1c1a113c22706a9 0xcf4184c6611466) (w 0x3e1433d44938712 0x269a33dc33906ea 0x52c59e8f590926 0xe244a1833d0672))) (q (q (w 0x248c1128c608927 0x3d644d38b9b1352 0xe244a1833d0672 0x26ca606c7f10f86) (w 0x85c1234c2f9036 0x2e6c00b8c610cc2 0x3d644d38c2f0e8e 0xe244a1833d0672)) (q (w 0x19847e68c9c9863 0xeec606867a988b 0x26a412c89831356 0x269c6178fc71736) (w 0x250c19e83391eb2 0x269a1ddcc310712 0x1d1433e9045188a 0xe244a1833d0b4a)))) (q (q (q (w 0x19ee1f58b9b1352 0x19f4822882f134d 0x52c59e8dbf0b4a 0x26a41c48943067a) (w 0x16944174c0d9736 0x124a417c389067a 0x269c3f6882f1586 0xcf419c8c0d0972)) (q (w 0x26a423083891286 0x1f0c491482f9736 0x20bc6dc4c0d8fca 0x250c12c833d0672) (w 0x20be5cd89a90712 0x250c12c86130679 0x184e5cd89a90712 0x417c4d38021185d))) (q (q (w 0x24744d98a950c26 0x26a41c48943067a 0xecc1dd46139736 0x2b0c33d84928777) (w 0xd52249c82f0fda 0x19ec47c8b3d0776 0x104c513882f0296 0x26ac0928613167e)) (q (w 0x124c1ba812f1306 0x250c12c833d0672 0x30345cd89a90712 0x104c092812f144e) (w 0x184c2498b3f06ea 0xcf419c89831356 0x26a41c4894304b2 0xce44b043bb9736)))))))) (q (q (q (q (q (q (q (w 0xe244a18259067a 0x1ef2209cb9b1352 0x3c7c607894d21a2 0xce45e68259134e) (w 0x104c5a884939286 0x2e6c4d483bb1362 0x1cd2309c389067a 0x55a33dc34f17e2)) (q (w 0x1c4c33e867b0696 0x1b943738a950c4a 0x8943f68a1f0cc2 0x1f43f887c31246) (w 0xce41ba87f30f3e 0x104c249812b04b2 0x2e6c4d483bb1362 0x184c1c48943067a))) (q (q (w 0xeee5da83748697 0x9cc1a58e4f1e3d 0x248c60287bc8827 0x2e6c4d482590672) (w 0x3c944a144138826 0x1c1a249c34b0826 0xd0c37b46139a72 0xdec1b2467b8e4a)) (q (w 0x15ac0c647358686 0xdfe295837e8ad7 0xfe476084410609 0x1c046844441855e) (w 0x19a48428772905f 0x289e2e78ba092c3 0x2ed62b384cb11ad 0x28862c18a2115fd)))) (q (q (q (w 0x163e2e6858f1d89 0x1ffc508876f14e5 0x31a43434a738ff6 0x1384524884f0fee) (w 0x2bc47e587970f42 0x1a1e0778a3689c3 0x15dc1398a5f008d 0x279c69089e50bd2)) (q (w 0x29343d084e1109e 0x1a1c4cc89d914e6 0x2936103846689c3 0x1c0439185d50eb5) (w 0x4fc2db8a6c94e7 0x3e4c7878f9094db 0x1ba41a24bcd9d0e 0x30362e88d44980b))) (q (q (w 0x34ca607c1650e99 0xc9e15488c3064e 0x2cfa0c8c2a90321 0x70619c83750382) (w 0x30be643903d0c01 0x30c619c83c11c8d 0xf0c1e08c511361 0xd2c1c588d898a3)) (q (w 0xb8c6028bea98ab 0x317654c89b298b7 0x26c2630cc551c9d 0xf041e188f91f2a) (w 0x360c33e90c10766 0x2e6c4d48943208a 0x31ce4d7902f134e 0x31cc647d02f0cd5))))) (q (q (q (q (w 0x69c3354c73935e 0x40bc4848942834f 0x269c5cd89a9034e 0x31cc4b88c5515aa) (w 0x1c2a0d3c9af0bbe 0x25c462a81a7152a 0x31840d3c9af18e6 0x3bfc4f64909935e)) (q (w 0x2c942bb8c1295ab 0x10243898b01160e 0xc244d883c318ba 0x96472782e30672) (w 0x25c44a18b9b1352 0x96420482149603 0x69c4848b0098bb 0x69e4d7902f135e))) (q (q (w 0x370a484cb4716b9 0x40bc4d74b018a5e 0x269c3448348968f 0x26a42678f7520be) (w 0x31545a389431736 0x3e3c3fd4349935e 0x26941a4897101ce 0x250c12c8747034e)) (q (w 0x26bc5cd89a9168e 0x23e4857866a98c3 0x22dc10381fb12e2 0x2d1c4d7841b18c2) (w 0x31860d389a50b7a 0x19842039069134d 0x2e6c4d48ccf0546 0x26c438e8b471286)))) (q (q (q (w 0x26cc54a8971135e 0x31ce4d789b118c2 0x2a546398c550e71 0x24744d88c611366) (w 0x31543854739935e 0x19aa630c9af0df2 0x26a412c8407180e 0x26bc5a389431736)) (q (w 0x1ce40ea8c6112e2 0x22dc2c1905c980f 0x7540fe820711f2 0x2874451884b1df6) (w 0x269460389b30e72 0x7ec6974c73834e 0x25c4073906f116e 0x2874452880518e6))) (q (q (w 0x301c4d98efb04b2 0x26bc5cd89a90e72 0x2d1c4a181a7134a 0xb2c36540e783aa) (w 0x360c436473997ca 0x26cc38e8a99134e 0x250c4d78b9b1352 0xc244d3486d968e)) (q (w 0x1fc43e188630096 0x26a412c886d16aa 0x2d1c4a189af1736 0x2cfc1ff82bc8613) (w 0x1a043ef8a1715ba 0x21b612c90452182 0x26bc5cd89a9134e 0xc244d883c31286)))))) (q (q (q (q (q (w 0x2a545a84b3f968e 0x269418489b11f56 0xc264d78b3f034e 0x23d45788fcb0c5d) (w 0x2d1c335462f83e2 0xb2184c9af0612 0x26942bb85831516 0x26bc1718b47034e)) (q (w 0xc242678970805b 0x1eb477e89b2899f 0x39c0d389a5123a 0x22dc26789b1005a) (w 0xc244b889af0156 0x2bac1a18ac08157 0x315407380ab0c3e 0x2ae4d7830912e2))) (q (q (w 0x26c476089091365 0x69c4d284990766 0x26bc0c98c5501ce 0x21cc26789b1005a) (w 0xc244b880ab123a 0x198433f89a6805b 0x26a44c189ab01d2 0x250c0d389a51736)) (q (w 0x26cc01680e7168e 0xc244b88c5515d2 0xff468d402d935e 0x2ba4073891d0692) (w 0x25c401689b118aa 0x1dda016c9af0612 0x2ae18e83e30686 0xf5c03d87eb088d)))) (q (q (q (w 0xc1c1998d65116e 0xc7612c8651123a 0x1c244d88b911365 0x964055831d15ea) (w 0x26945cd89a9123a 0x39c5a38943034e 0x26bc184897118aa 0x5da016c02d11f2)) (q (w 0x31844b840ab8072 0x250c20989ae81cf 0xc7662889708613 0xd261e785830ef1) (w 0x31aa0e1c7130385 0x4002223c52f0a5a 0x16dc4d7426984d2 0x133e83583e08933))) (q (q (w 0x292450885b51501 0x170c2e485868a5b 0x1dcc20a87d08b0f 0x170e0f489ea882b) (w 0x2c7a30fc5a31c1d 0x25b46c5467f8fee 0x245a3bbc953102e 0x316c0a347799686)) (q (w 0x23bc5558005215e 0x2cc46f28dc30fb2 0x1bf429580b9127a 0x253c43e8cdf0cc2) (w 0x120485788ee8f5b 0x253c05c893d1812 0x2b6c66047ad8f5a 0x3024240899f1046))))) (q (q (q (q (w 0x14ac5cd88851f26 0x1eb43bb4481929e 0x1332240c481128a 0x5142bb88cf1472) (w 0x11bc55585370242 0xc2ef87c90bb6 0x1bf424080610b56 0x24f420787470a56)) (q (w 0x21f466f86610172 0x6b445547ad929e 0x2f3453b835d02ce 0x21f46e187ad128a) (w 0x14ac66f8aa70cc2 0x1204001800b129e 0x2684515400b8eee 0xeac5d8838507f2))) (q (q (w 0x18ec717859902c6 0x2d142938a23051a 0x31f42e88e4115d2 0x2e4485895317ce) (w 0x25144a886fd0a56 0xeae4a7800b0032 0xeac4a88e9d1279 0x166469688ef0aee)) (q (w 0x644a2890b1446 0x1206005894f0172 0x25442408c27119d 0x253c0058019128a) (w 0x201461d8b808903 0x37944fd8c4f114a 0x173c20785cb0ab2 0x2e449e84810b56)))) (q (q (q (w 0x644a289510a56 0x2e4a783ab0016 0x2f9a00cc1150261 0x2f0c6d4888d0c96) (w 0x141c28f8477041e 0x25240a5812d0bee 0x250c05c893d1736 0x4c60ea894f0016)) (q (w 0x23bc1d5c40720b5 0x4c4467801903fe 0x250c05c893d03aa 0x662fd894f0016) (w 0x4c6669840f14b1 0x2e449e812717d5 0x253c37c800b1286 0x4c467a89528903))) (q (q (w 0x76c00589431a5a 0x2e449e859911de 0x642cb8951129e 0x198454b89468a4f) (w 0x192c24088cf0a4e 0x76c098895317ce 0x16644a888ef1a5a 0x2e449e80190b2e)) (q (w 0x660058943129e 0x1edc4bc86ab1b15 0x251400d890b0df2 0x11a098c94f0032) (w 0x149e38384818cc2 0x250c5cd85431291 0x253c05c893d0016 0x3ec11884148ab3))))))) (q (q (w 0x1fec58c908b1492 0x23d409c8141092a 0xf046188339128e 0xe54293866b1466) (w 0x254c6088559119e 0x24fc4a581f10262 0x2c4a180b9127a 0x251400d8b9b1292)) (w 0x98c94f0032 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,14429782056),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,123709957668904),(13,1135044006570106920),(15,2535462151402129954463010840084504),(16,9408979023550479835298),(18,128450877253388956818538501),(22,14362550358),(26,14765670533),(28,86321931657268),(32,3468379734760782635015),(33,10551960982613844508679),(34,8412152194057900466201),(35,139103523110999),(36,123708816695429),(37,13209201878897367883817),(38,1139537709519003701),(39,129659876868988179732037639),(46,15436669071),(48,1108007568553951367),(52,239478005721006349672821270983615739864671376789094404),(53,4686036004053637832729),(55,32038674262801896899411984),(56,37782843027617680369983513),(59,38387195256942410758168601),(76,47189744013587044282383003896950980625),(81,58337054090517623159799941),(82,1013422626637553797),(85,6789122481387425824820),(88,631424683969606472892404129832),(91,4422080338314117699579800034803847),(92,136902151045160),(98,67),(99,69520577224711166858862737),(106,1148553160346525911),(109,8377397775155182643885397751701529),(110,9187478466033005797508),(111,37780887443024900887068680),(112,8523427206779433664659),(113,6936696433976968110220),(114,127008962699471),(115,140202094542912),(116,136904768495769),(126,1033125766064871882756),(127,6957178486075989373994572802785346),(129,84122639949876),(131,14765236371),(132,10000425012),(133,5903665252851260727429),(134,12013690932),(136,84122639835188),(138,10268876852),(139,86321663090740),(141,10537312308),(142,10000310324),(143,5756068780064155664437),(147,562997786539630624),(152,122057065299997),(155,1788117074863382532),(158,307041169708493860410606764060),(169,10330847735215691055112),(178,106115288473652),(181,314466089898014505589604089878),(192,1139536612759576738),(193,47525620721578902731620965680362438670),(194,1108007568822427783),(196,12987070831176628543513),(197,1040457422635385037),(199,1139536064480288925),(200,58337054090517623159799948),(202,762601591827481013987880181787),(205,11806335077677747380245),(208,1116994422614433833),(209,619027450555939875047811031189),(210,129757943029936),(211,123709420675158),(212,1121531562716307508),(216,1044949475578585250),(217,17047003262),(219,9335178503470135394356),(224,170427859386395),(225,4686036004052832329753),(228,10551758312384275628054),(233,3468379719917845553172),(250,1261061223655587857),(266,38387896273771601955635238),(267,1144041864137384101),(268,1139538264174731440),(269,14610393331157719957548),(273,139103590449315),(275,11363464594522804396052),(277,2213847995569993334804),(281,95119098552372),(282,51177306242105847302383458256748167174),(283,6004316231099598000573751083728900),(284,102266595065909),(286,92919806599220),(287,125905424130100),(289,125905692565556),(290,125905155432500),(291,774711505958502453),(292,138555177050236),(293,1026915284316102788),(294,1026913085091250229),(295,1026915284114505781),(297,169878908977177),(299,314468810091766570104551317524),(304,93702598165043754723098630),(308,9076843046387410395271),(309,9371972933319761895556),(310,126455515512999),(311,126455112851590),(312,126455515504777),(314,4686036000755102949417),(315,123709957546129),(316,572017632325673008),(317,15975348769684663377956),(322,85771571437601),(323,631425288912419899384035377314),(325,139103590424745),(326,1121520017173307552),(327,4612122919274396745760),(335,7932946729590055813172),(337,17114800360),(341,1112492474402897972),(344,609136020496080732015968829588),(346,1108003719927357575),(347,102266259734690),(350,108202661339683947062591529),(352,3969679664935341329451999059053977205815590958),(356,1121532105357336601),(357,105016045478050),(358,631417429234187241342173872180),(359,391848905736101913),(365,130302598029444),(369,136901614051380),(370,175926222905361),(372,252559717614711136174987067396),(375,1720444885033271343),(377,8781663611061588770958),(379,9408965512751396298927),(382,123709823770784),(384,38388006895661207953637405),(385,140202833731744),(388,7896075750640519127065),(389,13134644787616005505101),(391,139103322226893),(396,1013431975707672733),(398,8154424756458767228981),(403,614076596539639133972722679824),(406,7674768878700193783944),(413,846777896962129972),(414,136902151184436),(415,562985691508899862),(417,12550823988),(418,828760198978109492),(419,846777896961998900),(420,15385147560757058314260),(421,9187442425142901915673),(425,139103322169492),(427,1139541561568633005),(428,103915862663220),(429,1139547610292125864),(430,103916265185332),(431,106115557187636),(432,76473265985273361249894452),(433,106115557072948),(434,846774597487591476),(435,846777896022474804),(436,106115288604724),(437,9298010295745312423989),(438,584376917884796147473044504628),(439,124825649627337670324174911),(445,103916399468596),(446,139100906020916),(447,1031445275578392782),(448,138548733771828),(449,1121489226954858548),(450,864792844556238901),(455,1116998273120665653),(456,139100905775156),(457,6652887871751647589935397692555268),(458,1144006668691431464),(461,463926290513469465),(462,2150175607069564678944540112306220),(464,621517536988779257672169062540),(465,828746453270700084),(466,1130507421997170850),(467,14428971029),(468,139102315061401),(469,391848905266167837),(470,17047683159),(471,138546787024920),(472,1135037413527888044),(477,1844845557902167146504),(485,14905446626656480772125),(488,139100905906228),(489,19949194611137382822494212),(490,869295894763405364),(492,76473782525626025237815458),(493,118210654576692),(494,1139511872674177076),(495,828760199582089268),(496,1139514621251829812),(497,106115556941876),(498,9334921797191058325556),(500,139102986444973),(502,55617007907890002828402740),(503,1022418281489924148),(504,963868736682508340),(505,1139514621251829917),(506,423374100778622995),(507,5111711971772292256281481385705525),(509,990910128676118580),(512,262463238002884740209696759812),(517,1787965337627672585),(521,75263528346716224453156889),(524,38387896273771601955954735),(526,1720444884026638383),(527,1148524020670759074),(534,114859759342613973703311405),(538,11806479192864682352657),(539,123709823656081),(542,10957937993567776972841),(544,42374254122180900571708623038769758350),(547,14161658060),(551,80273342496835),(552,139103590686889),(553,307041169708493862060008423452),(554,1022576859608056048777880059908),(555,120960708747417),(556,887298196832829572),(557,896305396087570564),(558,950348591616016516),(559,124804368744580),(562,77078245480472634096861318),(563,9408708761391134351412),(565,68916889231285581740482612),(567,125358017388676),(572,188022797295623),(574,139101979516980),(575,15302025268),(576,1139547610560135255),(580,8781695131860396802182),(581,74357424376962983069401222),(582,3726481021159518445573),(583,135254830145734),(585,9187442425136257867801),(588,136353803935839),(589,1148544913942167758),(592,15053020595190753755202),(594,923326993851793540),(595,6789203555527171481652),(596,127008492937414),(597,932334193106534532),(598,81922609283100),(599,869295893689606294),(600,986377388634980484),(601,7674714813513627435144),(602,119860593524899),(603,1139548159778988084),(604,31133566403653505653219348),(605,4612122915424361234461),(606,517282369375194297971451155817807286337568),(607,170428664791065),(609,144296838723706290205792430200727596605444),(611,1139537714687459534),(614,1585336894333091865),(615,626468995061985794956127911988),(620,1148541614803247264),(621,123709823328401),(624,65967969568596936395267506744143880217),(626,572010483352567861),(627,31435797822528365793714184),(628,886471457437845056170932953120),(630,227055661408321),(636,62569032400989367489888392),(639,77078356160925530475216948),(642,1148541614467260563),(646,828760199313530932),(647,106389051217826614702506001),(659,1139547611432550487),(660,1801489334743490578),(662,15237582622516415488022),(664,1108009218089869447),(665,3800484180133484503060),(673,4685936918815998222361),(675,9408708773485896532020),(677,9298203973621449850991),(681,122060220711062),(689,20937876489859058136802284616439480328),(690,126035128804232467466305562),(692,9408978994413287260212),(693,121508518396059),(694,140203236450511),(696,11437553330685716373529),(697,1000352270494106844472881258528),(698,139103322226907),(707,314468810054909132746732879900),(710,76776087826064868361560227),(711,1148541614735728785),(723,36875853429412795251048468),(735,1540300897656692758),(737,175928370536508),(738,9408965512754483560623),(748,37783433305411991298613273),(750,38387453493361538668937248),(752,983009018435173888415909429253),(754,4612122919274396909628),(757,436899747228794905),(771,15436906723),(773,1148554259388358860),(774,7261414630130764430353781572075586),(777,1139547610493518044),(778,153935990169608),(779,140202162659535),(780,14094540948),(781,76171108222761609654042796),(783,7564011834922329342097),(791,3568292112821534100119627774984186879459794973),(792,9335160511064878801074),(794,56630687711273),(795,1002816059063645395572853194758),(796,255044967753962747923567861785),(797,131407277514886),(798,1139547610225017001),(799,74357719601440902302277839),(801,1044962121573064870),(802,12886237337),(803,68010194789996373361197108),(804,8781690632659889864870),(811,131406069620886),(813,4612122911576070422557),(815,1139547610225057961),(820,262463237744544753136515039236),(821,136900473200692),(824,16979828788),(825,7268863942936511954996),(826,3726634151795065528361),(827,4685909891719199367193),(828,257520847020840731086673985561),(829,9408947487359112798260),(831,479138676269290043422637910939567311216644),(834,572024229395660829),(835,3468379716619109343251),(842,238048428597286),(843,1135037413527748780),(848,1648378493358686254),(849,1648386740299874350),(852,38552297669042826323946995117030670361),(856,1148544913673674942),(858,1148541613930717359),(859,1144045712428351662),(860,2924897),(862,77078356160925530878050466),(863,1121522766153736407),(864,9408947491206262562978),(879,1139548159443738676),(880,1148554808607236246),(893,4685968447312864198697),(898,3579082729298825060374),(900,77076142272404161106780313),(906,968358592548855860),(915,9076816018191838306482),(916,89618586804285),(920,4612235516959581970452),(922,842263300809064500),(924,631425893670504636228209975458),(932,1148555359906750654),(933,30527332525343723378384916),(934,77076142272396464391069748),(939,77078097816453000413569202),(944,140203706269886),(945,136903627317300),(947,1751936540138848260),(948,170432825442329),(949,14499438108649850052614),(950,257511175503594338563137994769),(951,3449113),(952,1751958533056086060),(953,1823994134176776196),(954,1842008532686258180),(956,76473634951686081421729844),(957,136901614182452),(958,1769972931565568044),(959,20771337599837721755763337266649415684),(960,3449175),(961,3547445),(962,1860056471401144358),(963,67103316016394208050987140),(965,32038895664264827327799312),(966,3481873),(967,1139534415212519476),(968,188022797295635),(969,292754868647698440),(970,12886237208),(973,391848904930566152),(975,3514649),(976,3547417),(978,3416349),(979,139102650605721),(980,3514653),(981,3383583),(983,3514655),(984,3547423),(986,1008928926910300366),(987,1148557009912447198),(989,123160269340877),(991,3726481016212118839321),(992,3449129),(993,3481897),(995,3547433),(996,139653010940109),(997,14942340130748496445506),(998,1783483730447679532),(999,1878068121400131634),(1000,1819512527466643500),(1001,1842030525603495980),(1004,128107198849172),(1006,12101532542244747419653),(1008,29319919505397767626555414),(1009,119996218070688392208891922),(1012,1139536063272288388),(1015,572017632325574681),(1018,3547447),(1019,12987079838376621506589),(1020,80273342496875),(1026,3547457),(1027,1720444885033402430),(1028,257511175503508768520681955336),(1029,1008885487811174433),(1030,139101979811997),(1031,828760198978150452),(1033,3449161),(1034,3481929),(1036,38387453493361539474243616),(1037,140204712960188),(1038,7563957791726800871560),(1039,14610298737421724516418),(1040,3318109),(1042,1026900988382969956),(1043,864771401797632064),(1044,1134987379439861884),(1045,15237582613719651172374),(1047,1148539965200187542),(1049,3800421137435886690326),(1051,1143994578694602878),(1052,864795044049289269),(1053,463918593730748438),(1054,963850593599782998),(1056,1035908187637710950),(1059,4686036004053637890080),(1061,3514721),(1062,684627416702812184),(1065,3416421),(1066,11363649245956354228265),(1067,3481957),(1070,123709957873821),(1071,9408852908469007163545),(1072,8707908163813708087502),(1073,3481959),(1074,120960708714548),(1076,32947139744644019507281964),(1077,1108003719927685143),(1078,37782732347135646396489769),(1080,1008886589873487968),(1081,869298643609600052),(1083,9335043400980147445908),(1084,1860053722890649650),(1085,657604719426961424),(1086,2072795),(1087,572024229395562561),(1088,940906369503238031822543355964),(1089,1148557008301211796),(1090,139103322128532),(1091,1134992872366907445),(1092,391848905266298909),(1094,31435023104301719850500104),(1095,9335079445720085241909),(1096,1116978477883990077),(1097,139101979516989),(1100,2150190453584401461496005454520324),(1101,126034354072493372836585513),(1103,932334193576419462),(1104,1139536614906896436),(1108,101166412357684),(1109,76472860093818156591759413),(1110,1121523861571182644),(1111,11806488217657465602077),(1112,89464348029142593092001817),(1113,15385071003415039746116),(1114,122060220211335),(1119,1062963875161890992),(1120,4787215711312213245700122248282165),(1122,29319919527894322736472084),(1125,125357547167876),(1128,139101174472756),(1130,1117020816129425449),(1131,136354073264332),(1137,507587455961990950708201242668),(1141,76170591758966837843533957),(1142,139103053307932),(1144,1134989028707237940),(1146,11806353092076257116189),(1147,170430141308978),(1154,1603336998251470853),(1156,572025878663102524),(1158,136904097587350),(1159,869299194304897169),(1160,127008962355252),(1162,423386198091046937),(1163,139103724937380),(1164,74357424408490929508958342),(1165,16980254925),(1167,1148557009174118615),(1169,1333122117302255641),(1170,140204243116195),(1171,15053034108739421585474),(1173,129757943210147),(1174,702645114753835061),(1175,1612349146651205673),(1177,7932928701997742448692),(1179,89618654216292),(1181,37781330209931860799356952),(1184,69827377684533),(1190,1387177408666705956),(1194,4095636594410358407207),(1195,896305396288897076),(1196,1040449725516685447),(1197,77078282130749906077515828),(1198,32038969419713175794016260),(1199,572025878662783001),(1200,551306617997957282162628791087188341309444),(1201,38386973855493774584840214),(1202,170428463538214),(1203,140202431144086),(1204,121502545141825),(1205,14698127508),(1206,140204712845519),(1207,1071984270032773325),(1212,9408979023552426246306),(1213,14093884496543895789647),(1218,8117414157133615865989),(1219,9408979010356273111092),(1220,1108007568822427798),(1221,75264081897717704300724277),(1222,68009752126687048956575768),(1223,1013428127551463569),(1224,1950128462002356249),(1225,455615133539524145808269148213),(1226,9408839394919600980130),(1227,188022595969049),(1229,136349240836228),(1230,1013430876196315289),(1232,92368976977960),(1233,1112492474402766900),(1238,1040449725516660871),(1245,1000352269719158943043914375200),(1250,31133566489221897969254408),(1251,89464348029149190027550728),(1256,1338760365869130634451910846971913),(1261,1720444884026400827),(1263,4685936918815998222377),(1265,139103322202327),(1270,175926223011869),(1271,1013431426019033128),(1272,4686035998007800373273),(1273,17047216301),(1274,76473782579684604398510133),(1275,2892057),(1276,1860034479557951510),(1277,1720444885033271358),(1278,227057674985566),(1279,1148555360443310255),(1280,28412966809682178847457300),(1281,28412966809682178847457288),(1282,436896997308571656),(1283,108313439240333),(1284,1540284404713701401),(1285,869298094122147892),(1286,1148554809747775540),(1287,1148536116574019782),(1288,3383639),(1289,18135842811238431282331656),(1290,138555176222816),(1291,3383607),(1292,2547993),(1293,2287634973514098982932),(1294,210015244755041),(1295,3416445),(1296,314474552489441279634735104029),(1297,1121518367771648162),(1298,170428664692761),(1299,1117016417613095127),(1300,139100570230836),(1301,631423777755149879750130040884),(1302,46525130010742826557751474642319720452),(1303,138003139313814),(1304,10201784453),(1306,4685909895569302102041),(1307,3468379716618840866835),(1309,53332488675393),(1310,232759023736076107084845989908),(1311,16846127252),(1312,139104060407956),(1313,170430141284405),(1314,140204713017564),(1315,1148539965200285846),(1316,3383679),(1317,4686035995259021279292),(1318,9408708761390664523828),(1319,31133049881308641494245398),(1320,101715093749800),(1321,139104798736604),(1322,140204712886460),(1323,1139547607875780660),(1325,2398315442904896872473),(1326,9335115471769801638038),(1327,140204712960220),(1328,274854729019115366590001463342),(1329,4990005140187646527237740770361369),(1330,38388006895683750760792096),(1331,1724931989905735712),(1332,101715093651496),(1333,4685936921012739637289),(1334,463926293466636326),(1335,619044376919515665840421158965),(1336,139102986395700),(1337,140203706245335),(1338,572010484359241776),(1340,15827743316089871400992),(1341,15348127970173423058976),(1342,38386863053417298377703444),(1343,101709120864280),(1345,126038633730647414276530217),(1346,9335174021312260022440),(1347,4686035992508765798425),(1348,1261029338288168967),(1350,1139531663682060340),(1351,115465033918153988346748953),(1352,126035128849273409461723177),(1353,227053312294950),(1354,136905774579798),(1355,343046002641632934016364755871762739429401),(1356,17114800357),(1357,139103590645948),(1358,139104060145843),(1359,130307430326404),(1360,9408974522701711638676),(1361,138003609215111),(1362,262470492037476332793191841836),(1363,16711868600),(1364,103366442246196),(1365,1108003719927685270),(1366,102266460979345),(1367,1044961019980455988),(1368,1261061224729354262),(1369,14765711508),(1370,38386863053417298377515028),(1371,123709487816756),(1372,9408884439714182652111),(1373,2150190453584585897409895756611588),(1374,115458989695109),(1375,1396172512890789910),(1377,3416373),(1378,139102986543292),(1379,139101979771037),(1380,3468267136524231065622),(1381,193520556695584),(1382,153933574250504),(1383,1261025489527685125),(1384,1121531562716110900),(1385,9298230997419579277477),(1386,292766964684996637),(1387,125356339265668),(1388,139102985756733),(1389,5756068781163868618805),(1390,3383655),(1391,1148557009711014095),(1392,1720444883154198590),(1393,1139541563179573456),(1394,3800484181234002862121),(1395,1585320400987480096),(1396,17114800312),(1397,7121289979352054923316),(1398,1013424278723928224),(1399,703187724824897537175839735820),(1400,11806488200064071442464),(1401,63169953166600872457928726),(1402,9334921797191997825177),(1403,26296534932603932594405401),(1404,463898251557543943),(1405,309514329740850458243520241686),(1406,1391681012522254396),(1407,14020097521897922011165),(1408,125354258882692),(1409,138003474841748),(1410,1855518784765788192),(1411,4685765761686709780512),(1412,68916520053189935857958965),(1413,1337602078234935316),(1414,6789122481387425824901),(1415,11400231966485950660616),(1416,468430991934038023),(1417,846777896962039860),(1418,38386973733877892142907421),(1419,115461875507252),(1421,31435650401713008196976648),(1422,31435650392705809076453384),(1424,136903627644980),(1425,113262516625542),(1426,4686022485557972975654),(1427,1540278906014343187),(1428,136902151053465),(1429,31435650392705808942235656),(1430,8560158537849188417588),(1431,1720444885033271361),(1433,8560329704324594188454),(1434,37783433305410893599178784),(1435,169328817643556),(1436,1878069772278399036),(1437,1026936177587101844),(1438,7895909108658213396501),(1440,13134545706772720951337),(1442,140202833797270),(1444,95668787273862),(1445,572025878663102544),(1446,3514711),(1447,2810167),(1448,16712122597),(1449,89464348029142593159110694),(1450,1396185707835727910),(1451,58488567378209363114481932416573603872),(1452,140203236565127),(1453,8449622215535994978509),(1454,1711437685778513980),(1455,572025878662758438),(1456,37782916796576829731733536),(1457,96718677692073663508422681),(1458,9408974512256620175567),(1459,1589806406750928928),(1460,29319919527907518889558048),(1461,479138343962291101425352928635105040498720),(1462,9076870067984973611171),(1463,869291495843684413),(1464,4612235510912603635741),(1465,19647332235247982129479712),(1466,19647332235247982129446932),(1467,13154541620),(1468,130857454665901),(1469,1135037413527748797),(1470,29319919527919614054105113),(1471,423386198426787893),(1473,123709756219444),(1474,37783433354935644885319712),(1475,31435871731111196553953302),(1476,3468379737511440990233),(1477,1071984268556165296),(1478,1540282755446259737),(1479,103365100068916),(1481,1787965337157812228),(1482,869298094524981415),(1483,4685909894466367594516),(1484,31435797993673398306545684),(1485,2040039),(1486,1932114065640620064),(1487,10330613552982870114321),(1488,136354543149262),(1489,1860038328989302806),(1490,139103053660256),(1491,4686035995257544638493),(1492,1139534415682314385),(1493,37782510824074424638218265),(1494,12101528030948404568089),(1495,1044961022799355956),(1496,12886466733),(1497,1139538264443338916),(1498,1117015317967151310),(1499,9187347847899782553652),(1500,10367633169960086642720),(1501,1130504672546816052),(1502,3579060207452397240342),(1503,1860056471401144342),(1504,1040455223410835663),(1506,29319845686869884097691656),(1507,154485544763414),(1508,14765711556),(1509,1396172513494769689),(1510,139103322169532),(1511,572025878663102529),(1512,3837386685926659637273),(1513,10330568530181004402708),(1514,2287567419519688425480),(1515,257506036793998641153001570312),(1516,124809335308436),(1517,12987070831177568067609),(1518,71939646596776409890603142),(1519,1148557008704118946),(1520,950360687451996212),(1521,1108003719121936531),(1524,139101174210708),(1525,136905707692084),(1526,15101173920),(1527,8449347462419258081413),(1528,14093623317),(1529,99140034721629315506159624),(1530,1044961022799282309),(1531,120958628175924),(1532,71939646587759314225987749),(1533,1261030437799796758),(1534,4686035995257544867872),(1535,4095636594410358423596),(1536,120960373202996),(1537,10920927384338228887560),(1538,1112490274037334068),(1541,4612122903328927744024),(1542,1148541614467702944),(1543,77076142173316172607529012),(1545,123709822853153),(1546,76775349870719781284741294),(1547,436896997912608790),(1548,10920927384338698674184),(1549,463926292795367465),(1550,752170965148639282),(1551,4686035996358532931609),(1552,140203236532443),(1553,572025878662783005),(1554,16912449632),(1556,999917328669024391),(1557,1585320401457348685),(1558,7084252354570109820981),(1559,9335169517714109235360),(1560,2398355981898344538134),(1561,115462479519897),(1562,31132238211055851418157078),(1563,292766964483620886),(1564,14430011540),(1566,391848905736077344),(1567,123709958095055),(1568,1261055728781828104),(1569,130857454641328),(1570,1139547610291929276),(1571,571992889354297352),(1572,1337586683192967176),(1573,10920940892388331929625),(1574,1540300898461999129),(1576,8154424698183241670709),(1577,8265109703064537825376),(1579,846777896961876020),(1580,77076142290422957662797969),(1581,1121486477437599796),(1582,38387896273771601955659817),(1583,1261037034399776773),(1585,3800484175735437991972),(1586,5571209478324951072800),(1587,10939588632),(1588,1585320401457225760),(1590,1108009218089869510),(1591,139103322013844),(1592,869298643609600157),(1594,124825501864201457617780740),(1595,68009198625294443101831325),(1596,314470321470415540720478142508),(1597,1441187619047546897),(1598,1148541614467727495),(1599,4686036002954126204957),(1600,140202833838287),(1601,1031438677635891369),(1602,2576138397908276708165766120521750),(1603,123709488226464),(1604,139104999710877),(1605,38387896273750158592942105),(1606,1013430327111319709),(1607,16711360564),(1608,47522051017481406482645613344060481540),(1609,9076870067985173766183),(1610,6789122479188201316487),(1611,828750302635278469),(1612,17114800297),(1613,9408979025199747293346),(1617,9408911461310067622054),(1618,140204511650014),(1621,4685909894469454929945),(1623,1603336999258103813),(1624,127558852305022),(1625,16711983319),(1626,123709823361169),(1627,123709823836367),(1628,13208364209916567396390),(1630,126457864577158),(1631,14362534021),(1633,8301827554674377588872),(1634,66497856797758229383905413),(1635,1612345298226176038),(1636,9408947493955041632418),(1637,4686022485558174384160),(1638,1044941228771451043),(1640,9408852901868514574376),(1641,1720444885033214017),(1642,9408947485158747242658),(1643,31435023095294520595759112),(1644,9298194909239468957721),(1645,15975551421770813849608),(1646,572004985794273305),(1647,16712007895),(1648,136904768676024),(1649,170430141308966),(1650,8301863584571713593492),(1651,170428463489049),(1652,2398355985748044546068),(1653,1607818055877165076),(1654,11843278096073809510436),(1655,38387453479834795660148768),(1656,423374102456385561),(1659,1148557009710866622),(1660,1787965337627713540),(1661,3800484190579449045033),(1662,10330361346456203501573),(1664,1585320401323122720),(1665,1540287703248216083),(1666,1135044009724444772),(1667,3800484180132679155720),(1669,108313439338637),(1670,767549120781034768296862334980),(1671,170428463259667),(1672,1148557008100319422),(1673,9408979024651467980990),(1674,589329584920166268652518318088),(1675,1139516820946182196),(1676,13208337187768711561257),(1678,1148545463832068262),(1679,106113812078644),(1682,114861087508177387602190381),(1683,1148557009845076156),(1687,7896071240446439505981),(1688,15385147558008279416877),(1690,1261030437799796743),(1691,140203236507838),(1694,14130629332913497522198),(1695,1265559328745046038),(1696,1585320401323032655),(1699,1711436584052031547),(1700,1720444884831576111),(1701,1265581320588238870),(1703,4685936888025981329416),(1704,864776896872185889),(1705,1396172513696170031),(1706,32038895664264827462058000),(1707,38387896201692564689485856),(1708,9408947485158948569250),(1709,1148544913002610895),(1710,153938137784345),(1712,2398355973651537510408),(1713,170427591024662),(1714,106115355779234),(1715,9408911461309530554439),(1716,123709756727456),(1717,3579078225696647258134),(1718,238048629981209),(1719,572025878662881309),(1721,1139547606197968983),(1722,13208337187768912715823),(1723,314468205850118609733897420808),(1724,1148545463832150192),(1726,8301904132363334844569),(1727,8032705751221024315005588545470493),(1728,13134550210374026240036),(1729,1391668916484743209),(1730,37780887443026550422970388),(1731,120960709066900),(1732,53171269930242353736233300007479058438),(1733,1139532215585407016),(1735,11806488233050628382752),(1736,19647332235236435579551764),(1737,108312969494662),(1738,1441220604597854240),(1739,1035907085978312785),(1740,463926290513469462),(1741,421967749342159459622477478531062644752388),(1742,10920940888539839766533),(1743,983009018435173888415909462037),(1744,123708212748441),(1745,175926222913568),(1746,122113314174702018139258909),(1747,139103590645929),(1750,115465402853036562720612384),(1751,1585320401457242144),(1753,139102986469564),(1756,170427658059801),(1757,123314344747337198137344066),(1758,9298167939327006572692),(1759,139104060186781),(1760,130306893521044),(1761,125358419640452),(1762,269902968788186869195566759980),(1764,1148541614467260561),(1765,1589788262325731336),(1766,14905446628855839596585),(1767,981902380337037398),(1770,257511175503540295367743766536),(1772,1144037465621504206),(1774,9076798001593969737874),(1775,38388006895682650913603616),(1776,4686035998005988163613),(1777,123709890871459),(1778,1026940575902449812),(1780,2941239),(1781,122408425186410819356295234),(1782,119688342092277903713206338),(1784,29319919473846178935898120),(1785,1765480330611507246),(1789,56826646987983072070380302455355416580),(1795,77077323003655157993062534),(1796,1540282755445891091),(1800,1148555360443285679),(1801,17114833101),(1803,3800322035702082773000),(1806,77078319204407881946759340),(1807,1062972121566273712),(1809,131407076188294),(1810,1585320401456799761),(1811,170432825565209),(1812,139105000005852),(1813,981897982155882520),(1814,1148544911525945506),(1817,126457663250599),(1823,38388006895683748747452445),(1827,2398355985747843219478),(1829,9076834030390988685446),(1830,3800484190578643615766),(1831,16711983288),(1832,1148538315932745878),(1834,828750302635262087),(1836,309514329740872988338164072470),(1839,139103321989273),(1841,123709152592029),(1842,135254360244374),(1846,1540287703718486038),(1848,140204712624285),(1849,140204712665245),(1850,8301904129062719357064),(1851,1612345298226176041),(1854,1139536065151598780),(1855,1139531664957227170),(1857,1148557009912316094),(1858,869299194305118383),(1859,139104060448956),(1861,4612122917624860639254),(1864,123709823385745),(1865,175926223011865),(1867,169328817643540),(1868,3210003713942310035476),(1872,4686035998004109066262),(1875,170430141308981),(1876,10330568523584135995417),(1877,10330613566177009647636),(1879,1860038328989499417),(1881,3210003713942310068249),(1883,136903627645081),(1886,193520556818449),(1887,136905708019881),(1889,140202632265903),(1890,1013431976714281105),(1892,175928370536496),(1894,463924093771915289),(1895,125909182554260),(1898,140202833731774),(1901,463926290983329833),(1903,1441187619047645213),(1905,1139540462862344349),(1907,69824827408437),(1908,1135030266232430748),(1909,1116979029519540358),(1910,562985691106295840),(1911,1139548160517439645),(1912,1139548160517480621),(1913,1148541614803312848),(1917,139652338819167),(1925,9335165015764084760708),(1926,1139547610292166804),(1930,1013428127551135879),(1931,720660063086346249),(1932,13135149190774271000612),(1935,8412679160296561352741),(1936,1013431975909269657),(1937,1139548156356477085),(1938,16711614633),(1939,16711868585),(1943,140204712763580),(1945,29319661214925547374821384),(1947,262463237744553761983627837444),(1949,292756518317850649),(1952,140204712976574),(1955,1585335794821341216),(1956,14905541226988472623148),(1958,38388006936200201871032349),(1959,136905774579814),(1960,1008926177124515936),(1961,125908712800453),(1962,1585320400316006429),(1965,1387164214124421140),(1966,93094113860532469279948820),(1967,9371981886633818791961),(1968,1013430876397641881),(1970,170978420686877),(1971,292766964483596310),(1972,1396163717401845785),(1973,7748321630426986422324),(1974,140203236565158),(1977,13208422760010325221414),(1978,1396172513494868009),(1980,1261021641035620360),(1981,1121522765952377038),(1982,1139536065151516876),(1985,20771337592410081520240230993746149422),(1987,968375085223272584),(1990,1013431975908999325),(1992,139103322169540),(1993,139103322169477),(1995,15089914069593136472110),(1997,2535563670948496279326200072478766),(1998,999917328803684502),(2000,3468379737510031597576),(2001,4685864846377076596744),(2005,572025878662881333),(2006,828746454143139973),(2009,1585388571379499040),(2010,10330415394599735599109),(2012,30527775260712291088408584),(2014,631424684154330652898825453702),(2015,423386195876323335),(2016,140203236565190),(2018,1139536614571647133),(2020,140204511649982),(2021,11806208965891655467037),(2026,1819512527936544812),(2028,1035947774888738918),(2031,981897982156013608),(2032,139104932896993),(2036,14905446628856040955950),(2038,13134550211474074664996),(2039,66497856775238581576958099),(2040,102266461036706),(2041,1013430876330533017),(2042,9408965512753544028359),(2045,11363649248705133297709),(2047,1035951066040311847),(2048,9076843046387410395302),(2049,1117016417478754461),(2050,1117016417277452433),(2051,1139547610292166844),(2053,1116984526607818884),(2054,136349105725449),(2059,228702579736598),(2061,9298280535363259711612),(2063,9408979025201693687970),(2064,1148557008704381135),(2065,1148554259522642124),(2066,1261043631469543441),(2068,126455716831366),(2069,1121531562514907305),(2070,7121271971552091701391),(2071,16711491737),(2074,154487222706229),(2078,1139547060267884750),(2079,1117024113858846924),(2081,125908243038405),(2082,486445391383273513),(2083,76472675527315822027751584),(2084,136904834859108),(2085,1139547607807819828),(2086,3210026231941050900497),(2088,16980385952),(2090,423386198090915860),(2091,37056449636267300702109818100082901128),(2095,1400676115739484201),(2098,463926291117547561),(2099,4685936921013544984617),(2102,314465182133603519358027694100),(2103,4685896368825353682976),(2104,8264843959344669401113),(2108,1013430876397346969),(2110,2150098845719558013830939430526982),(2113,122608030015634),(2115,9150274191577006022788),(2116,139104932864184),(2117,29318849481636657039179805),(2118,1139531663682060445),(2119,1044949476652220591),(2123,210562315698229),(2124,136349642924065),(2126,10330469431197724491796),(2127,74960189938588396257722502),(2128,702645111263600673),(2129,1035911479930707992),(2130,1148557008704413871),(2132,56630687637529),(2134,139103456428220),(2135,572010483352510493),(2137,3468379734762661847065),(2140,139104865722574),(2142,11807060257823269552153),(2144,1387164214594281513),(2146,1040471),(2147,125358352932996),(2148,1387141674538803220),(2149,2150158270771006118245676664365097),(2150,8486204919017993150497),(2151,96725429056282854917668884),(2154,2213847997219260776468),(2155,9408848398821059182736),(2156,631421359682109179315149471888),(2157,1261055726365909000),(2158,869299194304995481),(2159,232759023736076105435578548244),(2160,463922444504670261),(2161,864774697848930337),(2163,15089733919008555704326),(2164,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733369 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c0988d7311dd 0x2c4a18019128a 0x25a452f4019929e 0x13d428086c88263) (w 0x1984344835b1b16 0x250c023894f0032 0x425c4fd41418016 0x2c4a18953072a)) (q (w 0x2e449e80190b56 0x2c40a08951129e 0x254400589430cd6 0x253c0a0801b128a) (w 0x24f460f89528163 0x253c00c85ab0172 0x2c4467800b1286 0x334205cc14112a2))) (q (q (w 0x192c7ef8519152e 0x1d1c15185d30b9a 0x6400589430172 0x253c0a0801b128a) (w 0x2e05888cf128e 0x27bc7a989a10a7d 0x2c05c85d30b9a 0x6c4a289510032)) (q (w 0x332a005c94f0282 0x13bc4ed401983aa 0x3dca00dcdc510d2 0x1afa058cd4905c2) (w 0xf0c25e40b99736 0xe443a2414189c6 0x10562cd8ac4872b 0x4ac0ea83b321a9)))) (q (q (q (w 0x165c17e8a9b092b 0x12543a044bd81da 0x3b425e8f7d0dda 0x12562cb82fd0946) (w 0x240a25ec1d521a9 0x10fc84484bd01ee 0x1bb43a0812b0766 0xbf410284950a72)) (q (w 0xeb44d744958b2e 0x138e73689ae897b 0x223c17e843f200d 0x125447285972112) (w 0x2a24ac5971fe6 0x2e6c7ec4387870e 0x3d4c460455991ae 0x38a437586ed0e3e))) (q (q (w 0x165c02386891536 0x69c24988d88b37 0x12542cd8493935e 0x19ae1c490888b37) (w 0x107c70990231d85 0x24c473f83ad1262 0x165c1f4859b0cd6 0x172c46b44938926)) (q (w 0x1b3c31d8a5c8b37 0x2b6c48d868f0432 0xfac18f88d7125a 0x2f3473f89e3110a) (w 0x24c481e8f930a56 0x8662498e5f092a 0x8645538f271509 0x13dc31f42198926))))) (q (q (q (q (w 0x1a3c54d8f7c8927 0x1b7c37688d11d0e 0x1f4224ac2190b2e 0x235a31dc0c512c2) (w 0xeb42cb8e131902 0xecc167463f90fa 0x18fe32f863e8cd7 0x165c31f863d135d)) (q (w 0x18fe2cb8e7c8c7b 0xac30090570bed 0x2a7c36286c31b9e 0x31bc5208d0b09a6) (w 0x19c41e8835d10fa 0x4224309863f070a 0x12542cb8047135e 0x11c0d343d18c7a))) (q (q (w 0xeaa0d3c63d07a2 0x104452143d183b6 0x4ac20d8a1a8cbf 0x1dcc2b946bf83c6) (w 0x13d470f45739f6a 0x9e0138c388d87 0xe72362cbf10e65 0x20221cecb571596)) (q (w 0x4bc3b3473380f6 0x165c1ad412f824a 0x18f23bbc273034e 0x11463bb800b08a2) (w 0x1141398f1f18c5 0x19844d38451134a 0x2e6c4d4802d11b2 0x3ed42618c028c7b)))) (q (q (q (w 0x216c3d087c702b6 0xefc3a2867d0c22 0x169431e83b3076a 0x3c7c03e8fb911f2) (w 0x19844d380450c06 0x26a44c189ab0c96 0x11444d281f71736 0x130e01688d904e6)) (q (w 0x9cc21383850e1d 0x1c1a31ec4c3005a 0x11434486250dca 0x11444d2802d11b2) (w 0x248a261c4c30c7a 0x23e2312c07d1892 0x200469a85a51b12 0x18943e287c30f3e))) (q (q (w 0xd6c26182251246 0x26ac139863d008a 0x7dc5cd89a91306 0x11444d2802d11b2) (w 0x3d54039867e86b7 0x1e7c425815b02aa 0x199c3bd870e8987 0x19fe1ad863d8016)) (q (w 0x93c01980371605 0x2a6c3a08a55042e 0x109c5cd83b3063a 0x19fc1ad800b0cce) (w 0x26cc2048b72842f 0x11444d281f714aa 0xc7619c802d11b2 0x1f9439e88571e31)))))) (q (q (q (q (q (w 0xdc1a6864d1606 0x269c12786030066 0xb4419c8b9b1352 0x89433f8217063a) (w 0xce1ad800b1b4e 0x169459e825306a9 0x19fc19c82170066 0xce01688d9044a)) (q (w 0x85e016825311b1 0xce46288b3d16e9 0x3c944d9877b0812 0x11444d281f70546) (w 0x169401688d90cce 0xd3a127c35b0016 0x20f210bcb3d042e 0x3fc4286829504c6))) (q (q (w 0xe0c5388a8d0dd2 0x199c48e877b15a2 0x1b8c714861284a7 0xd6c005824f0cce) (w 0x8c410d8878863b 0x10bc5b98cf90ff6 0x407c4d9821b9c8e 0xc1436883fd09ea)) (q (w 0x111c13180bb0d5e 0x29bc291852f08ba 0x26ac15782df0636 0x180c303891d1306) (w 0x269c2468b9b1352 0xcc12983390cce 0x269401688d903ee 0xc7454f868f08a2)))) (q (q (q (w 0x93c39e835b0016 0x24741f982168177 0xcc1298339005a 0x93c3a0835b0016) (w 0x26cc204821a842f 0x1abc36884f5203e 0x8e437b8523088e 0xb7c18d80bb000a)) (q (w 0x1cf43478217055e 0x181c48e89831356 0x12345cd89a90c06 0xce4333831d134e) (w 0x2c019824f04a6 0xb446c81f706b6 0x14a205dc451134a 0x4524887915c2))) (q (q (w 0x391c21781250ff6 0x1c4438e89b30812 0x269c301848d0176 0x2e6c4d48af91306) (w 0x269401688d903ee 0x93c129833908a2 0x2ee1ad800b0066 0x1dcc67c80f11435)) (q (w 0x102416f8fe90f9a 0x295447c89b3211a 0xecc1e083b5077e 0x369c4d380bb091a) (w 0x93c129833915f2 0x24744c189ab0066 0x26a422889a503ee 0x23641ad800b1736))))) (q (q (q (q (w 0xd2c7924033805a 0xcc4b8802d11b2 0xb418488d88177 0x2ec019897114ae) (w 0x2ee69e874e8067 0x26ca092ca5f034d 0x1c2c4de40e781ce 0x2af401b8e75180a)) (q (w 0x14ac08a81651b86 0x1c5210bc02d07b6 0x11641f1835f0ad6 0xf6c4328d1f0ce6) (w 0x16a210dc11502ca 0x39942b389a311a2 0x12bc1058057116a 0x5940a28e5502e6))) (q (q (w 0x21941ed84d1022a 0x86c2368216849f 0x85e01683db049e 0xd9a10dc29d0015) (w 0x2eec3ae425387c6 0xabe197800a853b 0x113211fc23f0015 0x319c4944305863e)) (q (w 0xc7608683448613 0x93c14f41038206 0x3462127c165022a 0x93c016431f9bd2) (w 0x240c2c189088697 0xecc468838107c6 0x160c342435593ce 0x85c1aa834a86b7)))) (q (q (q (w 0xd566f483788697 0xe0e0a181451335 0xd2e01687630695 0x1d8c49883631329) (w 0x15c220817487e7 0x1bb451782b500ba 0xe0c25286ad0eba 0x2344439870102ca)) (q (w 0x182c4988363083e 0xf8c0c687150ec6 0xad61f985d506be 0x5cc0148be10915) (w 0x119a014c1110006 0x2eec708416182c2 0x1bdc3aa844088cf 0x9141ac826f0c0e))) (q (q (w 0x81c05f8467047a 0xa42a6816102ee 0x175c15a80030222 0x21cc380816507e6) (w 0xd8c20f83e311a2 0x1d22014c7631262 0xd8c20f85df1542 0xa435988d107c6)) (q (w 0x4443b1893110e6 0x26b43768748817f 0x1c5405f8383094a 0xf8c2ea860b031a) (w 0x1acc1b1841f06be 0x1d8c49888730052 0x1d8c4988363132a 0x93c016834b042e))))))) (q (q (q (q (q (q (w 0x81c64a4029805a 0x586305891e817f 0x391c3fe86d91671 0x1bbc1a3418d885e) (w 0xadc17b8444842f 0xd54497424f883e 0x1a6435289d304b2 0x1eec27a852084df)) (q (w 0x2c137875b0d9e 0xb5411983fd1392 0x4fc12784450486 0xa42a08a4d1aca) (w 0xb340b282171346 0xd0c19b8aeb043a 0x90e0b28ae91416 0x6ca137d02b0015))) (q (q (w 0xa45758243218a 0xad686280288487 0xb36389835b1205 0xa417bd0c51381) (w 0x5940d9880e8697 0x446078029218a 0xa42a0814907e2 0xd560b281711caa)) (q (w 0x395404743598416 0x82c0b28e750746 0x22a40a4408f86b2 0x5c4014854102ca) (w 0x23c10581651caa 0x1ab462190d8811f 0xd8c439841f149a 0x24a20a4c08f0486)))) (q (q (q (w 0x5221accc671962 0xd7c0a583591aca 0x435a0a4c7470486 0x301414e43f18f76) (w 0xfc436786970c3a 0x29343568ec30f76 0xa42a08873083e 0x23c12188d106c6)) (q (w 0xd7c6b281650292 0x22e20a4cd1f0486 0x59614288fb03b2 0x39620ecc20706a9) (w 0xad44838583027e 0xecc01485411df6 0xd2c468838107c6 0x23c0ec81650292))) (q (q (w 0xa608a824307c6 0x2a041c0830015 0x20ec005408f8cce 0x40bc00541498672) (w 0x1ea40e0819e82cb 0x7662ce899c8383 0x2754594813f0291 0x3adc0168b9b0052)) (q (w 0xb481784808293 0x5260a480e91d6e 0x1f1c13d8d550c75 0x4e403a807b077a) (w 0x39344e28edb10ce 0x96432683391cee 0x1d68228681045a 0x2b0c50f86c51d2d))))) (q (q (q (q (w 0x90e5ad85588273 0xe2c55390c50059 0xa1676d882484f7 0xa761168b0b1831) (w 0x273215ac10f19c9 0x3a4005866100ea 0x52401484271652 0x2e6c13d89d713c2)) (q (w 0xb203ac38b15d2 0x437203ac0751d6e 0xaa416882390eae 0x2c19789930526) (w 0xa430389c91db6 0x320a074c07513a6 0x285c0e04149865e 0x70674b87df0fce))) (q (q (w 0x2ed40a4800b04b2 0x182c0748f530a6e 0x160c51089e712ce 0x7547c38029079e) (w 0x12bc481817301da 0x26f4288895913a6 0x1d446181750416 0x13ec2d58145017e)) (q (w 0x2912074c0630a9e 0x21f42ed800f09a6 0x3a44f290b90a6e 0x5140ba820b09f6) (w 0x21f42ed40e980ea 0x279403285030293 0x399438089e71442 0x26f428884af1206)))) (q (q (q (w 0x16ac05f88c30416 0x5140ba81d50052 0x38a4237406580ea 0x29e442c42398a6e) (w 0x4d4564427b8a22 0xb04011817f0ee6 0xf2c13d860f0c22 0x9ee32686030672)) (q (w 0x262168c7a514f5 0xb4420d809984f6 0x5fc40f427b8a22 0x4d43d88b93039e) (w 0x2bc65c8c8510ce 0x8c231827b0d3a 0x180c20d860f0c22 0x1a7404c40af8c9a))) (q (q (w 0x2bc4288add1972 0x1094326839905a2 0x9b414590dd1392 0x31433e873b172a) (w 0x279420d89d313b2 0xa428889e71442 0xf642bb825100ea 0x52426f84f50472)) (q (w 0x279c51089e500ca 0x399451787010f92 0x3401485ab01d2 0x5cc07681d50076) (w 0x14444ac84af1206 0x230c0ba820b137a 0xee0a280bf00ea 0x8e2032c2990015)))))) (q (q (q (q (q (w 0x42e429b873d09a6 0x106c2de8e3f13ca 0x291c5518c2913ce 0xa448189bd0076) (w 0x5d410584af00ea 0x1644007403b828a 0x38b45c540998b42 0x19547e086a50936)) (q (w 0x2ae43758ca4815f 0x4fc5d140bf8bae 0x100c18687d281d3 0x2bc47cb842f0866) (w 0x5ce19482dc8293 0x3bc211cc41f0891 0x2e6c4d4426d8d22 0x76c0f088c884f7))) (q (q (w 0x7a40f088da8517 0x428483888da8533 0xd2e0f4880a85a3 0xd5648181eb11c9) (w 0xd7e2cf86910729 0xe2e2c5885f13e5 0x366425c814f1a0d 0x2094022822d0672)) (q (w 0x14ac2518fbc872b 0x2e6c659846f0b1a 0x24a45cd899a8733 0x20f422c800b2152) (w 0xf66659899a8797 0x116439583991335 0xd74553899a8733 0x2fb40d686451156)))) (q (q (q (w 0x24d431f8353092a 0x11641ec846f0732 0xf2c33386c88733 0xab45cd83090d6e) (w 0x128c4cd839908b2 0xfc63a384d30992 0x1e541e58c991261 0x11641f889390732)) (q (w 0x1b4c333899a87e3 0x21341cc83cb065e 0x132426983f11ec2 0x163c00a43f189a2) (w 0x19c0468f5301be 0x1b4414b83390d56 0x364c2378663165a 0xcbc41e812d07e2))) (q (q (w 0xe6422c821f0796 0x3d8442684951052 0x17fc21d861a87e7 0x378c2e98ed50d56) (w 0xfc422c82a707e6 0x198c14b43f3892a 0x52c1e5808d065e 0x12d42378c210612)) (q (w 0x364c1f985130a3e 0xfc41cc8459043e 0x23414b83ca865f 0x1b1c5ee83090296) (w 0x364c22f892b0d76 0x11bc1cc8459043e 0x266a1f9c51f07e2 0x11bc1f984038cc2))))) (q (q (q (q (w 0xe641e543f387e2 0x10ec4a08b2c8877 0x100c22c821f1b26 0xe6441e84951052) (w 0x2bb45998de28877 0xc2410586010bfe 0x87c201843b119a 0xfcc197883708b2)) (q (w 0x11ba197c3f108de 0x1cc43bd43f187e2 0x1ca438980ed0796 0x1b9c414867d0a72) (w 0x19843838bb31256 0xe646c9845f1c9e 0x116419789130f2a 0x70c1b2439987e2))) (q (q (w 0x20a433e801507f2 0x2ecc49585990a6a 0x117c49886610732 0xacc11082a71b26) (w 0xfc422c832f0f2a 0x24e454c899a8387 0x70e22c83f10386 0x118479383950015)) (q (w 0x2e6c42081c310e2 0x88622c883d1262 0x266a153cf270015 0x23343ca832f80ea) (w 0x88622c8221072b 0x11621ccc32f1199 0x150c41b4395872a 0x2e6c85488408797)))) (q (q (q (w 0xfc64cd83950442 0xa5c198807910f5 0xe5410f8d9300ce 0x24c41f8800b0cce) (w 0xa8c49c43f388b2 0x24c41f8800b0cce 0x2124712440388b2 0x125c198881510f6)) (q (w 0x11842378477182a 0x2c3338395055a 0x24c45cd884107e2 0x16d43a383f308b2) (w 0x100c11081c310e2 0x2e6c32688408443 0x8864cd8221104a 0x211a1cac3891999))) (q (q (w 0xe54489872903ee 0xc2442086510016 0x24ac33e89311736 0x20a40e1887108b2) (w 0x364c110864b1766 0x7dc09343f188be 0xe54568891307e7 0x337c41e86510016)) (q (w 0x24dc1ac89310df2 0x2ecc41483f11272 0x11646c9845f0c96 0x88430481c310e2) (w 0x70c1f9887086b3 0x3c9c41e83951226 0x2ecc41484590612 0x117c6c982210cc2)))))))) (q (q (q (q (q (q (q (w 0x337c41e41c39736 0x19840e1800b2152 0x11645cd83091082 0x96400541c38442) (w 0xd64387877b17a2 0x337c41e84770612 0x11645cd88410cc2 0x70e4cd81c30442)) (q (w 0x1f47dc88ed1791 0x244c7c88871008a 0x88c41287950a82 0x20f2110c00b0386) (w 0x8840e18223008e 0x3c9c49842219052 0x108c67b42218442 0x1be47098925096a))) (q (q (w 0x21c2156c2b3055a 0xab441b8543034e 0x20f44988b9b1082 0x88c3ca89130442) (w 0xe52110c8290386 0xab6110899b0cce 0x64c0e1811f1871 0x11c41e80450296)) (q (w 0x21c400581c30446 0x36ca111c399092a 0x88c00a88ed07d6 0x169443b42238386) (w 0x20a415682228567 0x1d2c00542218442 0xe2419b882501ee 0x1af437b8c45067a)))) (q (q (q (w 0x70c22f86f90042 0x1c74136841f08ba 0x125443881ed0442 0x39cc00a899b1052) (w 0x11400542239052 0xacc07686be84db 0x88c41b81c30ce2 0xab6414849510e2)) (q (w 0x15dc2da847716f9 0x70c61c853d107a 0x1564111883708ba 0x88425284ab0962) (w 0x21c4156801503da 0x11a111c829092a 0x3114553883d1e4a 0x88c08f88d1067a))) (q (q (w 0x70c0a588d7055a 0x88425284b10956 0xcbc71540479052 0x129425884ab008e) (w 0x57c2ab40478442 0x30e44cd8aa70dfa 0x88422e845b0386 0x417c5aa883682bf)) (q (w 0x149c41286f904b2 0x1564817800b1316 0x117c0af883d11ae 0x129425884ab0386) (w 0x11c41388290442 0x88422e81c3162e 0x199c50683ca82bf 0x149c37c88368447))))) (q (q (q (q (w 0x15dc5d282231956 0x209c22e81c30a6e 0x235c0af884d008e 0x12c425288290ab2) (w 0x47a023c2210956 0x88e29d85370b4a 0x88422e81c3008e 0x9b2023c15f1052)) (q (w 0x337c33086670446 0x20f47c888711336 0x11740af884d008e 0x11e0e188290442) (w 0x2c8a0afcebf0015 0x13d45da405980b2 0x88e5cd8f7a8443 0x42a136c205176d))) (q (q (w 0x128c0c5410b83f6 0x35638080d48317 0x3a12156c51d0659 0x345c27f432d8842) (w 0xd6632988b0865f 0x368a1cac66d10d1 0x1a7420c439983c2 0xfc63378a608797)) (q (w 0x2c21f9c66d1b89 0x1cec26740b185ce 0x106615f8dc48807 0x1bbc1ef83a5042d) (w 0xe361c6800a842f 0xc8c00543a58e1e 0xc96192800a8647 0x2a119c2330015)))) (q (q (q (w 0x198c00543df8cca 0x110632c800a8877 0x2a22cc65d0015 0xda400543898712) (w 0xcc6198800a86d3 0x2a18dc31b0015 0x22c00542898512 0x226044800a8117)) (q (w 0x2a043c0870015 0x8f400540818102 0xa46148800a847b 0x2a131c2630015) (w 0x99c005426584ca 0x8ee11d800a84cf 0x2a120c2410015 0x1dec00542838506))) (q (q (w 0xa5614a800a88b7 0x2a149c2930015 0xa5c005429b8536 0xa5e1398b488017) (w 0x91a125c2730495 0x9cc126424784e6 0xcd61398334849b 0x2421cbc273072d)) (q (w 0x9cc1c2409184e6 0x9ce139838e870b 0x34021c7c1f709c1 0x8fc31344638af2) (w 0x189c16a824688cf 0xe1c38442d58c46 0xe1c22c82948903 0x87410f86450612)))))) (q (q (q (q (q (w 0xe7c1b5421d8296 0x1e54157821c843f 0xbe414b421d8296 0x119e21d846685f3) (w 0x266a245c08f0e1d 0x21b4412449782ca 0x11c17182d50786 0x2e6c420845f0386)) (q (w 0x125c4cd8075104e 0x2c5a252c99b0e1e 0x52c184845d0386 0x2faa184c99b1736) (w 0x3b6c420445d8df2 0x129433088251736 0x125c18480470786 0xc264cd8075104e))) (q (q (w 0xb5224bc3c31db5 0xf0c5fe42d58cc2 0x9643df8624894b 0xa9c16a8825045a) (w 0x2e6c61c884101da 0xc24426845f0386 0x1e2a258c99b095f 0x12d6140827d1a4a)) (q (w 0x2fb417e84470a6d 0xbf60e18599040a 0x12c441e812d21bd 0xc2442680f70b56) (w 0x23a267c047079e 0x210437387072152 0x21340e18b9b0a76 0x133c00a44d18612)))) (q (q (q (w 0x13444cd42fd85fa 0xc2417e885d023e 0x296a17ec4b1107a 0x19840478825045a) (w 0x266c29d86e70e0e 0x21340e1811f002a 0x47e17e88270612 0x226455d87170b4d)) (q (w 0x20444168b270fba 0xc3423b89c50c06 0x209403e8a83053a 0x1c1c3258661011e) (w 0x398c42086e70a46 0x20f43fc844f1736 0x209c02383c30962 0x3b4184884d05fa))) (q (q (w 0x70c08f85990a7e 0x2824426411f9336 0x2e6c42084770612 0xe2416a8284853b) (w 0x804487844b0766 0x27ec43d83fd0666 0x2d3442188a31c4a 0x176400a829d1422)) (q (w 0x70c02387130b6a 0x2104184884d08be 0x56258883d1736 0x20dc37c8ecd02bd) (w 0x266c5cd8841002a 0x20f4184884d104e 0x5608f88710962 0x142c2bf868316c1))))) (q (q (q (q (w 0x1dd43b984a11faa 0x3e40788af9182e 0x4cc7238e991d16 0x7dc3fc844f0672) (w 0x541e18309109a 0x2104023811f10e2 0x266c258883d1736 0x47e22d870e802b)) (q (w 0xc2442690a90c79 0x266c5cd8841002a 0xa14153883c850b 0xf6441e429d9336) (w 0x381c41b42d5850a 0x15dc1e481eb17fa 0x14ac61c8bc9095a 0x2c8441381c3008e))) (q (q (w 0xb5414e804510e2 0xa1441e8309109a 0x330a023c0151336 0x70e04d83310406) (w 0x3e40ab801d06a1 0x27645cd89ce803b 0xa761b48444850b 0x25da16ac5bd1469)) (q (w 0xbf65cd88df00ea 0xada184c3250435 0x2e321a8c3250636 0x166a1ecc9af08ee) (w 0x11a4315444f8b9e 0x8c1c9445f8d16 0x340c625828104b6 0x1f423b87810f82)))) (q (q (q (w 0x3e82011c813175a 0x144066425b8b56 0xbc123428181a2 0xbe31484dd05a6) (w 0xba129c11b04a5 0x11a017c5190d16 0x20c01d43938106 0x12b608280468077)) (q (w 0x33a2258d06700ed 0xa641e184cf880e 0x23c386838912e6 0x26fc57284d18df2) (w 0x3d4c26989b5148a 0x3b408d853708c2 0x11c47a886190b46 0x26dc37c8e650dc2))) (q (q (w 0x13862958b9b01aa 0x19343018b9909a1 0x14dc2308f53136a 0x3d4430c85a301da) (w 0x14ac5cd89b70bae 0x37608c80dc89a3 0x13ee3048a311b85 0x13ec27fca991369)) (q (w 0x248426880dd0a56 0x3762708b9b01aa 0x37408d84fb09c1 0x3764de84ff0a56) (w 0x13462d184690a7d 0x138629580d51b79 0x86a27dc0891f59 0x9045fa45038662))))))) (q (q (q (q (q (q (w 0x2b6a220c4410c0a 0xcf4574450d806a 0x14ee2368c388a4f 0x355229ec389154d) (w 0x10f413e82c500f6 0x8b476d8a6b208a 0x26452942c584b2 0x18629580611852)) (q (w 0x60403086c30bb5 0xe1c01d40618d12 0x3dd201dc0030a56 0x11b41ed4099863e) (w 0x5d41398110887b 0x8f41b3427382de 0xe14047453f8222 0x153e2958e4a8a9b))) (q (q (w 0x9a02bc0571cc9 0x14c02b40278056 0x43411f83448057 0x1c3202bca6908fe) (w 0x15ae37c8559811e 0xe361c690c51382 0x1922c6c08902ed 0x2d4a2c7c21b2052)) (q (w 0x3b6c21488670f8e 0x194412c8cfb1cee 0x26dc1c6807512e6 0xbdc27f845d1736) (w 0xe361de90c885ef 0x259217bc2f71379 0xc361868dcd1faa 0x201a043c0870a05)))) (q (q (q (w 0x102a206c40d0d3a 0x13cc45f440b9a06 0xabc1c38af48853 0xf8426585c489e7) (w 0x1c743478f2f0e7a 0xadc119821a8997 0x3a2281c26300aa 0x28646ae40e98b6e)) (q (w 0x185c368459b9b72 0xc41d0459d8d56 0x3dc5f489068b4f 0xac14945c581da) (w 0xd0c02381b704c6 0xd9c19d811d0dde 0x23441b48b8f0556 0x99480045d9855e))) (q (q (w 0x234439f45db88b2 0x3c00980468bff 0xbec05e460f8012 0xbcc13b8c290c92) (w 0x1b3a05ec5cf0906 0xcd635b8357066a 0x1b2436788d506a1 0x1846214855086af)) (q (w 0x1b4a123c037048d 0xc9621d868d064a 0x184e21d823f0c55 0x1c042e88c7d1231) (w 0x11b41d884288c2f 0x2ec42118c3905ea 0x31f4282815d008e 0x2d1476a8c810a56))))) (q (q (q (q (w 0x13f43ad8725181a 0x5762e88701091e 0x1bc4053802f0649 0x1a2c29b84dd022a) (w 0x12426d8f531d9e 0xbe5f681ff0a32 0xa1a024c65512dd 0x29e3528d7916f2)) (q (w 0x1d3217accaf1bf5 0x85c3ad4423841a 0x31f427e89570d6a 0x1c04295848f0c2e) (w 0x13f430b42178ba2 0x1744295848f0ec2 0xe1c105844c88db 0x13761c38d7c89b7))) (q (q (w 0x24009800f0029 0x3e10283188013 0xdac1c583030011 0x136c26e8bed073e) (w 0xe1c105821d0e12 0x3de2004c2af0052 0x4e46f88bd00f2 0xa52046c2630119)) (q (w 0x197c06d421d8a06 0x162c2e685fc81b7 0xdae289860e8633 0x11641578d791886) (w 0x1b3a1c5c6a51842 0x14da1cfc5190d26 0x165428c86cf09a6 0x1c943078b6d1aca)))) (q (q (q (w 0x3f2435885d10dda 0x1bfc3528c211a6e 0x140e5f6860e89a7 0x17ec289858b0c1d) (w 0x14161058f2117da 0x140e6438d690a05 0x321c64681d90c1d 0x366446e41d98416)) (q (w 0x22400a45fd91be 0xbdc4d240158106 0x2a8c711855085ef 0x1c043af87610dda) (w 0x86c04480468c37 0xfb439a831b043a 0x29a4081843b0072 0x14246a043ed847e))) (q (q (w 0x1896187860e8c3b 0x2c32313c68f0c1d 0x8cc184462983fa 0x2ae0ff80aa8613) (w 0x236a315c5d50c1d 0x1464307463b85ee 0x1bac0538ab90c7b 0x18fe61085d1194a)) (q (w 0x1a9453980bf0c1d 0x132c539860e817f 0xd0c19d464592da 0xc6c132829a8cb3) (w 0x310c05f465d88b2 0xabc35284590cc7 0x199e33d82b68ccb 0x45e08b8cc506c9)))))) (q (q (q (q (q (w 0x1bb43918bc10c1d 0x19f61a187268ce7 0x8da1cecf470739 0x3674097814f0f66) (w 0x25b4265862a825f 0xfda0a7c7011a22 0x2d6417c462b81da 0x15d431242f99eda)) (q (w 0x15d62e8870115be 0x3b543af87230c1d 0x351a312c5d10e02 0x1ab41f0467f877a) (w 0x1a0e380881b0c8a 0x1a9461080490c1d 0x1a1603c89d08093 0x25e4348c5910c1d))) (q (q (w 0x1a5e3808e1312da 0x1ace719805f0ab5 0x1ad611f843b0015 0x12142ad805f00a6) (w 0x1c006804680a7 0x3610b80078022 0x199a008c24117dd 0x3db4302891104ca)) (q (w 0x28c45844217800e 0xb645d884db0483 0x1674214843b0762 0x1d6c2cc872506a2) (w 0x185c23686ab1902 0x123c5a286970a56 0x18fa236c0070e02 0x11b4242c00708b2)))) (q (q (q (w 0x156e709860e88db 0x18622cecf531b0d 0x438a30cc52b022a 0x1e9c47d466783ee) (w 0x1aee1e183c1137e 0x354235ec3c31859 0xe1c22146c383d2 0x524250438783fa)) (q (w 0x5262d7850b0bc6 0x107663c841d1549 0x110e4028783219d 0x33bc45282e10d29) (w 0x10242dc869f0ea2 0x1a5621d89c88bc7 0x16e4284869b0bb9 0x22946d684e88d3f))) (q (q (w 0x3aaa274c84f10ce 0x43a430746c5978e 0x1b4c36586eb0d5e 0x25e4709860a8d8f) (w 0x33c2372c0070e02 0x1bc619c85af0ac2 0x2c6c1df83f50d09 0x16f427286bf14ea)) (q (w 0x3e5c5b3468583ee 0x14242f1883f0bda 0x102409e85890b72 0x29d417386848bc7) (w 0x178c260850b0fde 0x27640c9872b0de2 0x1b944f381f71332 0x1a163d388e50aee))))) (q (q (q (q (w 0x178e4cc89d90bc5 0xed4173c2e717fd 0x139453a85dd077e 0x27d2384c5bd081e) (w 0x1a24272887f0e22 0x1b944f3864d1392 0x279c24e850b0e12 0x23940fb86e50d0a)) (q (w 0x178a342c5770f4e 0x1b944f386850de2 0x7dc0c9872b0aee 0x178e15387a711ca) (w 0x7c445784c31005 0x1a1685789e68987 0x11a378c9030dca 0x1c26295810512b2))) (q (q (w 0x178e2f185770de1 0x291480f85d50c4d 0x153a313c00712da 0x178a386cadb125a) (w 0xf0c49d45e3854e 0x1c9660589e48e2b 0xf0c19c812b186d 0x160c392872783ee)) (q (w 0x36422f1c5e313ca 0x178467c47259b3e 0x2b2c40f87250246 0x1ffc401876f1096) (w 0x17860fb83c316c6 0x235a2f1c2a70bc5 0x170a0c5c0e50316 0x2d022e1c7fd0786)))) (q (q (q (w 0x302a392c22d19d6 0x29d2394c5830e4e 0x162428488211b9a 0xb9c53a4589827a) (w 0x103c24e850b0bba 0x9e44aa8678893b 0xb9c3f745dd881e 0x272432982e78bba)) (q (w 0x279c27283b5077e 0x157437289d30316 0xed424e8589093e 0x26644ec84e5077e) (w 0x16ac37289e703ee 0x178c2bb872913ca 0x194c0c589c88bbb 0x27942bb89788cf3))) (q (q (w 0x274c2ee87030e52 0x19e417345dd800e 0x12742c4849f0aba 0x16f427283bf076a) (w 0x276439485dd13ce 0x178c4e981f71332 0x114c2608b1a85cf 0x1e842b944538b12)) (q (w 0x4a4091849d900a 0x158457080bb114a 0xed434f84530e32 0x1f40fb84e5081e) (w 0x1b944f380bb8ca2 0x26644ec85770b56 0xb9c2f1872913ca 0x15dc380897888a7))))))))) (q (q (q (q (q (q (q (q (w 0x127e003872913ca 0x127c4f385bd0175 0x26644ec85e308a6 0x272205dc2e70e52) (w 0x284c7dc8225122e 0x3dc1e081f700fa 0x279c274862e85cf 0x1e7c3d086e51006)) (q (w 0x276403e865102b6 0xb9c4e981f71332 0x16042bd83c101ee 0x27942f185770176) (w 0x1e9c37840bb8e52 0x2394394857713ca 0x101c83240bb8176 0x337c330826a85cf))) (q (q (w 0x14ac5118bc9006a 0x15dc4ea80070c4e 0x2ec5cd87290bbe 0x2a9c087838488a7) (w 0x91c311449f9566 0x91e71486eb1766 0x109c2f1849f0175 0x109c24f44c18aee)) (q (w 0x2acc01a870c893f 0x139637e8b9b0a56 0x273419c82591629 0x189c66f866111fa) (w 0x3b45cc44e99a0a 0x193c5e48ab308c2 0x1304274855d8c06 0x2ec39485e30aee)))) (q (q (q (w 0x1a2412340bb88a6 0xb9c4e542478cc2 0x140c0d68bcc88a7 0x224c39241ad86a6) (w 0xd4230846f01da 0x91c2958bc91566 0x1306003908d054a 0x127e2bb849f054d)) (q (w 0x18f2274c4ff1381 0x32dc83c84ff8172 0x15ee1e18a7c8ae7 0x183a2c0c7251399) (w 0xe7a28ac5150a36 0x1c8415b86b7155a 0x105439e8839066a 0x32dc307868f0a32))) (q (q (w 0x1c4f186271736 0x17dc61f84fe866b 0x15dc272439f8ba2 0x32cc4da44ff893e) (w 0x1aec5cd89b70e4a 0x2acc076816508c2 0x109c19a451b9792 0x18042d580188b13)) (q (w 0x2e430785190bee 0x28544438713196e 0x160200cc51b0b12 0x172c23080ed1ea6) (w 0x288c5e48ab30b9e 0x6448389d70782 0x1c28d839f1736 0x15dc24f84ff02ca))))) (q (q (q (q (w 0x13142c340198176 0x4264207806b1aae 0xf0c472899913b2 0x64c0d689e50e26) (w 0x1ae00c80bb137a 0x185c28c86731949 0x174424fcc811de6 0x14ac2bb806b13ce)) (q (w 0x1ae05d8019137a 0x11b64f385d108d9 0x355a262ca49100d 0x113a27fc8c303ca) (w 0x146e61785fb0a32 0x5a406082a507ed 0x27c40e8281019a 0xcac315857a8183))) (q (q (w 0x427a195c427060e 0x27c19582810182 0xe0c27f89e5084e 0x29428c8713081e) (w 0x173c2e8844f13ce 0x146c4f283c30b56 0x2960ff85fb03fe 0x15dc05d89bd00d6)) (q (w 0x2ad44f3406b8032 0x3dc1e085ab0ba2 0x183a060c90311ca 0xc3c4f18281996e) (w 0xd544ec8f4c861f 0xcae00c806b1206 0x14ac195849f13cd 0x1ac060830f13ca)))) (q (q (q (w 0x15dc00c80bb137a 0xfde28685388657 0x1c2439086b706ad 0xd4c7c9802f0e7a) (w 0x146c2f985cb0b9e 0x1c187844f0d1e 0xc3c22784151072 0x10563a3802f884e)) (q (w 0x26f4195806b0aee 0x1dfa24fc0bb0032 0x73c021875109e2 0x65c3fd87ab1492) (w 0x41b476f80f301f6 0x27642d581db081e 0x1614195814b0782 0x1ac481849f13ca))) (q (q (w 0x147c46140438032 0x3d340ea81ef0bf2 0x26f44ec85770086 0x240c24f89e50176) (w 0x352021c01900d6 0x320428c860f1842 0x10c4f3806b9de6 0x15dc05d8019137a)) (q (w 0x22ec2888a628033 0x365c531404391ba 0x2e6c02184b905fa 0x2d4413540438dfa) (w 0x15dc2958bc9006a 0x1c3a05dc7470dfa 0x1b1a079c08f0712 0x288a0cbce290d12)))))) (q (q (q (q (q (w 0x2ee00385770176 0x17602e8cbd0191 0x3268228ad91db5 0x13920e7c3cd044d) (w 0xfa412389cd0982 0x2e6c313898113ae 0x26020f7c0190aee 0x7bc37e862702be)) (q (w 0x1e620f7c0190aee 0x43540aa872d1166 0x3d4c4ba864d0256 0x17542eb846101da) (w 0x288c5e48ab30cce 0x15dc4c0897f12ee 0x2e62113c0071736 0x275c4e682478c06))) (q (q (w 0xcdc0ea804284d7 0x31c437b81730472 0x1b0436786ad0eaa 0x431c26a82ad04d6) (w 0x337c3258a9f08de 0x2e6c5a88607049a 0x1bf40158bc908c2 0x13940838035095e)) (q (w 0x15dc5118ab301da 0x166a021c0070a56 0x14f2083c33904b2 0x2372021c2270086) (w 0x1c1c7a9864b048e 0x17542eb846101da 0x288c5e48ab30a7a 0x10c46f88d311d2)))) (q (q (q (w 0x2e6c00c857703de 0x10e00380bb0dfa 0x189c50a80dd09c9 0x15dc05d80431382) (w 0x2ee7e2897c8087 0x4ac3f9879f173d 0x411c10088c31c4e 0x376003857707d6)) (q (w 0x5ce48180f70d7d 0x25f44de81a101ba 0x37602188e50032 0x564294803d0001) (w 0x158406c801d03a2 0x1f3c561879f0f5e 0x180c3f687f31592 0x78c713812b0836))) (q (q (w 0x39fc2ed89d30b7a 0xfac2bb90ad1332 0xce464487110dc6 0x150405d89c9000e) (w 0x26f400c897d0aee 0x10ec38f81968003 0x1c73f82af1c52 0x2b0c0cc834e803b)) (q (w 0x4ac20d87ed1592 0xf607b83391c4e 0x240c4de81ed0b7a 0x10c47280dd0002) (w 0x437289e68003 0x25ea000c0430aee 0x26f205dc50914ce 0x6e206cc9e512be))))) (q (q (q (q (w 0x261404d83d72106 0x1608c80050402 0x10c472800101b1 0x13dc04e852081b3) (w 0xc9436582dd08be 0xabc1f3868d0476 0x68c11c40dd8876 0x1d543798c71056e)) (q (w 0x310c2ce88610d5a 0x182c2ea85d70d16 0x10ec06e8995083e 0x2a9206ec007055e) (w 0x435450d83bd082e 0x46609584a121ce 0xc9c46b80591ca1 0x80415680c7121e))) (q (q (w 0x22340338079201a 0x46426f850908ea 0xf9c19c812b15f2 0xabc4cc89d90572) (w 0x1660f1866513a6 0x46487383cd21a9 0x403208cc12b0942 0x22320cbc067055a)) (q (w 0x2be408c84750a12 0x6660f183390256 0x1644ca860b032e 0x15e42bf899913b2) (w 0x3744e4864d11ca 0x44f285831206 0x19944e98577137a 0x644be80d913ce)))) (q (q (q (w 0x274a02cc0070086 0x6840cc844505f2 0x239403e899913b2 0x1c4ca832907ce) (w 0x66603889c881bb 0x37647289d901ba 0x1f42ce80ed1be1 0x27640cc81e30aee)) (q (w 0x33402880908333 0xccc00282ad013e 0x141c28888c30402 0x182c2ea85d70332) (w 0x15e42bf80dd0b56 0x239402c801912fa 0x3644f385831206 0x15dc4de800113ca))) (q (q (w 0x38b462140018086 0x19444e986a5017e 0x279c02c80010c96 0x64021897d01b2) (w 0x173c1bf4001800e 0x172455240058b96 0xfdc49687868087 0x1c29580350a72)) (q (w 0x166102850280a3 0x279c02885ab0079 0x140c0358cb703aa 0x239400085771206) (w 0x400c897d00b2 0x180410284e4807b 0x32dc05c860f0a32 0x146000803d0aee))))))) (q (q (q (q (q (q (w 0x25dc4ba84b1054d 0x32cc028898111a6 0x401e8b9b073e 0x12b2000c0190aee) (w 0x14ac29c80350076 0x1460448382807b 0x2aaa048c5770079 0xd429b8f530706)) (q (w 0x38a452986ed0e3e 0x274a04fc5770d12 0x3b438484610a66 0x14ac29c80350a6e) (w 0x27c4e480010aee 0x25f400089e50122 0x115c48140918032 0x15dc4de80910b06))) (q (q (w 0x82c28140918002 0x644be8001013f 0x40b280918122 0x25d443e8f52817f) (w 0x12bc0a28aab0aba 0x2f245598035020a 0x23cc2c1897f0a56 0x52c17e86fd0aee)) (q (w 0x24403a801912e6 0x15dc22b80bf0002 0x1af476d40bf8002 0x32cc19a89750492) (w 0x1d42bb814b05fa 0x24405f857302ca 0x62bb80190002 0x10ec34481a52171)))) (q (q (q (w 0x349a00cc2af003a 0x279c380802112da 0x279200ec00702e6 0x3dc0f6801d1b0a) (w 0x23944de83391206 0x279c1fe8d12803b 0x4ac0f186bf1436 0x11bc04d8a068123)) (q (w 0x6415983e90742 0x3b42d28c891b7e 0x24204dc80d07d6 0x26f400e809b101a) (w 0x2bf474b409191ca 0x168c2c9860e8137 0xab41488c42817f 0x40342888bc4819b))) (q (q (w 0xf343e640d99186 0x71c2f340dd877a 0x78c80685110186 0x1f5418980c39186) (w 0x1e34427890f0ee2 0x1e743d083fd082e 0x286c1d983bd079a 0x276400090d502aa)) (q (w 0x41609581e3084e 0xc4c15d80dd166d 0x213c67380c3082e 0x1e845618a170f1a) (w 0x7d43cc87970f3a 0x30e09589d91186 0x3b0c35680cd0c15 0xabc487844b18e2))))) (q (q (q (q (w 0x20ba066c0070402 0x187c0c8860b01c6 0x107c1f3809d018e 0x1f5c0618201019a) (w 0x3c457c876b1726 0x408280ed01f2 0xce415784271332 0x279c33289d303c6)) (q (w 0x26f4472800712be 0x7604889e5003a 0x2464b690b90dc9 0x27942f485ab0d2d) (w 0x1e643d08349109e 0x36ea04ec0070002 0x30e2f48f550c3a 0x2014221840111e9))) (q (q (w 0x48c3ba80c3109e 0x42740ad803f00e6 0x485789e7013a 0xf040fb899913b2) (w 0x74481897d01ee 0xb5201fc9bd11ca 0x169437240c38002 0x17a40a085ee818f)) (q (w 0x1e8450f8803109e 0x1782066c7990f3e 0x17a47a384070b62 0x7dc4cc89d90002) (w 0x213a06ec0c713ca 0x27941e180dd1ada 0x25f406189e7018e 0x7143f140c3937a)))) (q (q (q (w 0x187423185e1103e 0x7dc06685e91e8e 0x74061803e81bb 0x13344f3401d91ca) (w 0x56c3d0809d109e 0x7b400e800100fa 0x240c47280f7137a 0x31c5cb89e6807f)) (q (w 0x2a941ac83f2813b 0x73c1c6872f1e8e 0x2b0c50f87c3109e 0x16e43cc879d0f42) (w 0x1f4462815b0b5e 0x68422640c38e26 0x16ac4f3899507ce 0x231406183330402))) (q (q (w 0x2744f281e301b2 0x23944cc89d90002 0x1c01f801d137a 0x5244f3409d92fa) (w 0x27942f780c70a12 0x1e840668803109e 0x1f4462815b0f3e 0x7dc4cc89d90002)) (q (w 0x744de88e5013a 0x169c237409d807e 0x2a6c7718d871912 0x30e40685a507d6) (w 0xe74334841717a9 0x287c698884f0cfe 0x4ac5fd87990f42 0x1f407880f90672)))))) (q (q (q (q (q (w 0x406189e503c6 0x25f4076899913b2 0x78c6e584cc8187 0x30e06189bc81b3) (w 0x36442781290939 0x26ea06cc1f7099a 0x4a440287731b2a 0xf0c06e8bfb109e)) (q (w 0x279c06389e5019a 0x2764000807d01b2 0x2792063c1f71332 0x31c06140cd9f56) (w 0xfc04e80f901e2 0x7600e89bd11ca 0x35a45d090050c01 0x3a5a01fc20d131e))) (q (q (w 0x2761e780f7161e 0xada061c007083d 0x1c43940c7800e 0x3760038c7081b3) (w 0x3352071c00707c1 0x1c4414105800e 0x4a60038c588247 0x33220a0c0070955)) (q (w 0x1c0db4149800e 0x6460038d5882e7 0x151a0ccc007094d 0x1c2b441a3800e) (w 0x6de0038e2c834b 0x31da0dcc00712ad 0x1c5ef41c5800e 0x73e003908c838f)))) (q (q (q (w 0x820e8c0071935 0x1c73f4021800e 0x89e0038f2283df 0x6c211cc0071519) (w 0x1c36041b1800e 0x38600380e08477 0x25e2123c0071329 0x1c0c0424d800e)) (q (w 0x9ae003889e8303 0x288a148c0070595 0x1c14342ad800e 0xace0038aac850f) (w 0xad215bc00707c9 0x1c39c42b5800e 0xb7600384028597 0x93a057c007015d))) (q (q (w 0x1c1f6424f800e 0xc9600384ca8627 0xd42193c0070901 0x1c10e4329800e) (w 0x29e00380a6843b 0x18fa195c00706ad 0x1c2ec4335800e 0x18600380608693)) (q (w 0x19121a7c0070845 0x1c0a74351800e 0x1e0038682829f 0x11b21abc12b0139) (w 0x3dc1e7809b0e26 0x12544f280011206 0x164472801d12fa 0x240a02cc97d003a))))) (q (q (q (q (w 0x140c0ea820506ae 0x25f424a89e511ca 0x239402c807d003a 0x2c24060855480b3) (w 0x16400e852b1f26 0x165c002830e86af 0x2ff21acc01d000b 0x240c1e083550002)) (q (w 0x74236837f80b2 0xd661ac838993ca 0x3e4c7c885971e15 0xd641c4801d06ae) (w 0xd66389809a86af 0x225a0d6c1ad0039 0x1ac4f38b5d1322 0x239400e80010b32))) (q (q (w 0x6b44f280590786 0xc3a1abc357035b 0x7402c85970182 0x2d14090809c8183) (w 0x3044f2837f13ce 0x16400e890306aa 0x6b4472835700fa 0x1660708046803b)) (q (w 0x2766f280350e11 0x153c06a88eb0705 0x14ea060c7010a56 0x8c464840e18226) (w 0x1fcc42987af1fda 0x94446183790fda 0x5dc0908293040e 0x2af427d8461006e)))) (q (q (q (w 0x19346e18c39002e 0x27242de841b04d6 0xec01e80192172 0x26644ec8a51055e) (w 0x14ac19c897d1206 0x11a44e44017803a 0x44e2d080c90a6e 0x106c7ba8b9d0fe5)) (q (w 0x154c11086ce835b 0xe0c2148a410cae 0x3840c0868904d6 0x3dd482f89c900c2) (w 0x5c08988d70836 0x274c4de897d10fa 0x5e00e852b0e8e 0x5c030cc2313c9))) (q (q (w 0x30200bc9bd1206 0x74048897d0076 0x70201dc01713ce 0x14ac0008dbd01da) (w 0x2444f283cf01aa 0x96448189bd03ba 0x5c4f389d30076 0x1b4411084a8802f)) (q (w 0xf485c86a70906 0x25f400e8459055e 0x240c33289e700c2 0x27201dc9bd12fa) (w 0x226a01ec52b2172 0xdcc3f68ac3032a 0x11840ee841b1592 0x12a40908c390b56)))))))) (q (q (q (q (q (q (w 0xf42418aab04d6 0x25644f386791392 0x14ac048887d0316 0x1c0c19c8903003a) (w 0x62c0708058807b 0x19a202cc52b12b2 0x3702030c097012a 0x344367816909ae)) (q (w 0x300a04ac2070a3a 0x30a030c07b00c2 0x112c22686cf05b2 0x230c103851d012a) (w 0x24c0bd817d00c2 0x26644ec8aef033e 0x1f9c3d487e50f86 0xc044f383cf2182))) (q (q (w 0x1860ee8339045a 0x183c03080ed1b79 0x1a940db8d5b14e6 0x2724116830113ce) (w 0x74000852b00b2 0x279419c89bd1206 0x25f400b803b007a 0x27cc10f4017937a)) (q (w 0x25f404f80168077 0x2443424017803a 0x3cda030c903007b 0x1ff407d87171a62) (w 0x2dc409d813504ba 0x3d9c56a89ed099e 0x26644ec8001080e 0x24e0f883390782)))) (q (q (q (w 0x240c049806113c9 0x165c0174061802e 0x11b2017c01d0aea 0x276401789e518fe) (w 0x185a049c0171206 0x279463f89e702ba 0x240c4ec852b005e 0x1844de8017084e)) (q (w 0x26f2017c01d13a6 0xf600b8903007a 0x391c09089671b79 0x14ac20384cf01da) (w 0x3d344f383390782 0x26f40f889d913ca 0xf600b803d1206 0x76c5fe40618126))) (q (q (w 0x40f435380bc8127 0x5c2ba89e7082a 0x256017801d007a 0x18b400b827500c1) (w 0x25604a89e5005e 0x1ec18884e71391 0xcd4461864b0caa 0xbc04a89e71b92)) (q (w 0x5c1e0803d00c2 0x5200bc903003a 0xbe0ba81710202 0x50c1c180150c51) (w 0x1c544f24015805e 0x64c00e814b0f4e 0x52017c1e9002e 0x29fc00e801703fa))))) (q (q (q (q (w 0x564be801d0296 0x9643d38b5f13c9 0x5c00e833913a6 0x28c0c8403d802a) (w 0xac430581430706 0x7f4087852b1866 0x25f401e89e70e02 0x33201ec017003a)) (q (w 0x279c00b801d0f4e 0x26f4017803c80c3 0x2b84287841c805f 0x200c34d8a491096) (w 0xc4463d82790ff6 0xf620785bd03d2 0x2560f482591dd9 0x146c4f283c306b1))) (q (q (w 0x3b47758f152006 0x5c0ff800102de 0x167c28d4097803a 0x70c1c18096813b) (w 0x12940f288c30116 0x2744f280150002 0x25e00b801d03fe 0x7400b81d9005d)) (q (w 0x25f42cc80a4813b 0x7400b802f013a 0x25e04b89e6805f 0x310a04ec5bd02d5) (w 0x3d040b08ac70522 0x18400a409f8d4a 0x7a4203801e80c3 0x18404f89e50786)))) (q (q (q (w 0x116400b81930296 0x744de80150672 0x1e9c00b4015805e 0x3c5c25a401f803a) (w 0x287c1b9894d0242 0x1fd43e3878310a6 0x106c28888a5113a 0x194c1168b4b143a)) (q (w 0x29cc46b40618672 0x14ac3528d5b1866 0x27c03089e6813f 0x408780591392) (w 0x5c0fe802f13b2 0x25f400f89e5003a 0x198a00fc9bd002a 0x170a030c1b70d4a))) (q (q (w 0x27e1e186531522 0x1e9c02c89e51392 0x26f40178017003a 0x25a00ac015003e) (w 0x7e00a802f090a 0xbcc32482fb052d 0x1a9c24185cf1852 0x25f400f80a52006)) (q (w 0x5c00e801503b2 0x11845954015805e 0x954058827e802f 0x4e40a69016803b) (w 0x1c4c25284090136 0x27200fc3c30672 0x514555402f8836 0xe6c4e540978282)))))) (q (q (q (q (w 0x5204dcb9b13aa 0x9c410d409d854e 0x3dc3a540a3852a 0x2752052d0cd11fe) (w 0x270c052818f00e2 0x19845cd89cf05fa 0x21ac1dd40a58672 0x23f42d080f70c1e)) (q (w 0x1f40c784e510fa 0xce437e88dd1396 0x2c600a852b013a 0x1efc04d85c50e95) (w 0x2f612c833900ee 0x16842fe886b0c1d 0x2f447380c910fa 0x14ac37e8b9b0162))) (q (q (w 0x2c604e8259002a 0x96419c8b5f1399 0x341c1d3874a817b 0x96419c807d0f7e) (w 0xf2c16240c1845a 0x23a476d8713077a 0x2f4822866d0182 0x198432580a50162)) (q (w 0x5466f809d002a 0x26d403b89c0814b 0x17c4120890c80ef 0x14ac281820509ca) (w 0x26dc03b88da8163 0x337c3308b9b0162 0x1de04e8015014a 0x1dc052c385154d)))) (q (q (q (w 0x156a03bc09d002a 0x1c44e140bd92da 0x28c43704071939e 0x3542958dc31bca) (w 0x41c03840c19736 0x3d72038cb9b0136 0x1c446f88dd1b06 0x35405e80c101da)) (q (w 0x1bf45cd8aa716a2 0x1c600a8077013a 0x2c44db839b1369 0x2a9a04dca991736) (w 0x1744146861b0872 0x26c46d40b19736 0x27400a80710162 0x5404e80a500ee))) (w 0xe3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429167669),(2,139103590686935),(3,1148557008570081332),(4,9408974508405980078120),(5,8560081975006121230376),(6,77077507516134642893127732),(7,1013431975707943069),(8,8449315930624192716840),(9,10331212592764192342038),(10,16644759605),(11,59543433975687565199802376),(12,1139547060536090664),(13,4259615214474626482376950595803867541219426348),(14,7748766923128263027132948168384520),(15,63473291565763289216884761),(16,1148557009710751933),(17,8539151965799054203319869654769689),(18,128450877253388956818538501),(19,14429528197),(20,12953264180),(21,135254359744647),(22,14362550358),(23,4685909894468984897558),(25,139104932773974),(26,14765670533),(28,86321931657268),(29,9372081001566594891829),(30,172881056756109266926182807578849527013393),(31,1117016417075994769),(32,3468379734760782635015),(33,2576128491667399616550149602787372),(34,8412152194057900466201),(35,9798992004),(36,1148544913942257870),(37,13209201878897367883817),(38,1139537709519003701),(39,129659876868988179732037639),(40,9150553418602596343848),(41,40878406091895764278397132244477444136),(43,689132116713570344),(44,1117019716550582425),(46,69520577152638178315796614),(48,1148545463832207553),(50,8560118003803140194344),(52,239478005721006349672821270983615739864671376789094404),(53,140202833838295),(55,32038674262801896899411984),(56,118207701057589),(58,16711688345),(64,79723788034088),(65,84121834545192),(67,8560118002702353473576),(68,84121834528808),(69,84122371432488),(70,52896666505286962776145960),(71,16712015912),(72,140204713115863),(73,4686035995257544867869),(74,4612149942519683522601),(75,74356870952121120821756036),(76,31435871780650793260458025),(79,4612140935320428781609),(81,70126183868681498664402984),(83,1148555909259911376),(85,8301863581822665949236),(87,1148544913942167745),(91,4422080338314117699579800034803847),(92,136904298946775),(93,38387896242242555669504032),(94,140204712870103),(95,14832746653),(96,9408960999257841795220),(97,140200686117036),(98,67),(99,12483674284),(106,140203169374423),(108,106115557081140),(109,8377402782224397094634918892609561),(110,106115557081245),(111,37780887443024900887068680),(112,125908511039621),(113,139100905914420),(114,127008962699471),(115,117656200593472),(116,227055661408294),(121,16711688232),(126,1033125766064871882756),(127,6957178486075989373994572802785346),(129,828752501658509364),(130,1148553159809417388),(132,10000425012),(133,707149264204210309),(134,12013690932),(136,84122639835188),(138,10268876852),(139,66497856856305024539598900),(140,20771337592410081520240224394729955334),(141,10537312308),(142,10000310324),(143,136904767340584),(145,140204712927380),(146,1148557008301686998),(147,562997786539630624),(148,9408708775686396182673),(151,49183545462248624122910700248628387861),(152,9408979014198187712577),(155,1788117074863382532),(156,15385530382123178360885),(158,307041169708493860410606764060),(164,1148553160883183793),(167,1148557007630352436),(169,10330847735215691055112),(175,136905708019752),(178,16711360552),(185,1139548157161881652),(192,139103590424753),(193,47525620721578902731620965680362438670),(194,1108007568822427783),(196,12987070831176628543513),(197,1117019716550607063),(198,37782916652445147639054358),(200,1148553159809441964),(203,9150508404596956930057),(204,828760199649271860),(205,11806335077677747380245),(208,1116994422614433833),(209,1148524020200898612),(210,1148557006153965620),(211,139103523578070),(212,1121531562716307508),(214,38387195238943405411475488),(216,127557309030589),(217,17047003262),(219,140203236270257),(220,109411407282228),(226,8301904129064263073949),(227,140204712976577),(228,10551758312384275628054),(231,139102986289309),(232,1148557009912078527),(233,3468379719917845553172),(247,139102986444974),(250,1261061223655587857),(266,38387896273771601955635238),(267,77078097838974297084166184),(268,139103321989173),(269,8560118009300698333224),(270,574460400068223070638363279400),(272,136354408931537),(273,136904097587406),(275,139104999555229),(277,2213847995569993334804),(281,95118829191208),(282,51177306242105847302383458256748167174),(283,6004316231099598000573751083728900),(284,139102986289204),(285,1148553160547639473),(286,90718635196456),(287,125905154768936),(289,8449622215535994978406),(290,125905155432500),(291,1148539965200146604),(292,138555177050236),(293,1026915284114505769),(294,1148557009710989532),(295,631424986975937236881731158188),(297,869295894159401012),(299,314468810091766570104551317524),(301,8227639708527095914504),(304,93702598165043754723098630),(305,96218475716648),(306,127005338427432),(307,127004801294376),(308,9076843046387410395271),(310,9187491964739139117108),(311,1121531562514907176),(313,614076293828537355352895692841),(314,4686036000755102949417),(315,123709957546129),(317,136903559790678),(320,1013430877068910796),(321,91820295004200),(322,876646),(323,77078282337941882249027756),(324,97317853143080),(325,85772108046369),(327,4612122919274396745760),(329,6789194543930004275240),(330,8560118009300832780328),(332,123155503390753),(333,8560118009300832550952),(334,7121298999746991915048),(335,7932946729590055813172),(337,17114800360),(339,16711868456),(341,1112492474402897972),(342,136904097628375),(343,12953460776),(345,12483698833),(346,123707407442073),(347,1139516820946157620),(350,108202661339683947062591529),(352,3969679664935341329451999059053977205815590958),(356,1121532105357336601),(357,77078356160950272977076413),(358,1116978478018699361),(359,391848905736101913),(360,1008892088639037473),(362,572010485164548121),(365,130302598029444),(366,76473118375285377283366964),(369,136901614051380),(370,175926222905361),(371,463926291318874153),(372,252559717614711136174987067396),(375,1720444885033271343),(378,32522225002338045732422784296418543331418143268889),(379,123159664861280),(380,1148544913941979177),(382,136896043286552),(385,140202833731744),(386,869298094524981408),(388,8560118007649551155240),(389,13134644787616005505101),(390,122112945239820544485171238),(393,1031410636598706216),(396,1148541614736146592),(397,11879702568),(398,828752501322965044),(399,11474343244840013709353),(401,106114751766568),(402,1148557009710850100),(403,9408708769087514419240),(404,12483698728),(405,74962182529262065777508538),(406,1148524020469530799),(407,9408979023550479794228),(408,11879456808),(413,846777896962129972),(414,136902151184436),(415,562985691508899862),(417,12550823988),(418,828760198978109492),(419,846777896961998900),(420,9335020881330796134440),(421,123154966519841),(423,9408852893623250985012),(424,9408979023553499947060),(425,139103322169492),(426,1116978479695929377),(429,572025880340865053),(430,103916265185332),(431,1139534412393979956),(432,76473265985273361249894452),(433,106115557072948),(434,846774597487591476),(435,846777896022474804),(436,106115287646248),(437,123709689569484),(438,584376917884796147473044504628),(439,124825649627337670324174911),(445,103916399468596),(446,139100906020916),(448,138548733771828),(449,1117010915356762244),(450,864792843481686057),(451,58337681405927364815429672),(453,1148544913673560104),(455,8052730660229118212312928069328921),(456,139100905775156),(457,689131016531509288),(458,4021840609816753848364),(459,1116998273120534569),(460,175926222913561),(465,828746453270700084),(466,136904768167976),(468,139102315061401),(469,391848905266167837),(470,17047683159),(471,138546787024920),(472,1135037413527888044),(488,47833118318621),(489,19949194611137382822494212),(490,869295894763405364),(492,12618689956779578343449),(493,118210654576692),(494,1139511872674177076),(495,136904835899432),(497,106115556941876),(503,1022418281489924148),(504,33551455035463848864268334),(505,32946918338680239438708780),(506,423374100778622995),(509,990910128676118580),(517,119998505633616957727252489),(518,14093884498193162969135),(521,75263528346716224453156889),(524,269902968788186869195566759985),(534,114859759342613973703311405),(538,11806479192864682352657),(539,123709823656081),(541,15638241320),(542,1031442522436575284),(544,127008962027560),(547,14161658060),(551,1117016417613045964),(552,139104932864214),(553,76170738909522232567308329),(554,1022576859608056048777880059908),(556,15638257704),(557,136901613223976),(558,140204443902004),(559,127558718431396),(561,1585335794821455904),(562,77078245480472634096861318),(563,1031448572635545640),(565,68916889231285581740482612),(572,188022797295623),(574,139101979516980),(575,15302025268),(578,1148544913673740328),(580,8781695131860396802182),(581,16711614504),(582,3726481021159518445573),(583,135254830145734),(585,9076843046387410673871),(586,16980385985),(587,4612149944718706778153),(588,136353803935839),(589,1148544913942167758),(592,15053020595190753755202),(596,127008492937414),(601,7674714813513627435144),(603,1139548159778988084),(605,4612122915424361234461),(606,17047683286),(607,170428664791065),(609,2576128492270977033099029749374996),(610,1860056473481887806),(611,1139537714687459534),(616,125907839983764),(617,1148544913673560254),(620,1148541614803247264),(621,8301904131263286157352),(622,8301904132362797785128),(624,77078319195396833528742036),(625,12618689956779578343446),(628,1121519460974100576),(630,227055661408321),(633,1139516819134160936),(636,62569032400989367489888392),(641,15101255840),(642,123709957873817),(650,123709689569425),(659,140204444229684),(662,15237582622516415488022),(664,1108009218089869447),(669,125908510998661),(671,6936804518167793008680),(673,4685936918815998222361),(677,9298203973621449850991),(678,9187527992986066681909),(679,1108011966599970950),(684,136905707946024),(689,20937876489859058136802284616439480328),(690,126035128804232467466305562),(693,140204444155944),(694,140203236450511),(696,11437553330685716373529),(698,140204712927447),(710,6789122479188067000360),(711,70126183868674899044253736),(718,8449599697538193670292),(735,1540300897656692758),(749,1108012517094187048),(754,4612122919274396909628),(757,436899747228794905),(767,1139548160517480500),(771,15436906723),(773,1148554259388358860),(774,7261414630130764430353781572075586),(775,14631420108),(776,74357645769419814023585968),(777,1062975419294580776),(778,153935990169608),(779,9408875429215654789326),(780,118211258556468),(786,1148541614467678398),(792,9335160511064878801074),(794,56630687711273),(795,1002816059063645395572853194758),(796,255044967753962747923567861785),(797,123159664394264),(801,1044962121573064870),(803,68010194789996373361197108),(811,131406069620886),(812,846779546632224820),(813,4612122911576070422557),(814,1040432680737505320),(815,170430141259829),(818,1148544913002471464),(821,851228162691342361),(824,16979828788),(826,3726634151795065528361),(827,4685909891719199367193),(829,9408947487359112798260),(830,9076816018191838306356),(835,3468379716619109343251),(840,139103053660364),(842,136355079028776),(847,4685936918815461326880),(848,1648378493358686254),(849,1648386740299874350),(852,38552297669042826323946995117030670361),(856,1148544913673674942),(857,609136020754357694537387008135),(858,8449401510561984184360),(860,2924897),(861,67707778687474452799135797),(862,864776898751209525),(865,105563586043937),(866,29318849481628409024135188),(879,1139548159443738676),(893,4685968447312864198697),(898,3579082729298825060374),(906,4611978781542372835352),(915,563003284097769497),(921,31434469665955660219809809),(922,842263300809064500),(944,140203706269886),(945,136903627317300),(947,1751936540138848260),(948,170432825442329),(949,14499438108649850052614),(950,257511175503594338563137994769),(951,3449113),(953,1823994134176776196),(954,1842008532686258180),(956,76473634951686081421729844),(958,1769972931565568044),(961,3547445),(962,1860056471401144358),(967,1139534415212519476),(968,188022797295635),(969,292754868647698440),(973,391848904930566152),(975,3514649),(976,3547417),(979,139102650605721),(983,3514655),(984,3547423),(986,1008928926910300366),(987,1148557009912447198),(993,3481897),(997,14942340130748496445506),(998,1783483730447679532),(1004,128107198849172),(1008,29319919505397767626555414),(1012,1139536063272288388),(1018,3547447),(1019,12987079838376621506589),(1026,3547457),(1027,1720444885033402430),(1034,3481929),(1036,38387453493361539474243616),(1037,140204712960188),(1038,7563957791726800871560),(1045,15237582613719651172374),(1047,1148539965200187542),(1049,3800421137435886690326),(1053,463918593730748438),(1061,3514721),(1065,3416421),(1066,11363649245956354228265),(1073,3481959),(1074,120960708714548),(1086,2072795),(1088,940906369503238031822543355964),(1090,139103322128532),(1092,391848905266298909),(1096,1116978477883990077),(1104,1139536614906896436),(1110,1121523861571182644),(1122,29319919527894322736472084),(1125,125357547167876),(1128,139101174472756),(1130,1117020816129425449),(1137,507587455961990950708201242668),(1144,1134989028707237940),(1146,11806353092076257116189),(1147,170430141308978),(1154,1603336998251470853),(1160,127008962355252),(1162,423386198091046937),(1163,139103724937380),(1165,16980254925),(1169,1333122117302255641),(1171,15053034108739421585474),(1177,7932928701997742448692),(1196,1040449725516685447),(1197,77078282130749906077515828),(1198,32038969419713175794016260),(1199,572025878662783001),(1201,38386973855493774584840214),(1205,14698127508),(1206,140204712845519),(1219,9408979010356273111092),(1220,1108007568822427798),(1222,68009752126687048956575768),(1227,188022595969049),(1229,136349240836228),(1251,89464348029149190027550728),(1263,4685936918815998222377),(1265,139103322202327),(1270,175926223011869),(1272,4686035998007800373273),(1273,17047216301),(1275,2892057),(1276,1860034479557951510),(1278,227057674985566),(1279,1148555360443310255),(1280,28412966809682178847457300),(1281,28412966809682178847457288),(1282,436896997308571656),(1284,1540284404713701401),(1287,1148536116574019782),(1288,3383639),(1290,138555176222816),(1291,3383607),(1293,2287634973514098982932),(1294,210015244755041),(1295,3416445),(1298,170428664692761),(1299,1117016417613095127),(1300,139100570230836),(1301,631423777755149879750130040884),(1302,46525130010742826557751474642319720452),(1304,10201784453),(1307,3468379716618840866835),(1309,53332488675393),(1310,232759023736076107084845989908),(1311,16846127252),(1312,139104060407956),(1313,170430141284405),(1315,1148539965200285846),(1316,3383679),(1317,4686035995259021279292),(1319,31133049881308641494245398),(1320,101715093749800),(1321,139104798736604),(1322,140204712886460),(1327,140204712960220),(1330,38388006895683750760792096),(1332,101715093651496),(1334,463926293466636326),(1343,101709120864280),(1347,4686035992508765798425),(1348,1261029338288168967),(1351,115465033918153988346748953),(1353,227053312294950),(1354,136905774579798),(1356,17114800357),(1357,139103590645948),(1358,139104060145843),(1359,130307430326404),(1362,262470492037476332793191841836),(1363,16711868600),(1364,103366442246196),(1365,1108003719927685270),(1367,1044961019980455988),(1368,1261061224729354262),(1369,14765711508),(1371,123709487816756),(1374,115458989695109),(1375,1396172512890789910),(1377,3416373),(1380,3468267136524231065622),(1381,193520556695584),(1382,153933574250504),(1383,1261025489527685125),(1385,9298230997419579277477),(1387,125356339265668),(1390,3383655),(1392,1720444883154198590),(1393,1139541563179573456),(1394,3800484181234002862121),(1395,1585320400987480096),(1400,11806488200064071442464),(1401,63169953166600872457928726),(1403,26296534932603932594405401),(1404,463898251557543943),(1405,309514329740850458243520241686),(1407,14020097521897922011165),(1408,125354258882692),(1410,1855518784765788192),(1411,4685765761686709780512),(1416,468430991934038023),(1417,846777896962039860),(1422,31435650392705809076453384),(1424,136903627644980),(1426,4686022485557972975654),(1431,1720444885033271361),(1434,37783433305410893599178784),(1435,169328817643556),(1437,1026936177587101844),(1442,140202833797270),(1446,3514711),(1447,2810167),(1451,58488567378209363114481932416573603872),(1452,140203236565127),(1458,9408974512256620175567),(1460,29319919527907518889558048),(1461,479138343962291101425352928635105040498720),(1463,869291495843684413),(1464,4612235510912603635741),(1467,13154541620),(1469,1135037413527748797),(1471,423386198426787893),(1473,123709756219444),(1474,37783433354935644885319712),(1475,31435871731111196553953302),(1476,3468379737511440990233),(1479,103365100068916),(1485,2040039),(1488,136354543149262),(1489,1860038328989302806),(1491,4686035995257544638493),(1492,1139534415682314385),(1493,37782510824074424638218265),(1495,1044961022799355956),(1497,1139538264443338916),(1500,10367633169960086642720),(1502,3579060207452397240342),(1503,1860056471401144342),(1504,1040455223410835663),(1508,14765711556),(1509,1396172513494769689),(1510,139103322169532),(1511,572025878663102529),(1512,3837386685926659637273),(1513,10330568530181004402708),(1514,2287567419519688425480),(1515,257506036793998641153001570312),(1516,124809335308436),(1517,12987070831177568067609),(1521,1108003719121936531),(1526,15101173920),(1529,99140034721629315506159624),(1530,1044961022799282309),(1531,120958628175924),(1532,71939646587759314225987749),(1533,1261030437799796758),(1534,4686035995257544867872),(1535,4095636594410358423596),(1536,120960373202996),(1538,1112490274037334068),(1545,123709822853153),(1547,436896997912608790),(1549,463926292795367465),(1550,752170965148639282),(1552,140203236532443),(1554,16912449632),(1557,1585320401457348685),(1560,2398355981898344538134),(1562,31132238211055851418157078),(1564,14430011540),(1566,391848905736077344),(1568,1261055728781828104),(1571,571992889354297352),(1574,1540300898461999129),(1577,8265109703064537825376),(1579,846777896961876020),(1581,1121486477437599796),(1582,38387896273771601955659817),(1583,1261037034399776773),(1586,5571209478324951072800),(1588,1585320401457225760),(1590,1108009218089869510),(1591,139103322013844),(1594,124825501864201457617780740),(1597,1441187619047546897),(1598,1148541614467727495),(1603,123709488226464),(1605,38387896273750158592942105),(1607,16711360564),(1609,9076870067985173766183),(1611,828750302635278469),(1617,9408911461310067622054),(1618,140204511650014),(1623,1603336999258103813),(1625,16711983319),(1626,123709823361169),(1630,126457864577158),(1631,14362534021),(1635,1612345298226176038),(1641,1720444885033214017),(1643,31435023095294520595759112),(1644,9298194909239468957721),(1645,15975551421770813849608),(1646,572004985794273305),(1647,16712007895),(1648,136904768676024),(1649,170430141308966),(1654,11843278096073809510436),(1659,1148557009710866622),(1660,1787965337627713540),(1662,10330361346456203501573),(1670,767549120781034768296862334980),(1671,170428463259667),(1674,589329584920166268652518318088),(1676,13208337187768711561257),(1678,1148545463832068262),(1687,7896071240446439505981),(1695,1265559328745046038),(1701,1265581320588238870),(1703,4685936888025981329416),(1705,1396172513696170031),(1707,38387896201692564689485856),(1709,1148544913002610895),(1712,2398355973651537510408),(1713,170427591024662),(1715,9408911461309530554439),(1717,3579078225696647258134),(1719,572025878662881309),(1722,13208337187768912715823),(1723,314468205850118609733897420808),(1724,1148545463832150192),(1727,8032705751221024315005588545470493),(1728,13134550210374026240036),(1729,1391668916484743209),(1735,11806488233050628382752),(1737,108312969494662),(1738,1441220604597854240),(1741,421967749342159459622477478531062644752388),(1744,123708212748441),(1746,122113314174702018139258909),(1751,1585320401457242144),(1758,9298167939327006572692),(1761,125358419640452),(1770,257511175503540295367743766536),(1772,1144037465621504206),(1774,9076798001593969737874),(1775,38388006895682650913603616),(1776,4686035998005988163613),(1778,1026940575902449812),(1780,2941239),(1781,122408425186410819356295234),(1782,119688342092277903713206338),(1785,1765480330611507246),(1796,1540282755445891091),(1801,17114833101),(1803,3800322035702082773000),(1806,77078319204407881946759340),(1810,1585320401456799761),(1811,170432825565209),(1812,139105000005852),(1831,16711983288),(1832,1148538315932745878),(1836,309514329740872988338164072470),(1848,140204712624285),(1849,140204712665245),(1857,1148557009912316094),(1861,4612122917624860639254),(1864,123709823385745),(1865,175926223011865),(1867,169328817643540),(1868,3210003713942310035476),(1872,4686035998004109066262),(1875,170430141308981),(1876,10330568523584135995417),(1877,10330613566177009647636),(1879,1860038328989499417),(1881,3210003713942310068249),(1886,193520556818449),(1890,1013431976714281105),(1892,175928370536496),(1894,463924093771915289),(1895,125909182554260),(1898,140202833731774),(1901,463926290983329833),(1907,69824827408437),(1908,1135030266232430748),(1911,1139548160517439645),(1917,139652338819167),(1926,1139547610292166804),(1945,29319661214925547374821384),(1949,292756518317850649),(1955,1585335794821341216),(1956,14905541226988472623148),(1959,136905774579814),(1961,125908712800453),(1962,1585320400316006429),(1965,1387164214124421140),(1967,9371981886633818791961),(1970,170978420686877),(1972,1396163717401845785),(1973,7748321630426986422324),(1978,1396172513494868009),(1982,1139536065151516876),(1985,20771337592410081520240230993746149422),(1990,1013431975908999325),(1992,139103322169540),(1993,139103322169477),(1997,2535563670948496279326200072478766),(1998,999917328803684502),(2000,3468379737510031597576),(2001,4685864846377076596744),(2005,572025878662881333),(2009,1585388571379499040),(2015,423386195876323335),(2016,140203236565190),(2021,11806208965891655467037),(2026,1819512527936544812),(2032,139104932896993),(2036,14905446628856040955950),(2039,66497856775238581576958099),(2042,9408965512753544028359),(2045,11363649248705133297709),(2047,1035951066040311847),(2053,1116984526607818884),(2054,136349105725449),(2061,9298280535363259711612),(2064,1148557008704381135),(2065,1148554259522642124),(2066,1261043631469543441),(2070,7121271971552091701391),(2074,154487222706229),(2079,1117024113858846924),(2081,125908243038405),(2084,136904834859108),(2085,1139547607807819828),(2086,3210026231941050900497),(2088,16980385952),(2090,423386198090915860),(2103,4685896368825353682976),(2110,2150098845719558013830939430526982),(2115,9150274191577006022788),(2116,139104932864184),(2117,29318849481636657039179805),(2119,1044949476652220591),(2124,136349642924065),(2128,702645111263600673),(2129,1035911479930707992),(2130,1148557008704413871),(2132,56630687637529),(2135,572010483352510493),(2137,3468379734762661847065),(2142,11807060257823269552153),(2144,1387164214594281513),(2146,1040471),(2147,125358352932996),(2149,2150158270771006118245676664365097),(2150,8486204919017993150497),(2157,1261055726365909000),(2160,463922444504670261),(2163,15089733919008555704326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733369 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9a03bcaab1bc9 0x1c42138cdf0a9a 0x12c4ba4071802a 0x337c3e188630cc2) (w 0x96420d83710fe2 0x5945cd89770672 0x2c92025c0751302 0x16ac23880990daa)) (q (w 0x96419c85550aae 0x26e13a89d48133 0x23f204ed0af11fd 0xed41e08863057a) (w 0x3dd458387f1077e 0x27419c840904b2 0xb9c4e6409d83d2 0x337c330809d13ae))) (q (q (w 0x2762958b9b0752 0x29604d81e90359 0x2944eb809513d1 0x5940258b9b013a) (w 0x58c0b380768097 0x2e465985030e16 0x26203bc52b0dfa 0x43044da80e118a6)) (q (w 0x1aec7ba87ed1586 0x26dc4b98651081e 0x2e6c29580771382 0x12c0b280750dfa) (w 0x11842388ae48097 0x43c59d8c39141e 0x25d45cd89770a56 0x360c1a6409980ea)))) (q (q (q (w 0x8b419c80990d7a 0x1d44bb897512fe 0x27c4e140999736 0x114a04fc9d5013b) (w 0x23c04c809f012a 0x35454c8cdf017a 0x25ca04acb9b0096 0x28544db84e9092e)) (q (w 0x1d1c03a80bd00ee 0x2540b28b9b01aa 0x400a80710096 0x5607b822a8003) (w 0x305c25090e71479 0x2dbc74b404b9f7e 0x1e643cb8ac313f2 0x27dc712407182ae))) (q (q (w 0x78c754407783ea 0x25600089af11ca 0x89411886950015 0x366c4f283cd166e) (w 0x97403380f11ce6 0x55462f89e704a2 0x3b9c32f8b89140a 0x4b44ec89990672)) (q (w 0x11dc2db88e503c6 0x25f41578001135e 0x1e0c76680951206 0xf6441a87f50f42) (w 0x26bc2db88e513a6 0x28dc17440958002 0x78c0968a1b03a6 0x15fc08c40998b6e))))) (q (q (q (q (w 0x28244cb85e708e6 0x9843f98b4d1096 0x123404c876b0f72 0x2bc6bc89c90a0e) (w 0xce44af8fbf13ce 0x78c09689d91332 0x279431685b711ca 0xabc00089af009a)) (q (w 0x26604a845912fa 0x1e5c5618a1701b5 0x2645fd809f8f32 0x276404a804d13ca) (w 0x26bc47281e3025a 0xf3c00a40958002 0x3b440a8bf2802b 0x40340ac80710f3a))) (q (q (w 0x3e3476284470a0e 0x279c2cc84d9001e 0x240c10284771dce 0x44d7812d002a) (w 0x25f4472849513ca 0x96a007c095137a 0x279c0079023032e 0x5448184771dce)) (q (w 0x279400089af025a 0x25f404a89bd092a 0x166421b400f91ca 0x26bc09680151206) (w 0x25f424a89e50002 0x239400781df1186 0xabc4e98095137a 0xbc40c1400f92fa)))) (q (q (q (w 0x1e8c43786a10542 0x265c7048753026e 0x1ebc5a688a518be 0x3abc3f987f50f2e) (w 0x5420d8e2708e6 0x171c389812d1dce 0x18b41c589e700e3 0x239400089af001e)) (q (w 0x2544de849513ca 0x10840e2400f92fa 0x240c4f384d3036e 0x42a400a807113a6) (w 0x44d7812d0342 0x26f424a89e511ca 0x3e007897d012a 0x1b2c369891b207d))) (q (q (w 0xbb4059401590fa 0x4f42b081cb039a 0x266460b870518d2 0x12a04ac5b713b2) (w 0x2541e18e8b18d2 0x1dac3d888430f12 0x280441a8a1100f2 0x42cc5048a051f7e)) (q (w 0x274c23b812d0b6e 0x44d789d91332 0x239400789bd03ee 0x39642bf804a812b) (w 0x26bc4ec89990266 0x3c1e181f7051e 0x27942db88e50002 0x44d78095009a)))))) (q (q (q (q (q (w 0x4944f3404b937a 0x279402585970b8e 0x42f204ac001135e 0x1dcc16f90231fd2) (w 0x2ea41018331103a 0x1cc07881cf100a 0x240c41a8067201a 0xf647df8a031402)) (q (w 0x266484c812d2166 0x165c472800f13b2 0x1344e984770096 0x25400089af13ca) (w 0x1f484c8fa08133 0x274c23b80950132 0x3c4d789e5009a 0x3aca026c8e50002))) (q (q (w 0x44d7890306aa 0x3c02683c311ca 0x239481a8c40812b 0x26600089af001e) (w 0x23940008a87135d 0x3e007804d0786 0x80c40e90231f19 0xcc400789e7012a)) (q (w 0x19c806807d0a3e 0x3e472804b0132 0x2952025c0010931 0x33a026c5a50cd6) (w 0x141c0458207205a 0x3af42f681ef1186 0x20ac4b188430aee 0x240c0ee85b7055e)))) (q (q (q (w 0x25f4528841b09e6 0x256000800f135e 0x1f84431850b0c19 0x305c23b8d6b1062) (w 0x2664d7899909c6 0x2544f381c713a6 0x16dc4e4890303ba 0x25f4007801909e6)) (q (w 0x26ba04ac001135e 0x2e1a052c001218a 0x138a058c33904b2 0x2afc3f98b4d0096) (w 0x2944f381c713a6 0x25f400089e5012a 0x13ac61583f08097 0x138c2a485bf05de))) (q (q (w 0x2844524852d1096 0x160c57f888b112a 0x26bc4f385b51332 0x2b4c10d40b38002) (w 0xabc22c86a5015e 0x112c16b80c2817b 0x230c10381290966 0x210c2f385070a22)) (q (w 0x2f44e984e31422 0x1a9444040bd855e 0x15144e986d708b2 0x210c50f8a1109c6) (w 0x230c28885e7108a 0x77405980bd0116 0xabc395800f0b06 0x2ce00089af0b6e))))) (q (q (q (q (w 0x2f65a688a31439 0x3741338fef1335 0x116432e829b197e 0xabc05e84e313a6) (w 0x7f4087816d0b6e 0x6d427c40bd935e 0x79c1fe88c3070e 0x15dc05f8ddf1496)) (q (w 0x2f64d782af017a 0xfc2064c2af064d 0x11dc524852d05de 0x305c3f088430afe) (w 0x79c75e85e5166a 0x33638985b70a22 0x334461808b0179 0x2cc48180c913ce))) (q (q (w 0x3c00089af1332 0x12c4be800f14a2 0x9441fe8d668097 0x28445d18a430a92) (w 0x272442a87df142e 0x20ec4e980af0d4a 0xeb400089af0672 0x2ce00089af0b6e)) (q (w 0x2c205ec0010979 0x44d784770ca2 0x25f4059804a8163 0x12e00089af027e) (w 0x44d7813f0129 0x274c09f80b0812b 0x26bc4f281c7012a 0x25605e897d0002)))) (q (q (q (w 0x11e42a2890501f9 0x214c5a68f5b0f22 0xdcc3f687f31586 0x2bc22489c907fa) (w 0x4fc05889d3036e 0x7f406483390b6e 0x2f404a83cf1206 0x3c0a58001135e)) (q (w 0x12e02583b312fa 0x30f2042c085210d 0x26bc2d28a550766 0xf44093890313ca) (w 0xce400089af017a 0x12e02581e90096 0x2564de8a510569 0x2c62e0817f0ac9))) (q (q (w 0x136c24a803b09b9 0x12c4de800f055e 0x3c24a800912fa 0x2544be804b137a) (w 0x408a004c04b001e 0xee2fd86010992 0x2400083d1135d 0x334c01d89e6812b)) (q (w 0x279475387f5114a 0x7fc2cc8da120a2 0x44d780951206 0x2402589bd001e) (w 0x166401d8da08013 0x82482688c28077 0x26f40078001135e 0x141204ac0090096))))))) (q (q (q (q (q (q (w 0x2ce1058bed2046 0xc4481182771185 0x26bc04a888917da 0x2cc4be80090002) (w 0x26007804b137a 0x2448181ff0075 0x26f400780a513ce 0x173428a40098096)) (q (w 0x9da007c5fb0c02 0xee1048bed2046 0x12e4f2849512f9 0x23a204ac13305f9) (w 0x236203ac98100ea 0xcc4d840a5805a 0x15fc2858b1c8167 0x32619c8634817b))) (q (q (w 0x24000841312e1 0x8e01187fe819b 0x2400080f312e1 0x2ee2dc80ba819f) (w 0x240598fab019d 0x304c59740d18002 0x15dc3fe889d085e 0x1b9c204801f0272)) (q (w 0x1c4c06889a50e0e 0x2405983c3011e 0x1c1a00fc001019e 0x24047801f152a) (w 0x269a066c0cd003f 0x26a41c28e4f1db6 0xf0c00080091736 0x52c00f80cd084e)))) (q (q (q (w 0x7e00080090166 0x3b9a066c2a50145 0x4cc50d40cf88ee 0x36e079800881a3) (w 0x25dc15180cf1301 0x23c00f8b9b01b6 0x31344db40db8012 0x1fd44528a8f1736)) (q (w 0x7c2b887f3169a 0x39c206ec00901b6 0x30c457b88ff0766 0x27544eb81f7080e) (w 0x4cc0048b9b136e 0x3bec50040e1803e 0x11dc00089c103ee 0x36c00f813301c2))) (q (q (w 0x1c8c471860e81e7 0x1d7c35582b913ba 0x16cc3b081051d06 0xffc20285ab0b5a) (w 0x7dc0688a0107fa 0x7c0998009018a 0x285402688fa81a3 0x293c23b80f301a2)) (q (w 0x36c00f813301c2 0x1bac5d9404d8012 0xdbc3ef40d19c52 0x3444e6864d1ff6) (w 0x3fa43518af71faa 0x305c873877310ea 0x7dc2d2863915f2 0x27840d989c1120e))))) (q (q (q (q (w 0xce4004808f13d2 0x7c0998a4f08ee 0x3de07880f901b6 0x7c4808fe9059d) (w 0x16ac57986d081f7 0x89c12686ad0636 0x2be43b980fb0b4a 0xce404781f70c72)) (q (w 0x7c0998a4f08ee 0x3ee38e800901b6 0x93407ec5ab16fd 0x11dc07d88fb0b4a) (w 0x36c00f8133149e 0x28542db8b7e81f7 0x3e407880f701f6 0x38423b80c5009a))) (q (q (w 0x36c00f800901ba 0x1be407b80f2809b 0x37407080c5009a 0x3a62026c0db0012) (w 0x3761e1814b0532 0xc52070c72701b5 0x409411a8cc704ba 0x1e5c3ef88630856)) (q (w 0x3da44fc87f10ff6 0x2be423b81331faa 0xaec21540f38672 0x285c56187fb069a) (w 0x3cc25f84070fda 0x2be43b587730fae 0x26e407880f90672 0x37407089b70532)))) (q (q (q (w 0x2e6c00f80c50296 0x13406d83c30012 0x9343558690809b 0x37670986f90f6e) (w 0x1a24383859714a5 0x240478001034e 0x1c4c09c87ec81c3 0x231a078c3c30ae2)) (q (w 0x3a640ea81f31d22 0x241c2cc853901da 0x1b9c0788f4f149e 0x2404787070546) (w 0x36c1e1801f0266 0x177c00480e1142a 0x11543cb404d809a 0x25412b8bfb01f2))) (q (q (w 0x1340048b9b139e 0x3b3400f85b5018a 0x36e0f1801f009a 0x2e6c4db821912ed) (w 0x13400f90a90012 0x3840388cd881c3 0x245cd801f01b6 0x7c02690a9009a)) (q (w 0x26dc844809a80e3 0x19dc0a58427070a 0x2e6c00f804d00e2 0x11dc7d140db8012) (w 0x1c400f807d01b6 0x1ed452a4071809a 0x74406e802119ee 0x273c04f804c8043)))))) (q (q (q (q (q (w 0x27e0048b9b003e 0x2540108cd91562 0x44bb89d71e9e 0x1c402680091736) (w 0x7c76685df003e 0x3c0094021809a 0x23fc04f8599040a 0x2544db833901be)) (q (w 0x1c40a5897713ae 0x840708cd900fa 0x1340048b9b003e 0x3e026801f2152) (w 0x42a40048f4f0e15 0x52c0078427070a 0x3e038804d003e 0x23ca009c51d0c1d))) (q (q (w 0x33c03a401f83ae 0x400780a505fa 0x43144eb40218012 0x3bec00490e11736) (w 0x400780a50042 0x2406482fc8043 0x136000800f014a 0x237a038ca7f0ad5)) (q (w 0x1d60478b9b074a 0x3c05280fd01b9 0x1c5204ac0090002 0x25447381e90756) (w 0x4052807508ee 0x23c1d2800f00e2 0x134038c0090042 0x36042b0813c80eb)))) (q (q (q (w 0x13b451d8ac910a2 0x422c09f84df03d2 0x21f420385ab0c1e 0x3144ea8e1301ba) (w 0x405289cf00ea 0x412411683390c96 0x1be45cd800f0e0e 0x25603880090042)) (q (w 0x25204fcb01008d 0x845cd8a99013a 0x8603880750012 0x400780c90149) (w 0x275a010c0710042 0x1c60048b9b0136 0xa8c23b8ee711d1 0x2e6c0b2808f11be))) (q (q (w 0x24000800f014a 0x242288a1480eb 0x256000800f0c76 0x29402680c900e1) (w 0x2543958001001e 0x270a038c02100ea 0x2940048b9b0cea 0xf0c0648001001e)) (q (w 0x240d3804d142a 0x4007863b014a 0x840388a9900ea 0xcc414a40018012) (w 0xdaa004c251118e 0x36bc3e5400f8a32 0x867aa87f71bd6 0x173c308404d83e2))))) (q (q (q (q (w 0x131a038c60f16f6 0x1684348407581ca 0x126c17c86b0812b 0x174c0538ca48137) (w 0x2212024c0490a26 0x11a04ecc6f2086 0xc64307407f80fe 0x147c053c30317da)) (q (w 0xfbc5d940c98412 0x411f843b14d2 0x15c6028096819f 0x14ac08a823f14d2) (w 0x11a04bc001087a 0x1c0c4ac848317c6 0x37e000876281b7 0x1b341838ced1d91))) (q (q (w 0x8943ec88c30a2e 0xf141db8365007a 0x27642de906f0766 0x40f8865104b2) (w 0x25f44e9852b018a 0xe0c55586570dd2 0x1c06f890313ce 0x1e9c01481150d12)) (q (w 0x25406d80970aee 0x4295843d10ca 0x406f878f137a 0x3bba01ec0010702) (w 0x33a070c0010722 0x2bc2067c001022a 0xedc4278bff100a 0x20642f484df078a)))) (q (q (q (w 0x7c42bb809516d2 0x3ce0008c8e81e3 0x4314079813113cd 0x40844e940f7805a) (w 0x4fc20389e71066 0x2744428523218a 0x33c07b82f71e1a 0x276000802d022a)) (q (w 0xf404e904b12f9 0xf600080290702 0x31c04ec0010cf9 0x3942ed84671ea6) (w 0x438186051222 0x85c29786a8819f 0x3f0437f843b0882 0x11a07bc00116b2))) (q (q (w 0x86c02a88f1063a 0x10ec1578aaf052a 0x25fc0008369047e 0x1d0c29a836480ab) (w 0x1de403a40f98002 0x1d600086890e06 0x3ee2d28a3f01c1 0x411f80010691)) (q (w 0x422d826e81fb 0x41603e8c468203 0x402083ccb313c9 0xf447281018dfa) (w 0x2b847aa8a2c821f 0x3d4524876f1096 0x1fec3ff880301de 0x240c1d988f50986)))))))) (q (q (q (q (q (q (q (w 0x1bcc34f80e101f2 0x184c5d989d30dd6 0x1024344843b019e 0x8fc4ec897d03ee) (w 0x1c4f38001018a 0x14ea070c0010202 0x38408740f9823a 0x38608380fd020e)) (q (w 0x384002c0051379 0x2392070c1070202 0x353a07ec03d1966 0x3f44be81f700fa) (w 0x1d44e9800713ce 0x1400080e1020e 0x353a002ccb3020e 0x19c44e9890303da))) (q (q (w 0x1f4003807513ce 0x23940008495137a 0x140708107007a 0x1600080051642) (w 0x8fc2a1891713a5 0x10ec06840078002 0x26f42cb8001047e 0x26bc01e88e5000e)) (q (w 0xca2003c9e5000a 0x10ec40d801506fa 0x279c4f280010d12 0x3ea003c97d000e) (w 0x355a03ac0010236 0x1f3483e8f490e36 0x3f2c578815b0c6e 0x35fc42788050f42)))) (q (q (q (w 0x16d47df838f0d0e 0x7dc03e899913b2 0x42a485289d281a3 0x3444f3881b01c6) (w 0x434480751206 0x144d7803d11ca 0x346003897d13ca 0xc1c4e980230865)) (q (w 0x2b8c367864b0caa 0xd847a985130d5e 0xd541d986ed0e3e 0x228454d8e290472) (w 0x23944cc86090d12 0x25f400289af007a 0x3444de8597000e 0x1f62003c00113ca))) (q (q (w 0x7b41b688c501da 0x240c37586ed0b6a 0x2a7400a857713ce 0x2a6c40d80750bfe) (w 0x26f446886890302 0x1c00c8001092a 0xf447289e5135e 0x150c80d4007800a)) (q (w 0x116c50a8b9b13aa 0x1405980550002 0x3b34003803d11ce 0x2e6c4ea80050166) (w 0x1c01e88e7142a 0x661ef811e802b 0x277c46940238002 0x3f84387863b067a))))) (q (q (q (q (w 0x8c5cd88df0cc2 0x1c01e80b30002 0x25202ac005002a 0x297c06e82cb0a02) (w 0x1be434486611036 0xf402a88e900eb 0x1a02ac015000e 0x352c5fd40d18046)) (q (w 0x26da06ec5b50266 0x412c16880dd2152 0x19843878671067a 0x3440008fe11736) (w 0x140598055007a 0x3d7a01ec015000e 0xf45cd802300ea 0x1c059801500aa))) (q (q (w 0x159c0c24005800a 0x3014081860f008e 0x29a404b8865087a 0x117c4728007822a) (w 0x1a00ac23f0876 0x292003c001047e 0x1a00ac001002a 0x232003c0010c32)) (q (w 0xa54051821b041a 0x10ec1578503155e 0xda4003823f019e 0x2ebc1fc40078002) (w 0xd0c000843b0626 0x29a41f78367068a 0x8fc002872b022a 0x5686280148047)))) (q (q (q (w 0x3ac0fc80851185 0x6bc0d58bfd02de 0x2aac37483650766 0x3dac4328115017e) (w 0x2ff201ec0010a56 0x3e7202ac3c903e2 0x1f6431086c90442 0x15448180bf007a)) (q (w 0x96432882150d32 0x1c4c1c1805913a6 0xf6c4328409022a 0x142958f6b087a) (w 0x25f400a802d0002 0x240c1e48092802b 0x21942bb89bd156e 0x540168001000a))) (q (q (w 0x8941b2401592fa 0x431400a403d866e 0xa4472401591ca 0x8a00ac001002a) (w 0xdda011c0010052 0x291a02ac9f91926 0x186421e860b0706 0x16600080a50a56)) (q (w 0x365457390cb0861 0x3a2c3fd884318d2 0xbdc27685b703d2 0x101c09f8541018a) (w 0x31ec01d88c280eb 0xee000802912fa 0x338c12c809b13a5 0x150401d87fb142e)))))) (q (q (q (q (q (w 0x25f403a89e7080e 0x400289d90052 0x41228bf48077 0x279c01d8058810b) (w 0x2c200ac0150046 0x2392011c5250afa 0x4241a24015802a 0xda4129403b821a)) (q (w 0x407c40598002 0x24e0958014811b 0xf4c35a83411839 0x554567806700da) (w 0x314002809302b2 0x1cd4194801503ee 0x411f89030236 0x363c2168b6a812f))) (q (q (w 0x200c427840d15c2 0x1e7c3d08a1f1492 0x31404b87990f2e 0x7dc05d840913b2) (w 0x1406789d30e26 0x3d1c7cd4097802a 0x213c2068ae1085e 0x1e7c3d08a491006)) (q (w 0x2c638980bb0f2e 0x1c4c2048b71012d 0xb3204bc9bd000a 0x1404b897d00b2) (w 0x25e000823f137a 0x34c4cd80530d65 0x40341e980110d6a 0x554567806700da)))) (q (q (q (w 0x14ac00a80c502b2 0x46c39a8329019e 0x46000823f1206 0x118c565825d1f05) (w 0x3d1c0628a251d26 0x285c401884f03ee 0x443cb879f0f42 0x274c4ec8093067e)) (q (w 0x117c3058701019e 0x7dc002823f0876 0x2892008c001002a 0x5412880539eca) (w 0x1ad205dc0050792 0x4033900d0662 0x7dc049815881a3 0x5400880bb01a2))) (q (q (w 0xffc20283948127 0x213c39b88f51e8e 0x1e845dc8a1f1006 0xf2404987990f3e) (w 0x18240fb80110b06 0x642008c015000a 0x25f41b482af019a 0x279c380860b0022)) (q (w 0x10ec22f80cf012e 0x4600089bd047e 0x3b416182c70049 0x6c3ba80d108c2) (w 0x94412f8bc90a72 0x15dc2be8585124e 0x4ac5fe818d06ee 0x200450b8a491a1e))))) (q (q (q (q (w 0x355c34d869d0ff6 0x1c4c2048c8b085e 0x14ac4ec80c50c12 0xf2400a814b06aa) (w 0x240c002800712fa 0x33c4e98011156e 0x2e3a003c001135e 0x123c4cd8cbd0362)) (q (w 0x279c312870118fa 0x117c067844f000e 0x234295823f0876 0x1e00089af0022) (w 0xfd47df807307a5 0x3142db8a0520aa 0x464de800103ee 0x56405e8bb91549))) (q (q (w 0x2f44128825d01a2 0x3a2c19f89d9018a 0x11dc09981f7182e 0x1a415f87368037) (w 0x213c4228805143e 0x124407781890cb6 0x3140ac8acf1d56 0x160c09981f7067e)) (q (w 0x3d1c1f940258792 0x2ee450f884f0e6e 0x6c01287990f42 0x11dc00885830792) (w 0x31430480f713a6 0x279c213854113b2 0x1460b8e8b13e2 0x54003813303ee)))) (q (q (q (w 0x401d4011937a 0x86c80582948037 0x6c21d82af155e 0x25f4000823f06d2) (w 0x4092008c011004b 0x3b1446184071a7e 0x166486289e72046 0x27e4582403b8266)) (q (w 0x4cc01d889100d3 0x1423b814b2132 0x117c2038015000e 0x4008843b047e) (w 0x274c02483ac8077 0x44003843b0076 0x34345a7840a800f 0x56456781550f9a))) (q (q (w 0x27e40348797078e 0x11dc099833f018a 0x1e00380248023 0x61c0638269008d) (w 0x2fc2ce81bb013a 0x214488811b07c6 0x1c0c07286050caa 0x3d1c6f540258002)) (q (w 0x285c3c2884b061a 0x56c09787bd0f8a 0x19446bb80b117aa 0x7dc03e80c504b2) (w 0x385a01dc0010812 0x26f40fb800700fa 0x1260008015156e 0x1244e9896b0315))))))) (q (q (q (q (q (q (w 0x248a024c0010236 0x285c3e18375007a 0x412c87970f3a 0x1f409581e302b2) (w 0xf8c55b89bd0236 0x1da01ec0011206 0x230c4f3812b0b7a 0x9432a820100c2)) (q (w 0x1244be803d13a6 0x240c55b89bd000e 0xfea012c001002a 0x1e84230884f1f66) (w 0x4ac0f1815919ae 0x7b479d403d8002 0x37b45ed404984b2 0x33e43e2884b1e8e))) (q (q (w 0x3140ad8cfd025e 0x194412c81ed00fa 0x1f6c18b40618002 0x17bc01082bb0a22) (w 0x213c00e892304fe 0x1e8456e8a490f86 0x1f406287970f3a 0x76328825903da)) (q (w 0x1f400e806102b1 0x37ca00ec58303da 0x3464319877d08ea 0xdd449186dd0576) (w 0x104450b8add0f86 0x2f5c3cb879d082e 0x740958acd17aa 0x276400286090092)))) (q (q (q (w 0x5401281ed00fa 0x76003865104b2 0xbe439185d50ec9 0x86381818b0d4a) (w 0x9400281930599 0x844f34049935e 0x1c00e89d30092 0x10645c2401d935e)) (q (w 0x375427785850abe 0x102462e8bfd20de 0x96406283c903d6 0x11ec02740218e26) (w 0x8dc3d98767015a 0x1e7c0a880ef01ea 0x1da43f887f30f86 0x140c46181d50256))) (q (q (w 0x96403e80c5007e 0x844be80010ca2 0x126328807d13b2 0x6c5c7843f072d) (w 0x1fc43e18923044a 0x29c76a83fd06ee 0x32f400082590296 0x185c2478121028e)) (q (w 0x1c042e88b4518fa 0x1824316804913ce 0x1c00a814b000a 0x744de80250a56) (w 0x6e46364025935e 0x2e8412185390a62 0x944e987031782 0x26bc295801d137a))))) (q (q (q (q (w 0xa1c5fc401d8002 0x1aa4232801b16ee 0x3f0417c83970926 0x279c05786ff16b2) (w 0x19543538085218a 0x42a44e986051222 0x13444b5860f000e 0x52c00e85410bbe)) (q (w 0x96000811b002a 0x150404d8cdd13cd 0x42a44e98025137a 0x1260038015003a) (w 0x1b442b786a70c1d 0x2a4199851f1d8a 0xf8c1028647037e 0x1954042804912fa))) (q (q (w 0x42a44e986051222 0x16640038015003a 0x46c01289bd1d9e 0x431400e40258002) (w 0x6e44ad84648093 0x2d647e082f9072e 0x1244f380af0dfe 0x42a44e985410296)) (q (w 0x940038015003a 0x41a740078002 0x766598006802b 0x19bc62e4025814a) (w 0xee38986510076 0x660008019000d 0x166438386e71801 0x8447c803b134a)))) (q (q (q (w 0x2a644d9807d0ca2 0x26ac00286090cc2 0x40038b9b1352 0x16012801d0032) (w 0x744b8833d0e1d 0x400280070cc2 0x27042938972800b 0x4314002401d8002)) (q (w 0x23a40d988ac8043 0x400386611532 0x2a647af40258042 0x8400c80071736) (w 0x163a002c005004a 0x31a003c0470112 0xf7413180e30cb2 0x4041821b00ca))) (q (q (w 0x19413280e28033 0x11c00380890a7e 0x1e00081030032 0x660f8804d1b49) (w 0x10bc3fd86d91525 0x860f883c916e2 0x446c802912e1 0x41bd8658804b)) (q (w 0x25dc7a781a88077 0xcea024c0011736 0x41a2404d8002 0x1860008346809f) (w 0xd8a032c0010679 0x41b240858002 0x24e0008366811b 0x42204bc0010235)))))) (q (q (q (q (q (w 0x4088409b8002 0x2a6000835c813b 0xd0a056c0010239 0x41be40af8002) (w 0x2ee00088d08163 0x36205ec0010721 0x41ea40cd8002 0x34600083da819f)) (q (w 0x256a06cc00101c5 0x41fd40dd8002 0x38e000846a81c3 0x11f2072c00102e5) (w 0x423f40eb8002 0x3d600083d281df 0x662022c0010089 0x419740f78002))) (q (q (w 0x3ee00081a281f3 0x69207ec00118ad 0x436f41018002 0x41e00088648207) (w 0x24ca084c0011159 0x4338410d8002 0x446000904a821f 0x12da089c0010555)) (q (w 0x44c341198002 0x4760008ab68237 0x3daa08fc0011625 0x459041258002) (w 0x4a60008aa8824f 0xe8a096c00104d9 0x414f412f8002 0x4d600083ae8263)))) (q (q (q (w 0x28a209bc001056d 0x43c741398002 0x4f60008b828277 0xb8a0a0c0011455) (w 0x401c41438002 0x45600081148073 0xf8a0a3c00117ed 0x462d414d8002)) (q (w 0x56e000867a82af 0x30120aec00105b9 0x422d41618002 0xa6000802882c7) (w 0xda20b2c00114d1 0x41af41678002 0x5ae000823c82d3 0x149a0b6c0010465))) (q (q (w 0x422e41738002 0x5f6000832482f7 0xa720bfc0010a7d 0x405541818002) (w 0x60e00083088157 0x15a0c2c0010439 0x40a740578002 0x36000800c829f)) (q (w 0x45a0c3c00106a1 0x430c41178002 0x5bc085807e8003 0x794399407f8072) (w 0x52c14c87928217 0x62612c807d02df 0x1e4a082c2590209 0x30d20c5c14b2132))))) (q (q (q (q (w 0x4ac6b0418d860e 0x63e03e8259080e 0x1820c8d0a9135d 0x2bc0634195829a) (w 0x239409388d2832f 0x67e13d89ae8333 0x7fc055805102e1 0x4a01cc1650072)) (q (w 0x572009c0cb0a2e 0x1ba4109808d0a2e 0xc46a854f04e6 0x370c01380d1006e) (w 0x4542958107012a 0x141c0174027800a 0x63484780e4805f 0x57404686ef015e))) (q (q (w 0x23542bb8407005e 0x9c09080050c5a 0x59404a8dc3006e 0x1b0c08a810701a2) (w 0xbe002862d0a56 0x84c35785170655 0x5dc06c80b10e76 0x14ac6e1812f02fe)) (q (w 0x140838095022a 0x5dc28b821280a3 0x2354098812f02ba 0x14401381451b86) (w 0x14ac08a8107012a 0x2f3c4be4027800a 0x1694055c13500a3 0x25f2065c1070aee)))) (q (q (q (w 0x3c4481402f805e 0x123c2d58165080e 0x41c04a84830e06 0x2ac017897d13a6) (w 0x239408385770196 0x5fc0d78176805f 0x4542958dc3025e 0x142055c005020e)) (q (w 0x14609a81070aee 0x13d436782b30425 0x12a4058873b02ee 0x1a9c2418131025e) (w 0x254013895901b6 0x45408380510752 0x29401788e50a56 0x1b407a4027937a))) (q (q (w 0x2b3c0aa819d07ea 0x1e5c74982d50c2a 0x4ac2de8bbf0ff6 0x9c4be80c503ee) (w 0x3f41254027937a 0x26c0568046805f 0x2b40b5804e80a3 0x32e0b280aa8137)) (q (w 0x14057802f0075 0xc8c0b68292805f 0xabc0c0403b82ce 0x5ac04940db8176) (w 0x652049c047015a 0x4a404940ad812e 0x6f40b588ca8127 0x15dc04b805901c2))))))))) (q (q (q (q (q (q (q (w 0x106c7508a6502f2 0x23940f185bd0256 0x26f4002814d0052 0x1ae47a340e193ca) (w 0x38416640e58616 0x26f402289bd13ca 0x9c01488e5135e 0x3c608780e1800a)) (q (w 0x16842c88517016d 0xb6c00940b7812a 0x40c3a282ff0e3e 0xc04080b703de) (w 0x59c05d809313e6 0x4dc10880db055e 0x3840b380290e8e 0x239402280f1004e))) (q (q (w 0x140138029137a 0x2d5a013c2a70007 0x212c03083371aa6 0xecc1dc83c70fea) (w 0x2cbc6ab88a51146 0x7dc4d5898302c6 0x10240cf80b30e26 0x25c2de802d11b2)) (q (w 0x18601389710006 0x23e48508d2f1bc1 0x9c4b880b3005a 0x2692030c00300c2) (w 0x1860308003054e 0x2de1568ee90445 0x1429580971b85 0x2b41ad88f88177)))) (q (q (q (w 0x1840b1815f0dd2 0xc05989a50e26 0x35bc4644027804e 0x18602288d3026a) (w 0x2a9c00181431461 0x25c05d8b3b1556 0x14001852b0dfa 0x41c7748dd88167)) (q (w 0x9c3a380b700c2 0x1fa2030c0050006 0x14e45e480350152 0x6205bc0050a56) (w 0x1fcc50b884b0ff6 0x254555812106ee 0x23242048259016e 0x31446988e111be))) (q (q (w 0x14ac37e8b9b008a 0x184385800501be 0xc37e80270166 0xdda00cc003024e) (w 0x15440908471063e 0xa030c2590aaa 0x6244db409581be 0x25446d80031736)) (q (w 0x49c013801912e6 0x11446c40038006 0xc4d28027005a 0x2bc08f4003800a) (w 0x19740c180d9018e 0x65c07b401988b2 0x9e22c865d0306 0x3aba001d0c50005))))) (q (q (q (q (w 0x5ac56b402d87fa 0x59c02c8097015a 0x41f45e94095800a 0x1a4588879704ba) (w 0x11dc32689f917a2 0x4ec00140af8266 0xd4c0548bcc8167 0x237406f89c88153)) (q (w 0x25d205bc005134e 0x49c4e18163020a 0x2dc4e48b9b154e 0x2de8628005134e) (w 0xad205dc1630915 0x325c1c940e182ca 0x2cc09a40f182ea 0x2ff42bb81068167))) (q (q (w 0x47448183c903b6 0x2ce05980df0006 0x2e42cf80eb0501 0xc0548aa68173) (w 0x80c643898c8153 0x16ac03040eb8a3e 0xa2c1e4906f0a56 0x42c45380eb1192)) (q (w 0x96420480a90492 0x2ec46f864b0c06 0x23945cd86fd19be 0x2dc00180a50166) (w 0x2144f9818080c3 0x14ac0778ddc8153 0x37c4be40b3800a 0x18401281990052)))) (q (q (q (w 0x53418281c4804b 0x1861578167040a 0x2d4529802b0025 0x1354028820f0636) (w 0x3df443e80d9153e 0x3e441a985970a06 0x14ac08e8bcd1f26 0x309424a814b000a)) (q (w 0x92c02640df8bbe 0x2e4377839701fa 0x125405e81690232 0xc84009404d800a) (w 0x83c529802b016a 0x36454f84d500a2 0xd4c2cb85031efa 0x14ac5e68f931f22))) (q (q (w 0x13424a800513c6 0x52c2ef8c2501be 0x26ba015c0250006 0x177c612802b0066) (w 0x474001402b8006 0x1a0417580428067 0x322c6ab85850afa 0x2ff4021cb8500a6)) (q (w 0xcfc01989030792 0x940a590990256 0x276406280b70e26 0x2572026c4090056) (w 0x1a642624053938e 0x431c0a886cf0f2e 0x14e40a380ed153e 0x2d6002852b1792)))))) (q (q (q (q (q (w 0x201c6e18cdb1149 0x1b3c37486990136 0x289c1d885f50166 0x4ac395814b016a) (w 0xc281852b0836 0x59c01f900d000a 0x75c3a382af0152 0xfe00180611206)) (q (w 0x17dc3cb85ab13f9 0xd407690c702a2 0x14ac0958bc90a72 0x1bea01ac0050006) (w 0x2f044e988d50a96 0xd42ca8ba10bea 0x14ac20d807d0e56 0x14001850303aa))) (q (q (w 0x1344be80b7007e 0xd201fc0250056 0x140c05985f100fa 0x1bf401580250296) (w 0xd601f80030176 0xcc01a828b003d 0xfc09380250296 0x2e9c19f8042803f)) (q (w 0x4ac0eb87130792 0x2ec4d740338836 0x166465a4035803e 0xd461a8311116e) (w 0x67c012800303c2 0x109201ac41b003e 0x4b418280cf005e 0x194102814d00c2)))) (q (q (q (w 0x1d1c095803512e2 0x7c00189af004a 0x894076804e8007 0x1f0c3cf827d02a2) (w 0x1f437487f10fe6 0x2ec38582591796 0x106c019897100ca 0x2dc015812b03ae)) (q (w 0x26bc0cf89ab1306 0x7c00188f9004a 0x2dc00f819f0c9a 0x29040a38a9e8007) (w 0x4540b2859718de 0x4314001401f800a 0x234169824a8007 0x1404b81bf022e))) (q (q (w 0x5342cc80e30dea 0x2392012c005040a 0x1632015c97d0052 0x4340788383013a) (w 0x58c0b288e4805f 0xd600289c88067 0xc052809113cd 0x240c2db8098807f)) (q (w 0x4fc09c89bd03d2 0x15044728165003e 0xc09a8035007e 0x47c0bf8ad6803f) (w 0x18c2021c00502ca 0x5f43ac860f0236 0x1c040c3814f12da 0x18b43038427009b))))) (q (q (q (q (w 0xc4d789e513ce 0x1fec0cd404f800a 0x16dc2f584ed20aa 0x2b3c07a4061880e) (w 0x13b482a879707ea 0x7dc09985b700c2 0x193458889bd00c3 0x27940278541034e)) (q (w 0x1401a80c5003e 0x41c06a85a8803f 0x18b42ef80010196 0x23944f3801f0e56) (w 0x183a027c003135e 0x424780dd1fea 0x3542e88701022a 0x26bc02789bd0072))) (q (q (w 0x109c01989e711ca 0xf201cc0030c5a 0x358a01ec0790a22 0xf40378d751bd2) (w 0x4ac7498399078e 0x7c0fb8d950c9a 0xe401a89af13b2 0x343c12f80f4807b)) (q (w 0x101c5128155159e 0x1ffc50b876f0256 0x7dc062803d0ff6 0x2eaa01ec1930072) (w 0x13e48183c903ee 0xe601c801f007a 0xca45b280710281 0x174424784fd0946)))) (q (q (q (w 0x14ac63e80510e02 0x56c30b80d5000a 0x1cac31686070a56 0xe44de8701003e) (w 0x1400189e7135e 0x1cb412e82c08073 0xcfc0348c1710a2 0x13b451d8a6d1d16)) (q (w 0x180c09f840703d2 0x31401ec4770c9a 0xe44ec801f006a 0x1c407089bc80e3) (w 0x76c034407191ca 0xf2423b813f080e 0x7c01c80711206 0x39407f84e280d3))) (q (q (w 0x7a42db8e8b182e 0x19342a08603027e 0x2bc00840718006 0x11dc5e8825d1622) (w 0x31420381e10c9a 0xe403489d9003e 0x1e42b14011806a 0x2aa00fc00303e6)) (q (w 0xd64d788e50066 0xbc6c980870425 0x45402b8dc312b2 0x1164019852b01a2) (w 0x23944d789e7090a 0x109c01a8003000a 0x2daa017c01113a6 0x213c1728d95086a))))))) (q (q (q (q (q (q (w 0x16ec3cf87a11006 0x7dc03b90250b62 0x35c07a40358256 0x1ebc039806d0392) (w 0xb843f9818b0d8a 0xe641e3806f1ac6 0x4ac0fb842f1b2a 0x3144ec8035080e)) (q (w 0x121c0698d928073 0x2c07a80bf17b2 0x19c32186411a3a 0x185456782511512) (w 0x285c3b783771d56 0xcc401c87fb0ffe 0x4ac20380351186 0x7dc22c89d9018a))) (q (q (w 0x1bfc352818713ca 0x12144de80970326 0x444e989e7135e 0xbc0278003005e) (w 0x1bfc352818713ca 0x279c4d78485137a 0x2e001801113a6 0x3474238813f1779)) (q (w 0x6c0fc85110506 0x20c04580471186 0xcc4f380270112 0x444e9845911ca) (w 0x295200dc0030016 0x15dc4f289ed0766 0x13b451d84bb0ff6 0x9e00189e7080e)))) (q (q (q (w 0xa0c14484891a39 0x116400c80070106 0x2bec4f240078d4a 0x7c409f85b7000e) (w 0x274c4f3801b1206 0xcc00585410022 0x3452003c00311ca 0x101c2db80610082)) (q (w 0x31422c86a503ee 0x1c4f3801113a6 0x1852003c0030016 0x18427687970082) (w 0x6c402140198b6e 0x1164352800f0eba 0x37409e81150dfe 0xcc47280e1022a))) (q (q (w 0x444e989e7084e 0x6e0018007137a 0xc1c198900d0f35 0x1a94610800f0da2) (w 0x279c00889d308b2 0x6c00389bd0016 0x6cc08440078006 0x23a4003808f0006)) (q (w 0x1c0b1856b0006 0x2c418d81848017 0x584089805101b2 0x27a40b1808f0ab2) (w 0x22008c003000e 0x193423b8bd1003e 0x23c67089b30266 0x2e6c4eb80c502c6))))) (q (q (q (q (w 0x4400589cd000e 0x15ac00280030366 0x15aa003c00702c6 0xc4f3400982c6) (w 0x1bbc0b6824e8017 0x59c056814d00b2 0x4c050860a8023 0x17c02d8e51105e)) (q (w 0x204063803b00c6 0xabc0b38093065a 0x25f4332860702b6 0x14ac0058701000e) (w 0xec429b4013800a 0x26c28e832b153e 0x27fc12386ef0c16 0x4c06680850d5a))) (q (q (w 0x181c0ad80110422 0x14ac04886650e02 0x2c07d802b0296 0x14003897d02ce) (w 0x4e08080da8023 0xc2c2f385090c19 0x214c01188631086 0x282441688311422)) (q (w 0x180c32684770b6e 0xc2c181d51392 0x614049401b800a 0x3874154808502da) (w 0x279400d89d308b2 0x26bc04a89030026 0x59c07d82af0022 0x2c003802b12fa)))) (q (q (q (w 0x4600285df018a 0x40340068563135d 0xe2c0ea89d30256 0x59c07d80150096) (w 0x2724015897d137a 0x44062800b000e 0x2602005c0050006 0x1c00581630ad6)) (q (w 0x98c02840078006 0xabc0b080a3052a 0x58c5cd808f02be 0xc0d980070016) (w 0x1c004800a800f 0x1c0028044800f 0x2406280188013 0x23a407989e68017))) (q (q (w 0x2e6c4f3400d8006 0x270400680451ebe 0x4600280070006 0x14ac0688125002d) (w 0x1c288807b014a 0xd2c06289d300e2 0x43c09a89bd1186 0x1c0bd89c90ca6)) (q (w 0x356c59d4013800a 0x4c03a80a50a56 0x4d404b817b13b2 0x4e0038005021e) (w 0x101c0858b9b2145 0x237447288a70ca6 0x4e00280070026 0x5145078d5b00b9)))))) (q (q (q (q (q (w 0x370c59d8abd0062 0x14ac06880ef00fe 0x7ec4ec8075014a 0x43c09a809702f6) (w 0x4e00380050026 0x2e6c052803d11bd 0x238446d88e50182 0x43c09a801311ba)) (q (w 0x4e00280c5012e 0x29b4052803f09c1 0x27244de89d304b2 0x319200ac005000e) (w 0xf245b889890db2 0x409a8dbd0c16 0x9c052803f0a56 0x1b0c20380150dfe))) (q (q (w 0x4540bd89bd1206 0x4d2000c013084e 0x29b4052804d0042 0x2e6c30388df04b2) (w 0x236c46488e5080e 0x109c009800111ba 0x60088005000e 0x26f40b78b9b1ffd)) (q (w 0x4003807d0016 0x5ec0b988d28003 0x4008800b8056 0x9441fe8ca28027) (w 0x11c43cb80e91d5e 0x16dc50286a502b2 0x4ac0c889d303c6 0x1e5a00ac0070a82)))) (q (q (q (w 0x5340ac8445005a 0x8ec0f185b700ca 0x1f4854804912ee 0x1c00186f91736) (w 0x142c17a40178256 0x213c2a285e70db6 0x1e8442980231422 0x160c79987990f2e)) (q (w 0x23fc86685b7159a 0x52c85482851386 0x314002800700fa 0x5400b8b9b0256) (w 0x3e200bc00700fa 0x5c66c811100ca 0x1f400a8b9b0df2 0x42a44bb4015800e))) (q (q (w 0x540044017800e 0x2400e89bc8013 0xc00080110026 0x28c40ab88d48003) (w 0x30e42b68b65006e 0x162c028809f0c1e 0x15d40358c7d0b2a 0x1c052852b168a)) (q (w 0x8bc63a4009800a 0x10ac3b687fb0452 0x4fc20389030792 0x7540ff86530622) (w 0x27644e489e51186 0x324091800f014e 0x1c08a813d02f6 0x306c46f4011800a))))) (q (q (q (q (w 0x4446e88e51736 0x1c000800d0012 0xa44c04009800a 0x152006c00311d2) (w 0x32943b086eb07fa 0x32008c6a50dfe 0x54a004c0090016 0x17c43f98ab30f3e)) (q (w 0x52c6ee8a250256 0x14ac5cd89d704b2 0x140c003800303aa 0xb247af80ef1366) (w 0x1c03e89e71736 0x2400080050006 0x174438080b28017 0x67c0c78006801b))) (q (q (w 0x42009c14b001a 0x1e5c2d58011942e 0x274c84c8159122a 0x42a4099807d0296) (w 0x192c0294015800e 0x1f0c47b86dd195e 0x1e5c3ce8853142e 0x7843c98c410f32)) (q (w 0x545cd82a31386 0x1c854828500fa 0x240628013000a 0x1c2a002c0010016) (w 0x26044f382c900ca 0xc00380050012 0x5cc0c889d28017 0x1e5a009c007002e)))) (q (q (w 0x1a4c86d90230022 0x134c36789030186 0x5240078133004a 0x1bfc3528c2112fa) (w 0x3407380131736 0xc003807d0296 0x1400480010016 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h27 h28 h36 h44 h58 h59 h60 h64 h91 h100 h106 h108 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733369 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3617,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z817,(R u15 Z1556 15),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z173,Z3841,Z173,Z173⟩,(R Z1015 u28 28),Z1791,Z2771⟩,⟨⟨Z486,Z3955,Z486,Z486⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R u121 Z3037 121)⟩,⟨⟨(R u15 Z634 15),Z4078,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1434,Z2344,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z873 65) 85),Z1588,Z2586⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,(R u120 Z1218 120),(R Z2059 u100 100),(R u121 Z3138 121)⟩,⟨⟨Z697,Z4101,Z697,Z697⟩,(R u85 Z1478 85),(R u106 Z2372 106),Z3439⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,Z925,Z1646,Z2642⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3913,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1081 21),(R u37 Z1910 37),(R u120 Z2892 120)⟩,⟨⟨(R u27 Z532 27),Z4021,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u57 (R u27 Z1251 27) 57),Z2170,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u15 Z736 15),Z4140,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1512,(R u15 Z2395 15),Z3510⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,Z959,Z1712,(R u120 Z2684 120)⟩,⟨⟨(R u65 Z440 65),Z3934,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z596,Z4043,Z596,Z596⟩,Z1331,(R u37 Z2285 37),(R Z3261 u128 128)⟩,⟨⟨(R u15 Z783 15),Z4160,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1537,Z2437,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,Z821,(R u27 Z1560 27),Z2541⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,Z1027,(R Z1813 u100 100),(R u120 Z2790 120)⟩,⟨⟨(R u106 Z495 106),Z3981,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1187,(R u36 Z2016 36),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4086,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1438,(R Z2354 u42 42),Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R u65 Z64 65),(R u65 Z64 65)⟩,Z896,Z1608,(R Z2592 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨(R u15 Z517 15),Z4004,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u120 Z1223 120),(R Z2086 u42 42),Z3155⟩,⟨⟨Z706,Z4126,Z706,Z706⟩,(R u85 Z1487 85),Z2379,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,Z931,(R Z1656 u128 128),Z2646⟩,⟨⟨Z401,Z3918,Z401,Z401⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4027,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3231⟩,⟨⟨(R u15 Z745 15),(R Z4145 u60 60),(R u15 Z745 15),(R u15 Z745 15)⟩,Z1516,(R u15 Z2402 15),Z3517⟩⟩,⟨⟨⟨Z146,Z3810,Z146,Z146⟩,Z981,(R u106 Z1755 106),(R Z2697 u100 100)⟩,⟨⟨(R u65 Z450 65),Z3939,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z2938 121)⟩,⟨⟨Z605,Z4048,Z605,Z605⟩,(R Z1339 u122 122),(R u101 Z2310 101),Z3318⟩,⟨⟨(R u15 Z787 15),Z4167,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1541,(R (R Z2458 u44 44) u64 64),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z825 u79 79),(R u27 (R u15 Z1565 15) 27),(R Z2563 u58 58)⟩,⟨⟨(R Z191 u100 100),Z3876,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1035,(R u36 Z1837 36),(R u120 Z2794 120)⟩,⟨⟨Z499,Z3987,Z499,Z499⟩,Z1199,(R u36 Z2029 36),Z3105⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4090,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1442 u91 91),(R u106 Z2361 106),Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,(R (R Z1631 u28 28) u64 64),(R Z2615 u59 59)⟩,⟨⟨(R u15 Z309 15),Z3903,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1068 85),(R u101 Z1898 101),Z2849⟩,⟨⟨Z521,(R Z4012 u60 60),Z521,Z521⟩,(R u120 Z1227 120),(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z715,Z4131,Z715,Z715⟩,Z1496,(R u15 Z2386 15),Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3775,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,(R u37 (R u1 Z1666 1) 37),(R u36 Z2657 36)⟩,⟨⟨Z405,Z3923,Z405,Z405⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z586 u28 28),Z4032,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1312 u28 28) u58 58),(R Z2217 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u15 Z749 15),Z4149,(R u15 Z749 15),(R u15 Z749 15)⟩,Z1520,Z2414,Z3524⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,(R Z988 u91 91),Z1765,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z462,Z3944,Z462,Z462⟩,(R u21 Z1145 21),(R u37 Z1974 37),(R u121 Z2942 121)⟩,⟨⟨(R Z614 u108 108),Z4069,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2320 101),Z3323⟩,⟨Z793,Z1545,Z2465,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3660,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z847 1) 21),(R u27 Z1571 27),Z2568⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,Z1039,(R (R u36 Z1843 36) u44 44),Z2806⟩,⟨⟨(R u106 Z503 106),Z3992,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1213,(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨⟨Z681,(R Z4097 u60 60),Z681,Z681⟩,Z1447,(R u106 Z2368 106),Z3433⟩⟩,⟨⟨⟨Z87,Z3742,Z87,Z87⟩,Z920,Z1638,(R Z2620 u59 59)⟩,⟨⟨Z336,Z3909,Z336,Z336⟩,Z1076,(R u37 Z1906 37),(R u120 Z2886 120)⟩,⟨⟨(R u27 Z528 27),Z4016,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3192⟩,⟨⟨Z719,Z4135,Z719,Z719⟩,Z1504,Z2390,Z3500⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3782,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z945 27),(R u101 (R u65 Z1692 65) 101),Z2677⟩,⟨⟨(R u1 Z424 1),Z3930,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4037,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1319,(R Z2221 u108 108),Z3257⟩,⟨⟨(R u15 Z779 15),(R Z4156 u60 60),(R u15 Z779 15),(R u15 Z779 15)⟩,Z1530,(R Z2430 u79 79),Z3547⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3833,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1001,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z473,Z3951,Z473,Z473⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R u121 Z3026 121)⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,(R (R u27 Z1367 27) u59 59),Z2332,Z3331⟩,⟨Z797,Z1550,(R Z2483 u108 108),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,Z818,Z1557,(R u57 Z2490 57)⟩,⟨⟨Z175,Z3854,Z175,Z175⟩,Z1018,Z1808,Z2773⟩,⟨⟨Z488,(R Z3958 u60 60),Z488,Z488⟩,(R u85 Z1171 85),(R u101 Z1999 101),(R u121 Z3039 121)⟩,⟨⟨(R Z643 u5 5),Z4083,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1435,Z2345,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z875 65) 85),(R (R Z1600 u79 79) u91 91),(R Z2588 u122 122)⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R Z2830 u56 56)⟩,⟨⟨(R u15 Z513 15),Z4001,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1219,Z2064,(R u121 Z3143 121)⟩,⟨⟨Z698,Z4102,Z698,Z698⟩,(R u85 Z1481 85),(R u106 Z2373 106),Z3445⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,Z927,Z1653,Z2643⟩,⟨⟨Z378,(R Z3915 u60 60),Z378,Z378⟩,(R u21 Z1083 21),(R u37 Z1911 37),(R u120 Z2897 120)⟩,⟨⟨Z542,Z4024,Z542,Z542⟩,(R u121 Z1268 121),(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R u15 Z740 15),Z4141,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1513,(R u15 Z2398 15),Z3512⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,Z968,(R u36 Z1724 36),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z443 65),Z3935,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u121 Z2935 121)⟩,⟨⟨Z597,Z4044,Z597,Z597⟩,(R Z1336 u122 122),(R u37 Z2287 37),(R Z3262 u128 128)⟩,⟨⟨(R u15 Z784 15),Z4161,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1538,Z2444,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,Z822,(R u15 Z1561 15),Z2551⟩,⟨⟨Z184,Z3873,Z184,Z184⟩,Z1028,(R Z1814 u100 100),(R u120 Z2791 120)⟩,⟨⟨Z496,Z3982,Z496,Z496⟩,Z1190,(R u36 Z2022 36),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4087,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1439,(R u106 Z2356 106),Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,(R Z1627 u28 28),(R Z2593 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3899,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1894 101),(R u120 Z2840 120)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4007,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,(R u120 Z1224 120),(R u121 (R u106 Z2093 106) 121),Z3158⟩,⟨⟨Z707,Z4127,Z707,Z707⟩,(R u85 Z1488 85),Z2382,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,Z932,(R Z1657 u128 128),Z2647⟩,⟨⟨Z402,Z3920,Z402,Z402⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,Z1305,(R Z2196 u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u15 Z746 15),Z4146,(R u15 Z746 15),(R u15 Z746 15)⟩,Z1517,Z2409,Z3519⟩⟩,⟨⟨⟨Z149,Z3816,Z149,Z149⟩,(R Z983 u91 91),(R u106 Z1756 106),Z2700⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u121 Z2939 121)⟩,⟨⟨Z608,Z4049,Z608,Z608⟩,(R Z1340 u122 122),(R u101 Z2311 101),Z3319⟩,⟨Z789,Z1542,(R Z2459 u64 64),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z827 u79 79),(R u27 Z1566 27),(R Z2565 u58 58)⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,Z1036,(R (R u36 Z1839 36) u44 44),(R u120 Z2795 120)⟩,⟨⟨(R u106 Z500 106),Z3988,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1204 u56 56),(R u120 Z2045 120),(R u57 Z3106 57)⟩,⟨⟨Z671,Z4091,Z671,Z671⟩,(R Z1443 u91 91),(R u106 Z2362 106),Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R (R Z1632 u28 28) u64 64),(R Z2616 u59 59)⟩,⟨⟨(R Z323 u5 5),Z3904,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1069 85),(R u101 Z1901 101),Z2850⟩,⟨⟨(R u27 Z522 27),Z4013,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u120 Z1228 120),(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z716,Z4132,Z716,Z716⟩,Z1500,Z2387,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z941 27),(R u37 (R u1 Z1672 1) 37),(R u36 Z2663 36)⟩,⟨⟨Z406,Z3925,Z406,Z406⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z587 u44 44),Z4033,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1313 u58 58),(R Z2218 u108 108),(R Z3237 u59 59)⟩,⟨⟨(R u15 Z750 15),(R Z4151 u60 60),(R u15 Z750 15),(R u15 Z750 15)⟩,Z1525,Z2416,Z3525⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3824,(R u36 Z156 36),(R u36 Z156 36)⟩,Z989,(R u36 Z1770 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z465,Z3946,Z465,Z465⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨⟨(R Z615 u108 108),Z4070,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2322 101),Z3325⟩,⟨Z794,Z1546,Z2470,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z849 1) 21),(R u27 (R u15 Z1572 15) 27),Z2579⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,Z1040,(R (R u36 Z1844 36) u44 44),Z2823⟩,⟨⟨(R u106 Z504 106),Z3997,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1215 120),Z2052,(R u57 Z3118 57)⟩,⟨⟨Z684,(R Z4098 u60 60),Z684,Z684⟩,(R u21 Z1449 21),Z2369,Z3434⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,Z922,Z1640,Z2626⟩,⟨⟨Z345,Z3910,Z345,Z345⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u120 Z2888 120)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4017,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,(R u57 Z1242 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3204⟩,⟨⟨Z720,Z4136,Z720,Z720⟩,Z1506,(R u15 Z2391 15),Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,Z946,(R u101 (R u65 Z1698 65) 101),(R u120 Z2678 120)⟩,⟨⟨Z429,Z3931,Z429,Z429⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4040,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1325,Z2222,(R Z3258 u128 128)⟩,⟨⟨(R u15 Z780 15),(R Z4157 u60 60),(R u15 Z780 15),(R u15 Z780 15)⟩,Z1532,(R Z2432 u79 79),Z3550⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3835,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1011 u28 28),(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z476,Z3952,Z476,Z476⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u121 Z3027 121)⟩,⟨⟨(R u15 Z619 15),Z4074,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1431,Z2333,Z3333⟩,⟨Z814,Z1551,(R (R Z2484 u108 108) u128 128),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,Z819,(R u27 Z1558 27),(R u121 Z2516 121)⟩,⟨⟨Z178,Z3861,Z178,Z178⟩,Z1019,Z1809,(R Z2776 u56 56)⟩,⟨⟨(R u106 Z489 106),Z3959,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1180,Z2009,Z3087⟩,⟨⟨Z650,Z4084,Z650,Z650⟩,Z1436,Z2349,Z3341⟩⟩,⟨⟨⟨Z61,Z3670,Z61,Z61⟩,Z883,(R (R Z1605 u79 79) u91 91),(R Z2589 u122 122)⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u120 Z2837 120)⟩,⟨⟨(R u27 Z515 27),Z4002,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u120 Z1221 120),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨⟨Z701,Z4124,Z701,Z701⟩,(R u85 Z1482 85),(R u106 Z2374 106),Z3452⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,Z929,(R Z1654 u128 128),Z2644⟩,⟨⟨Z396,Z3916,Z396,Z396⟩,(R u21 Z1085 21),(R u37 Z1913 37),(R u120 Z2898 120)⟩,⟨⟨Z547,Z4025,Z547,Z547⟩,(R u121 Z1271 121),(R (R Z2193 u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u15 Z743 15),Z4142,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1514,(R u15 Z2400 15),Z3514⟩⟩,⟨⟨⟨Z139,Z3791,Z139,Z139⟩,Z969,(R u36 Z1728 36),Z2688⟩,⟨⟨(R u65 Z446 65),(R Z3937 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1132 21),(R u37 Z1961 37),(R u121 Z2936 121)⟩,⟨⟨Z602,Z4045,Z602,Z602⟩,(R Z1337 u122 122),Z2299,Z3263⟩,⟨⟨(R u15 Z785 15),(R Z4165 u60 60),(R u15 Z785 15),(R u15 Z785 15)⟩,Z1539,(R (R Z2456 u44 44) u64 64),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,Z823,Z1562,Z2560⟩,⟨⟨(R Z189 u100 100),Z3874,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1030,(R u36 Z1822 36),(R u120 Z2792 120)⟩,⟨⟨Z497,Z3983,Z497,Z497⟩,Z1193,(R u36 Z2024 36),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4088,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1440,Z2358,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,Z898,(R (R Z1628 u28 28) u64 64),Z2594⟩,⟨⟨(R u15 Z305 15),Z3900,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1065 85),(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨(R u15 Z519 15),Z4008,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1225,(R u121 (R u106 Z2096 106) 121),Z3178⟩,⟨⟨Z709,Z4128,Z709,Z709⟩,(R u85 Z1490 85),Z2383,Z3463⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,Z933,(R Z1658 u128 128),(R u36 Z2650 36)⟩,⟨⟨Z403,Z3921,Z403,Z403⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u120 Z2908 120)⟩,⟨⟨Z566,Z4029,Z566,Z566⟩,(R (R Z1310 u28 28) u58 58),Z2209,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u15 Z747 15),Z4147,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1518,Z2411,Z3521⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3820,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z984 u91 91),(R u106 Z1758 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,(R u21 Z1143 21),(R u37 Z1971 37),(R u121 Z2940 121)⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,(R u27 Z1355 27),(R u101 Z2316 101),Z3321⟩,⟨Z790,Z1543,(R (R Z2460 u44 44) u64 64),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z836 1) 21),(R u15 Z1569 15),(R Z2566 u58 58)⟩,⟨⟨Z258,Z3878,Z258,Z258⟩,Z1037,(R (R u36 Z1840 36) u44 44),Z2797⟩,⟨⟨(R u106 Z501 106),Z3989,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1205 u56 56),Z2046,(R u57 Z3111 57)⟩,⟨⟨Z677,Z4092,Z677,Z677⟩,(R Z1444 u91 91),(R u106 Z2366 106),Z3418⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1635,(R Z2618 u59 59)⟩,⟨⟨Z332,Z3905,Z332,Z332⟩,(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),Z2852⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z4014,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,Z1229,(R u106 Z2161 106),(R Z3183 u58 58)⟩,⟨⟨Z717,Z4133,Z717,Z717⟩,Z1501,Z2388,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3778,(R u65 Z117 65),(R u65 Z117 65)⟩,Z943,(R u37 (R u1 Z1677 1) 37),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z408 1),Z3926,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4035,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R Z2219 u108 108),Z3251⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1527,Z2420,Z3545⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3825,(R u36 Z157 36),(R u36 Z157 36)⟩,Z990,(R u36 Z1771 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z470,Z3947,Z470,Z470⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨⟨(R Z616 u108 108),Z4071,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2325,Z3327⟩,⟨Z795,Z1547,Z2476,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z862 65) 85),(R u15 Z1573 15),Z2580⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,Z1041,(R u37 Z1873 37),Z2824⟩,⟨⟨(R u106 Z505 106),Z3998,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1216,(R u120 Z2053 120),(R u121 Z3132 121)⟩,⟨⟨Z690,Z4099,Z690,Z690⟩,(R u21 Z1452 21),Z2370,Z3436⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R u1 Z89 1),(R u1 Z89 1)⟩,Z923,Z1643,Z2630⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3911,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R u120 Z2889 120)⟩,⟨⟨(R u15 Z530 15),Z4019,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u57 Z1245 57),(R (R u106 Z2168 106) u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z722,(R Z4138 u60 60),Z722,Z722⟩,Z1507,(R u15 Z2392 15),Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z954 27),(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z434 65),Z3932,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1128,Z1957,(R u57 Z2927 57)⟩,⟨⟨Z592,Z4041,Z592,Z592⟩,Z1326,Z2276,(R Z3259 u128 128)⟩,⟨⟨(R u15 Z781 15),Z4158,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1533,(R Z2434 u79 79),Z3551⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3839,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1013 u28 28),Z1782,Z2753⟩,⟨⟨(R Z481 u42 42),Z3953,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨⟨(R u15 Z621 15),(R Z4076 u60 60),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1432,Z2339,Z3334⟩,⟨Z815,Z1553,(R Z2485 u128 128),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,Z820,(R u27 (R u15 Z1559 15) 27),Z2537⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,Z1020,Z1811,(R Z2777 u56 56)⟩,⟨⟨(R u106 Z492 106),Z3960,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1182,Z2011,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z651,Z4085,Z651,Z651⟩,Z1437,(R Z2351 u42 42),Z3347⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1606,(R Z2591 u122 122)⟩,⟨⟨(R Z294 u69 69),Z3895,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1061 85),(R u101 Z1891 101),(R u120 Z2838 120)⟩,⟨⟨Z516,Z4003,Z516,Z516⟩,Z1222,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,(R u85 Z1484 85),Z2375,Z3454⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,Z930,(R Z1655 u128 128),Z2645⟩,⟨⟨Z400,Z3917,Z400,Z400⟩,(R u21 Z1086 21),Z1931,(R u120 Z2901 120)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4026,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R Z1282 u91 91),(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨(R u15 Z744 15),Z4143,(R u15 Z744 15),(R u15 Z744 15)⟩,Z1515,(R u15 Z2401 15),Z3515⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,Z972,(R Z1737 u42 42),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z449 65),Z3938,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1133 21),(R u37 Z1962 37),(R u121 Z2937 121)⟩,⟨⟨Z603,(R Z4047 u60 60),Z603,Z603⟩,(R Z1338 u122 122),(R u101 Z2304 101),Z3317⟩,⟨⟨(R u15 Z786 15),(R Z4166 u60 60),(R u15 Z786 15),(R u15 Z786 15)⟩,Z1540,(R Z2457 u44 44),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3652,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z824 u79 79),(R u15 Z1563 15),(R Z2562 u58 58)⟩,⟨⟨(R Z190 u100 100),Z3875,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1031,(R u36 Z1825 36),(R u120 Z2793 120)⟩,⟨⟨(R u106 Z498 106),Z3984,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1196,Z2026,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4089,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1441 u91 91),Z2359,Z3401⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,(R (R Z1629 u28 28) u64 64),Z2613⟩,⟨⟨(R u15 Z308 15),Z3901,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨⟨(R u27 Z520 27),(R Z4011 u60 60),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u120 Z1226 120),(R u121 (R u106 Z2100 106) 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z713,(R Z4130 u60 60),Z713,Z713⟩,(R u85 Z1493 85),Z2385,Z3465⟩⟩,⟨⟨⟨Z113,Z3764,Z113,Z113⟩,Z934,Z1659,Z2651⟩,⟨⟨Z404,Z3922,Z404,Z404⟩,(R u85 Z1106 85),(R u101 Z1935 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z567,(R Z4031 u60 60),Z567,Z567⟩,(R (R Z1311 u28 28) u58 58),Z2213,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u15 Z748 15),Z4148,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1519,Z2413,Z3522⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3821,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z986 u91 91),(R Z1761 u100 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z460,Z3943,Z460,Z460⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨(R Z613 u108 108),Z4066,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u27 Z1358 27),(R u101 Z2317 101),Z3322⟩,⟨Z791,Z1544,(R (R Z2461 u44 44) u64 64),Z3575⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,(R u21 (R u1 Z842 1) 21),(R u27 (R u15 Z1570 15) 27),(R Z2567 u58 58)⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,Z1038,(R (R u36 Z1842 36) u44 44),Z2804⟩,⟨⟨Z502,Z3991,Z502,Z502⟩,(R Z1206 u56 56),(R u120 Z2047 120),(R u57 Z3112 57)⟩,⟨⟨Z678,Z4093,Z678,Z678⟩,(R Z1445 u91 91),(R u106 Z2367 106),Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1637,(R Z2619 u59 59)⟩,⟨⟨Z333,Z3908,Z333,Z333⟩,(R u85 (R Z1075 u69 69) 85),Z1905,Z2858⟩,⟨⟨(R u15 Z525 15),Z4015,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1235,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z718,Z4134,Z718,Z718⟩,Z1503,(R u15 Z2389 15),Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3780,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z944 27),(R u37 (R u1 Z1678 1) 37),Z2675⟩,⟨⟨(R u1 Z411 1),Z3927,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4036,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1317,(R Z2220 u108 108),Z3253⟩,⟨⟨(R u15 Z778 15),Z4153,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1529,Z2425,Z3546⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,Z995,(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z471,Z3948,Z471,Z471⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z617 u108 108),Z4072,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2329,Z3328⟩,⟨Z796,Z1548,(R (R Z2482 u108 108) u128 128),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z868 65) 85),Z1583,Z2583⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,(R u21 Z1044 21),(R u37 Z1879 37),Z2826⟩,⟨⟨Z506,Z3999,Z506,Z506⟩,(R u120 Z1217 120),(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨⟨Z694,Z4100,Z694,Z694⟩,(R u85 Z1475 85),Z2371,Z3437⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3749,(R u1 Z90 1),(R u1 Z90 1)⟩,Z924,Z1644,Z2641⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3912,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u21 Z1080 21),(R u37 Z1909 37),(R u120 Z2891 120)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4020,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z723,Z4139,Z723,Z723⟩,Z1511,Z2394,Z3509⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3786,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u27 Z956 27),(R u101 (R u65 Z1704 65) 101),Z2682⟩,⟨⟨(R u65 Z437 65),Z3933,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1129,Z1958,(R u57 Z2928 57)⟩,⟨⟨Z594,Z4042,Z594,Z594⟩,Z1328,(R u37 Z2278 37),(R Z3260 u128 128)⟩,⟨⟨(R u15 Z782 15),Z4159,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1536,Z2435,Z3563⟩⟩,⟨⟨⟨Z172,Z3840,Z172,Z172⟩,(R Z1014 u28 28),Z1785,Z2770⟩,⟨⟨(R Z484 u42 42),Z3954,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1169 85),(R u101 Z1997 101),(R u121 Z3036 121)⟩,⟨⟨(R u15 Z622 15),Z4077,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1433,Z2343,Z3335⟩,⟨Z816,(R u27 Z1554 27),(R (R Z2486 u108 108) u128 128),Z3616⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
