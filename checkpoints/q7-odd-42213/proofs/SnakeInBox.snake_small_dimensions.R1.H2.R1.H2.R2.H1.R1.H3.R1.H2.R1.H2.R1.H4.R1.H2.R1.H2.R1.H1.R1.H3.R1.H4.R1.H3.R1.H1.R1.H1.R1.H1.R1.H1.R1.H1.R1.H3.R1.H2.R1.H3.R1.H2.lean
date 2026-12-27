import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (lf 10920688686960707141640) (lf 5436465223) (lf 16040960177)) (node (node (lf 84122371432583) (lf 125354795368476) (lf 84122371432583) (lf 84122371432583)) (lf 3288719377) (lf 9076798001593970114710) (lf 139105067180253)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 16912449643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6778626117) (lf 13208364209366475784230) (lf 3293511))) (node (node (node (lf 873787397950718084) (lf 3441021) (lf 873787397950718084) (lf 873787397950718084)) (lf 483375) (lf 1712209) (lf 2056439)) (node (node (lf 918828891648401540) (lf 15435874334) (lf 918828891648401540) (lf 918828891648401540)) (lf 417811) (lf 14967070875) (lf 14093884496544365527102)) (node (node (lf 83573018345606) (lf 15435874371) (lf 83573018345606) (lf 83573018345606)) (lf 139100906021045) (lf 193520556818524) (lf 3359007)) (node (lf 123156108083344) (lf 118211393151111) (lf 8120999977) (lf 3391829))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 745555) (lf 16577781975)) (node (node (lf 7674638256168252850312) (lf 14362632278) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571348) (lf 8389369885) (lf 17249018081)) (node (node (lf 7969822190145161576584) (lf 1925192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228243487) (lf 123709622460577) (lf 3309867)) (node (lf 88255274414894044227608610) (lf 745549) (lf 68726792429613) (lf 3211615))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 52232641372183) (lf 114248139091603012690067514)) (node (node (lf 1946361877) (lf 11274838056) (lf 1946361877) (lf 1946361877)) (lf 101716906541208) (lf 53332690034775) (lf 3547567)) (node (node (lf 119859250946194) (lf 136354475212896) (lf 119859250946194) (lf 119859250946194)) (lf 175926021685296) (lf 7315693637) (lf 3440955)) (node (lf 2751782919) (lf 7315529805) (lf 69826438291503) (lf 3424615)))) (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (lf 101716705222823) (lf 6375989319) (lf 140753462198480)) (node (node (lf 92918464454789) (lf 138548935098396) (lf 92918464454789) (lf 92918464454789)) (lf 11215841098488869093392) (lf 136904298930329) (lf 141304224522429)) (node (node (lf 2080579607) (lf 15772057652) (lf 2080579607) (lf 2080579607)) (lf 8389107771) (lf 140202833862875) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 138555109113976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 112163408068740) (lf 1108016365720846502) (lf 3457353))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 1417379) (lf 53331750395977) (lf 2056419)) (node (node (lf 113809185431687) (lf 16912449566) (lf 113809185431687) (lf 113809185431687)) (lf 837768498751226002) (lf 1810525) (lf 9445881521099197104318)) (node (node (lf 1261021641035644936) (lf 1597547) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971869) (lf 123710025212121) (lf 3178789)) (node (lf 811043) (lf 1035941177349128326) (lf 1621361843396739112) (lf 3539285))) (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 14698602707) (lf 141303956054201)) (node (node (lf 1812127763) (lf 15302156388) (lf 1812127763) (lf 1812127763)) (lf 4228276263) (lf 123709890977949) (lf 3195139)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 9445746397716005191840) (lf 3244337)) (node (lf 99517145063557) (lf 1695949) (lf 15906676941) (lf 3408225))) (node (node (node (lf 1122313) (lf 15771828248) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1540282755446259734) (lf 17114816731)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (lf 4094124083) (lf 69825498701911) (lf 3211529)) (node (node (lf 51131384569883) (lf 15301697636) (lf 51131384569883) (lf 51131384569883)) (lf 565315) (lf 130307497681061) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 16040911055) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 14966989007) (lf 140753461969072)) (node (node (lf 15944059559941) (lf 11274616862) (lf 15944059559941) (lf 15944059559941)) (lf 11879686289) (lf 1794139) (lf 1153060609606779068)) (node (node (lf 5838659603) (lf 589891) (lf 5838659603) (lf 5838659603)) (lf 8389107765) (lf 140202699612375) (lf 3162395)) (node (lf 10551960982613777399830) (lf 56630151028807) (lf 9076870067985174806694) (lf 3244363))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 15101206735) (lf 1859763)) (node (node (lf 26939175854089) (lf 12080021539) (lf 26939175854089) (lf 26939175854089)) (lf 1387141674136125476) (lf 68725718605853) (lf 17249067261)) (node (node (lf 153933305774088) (lf 16913031292) (lf 153933305774088) (lf 153933305774088)) (lf 1135011022429847708) (lf 123710025179345) (lf 3211559)) (node (lf 1859747) (lf 5436416071) (lf 876643) (lf 3473751))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 5570600981) (lf 136905708208312)) (node (node (lf 12013756563) (lf 1925283) (lf 12013756563) (lf 12013756563)) (lf 170428463464470) (lf 139103322218653) (lf 3260675)) (node (node (lf 10404369013426501148690) (lf 15772336214) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216607263) (lf 1859683) (lf 3506485)) (node (lf 125906229502117) (lf 1695939) (lf 15906480301) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 10469228572) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 122610110881991) (lf 2072701)) (node (node (lf 99516071190675) (lf 15771959336) (lf 99516071190675) (lf 99516071190675)) (lf 12819341499) (lf 69825498701855) (lf 3293455)) (node (node (lf 10478164998020038557708) (lf 139653278580836) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1614019) (lf 1062975421309026468) (lf 3506497)) (node (lf 127005338427527) (lf 15906513101) (lf 16040714415) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3309947) (lf 1335431) (lf 1335431)) (lf 828759099802173576) (lf 13893165199) (lf 1007667)) (node (node (lf 86321394720901) (lf 589854) (lf 86321394720901) (lf 86321394720901)) (lf 434227) (lf 14967087323) (lf 1720444884832075870)) (node (node (lf 5838659591) (lf 15033172035) (lf 5838659591) (lf 5838659591)) (lf 68723570810925) (lf 1144036915530088654) (lf 3391773)) (node (lf 123705863938201) (lf 56630687948871) (lf 8121016393) (lf 3391821))) (node (node (node (lf 13221568645) (lf 98965710602256) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 15101206673) (lf 16712130791)) (node (node (lf 114908697059465) (lf 1597603) (lf 114908697059465) (lf 114908697059465)) (lf 101716973740197) (lf 68725987057741) (lf 17249067233)) (node (node (lf 6789122479188201341064) (lf 15033172040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523341883) (lf 141302345490593) (lf 3162411)) (node (lf 55528894308389) (lf 4899512329) (lf 1925347) (lf 3490139))) (node (node (node (lf 10134560903) (lf 10201096216) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 186922480205844) (lf 8389615707)) (node (node (lf 1677893651) (lf 16912769148) (lf 1677893651) (lf 1677893651)) (lf 101716973658265) (lf 1135030266232520860) (lf 3416479)) (node (node (lf 102265051635858) (lf 125359358771296) (lf 102265051635858) (lf 102265051635858)) (lf 4228358193) (lf 8634112179769926238370) (lf 3424567)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 139104127393965) (lf 3342691))) (node (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (lf 16040452239) (lf 8191327264458147414166) (lf 1711436586065559612)) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (lf 12819325083) (lf 69825364418639) (lf 3227925)) (node (node (lf 121506840682651) (lf 138553901154406) (lf 121506840682651) (lf 121506840682651)) (lf 1613893) (lf 7449927751) (lf 3227973)) (node (lf 26940786663461) (lf 13758931085) (lf 140203773255855) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 6376005711) (lf 17248936113)) (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 3288703017) (lf 136904298930391) (lf 139105067049149)) (node (node (lf 17044108140563) (lf 125356405981236) (lf 17044108140563) (lf 17044108140563)) (lf 1548349) (lf 105785658228184424664121374) (lf 3277079)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6778560517) (lf 127008828350631) (lf 3342663))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (lf 876591) (lf 53331750412361) (lf 2023651)) (node (node (lf 1171471) (lf 876574) (lf 1171471) (lf 1171471)) (lf 12550840499) (lf 14698569883) (lf 9445881521099734106334)) (node (node (lf 117657878806662) (lf 15436636262) (lf 117657878806662) (lf 117657878806662)) (lf 139100906021021) (lf 1585320401457348688) (lf 3440927)) (node (lf 303139) (lf 127007486173319) (lf 6778593321) (lf 3424597))) (node (node (node (lf 13221798021) (lf 125353990062096) (lf 13221798021) (lf 13221798021)) (lf 7315234853) (lf 679955) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 15033172003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828761849185206420) (lf 68725718491165) (lf 1157564759124410592)) (node (node (lf 7969822190145161560200) (lf 16643981384) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341871) (lf 141302345441441) (lf 3326251)) (node (lf 88255274378863047984037892) (lf 647235) (lf 13429720636300764741676) (lf 3293535))) (node (node (node (lf 11208417415) (lf 125354526933016) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 1540282755446358086) (lf 17114833147)) (node (node (lf 29138736029701) (lf 13087604776) (lf 29138736029701) (lf 29138736029701)) (lf 136351858458776) (lf 69825498701915) (lf 3383707)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 21475344432) (lf 6778560549) (lf 3178813)) (node (lf 6912548903) (lf 5436448781) (lf 69826438094895) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (lf 101716168335497) (lf 7449731143) (lf 140753462198448)) (node (node (lf 92919001325701) (lf 139648446742556) (lf 92919001325701) (lf 92919001325701)) (lf 11879702697) (lf 123159866687640) (lf 139104127525053)) (node (node (lf 47830836387863) (lf 136351522422836) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860085) (lf 123710025162959) (lf 3473689)) (node (node (lf 8117414157133615890572) (lf 139654620758136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125357547602052) (lf 1071983720075411622) (lf 3490121))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (lf 1532077) (lf 53331750395921) (lf 2056403)) (node (node (lf 95667176464518) (lf 17046683678) (lf 95667176464518) (lf 95667176464518)) (lf 1482805) (lf 6510321755) (lf 9445881518900173848766)) (node (node (lf 153933305790484) (lf 16643981379) (lf 153933305790484) (lf 153933305790484)) (lf 139100905906333) (lf 123710025212113) (lf 3227941)) (node (lf 1351843) (lf 1035945575395639430) (lf 1925227) (lf 3359063))) (node (node (node (lf 4764803079) (lf 139647641436176) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14430134419) (lf 140754200477912)) (node (node (lf 3422740499) (lf 15435874339) (lf 3422740499) (lf 3422740499)) (lf 4228276247) (lf 139103053766813) (lf 3219847)) (node (node (lf 50029859676187) (lf 125358687682646) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705567) (lf 9445746397716005126304) (lf 3375413)) (node (lf 125906229469349) (lf 1679555) (lf 15906676909) (lf 3440993))) (node (node (node (lf 22541666164743) (lf 136349643374616) (lf 22541666164743) (lf 22541666164743)) (lf 11879702695) (lf 12617996332616565440534) (lf 17114816699)) (node (node (lf 3557007381) (lf 125355600674856) (lf 3557007381) (lf 3557007381)) (lf 4094124059) (lf 53332690001951) (lf 3293449)) (node (node (lf 51131384569877) (lf 15772450916) (lf 51131384569877) (lf 51131384569877)) (lf 581699) (lf 129757741859012) (lf 3375425)) (node (lf 96218610196615) (lf 100344827939109294114897932) (lf 16040911023) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 828759099802173604) (lf 16040730831) (lf 140753327751344)) (node (node (lf 24740957921293) (lf 12080021534) (lf 24740957921293) (lf 24740957921293)) (lf 11879653521) (lf 6376104027) (lf 1139548160517701820)) (node (node (lf 2080563207) (lf 1597512) (lf 2080563207) (lf 2080563207)) (lf 4094009373) (lf 140202699579599) (lf 3244315)) (node (lf 10551960982613777399822) (lf 56630687899719) (lf 8121016421) (lf 3260747))) (node (node (node (lf 78582687194285503361908741) (lf 83572547584016) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532067) (lf 14027448465) (lf 1728691)) (node (node (lf 44533509398543) (lf 12080930868) (lf 44533509398543) (lf 44533509398543)) (lf 1387141674136125460) (lf 6510321741) (lf 141304359002337)) (node (node (lf 101715631349911) (lf 17046683715) (lf 101715631349911) (lf 101715631349911)) (lf 1564735) (lf 123710025179297) (lf 3227943)) (node (lf 1351717) (lf 44535120453641) (lf 1007723) (lf 3490135))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 6241689621) (lf 140754200232120)) (node (node (lf 14161240211) (lf 16643981347) (lf 14161240211) (lf 14161240211)) (lf 170427658059798) (lf 139103053652125) (lf 3293443)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 12819316910) (lf 6913040483) (lf 3522869)) (node (lf 125906229436549) (lf 1794255) (lf 139104127590605) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 10940022812) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 119311441649815) (lf 68726792364093)) (node (node (lf 99516339626131) (lf 136350717116456) (lf 99516339626131) (lf 99516339626131)) (lf 12685107355) (lf 69825364451415) (lf 3326223)) (node (node (lf 88521223397525) (lf 15435915366) (lf 88521223397525) (lf 88521223397525)) (lf 1630403) (lf 129757741613220) (lf 3522881)) (node (lf 783718705347707014) (lf 14027432077) (lf 140203773452495) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (lf 828759099802157192) (lf 16040845519) (lf 811059)) (node (node (lf 95118293082253) (lf 14362001438) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 14832853203) (lf 1720444884832075838)) (node (node (lf 84023517438318590189256710) (lf 15033983072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570810909) (lf 1843297) (lf 3440925)) (node (lf 123705863938193) (lf 56630687883271) (lf 8121016361) (lf 3178833))) (node (node (node (lf 11074117765) (lf 9664225296) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 1008921229322190992) (lf 16712130775)) (node (node (lf 7674566190327676371080) (lf 589859) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103916265447589) (lf 53332555702301) (lf 17249050873)) (node (node (lf 7969714099905612644488) (lf 15301640264) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 516143) (lf 123709890961617) (lf 3195179)) (node (lf 55528894341157) (lf 5436416009) (lf 2056427) (lf 3178845))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 1531274456344330260) (lf 8389615675)) (node (node (lf 29139004465171) (lf 17046683683) (lf 29139004465171) (lf 29139004465171)) (lf 136901614280873) (lf 1135028616763637916) (lf 3449251)) (node (node (lf 119857237680274) (lf 126458870415456) (lf 119857237680274) (lf 119857237680274)) (lf 175926021685296) (lf 1876069) (lf 3506487)) (node (lf 8412526040113556504708) (lf 1679437) (lf 9298226494919463764140) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 10469572636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8781505959783715618958) (lf 9076798002144061571222) (lf 14020088513050138345532)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 16845889723) (lf 52232641437727) (lf 3293461)) (node (node (lf 103914386186389) (lf 139653412798566) (lf 103914386186389) (lf 103914386186389)) (lf 5167980613) (lf 7449927719) (lf 3260741)) (node (lf 22542605918217) (lf 15906611405) (lf 9372022478413690945710) (lf 3342703))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (lf 101716168335525) (lf 7449747535) (lf 17248919761)) (node (node (lf 92919001325703) (lf 10469859356) (lf 92919001325703) (lf 92919001325703)) (lf 3288702993) (lf 123709622509721) (lf 141304224653533)) (node (node (lf 1677910035) (lf 126455917625396) (lf 1677910035) (lf 1677910035)) (lf 4094124085) (lf 105785658223678075989245982) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 17046683755) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3408201))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 44535523123217) (lf 2023635)) (node (node (lf 43432789811215) (lf 1925150) (lf 43432789811215) (lf 43432789811215)) (lf 12148170899) (lf 16846119067) (lf 9445881521099734106302)) (node (node (lf 1253401) (lf 876611) (lf 1253401) (lf 1253401)) (lf 103915996946589) (lf 193520556818512) (lf 3490079)) (node (lf 319523) (lf 127008023044231) (lf 8120770601) (lf 3473749))) (node (node (node (lf 1105927) (lf 9664552976) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 6107619411) (lf 3080313)) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 105181121531399715726917660) (lf 3162371)) (node (node (lf 1269787) (lf 16912449608) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 9445746397716005191888) (lf 3178801)) (node (lf 99517413531813) (lf 745539) (lf 13429788191944845393964) (lf 3318163))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 3154436111) (lf 1540282755446358038) (lf 16980599003)) (node (node (lf 1677893637) (lf 11274879016) (lf 1677893637) (lf 1677893637)) (lf 136351858360472) (lf 53332690034719) (lf 3457287)) (node (node (lf 33537051025429) (lf 139653010145376) (lf 33537051025429) (lf 33537051025429)) (lf 21475328048) (lf 59930162274341) (lf 3277117)) (node (lf 6912598055) (lf 6241755205) (lf 13503516619794991923246) (lf 3211625)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222821) (lf 7449862223) (lf 130857723101360)) (node (node (lf 92919001391241) (lf 286750) (lf 92919001391241) (lf 92919001391241)) (lf 11879702673) (lf 136354006220952) (lf 1153060609606910172)) (node (node (lf 1677910023) (lf 138550545711156) (lf 1677910023) (lf 1677910023)) (lf 4094074925) (lf 140202833862871) (lf 3490073)) (node (node (lf 34636696870935) (lf 139654889193596) (lf 34636696870935) (lf 34636696870935)) (lf 1630279) (lf 1108012517094375590) (lf 3162443))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 53331750363153) (lf 2056371)) (node (node (lf 113261375774854) (lf 11274616867) (lf 113261375774854) (lf 113261375774854)) (lf 33538661834773) (lf 68725987057755) (lf 9408965512754617893054)) (node (node (lf 1261021641035644936) (lf 16644595832) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 851282596235411612) (lf 141302345490653) (lf 3309861)) (node (lf 1368227) (lf 4899528773) (lf 893035) (lf 3408215))) (node (node (node (lf 1543626759) (lf 85772107743256) (lf 1543626759) (lf 1543626759)) (lf 12684992677) (lf 14698569875) (lf 140754200477880)) (node (node (lf 10403094675) (lf 15436374118) (lf 10403094675) (lf 10403094675)) (lf 3422871575) (lf 139103322218701) (lf 3227907)) (node (node (lf 10404368998033204142098) (lf 126458199326806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341871) (lf 9445746397715736690848) (lf 3391797)) (node (lf 125905424130181) (lf 1794253) (lf 16980484301) (lf 3490145))) (node (node (node (lf 40133852209159) (lf 138548666662936) (lf 40133852209159) (lf 40133852209159)) (lf 12819243183) (lf 122610110882003) (lf 16846119099)) (node (node (lf 3556941829) (lf 126455112319016) (lf 3556941829) (lf 3556941829)) (lf 8254890043) (lf 69825498701903) (lf 3293453)) (node (node (lf 10478164980977407000588) (lf 136354743648356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 680003) (lf 129757741858980) (lf 3408193)) (node (lf 127005338443943) (lf 14027432133) (lf 17114718415) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 14966972615) (lf 1007715)) (node (node (lf 42333143965709) (lf 548894) (lf 42333143965709) (lf 42333143965709)) (lf 797232803100295312) (lf 6376087635) (lf 1153060608667254972)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 8389107757) (lf 1008928926708973774) (lf 3293467)) (node (lf 10551960982613777367054) (lf 47833655336967) (lf 6913040457) (lf 3293515))) (node (node (node (lf 9463472261) (lf 9663922192) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 15101206733) (lf 1126035161941164210)) (node (node (lf 44533509398537) (lf 548899) (lf 44533509398537) (lf 44533509398537)) (lf 1387137825643986964) (lf 8389402717) (lf 17249067257)) (node (node (lf 119307817394325) (lf 17047249022) (lf 119307817394325) (lf 119307817394325)) (lf 516155) (lf 141302345490641) (lf 3309863)) (node (lf 29140078370853) (lf 5436416069) (lf 1941739) (lf 3539287))) (node (node (node (lf 4765048839) (lf 92369177608216) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 186923151409220) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 16644333688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170428463366166) (lf 1135030266232520908) (lf 3326211)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 17047216314) (lf 106993846205060452603936802) (lf 3359031)) (node (lf 6641602578041397330052) (lf 1925327) (lf 139104127590573) (lf 3228003))) (node (node (node (lf 40133852274697) (lf 92369446043676) (lf 40133852274697) (lf 40133852274697)) (lf 12819226767) (lf 122609976533143) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 16845873339) (lf 52232909938719) (lf 3457297)) (node (node (lf 88521223397517) (lf 15772467302) (lf 88521223397517) (lf 88521223397517)) (lf 1728707) (lf 1892455) (lf 3547567)) (node (lf 1035923583015338118) (lf 14832738501) (lf 140203773452463) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 385069) (lf 16040714383) (lf 679987)) (node (node (lf 112710479126669) (lf 15033171998) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 16846135515) (lf 1720444884831944766)) (node (node (lf 118207768879251) (lf 15301640259) (lf 118207768879251) (lf 118207768879251)) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3490077)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 6912811049) (lf 3293521))) (node (node (node (lf 13221601413) (lf 9664266256) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 1728595) (lf 17114783975)) (node (node (lf 7674638247921714299016) (lf 1335368) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716973625493) (lf 68725987057693) (lf 141304224751841)) (node (node (lf 7969822190145161576596) (lf 15435874376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 516127) (lf 141302345474257) (lf 3244331)) (node (lf 55528894275589) (lf 12101424440460528091144) (lf 1941613) (lf 3277149))) (node (node (node (lf 13355786375) (lf 10201137176) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 186923151294484) (lf 8523833435)) (node (node (lf 3556941843) (lf 17046986878) (lf 3556941843) (lf 3556941843)) (lf 136901614280857) (lf 1135030266232406172) (lf 3490053)) (node (node (lf 119859250954395) (lf 15033262176) (lf 119859250954395) (lf 119859250954395)) (lf 175926021685296) (lf 7315693667) (lf 3522871)) (node (lf 1368103) (lf 5436448837) (lf 1957999) (lf 3457381))) (node (node (node (lf 79791760533807327459983364) (lf 117658213859356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 9076770979996205891734) (lf 1711436585126035516)) (node (node (lf 810731505810817156) (lf 12080185396) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550824091) (lf 69825364418591) (lf 3326229)) (node (node (lf 121508719730843) (lf 16643981419) (lf 121508719730843) (lf 121508719730843)) (lf 6778593349) (lf 6912794663) (lf 3293509)) (node (lf 26940786663433) (lf 15906480269) (lf 17248936173) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 5436465167) (lf 17248919729)) (node (node (lf 84122371432581) (lf 136349911810076) (lf 84122371432581) (lf 84122371432581)) (lf 3288670225) (lf 136903762043033) (lf 141304224653501)) (node (node (lf 17044108140551) (lf 12080472116) (lf 17044108140551) (lf 17044108140551)) (lf 4094124061) (lf 123710025195735) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 17047576702) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 125907840311429) (lf 1108016365720846534) (lf 3424585))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 53331750412305) (lf 2023603)) (node (node (lf 9961593105863934074886) (lf 16643981342) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550824083) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (node (lf 1261021641035644936) (lf 1925187) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971885) (lf 193520556802128) (lf 3522847)) (node (lf 417827) (lf 963883583311200390) (lf 1621361843396968488) (lf 3490133))) (node (node (node (lf 1543577607) (lf 136349106503696) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 5839151123) (lf 136905775325369)) (node (node (lf 1812111379) (lf 15301640227) (lf 1812111379) (lf 1812111379)) (lf 846777897163456660) (lf 139103322218715) (lf 3187075)) (node (node (lf 17044376608787) (lf 17046683720) (lf 17044376608787) (lf 17044376608787)) (lf 4228341791) (lf 8302034753247350751392) (lf 3211569)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 16980484325) (lf 3375457))) (node (node (node (lf 13356032135) (lf 10201423896) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 1540278906820018198) (lf 16980598971)) (node (node (lf 3556974613) (lf 117659019165736) (lf 3556974613) (lf 3556974613)) (lf 4228358203) (lf 53332690001999) (lf 3178761)) (node (node (lf 51129237069845) (lf 126459138850916) (lf 51129237069845) (lf 51129237069845)) (lf 1597507) (lf 13134568224772871192612) (lf 3309885)) (node (lf 6912532487) (lf 7315497029) (lf 17114718439) (lf 3228009)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 101716168319113) (lf 14027448519) (lf 1153052362329948336)) (node (node (lf 684626317392527492) (lf 1335326) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686313) (lf 136354476007576) (lf 1153060609606910140)) (node (node (lf 5838675991) (lf 139650057355316) (lf 5838675991) (lf 5838675991)) (lf 4094074909) (lf 140202833862863) (lf 3522841)) (node (lf 10551816850382935736334) (lf 47834058006599) (lf 1108016365720617126) (lf 3195211))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 12396576851988690042896) (lf 1859795)) (node (node (lf 1187857) (lf 11275624488) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 8389369947) (lf 141304359002361)) (node (node (lf 153933305790472) (lf 16912449603) (lf 153933305790472) (lf 153933305790472)) (lf 1135011022429913260) (lf 123710025212065) (lf 3162407)) (node (lf 1466531) (lf 40136939708425) (lf 909419) (lf 3424599))) (node (node (node (lf 2617368583) (lf 10200793112) (lf 2617368583) (lf 2617368583)) (lf 11611185293) (lf 981902380672499858) (lf 1153058410315055288)) (node (node (lf 10403111059) (lf 1335403) (lf 10403111059) (lf 10403111059)) (lf 170428463464486) (lf 123709890863261) (lf 3252619)) (node (node (lf 10404369013426366930962) (lf 14362173526) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8523341855) (lf 9445746396616225063072) (lf 3424565)) (node (lf 99517413499013) (lf 1925325) (lf 16980484269) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 119311441748167) (lf 9372081034554964132026)) (node (node (lf 83417800140907063963435012) (lf 11275165736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 94905178124558541550665754) (lf 53332689936415) (lf 3211535)) (node (node (lf 10478164998020038606868) (lf 138553766936676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 811075) (lf 125909249589412) (lf 3440961)) (node (lf 127004935774343) (lf 14832771277) (lf 17114718383) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 828755251310133384) (lf 16040714439) (lf 1007699)) (node (node (lf 9887797121271134814221) (lf 1597470) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1466419) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 5838725143) (lf 14362894422) (lf 5838725143) (lf 5838725143)) (lf 8389107741) (lf 1144037465621479630) (lf 3326235)) (node (lf 88521223381137) (lf 56629748359175) (lf 6913040425) (lf 3342667))) (node (node (node (lf 11074084997) (lf 92368640737296) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 14027432081) (lf 17114800375)) (node (node (lf 10035389073414974177288) (lf 1335363) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1387141674136010772) (lf 6510321693) (lf 141304358969569)) (node (node (lf 119307280490633) (lf 14362001480) (lf 119307280490633) (lf 119307280490633)) (lf 4228341791) (lf 123710025113761) (lf 3408169)) (node (lf 29139809902597) (lf 44535120437257) (lf 1958123) (lf 3391835))) (node (node (node (lf 79187223900077411688054791) (lf 98966247473176) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218125) (lf 186923151409172) (lf 8523849851)) (node (node (lf 1220629) (lf 16912449571) (lf 1220629) (lf 1220629)) (lf 1396149972701069334) (lf 1008927827197264028) (lf 3350935)) (node (node (lf 120409073885339) (lf 139652339056726) (lf 120409073885339) (lf 120409073885339)) (lf 17047216302) (lf 15504023779) (lf 3408183)) (node (lf 8412526040113757855906) (lf 1794243) (lf 130307497500845) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 98966515908636) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 9076798002144061571270) (lf 1711436586065690684)) (node (node (lf 99516339658901) (lf 139649252048936) (lf 99516339658901) (lf 99516339658901)) (lf 12819325107) (lf 69825364451359) (lf 3178773)) (node (node (lf 103914654638235) (lf 136354877866086) (lf 103914654638235) (lf 103914654638235)) (lf 1859779) (lf 6913024039) (lf 3178821)) (node (lf 1384489) (lf 15906480325) (lf 131407143362735) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 483373) (lf 8781650092566125265038) (lf 1666398938913718322)) (node (node (lf 112710479093893) (lf 15301640222) (lf 112710479093893) (lf 112710479093893)) (lf 483379) (lf 14832853147) (lf 1720444884026638398)) (node (node (lf 118207768879239) (lf 15302418532) (lf 118207768879239) (lf 118207768879239)) (lf 103916399665309) (lf 1585320401457348688) (lf 3522845)) (node (lf 88521156264080) (lf 127008023109831) (lf 8121000009) (lf 3375445))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 712787) (lf 17114783959)) (node (node (lf 7674638256168252850316) (lf 14362001443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163571364) (lf 8389369933) (lf 17249050849)) (node (node (lf 7969822186296669536392) (lf 876616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1040447) (lf 123709890896033) (lf 3260715)) (node (lf 88253503491431971867082756) (lf 630851) (lf 68726792429645) (lf 3342685))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 3288719375) (lf 1761367) (lf 8523833403)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 136901614182553) (lf 1826911) (lf 3514795)) (node (node (lf 981886983818403986) (lf 15772418144) (lf 981886983818403986) (lf 981886983818403986)) (lf 21475344444) (lf 6778806309) (lf 3391803)) (node (lf 3154452519) (lf 6241787981) (lf 69826438291535) (lf 3359079))) (node (node (node (lf 79791760605864921497911300) (lf 123155772080156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719401) (lf 9076798002144061472918) (lf 141304224768189)) (node (node (lf 810733704834072708) (lf 117659824472116) (lf 810733704834072708) (lf 810733704834072708)) (lf 16845856923) (lf 69825364353055) (lf 3211543)) (node (node (lf 103914654638229) (lf 16644923512) (lf 103914654638229) (lf 103914654638229)) (lf 4899512325) (lf 61029808136231) (lf 3227975)) (node (lf 3288670247) (lf 1695823) (lf 16040960209) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a330c5b30cc1 0xe4c231498f867a 0xe6427384629323 0x1c2440787ca9327) (w 0x73c19282c6932b 0x724163499781f6 0x1a724cdc0fb1333 0x267e1a7899d8cae)) (q (w 0x11524d0c43f08c9 0x1a724d1c6750c2e 0x207c3ed49a58c2e 0x1b8c3d584688fb7) (w 0x2824d3c12f0e0a 0x39c15949a987f2 0x11da4d6c2991357 0x1eaa4d7c63f0a26))) (q (q (w 0x20a43aa49b19052 0xb444dac7051367 0x39c4dbc2990256 0x26ee278899e9373) (w 0x1f244dec81f1039 0xfe41fa8188937f 0x1ac037800c9383 0x2716087812a9387)) (q (w 0x271e312862b0d45 0x62c4e4c2f302c1 0x26c438249cb8306 0x1a7430c82d0939b) (w 0x1b7c416875b139f 0x27463d787b30db6 0x214423828711e5 0x187423249d38102)))) (q (q (q (w 0x275e14c82d093ab 0x198c34649d9822e 0x277621f845693b7 0x824efc63f08f5) (w 0xea24f0c0f101f2 0x278e23c847b0c82 0x206c4f2c829104d 0x13f433c869d13cf)) (q (w 0x83c16049e98cae 0x45c233420f858a 0x11924f6c43f13d7 0x10fc08b84fd13a2) (w 0x11e4312847e93df 0xc3c06f82b288f3 0x9bc0fa447f8c3a 0x276e35789da93e3))) (q (q (w 0x27ce485890d121e 0x27d648685c71205 0x24e24fbc6210d19 0x27ee4a189f98912) (w 0x207c38c49fd90ba 0x209c41488088e33 0x20a43cf49ff8c8a 0x203c38d4a018f56)) (q (w 0x207c3b6471b8e9e 0x281640b878e9407 0x1f1a503c6630d21 0x282e4138a099052) (w 0x280422c4a0d8a4a 0x1b8c3ff861e941f 0xb6416e88f28fff 0x284e35b86529423))))) (q (q (q (q (w 0x1d3a50ac6af0c95 0xb6c3294a17901e 0x24e424289369433 0x28764d9874a9437) (w 0x207c3d04a1f859e 0x15aa511c7c91443 0x28243d54a258b8e 0x1f32513c51f1413)) (q (w 0x28ae3b88a298f9e 0xd6c516ca030e99 0x28c640787a2945f 0x242a519c1cb0add) (w 0x28d650888df05be 0x8da51bc6630d1d 0x6ac0e281cb12d6 0x28ee19f869c9473))) (q (q (w 0x281a51ec8290ed5 0x164c4ac4a3f8d66 0x290e4d9876a9483 0xad2522c6270581) (w 0x18ec4ab4a478532 0x171c34a4a498c6e 0x1c7636f871c9497 0x2042526c1cb0435)) (q (w 0x293e3e686450dbe 0xf1c3a087c50f29 0x17bc11b4a51844a 0x295631d864e94a7) (w 0x1a4252bc2a50581 0x1d0a52cc4a90606 0x291a3a1c2250dae 0x207c4054a1f943e)))) (q (q (q (w 0x291c52dc6450e9a 0x287e14c8a1e94bb 0x149a52fc9a508c5 0xca43484a618f92) (w 0x2996199836294c7 0xd8a380c8070e01 0x91c11b4a679456 0x29ae40f874c94d3)) (q (w 0x24b646a892d0041 0x134c536c5cd0d29 0x1e9c3e7875094df 0x29ce22c82b514e3) (w 0x121c49b4a758532 0x288c2934a779286 0x29ee274852494f3 0xd8c51eca3d104d))) (q (q (w 0x29e653c845c94fb 0x193253fc7cf0f4d 0x21b2540c6370d5e 0xb6c3264a83896a) (w 0x14e629c8690950b 0x85a543c1991139 0x2032544c1ab035a 0x2a363b78a8b901e)) (q (w 0x191422c8a211015 0x1f7a548c43f151f 0x197434e47df9052 0x2a562e386089527) (w 0x151254bc665094d 0x132c1ec4a99899a 0x2a7630e84589537 0x8623a0c7410449)))))) (q (q (q (q (q (w 0x13445314a9f83de 0x11340aa84a69543 0x2a8e4d28464889b 0x1d3416886d90ead) (w 0x82552ca470532 0xd7a44bc88f112e 0x285c4104aa79486 0x2aa64078820942f)) (q (w 0xaca555c5db0c19 0x1ad44ab4aad945a 0x2ac61af833f155f 0x2abe33c8657155d) (w 0x19e416789b31035 0x21ba559c657067e 0x137c51d4ab58d6a 0xb3c080861913c6))) (q (q (w 0x1b8c3aa882705aa 0x2ade19f83630ed6 0xd7a55cc33f059d 0x2a9c1674abb8ed6) (w 0x207255fc33f157b 0x2b061af8a039406 0x1ed2561c3111565 0x2b163ae846b0dc2)) (q (w 0xaca563c66d0c69 0x1aec4364ac98c3a 0x2b3635d864a9597 0x1fd2567c33d109d) (w 0x2b462f283c7140a 0x1b7c41687b314bd 0xb3c3ac875b0db6 0xd92569c33f09d2)))) (q (q (q (w 0x1ad43254ad5862e 0x2b6640787ae95af 0x2b762318adb905a 0x2b4c30c861d1476) (w 0xd141b14ad389d2 0x1f2c407878695bf 0x2b8610486108f0f 0x198c3514ae383e6)) (q (w 0x2b9e407875895cb 0x1a741678ae9905a 0x1de03b883295d7 0x1cf4576c8070d99) (w 0x15ac4314aef801a 0xc84193823695e3 0x34576879095e7 0xbfc3374aed878e))) (q (q (w 0x2bd6152863501aa 0xac24dfc9bf0cf1 0x201c3c84af78532 0x2bee274846295f3) (w 0xde41be85bd15e1 0x1e7c40d84550cea 0x195c23187ab0dc6 0x2ad425a843f09d2)) (q (w 0x160c35d838d10da 0x2bc6278884e956b 0xdf443185d30ad5 0xcfc1b14afd86f2) (w 0x2c062e9856c95ff 0xb3a581c3030581 0xcac11b4b058532 0x134c54d4b078646))))) (q (q (q (q (w 0x2c2613880ac9537 0x1494585ca0b0d39 0x1b52586c34509e2 0x28cc43146d58dae) (w 0x86a36bc37906fa 0xb6c0e5856d0c0e 0x1ad4561886e9467 0x2c3e42b8ac38532)) (q (w 0x19b457a80d714f1 0x21a40d681c5046e 0xa9431a886d096a 0x18d417a82be95eb) (w 0x86c14782370546 0x72457a80209623 0x194423784731622 0x1ad4561885705b6))) (q (q (w 0x19c0ee81ad06e6 0x2bd643684b510d2 0x19e418182c7161d 0x115422e861701ae) (w 0x1e1436c87a1103a 0x1a41058207077a 0x12d40ee838d15ea 0x1b5c587420b90da)) (q (w 0x21b425a81dd0416 0x115430e82ce8417 0x3bc18b836095eb 0x46c2f2800104c2) (w 0x1b2c37b86ff0fea 0xb5c3c6878f0d8e 0x138c30e8443078e 0x267434d845508ba)))) (q (q (q (w 0x209c3b687a31376 0x1b8c36c86db0eaa 0x19d440d881d1042 0xcfc32b86d70b7a) (w 0xa4c43788570c1a 0x10b441986b51586 0x82c21084290846 0x77431c857503da)) (q (w 0x216443385830b0a 0x82e43684b510be 0x19c16bc1ad03e5 0x1aec55a820b0daf) (w 0x20ac4dd884e8417 0x20b42f2869a956b 0xb3c27687590db6 0xdfc0774b0f95d6))) (q (q (w 0x1874150845508ae 0x1b2c37b87f5161e 0x89439c873b0d8e 0x19e41228309062e) (w 0x12d43d0881d0cea 0x2ad2365c33f0cae 0x2b0c3658ab58db2 0x1ad4437820b04b2)) (q (w 0x219c42881dd0aea 0x82e35d886d096a 0x2b0e22a83790ad5 0x1eca588c7c90a41) (w 0x2c563ad8b138f9e 0x12d458bc7c70a41 0x1b8c3d584629633 0xb8258cc43f1632))))))) (q (q (q (q (q (q (w 0x3cc52b4b1b8572 0x2c764cd802114af 0x2c5e3d586e3162d 0x82c42e4b1f88c6) (w 0x2c8632b86748417 0x218a591c33f1609 0x199431a4b258ade 0x12dc0758456964f)) (q (w 0xf642ec82369653 0x1a5434886650cce 0x192a2ecca9b160e 0x146c31c8a9b8916) (w 0x182a595c45f0416 0x2ad440e4b2d8b7a 0x12d432b8b2d0cea 0x2cbe5788aea956b))) (q (q (w 0x2cc63328635052e 0x1a72597c33f165d 0x1e7c371882715e2 0x2bf4597861d08aa) (w 0xcfc4348b3107b2 0xde41be8b2495e3 0x1b8c3cf8afd88aa 0xb3c31a87550572)) (q (w 0x2bc430b86190caa 0x17341ec4af1867e 0xca453186950cca 0x2bc425484b7109a) (w 0x2ad4436886906e6 0x215c16d81f304d6 0x161403381dd035a 0x11bc42e839f0b06)))) (q (q (q (w 0x1934595885f0c96 0x213255ac20b0c72 0xc44187886d0bb2 0xb840f68abf10d2) (w 0xa6415581dd035a 0x13c41a78aea95e3 0xdcc5784b258cae 0x1934595885f073e)) (q (w 0x21bc55a820b0c72 0x2bc640d8678956b 0x1d5442b86e30622 0x9bc0f982cf05b6) (w 0x193423886ab0666 0x187421f885f0c96 0x19c0ee81ad0c2e 0x1e8c57e4b2b896a))) (q (q (w 0x195433c88210db6 0x122c238885d0d46 0xb6c10288570622 0x2cac25a85830a36) (w 0x19343258585156a 0xe9a57ec20b0c72 0x9bc355841508e2 0x19c0d6837303e6)) (q (w 0x192c2c28ab515fa 0x2c1257ec20b0c72 0x118c3d986df0eb6 0x28ac1af4b2b8666) (w 0xb6c42b4a2b8a42 0x217c0f9843f1656 0x1a9423884df04de 0x198c325864d0d46))))) (q (q (q (q (w 0x19c0ee81ad071a 0x2cac57e886c9657 0x161431c820b156a 0x2ad63ad82d48417) (w 0x26b257ec61d08a9 0x288c2904b2b8622 0x2cc63a88b2a965f 0x2cba599c7a70dbe)) (q (w 0x11c43254b2f896a 0x2cde18882b2966b 0x19e259cc43f08c5 0x28b41af4b3b9582) (w 0xf6259ec2b3145b 0x1844305840f0ba2 0x117c24545d186e6 0x26fe4df8520967f))) (q (q (w 0x92e308824b0c11 0x1aac335826f06a5 0xdcc1d384150d46 0x2cd43554b4180ce) (w 0x2cd659a86a29687 0x2d0c137835305f6 0xbee2c286391682 0x2d06304824b0bb5)) (q (w 0x2d16135820903e5 0x19da5a3c66b046d 0x6b45714b499406 0xa641888abe95c7) (w 0x2b8c13586109697 0x2d3658a82d295c7 0x2d3e1d3840f0c21 0x1f3c3c54b5186e6)))) (q (q (q (w 0x1c3e370870e8f17 0x21da5a9c37d08a9 0x10842934b5581c2 0x1b6430887c916af) (w 0x2cb432b8675103a 0x193416d8209121e 0x2cb625a85850c72 0x11745acca311041)) (q (w 0x15bc2de83790cea 0x185c22b4b5b8ada 0x20843d38b5d8cf2 0x1d3c3a886db0dbe) (w 0x12d418889ad0e9f 0x2cb65968b5f81ce 0x2d8636786cd0019 0x6cc0dc8b5b12e1))) (q (q (w 0x1d3c15982b70c32 0x115a5b1c4b50622 0x208430e86db0f46 0x2d963a786790566) (w 0x2d9e36c87070261 0x2cb42c18b6311ed 0x2d8e10580e705f6 0x10fc22b8a0115f5)) (q (w 0x2dae1888b6496d3 0x195c10580e7096a 0x129406a4b6396c6 0x74c31a80210cde) (w 0x8c411782b9057a 0x6b40f982e116db 0x240a5b7c64d0ce2 0x2dce46f8b718b46)))))) (q (q (q (q (q (w 0x182c30883f10bb5 0x8c45bbc26b16eb 0x4c25bcc1f3044e 0x89c5bb4b7b80f2) (w 0x6b44b58b7783e6 0x6b44788b7696fb 0x19c45be85a30ce2 0x16f45b7856c96ef)) (q (w 0x268a5b7c6570cea 0x15b42b785bd06f2 0x2dbc48781f316da 0x19c40d687a1103a) (w 0x10843084b7d896a 0x9ac5c0c52716ff 0x224a5c1c1ad03e6 0x12d45c14b8589e2))) (q (q (w 0x11cc5be86d90f92 0x146c325848b08de 0x82c5968b6316ee 0x19c2c2858305f6) (w 0x18e432683730c72 0x13a458b8afa96ef 0x2e0e2748b18962f 0x2de25c3c51b0915)) (q (w 0x19c42c28067035a 0x2de610582fb165a 0x2e2633a861905a5 0x2bd25c5c4f11135) (w 0x1d5c1bc8af58f46 0x208436c856f0db6 0x2dbc5be8b6d067e 0x7cc5c3847308de)))) (q (q (q (w 0x19345bc894711fa 0x2cb45b18b770c96 0x18e41b982fb096a 0x160c03381dd035a) (w 0x2bd217dc6710416 0x208437186db0eaa 0xfb41c44af59036 0x15b430681d3165b)) (q (w 0xde457a86750b7a 0x1d5408082d495eb 0x206c22486e316da 0x16f42e4867507b2) (w 0xcfc57a856b0ade 0x8c432b86970ce2 0x137c21e89e295eb 0x4bc29084550202))) (q (q (w 0x1b6c38387c90f46 0x2d8e40e88210db2 0x6b40f98af505c1 0x2cb257ac4b503ba) (w 0x11245634b2d8086 0x2bd413581f2958f 0x240a57ac1ad0c72 0x2daa5b6c8fd06fa)) (q (w 0x1d0c3fd4b6b81ce 0xc545bbc30916df 0xcfc55f8b79961e 0x2df632b88ad11de) (w 0x25a433c833f16f1 0x1e42d18b63118e 0x12d432b837316fa 0x10842de860c96c7))))) (q (q (q (q (w 0x2e1e293867516f3 0x1b6436d87c91042 0x1e8e25a87a10f46 0x2afc587828316ed) (w 0x24fc45d833f156e 0x10f430e8b7d16c6 0x1e8c25a837308aa 0x4040954ab78cae)) (q (w 0x137c371847b0e0a 0xcfc1678aeb0eaa 0x114621e861d08a2 0x12d43e3881b170d) (w 0x1fd440b86c895d7 0x13b42d785e5001a 0x28ec34d81a7021a 0xcfc587c2cf05aa))) (q (q (w 0x2bac3718755104e 0x114422b80d901ca 0x9ac3d18ab706d2 0xdcc57a81f304b2) (w 0x7740d686390aea 0x195c2c1858500ce 0x192410584b5073e 0x15bc5b6445185f6)) (q (w 0xb3c30e845506f2 0x2bac19f86e30eaa 0xb6c10282090f46 0x16140ee8b6b08a2) (w 0x82c25a86570b06 0x2ade1f3867488a3 0x1e4436c83c7103a 0x138c1b186cf0eda)))) (q (q (q (w 0x88c13085e30d9a 0x2c3c006869b0d3a 0x115c37180e5104e 0x12d432b87a315d6) (w 0xb54082810d06d2 0x2bd6167861d034e 0x19e4581c0d71605 0x1e8440e8b6d08ae)) (q (w 0x1db410186d90ae6 0x9ac303836303e6 0xa5c30e8af504fa 0xde40ee81ad059e) (w 0x181e32b84b516d6 0x2bac57ac27d06c5 0x1e443d4aeb8ed6 0x1d543034b0f90ea))) (q (q (w 0x195c2ba8aeb0dc6 0x181e2c28067067e 0x1d725b1c0d708b9 0x1db41b14b778dc2) (w 0x1e843d186d904fa 0x1d54167861d08aa 0x77419f8aeb0dc6 0x195c25a86070b0a)) (q (w 0x149c3c383bc8c0f 0x2df615280208f0f 0x2ae25c3c2c11336 0x1154371861d0eaa) (w 0x2e3e0f68236971b 0xbec10584510c0d 0x181e0738a4688a3 0x24ea3a9c6e10ea5)))))))) (q (q (q (q (q (q (q (w 0x8925c8c38306fe 0x16f433a4aef95de 0xe41fb83889727 0x72c519856d0ade) (w 0x19bc11781f2972b 0x112c15283cd0c6a 0x15b402180210712 0x19c0d683730ad6)) (q (w 0x72c1c483cf0d6a 0xdcc2b5856d0086 0x35c08080d4972f 0xf642528131025e) (w 0x251c47b80790b92 0x207436c87070d6a 0xa9431a86550cea 0xdcc0e980210896))) (q (q (w 0x16f42da8067035a 0x212c21687869733 0x251c47b80bd00f2 0x9c413586b50c0a) (w 0xe2401c803d03e6 0x2e642b7837907ee 0xe341b98b97172a 0x1e1e3388067035a)) (q (w 0x18643a7c74f0565 0x2dac18880e71097 0x2e5e35a890e96d7 0x18e4228878716be) (w 0x12d41cf820b0b06 0x2dac105478785f6 0x1cf41124b99896a 0x1c1c1dd81309737)))) (q (q (q (w 0x117453c87a10db2 0x185c33a4b9d86fa 0x2e744b84b9f88ae 0x2e8625a86b5128e) (w 0x2e823c8c791078d 0x1e1c17d820b08a2 0xc9418f82369743 0x2e1e16d8b871747)) (q (w 0xb1c16081c916f9 0x2e9635a898696fb 0x2e945d186b51115 0xdcc0f682db16fa) (w 0x19e25d2c067035a 0x2ea622a8ba78c2e 0x2eae36c87a1103a 0x25c45d6c5a311ed))) (q (q (w 0x2e9435a8baf928e 0x11445cb80e101ae 0xbec3c38b991742 0x39c53c44518416) (w 0x1e1e4b7890d06fa 0x2e8635a86bb1319 0x251459ac6631669 0x2dfc3c34ba5928e)) (q (w 0x7cc5428209166a 0x6b43268b4304de 0x2a145d6478780ce 0xdf453c80e7121e) (w 0x2dfc2108ae296ff 0x2e943c389710c9a 0xb123c3c0671742 0x2dfe1948a630c5a))))) (q (q (q (q (w 0x222c2ec81ed1759 0xdcc4c6898712e2 0xd4a5d6c4b7035a 0x8245ba8bb18456) (w 0x2cd4137898303e6 0x2e945d6864d1686 0x161403381ad0c72 0xb6c47a4b35873e)) (q (w 0x4bc0738079121a 0x1a40984ba58256 0x2ece16d8b7c975b 0x18e43c38ba11669) (w 0x175c2b647878b0a 0x19ac10283d9046e 0x9bc35181f30cd2 0x192c3268b4308e2))) (q (q (w 0x2e8403381ad06e6 0x161431c8983131a 0x29e22ebc39f0b06 0x171c2b64b35896e) (w 0x1d3440f8706976b 0x171c596856a976f 0x2e843268bb515c6 0x18e41b987870bae)) (q (w 0x175e2c1858500ce 0x1a5415d824d03a9 0x15ac021838907ea 0x2c6e1028b1a8f0f) (w 0x18223c3c5d30f0d 0x9340eb4b2d87de 0x173459686950576 0x19942dd83d90f0e)))) (q (q (q (w 0x6b41b98b1b0c6a 0x192c237864d040a 0xe7c2c185850c72 0x1e8454e82b483af) (w 0x21ea3a6c6d90e9a 0x13c4448478781c2 0x2cb612682c09637 0x75a5dcca1d1571)) (q (w 0x39c15a41d78d76 0x4241a789b89777 0x1a44324847a977b 0x149c29284a909be) (w 0x18425dfc6330c5a 0x2efc2108bc18d76 0x199c2e882369787 0x11bc31a85bb0cca))) (q (q (w 0x86c5e186bb0c96 0x4c41b1806904fa 0x1b8c382876b0f8e 0x26e418187550202) (w 0xcfc14c8abf1572 0x75c0ee81ad01ce 0x82c22885d703da 0x75e31c85850b06)) (q (w 0x3842e38b6d14f1 0x21dc3058421096e 0x19342ec820915c6 0xdcc0eb89090d76) (w 0x161403381ad0c72 0x75e0f6820b073e 0x75c2ecc6bb1509 0x265c11b41d78c72)))))) (q (q (q (q (q (w 0x1e263fe8788932f 0xaa25aac0e716a9 0x42444942a981a2 0x2ae430c8a3a9787) (w 0x1b8c413c755104e 0x62a5e2c5250f8e 0x1dbc1b14bc78132 0x1e403a88369793)) (q (w 0x4c44ca85269797 0x2f3e2ea856c979b 0x1f425e8c10905a9 0xc0c3ae8bbf0dc2) (w 0x18d414b8abf1572 0x1b862e683d90cca 0x2b323aec6bb0c99 0x26d40984bbf88de))) (q (q (w 0x1d725e9c0e7160a 0x10843704bd58c72 0x11cc3248ae30c16 0x16140ee863906e6) (w 0x7cc1358231073e 0x75c5ea8067035a 0x160c10584510bae 0x1b8630c869c83af)) (q (w 0x12ac5764ae39572 0x148406c80e5021a 0x1c143e38131025e 0x10a421188270dc6) (w 0x26d40974827978a 0x2b325ecc2d517af 0x18e45df863903ae 0x2efe510870683af)))) (q (q (q (w 0x394038813108b2 0x2f76259845497b7 0x2f7e3aa8bd11151 0x325f0c33f03ba) (w 0x434362c6c70d8a 0xb0418e8ba50ec6 0x24bc46b80d701c2 0xa8414f82970606)) (q (w 0x25ba363c299121a 0x1e41be88f5172a 0x2434363813108b2 0x1b1e4a2861d0532) (w 0x4c41da84530a4d 0x24345ca88f500f2 0x25bc2b781b31776 0x1d8e4a2837906fa))) (q (q (w 0x209c5d2c4f11151 0x7745ca88f500f2 0x24bc46b8981128a 0x168c5d988f4904f) (w 0xdcc06b882712de 0x209e4a28067035a 0x23d444482db1639 0x4c422e8079096e)) (q (w 0x19c0d68373104e 0x19244f14827928a 0x269447a84df0436 0x1e408081b3087a) (w 0x26e45dd845900d2 0x209c48680e717a6 0x1d6436d882d0ec6 0x19c0ee83731572))))) (q (q (q (q (w 0x2f6a3b1c33f128a 0x1d8c30e86c706fe 0xd7c13e823b0606 0x1dac3cf87c706c6) (w 0x2f8437187050e96 0x25141cf858306e6 0x2f122c1c5d7067e 0x9f43088421174a)) (q (w 0x1b1e19f876b06c6 0x160c36386e317bd 0x175c2c281dd067e 0x175e2d1896e8b07) (w 0x160a363c34f17a1 0x75e105845103ae 0x22a2228c4b708ad 0x1d6c16a8583867a))) (q (q (w 0x43c23387b30dbe 0x1d8e21f81dd071a 0x82a413c48b0ca1 0x1d8e0eb89550ec6) (w 0x119a4f1c9b10e95 0x43c4e28b1d939a 0x12dc2904b95887e 0x2d365a68466974b)) (q (w 0x224a5d9c10f0532 0x9145284bc589d6 0xcec33a86790b5a 0xf740d38619053e) (w 0xb541b484e709c2 0x1154290852705a6 0x1e7c3e3881b0eb6 0x1eac3d986e30dbe)))) (q (q (q (w 0x10fc25a810f08ce 0x2d1e2dd8b468dbf 0x1b7e0ee838d0dbd 0x2f4e22b8bbf0255) (w 0x2f6e0d181a71775 0xcfc55c89b315d5 0xb6c4134aeb92ae 0x2e6447f851b0c72)) (q (w 0x82c0eb87630dbe 0x18743d18456904f 0x2baa3d1c4b50c32 0x137c5884aeb8d6a) (w 0x255c3d086ad0db2 0x185c32a865708ae 0x9ac25a87a315d6 0x18e441381f304de))) (q (q (w 0x161403381dd035a 0x75c3b182fb0dbe 0x2e1c0f947a38416 0x20745574827835a) (w 0x149c5bc8b88955f 0x1b8c36d87550f96 0x43409787050e12 0x1b3c36689c3001a)) (q (w 0xc5418482250e7a 0x245425a881d155e 0x4ba36dc94f117e 0x270c00686e3821a) (w 0x89439e86cf0d9a 0x1db455883150612 0x239c36d86d90e0e 0x209c12c826b03da))))))) (q (q (q (q (q (q (w 0x36407280e110fa 0x2e6447f87a301ae 0x245445f894f12a2 0x19c0ee83730dbe) (w 0xbec0eb820b0b0a 0x203c384420b8ec6 0x4ac366c76f05f7 0xd1444d46cf86c6)) (q (w 0x1b7e1a288928db7 0x35c095470986c6 0x1d8e19e82d48e7b 0x82a3d1c43f17a5) (w 0x198c352420b8d76 0x43c084889a904f 0x2ac60d68b449387 0xb52575c43f15f5))) (q (q (w 0x82c54d4b118666 0x75e28d81d70c72 0xad2105c373074d 0xa641694b45976e) (w 0x840e98aaa970f 0x2e2630e84669557 0xb0416382a51555 0x2e66366812e9557)) (q (w 0xcfc59d4bdf86ca 0x207433a4be18cae 0xc4433b46d98db2 0x2f8e0718130903b) (w 0x2c125bcc27d16f1 0x19c1054be5954e 0xacc30c867897cf 0x2fae1998b3c97d3)))) (q (q (q (w 0x2f92388c8150e21 0x117c1d34be58622 0x13ac4544bed86e6 0x2fc6504852497df) (w 0x22425f9c5a31101 0x252a5fac89900f2 0x23da5fbc9370b46 0x25c25fcc8e709d2)) (q (w 0x2e5a5fdc9470b46 0x19f25cbc8ff15a6 0x1d445f44bfd862e 0x1aec4864bff9046) (w 0x2e82600c1d705ba 0x25541c681dd15a6 0x300432884870d76 0x243a600c1d70c72))) (q (q (w 0x23fc20a8ae515a6 0x121c16e83a7121a 0x774600864b0c9a 0x19c1b9838d0c72) (w 0x2c5a600c1d70b0a 0x12dc4444c03896e 0x301e2438650980b 0x18e4604c4871599)) (q (w 0x2340604c0b83ae 0x18e416f875c981b 0x9ac5e04c0f83ae 0x16140d68c0f03e6) (w 0xdcc60583a7081e 0xd3c4f74c0b80ce 0x149420285e4981f 0x1fd445484f10d3e))))) (q (q (q (q (w 0xc14112873b102e 0x235c1b18abf0506 0x1dac19f82991302 0x20b43aa88290f8e) (w 0x7745918759101e 0xb7c0f988f504b2 0x2b4c4aa84870ca2 0x19c1c681ad03ba)) (q (w 0x15d431c81d71742 0x22a23aacc011816 0x10fc5a68759822e 0x2ab60758aac9823) (w 0x192c2438c1112a9 0x77460582990eaa 0x30040eb838d0c72 0xc6c075874e8eab))) (q (q (w 0x300619e8b048e9f 0x28b61888a2d0561 0x2dba605c3450d39 0x9a430f85e50352) (w 0x91418582ad080a 0x147434c899d0b5a 0x20b440186750cf2 0x203c3e7881b0f8e)) (q (w 0x1eac3d787b31052 0x195c21f8aeb16d2 0x7745a547b3896a 0xbf431a4b6f8eaa) (w 0x13a43d94c1185fe 0xa6419e8abc8f67 0x149a609c311157b 0x1f363e7842d0f9a)))) (q (q (q (w 0x1d540ee8c131155 0x1f3c5ff4b6f96de 0x13ac58f47a78f4e 0x28143e04bff9156) (w 0x14162828a05878e 0xd9260ac2f3065d 0x1ad45b74c17850e 0x306658a846696df)) (q (w 0x194260dc415074d 0x26ec4494c1d85ba 0x964365881f1056 0x6b40ee82df03e6) (w 0x241c458812500ce 0x307447e8651121e 0x18e42ba86b5090e 0x1b2e5b7875503ae))) (q (q (w 0x2e5a58ccbc51631 0x75c1c681dd05ba 0x2c625cbc6cb16de 0x1b2c47f8755071a) (w 0x9ac5554b1996de 0xa9401081f3039e 0x6b45be82c70582 0x2aae1498c0c839f)) (q (w 0x207c3e48b8b0a41 0x1ad425a8957155e 0x10fc5c18bfe955f 0xc0c25a86b5155e) (w 0xf541e4840f039e 0x2e5c58c89e1074e 0xdcc1c681ad0d96 0x19c40eb858500ce)))))) (q (q (q (q (q (w 0xb7c32641cf8eaa 0x6b4365c1f3074f 0x73c0eb80670c72 0x278632b8a3a8eab) (w 0x121c3254aaf89d2 0x2d0c60d86aa9633 0x2d3a5bec37316df 0x19c3258373090e)) (q (w 0x75c0e7875504d6 0x192a0e7c6390b0a 0x1b2a0ebc9650912 0x6b40eb8b7d04de) (w 0x9bc5b741d780ce 0x19c1b981ad03e6 0x1d5621f8bb28d97 0x16ec33485d1168d))) (q (q (w 0xaca5bec1ad16df 0x290c16a4b8b943a 0x306c3514b9786c6 0x2ac436581ed16fa) (w 0x19c1b985850c72 0xb544da812a96fb 0x2274480810901ce 0x2dbc35149b58a1a)) (q (w 0xccc0d681dd136a 0x120c32549b59686 0x2df44da88611687 0x2ac43658a8503da) (w 0x73c2c280670c72 0x192a365c6390c9a 0x1d544ab49b58c72 0x1d561c689b50906)))) (q (q (q (w 0x192c1358483169d 0x1d544878a8503e6 0x21bc4b28373035a 0x75c36581dd00ce) (w 0x75e31c8585039e 0x1e820f9c5a3128d 0xfdc2b6458596ce 0x30723aac56f0d97)) (q (w 0x103c2a347a18912 0x2d9e0708b94969f 0x73c5b7c6c112c9 0x75e0eb86b503ae) (w 0x1d3a5bec33d1139 0x263c44e474f8982 0x2f16600889c9767 0x2d925ffc4fd1815))) (q (q (w 0x19e2605c31b0982 0x1304606c9dd16b2 0x182a60dc31b01d6 0x2f4260fc61107e2) (w 0xcfc5ebc10917ae 0x308e1cf848a9843 0x115a52ac48314a9 0x52c5284c258982)) (q (w 0x2efc094414b8292 0x18e4360864c984f 0x18e42ab858c9853 0x1204299847c9857) (w 0x26845008456985b 0x1e4039883c985f 0x4a638781289863 0x30ce2ef85e114a1))))) (q (q (q (q (w 0x50261ac4830ca1 0x28042334c3780b6 0x30e621f839313ba 0x3e40a180370585) (w 0x267e27e899e9877 0x11623f1c7fd0fc5 0x153261ec43f16da 0x152261fc4310a16)) (q (w 0x116a620c5070992 0x1ff43ee4c4394e2 0x311631c86508fbb 0xb1a623c6c10ca5) (w 0x18b41604c4981ee 0x12a406b86911897 0x1632626c45508b2 0x2032627c1dd071a))) (q (q (w 0x2aa633c880d9552 0x2682628c9b11011 0x166c49e4c5395b6 0x171c3474c558b4a) (w 0x316621f894c98af 0x267a534c26d14d1 0x314e08b84fd18a6 0x1a9262dc05d0b19)) (q (w 0x18c415f4c5d8c52 0x318631882c298bf 0x52a36ac6d50019 0x24e0b781710126) (w 0x16320a5c63d0b11 0x27a2631c5570c82 0x8bc19849e9868a 0x319e0e982c298cb)))) (q (q (q (w 0x116422a81670321 0x20a4407879f0e46 0xdf423287ab0f5e 0x28f434f4723887e) (w 0x1ebe3b683608f57 0x277a596cb2d0585 0x3c0914c698a1a 0x2c4c23541238022)) (q (w 0x13044f44c6b905e 0x1dd43b949e9862e 0x30a1b0c3610ee7 0x19543494c6d8872) (w 0x2ffc56d846498df 0x19e25ffc65709fa 0x195431a4c718cae 0x2134391886298e7))) (q (q (w 0x31de1d7845898eb 0x30923f0c80f0fc1 0x155c2c3480f81d6 0x30be21f8c2e98f3) (w 0x1a6a393c7750e4d 0x2a341b14c7b8cae 0x31fe1a28c7d8c8a 0x1aac35385ef168d)) (q (w 0x251418b887a9903 0xb4419986a69907 0x1de2642c6190caa 0x1de61c283c715f2) (w 0x15c257cc77306c5 0x1aaa643c68d0c52 0x2672354c6a90c42 0x93c0ec46ab89fa))))))))) (q (q (q (q (q (q (q (q (w 0xf44d4424f8076 0x2c2602f8b089353 0x19ba127c1ab049d 0x16dc2fd466f8b76) (w 0xea61b983a88bf7 0x113a2acc3770ab1 0xdc41c4444f86ea 0xe2e1b8838a8713)) (q (w 0xeaa0fac1ad03e9 0x16d42ed43ab86e6 0x7660d581d88bb7 0x76a0eac1ab03a9) (w 0x6b44f841db8356 0xaa617e82a893e3 0x1712534c1ab14d1 0x16b42e145c58b5a))) (q (q (w 0x7a60d281e88b87 0xe721c2c3690709 0x68c0df439d86d6 0x17962d785e4837f) (w 0x70a2aac5b10aa9 0x68c0e041c38346 0x322608b87628383 0x302a2e8c22d0ba1)) (q (w 0x16bc6194c0b81d6 0x1b4e369800c9867 0x32364c6c90019 0x1b74019400d8da2) (w 0x15e37280568067 0x892368c7390449 0x1cfc11246dd8e76 0x1b963af82ee844b)))) (q (q (q (w 0xf1a177c76105dd 0x1e3c1e347398f1a 0x1cfe3c983c68e77 0xf1a3afc795078d) (w 0x1e641f543c78f2e 0x1d863db849687d7 0x155224bc7b9092d 0x1f642aa478d8faa)) (q (w 0x1e4e3e985548f1f 0x187a2aac7d70aa9 0x201430f47959002 0x187e401861e8f2f) (w 0x1c82330c8190cc1 0x207c37247219052 0xfae40f83ea8dcb 0x1e523b0c81f0ec1))) (q (q (w 0x1ff437a4795903e 0x15e3fe80568deb 0x1c92386c7cf0e19 0x1f3c01947258f9e) (w 0x125e3e784968067 0x1cba38fc7750e3d 0x2054368472f902a 0x1ce640a87388da3)) (q (w 0x1b72364c8170d91 0x205c39d46dd902e 0x1dd640b87928e77 0x1caa37cc8070df1) (w 0x201c399472b900e 0x1dfe403877e8e67 0x1e323c9c8070fcd 0x1fdc3bd478d900e))))) (q (q (q (q (w 0x363fb800c8ef7 0x1cfa112c7f70449 0x1f14375473f8fee 0x1bb63e286ec8dd7) (w 0x1bea378c7c50de1 0x1f1438a46fb8f8a 0x1df63e2877c8e2b 0x1e723c0c7c50f01)) (q (w 0x1f143e147998f8a 0x1b4e3e286d28f3b 0x1bca3afc7c50ebd 0x1da438b46f38ed2) (w 0x1bf63b486fc8e2f 0x821e8c3d10041 0xdc4010437586ea 0x1da6494802086e3))) (q (q (w 0x821b3c3670041 0xddc010437386e6 0xf2e1e5802086ef 0x821ebc3d70041) (w 0x247c01047b791c6 0x1f0e48980208f73 0x823e2c9310041 0x245c01047cf926a)) (q (w 0x1f5649180208fa7 0x823ebc85b0041 0x23ec01047d99236 0x7e00f83d88043) (w 0xf623f3c8b907b1 0x6c1ec4015802a 0xf6646887e68037 0xaa22acc1b10ab1)))) (q (q (q (w 0x233c3b442a9835e 0xd9e45b83668ed3 0x1e3a1bbc1b106ed 0x6a42aa478f8352) (w 0x1dd60d487748aab 0x1eda3c6c1a90f19 0x23243dc47b7915e 0x1f9e45e87c28f73)) (q (w 0x1f3a3e2c8d90f89 0x23043e947cf91ba 0x1f5646687d48fa7 0x1f623ebc8530fad) (w 0x22cc01047d9918a 0x13043d3880e8043 0xc4444447a781d6 0x168449d47f7861e))) (q (q (w 0xa6c57747fd8b4a 0xdc0ec429d853a 0x24b2400c2c3165a 0x25fc00a801b003e) (w 0xcf408b82d09007 0x201e5bb82d0900b 0xa3c196480f9062 0x1a5434686130cce)) (q (w 0x172c19848158b8e 0xb1c161856d0546 0x1822198c1cb18c2 0x6a40bc5c9086a) (w 0x276240cc5090a1e 0x2a341af481f869e 0x216e1a288298c8a 0xe4c48248b9861e)))))) (q (q (q (q (q (w 0x179c30548cf91fa 0x1a9c13b835291a3 0x251a1a9c66315ca 0x2012471c97106fa) (w 0x167c4b848fb8532 0x167c44c4913928e 0x21da48dc89f122f 0x151248fc311062e)) (q (w 0x24a628789238862 0x240a498c33d1131 0x251249ac8fd0b3e 0x2762645c96f0b3e) (w 0x2e2e19e82991716 0x263c546ca8d0c89 0x177434d4c8d862e 0x324632f8a3a991f))) (q (q (w 0x2bb201fc03f057d 0x1172576c4430882 0x38453c4c9381c2 0x2efc22e4c95896e) (w 0x38464cc131192f 0x2a741594c9b896e 0x2d9264eca6b1442 0x198c353484b9096)) (q (w 0x327e0828b6096cb 0x532549c4e31525 0x7f416a414d8192 0x328e27285209943) (w 0x2a4c652ca0b0a41 0xb42653c4ab09c6 0x32ae0828ca98542 0x1482656c4ab08a9)))) (q (q (q (w 0x2d92657c4ab09c6 0x12ac6514cb18c7e 0x364081812a9947 0x27944d284569967) (w 0x14843e487c71442 0x32de2888802996b 0x115c65cc61d05a1 0x1c1c3828a211366)) (q (w 0x229a65dc1090256 0x199c3484cbd867a 0x33061a288a6997f 0x1d92661c4f1114d) (w 0x2b923b2c31d044a 0x13c434f4cc589be 0xcf444a4cc7869e 0x137c08089ce9993))) (q (q (w 0x1a42665c47708fa 0x33041b14ccd87f6 0x1f443b98ade999f 0x30a668c4f10a4a) (w 0x186416740998132 0x33562598a5099a7 0x261c00a801b0f9d 0xd2e1a5869c99af)) (q (w 0x33660358107025d 0x4ba64fc10d193d 0x32840974cdb80f2 0x337608482d09943) (w 0x64266fc9e50e09 0x27944e74ce18e4e 0x1f443e38b77139f 0x339625a852699c7))))) (q (q (q (q (w 0x16b42d986771301 0x33a62d9867499cf 0x19e2675c29f0f29 0x98434d4ced8cb6) (w 0xda422a4cef84ba 0x98434f4cf186da 0x1fb42e24cf384ba 0x33ba67ac5ad0e72)) (q (w 0x334e12e825b19a6 0x1e6a67bc6d10e89 0x17123cdc42f0e72 0x1ac457245c5847e) (w 0x32c63588cb099f3 0x6b42db827315e5 0x33f62f2869a99f7 0x33fe12e825b05a9))) (q (q (w 0x19f2674c5ad19d1 0xc246764d018476 0x1bc072813099db 0x11741c08aec9a07) (w 0x204a682ccf108ae 0x2d843a44d078e1e 0x34262f386108e93 0x2d82685c14f0325)) (q (w 0x1a42686c79101b2 0x1fca687c2c50c5a 0x17162d685c50e86 0x34462d985af0d31) (w 0x1a62689c30306bd 0x34562768525080a 0x149268bc33906bd 0x10c1b84407880e)))) (q (q (q (w 0xc2419b835e9a33 0x342e12f8d0a9a37 0x227a68ec5cf03b1 0x1ac3714d1f8212) (w 0x7c00d87b88dc7 0x170c33a4d21802a 0x340611f8d009a47 0x4aa692c5e70d59)) (q (w 0x179c2c74d278e1a 0x6ac68c4d298c7e 0x34ae32a86ac9a33 0xd8a696c4ed0d39) (w 0x197c34d4d2f8682 0x34ce2f68ae49a63 0x268a69ac6b1140d 0x170a69bc3dd07c2))) (q (q (w 0x179269cc75f0fe2 0x32cc5774d3b8ff6 0x1c3c68d8d0319b2 0x34f6141827f0ee6) (w 0x33b469b840314a1 0x209429385211946 0x9fc69e87a90fa2 0x2bba69ec4b50506)) (q (w 0x33646598341062a 0xd8c1b28d1b1a06 0x14843e887730e1e 0x179c2c44d3f896a) (w 0x345e1848d169a83 0x350e13f82830e81 0x1f4a6a2c5a11295 0x254400f80150036))))))) (q (q (q (q (q (q (w 0x1dac4f2869c9a8f 0x33b45018d169a93 0x35361818c709a97 0x279466783591339) (w 0x26fc3e887c70ee6 0xd6632b8cc30a42 0x250a667c6290d59 0x1ff44b68d4f8b46)) (q (w 0x354e3b9835e9aa3 0x11526aacd4906bd 0x1dbc1af4d578882 0xf8c0b64d5985f6) (w 0xf8e366813082db 0xd8a6adc9e50d3d 0x132c40147ab8f56 0x199c3494d5d89a6))) (q (q (w 0x358637780a69abf 0x4ba4e7c9b3139d 0x1fe42f24d638e1e 0x186405386a10de2) (w 0xb4402781e303be 0x26cc4f281950d8e 0x42409787050e42 0xd343a0404f869e)) (q (w 0x161c13982368d43 0x173c31486670b1a 0x34fa378c6950d22 0x35962788d3f9a7a) (w 0x31c26b3c5971279 0x199c3474d699582 0x32142df86749ad7 0x2d844d989bd0f22)))) (q (q (q (w 0x3643b5876d0d6a 0xd8c27284ef128e 0x34f469f8d651976 0x244449f88bb096a) (w 0x179c6b34d3d8212 0x7c3f34d6595ca 0xd8c0fe86c69adb 0x1e6a0fec77316ee)) (q (w 0x149466384b3080a 0x7f43e888310a42 0x35944a384f1194e 0x24c469e89450d76) (w 0x1ac03781f717ea 0x1e4488893f00e6 0x11542b0867480d7 0x267269eca21137a))) (q (q (w 0x100c2904ca5994a 0x354431d806a9acb 0x2c3a035c0791276 0x35be25484b714c6) (w 0x134c00a801b1ad9 0x32ec0708b0f14c6 0x198c28885131ade 0x19546b74b0f9282)) (q (w 0x1f4441885211476 0x1aec587894703fa 0x2fd44988d3f128a 0x244449f88bb03ee) (w 0x354403584df00f2 0x22a4278898c80d7 0x2c3e2f5858e83fb 0x33646598d0316c1))))) (q (q (q (q (w 0x336600d8d1897eb 0x162268cc12108f9 0x1ad42f386a30c52 0x1a8c31485869a7f) (w 0x1ad469f85e7039e 0x12f418b8b3a9a7f 0x2d265a4835e9677 0x35b627684e30ebd)) (q (w 0x35be27684e30f21 0x35c631d8d3f1acd 0x22626b9c4a91931 0x101c0ca4d7589e2) (w 0x1c1417d87210f96 0x32d2203c109025e 0x2f226bbc4b701c2 0x4bc02782fb050e))) (q (q (w 0x35d444c8109080e 0x13e6b88947067e 0x335a656c4411959 0x13a66bc987003e) (w 0x308444f404f8b46 0x16744b38d3f12e2 0x1f1a6b8c93b0c76 0x347c0974d759ab6)) (q (w 0x7fc1b1876f05f6 0x259c69f8971067e 0x18ec0278d7103c6 0x2b8a027c06b1aa2) (w 0xcf444f4ae393ca 0x3546418869e9a3f 0x1a7a6b8c5a31131 0xcf45eb4d798bba)))) (q (q (q (w 0xd8a6bdcd7117af 0x4bc17d876f03fe 0x35ec6b8833d0212 0xa0c1758cd49ae3) (w 0xd8c1af85211946 0x1c843b787cb0322 0x2f6438282fb03be 0x227c0848407025e)) (q (w 0x25a4463891d1a3e 0x29ba203c4df1ae2 0x13a66ac6bb0652 0x49a027c06b080e) (w 0x28da035c75b0e1a 0x12d429041278d5e 0x347e2158526880f 0x12f42904d718966))) (q (q (w 0x6bc0d582be9af7 0x4c44ca85249afb 0x1204317858c9aff 0x195c19f8b3a9b03) (w 0x1dac4d982d09b07 0x273a6c3c6191b0b 0x9cc16b49cf867e 0x2f226c4c58d0b0e)) (q (w 0x16e42ac4bc985f6 0x362e51184568ab3 0x49a01fc03f0581 0x112c1ba4d8d999a) (w 0x148450586989b1f 0x364e32b86989b23 0x62a6cac5ed1681 0x1c7c0b74d97813a)))))) (q (q (q (q (q (w 0x366e5eb889a9b33 0x2fda6cec5a3126d 0xd143d5404f809e 0x165c4a64d9f89e2) (w 0x2b5e31b8ad69b43 0x34ba505ca0b1339 0x3846124da38502 0x369e52785209b4b)) (q (w 0x10846d4ca4f0a4d 0xece1d9812e9b57 0x36b6084833d05a1 0x2f5c4534daf8c3a) (w 0xe143be87f09b63 0x914017877d8b86 0xe044d14db388ae 0x268e4de8a210b7e))) (q (q (w 0x2cee4c78d871675 0x6526b2cd650a4d 0xa226c3c109067a 0x7d410a4cf799ee) (w 0x27c64f882149b6b 0x36de19d81e5059d 0x1b4c64f81e705a5 0x2c0a6dcc7411736)) (q (w 0xd405f4b03852e 0xa141b24dbb8182 0x13bc2924dbd862a 0x37062de867c9b7f) (w 0x19126e1c51108ed 0x371e5108dc59016 0x4243b14dc999e2 0xe0c072845c8ec7)))) (q (q (q (w 0x75e0eb85889b97 0x373631b86970b0e 0x82a6e7c4170751 0x11d6032841508ea) (w 0x193a6e8c0cf02c1 0x13626e9c63b090e 0x149226cc4dd079a 0xcfc1af44dd885a)) (q (w 0x375e3ca882a9bab 0xd5a6ecc6bd0c9d 0x14e21aac355045e 0x1afc34643578a5e) (w 0x14e62e3868c8a5f 0x376e589882f0d35 0x15ca62dc05b18b5 0x17243094ddd8b92))) (q (q (w 0x37862448a129bbf 0x28262908a0908c9 0x28226f1c6bb0c9d 0x10541d44a0989d6) (w 0x18ec225847d08f6 0x379e08b89a09bcb 0x37a6472859911d9 0x37ae09e80590285)) (q (w 0x1dde36287770709 0x15b26f6c5d50d25 0x19326f7c5cb03a2 0x73c2c44df18c72) (w 0x13ac2924df38b0e 0x37de2ab856c9beb 0x2e0a6fcc9b108c9 0x1ad43264dfb8726))))) (q (q (q (q (w 0x37fe2ab856a9bfb 0x2c343e386171bf1 0xdf46494df98a4a 0x2c2e58585209927) (w 0x380631c85571be5 0x27de2e389f70eb9 0x642701c63716c9 0x3ec633416982d2)) (q (w 0x38161be845c98cf 0xc54703cd0106c9 0x195c4ff869a9c13 0x124c24a84569c17) (w 0x6940d382ce892b 0x383e08784669c1b 0xef4708c0751075 0xda41b584210872))) (q (q (w 0x66c708812e9c27 0x1d0438a814e9c23 0x385e62886449c2b 0x38661b6836b1c1e) (w 0xda41b680e7151d 0x38764d988089c37 0x38861688e1f8c8a 0x155c31a4e238532)) (q (w 0x38942d1891c9c4b 0xb7c23b88e10752 0xcf4711892b0c76 0xa641594e279222) (w 0x38ae19f89329c53 0x11ea716cd270ea1 0x18ec25184a10242 0x22540808e269c5f)))) (q (q (q (w 0x1e52713c63b08f6 0x389c7174e318cae 0x128425184a507a6 0x24ba713c2ab0552) (w 0x26b418183110d22 0x39c22c87a90ea6 0xdb4243864910b2 0x33c7134e3386d2)) (q (w 0x128c2528e3308f6 0x389e31d849f0942 0x244448c80791935 0x33c43c847b0906) (w 0x128c2528369089a 0x38ce31d849f0942 0x216416d88e11c5e 0x38be71388f905ba))) (q (q (w 0x12d40978bbf19e1 0x298c44a892f0212 0x246403c8c9b10f2 0x38bc24186491222) (w 0xb7416d885911c2 0x12941b48e2711f2 0x17ac4cb4e27893e 0x24747128e010552)) (q (w 0x48424083a90b46 0xf4c49388b702ae 0x18ec25084a3094a 0x244424189191c4e) (w 0x121c42c8e3306ce 0xaa464d88788553 0x244448c885900f2 0xaa61b48483090e)))))))) (q (q (q (q (q (q (q (w 0x12dc4cbcc970255 0x13045f04e2f81c2 0x33c09281209c67 0x128c31d84a108f6) (w 0x38de6b489329c6b 0x1a9c71b4e398d6e 0xbe419e83171c72 0x12940b184c102b2)) (q (w 0x152271bc8950942 0x38dc43c81990d82 0x127c2508dd9125e 0x10b45d58a609c6f) (w 0x24440c5883b0606 0xda40a18035010e 0x115201ac4b501ea 0xd8c3b680879442))) (q (q (w 0xd40cb883b050e 0xd61b4836d096a 0xd443c83171675 0x18ec19e8de3125e) (w 0x1c9c1a78190806b 0x29864dd84f11062 0x225471b80351231 0x33c1b38e3510b2)) (q (w 0x128c154847b0202 0x389c31d849f0942 0x389c31d8c06806b 0x2cee06781208553) (w 0x1ea410c877315e9 0x12dc64d845d00d2 0xca44cd4af581c2 0x2ef453088f9125e)))) (q (q (q (w 0x55444a83670212 0xea40e78af510f2 0xaa442c8b3b0902 0x128c1e9814506d2) (w 0x2384713863b0942 0x38d201ac33f006a 0x73e01a89190906 0x33c0e78e3710b1)) (q (w 0xd448c848308f6 0x389c31d84a10946 0xaa471a8858806b 0x298669f83a8839f) (w 0x24cc31d84a107a6 0x73c2418919006a 0xd459d8480806b 0x1284251863b0552))) (q (q (w 0x73e25a8cf0806b 0xd9c19482db1331 0x1e40aa88f911c2 0x4bc43c80d701ce) (w 0x73c4978e2f138a 0x1ed4387810f06d2 0x244470787ad1442 0xaa648a836b06da)) (q (w 0xa644ccc8051129 0x4bc03c88e095eb 0x2252603c2db1677 0x3764499892f133e) (w 0x383c589882f1426 0x43c603836b06da 0xdb470787b50e1e 0x1b042a54de386d6))))) (q (q (q (q (w 0xda41b583bd0842 0xb0c14b8dac9c4f 0x55444a83670392 0x238409580e110f2) (w 0x150c3264e3580f2 0x35c5ca45439c4e 0x378c60385431c6a 0x2ddc087849f0942)) (q (w 0x1ec43c487b50e1e 0x24641b5836d1c1e 0x23e4073812a8a87 0x1ed438782a90a86) (w 0xdb41b589111c1e 0xd8a154c915021e 0x27442354543867a 0x12dc22e4de389fa))) (q (q (w 0xcfc4e84e2781c2 0x2bd447c4e3589d2 0x1ed45bb864d05ba 0x119c08b88949c6f) (w 0xdb41b58e371c73 0xdb41b58e389c6f 0xaa471b88589c77 0x38e2154c035122a)) (q (w 0xdac0e7879f1362 0x45c0c84e3786da 0xcfc3da8727112a 0x1abc4998afb09d2) (w 0x1b0448c8e37125e 0x5141b6836b0552 0x3802154c035122a 0x1a7c48e8e398bba)))) (q (q (q (w 0x38fe35d892e9c7b 0x31aa4f4c9e91129 0xdac08b899f09fa 0x390644a8c6b86da) (w 0x390e1b6836b1c1d 0x1ed2722c4e91749 0x13f42358ce199c2 0xdb41b58895022e)) (q (w 0x33c2723c33f028a 0x391c4994e498982 0xd448a82a90c6e 0xaa653882b2806b) (w 0x2822723cdc7039d 0x20243224e4b822e 0x393e70789149c9b 0xd7a728c1091129))) (q (q (w 0x1a3418186b11c56 0x167c48e4e2b8d26 0x38aa72ac5c71ca7 0x39544884e57951a) (w 0x24bc24f84a51cae 0x3966664835e9caf 0xc0c32288130ee6 0x127c25286bf0d22)) (q (w 0x397621c854a9cb7 0x121423d4e5f8d7e 0x201416889150202 0x167c4884e61867a) (w 0xd472b892a9cc7 0xcfc3ff8aba9caf 0x151435c89330cae 0xc4414c836f06da)))))) (q (q (q (q (q (w 0x36b473088589577 0x12144f689149cc3 0x350c63e4e6586d6 0x30ec37d82d911c2) (w 0x23e422c8e6501de 0xd9c14b829f0532 0x26c40aa81991cc2 0x202443c8b771442)) (q (w 0x191464688131016 0x249445a836d024a 0x128c1b4800b000a 0x55644a833d0942) (w 0xc5436e80b11ac1 0x346c67f812f031e 0x2ddc387872706be 0x191463e88130ee6))) (q (q (w 0x2449288b50786 0x2164058c109067a 0x395c0a2889502aa 0x27aa0aac0351256) (w 0x244237dc36d06d6 0x19044f5c9210b32 0x225437d89151877 0x24ac32288091362)) (q (w 0x51405888949ac3 0x552730c8590163 0x38ea0aac0351ac2 0x358632288091362) (w 0x391c48c4e67922a 0x24ac72b81551cd3 0x385c2334035806a 0x395e0e982c482ab)))) (q (q (q (w 0x39ae16c81cb058d 0x39b631e85e70d45 0x3382737c31106bd 0x338637d84eb022e) (w 0x1b740ba830710f1 0x23437780bd0182 0x1084059883b014e 0x19144088a290a4a)) (q (w 0x2449288b50786 0x28c1af823b04fa 0x514393819304be 0x2ce19e877306c6) (w 0x1b7414f81ff059d 0x238414380a70dde 0x64c11d825f0166 0x2ddc393835f06c6))) (q (q (w 0x249445a83c30ee6 0x2ce19e81450012 0x2cc05ec8130c89 0x12a469a892e82eb) (w 0xd7c1818cf11c8e 0x204c40587731442 0x5d427889330c8a 0x5d648c8895067a)) (q (w 0xc1408d87011735 0x2449288b51c46 0xbb467546ef8016 0x2bc2675c36f06da) (w 0xdb414c83110ffe 0x39543464af186de 0x2d3e2858b4e9c47 0x5404fc09f1395))))) (q (q (q (q (w 0x39c6493836702b6 0x167c31a85571239 0x11ec26f869d0caa 0xea473880cf01a2) (w 0x24442428ccb169e 0x33c5a78e709997 0x2d3e2868c6908ee 0x20245bb89e51995)) (q (w 0x2d3c49986451026 0x30ec44a833d090a 0x24bc1ab847a969f 0x323417982ff019e) (w 0x66443c815d02b6 0x30ec2428895169e 0x2d3e0cc815a86af 0x39c428584310a8d))) (q (q (w 0x12141ab844b169e 0x31a606b8a8e86af 0xd5e1b4836d06ae 0x45c1b6836b1bc5) (w 0xdb41b584669997 0x39c62d288e09bc7 0xa647184e738116 0x1ae447c892f1266)) (q (w 0x169447082d90d7e 0x1982718c36f06da 0xb2c28187950f3a 0x5ac1af833f066a) (w 0x1dcc5108cf11c92 0x2a4432288131016 0xdbc1b4836d0786 0x24520b5c463078a)))) (q (q (q (w 0xd40ba83571c76 0x143c35441759c2e 0x7c00a836686af 0xaca73ac4310cc3) (w 0x21c4054c439886 0x12a46e44e778c8a 0xaca0bac1751cf3 0x9440ea4e7b81d6)) (q (w 0x39d621a8e749cfb 0x39fe5bb8dad1129 0x2442740c1751cc1 0x3a044974e139c26) (w 0x33ac11d85c49d03 0x1dcc3ed835f0ace 0x191463e88131016 0xefc1b78369116a))) (q (q (w 0x3a0e3318aa08b8b 0x8dc48e82590b89 0x6cc0e2833d0396 0xb04162889505ca) (w 0x249c45b832902a6 0x34406686710c86 0xdb40708a8e9d0b 0x201c3da4a8f86d2)) (q (w 0x204c393818e9d0f 0x17143228c7d04be 0xb940d981cb123a 0x42417982c1058a) (w 0x51444a815d067a 0x216406880cd0c86 0x19c40ba80351d0a 0x386c47c45c59d02))))))) (q (q (q (q (q (q (w 0x17160ba88590b8a 0xb92731ce631239 0x3a1616082c50392 0xca474282a302c1) (w 0x116406b80e110f2 0x191447c880b1442 0x190c1b4836d1c36 0x3a040ba803510b2)) (q (w 0x1d920bac5c506ce 0xd7c6698ceb0476 0x2bec27489d08b8b 0x3a061b6836b021e) (w 0x238474081d3009d 0x3ec16d8859058a 0xcfc194803f05ba 0x70c2ca807e9d03))) (q (q (w 0x32640fd80b503d2 0x1cac08d80e70c0e 0x2e6c38186eb0e62 0x13c411287410dba) (w 0x1484293830d19a6 0xd8c58282d10cbe 0x27943ff87c906be 0x28843b98b770ea6)) (q (w 0x2c5c22a87a90f3e 0x249445a836d06d6 0xda40058009000a 0x2614c833f06de) (w 0x24543cf89b115d5 0xdb41b5848708aa 0x2447c40b586d2 0x2662112c15b1d02)))) (q (q (q (w 0x24543d486eb96ee 0xa64325848708aa 0x1abc31b836906da 0xca416e803e9333) (w 0x2c7a4ccc99911f2 0x238402785ed198a 0x363416d81d3002a 0xca401f80fb058a)) (q (w 0x18dc1b6892706d6 0x265a662c6630d5e 0x23e4742c0e71ca2 0x24cc4cc8859198a) (w 0x8960ad8369044a 0xdbc1b686550ffd 0x9f410a88e09333 0x2c8c1b181dd03f6))) (q (q (w 0x1a443578933067e 0x26b403483031332 0x2ddc38787530262 0x1ea43cf81b30ee6) (w 0xdb4073845914ea 0x24aa0fdc29906d2 0x582662c1750d76 0x3314744c6910cce)) (q (w 0x89425489c9006a 0xd40ba892b06ce 0x1af42688e88844b 0x3844cb43679392) (w 0x122448a8859021e 0x56a4e4c3690906 0xd4112891906ce 0x2a82112c1751256))))) (q (q (q (q (w 0xbf40b043678d7a 0x11f2112c035044a 0x23e217ec47b082a 0x338c2904cc58582) (w 0x24cc744c33d0212 0x142c2898919112a 0x244994e8b89be 0x105c48c864915ca)) (q (w 0x3a2c23d84810906 0x12a40fd4e8d8c76 0x1aec3484e8d9d1a 0x24642b4804e9d1f) (w 0x11ec32484830d1e 0x238474784a91d16 0x3a3447c82c505b6 0x15a631d863508be))) (q (q (w 0x7ec1b484a91d09 0x15a416088f91d0b 0x34406780d3019a 0xbf22b4c927003e) (w 0x7c2b48859090e 0x18ec06780d3124e 0x1af4357851685fb 0x11ec1e486910ad3)) (q (w 0x3a2e06780d30c76 0x13341fd81270a2d 0x34c243847b1d16 0x3a361e4863b019e) (w 0x21e42908a231c4d 0x12a426684d31232 0x7ec6624e8f86d2 0x3343488e8b0c92)))) (q (q (q (w 0x3a2e746885901a2 0x11ec00486491989 0x49c34784df1266 0x13341fd8e8f1232) (w 0x3a3442c8e8b0952 0x34c066863b05fa 0xb0217ec0d1019e 0x18dc50a4cc585ba)) (q (w 0xdac58b8933142b 0x5ba745c4a906da 0xc3c07582b30e36 0x216466288f90532) (w 0x2464268887916ce 0x5141b584a91d16 0x2252066c0cd01a2 0x1abc49980d19996))) (q (q (w 0x33666480cd0d22 0x51448c8ce11129 0x272443c471b9992 0x1af434884a909a2) (w 0xbf448a80cd0e36 0x34619f80d0819b 0x34417ecb431229 0x105428b471b8d7a)) (q (w 0x2164243847b08fa 0x20c439381910212 0x13c4665869d122a 0x1c6c48c8933112a) (w 0x33c0698145067e 0xa6466e471b9266 0x1954331871a9393 0x380a066c0cd0c42)))))) (q (q (q (q (q (w 0x3ac621471b8d5e 0x1bea621c36906da 0xa64402875b1626 0x22540ae832911f2) (w 0x15a432546fb85e6 0x121c23d847d082a 0x245406780d30c76 0x389a2b4c0cd0df6)) (q (w 0x1d4237dc76d1442 0x4244d681910e4a 0xca444a88f9067a 0x51423d84df02ba) (w 0xbcc18180cf01a6 0x7ec47c415d8c76 0x1ea20bec32902fa 0x38471384b71b32))) (q (q (w 0x120c48c817d10f2 0xc0c0a2836902ba 0x5f65b3887882bb 0x1d4c4d688f90652) (w 0xc0c1b58e430f6a 0x15a442c815d122a 0x24ac01a8225019a 0x2b5c49940cd82ea)) (q (w 0x195414c87fe82bb 0x1ad454286a311f2 0x24843cf859d11c2 0x105c1cf81cf1222) (w 0xdbc1b685130902 0x26ec44a42258c76 0x73c3cf89e50ad3 0x896112893319bb)))) (q (q (q (w 0x26bc670c5691265 0x33c24381209b33 0x24640ba892b044a 0x1ab2090c0cd125e) (w 0xd40b082ff05f2 0x33c0ba892b0c76 0x366423a841719c2 0x73c3cf89e50242)) (q (w 0x3344978919044a 0xd7a090c1751256 0x11d618882259b0a 0x271a670c299067a) (w 0x366628986b50bda 0x21e402780fb1cad 0xb6c18b885911c2 0x23e4181803f05ba))) (q (q (w 0x1ffc41182990cf2 0x195c0e7879f14fe 0x112c1ba8d991266 0xdb445b81210c66) (w 0x12d40ba892b06de 0x2454066892f1232 0xbe435a86a6807f 0x1202090c63b05fe)) (q (w 0x5846e880d314c2 0x22544dd89330242 0x1e7c4f289150c76 0x4864978919039e) (w 0x24bc48c8b2f039d 0xd8a090c12109be 0x78c60042ff850e 0xb7c16e88e111f2))))) (w 0xd401f81209377 0xfe06681751256 0x167447082df1bf9 0x1218c6e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,572010485164564533),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,810728206269186100),(25,129659803073003585993244677),(26,120406926213187),(31,1008891537675436099),(39,8412530502476195242009),(43,128450951049373550557331463),(53,1400633229484130312),(59,5608458756888971116553),(67,229254349078596),(73,25942836127355921462632720756362311845709443399697),(76,62870636594536924620849285),(79,544759511306622050728527675525),(88,698126669839884313),(89,1072102925541898060385818796063),(90,75263638847059224557224003),(94,3539065),(102,139098623885379),(104,8523538499),(144,9408960958018638913603),(145,14362534021),(147,1148557009912430780),(148,1950072384023330824),(165,1148548762367180966),(166,10404368998033204142103),(170,544983389171138582),(174,136903694204995),(180,708130115659372115451963482134),(181,56826951229077980123709997307507482647),(182,85837127758382136922685460),(186,85221144731715),(190,702609375323775001),(223,10773132750418941878276),(224,10773348927599370633253),(225,10773348923201055662084),(231,186925366124611),(234,810742502202318980),(235,75264709141078651300274302),(236,1026915284316102788),(237,1026919682631049348),(244,10847144907794660253702),(249,139646433271849),(250,126455515504774),(253,9335174018555024154649),(254,1144052852139499615),(261,117661570228358),(263,6936791021115222950025),(274,34088887402518),(293,140753461969069),(295,125355601207437),(334,2150098842092411620113824656441348),(340,1535760461839351828),(363,95668787273862),(375,126941712344346214680379418),(381,3449113),(382,9445854497301536096323),(383,175926021529617),(408,76170776073269245562290324),(421,14093884496543291498527),(425,9445881522749001416890),(426,2080959),(427,9445881514501254799550),(428,9150157086440144248924),(432,238048428654640),(435,9335178538108174377117),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(450,11953940561512800755716),(452,13691822212),(453,15302434948),(462,12027736546106405347334),(467,1153058410314670233),(468,126457663250566),(469,126458200121478),(473,10330541512984105263126),(483,15053020595190753755202),(485,923326993851793540),(488,932334193106534532),(491,986377388634980484),(492,119860593524899),(497,176473294143496),(501,126034501605920164077404172),(515,193522435891294),(550,9224371956933029240979),(551,119861130453138),(552,1531277205123080212),(570,562984041838952470),(572,999917878962077846),(575,1387154318519672857),(586,186923352809492),(587,129661795582611912733114394),(620,138553499295900),(622,1585320401457192977),(642,2555846082063747991168796903096350),(663,1139548160517742812),(668,1153060609606852828),(673,21475229727),(682,1819510331262394434),(684,15436906723),(692,1720444885033295939),(705,16912449599),(706,187468410421256),(737,1639370194458083372),(738,38094646300882516474514528830564002967873151844380),(744,9445804942310728138925),(747,1135032458745028649),(748,1139547611432657065),(749,1135037413527748780),(754,1648378493358686254),(765,1144045712428351662),(771,169328347742233),(783,1927607717301207090),(816,8634058124478225891395),(823,1144052860663316666),(848,122106193731488467881656354),(852,1153061708313116862),(853,14093884498192089202719),(866,14351864145614343290884),(867,1396185706023608345),(868,14499438098204019703812),(869,1031448573240713380),(870,2629913),(871,279249566853939220),(872,14352044302795457003554),(873,14942159955973048942596),(874,15089733908562725355524),(875,109413085282471),(876,1878069772278399068),(877,117656267702335),(878,14499618255385133416482),(879,98964569841716),(880,1720444882952634419),(881,153934379556871),(882,126035017979635242799349786),(885,238050106433586),(886,3318029),(887,20106317889375472486513017903577808920),(888,5192923330552278053928259091398818),(889,3350799),(890,3481873),(892,3252501),(893,1445708811263516697),(894,3350805),(896,3252503),(900,1441250845328310320),(902,3514649),(903,3547417),(904,3186971),(906,3318043),(907,3350811),(908,3416349),(909,1148557009912316094),(910,3514653),(911,3547421),(912,3383583),(913,250092300902470025000429789206),(914,3514655),(915,3547423),(917,3252517),(919,3186983),(921,3252519),(924,14352044320389790793794),(925,14499618272979467206722),(926,153941627314198),(927,14794766178158820032578),(928,14905446625006743552034),(929,15089914065743839068194),(932,11252811141231138619396),(934,1878038431565905940),(935,68723033915421),(937,3547445),(938,125909249663140),(940,138546787311639),(942,139104933036216),(943,14942340130748496445506),(944,126035018123768025208995866),(945,170426852696089),(946,2515281252579394438835855339831324),(948,80273342496875),(953,3547457),(954,1769970735361318978),(955,2028429149014349121198275170451460),(956,2150183033198643116711202311913476),(957,3285317),(958,32946918275626545650696196),(959,3252551),(960,3318087),(963,85766739009557),(964,3481929),(965,3514697),(966,1787985133870800962),(967,1837524729771876418),(968,14610298737421724516418),(969,3252585),(970,1878068121400131634),(971,1945622115810689074),(972,3318097),(973,262470492148165809933201719312),(974,3318111),(976,1121531562246447257),(977,414378996151795732),(979,562995037425016861),(981,572017632124321840),(983,228702579818544),(985,38388006918203397829607477),(987,756685010740740136),(988,1026900988382969956),(993,729663412976517192),(994,1134987379439861884),(998,1932097572630503441),(999,1143994578694602878),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1004,1008886589873487968),(1005,3416421),(1006,3481957),(1007,3383655),(1008,3449191),(1009,3481959),(1011,80273342496840),(1019,138548934582325),(1022,15301812265),(1023,1860053722890649650),(1024,68915560935102388437680265),(1025,1117012568181407864),(1026,170430141186079),(1027,238048428572694),(1030,3121529),(1031,210560637878294),(1034,633901773121805018081938186396),(1035,1153052361860325581),(1036,9408893443614701092999),(1038,1711436586065690677),(1039,1396185709312122911),(1043,9445881522749001547966),(1044,8120680508),(1061,563000534983155732),(1069,69827109027871),(1099,80273342496798),(1116,572023676686557213),(1127,1035926876180766772),(1128,1153061708178972848),(1137,139653278580805),(1149,170430141210655),(1161,139653278580857),(1163,8120999966),(1165,15301812254),(1167,98966516506685),(1169,9445746397716005191887),(1172,9445881507354093748431),(1174,1116972980930379896),(1176,589887),(1178,125356406153268),(1223,21475328031),(1224,12618036868861838114889),(1225,12618036870511105556559),(1226,2892057),(1227,414368550791331860),(1228,227065996009522),(1229,6936804533563372576901),(1230,1720444885033271358),(1231,1720444885033213983),(1232,188022797295638),(1233,1878069770868981837),(1234,1720444882952806462),(1235,3468379737509561810952),(1236,108313439240333),(1237,1387141674136125465),(1238,169328817643545),(1239,9408812373322977894598),(1240,3383639),(1241,3383607),(1242,140754200355032),(1243,279252315633008660),(1244,34088417435670),(1245,93700938331932519012261919),(1246,3416445),(1247,4612235510914550038588),(1248,7564052382712138514580),(1249,14361501719),(1250,153937466564628),(1251,1153061708313116883),(1252,1396149972902338585),(1253,66498963579883003948712076),(1254,2810137),(1255,227057674731542),(1256,1544804497485185046),(1257,9150274186628532469809),(1258,1540282755446104086),(1259,170428463489046),(1260,1396163717401845791),(1261,1148557009912430812),(1262,186923151450132),(1263,9408839395470833500310),(1264,210015244755038),(1265,2810165),(1266,3383679),(1267,3137917),(1268,572025877991809053),(1269,15436030019),(1270,188022327394335),(1271,69824827342879),(1272,69520282076803788751044742),(1273,71334740735372763992096820),(1274,1067452076055625780),(1275,9445872513349582553272),(1276,1121515614495309896),(1277,977365239832772680),(1278,977347096280104984),(1279,3137657),(1280,2810197),(1281,3121473),(1282,12950091770787864870978),(1283,1153061709319733436),(1284,3579082729299630088214),(1285,1589840495839526974),(1286,210562987049040),(1287,188571747647508),(1288,833265447134494760),(1289,1148554809278398648),(1290,140204713124056),(1291,3121461),(1292,1153058408301502633),(1293,977365238222078024),(1294,2548021),(1295,279252316505538580),(1296,3416405),(1297,2892117),(1298,139103590695108),(1299,1544788004811014224),(1300,3514721),(1301,436900847075967036),(1302,562984041838952484),(1303,169878707732528),(1304,3449173),(1305,77682671420237203461447816),(1306,833250051756556328),(1307,1153061709319864508),(1308,6863004042621361627236),(1309,210015244730462),(1310,3137857),(1311,1148557008301686972),(1312,1026943868463800416),(1313,2629943),(1314,1112492474403037332),(1315,169328347742228),(1316,136905774579798),(1317,1153060608197492924),(1318,8449437547608025669768),(1319,2891897),(1320,2150158270771006118241827568320546),(1321,9408915966558156980386),(1322,1153058408905760952),(1323,846777897163399315),(1324,1153060609605738557),(1325,2531449),(1326,66524010545172),(1327,115465033918152339079348286),(1329,9445872513898734067869),(1330,21476401200),(1331,23689936944),(1332,1053947328648847525),(1333,3416373),(1334,1153060607593390268),(1335,1153060606586618013),(1336,2793781),(1337,3025572302003441532948),(1338,369332556396789780),(1339,977365239832690760),(1340,436899746759082004),(1341,1585336894333050960),(1342,25703202864),(1343,3514709),(1344,140204713124024),(1345,1134990675491397656),(1346,1153058410314768553),(1347,725165861937872926),(1348,101166412488840),(1349,3449209),(1350,2629753),(1351,66524950011929),(1352,66526292508692),(1353,1720444883154198590),(1354,1153060608801546448),(1355,9335052421375286984858),(1356,77380587521269540660576461),(1357,9445854497301470036120),(1358,186921540542484),(1359,8523224521153614774407),(1360,9445872513899069612189),(1361,115465033918152339079282710),(1362,279252316371206164),(1363,20871364668),(1364,1697925787183448124),(1365,7674606730971398152334),(1366,1445688469291941917),(1367,1720444885033295959),(1368,101716705206406),(1369,4686035995257209241638),(1370,235299649404950),(1371,14020088513049064480837),(1372,170432825540646),(1373,557140121178950019933115277365),(1374,32988905914399),(1375,69823015305254),(1376,25568985148),(1377,12544848945543803273298),(1378,11474298200046573240342),(1379,9076816018191838306482),(1380,1387154318989631508),(1381,1157562003633438744),(1382,139104933036248),(1383,10201063448),(1384,274854729019115366590001463342),(1385,572010484829044774),(1386,175930249445405),(1387,17114800344),(1388,3449175),(1389,3137879),(1390,1724930340168548422),(1391,175930383663135),(1392,9445804936812230418599),(1393,15238406790593871593510),(1394,9445881522749001547998),(1395,3449143),(1396,3137847),(1397,1540300898059345990),(1398,262468376417292007190525165572),(1399,2150098843603384418178676142686212),(1400,563017029805170741),(1401,9335106447525834768546),(1402,170430141325365),(1403,169328817643556),(1404,29058646064),(1405,12618144956902162448454),(1406,186923151294515),(1407,21475876912),(1408,1139536614974398628),(1409,828761841332543509),(1410,170428463489062),(1411,9335106447525364908189),(1412,13825794191),(1413,4686022487209388245054),(1414,572024229395562527),(1415,1108012515215138982),(1416,170437120409622),(1417,3514711),(1418,2810167),(1419,4685909894469455069254),(1420,1153058410315047065),(1421,756674562896945192),(1422,1265559329550417942),(1423,3579091739247999860806),(1424,1711437685778645084),(1425,170432825565222),(1426,4686035998005317124127),(1427,9335160511064878760114),(1428,1531277205123276829),(1429,169333179719705),(1430,828761849185280148),(1432,235303877386265),(1433,187475121578009),(1434,436893148883689492),(1435,1387177408264028180),(1436,188022797295686),(1437,10330933326151418060822),(1438,279256165802983444),(1439,123159866179671),(1440,77380550686334786272362700),(1441,1153058410315129047),(1442,1265540635704983572),(1443,1148555905367113890),(1444,563017030878871612),(1445,69827377405990),(1446,3210102802481169088534),(1447,8302016706409154158738),(1448,9445804940111704883334),(1449,1531279404817858633),(1450,98966515687445),(1451,193528073035868),(1452,3121493),(1453,69219341839917903522791444),(1454,14021056788618216439828),(1455,68725986730009),(1456,14647012050793696116740),(1457,186926976696388),(1458,9445881522749001416894),(1459,47833453666329),(1460,4685909894469454970900),(1461,68725651185689),(1462,125356405727284),(1463,1157564758922084448),(1464,1026919675986346025),(1465,1026919682361860148),(1466,77380550686334786272100524),(1467,3547447),(1468,130849199235121),(1469,1261048030589820948),(1470,15033172031),(1471,77380587498728999045275796),(1472,12987660880249826844764),(1473,572025878663061574),(1474,810717758425391156),(1475,170427859386390),(1476,1540278906014556182),(1477,391846156487090196),(1478,15238541898582558539814),(1479,70730683680981960566825122),(1480,15301386245),(1481,1711498158918287452),(1482,47833453633556),(1483,34088081997846),(1484,176473294159880),(1485,14610298719827390726178),(1486,3726679202635618394132),(1487,14021056788619290443796),(1488,141303955308668),(1489,8633927506343123763357),(1490,193520556818461),(1491,1711436584052219964),(1492,14021056788618216505404),(1493,1878069770264805436),(1494,153940822007828),(1495,139653278924926),(1496,12819218605),(1497,175936893616188),(1498,139103590695076),(1499,2531609),(1500,169883069726758),(1501,1387137825643986969),(1502,69822545387545),(1503,2793753),(1504,1139547610896007344),(1505,98959536365591),(1506,1396239036230049830),(1507,66497856775238581375606917),(1508,18858098736),(1509,756683907134595081),(1510,3579082725447514095624),(1511,1139536614974136484),(1512,1396149971895705625),(1513,414376247372726292),(1514,139104932913336),(1515,20892801507336),(1516,279244069295800328),(1517,169328347734041),(1518,1531277205123473476),(1519,270242367599198216),(1520,69827377725500),(1521,1261037034399662085),(1522,68723637919782),(1523,117661570228391),(1524,114859316620739711664037908),(1525,860220517733777428),(1526,113263053422679),(1527,1134975282328625239),(1528,188572754493520),(1529,1026906481846722588),(1530,119996218070693340615270425),(1531,125358687567913),(1532,9371909852130196578344),(1533,139653278580777),(1534,1711436585126035485),(1535,4686035992509906411542),(1536,170427859386399),(1537,4685909891720340357149),(1538,1134992876326625373),(1539,693321684458194463551394095126),(1540,1139547611432935577),(1541,68727664451613),(1542,4612235508165300944916),(1543,8523538463),(1544,1108009767241474203),(1545,68723033817119),(1546,1135011022027194523),(1547,175925887311889),(1548,1400667318371532822),(1549,563017029469511709),(1550,1121531561642467481),(1551,140753461944496),(1552,571978045477560328),(1553,8523404687681248616600),(1554,1531292598285869076),(1555,1535741218305245192),(1556,136904701649080),(1557,1121523316177813670),(1558,74357239909522245437104278),(1559,423388948346355732),(1560,79167588868105),(1561,2576140873485644109582156943425570),(1562,1121531562246725816),(1563,65288783413198209519108231),(1564,3800443658183540654100),(1565,135804115427395),(1566,12544812889799420968980),(1567,9445746394417134690464),(1568,77379554476576516559077533),(1569,3394502683726497333277),(1570,136904701575352),(1571,136904298922168),(1572,6936804533563037032601),(1573,1130506872912519316),(1574,841876607301413202392781570116),(1575,1108012517093335079),(1576,3088727),(1577,69827377684511),(1578,15436029993),(1579,1153060609606852796),(1580,126458199326803),(1581,1108012517093875847),(1582,9445881518900173889726),(1583,1022420481855627428),(1584,1022418282630906004),(1585,1040457422433992870),(1586,1135011021691650204),(1587,8449437547608159789189),(1588,81921737113668),(1589,572025877991809055),(1590,8301827554674377588872),(1591,1139540462862303355),(1592,1711437685778513980),(1593,1108009767241400443),(1594,37886162312130456947923450029330858006),(1595,12544155305428878786569),(1596,1108016365720871110),(1597,1720444885033402430),(1598,8120680496),(1599,69827108929567),(1600,77380661402821425928437922),(1601,138548934672445),(1602,93701196901652660139024406),(1603,77380587570812985120686244),(1604,170430141087775),(1605,138553766936697),(1606,68727597162525),(1607,1720506457818873918),(1608,210015244501051),(1609,12544240884267293581337),(1610,436893148883689497),(1611,154487558275092),(1612,414368550791315464),(1613,436886549196644360),(1614,1878038432035807252),(1615,14647012050794166018052),(1616,93702081476065156072153110),(1617,193520556793887),(1618,4686035998008270356542),(1619,69825498669118),(1620,170428463235091),(1621,170428463259667),(1622,186923487027268),(1623,193522570109019),(1624,1148557008100319422),(1625,153933708468243),(1626,4685909895569302077460),(1627,77078171589914098054824056),(1628,170429872848918),(1629,414365252659126292),(1630,16643981375),(1631,1153060607593251003),(1632,136347965653055),(1633,1116962534630105183),(1634,9187325324955051303060),(1635,1720444884026662943),(1636,548927),(1637,572004985928663071),(1638,9445872513899875115196),(1639,9408947493957323702462),(1640,572010484359102495),(1641,1720545490481061935),(1642,1139547608681193629),(1643,1144034165945630846),(1644,70730204155725630730969234),(1645,1261048030589820950),(1646,69827377766467),(1647,3137817),(1648,68723033759766),(1649,1589840493758890006),(1650,193522435891280),(1651,208924121587772),(1652,208915598762076),(1653,229252671184955),(1654,208915598639163),(1655,1720444884831576111),(1656,22817767491),(1657,1720444882952527919),(1658,37480722203628425615786028),(1659,262460819560873139399983120400),(1660,1148557009711120606),(1661,1139542110049312935),(1662,945896811412547758549509849134),(1663,170427591024662),(1664,1711436584051941421),(1665,153934379556869),(1666,6896281739058667942238757245206532),(1667,3088665),(1668,1153061707843240112),(1669,389329884951174371177439045442866040242194),(1670,17614096554156082120528953502209196036),(1671,77380587498732848476881044),(1672,210015244607582),(1673,21476384830),(1674,14094897809210108289103),(1675,175930384293947),(1676,609131789255712101704511144070),(1677,175930249535519),(1678,9335119979764321132676),(1679,1585320401323008017),(1680,8634103167071704154212),(1681,940944446718709452741915803692),(1682,9408965512754148131006),(1683,235846922059796),(1684,1148544913002512550),(1685,9408947493956987895931),(1686,14093884496543492988990),(1687,175925082054687),(1688,1720444884026376251),(1689,9445881522749001416911),(1690,140204712886460),(1691,14021056788618216611917),(1692,269902968788186869195566759980),(1693,1837529677708247086),(1694,15385147574504175403090),(1695,9408961009154520760417),(1696,1148553160413692070),(1697,14905446625006944854050),(1698,1026938370905522217),(1699,981902380337037398),(1700,1445725307562344510),(1701,69827377725499),(1702,1711471770773463132),(1703,136347495735337),(1704,1945624865395163198),(1705,29058646076),(1706,572024229194088508),(1707,186923151482948),(1708,18858098748),(1709,1860056472475123774),(1710,9335169515514481582200),(1711,1139540462862303419),(1712,8120885315),(1713,238045945315336),(1714,193520556802127),(1715,126450615779369),(1716,572025878327312444),(1717,1153060608666992827),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1720,193520556679185),(1721,995332902722109448),(1722,1589840494832894014),(1723,4685909895567288541209),(1724,1720506457818644542),(1725,1585335794821480477),(1726,103366442524835),(1727,3579091732646768836616),(1728,74357461301979076122427542),(1729,69827377766429),(1730,176475777417238),(1731,1288081172555046926),(1732,9076838540037124849798),(1733,194069976989716),(1734,77380661434362020442513596),(1735,968389929234120836),(1736,4686022494356415168604),(1737,1720444885033402462),(1738,633902378433328114178943738060),(1739,66498484090639526938181777),(1741,963817601807622152),(1742,117654522871849),(1743,572017632325533727),(1744,1035945568818085929),(1745,175925014814737),(1746,1531292598285869081),(1747,66526963810396),(1748,66526963794000),(1749,114907086069852),(1750,170427658002457),(1751,170429872594969),(1752,1116958680835891208),(1753,6896289166396672217654241090117693),(1754,69519728665474378209755270),(1755,170431214927919),(1756,3456759802610970293227335504126470134083764228),(1757,7674638256168252850309),(1758,175930249420817),(1759,1585320400517718047),(1760,1711498158918041660),(1761,77078097784923955066978502),(1762,3407993),(1763,2793593),(1764,8120926275),(1765,1531279404817391621),(1766,1148554810150936802),(1767,131407076188294),(1769,1153058408234418329),(1770,21475876924),(1771,1724945734069534770),(1772,9335174032859279851704),(1773,1544804499364626494),(1774,125907840303268),(1775,1153047412648550576),(1776,1148554809278136473),(1777,188022327369750),(1778,75264118746180299598749830),(1779,188022797295647),(1780,126455112474664),(1781,7969822190145161560199),(1782,9335178527112722612397),(1783,125909249466541),(1784,140754200355000),(1785,9187586565073077551201),(1786,1585320400987488287),(1787,129757876101284),(1788,38386973864500975047532566),(1789,4686036001307006525513),(1790,140204444663992),(1791,129757876101316),(1792,1121527164602982497),(1794,1531279404817784852),(1795,14020966716625669029933),(1796,1711543788650594349),(1797,572025880273862718),(1798,20804255779),(1799,1540278906820018201),(1800,693314430017724973847230488598),(1801,1477304386861948953),(1802,2150158264725270116431871971909650),(1803,2809977),(1804,66526292500505),(1805,66524950208537),(1806,3088695),(1807,2547833),(1808,66524614639638),(1809,77380587633858425456762947),(1810,9224480049372071608498),(1811,1531277204183556121),(1812,169328817643540),(1813,11807055755334630735939),(1814,169876224393236),(1815,436886549196644374),(1816,1032519674549785472411466539075),(1817,69827377463325),(1818,1544804497686716438),(1819,68725987008579),(1820,1121523316177100897),(1821,22951944259),(1822,7748497032554654227477602180292670),(1823,141303955292227),(1824,69827377684547),(1825,188022327369753),(1826,1585336894333050909),(1827,68727597703235),(1828,186925365878813),(1829,436899747228958751),(1830,3375225),(1831,12618536761822265499673),(1832,4496498711),(1833,125352446337091),(1834,1139541005973397571),(1836,21475385404),(1837,9335065931620117585987),(1838,9445746397716004733073),(1839,9335065933273747423377),(1840,698141513515737155),(1841,15301812291),(1842,12618586375640771485727),(1843,14362288195),(1844,123153691910211),(1845,8449455562006065258644),(1846,1153061709118496990),(1847,175930249560117),(1848,92367097503811),(1849,5645320752829716570179),(1850,8634089656273022795843),(1851,66526628167748),(1852,14832050243),(1853,1387141674136125469),(1854,1067452079008948356),(1855,238048764117017),(1856,5132066178573897822226032639090755),(1857,9445881522747591794845),(1858,1139547599419121689),(1859,188570405322774),(1860,4685909895569301823513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24bc48c8e37007d 0x249c73a403f819a 0x2c4c41789e094c3 0x12a45308aba965f) (w 0x122416e88f915e2 0x1adc3254abb8cae 0x37464998d998c6e 0xcf408b8ac513b1)) (q (w 0xdac2868895122a 0x2782701c4df06da 0x24cc71bc6571bae 0xdbc1b684df1c06) (w 0x2aec6e84e578532 0x122416e88f91cae 0x39d62448c449577 0x2aec745c489188d))) (q (q (w 0x24ac066892f007e 0x2f8255dc03502ea 0x5e42548879062e 0x5e6360854d0a8a) (w 0x11aa746c33f0d35 0x120c7274e8f821e 0x3a3a727c36d06d6 0x2722747c36d06d6)) (q (w 0x18ec48a49c9869e 0x393c7478e918c96 0x3a4e26f86c1165e 0xdbc1b682990c3d) (w 0x43c6034e958cae 0x3a5e24189151222 0x3a5c74cca6102f1 0x23e43da870f1d26)))) (q (q (q (w 0x225274dcb131d2a 0x311c241891509fa 0x3a62597cb2f1d36 0x24bc5978e4f1d26) (w 0x2aec42c8035019a 0xd60ba892b007e 0x3742066c6370c95 0x5d4495803f006a)) (q (w 0x390c0738a0e965f 0xda41b68483122a 0x216447c8b2f1ba3 0x5d4495803f1576) (w 0x1ed403c8d62965f 0x2a1472788e11222 0x43c35b86370c96 0x18dc35b8b2f05fa))) (q (q (w 0x2aec42c80351266 0xd60ba892b007e 0x11ea01fc7631129 0x6a032c47700ca) (w 0x249c0bc84350862 0x5e61d0847882eb 0x23e217ec4d102b5 0x12a400443a19646)) (q (w 0x23e448c885903f6 0x192c5428483090e 0x7ee35d80098c76 0x121c47c8e8510b1) (w 0x24cc357864b150a 0x24420fdc63b03f6 0x7ec4708abb8b3a 0x2a1459588f883f7))))) (q (q (q (q (w 0x358e2ca891c965f 0xc0c15f8e4f8396 0x1ffc33c88f9052e 0x192449986571d2a) (w 0xdbc1b68b2f0d6a 0x208c3d48753096a 0x1e7c2ce88e114fe 0x3a164888b2f839e)) (q (w 0x120c243891910b2 0x2ccc22c4e938c76 0x2cce1b4836d01ce 0x11240ba8cdd1231) (w 0x3a4c0ae863b00ca 0x2a9a0bac1fb125e 0x22544dd81fb867a 0x307432888f90622))) (q (q (w 0x1d6a4ddc63b090e 0x1c9619e81910e4a 0x137c44a81090ec6 0x33744dd885899bb) (w 0x1c946d649bb83c6 0x137c14c88950212 0x120c74289188e4b 0x1c9447c82db0ca2)) (q (w 0x5cc07f47258c76 0xb7c042813f0282 0x216408f8487183a 0x5144dd88e10e4a) (w 0x5d431d800f002e 0x1c9631d8acc82eb 0x39c22c8e7f0f51 0x23e414c836906da)))) (q (q (q (w 0x16742ec88e09377 0x26ee4dd863b1222 0x24bc4dd8c0910b1 0x5d631d803502ea) (w 0x15ac5838a6f0711 0x155c2e3887903e2 0x1e448e8c9b18c6 0x24cc00488e10b46)) (q (w 0xda449388b71a7e 0x120c48c83a5001e 0x192c488848710b2 0x2c1c53749bb8c76) (w 0x7c420d815f0036 0x22dc2c685871822 0x57e2508017124e 0x7bc0048d291265))) (q (q (w 0x155c48e85a311c2 0x11b448883a502be 0x18ec35d864b1376 0x20ac51081ce8013) (w 0x195c70085dd0d36 0x1b044998919067e 0xb2c603415f8d6a 0x1ffc74a869b11f2)) (q (w 0x1e7c53f870f13ca 0x216432b81cf0f52 0x120c24389331232 0x192c32685dd0bce) (w 0x24742ab815f0b0e 0x7bc47089110b46 0xe9431d836f06da 0x15a20afc009125e)))))) (q (q (q (q (q (w 0xdb425a8d3d1056 0x1b0432541f18cae 0x26ee31d84830ad3 0x24cc4dd81f11231) (w 0x57c6158d29123a 0x261d28009125e 0x57e47c85d9125d 0x24820f8c3890add)) (q (w 0x2601a81750012 0x1ed4393833d0321 0x137c44a811708d6 0x5160a2836d06d6) (w 0x2c4c41789e11c7d 0xdb41b58afb09d2 0x11ae360891882eb 0x22522ecc93302ea))) (q (q (w 0x17643254acd93da 0x18e4004891515ae 0x12246e888588bb3 0x1ece1b587b31232) (w 0x19342448e9710b1 0x302672187b50e1e 0x23e431c848910b2 0x2d23d9c5750f66)) (q (w 0x1ecc48c848b096a 0x168c71e47b3922a 0x20bc16f88e1067e 0x2bac2458b130c9a) (w 0x18e41b5851b09d2 0x3132631c911122a 0x38443c8329180e 0xdb46e888f908b2)))) (q (q (q (w 0x1c3c087892f06d2 0x390c3d68a210f6a 0x337648c848910b2 0x3372694c33f05a1) (w 0x244448a87b318c6 0x318e14c8d288f67 0xda41b680e708b1 0x34a62548cf099bb)) (q (w 0x1932604c6391811 0x1ed43878911180e 0xdb41b5810f1c1e 0x193269ec639122a) (w 0x34f442c8dd185ba 0x179c7004d3d8c72 0x23842d1891d1c7b 0x244448c864d05be))) (q (q (w 0x1ed271fc6390912 0xdac1b68e0f0dd6 0x23e414c8e3f10b2 0x24543d989331a7a) (w 0x5d435a89328dd7 0x1bac3d9c91502eb 0x1bac23585d90012 0xb0a235c0090bb2)) (q (w 0x35c32686271c9e 0xb6c1b4836d08b2 0x337447c859d11c2 0x216472187ad1442) (w 0x176648886c10912 0xaec2b646eb9232 0x188c727c68f1a7b 0x171c32586530c42))))) (q (q (q (q (w 0x5f442c4e7f8d82 0x194c31082dd06ce 0x358a0bec36b0c96 0x358e48c86eb1cfe) (w 0x5ec3cf89990d21 0xdb406b80ff08b2 0x3fe47c829906d2 0x128420884350035)) (q (w 0x50a0bdc5490a9e 0x21e416f80850332 0x167442c80eb11c2 0x1eb45108cdd08b2) (w 0xda41b680ff1c76 0x1b04375800f002e 0x3fe6b188f91232 0x5c07f849f05f9))) (q (q (w 0x2b3207fc9191242 0xdac678879f1362 0x2b3603a812e85fb 0x320217ec4a905f9) (w 0xbe463589330c6e 0x66425081590456 0x8ae44a88b7169e 0x1e240a28e130a89)) (q (w 0x8ac42c8e0f0f62 0x3fc49782fd02f6 0xdb4493836b0d82 0x24843758919002e) (w 0x2ae207fc911122a 0x3fc01a414596ee 0x2b4a07fc46b0012 0x43c097422b83c6)))) (q (q (q (w 0x77410c82df10b2 0x20c30885dd0b02 0xeec216883b0526 0x1c3c1b7836b0842) (w 0x38ec3d887e30f6a 0x48453d893285fb 0xa4c41d807510b2 0x7740e583a08dd7)) (q (w 0x48410c821b1266 0x4862ca891d05be 0x2bd447c8c071499 0x1bac0908859021e) (w 0x247417e83bd00d2 0x1c3c3c487c70b2a 0x1ed43d889b116ee 0x24442ce88e11c76))) (q (q (w 0x245401a836906d6 0x3fc23589210012 0x2448a80ff02ea 0x246b0892a8013) (w 0x4863a2828881ff 0x33fc11d829f19ed 0x33241b1835f05a2 0x4bc48885a500ea)) (q (w 0x22d43b98b770e1e 0x2164004892b124a 0xbf6004892b017a 0xbf21d0c6191c41) (w 0x2ca17ec8591ca2 0x12dc3b286ef09e2 0x33c46698ceb0476 0x2ddc51089e506be))))))) (q (q (q (q (q (q (w 0x204c40588090ee6 0x249445a864518fa 0x1b0c338833f024a 0x2ce499851b1256) (w 0xda41b68c690275 0x1bae1d289ea88d7 0x2cc72386b1125d 0x2449580ff05fa)) (q (w 0xa644cc868c8167 0x395434a832911f2 0x12a425b88791222 0x202c4048a2119e2) (w 0x24ac7238645125e 0x24aa059c0b30012 0x12940b040ff9cce 0x56217ec0170cce))) (q (q (w 0x288469446ef85e6 0x23e44058a630f13 0x21623f1ce1b0c8a 0x34449948b79c32) (w 0x5c37740d18d66 0x26c40b58de28ddf 0xcfc3228ccb1012 0xdac3778a3f1266)) (q (w 0x246443c8e7906da 0x2cc004892b006a 0xa644cc8e2282d7 0x1efc37e80ef1222) (w 0x20245108cf1098a 0x143228a911016 0xf141df83690016 0x13440b181250ce2)))) (q (q (q (w 0x24ac059891902d6 0x2cc48c80d10012 0x16004892b116e 0x56a068c4a102b5) (w 0x1f8a0adce5b002e 0x246442c815b05fa 0xd4004892b0166 0x56e05989190d7e)) (q (w 0x249445a85c506c5 0x18ac032416b867e 0x5dc34842fd8c42 0x134435f817a877f) (w 0x249c25080d1169e 0x11e2068c485002e 0x121408f80d10dd6 0xd4002891502b6))) (q (q (w 0x2cc48c80091256 0x34614c8794800b 0x56e2428c3b00c9 0x22520bdce41125d) (w 0x191440489b11cca 0x24ac0ad80fe8b8b 0x24bc73084a10946 0x31446f140ff9256)) (q (w 0x40408f89150c8a 0x11ac0428e7082b7 0x216400b8b4f02b6 0x216448885c50162) (w 0x1449780ff0162 0x246401a80091256 0x394470840058166 0x6141818e588013))))) (q (q (q (q (w 0x204c3b9870f0012 0xd648880050c8a 0xdb401a80d708b1 0x19144058a2106d2) (w 0xd43c4880a806b 0x2a3c43c40358c8a 0x1d2c1584035806a 0x15b434681b31332)) (q (w 0xa6452585c70606 0xd42e288588163 0xcc407c8388806b 0x15b42b783f70b8e) (w 0x2ce0cc82d90396 0x238407fc5a51221 0x341c00440b38166 0x225464688790c8a))) (q (q (w 0x15b42e3892f1222 0x216407f88e10396 0x27fc51d40098166 0x24bc49980b38cae) (w 0x153c26f86bf0d72 0x6c53040ff8a8e 0x11ae408864482b7 0x199421a843102b5)) (q (w 0x1afc2e3868d0a9e 0x390449944a1924e 0x56c2838509122a 0x153c2a484350862) (w 0x74c1c445c5924e 0x18142b6856b0dd7 0x24bc2e280ff086a 0x2601a80090942)))) (q (q (q (w 0x26004855713d5 0x3c4152844b01a9 0x14342a244a1823a 0x260048e628b8b) (w 0xd92330c01b0cc1 0x171c6b546ef951a 0x10c4493815a8dfb 0x2673c800882b7)) (q (w 0x183a330c9270cc1 0x47c0bc478984da 0x15ba3dfc50b02f3 0x141c54b47e38aae) (w 0x27ae62b891c916f 0x29361b4836d18d1 0xdb4154c2a908b1 0x133c07f4a6186d2))) (q (q (w 0x395c4974a7b886a 0x15cc71885c70a92 0xec739891d0286 0x24444d480a10b3e) (w 0x3fc0c282530872 0x21e40cc818314f6 0x33c422c84a901d6 0x191442c880b1442)) (q (w 0x141b4836d1c36 0xd40048a4d11f2 0x141c28586608013 0xee19f835c806b) (w 0x129a07fc33d18f9 0x2bc2129c5090cd2 0xc6c62149a98cae 0x133c4978879149b)))))) (q (q (q (q (q (w 0x207a53dc4a9099a 0x2cf240fc117158a 0x1b042a24a8f861e 0x29544f48914952f) (w 0xb7450989330d82 0xa6452649e9925e 0x21e44f488f9149b 0x12a426684cf125e)) (q (w 0x293449749e9952e 0x118c5008e48949b 0x23e416e8a55122a 0x14b44978879149a) (w 0xdac25484cd099e 0x14b64f484df06da 0xf341e48a550a31 0x27a436082dd1426))) (q (q (w 0xa1c556835a9427 0x146452a82df11c2 0x21e419e830f1c06 0x6740cc88951076) (w 0x23e414c86c10a9e 0xf244f4852d1426 0x18ec3254519879a 0x3a1a4f4c6c10a5b)) (q (w 0x284e14c8e8f021e 0xcfc50989e91229 0x24ac42c8e031266 0x13342a284df0012) (w 0x2449586c10a32 0x29ec72b854493d3 0xa6436089e9125e 0x23824f4c0091256)))) (q (q (q (w 0x66c41d8a1900e6 0xdac5b389a710f2 0x2884694854f021e 0x146442c8e8f0f5a) (w 0x38524d3c4df1d22 0x64418b831504ca 0x263c68d87631b0e 0x2ddc39388950212)) (q (w 0xcfc4f088310ee6 0x1adc35e8933125e 0x249445a84df134e 0x146442c83c50016) (w 0x99604e81868017 0xf1600486c11255 0x3a424d3c59d1241 0x116c3cf89b11c86))) (q (q (w 0x12a4267887901c2 0x23e400583c50a8a 0xdb428c885913d2 0x2e004892b06d2) (w 0x22521e2c10f18c5 0x142428cc933103e 0x207e26f836d06d6 0x207c330850f0a31)) (q (w 0x245426f836d06d6 0xcfc0ae4519806a 0x3a3c3da8b7705aa 0x238442c81e3021e) (w 0x146447c82db05ba 0xd626f8035122a 0x24cc48a817d02f5 0x24ca0aecad71376))))) (q (q (q (q (w 0x26ec48a417b9352 0xdac42c80e7172a 0x5f647c80091256 0x66443c830f1885) (w 0x23e414c84a902fa 0xd42a2854d02ba 0x24ac00589b51242 0x2449586530012)) (q (w 0x2e004892b0d82 0x24aa01ac44900c9 0x24820aec0090ad2 0x2449586391576) (w 0x1af4325417d82ba 0xb6c40f88f88a33 0x195c60545698ca6 0xb6c497887911f2))) (q (q (w 0x129c32984c70992 0x2384005800502b6 0x24cc312862102fa 0x24495815d0c6e) (w 0x16004892b0d82 0x104429a85690cc1 0x57431d8915000a 0x24495817d11c2)) (q (w 0x1600584350016 0x176449086c11811 0x1eb45108cdd11f2 0x24541b5836d1c1e) (w 0x1424488590906 0x374a002c0091256 0xc4433e400985be 0x56e18882b08017)))) (q (q (q (w 0x1a7a0aecb771aa1 0x1ad40bd417d941a 0xdb42748e3682f7 0xa64002891906de) (w 0x23e425a817a894f 0x1448c863b183a 0x24643d986bb125e 0x14d6325817b800a)) (q (w 0x18e4499822b1241 0x24641b585350c6e 0x194c16f88e1000a 0x5ee0bd8e9102f6) (w 0x14d64998e3f134d 0x24540ba8911094e 0x5ec0028919090e 0x14d2253c2dd11f2))) (q (q (w 0xdb41b589b115f6 0x121c48a81751222 0x14d60bd80051232 0x12a434686290161) (w 0x171c29a879f19e2 0x168c48e84a7125e 0x244432682dd11f2 0x2464243891502ea)) (q (w 0x2382058c17b000a 0x24540ba80b1074e 0x5ec0028919090e 0x27dc25480b48163) (w 0x73c4978595123a 0x248457d87ad1442 0x18dc31c86471266 0x121c48a81750162)))))))) (q (q (q (q (q (q (q (w 0x24641b6836b02f6 0x23e2058c911000a 0x216466e848b1432 0x10dc04e80c2816b) (w 0x5d422f80b482f7 0x216472187ad1442 0x2cec00289190162 0x390c08787b50e1e)) (q (w 0x2d648880b110b2 0x5d60738c2719b9 0x19542d189eb125d 0x29fc18187ff1d2a) (w 0x39c66e8a610f3e 0xe9e1b7836d0532 0x24bc253c3291495 0x24ba29ac4a9096a))) (q (q (w 0x15a618183291ad2 0x24844f28c8f1c01 0x73c32b8b2f0f3e 0x246448880b110b2) (w 0x2d448a863b000a 0x15ac74083888bb3 0x335462b86290c5a 0x15a42ec892f0b8e)) (q (w 0x13c325833f0a6a 0x21e431d83a711f2 0xda405a89151936 0x216403c80051232) (w 0x315a1d3c9110162 0x248229ac6630652 0x2d4027859d1c7a 0x2c442c80051232)))) (q (q (q (w 0x39440ba45699222 0xe9c499856911f2 0x2c442c891100f2 0x216459988f882eb) (w 0xe9e35d892f0162 0x167434d8e391241 0x195c19f89111062 0x1ad449986bb125e)) (q (w 0x24640ba83a7009e 0x2c442c80b5000a 0x1fd42ce8cfc874f 0x9fc3cf86dd13ca) (w 0xd7c1b181cf062a 0x195c1d387731a2e 0x1ad44978933067e 0x22d41e181750d76))) (q (q (w 0x24440028919124a 0x73c66e815e82eb 0x1c3c073813082bf 0x245431d815f0f52) (w 0x24640588859016a 0xe9e0ba88e1000a 0xd7c0988b030ffd 0x24bc499833f0cae)) (q (w 0x2a1416d86bb0d6a 0xdbc1b683a711f2 0x1ea438787730f3e 0x18ec0ba88e102be) (w 0x2c442c80b5122a 0x149a1d3c0051232 0x1aec49784b50776 0x57c51087c9150a))))) (q (q (q (q (w 0x8540ee803e8787 0xf0c47c86070366 0x1a403a883b0526 0x1ea45bb8753074e) (w 0x18ec0ba88e102be 0x2c442c80b5122a 0xfe00289191222 0x2c630984130c15)) (q (w 0x2d649288b519ed 0x244401f8e531255 0x5d60d9857282bf 0x18421d3c5f10c15) (w 0x13ac29043c38bda 0x17661d484768ad3 0x198601f8e791255 0xfc49580051cd1))) (q (q (w 0x5ac49947b3925e 0x246425b8dc882d7 0x1601f892b000a 0x21e41948d3502d5) (w 0x19c433082ab000a 0x204c5bb87730f66 0x191440489e51016 0x38aa002c03f1256)) (q (w 0x1447c82991332 0x191440988090ee6 0x171c330803f1256 0x11ea002c7b302be) (w 0x39f42b5403f8892 0x1afc525415f8ade 0x171c358868c82d7 0x1abc32746618cc6)))) (q (q (q (w 0x207e1e685168f67 0x15b241dc4df0a8d 0x12a434948598bfa 0x72c07882c290f3) (w 0x22d613e8c7c912b 0x34ca492c50d0d45 0x39c4e249998a1e 0xf242188d94934f)) (q (w 0x275416949a98d72 0x11ec1d28d8e93d3 0x60a4f5c64108f2 0x2bba509c4cf013a) (w 0x36dc1698335018a 0xa8c15f4a19859e 0xa2c3054a4d8396 0x298634a8b070bd6))) (q (q (w 0x29ee0f6828b0431 0x161a0aac43f02a9 0x19041054aad8c7a 0xf1a55dc5890b16) (w 0x163a562c3e90926 0x2942577c5e70c7a 0x752578c349069a 0x15ac1268af58086)) (q (w 0x18a4597c56d1607 0x1aec2e38a4b0d1a 0x12d432b8d909667 0x8dc5838d5e9677) (w 0x37407686d4969f 0x302625a8baa980f 0x5400d801f0fad 0x112445b486990d2)))))) (q (q (q (q (q (w 0x275416848b7898e 0x302e4d889b3021e 0x1a3412a82f1046d 0x1b545624c278d22) (w 0x19e41598677005a 0xa741594c3b8562 0x18fc2248dc2853b 0x31a618c86789887)) (q (w 0xc6415882430cf9 0x119a635c9bd14d6 0x2ddc4d882d300aa 0x323e08c88131012) (w 0x2a8a664c4010739 0x2232551c33f09d2 0x2b4a665c9b30ec6 0x18e446d88cb0726))) (q (q (w 0x383a569c1a50c6e 0x1d6c4288b13087e 0x230c55c83930912 0x18e456988db1196) (w 0x33760d381a50c6e 0x56e0d181a702b5 0x33ae3ad8b131341 0x2232678c9d9022e)) (q (w 0x2c960d381a5164a 0x235a67bc3ad08a9 0x236a592cb250d76 0x230a592cb250d6a) (w 0x4aa592cb250d82 0xed42934cfd9ab2 0x34ce2ce88ba9a53 0x13c42904d519196)))) (q (q (q (w 0x35861998c7c9ab3 0x4c26b1c593118d 0x11aa683c6451a0e 0x302235c12b0e1a) (w 0x37da6b5c439033a 0x337445d4d878b8e 0x194c32688bf19bb 0x43c1694a5594aa)) (q (w 0x231c0e58bb49b1f 0x18e446588bb0b2a 0x35426c8ca850c46 0x2f3a6a8c64d0c72) (w 0x2f5c4464d9583a2 0x21440d288bb00f2 0x36444568d5105ba 0xb960fb82e49aa3))) (q (q (w 0xb4a6c8ce1f1c19 0x18f44134dc39c3e 0xcf44464dc98bce 0x234c70f8de39c1a) (w 0x14926a8cd511c07 0x19144694e118842 0xd8c5218e0c9c27 0x202435d8e129c2b)) (q (w 0x69c0d28ab91366 0x380a709c8db1aa2 0x35466a88e130d5e 0x22b2709c2dd1ba5) (w 0x1a6a699c2db1a66 0x386e19f8e1995d2 0x69c0d286571572 0x236a710cd5111ae))))) (q (q (q (q (w 0x38042ee8e210bce 0x230c0278d331196 0xb7445688511376 0xe22699c45f05b6) (w 0x18ec6fe4e2387ee 0x2de433a4e2b9a66 0x195c25a8e150a4e 0x235c71085dd067e)) (q (w 0x28a43ab89bd1aa2 0x38ac46d8ab90eb6 0x230a5bcc1a5034e 0x34cc31d8b79186a) (w 0x2d6e06b8b5a96f3 0x30d631b86b70c99 0x223252ac6c114a9 0x235c35b88db133e))) (q (q (w 0xb4c5bb88311aa2 0x22fc16e8851021e 0x69c0d28a5516f2 0x69c21f87949a67) (w 0x235c32b8e158352 0x43c16987571aa2 0x2de445f82dd10a2 0x38860d381a514aa)) (q (w 0xe4c35185e71195 0x385426f8e0f0caa 0x18dc4d088bb087e 0x1d5c6998e2111b6) (w 0x43c169875b1626 0x2de445f82dd10a2 0x29560d381a514aa 0x34ce0d381a51b1d)))) (q (q (q (w 0x18e446d8dfb1195 0x20ac51d4d8f8c6e 0x236c32b84e91c2a 0x22fc6c7864d0d6a) (w 0x295446188bb16f2 0x354616e8d5111ae 0x236c45686b51509 0x20c40978aa300f2)) (q (w 0x2ddc569870d1626 0x21440878d330eb6 0x295446188bb1aa2 0x2772461cb79117e) (w 0xcf46c84a55896a 0x230e4618e029547 0x2c3a569c42d0a4d 0x103c55d4b0f83da))) (q (q (w 0x105c1054b798b16 0x56a6a8c589082f 0x56e46188b114d6 0x1d5a6c7c5e71b99) (w 0x194a0adcde302b6 0x28746994d918912 0x230c45881a30c0e 0x34ce2ab8d8e943b)) (q (w 0x372462b8d631195 0x2c8c19988db0d62 0x1d4c15883031c1a 0x68c0d286451026) (w 0x19544d9815b11ae 0x234c0d481a70ffe 0x393421f88c31162 0x372446d4d6391a6))))))) (q (q (q (q (q (q (w 0x6947068b230666 0x231a6f1c8c31162 0x1a442548b5318ae 0x29ac51082b10606) (w 0x68c0d38de30eae 0x2c8a0d1c8c31162 0x198c3ca88db0eae 0x6a40d381a50caa)) (q (w 0x232a0d3c8c31162 0x10fc0d3859d0346 0x22b445d815b11ae 0x28744288d6305be) (w 0x193466e86528347 0x358c35d8d630346 0x1a420adc15b11ae 0x296c15841a389a2))) (q (q (w 0x6a6208854e834f 0x115a463c34506bd 0x332c3a548cb94e2 0x2c94004885117b6) (w 0x22fc46188b1034a 0x39c5bd41a582b6 0x22fc24388511176 0x192c46188b102b6)) (q (w 0x22fc31d87510e1a 0x6960d288ad02b6 0x6945ed8b1910a1 0x22c40ad88bf0c76) (w 0x209433c415b9186 0x2c940ad41a58cae 0x184c20985fa82b7 0x10c1c445fb8c16)))) (q (q (q (w 0x173421a861290a3 0x67421c854c915b 0x56c55188d29163 0xdbc2aa415b911a) (w 0x1e361b7878c8aab 0x1dd23c7c36f0f1d 0x1ac46e4436f86de 0x1ece31b87b28eeb)) (q (w 0x24a2446c63d1bf9 0x18f469f48bb8d72 0x230e31c8df2917f 0x27da469c6391c49) (w 0x1ac429a48d78d76 0x236e0cd8a128a6b 0x2252494c5ad1589 0x12fc4d1489585b2))) (q (q (w 0x27de00b8de49347 0x26a2509c6631b19 0xc6c3d349a987aa 0x287631e8d248f4f) (w 0x163a551c4e91bf1 0x37f22c5c58b0c46 0xa9444a458f8c6e 0x284e3578a12912b)) (q (w 0x259a562c4bf1a6d 0xf1a58cc59b0b42 0x129a592c4ab0966 0x7c66c44a789a2) (w 0x332e62a8de897b7 0x1de618807710b9 0xb9c5cd8c330f19 0x267434c824504d2))))) (q (q (q (q (w 0x1d844178ce90cea 0x1eb458989bd0f2a 0xa8408880c71342 0x31e0ad843f000a) (w 0x91413482e71735 0x33a433a899d0d32 0x1eb458989bd105e 0x1b141ca811908ce)) (q (w 0x56c00286f70df2 0x91417386a08df3 0x20bc6748675133a 0x56c3d68b13137a) (w 0x19d41228b9a8d43 0x1ffc415881b1a22 0xb2c173834d0f2a 0x59424b476182b6))) (q (q (w 0x33a415683c701de 0x20ac41789bd0f2a 0xe4c3c787610d3a 0x1b543508463071e) (w 0x4640878b610da6 0x5960ad86f9000a 0xd3436887ed0b85 0x19d44ce824505ce)) (q (w 0x2c4c4de882f19d2 0x31c0b289a10f5a 0xdec1bf837d087e 0x1e3c3ff40c782b6) (w 0xe4c08882cb0daa 0x118c232899d072a 0x56c00289b113ca 0x19e4063845682cb)))) (q (q (q (w 0xdfc0b2881b0f3e 0x34ea063c43f06fa 0xb9c1a682450e86 0x19d433c838f0726) (w 0x118c4ce86991a22 0x29fc4d889e51046 0x10fc06384550f3e 0x6f415a40c782b6)) (q (w 0xab60ad877682cb 0x3972165c6b315c9 0x29c415b44978d72 0x1a3c254830308ae) (w 0x440b046a18d1a 0x58612781d90312 0x93e33284cb14c5 0x1a5237cc7990fe1))) (q (q (w 0x26c44f4476187ee 0x273470747779366 0x43c03c8393025a 0x1e3e1fa88508f1b) (w 0x235c2b589e98ada 0x27344d04cd98b8e 0x2d6461249cd8256 0x309630c861d0cf2)) (q (w 0x56c14480b50e91 0xb9c17482ce816b 0x3376087812c8e93 0x1a52690c96b1a41) (w 0x3482692c5cf064e 0x320269bc4c7099a 0x2b942f78255184e 0x1a342e68d210a12)))))) (q (q (q (q (q (w 0x25ac4cc8d37147e 0x140a69bc6631192 0x119a281c73b0f82 0x112424047c18726) (w 0x12bc22a4d3f8c7e 0x56c36a82ad078e 0x44415082d29ac7 0x12fc55b84549b1b)) (q (w 0x3ba55bc9bd1442 0x3be0ad86c50dee 0x1bde08e80f10279 0x372627884eb12ad) (w 0x372444d84e91155 0x378e2fa858a9b93 0x2b920d4c1a90a91 0x4640774de58d5e))) (q (q (w 0x152a077c10f0222 0x19126f4c435099e 0xc5433c4aa99552 0xa646c2835c9be7) (w 0x14408d4d85867e 0x11e26fcc2d1059e 0xb526fdc05900ba 0x11926fec34f022e)) (q (w 0x1a6a701c10b09ea 0x1e0c1ce4e0d8742 0x12a46e384569c2b 0x13cc27c8a509b8f) (w 0xa6c4d54e2182b6 0x38ae085812e9c4b 0xf7e29283df0a41 0x30ca049c15b0125)))) (q (q (q (w 0x56c3624c3382b6 0x360ad800c8d8b 0x2bb2364c15b0d91 0x56c36a4aed82b6) (w 0x2d860ad8b608dab 0x1d02369c15b0da5 0x56c3a1474182b6 0x2e6e0ad8b9a8e87)) (q (w 0x1b72368c15b0da1 0x56c68246dd82b6 0x29460ad8a509a0b 0x1d926a1c15b1a85) (w 0x56c5fa476582b6 0x34360ad8d0c97eb 0x36e264fc15b193d 0x56c50c4db982b6))) (q (q (w 0x2bc60ad8af09433 0x30ea14ec15b0539 0x56c6034c3b82b6 0x9f4210861282b7) (w 0x38c62118a50980f 0x2cf271bc37d0acd 0x38e61a284f10dc2 0x38fe369873503d1)) (q (w 0x6440c9804d0da9 0x3a6074816701b6 0x53c0c8804d0325 0x1c5c07480dd02b6) (w 0x14941ef8405078e 0x1dac39085af0a42 0x1d02026c7711452 0xa1452840e98da6))))) (q (q (q (q (w 0x1402641678f36 0x1a7432f8e3906be 0x13c41a2869f1526 0x6460ee8210809b) (w 0x8464a2842d1091 0xf1a71cc61b0b01 0x390e22c8e4182b6 0x134724cd531061)) (q (w 0x91c306404d868a 0x1b143734e5184a2 0x1b4c396407f80fe 0x1c4c68546e78386) (w 0x342e3698b610e82 0x37626f2c6371bc9 0x13a434f4e538906 0x18dc31c897a9cab))) (q (q (w 0x396608789cc9caf 0x6c3ec4e5b81c2 0x39764af801f002a 0x21a2730c6d5078d) (w 0x350a731c4d30996 0x39961af8365066a 0x17841a68e191609 0x171c3094e1983ca)) (q (w 0x1d861fa87609ccf 0xde10c80370425 0x306e60d86190e9d 0x162c5c7c1ad171d) (w 0xacc01686e69cd3 0x42c4e646e78562 0x7bc1d2858c939b 0x13843c84e718c82)))) (q (q (q (w 0x9842f24e7389ce 0x13040758be89cf3 0x39ea5f4c9bd14d6 0xdec7304e7d861e) (w 0x18a431883009cff 0xa6408782d09d03 0x15ac428856c9d0b 0xf3e2dc85b5079e)) (q (w 0x161a747c05d0415 0x16dc748c58900ce 0x1dfc1ce4e938b72 0x13a4063477f8f22) (w 0x12a461c40c78cae 0x3a5e0f18b049d2b 0x2f4274ccc330d35 0x39c0964bd183c6))) (q (q (w 0x3a761bc845c9d37 0x162a74fc63d0d49 0x43c3bb4ea1871a 0x385636a8e149d47) (w 0x383a752c1b30ad9 0x15aa753c2d30c3a 0x119257ac56d15ea 0x18c61b4ea98222)) (q (w 0x3aae18182c4986f 0x257c36084390c11 0x16e42da85b71186 0x3abe2d289409d5b) (w 0xa54756897f11e2 0x3ba116c231045a 0x31f214ac455005e 0xf545f64ead867e))))))))) (q (q (q (q (q (q (q (q (w 0x100c7304bed9d26 0x18f46b086ac9d63 0x25ac51c856c9ac3 0x16e42da82350462) (w 0x25fc75689868463 0x9f42dc85b71186 0x2ddc571423592be 0x191451cc8131012)) (q (w 0x25fc6b0823495c7 0x16dc2dd895f1186 0x383a11ac27d0b72 0x2ddc0878d619972) (w 0x3ab640489b11026 0xcfc4c3863d0d59 0x22d42db85bb0666 0x1944241820a8d5b))) (q (q (w 0x162474985870412 0x16dc356897f0c72 0x8d411685b907aa 0x26c44f28a5e846b) (w 0x25fc19f86451012 0x162431e8639130e 0x16dc03383a512a2 0xe3411a84df0b72)) (q (w 0x9f407f88a48d5b 0x297e19f8ae281ff 0x82407f865112fd 0x8b42dc85b70b12) (w 0x82c11a84710c82 0x162a07fc3d50d5a 0x297c4bf422d8b6e 0x161c5568639130e)))) (q (q (q (w 0x16e42db822d03ba 0x3fe07f823509be 0x25aa116c33d1149 0x249211ac3cf0b26) (w 0x16ee2db85bb0c7e 0x3fc4ba85951281 0xf3e1e7896a81ff 0xc343a140ff81fe)) (q (w 0x1b044af46ad860a 0x25ae27c8c3a924b 0x24a252fc6bb0ca5 0xc54528492982b6) (w 0x299261dc30915c7 0x12bc33a4a6584fa 0x189c15f4e938cb2 0x3ad63a187fa9d67))) (q (q (w 0x3a125a1c63b1685 0x3fc3054aa7954e 0x19da75bc5b50b6e 0x1aec75b4eb98cae) (w 0x3af635a8eb69d77 0x16dc2c481dd1645 0x329c74c4ebf8b72 0x268c4f28e09067e)) (q (w 0x1f243e38773137a 0x183421085270fa2 0x230c25a89751a96 0x249c2dc85b50b6e) (w 0x260c4c3865701fe 0x3adc4928ebd1d76 0x10fc22a43cf879e 0x352e0738c9c924b))))) (q (q (q (q (w 0x1b361b186cd1c55 0x27844e889d5101d 0x2d4a407c33f021e 0xac24e8c67516b2) (w 0xdf422c4b598372 0x3ade082812a9d33 0xb3a118c23111e1 0x177c34c4ebb853e)) (q (w 0xdf464e4ebd89da 0x12bc6ab4ec181ce 0x1b443f64ec386fa 0xf3c757897e9d8b) (w 0x1b243a348f191e2 0x3abe144807100da 0x1d0a763c3391a61 0x12fc33a4ec984ce))) (q (q (w 0x2e6c0f08b609d97 0x3b3e18a86ee9d9b 0x3b4632d830b0ced 0x149a769c3791521) (w 0x1247534ed58966 0x1cc276bc10f0096 0x1d0276cc1e90dba 0x2ada76dc3430672)) (q (w 0x77416a4edd887e 0x16942cf82309dbf 0x8c64a083cf12fe 0x8d61e7823512fd) (w 0x2674028811112d5 0x26f44f28b2305a2 0x202c4048b770ea6 0x195c18886451026)))) (q (q (q (w 0xcfc30586bf1306 0x249c2da85ab0b6e 0x242414c895f01fe 0x3fe1e7897f0462) (w 0x25443208e1f1d7d 0x25fc11a897501fe 0x3fe1188909079e 0x261c31e8bed1559)) (q (w 0x8d44ba85b901fe 0x1ae42dd42358b6e 0x3fc4c3823512a2 0x101452840ff92be) (w 0x45c4ea8804846b 0x12e468f440589d6 0x16d620288a48b57 0x7e61ae81f91609))) (q (q (w 0x366fc800d0e05 0x16ee73e861d1651 0x2542381c7531442 0x26c44098b770b6a) (w 0xf3c4bf86451012 0x3b45b040ff81fe 0x25d47388aba8b6b 0x2c140ee89410b32)) (q (w 0x3fc11682311212 0x23c4322881316ee 0x25fc2dc83d50b6e 0x1acc5b240ff879e) (w 0x8c635f8aa0845b 0x220c4bc8e8312f5 0x13445bf43cf92b6 0x102c6c943d58d7e)))))) (q (q (q (q (q (w 0x1312205c4f908c6 0x3522dbc73f0f7a 0x332423145b981e6 0x12bc32c8aa88e7f) (w 0x23c62e08676914b 0x242634986550d31 0x19da253c6bf094d 0xbac0c7465b8cb6)) (q (w 0x350c053833706be 0xebc3bc40a784fe 0x119c09684090052 0x11641f289a1092a) (w 0x2072175c43f08ae 0x224a1d7c5ad0b66 0x7c010449581ce 0xf1a493c0150036))) (q (q (w 0x6ec15b4941871e 0xc544784951861a 0x21b43598e8291e3 0x215c430886f109a) (w 0x25ae6bc858a92bf 0x240c35986630a71 0x25d6480890d121e 0x398232dc3090cb5)) (q (w 0x1ffa4bfc37f071e 0xada3ffc5b30b62 0xd2a4c1c1b5061a 0x19741e3434b8cbe) (w 0x197c173869c8cbb 0x179c2ab8aac930f 0x1dec1c7838493ab 0x13143dd87bd0e72)))) (q (q (q (w 0x1d7c2aa438587ca 0x12fc257879087cb 0x25642688880898b 0x1ce62e385728aab) (w 0x1dee19b83411735 0x24323ddc6190ce9 0x1ef648789030cc2 0x25fe1bd839512fd)) (q (w 0x320457282f114a5 0x15ac0d5824d0c46 0x198c62b85c70e72 0x3b6c1af4a5381fe) (w 0x2aee186835c9543 0x256a5bfc5e71d3d 0x18f4348888309a2 0x35025f6c6630d4e))) (q (q (w 0x249a664c63d0aae 0x25d426384cd1332 0x3fc480890f0d66 0x25d6314856a924f) (w 0x347e31e85f50595 0x752654c1111951 0x27d46ff4d418baa 0x8da6bcc903120a)) (q (w 0x3fc5ba423781fe 0x2c1e07f8b0696eb 0x2d025d1c0ff1745 0x3fc5344b4181fe) (w 0x2bce07f8af294d3 0x6a00ac0ff0029 0x3fc00f401b81fe 0x206607f8818803f))))) (q (q (q (q (w 0x309a378c0ff0de1 0x3fc5304c2781fe 0x2d3e07f8b4e94c3 0x39a25edc0ff17b5) (w 0x3fc5c74e1f81fe 0x2e3e674898081ff 0x232446e8cc91199 0x540104e61835a)) (q (w 0x3a0e19d87409cd3 0x2bc452883470a05 0x2bc600f87c4868f 0x5400f801b0fa9) (w 0x3b8631486a29d7f 0x2d4a771c299191d 0x3b8c0ad4ee59442 0x280650087c09dcf))) (q (q (w 0x3ba600f801b1cd1 0x3bae0e385cb0ad9 0x6be0d781ab0585 0x3bb60e385cb0ae5) (w 0x189c31685ef0d45 0x39ac19882c31746 0x7c3db4eef8396 0xa8c1a94ef1802a)) (q (w 0x12544274ef38c4e 0x3b9e21f8ee6892b 0x2bc277ac6190561 0xd72578c0150036) (w 0x3bde15886e70472 0x3be6182830d0e81 0x240277dc31710e9 0x19e277ec86101ce)))) (q (q (q (w 0x13344344ef59dea 0x2d942fa85f3184e 0x198c429863d0596 0xe542334eff8d66) (w 0x3c0e40288aa9e03 0x215a529c6b114a5 0x3c165aa884d01d6 0x3c1e48180e710c5)) (q (w 0x21c2780c1191e01 0xa647814a87950e 0x65c41a4f03921e 0xa4c10c483590e2) (w 0x3c2e0e587e29e13 0x281e3598b07140d 0x8da786c10b0255 0x1162787c28b051e))) (q (q (w 0x1ca40e14f1182b6 0x3c3c2f7860e9e27 0x1a3c1f7832115e6 0x3c5633185cd0d1a) (w 0x1a4278bc24d0d29 0x3ec3eb4f1995e6 0xb3a78dc84d01e6 0x6ec1584f1d84b6)) (q (w 0x347c50341bb861a 0x3c8626284549e3f 0x3c7a791c23906c9 0x6c7784f1f89a2) (w 0x3c9613181e89de3 0x2712793cd8d1952 0x8da794c8130e1e 0x99c0f44f2b8cce))))))) (q (q (q (q (q (q (w 0x39fe1bf8e7e9e5b 0x3cbe06c80e50da9 0x3cc622c837d05d5 0x4e2799cf2f08b1) (w 0x4e606b80eb150e 0x2a1e35f84310a95 0x309a79accef06b9 0x171c4ba4f37961e)) (q (w 0x9040e14f398a72 0x2c14796869e9e77 0x3cf64f28e8c9e5b 0x21aa6a8cd510b19) (w 0x21ba79fc88701c2 0x21c27a0c88b01c2 0x21827a1c84f01c2 0x2ffa7a2c87f01c2))) (q (q (w 0x12dc6c54f478216 0xda6c5c43f1c8a 0x1af40d14f498516 0x3d2e0e38bce8347) (w 0x200a7a6c5eb0b11 0x2efc4e24f4f8992 0x149a7a8c43f08b2 0xece0878e0f0766)) (q (w 0x229a7a9c28b0435 0x7ac10c4a099412 0xe042db4f558516 0x3d662ca89769eaf) (w 0x2d4470f4f5b94f6 0x2142ca89770bd6 0x2bcc190828b1eb6 0x2d464a188d508be)))) (q (q (q (w 0xa2c7adc5f10c1d 0x24b27aecaf30d16 0x38d44d04f5f810a 0x298c4434e3589d2) (w 0x2d427b0c4a9096e 0x28045a94b518d7e 0x2c4c1754a01887e 0x1d5c3ad8a210e1a)) (q (w 0x3d966d688a69ec7 0x28227b3c117114d 0x28267b384b5087e 0x31227b4c6bf0a71) (w 0x175411b4c498652 0x317c5e782369ed7 0x86c1358af3149a 0xe4c5ca4f6d842e))) (q (q (w 0x31e25a80c69edf 0x3dc604580850f89 0x15b27b9c7591341 0x2e8c1634f759c46) (w 0x12246ec4f7781ee 0x1a6c2ee85889ef3 0x39145118b529ef7 0x362c4ad4a23896e)) (q (w 0x1a1c2b64f7d9106 0x3db2343c2c718c2 0x2202544c1cb1512 0xf1a601c9591806) (w 0x3cbc1e34f339e66 0x201e30d88069edb 0xb427bfc0551c29 0x43c6934f818eae))))) (q (q (q (q (w 0x4a609487b49a4f 0x312a7c1c0e11ea1 0x21ec625c3670652 0x22027c2c0d701c2) (w 0x312e06b80e11896 0x15bc2b680411c45 0x188c31382c31c47 0xa7c6eb8d309f0f)) (q (w 0x1abc5424d318cbe 0x71411b4dd78c6e 0x3e2616082c70546 0x1d6c6554f8b9746) (w 0x22727c6c6d51a4e 0x383a7c7c33f13de 0x43c71a4f91871a 0x1324267801e9f27))) (q (q (w 0x3e5e60788929f2b 0x2ad27ccc2670d35 0x2d9c6938f8d00aa 0xe0c22983c70b6e) (w 0x4b22dbc10f0702 0x27bc4534ab59dae 0xa422c4d27867e 0x2f240974f8d825a)) (q (w 0x3e6e19e88929793 0x3d727cec1cd0711 0x3e1c5424f5d8862 0xc9c5a84f9f8396) (w 0x1eb45108c4d064f 0x10fc45384fd1342 0x22c042837696a3 0x72c44a8a89176a)))) (q (q (q (w 0x137c7368976989b 0x12a43918a011f43 0xc9c4538d35067a 0x8c44438c4d12da) (w 0x18f416543278cc6 0x133c7a742cb8be6 0x3e8e26f8e6c9e9f 0x26c45008fa11341)) (q (w 0x280621f8b530f3e 0x16da26bc49909ad 0xb6c7cf45b789e6 0x8dc07f8f4c9f3f) (w 0x3e9631486671f43 0x3e9e26384cd1dd1 0x2ce27d4c1bd14e9 0x13e41c789e115b6))) (q (q (w 0x3cd61a18f3495b7 0x22a27d5c06d0259 0x118a4f7c33f13de 0x17742c54fad871a) (w 0xcfc08789b89f5f 0x1dcc3a98ef69f63 0x1c3453f82ea9f67 0xbae3a587511362)) (q (w 0xb7c73a4fb5935a 0x3ede383812c9ceb 0x27f47dccf471131 0x39c0878fb49f77) (w 0x3ef6311856e9f6b 0x268416984091efd 0x22a27bfc43f08ce 0x7d25f7cbef139a)))))) (q (q (q (q (q (w 0x7741694fbf84d6 0x3f0e725884e9f83 0x13ac678c33d19e1 0x3f1e5bb8db69f8b) (w 0x3f2625f84af14a1 0x2aba762cec50b85 0x14724f3cc7113ce 0x10c4747473f8e7e)) (q (w 0x3f3618189ac9f97 0x3a2a1f1c3e306bd 0xdf41754fcf85be 0x39c21f89ad0552) (w 0x39f27e8c10f0532 0x1a409c4fd394d6 0x27b458a88048273 0x2c561be8f5093db))) (q (q (w 0xcf44dc4fd581ce 0x122c066886e9faf 0x2fbe5f789629fb3 0x35427edc7331ce5) (w 0x3f3c4314fdd8c72 0xe347d74fdf92b2 0x3f86693898a9f5f 0x1d5a7f1cfc5114d)) (q (w 0x33ac4024fd39fa6 0x115a675c11709d6 0x288473e84591eae 0xc41c24f5794d6) (w 0xad422c845708ce 0x29ac5108b131cfa 0x10fc16887570eb6 0xe0c7d443858532)))) (q (q (q (w 0x3a1e74389a09f53 0x2bac34f857f1e59 0x2c8c39889b113ca 0x1e7c0de8b770d92) (w 0x10fc22c8a750f52 0x38d40888119067e 0xcfc7ab8f8094eb 0xa6421f84f909e6)) (q (w 0x1f041998bec9e5b 0xc0c5bb89b105a2 0x116415487a90f3e 0x6642a489fd06fa) (w 0xa6421f816309a2 0x131c266880297db 0x79c1cd8b4c9eaf 0x2fb65f688869f03))) (q (q (w 0xe12741c3351d05 0xe127f2c4f3067e 0x281a1c2c4f5067a 0x18a45da4a0789a2) (w 0xe9a7f4cf691fcf 0xe9e1918b071e1e 0xe9c37e8f0f0161 0x13f44e640b18b8e)) (q (w 0x10c421a8bda874f 0x3fa440a8f390cca 0x39c72c48159ed2 0x39f45db89a697b7) (w 0x3f5c45349a78532 0xc344d64feb821e 0xcd419d8a6b0e86 0x26e45e98707164a))))) (q (q (q (q (w 0x3f927f6c12b09ce 0x12244ad4f2d9e5a 0x3f9616f8df10ca6 0x22627f7c4890a99) (w 0x213a7f8c29919d6 0x29d27f9c29919d6 0x37c253ac4e906fa 0xb7c7bc4ff585be)) (q (w 0x281a7fbc96510de 0x281e77e8f0510a6 0xb7c6f08df112b5 0x213c26f8cf09ff3) (w 0x3bf45038d1f1ff7 0x131c6134a078556 0x198c5b28eff1a3e 0xc0c5c54d1f90a6))) (q (q (w 0x347c2948691109e 0x21943258a0710c2 0x395c7fb86631ff2 0x3bfe4fe864a940f) (w 0x3fd64378ff512f5 0x22aa7fbca590565 0x3fb27fcc10f1fae 0x2f6c0738005087e)) (q (w 0x6ac5da4fed821e 0x1a443a98fcc9ffb 0x30bc23284a90f6a 0x26e27e6c0e7087e) (w 0x3f3426f86a70666 0xe227e6c6630c6e 0x1f8c5808fdd001e 0x181c16981b303ba)))) (q (q (q (w 0x3e0608c8f809fff 0x4e27fbcff71871 0xe545a641398202 0x17dc4344b4d83c2) (w 0x103c2a55001846e 0x106c5b25003882a 0x362220dc6630d4a 0x4a44d04417882e)) (q (w 0xe340ee8c2a8253 0x401e2638ef0a00b 0x3a1a73fc3691cfd 0x230a804c4fd069e) (w 0x1d4c15b500b8bba 0x403e3328690a01b 0x117c7b182eb1ffd 0x3ffe14c80e70aae))) (q (q (w 0x221a804c1172011 0xa648045011896e 0x15ac6a0856ea027 0x4056031858c9a83) (w 0x115c39f815b0f05 0x2ed4464473f887e 0x6ac0d888af0b42 0x405e2fa85888f07)) (q (w 0x117c4558dc91bcd 0x5c404a8092a033 0x12a43148ac28127 0x2562e38a4b18ae) (w 0x1f9a561d013114d 0x406e00f80150036 0x43c3228c511341 0x181c79d89ac98a3)))))))) (q (q (q (q (q (q (q (w 0x407606889069e77 0x144b48fb51205 0x407e5db82b69f6b 0x405a810c2930c25) (w 0x3fe31e823701fe 0x405e2f385e919ad 0xb82811c5cf046d 0x3fc44fe5025824a)) (q (w 0x23f46f889b5204a 0x13445350259286 0x409435d8942a04f 0x40a6135860aa04b) (w 0xb82815cd671275 0x409481549f993f2 0x256c0d18882a04b 0x19344fc864aa05b))) (q (q (w 0x40be2f8860893f3 0x24ea139c2732051 0x13445050298b2e 0x1b8651e86e0a063) (w 0x27a62ab89e91bfd 0x315a51ec24d0ad9 0x171c3108623165e 0x3fc44fc4b2f8d76)) (q (w 0x23f481286bb165e 0x2bd4123856c93f3 0x4096813898a9fe3 0x250a7d7c1dd1f5d) (w 0x33ac44849f993f2 0x27e44724ceb8532 0x168c7e2889e93f3 0x8ae1c9822aa04f)))) (q (q (q (w 0x409e4fc902716e1 0x2272819c4d1147d 0x168c4fc5035a026 0x1aec31b8d36a06f) (w 0x25c4809889e9a6f 0x409c81b89591a6e 0x26d424482e09a6f 0x34dc5b850279852)) (q (w 0x1d844284b7193f2 0x315c314856b0ada 0x228269bc5c70d76 0x227281bc59d1f8a) (w 0x256c1c9829913da 0x27a481b82e10912 0x193432585c71666 0x241281bc6bb165e))) (q (q (w 0x27a481b90398b3a 0x27e45b885c71666 0xe4c4f6889093d3 0x23a48138b7191da) (w 0x237c35d829919d6 0x242a4f4c9f913d2 0x27a4675c9611fc6 0x1d4c75282b69fc7)) (q (w 0x3ac18784570f52 0x18a425484d1110e 0x171c21f8c571496 0x3a9635f85a312da) (w 0xcac29c862915e9 0x168c4b685c709a2 0x23cc7f18ea50d7e 0x409e4fc89e91216))))) (q (q (q (q (w 0x37dc81bc59d12ed 0x10fc34186a10366 0x1afc2d1896d0b8e 0x28f419646839d4a) (w 0x1a0c29c86290cce 0x1afc2d1896d0b8e 0x242c44380eb1d4a 0x27a44798fe3204e)) (q (w 0x13ac448468393f2 0x27a63698ef88d43 0x22624fcc6671ed5 0x1a3251ec10f1fae) (w 0x213a752c5d309a6 0x392c4494f6b809a 0x12240cc854e9fc7 0x1a444fc8694a04f))) (q (q (w 0xbc419649f9960e 0x35061c48d40865b 0x2f3e2ea8f17179d 0x27e278bc2991cf9) (w 0x6d415849f989a2 0x2f1e07a8bc6a077 0x113a370c6e11679 0xaca069c0d30946)) (q (w 0x4645a644a3945e 0x34fe2888d3e969b 0x2662729c63b1ca5 0x1afc45649998d66) (w 0x3ff60d88ffc915b 0x380a1b6c36d15d9 0xda41564aed888a 0x36063208d80855b)))) (q (q (q (w 0x38526bcc6711af1 0x1ac478a4e0386d6 0x3c560d78f8a9c2b 0x3e22626c2d91899) (w 0x13046124d7d9afa 0x1de61b48778984b 0x1dfa493c9271219 0xdac4bf477f86d6)) (q (w 0x25fe3218efe86d7 0x3c9a77fc1091fad 0xd246984007800e 0x347e31e8d1e9a63) (w 0x3bba793c6bf1eb9 0xdb46b14eef85b2 0x3d7671d8f7e9ac7 0x295a053c287014d))) (q (q (w 0xc6c5f44f7f8652 0x347e3598d1e97d3 0x251a777cc4d1ddd 0x12a45e94f899502) (w 0x3f5e2458ad69f17 0x3f5a81ec10f17a5 0x198c22f83290346 0x137c72d503f85ba)) (q (w 0x40fc43d885d1cda 0x1abc3318bd505ba 0x378616e8de09cb7 0x309a72dce5b128d) (w 0x1e466e4f8b9f16 0x259420288aa99bb 0x337443782dd1ef2 0x1e7c5bb870f1362)))))) (q (q (q (q (q (w 0x10fc47184590f52 0x34da7bcce5b0c72 0xe34615858719f6 0x337438289b11c1e) (w 0x2f5281fc5570c72 0x40fc437904185ba 0x3de672d843f1ef2 0x4a281fc45f1535)) (q (w 0x198c03c810f1f46 0x3e8c2d188629f47 0x3de469990410d5e 0x302c42a4f799cb6) (w 0x39b416e833309be 0x1abc331888d0eea 0x3e8e21f8e990f3e 0x2bcc51f8a13200d))) (q (q (w 0xb742f985f50916 0x155c4da8a811b9a 0x22bc3578fa311d6 0x117c72d8f7911ee) (w 0x16744a34e5b8d06 0x3e8e4bd88f71ef3 0x401e19480f71489 0x3362821ce4b1155)) (q (w 0x3e2a66cc75d0c46 0x137c6f28b6504ee 0x18dc21f88cd1cb2 0x3e2e08786af0cc6) (w 0x1c145b289b31621 0x43c72c812b09be 0x18dc35781e31623 0x10144274f8b9f16)))) (q (q (q (w 0x1ea43cf8b771362 0x12dc531884ca08b 0x411422b50478952 0x198c3579047087e) (w 0x21844fe8d98a08b 0x3e8c4728f8b208a 0x2262822c6831cb6 0x78c3d48b771912)) (q (w 0x12dc531887aa093 0x412422b504b8952 0x2394825893d087e 0x411416e87b313f6) (w 0x396c7d186af0cc6 0xb7454050458d06 0x2562826c8652093 0x4132827c8631bc2))) (q (q (w 0x3e2e7d18f8b0b3a 0xe4c5ca904910a9 0x3e8c8228f8b11da 0x21ea72dc6831cb6) (w 0x171c7274f8b9b16 0x396c60788989c9f 0x411660788909f47 0x171c69b82bb1bed)) (q (w 0x41365108e98a093 0xdac4b48c2b12e5 0x383c0ee8459071a 0x26c474c82d51952) (w 0x1c142798a211366 0x33743c681290e0e 0x10fc03c833f021e 0x1e3621f8c028253))))) (q (q (q (q (w 0x218411589b510c9 0x1d72601c45f0916 0x414e16e9051a00e 0x3df41c985950f19) (w 0xb7466c8bd520a6 0x414e09486bb1806 0x1e842d1904910c5 0x218a3d0c63917aa)) (q (w 0x3642824c8650b2a 0x1af4824905585ba 0x415e09490530f42 0xb7482cc59d10c9) (w 0x4a43d0905719b2 0x303c4274129a0a6 0x3e8c09490448f43 0x1cea094c6831cb6))) (q (q (w 0x158c3f28607120e 0x3d441c080050b52 0x1384273857503ee 0x4ac3838a6b1cb2) (w 0x3f344814e5b821e 0x3fb27a8c10f12e2 0x3d427d1c2990ffe 0x227272dc1291cb6)) (q (w 0x3f364808f519dfe 0x2c447fccff9121d 0x155c1c6858d03ba 0x18e47e68e5b172a) (w 0x243c7f689649cb7 0x396c7f6c6af130a 0x215c7f988609cb7 0x4a416f8e5b1fe7)))) (q (q (q (w 0x3e8e21f8fa29cb7 0x241431b857d1621 0x2e543828fa3121e 0x3fb47e6810f0256) (w 0xb7c72d8ff31623 0x3bfc44c4b958252 0x25fa7e6c8fd1cb7 0x1af47e6886f0c6e)) (q (w 0x4a416f8b950a36 0x199c811497f9f12 0x2e5658386910d2a 0x2ddc2d985b10f2d) (w 0xa645ed8e851e5a 0x38d4002833f087e 0xe9e1d38893021e 0x25fc14c90091131))) (q (q (w 0x375c4a3497f91fa 0x16da5edc12912fe 0x2d9c72c8bd30812 0x18841b3887b1f06) (w 0x1af45428f9f1276 0x43c71a893f1272 0xcfc002843f0ce2 0xb6c8288f8a8b6f)) (q (w 0x1af449c4bd390ba 0x16dc5e989fd0ca6 0x4a44bf82db17b6 0x3e8c357890e8b6f) (w 0x122c5888705136a 0x49422f851b0256 0x3f544ac497f821e 0x155451f4bd39202))))))) (q (q (q (q (q (q (w 0x240c7da89a70606 0x2c425e9cbd312e2 0x43c480895d1ffe 0x40b2588c97f000a) (w 0x3ffc17583031fee 0x43c14c8fd1134e 0x19c44938b15000a 0x1af47fc86630c6e)) (q (w 0x2c544bf8bd31622 0x241c77f88a285d7 0x146c50342eb85d6 0x1abc32585950916) (w 0x117c43788570c6e 0x1aec2ca8ff4924f 0xbac49382df1502 0x213a493c1290b6e))) (q (q (w 0x146c503839313da 0x215c35782991fb2 0x25fe22f82df10de 0x25fc5408cd912e1) (w 0x249c09485b705d6 0x249e03a813085d7 0x184a4d3c6bd0915 0x10e48104a078516)) (q (w 0xe9e33883a69623 0x1442b8a7510c1 0x2f6e5ea890497a7 0x2f6c53a86bb1fc9) (w 0x2f4c16f80050b2a 0x213a53ac1f7074e 0xb7c42b8bd3a026 0x3cb609482eb074e)))) (q (q (q (w 0x259a7c5c48b14bd 0x3eca7d1cbd519b2 0x3e045b4811114b2 0x2bac14c8e870f6a) (w 0x3f7c481862109d2 0x10fc35d8cd90eba 0xe4c19f800503ee 0x3cb41d38a751f46)) (q (w 0x296609485b705d6 0x213412c84d11729 0x3ea40888e7d1c7e 0x318c5918f010532) (w 0x1d4c4d8885710a6 0x1ea43cf8fe516ee 0x7dc21f8e990b2a 0x1af428d83a7000a))) (q (q (w 0x3ce425489dc94eb 0xaa43a8837914fe 0xa6469b83030566 0xaa621f885710c6) (w 0xaa25b4c2df1b21 0x296435e8b6914ea 0x4a42db82eb074e 0x165472b875c8553)) (q (w 0x194409b89a685d7 0x72c7cf8f870d0e 0x25c209bc2db1512 0x2f547be42eb85d6) (w 0x33d42b381b31892 0x1cec3fa85e5043a 0xec430a851d0966 0x344451d869f071e))))) (q (q (q (q (w 0x19c42748afb1526 0x1e943ee89e506fa 0xcfc2ca8a210f92 0x3a643cf89b11c76) (w 0x2f544ad43a7887e 0xbac2ca8f8b074e 0x375c16d845f026e 0xb6c5ea8966874f)) (q (w 0xe4c828878c8c2b 0xbac1d38f8b0c2a 0x375c16d845f026e 0x165458a8864874f) (w 0x218c7b789668c2b 0x1af45b48df10c2a 0xaa416d8137074e 0x4a622f81290b6e))) (q (q (w 0x4a4485886b1fd6 0xe9e31486928553 0x198435880b11ab9 0x404c4c545b791aa) (w 0x1856094890b114e 0x1a1e4538fc512c1 0xe123c6c12919d5 0x33c418784df17da)) (q (w 0x146c3598b8b022e 0x49445386150f1a 0x25f4338890b0552 0x1a4a154c1291256) (w 0xe16254837912ea 0x24b230ac1291fc1 0x266c52b8d7d1eaa 0x17ac579478d8652)))) (q (q (q (w 0xe2421a87610c12 0x155c6fb856b03a6 0x2d423fac5c70d7e 0x31344b6837d1ece) (w 0x3d8461749758d7e 0x185408b86b10cc6 0xd6a4d3c1290552 0xb54443816903fe)) (q (w 0x2ddc3938231185e 0x269c3da89610ee6 0xcf4331843f08ca 0xaa430a88a7022e) (w 0x12a474e41698252 0x1d5c3308a531442 0x78c2cb8c8912da 0x5a426f8e6d12ee))) (q (q (w 0x18543588663114e 0x4a44a141698252 0x2584508832683ff 0x1ac44e689a710d6) (w 0x23cc0ff88a71ece 0x4a4154861502d2 0x25b474a866082d3 0x137c73689770b2a)) (q (w 0x1ac40ff8f6702d2 0x4a630a86630252 0x28020b4cccd146d 0x6dc15a41ff9ec2) (w 0x18561178b4e8553 0x642370c6e106bd 0x3bc71a419184fa 0x39400280ee934f)))))) (q (q (w 0x269c44549cd81c2 0x269e07080e5000a 0x2f222f8c5f1046d 0x3e3c4b2407380e6) (w 0x25c42ca897a94a7 0x273471a894714b3 0xca435d8d37136a 0x300a4d3c2ab134e)) (w 0x217442a886f0d76 0x294c22f848b134e 0x4d3c1290d06 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,11438305440071300743187),(4,1153058408234295449),(5,1711436585126035509),(6,51509329287318229499362734643490111492),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,810728206269186100),(25,129659803073003585993244677),(26,9076798003793396162695),(27,828759099802173573),(29,175930383761456),(31,9076798003793396162710),(38,572010483016966175),(39,8412530502476195242009),(43,128450951049373550557331463),(50,9076798002144061571207),(53,1400633229484130312),(57,2287612460463764455441),(59,83572547723273),(63,178283314408939000453610389508),(67,229254349078596),(73,386578382959305066761281567924922548912145),(74,12544939030730692329554),(76,62870636594536924620849285),(79,544759511306622050728527675525),(83,549949479865505619896733497051603668221958),(88,77380587539275689678356637),(89,69827377963102),(90,1176501089039917271056484411686916),(94,3539065),(99,572025878663061577),(102,140754603155672),(104,1878068121400131637),(105,14363025563),(116,262463237744553761983627837444),(119,26296571781038489540403204),(127,77077544414110445611589794),(144,14314894102872073764880),(145,14362534021),(147,1148557009912430780),(148,139096274690068),(155,9335174023512692531369),(156,455608179411633770155512864777),(162,238052790648870),(165,1148548762367180966),(166,10404368998033204142103),(170,66526292525078),(173,1842008535035191302),(174,1400689310483333182),(175,8449626707038980866180),(176,37887460549781589250162963966414004372),(178,11363649242107861958661),(179,17614096561584327188257083268694155310),(180,9445881522749269713084),(181,1139536614907412668),(182,85837127758382136922685460),(186,129757741613093),(188,8191327264457945718919),(189,7563957791726800871560),(190,4685968444013859700798),(200,6789163017631221293095),(209,9335178538108174434461),(210,1945624866401779772),(211,544968543817842724),(212,9445746396616225054880),(215,101167217795220),(221,1387164214124494893),(223,10773132750418941878276),(224,10773348927599370633253),(225,10773348923201055662084),(231,186925366124611),(234,810742502202318980),(235,75264709141078651300274302),(236,1026915284316102788),(237,1026919682631049348),(244,10847144907794660253702),(248,1031448573173334148),(249,139646433271849),(250,126455515504774),(252,96725502829752199701405733),(253,20871348255),(254,1144052852139499615),(255,2854842515468085702521149785747128675459473430),(261,117661570228358),(263,6936791021115222950025),(264,1134986279256858705),(274,34088887402518),(277,4685936918815998287913),(278,9408979023552627589310),(280,1139548159779184797),(282,2251609936497483573855380341899308),(283,102266259734690),(293,140753461969069),(295,1153060607526084765),(297,9408852908469007302810),(306,66498484090639526938230929),(313,140753327480999),(330,6896247072505958594025084380438549),(334,51177427936563469212387987540404125700),(340,11363433067675876753413),(342,30225949719762040749342724),(357,9408979015306290381007),(363,95668787273862),(370,136351858229289),(373,76776124719551913516843081),(375,126941712344346214680379418),(381,3449113),(382,1130525566757953671),(383,175926021529617),(403,23386869886714225301566338010747303225302979256342),(406,860291444757594268),(408,76170776073269245562290324),(419,17614218290707897049534109230584676396),(421,1720444882952609823),(425,9445881522749001416890),(426,2080959),(427,9445881514501254799550),(428,9150157086440144248924),(432,238048428654640),(435,9335178538108174377117),(437,32039855025574245369946130),(438,3911083585281550499844),(439,216060880781411),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(450,9335115476715791163461),(452,13691822212),(453,15302434948),(462,12027736546106405347334),(464,67628085788694),(467,1139540463332327612),(468,126457663250566),(469,126458200121478),(471,208915598762037),(473,7140255016100645645090805313511449),(479,77380587633858428141805723),(481,1153061706299728048),(482,1396185709312122905),(483,15053020595190753755202),(485,923326993851793540),(487,633894820027031418338370387996),(488,932334193106534532),(490,9335065910730000933012),(491,986377388634980484),(492,119860593524899),(495,193520556818509),(497,279256163923689480),(498,262474119626695511910847709250),(501,126034501605920164077404172),(514,1540401503373287455),(515,193522435891294),(517,115465033918169381509677135),(523,74357756490422700509298822),(525,9445881522749001294014),(550,9224371956933029240979),(551,119861130453138),(552,1531277205123080212),(565,66522131382292),(570,562984041838952470),(572,999917878962077846),(575,1387154318519672857),(586,98966247292949),(587,9408852909568585629841),(592,968373436022988947),(593,2287666510258040602644),(595,1139536614907093149),(610,14610384314611744227394),(619,1008928926910218396),(620,138553499295900),(622,1585320401457192977),(641,2555846082366163931527589801771038),(642,2555846082063747991168796903096350),(652,1139547611433017560),(662,140754200232151),(663,1139548160517742812),(666,1148557008569802909),(668,1153060609606852828),(673,21475229727),(682,9335079443514820132892),(684,15436906723),(692,1585320401323089951),(705,16912449599),(706,187468410421256),(709,130857387475110),(711,17114800312),(725,1585335794821341201),(730,14647012061239258005510),(731,77078356169952519932584056),(732,63475284052849770200481939),(733,1531393204606640157),(737,1639370194458083372),(738,77380661308244735987212496),(744,9445804942310728138925),(747,1135032458745028649),(748,609136020754362200886062203014),(749,1135037413527748780),(754,1648378493358686254),(760,1076474122878681250),(765,9445877009802451091630),(771,169328347742233),(778,76473265944722820111286429),(783,1927607717301207090),(813,208915598770235),(814,123315119627687931564097602),(816,140204712960220),(823,1144052860663316666),(833,1139509673046507607),(835,1117015860943970357),(848,756658070088245288),(852,1153061708313116862),(853,14093884498192089202719),(854,1842030525804879918),(866,1751936540138848260),(867,1396185706023608345),(868,1769950938648330244),(869,1031448573240713380),(870,3210012718392718598152),(871,279249566853939220),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,109413085282471),(876,1878069772278399068),(877,117656267702335),(878,1769972931565568044),(879,98964569841716),(880,4685896367176086364180),(881,153934379556871),(882,126035017979635242799349786),(883,51177306242105847302383458256748167174),(885,1031436478075805861),(886,3318029),(887,8120664112),(888,633901773749043862782241898658),(889,3350799),(890,3481873),(891,65289927187903518518485139),(892,2990417),(893,1445708811263516697),(894,1153060608197230779),(896,3252503),(897,1950287893335810077),(900,1441250845328310320),(902,3514649),(903,3547417),(904,3186971),(906,3318043),(907,3350811),(908,3416349),(909,1148557009912316094),(910,3514653),(911,3547421),(912,3383583),(913,250092300902470025000429789206),(914,139104932790487),(915,3547423),(917,3252517),(919,3186983),(921,3252519),(924,139103590449316),(925,14499618272979467206722),(926,153941627314198),(927,3925396717713596383555582153961600398534287366),(928,1819512527466643500),(929,1842030525603495980),(932,170428396429350),(934,1878038431565905940),(935,68723033915421),(937,3547445),(938,125909249663140),(940,138546787311639),(942,139104933036216),(943,14942340130748496445506),(944,1153060606586691772),(945,170426852696089),(946,307041168527758110209454997532),(948,80273342496875),(953,3547457),(954,140204712976574),(955,1860038328989302806),(956,262473514794756239832910438404),(957,1783483730783207455),(958,32946918275626545650696196),(959,262474119257666047147497807878),(960,3318087),(961,139099496538233),(963,85766739009557),(964,9445804952206936891567),(965,3514697),(966,5132063703600624350697288056766584),(967,14832672933),(968,14610298737421724516418),(969,3252585),(970,1878068121400131634),(971,1945622115810689074),(972,3318097),(973,262470492148165809933201719312),(974,3318111),(976,83571407249432),(977,414378996151795732),(979,68724980097053),(981,572017632124321840),(983,228702579818544),(985,1148557009912266936),(987,756685010740740136),(988,1026900988382969956),(989,1711436585126035507),(990,8117378109642684268596),(991,8302007728900203028615),(992,12618036865013211799574),(993,729663412976517192),(994,1134987379439861884),(998,1932097572630503441),(999,1143994578694602878),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1004,1008886589873487968),(1005,3416421),(1006,3481957),(1007,3383655),(1008,3449191),(1009,127008962543780),(1011,80273342496840),(1018,9335092958720138059938),(1019,138548934582325),(1022,15301812265),(1023,227056332455986),(1024,68915560935102388437680265),(1025,1117012568181407864),(1026,170430141186079),(1027,238050911698966),(1030,3121529),(1031,572025878461734937),(1034,633901773121827542677144805532),(1035,1153052361860325581),(1036,1148541615004549255),(1038,1711436586065690677),(1039,1144037465621381325),(1043,9445881522749001547966),(1044,8120680508),(1050,725163654659670032),(1053,8302025743848535490655),(1061,563000534983155732),(1064,13691822245),(1068,1157556511243518116),(1069,69827109027871),(1076,981897982155882520),(1084,1139548160517439581),(1094,140204444541112),(1098,1031423831812808851),(1099,80273342496798),(1106,68727597654076),(1110,139103322087600),(1112,9445746397715736240273),(1114,11879260222),(1115,1139534415481462938),(1116,572023676686557213),(1117,1148541614803321039),(1119,1148554809681100897),(1121,1121527164602957921),(1123,175930383761439),(1125,169880721178644),(1127,1035926876180766772),(1128,1153061708178972848),(1129,9224493560170953719986),(1131,1139547610292125880),(1133,8301958157414907936913),(1137,139653278580805),(1144,1711436586065633325),(1149,170430141210655),(1156,945862663279975253389777682526),(1161,139653278580857),(1163,8120999966),(1165,15301812254),(1167,98966516506685),(1169,9445746397716005191887),(1170,186923151450180),(1171,1261048029516038161),(1172,269899643983874462139260510214),(1174,1116972980930379896),(1176,589887),(1178,125356406153268),(1184,1010191111911895880212456988738),(1192,1387164214124453908),(1199,45943830283361617287807000),(1205,115460939060763134205345854),(1210,344406965955856834883207012248566551470153),(1215,5132066179782897482856301205200920),(1217,1387137825308483604),(1219,1720444882952626235),(1223,21475328031),(1224,12618036868861838114889),(1225,12618036870511105556559),(1226,2892057),(1227,414368550791331860),(1228,1148557009711014095),(1229,6936804533563372576901),(1230,1720444885033271358),(1231,1720444885033213983),(1232,188022797295638),(1233,229256563826765),(1234,1720444882952806462),(1235,628950013702551252337121230935),(1236,1148556458747240655),(1237,1387141674136125465),(1238,169328817643545),(1239,9408812373322977894598),(1240,3383639),(1241,3383607),(1242,140754200355032),(1243,279252315633008660),(1244,34088417435670),(1245,16711950551),(1246,3416445),(1247,4612235510914550038588),(1248,7564052382712138514580),(1249,14361501719),(1250,153937466564628),(1251,1153061708313116883),(1252,1396185707030241305),(1253,66498963579883003948712076),(1255,227057674731542),(1256,37783433354955438108065865),(1257,9150274186628532469809),(1258,140203236565190),(1259,170428463489046),(1260,1396163717401845791),(1261,1148557009912430812),(1262,186923151450132),(1263,9408839395470833500310),(1264,210015244755038),(1265,2810165),(1266,3383679),(1267,4686035998008136097852),(1268,262463237855265752722788368388),(1269,69823657410009289765077124),(1270,47833453838367),(1271,138546988941399),(1272,69520282076803788751044742),(1273,71334740735372763992096820),(1274,1067452076055625780),(1275,9187514495383337353363),(1276,77380587539285585618550941),(1277,977365239832772680),(1278,977347096280104984),(1279,3137657),(1280,42540468498611216580059668772473610262),(1281,3121473),(1282,12950091770787864870978),(1283,1153051260939002025),(1284,1116961435118477399),(1285,1589840495839526974),(1286,210562987049040),(1287,188571747647508),(1288,833265447134494760),(1289,1148557009912176828),(1290,140204713124056),(1291,3121461),(1292,51509735027119074365772026651791638532),(1293,977365238222078024),(1294,1148555359436914878),(1295,279252316505538580),(1296,3416405),(1297,38387121451964363740618781),(1298,139103590695108),(1299,1544788004811014224),(1300,3514721),(1301,436900847075967036),(1302,562984041838952484),(1303,169878707732528),(1304,3449173),(1305,77682671420237203461447816),(1306,833250051756556328),(1307,1153061709319864508),(1308,1697926884815781926),(1309,210015244730462),(1310,47833588080665),(1311,1148557008301686972),(1312,1026943868463800416),(1313,2629943),(1314,1112492474403037332),(1315,169328347742228),(1316,136905774579798),(1317,1153060608197492924),(1318,8449455565305607004329),(1319,2891897),(1320,262470492037476332793191841836),(1321,139653009899607),(1322,1531292599292977172),(1323,846777897163399315),(1324,1144040764491153481),(1325,2531449),(1326,66524010545172),(1327,139104932790456),(1328,633901773380108981306104496285),(1329,9445872513898734067869),(1330,21476401329),(1331,23689936944),(1332,105015844151461),(1333,3416373),(1334,1153060607593390268),(1335,1153060606586618013),(1336,2793781),(1337,3025572302003441532948),(1339,977365239832690760),(1340,436899746759082004),(1341,1040432680737775752),(1342,25703202864),(1343,3514709),(1344,140204713124024),(1345,1134990675491397656),(1346,1153058410314768553),(1347,9335065933273747808416),(1349,3449209),(1350,2629753),(1351,279252317310787604),(1352,66526292508692),(1353,1720444883154198590),(1354,1153060608801546448),(1355,9187491980684071469264),(1356,77380587521269540660576461),(1357,9445854497301470036120),(1358,186921540542484),(1359,8523224521153614774407),(1360,14906410433264178659372),(1361,4685909891720205819926),(1362,279252316371206164),(1363,391847256468660249),(1364,563017031751532604),(1365,7674606730971398152334),(1366,1148548762367180998),(1367,1720444885033295959),(1368,101716705206406),(1369,4686035995257209241638),(1370,846844688952788749982342742023),(1371,1878069772278186061),(1372,170432825540646),(1373,1441185969176182829),(1374,32988905914399),(1375,69823015305254),(1376,25568985148),(1377,1116962534630023221),(1378,1711554783766782029),(1379,9076816018191838306482),(1380,1387154318989631508),(1381,1157562003633438744),(1382,1261048029516054545),(1383,10201063448),(1384,274854729019115366590001463342),(1385,1585320401322975249),(1386,175930249445405),(1387,17114800344),(1388,3449175),(1389,572025877991907401),(1390,1724930340168548422),(1391,175930383663135),(1392,9445804936812230418599),(1393,2535563670948496279326199804018734),(1394,9445881522749001547998),(1395,3449143),(1396,3137847),(1397,1540300898059345990),(1398,1540281106178498585),(1399,140203236311206),(1400,1135026966690889852),(1401,1139514621721690274),(1402,8707894651362471149736),(1403,169328817643556),(1404,29058646064),(1405,12618144956902162448454),(1406,186923151294515),(1407,21475876912),(1408,1139536614974398628),(1409,71335072983966311997833381),(1410,170428463489062),(1411,1139514621251829917),(1412,13825794191),(1413,4686022487209388245054),(1414,572024229395562527),(1415,1108012515215138985),(1416,1153051262079803537),(1417,3514711),(1419,4685909894469455069254),(1420,126459139006505),(1421,756674562896945192),(1422,1265559329550417942),(1423,3579091739247999860806),(1424,1711437685778645084),(1425,170432825565222),(1426,15053020599040051101762),(1427,9335160511064878760114),(1428,1531277205123276829),(1429,169333179719705),(1430,828761849185280148),(1431,9335174033409303806120),(1432,235303877386265),(1433,9335174023513095176360),(1434,436893148883689492),(1435,1387177408264028180),(1436,188022797295686),(1437,572025879535558750),(1438,279256165802983444),(1439,123159866179671),(1440,9445868003702574022860),(1441,140754200305879),(1442,1265540635704983572),(1443,1148555905367113890),(1444,563017030878871612),(1445,69827377405990),(1446,3210102804130436554759),(1447,76473265944715673285705885),(1449,1531279404817858633),(1450,98966515687445),(1451,193528073035868),(1452,11363649245956354228265),(1453,69219341839931097863897180),(1454,14021056788618216439828),(1455,68725986730009),(1456,1787965337157812228),(1457,186926976696388),(1458,9445881522749001416894),(1459,47833453666329),(1460,1153058408905384089),(1461,68725651185689),(1462,125356405727284),(1463,1157564758922084448),(1464,8486258926477447151656),(1465,1026919682361860148),(1466,9445868003702573760684),(1467,3547447),(1468,8781690634858510205062),(1469,1261048030589820948),(1470,15033172031),(1471,1153061709118496958),(1472,12987660880249826844764),(1473,572025878663061574),(1474,810717758425391156),(1475,170427859386390),(1476,1540278906014556182),(1477,391846156487090196),(1478,15238541898582558539814),(1479,208924121587804),(1480,15301386245),(1481,1711498158918287452),(1482,9445872497402972487837),(1483,34088081997846),(1484,176473294159880),(1485,1783483730447679532),(1486,3726679202635618394132),(1487,14021056788619290443796),(1488,141303955308668),(1489,851279847053607069),(1490,193520556818461),(1491,1711436584052219964),(1492,14021056788618216505404),(1493,1878069770264805436),(1494,153940822007828),(1495,139653278924926),(1496,12819218605),(1497,175936893616188),(1498,139103590695076),(1499,2531609),(1500,169883069726758),(1501,1387137825643986969),(1502,69822545387545),(1503,2793753),(1504,1139547610896007344),(1505,98959536365591),(1506,1396239036230049830),(1507,66497856775238581711151237),(1509,756683907134595081),(1510,3579082725447514095624),(1511,9445872502354264948909),(1512,11437445230549153341465),(1513,684616968187584536),(1514,139104932913336),(1515,20892801507336),(1516,279244069295800328),(1517,9335173998771398557748),(1518,1531277205123473476),(1519,270242367599198216),(1520,69827377725500),(1521,1261037034399662085),(1522,68723637919782),(1523,117661570228391),(1524,229256563433501),(1525,860220517733777428),(1527,9298167887641704603668),(1528,188572754493520),(1529,1026906481846722588),(1530,14647975838707683155993),(1531,125358687567913),(1532,9371909852130196578344),(1533,139653278580777),(1534,1711436585126035485),(1535,4686035992509906411542),(1536,170427859386399),(1538,1134992876326625373),(1539,140753326710833),(1540,1878069770600349756),(1541,1860038328989499417),(1542,4612235508165300944916),(1543,8523538463),(1544,1108009767241474203),(1545,68723033817119),(1546,1135011022027194523),(1547,175925887311889),(1548,1400667318371532822),(1549,68725315641373),(1550,1121531561642467481),(1551,140753461944496),(1552,571978045477560328),(1553,8523404687681248616600),(1554,562982942192934932),(1555,77380587633858430155210914),(1556,136904701649080),(1557,1121523316177813670),(1558,74357239909522245437104278),(1560,79167588868105),(1561,314470321470415540720478142508),(1562,140204444491960),(1563,7969822193993922060423),(1564,3800443658183540654100),(1565,309517049676330112222436499502),(1566,12544812889799420968980),(1567,9445746394417134690464),(1568,77379554476576516559077533),(1569,1148538315999994054),(1570,136904701575352),(1571,136904298922168),(1573,5132066192780510318264430545281045),(1574,1139536611954204825),(1575,1108012517093335079),(1576,66526762426393),(1577,69827377684511),(1578,15436029993),(1579,1153060609606852796),(1580,126458199326803),(1581,1108012517093875847),(1582,9445881518900173889726),(1583,1022420481855627428),(1584,1022418282630906004),(1585,170432825565206),(1586,1135011021691650204),(1587,8449437547608159789189),(1588,14020088513049064284205),(1589,15385147558008279416877),(1590,8301827554674377588872),(1591,1139540462862303355),(1592,1711437685778513980),(1593,1108009767241400443),(1594,37886162312130456947923450029330858006),(1595,12544155305428878786569),(1596,1108016365720871110),(1597,1720444885033402430),(1598,8120680496),(1599,69827108929567),(1600,77380661402821425928437922),(1601,138548934672445),(1602,93701196901652660139024406),(1603,77380587570812985120686244),(1604,170430141087775),(1605,138553766936697),(1606,68727597162525),(1607,1697904893777821703),(1608,210015244501051),(1609,12544240884267293581337),(1610,436893148883689497),(1611,154487558275092),(1612,414368550791315464),(1613,436886549196644360),(1614,1878038432035807252),(1615,1787965337627713540),(1616,93702081476065156072153110),(1617,193520556793887),(1618,4686035998008270356542),(1619,69825498669118),(1620,170430141284371),(1621,170428463259667),(1622,186923487027268),(1623,193522570109019),(1624,1148557008100319422),(1625,153933708468243),(1626,4685909895569302077460),(1627,77078171589914098054824056),(1628,170429872848918),(1629,414365252659126292),(1630,16643981375),(1631,1153060607593251003),(1632,136347965653055),(1633,1116962534630105183),(1634,9187325324955051303060),(1635,1720444884026662943),(1636,140203236565158),(1637,15436415097),(1639,9408947493957323702462),(1640,572010484359102495),(1641,1720545490481061935),(1642,1139547608681193629),(1643,1144034165945630846),(1644,139104932896952),(1645,1261048030589820950),(1646,10330568534579856220180),(1647,3137817),(1648,68723033759766),(1649,1589840493758890006),(1650,193522435891280),(1651,208924121587772),(1652,208915598762076),(1654,208915598639163),(1655,1720444884831576111),(1656,51682885410847),(1657,1720444882952527919),(1659,1531274456344371271),(1660,1148557009711120606),(1661,1139542110049312935),(1662,279256163923705876),(1663,170427591024662),(1664,1711436584051941421),(1665,153934379556869),(1666,841831266974935051541877407748),(1667,66522131365896),(1668,1153061707843240112),(1669,214020291254243630300654520572190951052600703864324100),(1670,2150158270771006118223683948429316),(1671,77380587498732848476881044),(1672,210015244607582),(1673,21476384830),(1674,14094897809210108289103),(1675,175930384293947),(1676,609131789255712101704511144070),(1677,175930249535519),(1678,9335119979764321132676),(1679,77078356093389130800758808),(1680,1026940575633997924),(1681,940944446718709452741915803692),(1682,1153060607593193645),(1683,136347965653079),(1684,1585320401322975301),(1685,9408947493956987895931),(1686,14093884496543492988990),(1687,175925082054687),(1688,572017632392921147),(1689,140204444541157),(1690,140204712886460),(1691,139104932896956),(1692,269902968788186869195566759980),(1693,1837529677708247086),(1694,8707894651363075236021),(1695,1148538315932745878),(1696,76473007717336732327542916),(1697,1819512527466668073),(1698,1026938370905522217),(1699,981902380337037398),(1700,1445725307562344510),(1701,1878038432035807257),(1702,1711471770773463132),(1703,136347495735337),(1704,9076838540038198575238),(1705,29058646076),(1706,572024229194088508),(1707,186923151482948),(1708,1585336894333091871),(1709,1860056472475123774),(1710,9335169515514481582200),(1711,1139540462862303419),(1712,103374594950228149008539670),(1713,462804790350093479192495440965841130143748),(1714,193520556802127),(1715,126450615779369),(1716,572025878327312444),(1717,8301827550826086908040),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1720,193520556679185),(1721,995332902722109448),(1722,1589840494832894014),(1723,4685909895567288541209),(1724,9334935305786890158132),(1725,1585335794821480477),(1726,6936804533563708219540),(1727,3579091732646768836616),(1728,8523395679381877997718),(1729,69827377766429),(1730,571990141582049302),(1731,139103724937380),(1732,9076838540037124849798),(1733,572010484828708884),(1734,170430141087763),(1735,140204444541154),(1736,1153058408905506969),(1737,1720444885033402462),(1738,1139536614974202029),(1739,66498484090639526938181777),(1740,140204444491992),(1741,963817601807622152),(1742,117654522871849),(1743,572017632325533727),(1744,1035945568818085929),(1745,175925014814737),(1746,1531292598285869081),(1747,66526963810396),(1748,66526963794000),(1749,114907086069852),(1750,170427658002457),(1751,170429872594969),(1752,1116958680835891208),(1753,6896289166396672217654241090117693),(1754,69519728665474378209755270),(1755,170431214927919),(1756,421967749342159459622477478531062644752388),(1757,7674638256168252850309),(1758,175930249420817),(1759,1585320400517718047),(1760,1711498158918041660),(1761,66523809234966),(1762,3407993),(1763,121504155713556),(1764,139652338819167),(1765,1531279404817391621),(1766,1148554810150936802),(1767,131407076188294),(1768,1153058410314768537),(1769,1153058408234418329),(1770,21475876924),(1771,1148557009911980201),(1772,9335174032859279851704),(1773,1544804499364626494),(1774,125907840303268),(1775,1153047412648550576),(1776,1148554809278111897),(1777,1148544911861473446),(1778,1148557009912447198),(1779,188022797295647),(1780,9445746397714998100125),(1781,7969822190145161560199),(1782,9335178527112722612397),(1783,125909249466541),(1784,140754200355000),(1785,1711436586065559597),(1786,1585320400987488287),(1787,129757876101284),(1788,767606847874518218509843103762),(1789,999917878961578119),(1790,1396185709312000031),(1791,129757876101316),(1792,1121527164602982497),(1793,30830486416546749686530052),(1794,1531279404817784852),(1795,14020966716625669029933),(1796,1711543788650594349),(1797,572025880273862718),(1798,14093884495994609451030),(1799,1540278906820018201),(1800,193528073035870),(1801,1153058408234393753),(1802,9408979001009685995682),(1803,2809977),(1804,572024229797994543),(1805,170982581944430),(1806,3088695),(1807,8781690619463803961513),(1808,2576128491667288936085707345477676),(1809,125909249327253),(1810,1387141674538803225),(1811,1531277204183556121),(1812,169328817643540),(1813,1261055726500126728),(1814,169876224393236),(1815,436886549196644374),(1816,17614238560735380151456110419145769004),(1817,69827377463325),(1818,69825498636310),(1819,13134568224772871233572),(1820,13208364209364596580390),(1822,1148554809681158241),(1823,252559716987521837668862312452),(1824,262470492037476332792856092678),(1825,56494339979130904604181674308669972486),(1826,1585336894333050909),(1827,68727597703235),(1828,25703202876),(1829,436899747228958751),(1830,3375225),(1831,77380587633863380306436277),(1832,130855843766437),(1833,1139547610023649464),(1834,14093884489946423287870),(1835,136905774579814),(1836,51682885181460),(1837,4832272409),(1838,1008926177124515936),(1839,9335065933273747423377),(1840,89618654216292),(1841,9335047910074916995096),(1842,1819630178432155689),(1843,1153060608197394608),(1844,65894058146388948185825332),(1845,8449455562006065258644),(1846,1153061709118496990),(1847,175930249560117),(1848,1040455773166313607),(1849,119687567288493311217205314),(1850,1121523315909140633),(1851,66526628167748),(1852,1648378493358686257),(1853,1387141674136125469),(1854,169328347856925),(1855,32039854985041848588976134),(1856,1022421581635739802),(1857,222108462866476),(1858,1396163717401845785),(1860,4685909895569301823513),(1861,136904298659993),(1862,210015244730478),(1863,117661570228361),(1864,1108016365720846471),(1865,208915598770267),(1867,1396172513494868009),(1868,1531279404146696212),(1869,1261037034399776776),(1871,9445881521099197178046),(1872,130857387212871),(1873,1860038328989302809),(1874,9445872513899338244253),(1875,103374594950228147397926934),(1876,1540282755446358035),(1877,815249400095998013),(1878,1697904892972613657),(1879,12130544221903226470881691335905116169),(1880,2150170653798360943369593620054020),(1881,1112492474403037348),(1882,1652879341253935148),(1883,153933305774099),(1884,1711437685778645052),(1885,170428463538214),(1886,14093884496543895789647),(1887,1035947774888738918),(1888,15385039461172331847705),(1889,1531292599561445449),(1890,32947139744644019507281964),(1891,210015244632123),(1892,15089936610131060293671),(1893,1711436586065690701),(1894,2150098843603384418182525842767876),(1895,68727597301805),(1896,1711436585125765173),(1897,108310016221204),(1898,193520556703821),(1899,12618969110132251762695),(1900,262474118076930293647676858374),(1901,1819524075560099884),(1902,1878069772278227021),(1903,170435509993494),(1904,9445881518900173889758),(1905,1697904893777846279),(1906,1878056576125386825),(1907,15091134557187117326357),(1908,981897982156111924),(1909,125909249401001),(1910,125907236135081),(1911,5192928277174057515021394334916756),(1912,981897982156013608),(1913,9445881522747390468275),(1914,114859316620739711664037924),(1915,435612606965043339685143058709363996901382),(1916,1819512527668027438),(1917,756690507694317608),(1918,1008905282778824725),(1919,3557023769),(1920,1540278906820042759),(1921,1396255534542209111),(1922,98966516727829),(1923,1026919681288339477),(1924,828755251309977736),(1925,1040457421158785193),(1926,1261055726500126740),(1927,102266461036706),(1928,123625209210898512878149638),(1929,14315123785353289572356),(1930,6789217066326523355284),(1931,20669964317),(1932,77380587633858429484122274),(1933,6678405983748827086872),(1934,1396149972701159471),(1935,77078356093389130800840861),(1936,980551274420851866273057374274),(1937,175925887344677),(1938,10847144917140509089798),(1939,626465670110148971608518500514),(1940,207263780511764),(1941,1139548706112372898),(1943,1842008533156143110),(1944,465562775817001835550453265535561078325268),(1945,56494339979130904604181674308669743110),(1946,14094753694022032130095),(1947,42540427933791408909522184563657613474),(1949,93098061459254595310264324),(1950,227057674961006),(1951,1116978479696379925),(1952,1144000077460652053),(1953,85772107759637),(1954,1008892088639291413),(1955,4686035992509906411545),(1956,828758550046359685),(1957,1139536614974136489),(1958,1108012517094187174),(1959,9150598491985956544632),(1960,123151745196057),(1961,828758550046343304),(1963,9335169517714511872120),(1964,1117019159478968393),(1965,9445795929614452129967),(1966,6937351638104046678688929251737604),(1967,74959636504734939191738488),(1968,633901773896694355119871631453),(1969,770030744659466982855438155796),(1970,1396252231980171289),(1971,136347495620631),(1972,1139548160047980764),(1973,5608382208890720657432),(1974,262470492037476332790977044486),(1976,9297920205609078169724),(1977,1540369619348078679),(1978,1031448572703572100),(1979,55617266207344130883035289),(1980,139646433288233),(1981,945860547475350496554762846270),(1983,1139511872942481555),(1984,463918595878305799),(1985,47833319448601),(1986,626472923812537024776451072021),(1987,1112515014391406756),(1988,1139547607271456840),(1989,9335174020763913486488),(1990,102769025213233672015216645),(1991,123153825923159),(1992,1540340479806816281),(1993,69825498636313),(1994,1013431426018943123),(1995,98964570038324),(1996,14093884496541143916583),(1997,12080111668),(1998,1031436478075707557),(1999,1153058409173917865),(2000,74357461319977529968500898),(2002,76473819464162810965336226),(2003,9335065932723052249140),(2005,10330505457795518857223),(2006,1540340480276619346),(2007,127001042673703),(2008,69824827269145),(2009,71946493676245762537683182017566621702),(2011,1873511190358032392),(2012,4686035992509906747417),(2013,537304365056854306947586474056),(2014,135805055565988),(2015,126455716831366),(2016,170435509895190),(2017,5608247098154932650008),(2019,238051180036143),(2020,309517049787010571166598676524),(2021,1013427577929916553),(2023,136904298537113),(2025,170977615298589),(2027,1148554809211273368),(2029,89162190343223924555874370),(2030,9187519004480455884934),(2032,139654620708951),(2033,6641264766282667540532),(2034,9445854454965506719840),(2035,139105067114660),(2036,1139536614907412644),(2039,77380439947316950446899353),(2040,8707894651362471190696),(2045,1004386285626236952),(2046,16980418723),(2048,4848067889464883355353859535077400),(2049,9445746396615621009568),(2050,1121523316176773159),(2051,9335164991572211376281),(2052,69824827244575),(2053,1121523315975774305),(2054,1950091627557322772),(2055,1153060607593504956),(2056,1116978477548707933),(2057,69824827269151),(2058,9076838540037124710535),(2059,1076487319165960318),(2060,1540370718993948759),(2061,119860593524808),(2062,15385395272484083482706),(2063,1265544484197007380),(2066,9372062948129247821877),(2067,77380439947315850935247001),(2068,125351238369321),(2069,126459138605097),(2071,1153051260939264175),(2072,8486074287140672864309),(2073,1148557008301424797),(2074,1008876141962518581),(2075,1117019159478738985),(2076,1035926875241087017),(2077,11363464594523139973161),(2078,414378999977025556),(2079,9445854497301469528151),(2080,1139547610426024089),(2081,9371513496329989578834),(2083,633901773896392598000375668760),(2084,1035953268821925912),(2085,77380587633836983369572424),(2086,1878056575454224404),(2087,77078208505901544798683160),(2090,1153058408905482393),(2092,1035911482078208024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752866 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb745ea859d12f5 0x259a4e6c8f7128e 0x2f54815822b0b46 0x23aa115c2dd19b2) (w 0x8ac47288ed0b2a 0x273416e8cd917aa 0x8ae4d3868314a6 0x3f824c3c9870ec9)) (q (w 0x165c441422b8456 0x21ca4d3c0e11102 0x2172439c85301c2 0x165444149cda0b2) (w 0x18dc81f4a539102 0x259a53ac22b0d5e 0x14841c987c91dca 0x29d2544c43f163e))) (q (q (w 0x1abc31b86831ba2 0x250a58ac22b14eb 0x3d8445381171402 0x1a0c4b686630d62) (w 0x332258fcb150456 0x2f263ba8b5184de 0x25dc5f6c59d1285 0x315c5798bc91807)) (q (w 0x2c7c46a86630d62 0x2c54115868311e6 0x2c7e08b8722962b 0x2f262ab85f31b99) (w 0x8ac58a8a7512c1 0x29d662588628457 0x343c333825102c1 0xd9c194824f0d2a)))) (q (q (q (w 0x7620b0c6bd09a2 0xb0c596813f0246 0x12246ec86271002 0x1e1c42e412385ba) (w 0x1e1e0708bf283b3 0x200642a80e110e9 0x13f408b878718e9 0x200419f81d91e86)) (q (w 0x35c0b0845f0246 0x117c0b081231e82 0x1a0c115812901ae 0x2c560ee8bd882c3) (w 0x3d0a596cc0f1141 0x4a42538f41181e 0x41540b086830456 0x586341822b0d7a))) (q (q (w 0x129e33183670f0d 0x137c7a1833d163d 0x129c827895f1a3e 0x1a5c155851b0ce2) (w 0x413a253c66306ce 0x76425389a70b46 0x35c22f81231002 0x48e33183670a36)) (q (w 0x131c31a801f089d 0x8dc51f8a130546 0x37346ca85f515e6 0x18dc33185571792) (w 0xf3c0708864894f 0x20040ec859d094e 0x146c338845f10e6 0x48c33183670d2e))))) (q (q (q (q (w 0x1a0c0b08de10d7a 0x23f2091c22b0252 0x23ca0b0c87b01d6 0x250c091896d0b46) (w 0x1fd481b43cf8246 0x23cc46a822b1286 0x48e3418123079e 0xd8c115cc0b0ed5)) (q (w 0xb5402a8e02879f 0x10fc072810f1c1e 0x5746db44a79952 0x26d20aec33f0bc2) (w 0x165448286838d76 0x1fd677c8fb28f0f 0x20060738f93121d 0x12542758cf110ad))) (q (q (w 0x200224ac1291dfa 0x3bf424a848b142a 0x2b3224ac12908be 0x10e43da88390e1e) (w 0x17ac1c68bc11c1e 0x2e541458647161e 0x1e1c2ca8bdb120a 0x3c14268843f1e0e)) (q (w 0x1af4091810f1166 0x4a407388fd092a 0x206400f8e6889d7 0xd4c2e9850f0a12) (w 0x19c448789f30c6e 0x27e47cb822f0d7a 0x1af407388b309d6 0x4a4782849509a2)))) (q (q (q (w 0x21bc4bf8a80892b 0x2f4c24a812310ba 0xbaa24ac49510ae 0x2a0416f8f8919b2) (w 0x13ae091849505be 0x2bec0ae87f50f69 0xcfc4ac896909d2 0x165466c82991f02)) (q (w 0x10fc1c98f810da6 0x1409182df03ee 0xa6409480ed01ba 0x37c480988991142) (w 0x13ac091849505be 0x165448144eb8d76 0x13ac47e8cd917b6 0x13ae091849505be))) (q (q (w 0x125427586bd16d1 0x117c7c544958246 0x13ae091849505b6 0x2c5c4f285790d3d) (w 0x412c43d8e450f8e 0x1d7449e8621200e 0x13a421f86bb17aa 0xb6c49c8f89067e)) (q (w 0x191e27584950246 0x13a452984b71511 0x3f942ca89588f0f 0x2f543ae90070f0e) (w 0x117c09b82db0d76 0x117c6eb813705d6 0x13ac091849505b6 0x2da442e41378c8e)))))) (q (q (q (q (q (w 0x125416d81291f0a 0xbae09181370d7a 0x13ae43280e11105 0xd9c275859514e9) (w 0x4a45b48a850c42 0x4dc35e8df11f3e 0xbac091849505b6 0x4dc7c9886a826f)) (q (w 0xd9e5798d7c85d7 0x1a1a24ac1371285 0x7fc4b644eb826e 0x262c33185350d62) (w 0x21ac79f8f93021e 0x48c0fb81291422 0x13ac485849512c2 0x266c7af41ff826e))) (q (q (w 0x14d6194878d1efe 0x25b429a8a23110d 0x35c21f82eb189a 0x12544b081230252) (w 0x7fc09b84eb1216 0x31342db8f3e83ff 0x3d9c7b08a0112da 0x7fc4c586630d62)) (q (w 0x48c09484eb1216 0x7fe24a813712c2 0x3c7a175c1371585 0x1654678897709be) (w 0x23547b4896d114e 0x7fc075888709a2 0x262c33184950252 0x4dc485813705d6)))) (q (q (q (w 0xca48198fe085d7 0x7dc0948a111e7e 0xbac0ff81370246 0xa5c80488a6892b) (w 0xca481982c11316 0x7fc09b812901ae 0x262a275c49505d6 0x7fc24a894312ea)) (q (w 0x4a42758f3f0246 0xc9a29ac13705d6 0x1afc4a185351ece 0x125417581ff0246) (w 0x4a409b84eb1e7e 0x4a63fe88e48247 0x2c64475859311d9 0x2a441c28456826f))) (q (q (w 0x19144058a21087e 0x167c47541ff8246 0x48c094c7fd0252 0x12cc255877e85d7) (w 0x10fc23280530e7e 0xe1670b8de6864f 0x2bec51c8faf0d3d 0x20244f289b109d2)) (q (w 0x23dc2d28946892b 0x39da29ac12309d7 0x16de2e386930952 0x2ab2323c3ed0711) (w 0x1252343c4df1f5a 0x234429a473f867e 0xbac2ab85c71fe2 0x3d3229ac5350d62))))) (q (q (q (q (w 0x12a413985390c42 0xde404a845515e6 0x9ce2e385570ad6 0x1e1e47485a51271) (w 0x288413986b109d5 0x10fc29a86451016 0x332c17581230f06 0x1cfc32244eb8246)) (q (w 0x1e1c29ac43f0246 0x48c66584eb0246 0x155c5818df689d7 0x332a3c3c5c71996) (w 0x288404a878704e6 0x13ac35f86451016 0x48c3c1843f05d6 0xbae27c84a684e7))) (q (q (w 0x37d42318401064d 0x243c4558dc90b3e 0x117c4b889851266 0x26c44058a21087e) (w 0x25944088a291012 0x3c3c2e880fe864f 0x179c3438e6c81ff 0x10fc19386630d62)) (q (w 0x191440489b10aea 0xffc70144a78246 0x145406283ad005e 0x12a424c845708aa) (w 0xe340298b0f184e 0x39b426f846508c6 0x6c419386b10eea 0x117c25386230c52)))) (q (q (q (w 0x28842ba8273087e 0x191440489b11016 0x244c09140c58246 0x309c5828fa6864f) (w 0x2bbc58781dd035a 0xccc26f8463071a 0x1dd4736863d1332 0x31435f83270cc6)) (q (w 0x204c4048b771362 0x9cc091843f0c8a 0x25c42c9897a818b 0x13ae520895a894f) (w 0x17462cf85931279 0x166449d46878246 0x1a1c3c3c9670f07 0x2402062c0c50246))) (q (q (w 0x404c48d46878e7e 0x31609180c51f2e 0x4062343c6870c89 0x26c422a84a90cc2) (w 0x191440588091442 0x23423c6c123087e 0x37dc3588cc90406 0x1e344b247f58b8e)) (q (w 0x171c2ab856b06f2 0x200613980c50fea 0x10fc322873f2069 0x48c21f88010d0e) (w 0x171c2688a608d0f 0xe2239fc6bf1ffa 0x1afc39f8815099a 0x37dc2b581cd0d0e))))))) (q (q (q (q (q (q (w 0x3142e382730aae 0x264c7738b248d0f 0x12a4330898512f6 0x31421f8a9108aa) (w 0x202c51080050d0e 0x48c32288091362 0x200607689e88e7f 0x3b8c6db82b101ba)) (q (w 0x26144bd829914ba 0x1d4c5bb8005087e 0xc0c57b48159026 0x6cc40a86b1146e) (w 0x1d4c39f83790e72 0x3142e386451026 0x115239fc1230d0e 0x6cc1bc82b114e2))) (q (q (w 0x20562e38bb50ad6 0x25ec4afc599128d 0x256c2cc893892eb 0xd4c1788b6492ff) (w 0xc0c40a84df0c46 0x28dc14c8cf10952 0x259444e86b10cc2 0x3142e3843f0e7e)) (q (w 0x28a45ab86128e7f 0x1914377881104fa 0x1ac451b84a90606 0x1cfc48787bd1202) (w 0x171c2ad81230ce2 0x6cc39c473f818a 0xc0c1bc82b70f7b 0x171c21f81ff08b2)))) (q (q (q (w 0x202c51088130ea6 0x118a0ffc1230c8a 0x99c71f49a78af2 0xcfc591869f0afa) (w 0x13a457d89cf00a6 0x1413981f7087e 0x27944d8881316ee 0x280609186451012)) (q (w 0x3b8c0f289e91f65 0x257419f8b230532 0x3740768a0112b6 0x144098b7703fe) (w 0x9cc0fb843f0c8a 0x1cfc34380c50ab6 0x1b7c34f4a018246 0x26c44f28afb0af2))) (q (q (w 0x13a421f86451012 0x1a1c482873f1202 0x266239fca010246 0xc0c40a8ebf0c46) (w 0xa6425484c7099a 0x171c4bd8661146e 0x1cfc4af88158d7e 0x48c21f80c50d0e)) (q (w 0x1ea43a98e2892bf 0xc0c33084a908ae 0x58435f85c7146e 0x16644af866109a2) (w 0x1a1c062843f102a 0x3bda40ac1230e7e 0x1dcc19f82991dc6 0xc0c32288130ea6))))) (q (q (q (q (w 0x202c06e8a21012a 0x2054322800503fe 0x9cc0fb8123087e 0x1cfc35f80c50ab6) (w 0x24142cc88fc812b 0x48c3438095018b 0x12a41c68f36812b 0x28844d8845708c6)) (q (w 0x9cc21f880b1012 0x18f43ba81230c8a 0x198c3588e6d09be 0x6b40d8858883ff) (w 0x179c31e81ff0d0f 0x380a0ffc1231226 0x383c09784e71dae 0x3640728c51021e))) (q (q (w 0x204c3878b77087e 0x1cfe32288091362 0x205626f8c510245 0x205443090471f85) (w 0x3a3a40ac095087e 0xd9c53d8b0f082a 0x9cc22f881505b2 0x1ac473680d7012a)) (q (w 0x18f4343863d0cc6 0x7fe0ff83270bce 0x12a425b8a6310e1 0xab2193c6b10cc6) (w 0x12c39f83dd0b26 0x383c1d9812f0a4e 0x204c38780d9021e 0x204451488091362)))) (q (q (q (w 0x288422b8455005e 0x12e21f86451016 0xab6431859310c9 0xd9c14585ef1701) (w 0x12c15682d9035e 0x1014193845701ae 0x2ddc51089b11452 0x204c40588091022)) (q (w 0x129c35884eb0c8a 0x9cc091843f03fe 0x167c49c41af812a 0xbac62841ff92b2) (w 0x20244d8881316ee 0x14d40ff42ad8c8a 0x2282175c123035e 0x20244d88afb0afa))) (q (q (w 0xcfc60786451472 0x6bc17584eb09d2 0x3d120d7c123087e 0x16dc1948a910f1a) (w 0x18a439c8379189a 0x10fc09181cb176a 0xbae13981af012a 0x3e4c5148e451099)) (q (w 0x2a443228f451022 0xde42db832905d6 0x72c5da87390c52 0x48c21f81af189a) (w 0x8da0d7c09504e6 0x1e1a175caf3197e 0x179c0a543278ba2 0x52e0d681b111ba)))))) (q (q (q (q (q (w 0x8bc2f58f911c3d 0x218c2cf885c8767 0x48c3228f29082b 0xddc1b98aac89d7) (w 0x143c40c801f002a 0x179c7368e150a12 0x1afc0a589130cc6 0x167c19f82ac8a6b)) (q (w 0x384091851b0aaa 0x6ac1ea8872855b 0xecc17543d581ae 0x1afc21f82ad1a4a) (w 0x191440489b10aea 0xf5409182730a6a 0x105404a81af09d6 0xab609183270246))) (q (q (w 0xece464859f1179 0x29ec70f8fcb0c21 0xf56117828b0bd6 0x117c6e38d2505d6) (w 0xecc0d786bf087e 0x9cc156809505b2 0x89c1ea44eb8246 0xc9c27580d706ce)) (q (w 0x117c15682d90766 0x1afc04a82730246 0x541bb4123835e 0x3c9c156c01b003e) (w 0x131c266862918ae 0x72c7fe8fe9176a 0x2540d786bf0246 0x18a4348409584e6)))) (q (q (q (w 0x87c18286e68247 0x9ce3c0839c835f 0x21721b3c5a312b1 0xd1444843d58b46) (w 0x14d66a1836289d7 0x1b82136c26d046d 0xc4c3a04555868a 0xa6c15945b7860e)) (q (w 0x17747508eac8d0f 0x43c4f28e0d0c8a 0x1b9e08789b31dbe 0x3c8c15b473f9c9a) (w 0xcf45534787861a 0x2ddc402884e8f1b 0x201632282991026 0x20244f289a50929))) (q (q (w 0x19547bd449589d2 0x22b240ac6210c52 0x66c72f48199e1e 0x257e2d1896c90e7) (w 0x80239fc33f0e7d 0x113400f4201836a 0xf241e68514889b 0x111622284648a2b)) (q (w 0x2c12223c4471d51 0x3932500c34d03be 0x284627e8117139e 0x3112511c7431a75) (w 0x28bc5ac4a3985be 0x28fe35e89b4945f 0x10164d989b10809 0x290642380751285))))) (q (q (q (q (w 0x3792529c2271761 0x18a462b4a618bda 0x29c6597864a94c7 0x163253ad01f0261) (w 0x363c4664a899f82 0x14247364aa78362 0x2bee03c8e2a9587 0x38aa581c29f01d1)) (q (w 0x337258bcc0b0e0a 0x18a469e4b19968a 0x14e446b8a4b1666 0xa1c3d748d78b8e) (w 0xb2e28782ca8f5f 0x2d1619f84fd162d 0x26cc4d8838d1ac1 0x4bc0ee87050b16))) (q (q (w 0xbaa5abc10f17b2 0x108c1e342eb9a4a 0x9fc1b14b598852 0x10143e3856896cb) (w 0x2e061a18b648ad3 0x149a5d8ce110c1d 0x2f4e1818365180e 0x8da5edc4050f8d)) (q (w 0x231c448428d851a 0x34444c24bf38606 0x1a6413485e4980f 0x1194029877e84d3) (w 0x10a41e3405388c6 0xd461a8869e985f 0x11861c684611511 0x2f4a3c0c7810e69)))) (q (q (q (w 0x171c3308c570952 0x204c3b986b10cc6 0x1842544c8111452 0xfb42b54bd39c22) (w 0x188c20d4c4987e2 0x1ddc2be84689897 0x167c44047779362 0x31462cc885c989b)) (q (w 0x322444e4c7590ca 0x321e1bc8c86997f 0x22820d7c29b035d 0x2f9c2c44ccd9172) (w 0xcfc3734be78b0e 0x33ae62d813a8dcf 0x8ce119822f05d5 0xbae14486d10e89))) (q (q (w 0x37d23a2c595113d 0x168c4744bdb97b6 0x2564687c93919eb 0x347e19f88f69a23) (w 0x3496181804d1121 0x6f436e83050561 0x6ec0f48e3f0e62 0x2c1465482d10232)) (q (w 0x6ee14c8b770ea6 0x152a0dec49f09a9 0x120c6cc41e98336 0x34f625a8aa89a77) (w 0x14623d9c4870f65 0x17a463c4d618906 0x373656484569b8f 0x20726e8c1df1d99)))))))) (q (q (q (q (q (q (q (w 0x17743d54dd98b7a 0x145b084c49bc3 0x37d636089629bcf 0x1b32706c3e70b85) (w 0x1b5c2c346cd867a 0x2c4c79846d78b12 0x384621f870d14fe 0x6de0db837f14e5)) (q (w 0x33c179817702b1 0x252a539c69102ef 0x24dc4a68e158b2a 0x131c3418f690e4a) (w 0x5c1d44e178cca 0xbcc0bb815908f2 0xa646e142f38d22 0x17fc5bc81dd126a))) (q (q (w 0x56409186950466 0x19408080cf02ee 0x22dc1798641007e 0x15247b481990892) (w 0x131c33283d30a8a 0x8ce2cf894a82ef 0x3da40bb85ff926e 0x5de04a84c70cca)) (q (w 0x19942a483bf116d 0x2542ff43bf898e 0x5dc2a4819f077e 0x151421c86651ed2) (w 0x29cc01f4177898e 0x19941e982f30c82 0xefc45b84c70a92 0x67c70b8952833f)))) (q (q (q (w 0x22aa0bbc177012a 0x25447f419f931e 0xdc047821885e7 0x239c6a28952806f) (w 0xefe04a8d46811f 0x190423b862f0b21 0x103c00d83a8916f 0x2de6283817694e7)) (q (w 0x11726a2c34f1609 0x1c3c07281310052 0x370e3e48a210fa2 0x385e2f9839f1559) (w 0x9609780250255 0x8b631f850d0459 0x4ac09880471a09 0xe410a4e3b9b96))) (q (q (w 0x31e2722c1cd0ade 0x19c6644e5f8c72 0xc6481d4e6993aa 0x11c014836c9d0f) (w 0x4ac098845d08ae 0x3a56140879a9d1f 0x31f43228e1d19fd 0xa7c02480e89c3b)) (q (w 0xb4416a8025025e 0x2ddc655870f1c3a 0x334a74ec6451026 0x1b044da49ff93fe) (w 0x364a754c4831d43 0xc440264eada016 0x3b5e2418c469d9b 0x6cc30c8dd90ae5))))) (q (q (q (q (w 0x376618882b70566 0x69a76fc4c10f45 0x13c47341a78622 0x3b9e45f898c9dc7) (w 0x3bde0d681b10b19 0x3c1e28985111dd1 0x3c7e14c81b91459 0x1ee2791c4c907b1)) (q (w 0xcf44474f278b2e 0x3cb62438ad6911f 0x225c02689bb1189 0x841888f2d11ba) (w 0x74243863b183a 0x2362796c0190026 0x3cb62438f2d0e4a 0x2332798c5951179))) (q (q (w 0x6c40d68f311fba 0x3cb600c88d51e5a 0x15b41fb80130711 0x23240d881ab0ade) (w 0xeca429c8531e5a 0x232646c81ab1b0e 0x52a791c4cf1e45 0x19042c485dd1c16)) (q (w 0x232444781ad0362 0x646a8414b919a 0x225a0d6c1b1035a 0x6b431e88dd1422) (w 0x4c466814b1182 0x14020a5c01d0032 0x16643f3488f940a 0x52c00c8013003a)))) (q (q (q (w 0x1ac462b414b90a6 0x171c2b848538cc6 0x322b8c1b10356 0x3614c80dd01da) (w 0x16d2464c33506bd 0x110c22b45b581ba 0x284620783a8940b 0x6c60d881ab0ea9)) (q (w 0x202c51089bd173d 0x278c70747558c8a 0x2e7e801820a93c7 0x354631d848308ed) (w 0x11d23d9c2df0f65 0x1b458144758532 0x4bc0128cab05a2 0x1b4a573c2fb15ce))) (q (q (w 0x3a6a581c0d901ca 0x2efc74c4f2d80f2 0x1f52798c43f19ba 0x3fc5564f378b2a) (w 0x179c31486690cd6 0x119a07fc6b91cda 0x3a0c1b14aad8c2e 0x3e43e94f399a86)) (q (w 0x278c4d64f4381e2 0x26f477a49e3887e 0x3f6c2234f5594d6 0x12d44c64007800e) (w 0xb027afc095088f 0x307233fc62d0cfe 0x3de44bd4f61890e 0x20e0418a9e9edf)))))) (q (q (q (q (q (w 0x149a54fc5fd1bfd 0x371a25cc4290972 0x9442fd4f79873e 0x2c62123c227048e) (w 0x17242b545fb8532 0x3dee2e38b4e9633 0x3df60368051025d 0x1bba7c2d0151b11)) (q (w 0x1dfa122c245047e 0xa640d34f898812 0x387619d8e1c9f17 0x149c2908403085d) (w 0x100420184629f23 0x60c60a818a8803 0x361c7ce8dfe88c7 0x3e76283803e982b))) (q (q (w 0x376254bc431152d 0x204c4058753137a 0x29c635d8a709f47 0x1c0e3e887030f91) (w 0x155c72b81d71cbd 0xa6406f8b3c83af 0x2784206869a9caf 0x36c02889e51bce)) (q (w 0x2cf4112876b005a 0x2afc5f0835f145a 0xc5c19f86570532 0xcfc14c8b3c805b) (w 0x25bc2ca897881b7 0x1ae46844a2d928a 0x2e6c3bd8b649a13 0x26f468d8e0917ea)))) (q (q (q (w 0x1f443e487730e1e 0x23e426f84071126 0x34ba5b2c4b5120e 0x108c3af8a511a86) (w 0x38242938ca30852 0x26f43b887d119da 0x12d4383870d0e1e 0x19d46f985c29a5f)) (q (w 0x1e4476186591f53 0x1fbc25a84290846 0xd8a7d6c9bd1442 0x1f443b98e090ef6) (w 0x33b46a18fad0a4e 0x2d623bdc4b5137a 0x1dec3e485271946 0x336c08386d30daa))) (q (q (w 0x34bc5fa8cb31a06 0x2b146d4477b896a 0x35b43a04b59896a 0xfbc7744d2f9702) (w 0x11a2208c4990822 0x43c4d88ea3189e 0x2ba65748dfc8933 0x26ec48788ff133e)) (q (w 0x237c0f188931b32 0x12244da890516d2 0x4cc2078478989f 0x4ce28581a90a8a) (w 0x2da46278a711219 0x27a538c6c10912 0x3a8204fc3cd099e 0x9e40564c4f8912))))) (q (q (q (q (w 0x36a62cb8a3484f3 0x240c62789050c86 0x29c62448c4714e2 0xc5c6fec3451ad1) (w 0x47c08e80209d47 0x164677085909f5b 0xb82770c3f50ae5 0x192c3268faf890e)) (q (w 0x3f0631b81f71f6b 0xe24034800f13e1 0x155c1bc83f51936 0x1ecc7a5857310ae) (w 0xcb41248fc111be 0x190c4f981630d5e 0x243417981270d2e 0x14447708ee893e3))) (q (q (w 0x18dc4f8871b0836 0x190c4f982f30d5e 0x379220dc90d0d2e 0x132c77485130bf2) (w 0x106c43b8ea5160e 0x22cc32189f3024e 0xbcc35786630d2e 0x171c486441b921a)) (q (w 0x27c613b82368bf3 0x379638d8de505e2 0x19347da820d0c25 0x379420886af0c6e) (w 0x22cc093841b049a 0x190c4f9890d05e6 0x2402093c5f90d2e 0x243417981271a76)))) (q (q (q (w 0x18d414b8224824f 0x284c70f83030ab2 0x424783847108da 0x8bc13b889306a6) (w 0xccc0938663044e 0x192c17987b310ae 0x8be48686af0c6e 0x132c7838a611dd1)) (q (w 0x32ec449424d89a6 0x309c254824d1e0a 0x1abc33188b3045e 0xbcc3d988570666) (w 0x18dc7da422f921a 0x243417986af045e 0x9362658ee8845f 0x38ba20dca811219))) (q (q (w 0x49c481837d0212 0x8bc11689011126 0x21dc42b890d05e6 0x1c6c7838a13160e) (w 0xbcc11788fd1166 0x1dd44828da9121a 0x8bc09389030c86 0x209c2f7841b121a)) (q (w 0x243431b86af045e 0x8b604a890c824f 0x8be09386df121d 0x4bc095806d1a19) (w 0xf7c3828423004a 0x42467189cf0a4a 0x2442b889309e2 0x23fc653890d0d76))))))) (q (q (q (q (q (q (w 0x243c47e822f045a 0x9647c8907024e 0x35e2093c4871471 0x12dc7138c9306f2) (w 0x23f403c890d0b0a 0x23f42ce802511be 0x494782802511be 0x40e446f422f90ee)) (q (w 0x1a0c20dc8fd004a 0x24341178857090e 0x932116c22d11fe 0x17a42f58b9509a6) (w 0x945b9422f9166 0x1aec1178e0111fa 0x9620d890d045a 0x8b621884351dd1))) (q (q (w 0x2432117c59511f9 0x240435e8b4305e6 0x26d2012c90d004a 0x9544f8424d8d6e) (w 0x95617886130c22 0x106e31b8c5d1185 0x2e7a069c0d31821 0x155c72f858900ce)) (q (w 0x19c558446d8c72 0x19ba2c2c5870b12 0x12966088635094a 0x17e666e8bbf13b9) (w 0x3de206ac2a701a9 0x17246ff42a78c82 0x310c01a83a88c97 0x9e620e82788cdf)))) (q (q (q (w 0x1ece038806d16c1 0x31449a864118f1 0x27761798413081e 0x27c648084a91b55) (w 0x237a4eec9dd1f4e 0x24d42d285c7182a 0x82a4f9c8fd018a 0x2aa251cc9d51cd2)) (q (w 0x243c48f8a618cae 0x237c11680ff0992 0x12a445988fd0b4a 0x3144ee890d0822) (w 0x271c4d749dd93e2 0x247c7828c0c935f 0x29c4254822d0992 0x277448580250cae))) (q (q (w 0x27c429688fe93e3 0x14ec29e89dd1216 0x42c556867893e3 0x240453888571126) (w 0x29fc411879f1362 0x2aa6012843f08ae 0x3c1455489b5119d 0x9425484c9123e)) (q (w 0x240429d853d14e2 0x240411689dd1216 0x104c20789ae923f 0x310c1268a10881f) (w 0x23fc2078ee9006a 0x27c44878637123e 0x1044480853d0a76 0xd64ee890b07de))))) (q (q (q (q (w 0x3364ee80cd1215 0x2d2209c51b167d 0x4ac66d80d919fe 0xe341cb8d3f0202) (w 0x36dc12d8e38872f 0x2b9c08680b48a7b 0x241c47c8cab0a7a 0x2bc48283970b3a)) (q (w 0x23fc47e843b117e 0x177442b8dc30826 0xfbc28d83d30d46 0x1f1c3ef870f16ee) (w 0x382467683630f96 0x1a9c19987c9137a 0x1dcc208849d0c6e 0x108425485270fa2))) (q (q (w 0x242c0128035019a 0x15a444940b593ba 0x12a405a848711fe 0xd44ee890b019a) (w 0xd145058522816b 0x224a066c89309e2 0x195c01a8421161a 0x242c01280b5121e)) (q (w 0xd428d84d513ba 0x242c012867107de 0x12a406640b593ba 0x108405a86b5121e) (w 0xd44ee890b004a 0x2d67838e6c806b 0x224a066c02f0ef1 0x328c44943978ec6)))) (q (q (q (w 0x104e1e4881e8823 0x1c2221dc63f19f1 0x144c21d449d84fa 0xdec5ee453d8bda) (w 0x9a6134869c8e13 0x19c401289351215 0x13b4211851c8ef3 0x22604480988a3b)) (q (w 0x2662a680350a91 0x243a3efc4e514a1 0x8bc481481f95ae 0x8ec74e422f920a) (w 0xd941a08ae2923f 0x2b924d7cd1b06c6 0x198c3538c2704ee 0x27762118dbe84ef))) (q (q (w 0x1d4c0758ac91651 0x27c63e48a210fa2 0x27a505c2f904d9 0x460cc801101ea) (w 0xe2204fc5571e95 0x217201ec03d07f2 0x3d647e887b01ee 0xfe647a82df10d9)) (q (w 0x1844351866b1e1d 0xbc4124826c9423 0x38c0138a5c8493 0xb7c784426d97c6) (w 0x41c5b04aa9811a 0xaf471141038206 0x2b264cf889c9563 0x2364571c1ab1b0d)))))) (q (q (q (q (q (w 0x1cf6387873c961b 0x2036322880d1641 0x1a6a593c449164d 0x2e6456f4a7d94fa) (w 0x2d0e04a885e9653 0xac25b9c09511cd 0x3ac6124b998fee 0x1d3c43e4bbf8e9e)) (q (w 0x1d3c4434bdd92aa 0x2544a9474f9312 0x10342498ad0981b 0xd7434e869b04c2) (w 0x20244f288130ee6 0x20741f4867119ce 0x26f41888c710cae 0xf84528469d9016))) (q (q (w 0xd941af867d04ba 0x3c9260ace0919da 0x361a1cec39d0f02 0x1e062e38dff0f1e) (w 0xcc42c481ed1745 0x72c7118f871cd6 0x3982198c2d90aae 0x7a23c7c59f0b32)) (q (w 0x66c24b41e98872 0x1e3e3c788bc892f 0x148429284ad1c61 0x12e45284c2587be) (w 0xb4479282d2984f 0x8622580209887 0x317673c89ff1d69 0xc541ae823f0ced)))) (q (q (q (w 0x1214283854c98f3 0xd745018c7099f3 0xb52501c33f062e 0x306621f810f1832) (w 0x75a686c63b1ec1 0x1ad44da41d78aea 0x2f1e0cb8bc69b53 0x103a439c4d110e5)) (q (w 0x3ff4058440f8a26 0x36ae3108fa48163 0x952099c4850265 0xc6c5df42558492) (w 0xe7602a839c8637 0x1ca511c5af1445 0x88c74a4073850e 0x1bc677b86f08447))) (q (q (w 0x3b7a0dbc0ed036d 0x88c0b34bbf81c2 0x36002800c82cf 0x25e2111cce91829) (w 0x407260ac9450b32 0x24326dfc5b30b62 0x3e8a6f2c86d01ce 0x5d270fc6451da6)) (q (w 0x114c0058f550b7a 0x114e18889bd06f2 0x115422b8ce90199 0x301e6038052819b) (w 0x22947498db31aad 0x288421f83c1095e 0x2296322880b137a 0x6c00a837313a9))))) (q (q (q (q (w 0x1b5a66bccd7003e 0x36ce306858904d6 0x2b0e35c86691585 0x2282718c3151d39) (w 0x2d847904e398b36 0x3a565d5880a9cc3 0x5524d3c9a71b25 0x15846ab4d93821e)) (q (w 0x28842578e93114a 0x3a76322880b137a 0x18a45a3826b0b11 0x167c690426b8c7a) (w 0x10c421a901b19ae 0x1a5c2f38ac30496 0x36d2114c2290d72 0x10d41c4800f0072))) (q (q (w 0x172c77681c70c26 0x8a46658327051e 0x3932114c6b9044e 0x166444c81170eee) (w 0x1ddc1c288a08eef 0x28e41c2891a8eef 0x117c26f850f0eee 0x4a45a88b46870b)) (q (w 0x179c07f8e6d0d52 0x1dde35c86970f1e 0x7c25a8c431083d 0x182430885c90406) (w 0x5047828a1e83e3 0x6cc0e582050132 0x15bc29d853f0992 0x10d400d838904a6)))) (q (q (q (w 0x1a8c3118b5103e2 0x18c033805f05f2 0x8dc5a3800f00b6 0x271c0ee826f03ea) (w 0x26635c86a90666 0x276422b80eb10e1 0x1d2c3a889b314fe 0x25425484c91732)) (q (w 0x21b20a0c299087e 0x62c0d3c199034e 0x1d620f8c0d701ce 0x5640f88aa51c3e) (w 0x50412982f9065e 0x6cc0e580c50532 0x28433486a31f7a 0x10d421c801b0712))) (q (q (w 0xc9c66580950862 0x1aa419989c70eee 0x5c11483850d72 0x5041294159801e) (w 0x80e4658a4683e3 0x35c07381a70301 0xa6425484db0406 0x1d643d38870834f)) (q (w 0x26cc197c2d113b2 0x664465cb990e96 0x69c45d854b091a 0x31414c81f10036) (w 0x2842b781b30396 0xa4c50586230712 0x184450882550b92 0x117c00781590c12))))))))) (q (q (q (q (q (q (q (q (w 0x332c21f8643012a 0xccc4e38777064e 0x1e3c1c286b90d52 0x406a0acc2290d2e) (w 0x2aa0d3cebf0b32 0x107c30882750526 0x25446541f18862 0x113213ac299087e)) (q (w 0x3141eb82750282 0x332c0d981cb039a 0xcba13ac1a7064e 0xa6422a87a916ee) (w 0x94c06284a90992 0x39141248a0b058a 0x15bc71183790712 0x1a8c31182750c4e))) (q (q (w 0x205c0f881a70cd2 0xccc04c81590756 0x25422f86a9138e 0x1ae434b878f087e) (w 0xe143bb83271996 0x166444140998452 0x2e2c454415990f6 0x10fc04a87f70f4e)) (q (w 0x6220f8c15901d6 0x18bc711856f007a 0xbc417c84c904a6 0x21b4646884e865f) (w 0x115c3d4870f138a 0x388c31782530952 0x293416282d901ae 0xcbc0ac81f1018a)))) (q (q (q (w 0xc9c665843f012a 0xe143bb85ed034e 0x8dc17b82f105f2 0x1e3c11480990bde) (w 0x66407e432f8d2e 0x125c05081870312 0x31400b81f10282 0x6cc0e581cd04ea)) (q (w 0xccc17c82f1065e 0x2d1c11b83271996 0x69c34b878f0bde 0xe143bb80990bda) (w 0x55c0f840a18452 0x80c075815881fb 0x3f412984a90992 0x10fc0d981cb018a))) (q (q (w 0x17bc11b83271996 0x1ddc04c85ed034e 0x8a40508c810c4a 0x1ae434b878f070a) (w 0x18040078db481fb 0x3ef42b683890072 0x284640862301fa 0x332c35c86970f1e)) (q (w 0x8a41c28777064e 0x31204cc0990bde 0x4d4777819903e2 0x190c2a58545091a) (w 0x10d434b878f08be 0x332c04c83270d72 0x28611483850eee 0x72c06280eb0405))))) (q (q (q (q (w 0xfd40ac85730366 0x172405084a9099e 0x1ddc66583270132 0x26621f8229070a) (w 0x2863ff83e50f29 0x155c78581cb1ee9 0x25142d288f481fb 0x2c8463485c2826b)) (q (w 0x3740ad8de70fe6 0x246a0a0c65701da 0x191440489e5133e 0x26448980951916) (w 0x2840658e7e8313 0x115c1d684af02aa 0x3b74510843f1522 0x13cc13440a18b3e))) (q (q (w 0x3c02065c7fb078e 0x191440489b1087e 0x7c627e8898834f 0x195c2058edd180e) (w 0x69c101c947114a 0x202c40489b113ca 0x15d404c843f0c8a 0x383a0d3c1890ab6)) (q (w 0x195c2058edd0efe 0x10fc49f8947114a 0x6242ad85750132 0x20244f289b1034e) (w 0x282114c6451016 0x195c4058a9106d2 0x20244f289b10816 0x3982050c43f0c8a)))) (q (q (q (w 0xe3c1d680e501b2 0x26144998e0f1e52 0x28844d882290e7e 0x10fc322880b1012) (w 0x86a114c1a70132 0xcc42b680390c02 0x155c78581cb01fa 0x310c09c83bc84a7)) (q (w 0x1314398838f0802 0x37422a8b610d92 0x387c47d845301da 0x254129890f0532) (w 0x204c5bb8575087e 0x20244d8880b1442 0x1e3c32288110f16 0x4e62d288f7130a))) (q (q (w 0x23dc09c82d91e05 0x140d3851b10de 0x8a4322881316ee 0x4e62d280990312) (w 0x36fc05081411125 0x26f400282d90143 0x20244f289b10816 0x202c32b8edd087e)) (q (w 0x2820a0cc530c8a 0x15d404a814104a6 0x102c4de80050ab6 0x10fc40489e51362) (w 0x191440586571dba 0x3f2050cc530296 0x32a442b86d50046 0x219c19f80cb0d3a)))))) (q (q (q (q (q (w 0x2ddc00285750142 0x27944d8840b1026 0x195c76e843f1012 0x314c44886451016) (w 0x8a40d381390b4a 0x26c44f282030312 0x10fc322880b1012 0x6242ad85750132)) (q (w 0x28616c82528047 0x2632065c65d0195 0x8c04c813993de 0x267c4504023812a) (w 0x3054322880913ca 0x166404c8975012a 0x7c44d341418046 0x26c44f28141127a))) (q (q (w 0x25d460a86451012 0x25421f80990046 0x2661138c648047 0x506278834f02f9) (w 0x62632c84930cf1 0x348a0d3c0951295 0x1dcc25a865718f2 0x7c641589bd1062)) (q (w 0x4c4097810d1e5d 0x35bc1e387b30407 0x10a476a422989da 0x1b547978eb684a7) (w 0x9a6101807100da 0x9d617482e705a1 0x371a173c59d1271 0x155c58c801b0746)))) (q (q (q (w 0xb7462342e98c72 0x192197c8fd0912 0x3a32032c63f0a1a 0x36ca198c33f1c92) (w 0x74c0e583698c8e 0x37fc6fb85570c82 0x13040ec87a2870b 0xd1a0ecc85d02c6)) (q (w 0xb4c232840904c6 0x26cc4d88e0f1d0a 0x1192131c10f0532 0xd1e0878e0f1f12) (w 0xe8e087893105a1 0x31121d5c57d1eb9 0x376c70743e585b6 0x24f2200c57d0af6))) (q (q (w 0xcfc16a84011852 0x10fc16d8c35128e 0x250c47e8619021e 0xe8e1d182990046) (w 0x3b7403780e51f6d 0x294220fc77f1c06 0x1dcc4de8edd18f2 0x107c70787b50f5a)) (q (w 0x13cc0ef81e303c2 0xcfc40782d509f2 0x4b220fc10f087e 0x3742226c06f01ca) (w 0xa7c30c82c918f2 0x29a4354448d8542 0x24ec2f686110ade 0xf6c1bc83812036))))) (q (q (q (q (w 0x13143c884df08aa 0x10e45fa89a115da 0x1dc510870d1626 0x2f643ab875b0732) (w 0x24f40f18bd11832 0x18a433586691b1e 0x10fc35c8911127e 0x43c0928095128a)) (q (w 0x406a27ec0231286 0x125c35184c90bda 0x2bb43c884df07b6 0x1c345898bf51342) (w 0x2f643ad839900ee 0x24fc0f18bd11832 0x250c31b86b91222 0x180608781250046))) (q (q (w 0x1dc50580d711b5 0x2d5c1258e592036 0x14c428786110d4a 0x36a473685e709be) (w 0x13f4300893d1586 0x239445e88991262 0x8c4a186370d72 0x76203bc125128e)) (q (w 0x49404a89450216 0x1de03b887b1132 0x35420ecc0951299 0x3afc285854514e6) (w 0x68c34a862b0b9a 0x2de4268817f0347 0x5fe35e81d90906 0x153c0d484351d7d)))) (q (q (q (w 0x1af45bc84d102fe 0x27da0bfc1d90906 0x14dc4e58183019e 0xea46a840cf8906) (w 0x1a3431580cf05fa 0x2de426883f107e6 0x33e1e484830d7a 0x39c450855512f5)) (q (w 0x151443284df0a1a 0x1af424184d1204e 0xca4482830303b2 0x3afc2858a968307) (w 0x2de42688183019e 0x5fc0ec84830d7a 0x1af42418b790346 0x1762067c1d909a2))) (q (q (w 0x18ac31083c905fa 0xd146a488c682ff 0x228453783030307 0x198c4bd817f09be) (w 0x4da0bfc1d90caa 0x233453783231032 0x5fc06789771d4a 0x5fe2858922826f)) (q (w 0x13445bc81371d7e 0x3afa09bc6bf03b2 0x68e2688435150e 0x68c3328f69064d) (w 0x33c4bb86bf0a96 0x171c50341a389a2 0x6a61938ccb13f2 0x4dc35f88cd0a82))))))) (q (q (q (q (q (q (w 0x6a2191c0cf12ee 0x1afc19181a30a62 0x23340678977026e 0xb4424682d4819f) (w 0x20a209bc005067e 0xb7432741a38622 0x103c2a641a9804a 0x15241f7854c8647)) (q (w 0x38465d88a88753 0xfc669d898d067e 0x103e07587f71679 0xfc443681a90532) (w 0x34ec4c6863b067e 0x1f020d4c4831112 0x22221f8c43f141e 0x103e14c8199081e))) (q (q (w 0x12361a787f70dc1 0x3a6227eceff1151 0x1d644aa4555887e 0x18967e788f48c03) (w 0x37941f883b90259 0x21b42ca896f1f3e 0x10fc3e087b50e1e 0x37d46148979128a)) (q (w 0x255447a851b0c4a 0x24321dcced70c02 0xee41fc82db09fa 0x1e458b43b991ea) (w 0x2d1445443f1867a 0x3a844bc460180f2 0x3a32312c3b90b3a 0x21b2313c5890bba)))) (q (q (q (w 0xee431284890c02 0x18962d183b88c03 0x25e4323cbc91471 0x263422f83b90b3a) (w 0x1806312896f0c02 0x2512312c59d12f1 0x34ec327c9550c02 0x193c0cc81a88cb3)) (q (w 0x3ac24641a98952 0x142c57884cf1112 0x6a47f78cf909be 0x193c4548659131a) (w 0x6a66c882dd121a 0x39f44248a6b0f5d 0x153c44487f7033a 0x12241dc81a9204e))) (q (q (w 0x22a432c898d069e 0x364416e890d0532 0x141c21a8af0833b 0x1224099840f0a92) (w 0x36441a782dd121a 0x193c4548659131a 0x3f4c1684133833a 0xfc62081011112)) (q (w 0x10c4578403f8532 0x14ac1f7853f007e 0x193c31d819d0266 0x364416e890d069e) (w 0x122432c898d1152 0xfc28d8df4807f 0x4ce2ce8944807f 0x25e40f18c211151))))) (q (q (q (q (w 0x21b41dc8079136a 0x34ec4c68483007e 0x37d44a2860112aa 0x175c4a2403f8a36) (w 0x2ddc3b981f8833b 0xfc01189888353 0x202420288a883f3 0x7e44b189890c8a)) (q (w 0xe7438480068773 0x363465481550afa 0x258a003c43f0222 0x4461dc81f91c7a) (w 0x6721cec5a31289 0x25e2088c8f50222 0x4e447a81110266 0x4ce1058d888223))) (q (q (w 0x258c26f84e91dcd 0x395209cc3b903f2 0x2bbc2c5898d0bba 0x26c44f28b39071a) (w 0x4e609c81f912c6 0x35c07b8d8b1111 0x106a0cec1f912c6 0x32a105c6b50bce)) (q (w 0x26441c783ad1e22 0x26c44f2870915d6 0x14943e487c71442 0x103e274843f085a) (w 0x1f2457583b10a3d 0x13a43cf8a211362 0xed45138aea8763 0x10fc1d88455075a)))) (q (q (q (w 0x46402b43b189d2 0x2aa4051815b03ba 0x84455583c708b2 0x108421183bb076a) (w 0x10fc497898117e2 0x13a41d884b30956 0x21b41dc8111128a 0x28843d881f912c6)) (q (w 0xeb472140578f5a 0x288402b8395071e 0x10fc49789810f5a 0x25141d884b30956) (w 0x13a47b981f912c6 0x263202bc1f912c6 0x7dc1fc80570b1e 0x163a02bc3b90222))) (q (q (w 0xee408881f707f2 0x2a8c08a840e8233 0x65c42482111152 0x25141d884b71112) (w 0x7e44b1892f1302 0x21b402b8119131a 0x39c0fc8bee80af 0x4e44bc405780ae)) (q (w 0x149410385950f8e 0x225410882c312de 0x2344a280f1054a 0x3e4c19f886d1ee2) (w 0xb6c2c7898d09d2 0xee402b8111004a 0x122a08ac1f912c6 0x6744364119824a)))))) (q (q (q (q (q (w 0xb6c2c7898d1f26 0xee402b8111004a 0x28b209cc1f912c6 0xb6c7a98a7b0396) (w 0x12dc1d88944833b 0x4e40ce8f151112 0xb6c2c7898d022a 0xee40888057004a)) (q (w 0x1f1202bc1f912c6 0x3052088c11f023a 0x4d446c8c8b0142 0x28468689888143) (w 0x39fa050c05712aa 0x117422b84410886 0x78c6648978822b 0x424450413583ba))) (q (q (w 0x6764c7889a8273 0x176a0fcc4051125 0x2742103c25707fa 0x3a32108c5bf097e) (w 0x162c48785dd0cae 0x20ac233838d15de 0xd8212bc0250f5a 0x119c2b387b50ce6)) (q (w 0x310c1c781bf0c36 0xf1c10e833b19fe 0x12fc71f872d0e6a 0x3640728b031e5e) (w 0x2db461e84551d86 0x240c08788f9120e 0x2ddc2ba81bf804a 0x1ed43878f7d0f6a)))) (q (q (q (w 0x77412b87db1442 0x2ddc0df4361821e 0x177432b8e8d1062 0xe34577858b121e) (w 0x941b084671e02 0x95c3ed8a210aea 0x61a0dfc10f03ba 0x3e5c48741879416)) (q (w 0xb842ce8905111a 0x203a1b0c12503ee 0xd8447e43b189d2 0xc2414f822486c3) (w 0x26c45c482d0844b 0x20c474643b99366 0xb5460c8b770af2 0xcfc087843f0802))) (q (q (w 0xe547978e108777 0x32c3af87e90b52 0x1d6c5bb8edd1062 0x1dfa1fec6570eae) (w 0x30ac12b81bf1dba 0xff416a81dd00aa 0x10fc0fb88f9071a 0x13cc27c833f021e)) (q (w 0x195c1dd8905101e 0x1563218907004a 0x32c746829f1d91 0x3b744178c7905a2) (w 0x2c4c3b5881b16ee 0xee460c87b50f5a 0x13e41dd805508ce 0x23e432b880f067e))))) (q (q (q (q (w 0x43c483843f004a 0x322202aca7110ae 0x155c44988fd037e 0x215c21f81f71b1e) (w 0x32e02a890f14e2 0x1d045b08b031f19 0xa7c1648c791736 0x7942bb87950542)) (q (w 0x6fe4de8a2103ce 0x6fc30c8f9b05a1 0x1c3c0658905072e 0x1ed43d6877316ee) (w 0x10fc01288f91c1e 0x29c442b810f120e 0x6fe2ba88ce8197 0x179c577853115c1))) (q (q (w 0x241407f888d1b52 0x1b04459838d037e 0x15602a890f0196 0x38aa065c2910519) (w 0x215a085c10b163a 0x15446f8a7106c2 0x1544dd88fe80ab 0x6fe2608a0280ab)) (q (w 0x1dc212bcb030e81 0xa4c1b188390f9a 0xa3602a890104fa 0x92148c4f11615) (w 0xb2602a8901096a 0x224c1b0c3450521 0x1544808657072f 0x24021ddc2c9004a)))) (q (q (q (w 0x195c1648055072e 0x1dec4494397921e 0xf241e984d487fb 0xeee1dd881e8803) (w 0x3f8a202c65706c1 0x1544808025096a 0x12d4492440f887e 0x121c20788fe8837)) (q (w 0x279475643bb8776 0x15448084070f8e 0x1f24129448d804a 0x14c613483c68a57) (w 0x1544808b850919 0x26f46f98eda891b 0x1fc432b882b03e2 0x363c246890e83e3))) (q (q (w 0x9f43e38bd2891b 0x137c19983cf1816 0x1ad445f85e70416 0x9447f83b1121e) (w 0xf3e02a890110ae 0xccc60f828d11bd 0x179c10580b516ca 0x240401286b5117e)) (q (w 0x240205ac2c900aa 0x195c16480551616 0x1544808b85004a 0x1b7c31480b5121e) (w 0xf3c31480b5121e 0xeec42b88fd091a 0xf3e4d1852a816b 0x8ba1fec3fd11bd)))))))) (q (q (q (q (q (q (w 0xe5c012422f816a 0xeec5e18856872f 0xfb478386a6891b 0x3bb452986130c52) (w 0x118a295c5cb1dd6 0x10dc01a83f30342 0x15401286711bbe 0x32146f98ae6806b)) (q (w 0x2ddc4de836319fe 0x1f443e487cb0ee6 0x1ecc0f38bd88343 0x328c211879116c2) (w 0x3c1c0d08ce504a6 0x3645aa852b006a 0xa3465d80d701ca 0x1ad42468893067a))) (q (q (w 0x215c47e88f9120e 0x241402a89010776 0x103c47f82c9016a 0xff41cb822f004a) (w 0x215c47e88f9120e 0x9402a89010776 0xf1c2e18e92804b 0x18dc1cb40358fe6)) (q (w 0x137c45f4025804a 0x2d61228eb880ab 0x242c46f85a511f9 0x293c20341a1804a) (w 0x4bc0838f2e845f 0xf1c3c887b30262 0x328c12989dd1966 0x942cc890a848b)))) (q (q (q (w 0x149a146c90511fa 0x12f418b82238446 0xe5e19d86d08593 0x2434059c4e90165) (w 0x20e4149860a8777 0x1a5c0d08ad30d86 0x204451488fd1202 0x9459085bd0ce2)) (q (w 0x19142ee880b137a 0x242c70580251216 0x16646bc43f3804a 0x242c5a9845506f2) (w 0x2b421fec90d004a 0x241c4f9859907b6 0x23f4012890b11f2 0x185c167869b04ce))) (q (q (w 0x204c5bb83fd0c3a 0x28a428e880b1442 0x279454988fd1022 0x242c48086451012) (w 0xcfc1f9890d004a 0x27c30a8fa087e7 0x3144fa86410aae 0x242c459859f126a)) (q (w 0x21dc48688fd004a 0xfcc25484b5096e 0xeea1f9c9010342 0x24041f988ff05e6) (w 0x242a179c0251216 0x24021ddc0251c9a 0x24320fcc3bb03f2 0x24d406287f5045e))))) (q (q (q (q (w 0x684012890b1202 0x26ba062c2f3121e 0x1414528810919fe 0x382467284030822) (w 0x241c25a8ced16b2 0x3140fc82f311f2 0x204c5bb877310ae 0x28a440589bd1442)) (q (w 0x242c48086451022 0x2a243bc43bb804a 0x240432282f3121e 0x24341f9c0251216) (w 0x8424043bb8776 0x243c31f84190152 0x3eb406284df05e6 0x861dd81f911fe))) (q (q (w 0x294403082590159 0x8477484911a7e 0x2240618fad013a 0x2340cb82931556) (w 0x100c47e842d1072 0x38245ac85270842 0xfcc48684b519da 0x1dcc51089bd1452)) (q (w 0x1914409880b1022 0x240447c890710ee 0x314179890f0342 0x242c0fc88ff0776) (w 0x100c1644021804a 0x26f451481890a4e 0x202c40883170ee6 0xfcc322890d1026)))) (q (q (q (w 0x9448580c511f2 0x864808021096e 0x18651182590dad 0x2264c781091c61) (w 0x27ca056c05b03e9 0x204c3b9849d115a 0x9448580210c8a 0x103462e8afe818b)) (q (w 0x12fc2578ad08343 0x6840fac22119da 0x279463c899d081a 0x20243b98b77137a) (w 0x191470588131016 0xcfc062890d0cae 0x9448588f9120e 0x1842062c28d0aea))) (q (q (w 0x179c1168f9b116a 0x31448786b91586 0x84012890b051a 0x960868faa8043) (w 0x3164ab8dc91949 0x31720d0c6bf1529 0x382c68b8c7f0b32 0x204c3b98c7916ee)) (q (w 0x13fc40589bd0cae 0x191440489e5133a 0x8ec11a41f9868a 0x2a4c1a583df0a4a) (w 0x28a44638cc719e6 0x2024408877313ca 0x8b61a28c7d1026 0x10c435482490c1d)))))) (q (q (q (q (q (w 0x13346a3850f0bda 0x3da42e38c57098e 0x253211ac6631182 0xc3c251428d8eea) (w 0x351a179c0eb0532 0x2221a5c4c7099a 0x22632288130ee6 0xeee284850f1a8d)) (q (w 0x37ba1efc1051b71 0xd2437243f38aae 0x2a621a4c65f053e 0x296c4d643fd8d7e) (w 0x1d4c0d48af6881f 0x10462898cb68353 0x14a231c11d1f39 0x2552029c4e90816))) (q (q (w 0x12d422b440b80ae 0x12762f381d6891b 0x288a251cc9f1add 0x254524452b9866) (w 0xf9c3be453f8eba 0x15f65bb8cb88aef 0xa41ee810d1d61 0x149c09884430882)) (q (w 0x11447138ba50256 0x204c38784b701c2 0x2044514880b1442 0x359471d40298c8a) (w 0x114601189568883 0x21f20bac37902e9 0x8c6a345a98046 0x176e011894c8baf)))) (q (q (q (w 0xada300ca291ab1 0x90e18c8eb90486 0xf8421786f90b85 0x10be050886c87c3) (w 0x14e2307c0951291 0x27e04f8dab0f02 0x184230ac78111ad 0x15062a085858b0a)) (q (w 0x52327c3051c49 0x1af44a44659870e 0xfc4b1465d812a 0x19ce50b881c8cbf) (w 0x126e336849b11a5 0x3d1a336c9e51591 0x252c4b8889f087e 0x1b860f68de28dbf))) (q (q (w 0xb82372c4d10d29 0xc543a146f98556 0x1cd604a887c8e63 0x250239fcbf716e5) (w 0x13c01047599e5e 0x133c26480148eef 0x179c3148e9e8ef3 0x82460f478b9b1e)) (q (w 0xc0c7b547a38b16 0x1ebe1b0884e8f4f 0x1ec62f4839f0b15 0x15a3e5c3611131) (w 0x1f36437809516be 0x1fd621f8f5f2085 0x2a145b787f792ae 0x384459847fb8c72))))) (q (q (q (w 0x1224437810f01ce 0x25402b8985000a 0x207e3fa89649033 0x251c3fd80211032) (w 0x3a844b247fb92ae 0x2ad41a347f58fea 0x12bc4d989b10e1a 0x2dac3a58751097e)) (q (w 0x10fc08780e7135a 0xd1e04a80570622 0x1fd63fd87f512ad 0x15b406989c10dd5) (w 0x17f411b8ba30ad6 0x155c31c8def0bd6 0x237406b8f4101a7 0xb744da8bfb03ae))) (w 0x1bae3fa88f7188a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,465562776425511267604133048210920061599763),(4,1153058408234295449),(5,1711436585126035509),(6,767548818549692457379233439750),(8,1013422626637553797),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,1474612),(17,15100485719),(18,1261048029516038151),(20,4464589500728956133401),(22,572025879266762781),(25,129659803073003585993244677),(26,8276163990502581445083038784962604),(27,55617081717386494491099270),(29,175930383761456),(30,1613965),(31,138555177050236),(37,544988887400505369),(38,572010483016966175),(39,8412530502476195242009),(41,4259907860301326860611455543664247617861812296),(42,1148554809680076895),(43,16912449623),(48,40878588655868440846612844506568409132),(50,9408852906269715611783),(53,1400633229484130312),(57,279245718563242001),(59,8301791507181768081433),(63,178283314408939000453610389508),(65,8523224521153614848135),(67,229254349078596),(68,37783396452440847967051801),(71,1117018066276122710),(73,386578382959305066761281567924922548912145),(74,2072663),(76,138551150108828),(79,9445872503453977485474),(80,138550613057660),(83,549949479865505619896733497051603668221958),(86,126455515504777),(88,9445872502352989462685),(89,572025880273756247),(90,14020097521899532681261),(94,3539065),(98,76774685314995786191913022),(99,572025878663061577),(101,102266460979345),(102,63145226128563981892316690497135018056),(103,1139537164662710374),(104,1878068121400131637),(105,42706500276386894377037536509604110484),(106,7748474768760792842387),(109,69823015329812),(116,262463237744553761983627837444),(119,26296571781038489540403204),(122,671075930386694168),(126,1040457420152053892),(127,9408879932815751585954),(129,14647012049144898576388),(133,3210102802479893913608),(136,9298127371192272715900),(138,102762605791361157845647366),(140,123159866687513),(144,14314894102872073764880),(145,1153060608063275196),(147,1121523315238051993),(148,15302197369),(153,74357461319992925412982918),(154,9408974510600371904551),(155,7708108024709214460612604483256324),(156,126450682503191),(160,572017632325795871),(162,238052790648870),(165,1335320),(166,10404368998033204142103),(170,66526292525078),(172,126454307168284),(173,1842008535035191302),(174,572013783833526319),(175,8449626707038980866180),(176,98966516072469),(178,11363649242107861958661),(179,2150158271677774314972788484948017),(180,9445881522749269713084),(181,1139536614907412668),(182,85837127758382136922685460),(186,129757740572709),(187,9445872500154973249752),(188,8191327264457945718919),(189,7563957791726800871560),(190,4685968444013859700798),(191,9445746396616225120463),(193,572024229194072095),(195,4462603062724418952531278229119116),(196,1711436584253612092),(200,6789163017631221293095),(206,175936222445628),(207,175938907127868),(208,1139541562978214096),(209,68727597416501),(210,1945624866401779772),(211,139103523487844),(212,1950092727538851881),(214,135255434117283),(215,762601289780520574314646487046),(216,15369609379),(219,3025594820001578426373),(221,71946615459846855299177081501678682152),(222,1135030266232406171),(223,69827377365021),(224,10773348927599370633253),(225,10773348923201055662084),(231,186925366124611),(234,810742502202318980),(235,1121527164602982526),(236,139103657705574),(237,1026919682631049348),(244,9445746397716004708497),(248,8195041780333374388784708526506060),(249,139646433271849),(250,940872212884406588089393758267),(252,4686036011203215040543),(253,20871348255),(254,1144052852139499615),(255,125359358943328),(256,89462466222551896017911816),(257,1842126183651811336),(259,138554371768461),(261,1148554809680838753),(263,6936791021115222950025),(264,4612235513112767864905),(273,63145470000283397004509128841547497532),(274,68723637968918),(276,381137354596059771688469309066820316241938),(277,1445707163271413785),(278,933445177480538992481072070687),(279,68727597703262),(280,1139548159779184797),(281,1026938370905522249),(282,77380661434350473959882838),(283,102266259734690),(289,114859316629765052390809620),(290,871594416375427370498096619545),(291,1153061158020030629),(292,105016045478050),(293,140753461969069),(294,1148554809681125592),(295,1153060607526084765),(297,193520556679241),(298,1153035866635477154),(299,262463237744553761984097722374),(305,562164084371668669231604741025379803037721),(306,66498484090639526938230929),(308,1842126184121909273),(309,77078282337941328869294242),(310,1261074419674193925),(313,14942322109752514502662),(314,170428396429334),(315,77380661434359819607441570),(316,16040190086),(326,9408979005958091751510),(328,4686022487209253781535),(330,6896247072505958594025084380438549),(334,51177427936563469212387987540404125700),(339,127008962699471),(340,11363433067675876753413),(342,124809201172684),(356,7708187255893969360900892949757981),(357,1148557008704381135),(363,95668787273862),(370,136351858229289),(371,123152215310377),(372,9187519006129992007815),(373,32038674262801896899411984),(375,126941712344346214680379418),(377,34088417624093),(381,3449113),(382,1130525566757953671),(383,175926021529617),(397,8389042205),(401,633902377437149884406499500192),(403,15436906617),(406,860291444757594268),(407,1121520012541624372),(408,69827176546364),(419,3911169158622004813849),(420,1878070867628875802),(421,9335065932723589333078),(424,14093884489946221633567),(425,9445881522749001416890),(426,2080959),(427,9445881514501254799550),(428,9150157086440144248924),(432,572024229395660831),(435,1026943866785833001),(436,609138439122577824249130844292),(437,32039855025574245369946130),(438,3911083585281550499844),(439,216060880781411),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(450,8781713155606768705717),(452,13691822212),(453,15302434948),(459,1751958533391728684),(462,138546787426345),(464,67628085788694),(465,11437994728530651971609),(467,1139540463332327612),(468,9445746397715736666272),(469,56830784582205615704541266522553860100),(471,208915598762037),(472,572025878663061529),(473,15302156409),(476,1860034479557951510),(477,9408852910117939150934),(479,1139530566855147724),(481,1153061706299728048),(482,1396185709312122905),(483,15053020595190753755202),(485,923326993851793540),(487,563005485268705353),(488,932334193106534532),(490,83569662042136),(491,986377388634980484),(492,119860593524899),(495,421967749342159459622477478531062644793348),(496,32946918298147842523758608),(497,279256163923689480),(498,1121523315305259177),(501,126034501605920164077404172),(504,3468379739159903068185),(505,127008962420909),(508,9298280511169976664088),(510,9335065933273479381197),(512,138553499295951),(514,572025878663102495),(515,193522435891294),(517,16913186940),(519,66524480446489),(520,9408956492909435781240),(521,139653010940109),(522,125354527105048),(523,74357756490422700509298822),(525,1531292599292977220),(527,3456788389986304574258016866180430794550616082),(535,138550612819992),(541,1148557009174118615),(544,7140250064340820585500927364112404),(546,1540282755714834454),(547,1144052852273717341),(550,1261030437330010117),(551,119861130453138),(552,1144038014772559993),(553,15385615950512541573141),(560,767597181818255697933941399602),(561,74357239927539943622254739),(565,66522131382292),(566,5192913424614001442187910292619424),(570,68723637919766),(572,999917878962077846),(575,1387154318519672857),(582,1531292599292936212),(586,13909885432916423139390),(587,9408852909568585605265),(588,124830667713750492433276953),(589,75264155698218545339392178),(590,1148554809681158270),(592,968373436022988947),(593,2576128492272046993798199070875652),(594,76776087812551869449257115),(595,1144040764491153529),(604,1585335794821341257),(610,14610384314611744227394),(619,1008928926910218396),(620,138553499295900),(622,1585320401457192977),(629,92367500075048),(638,138546787033113),(641,2555846082366163931527589801771038),(642,2555846082063747991168796903096350),(650,123160269340877),(652,1139547611433017560),(654,12987079838376689000521),(661,2576140869556192473976843096408108),(662,140754200232151),(663,1139548160517742812),(664,693278461854797997441634811929),(666,14906410421716353761321),(668,1153060609606852828),(670,140204712845519),(671,139104932528254),(672,5192905996973765716395461814198433),(673,21475229727),(682,1531279404482240532),(684,15436906723),(692,53332488675359),(696,139103590449315),(699,4021840607618468773892),(702,238049837957142),(705,16912449599),(706,77380329325404252356083897),(709,130857387475110),(711,17114800312),(712,633902378211985201343145492646),(724,1013427574372507676),(725,1585335794821341201),(730,1787965339506745350),(731,1819512527667970077),(732,63475284052849770200481939),(733,1531393204606640157),(737,1639370194458083372),(738,77380661308244735987212496),(744,15436030053),(747,8302016735549635264633),(748,609136020754362200886062203014),(749,1035951623715627110),(754,1648378493358686254),(760,1076474122878681250),(764,3394592762865064812564),(765,26296830039966268799524884),(767,125358687854678),(768,1932114065640620063),(771,169328347742233),(775,139103255052384),(778,9445872513349716844712),(783,1927607717301207090),(786,1135033558256656425),(787,115461492611737121161470074),(803,1148554809681158358),(805,127008962617540),(807,169328750534681),(812,1031444175261311109),(813,208915598770235),(814,1157564209166991456),(815,138555176222816),(816,140204712960220),(822,15238019481027998384215),(823,631423777459952433327488295118),(825,1391681012522385461),(831,9482766002593493065876),(833,139104932913368),(835,1387141674538803220),(846,113945944534679554886189109),(848,756658070088245288),(852,1153061708313116862),(853,14093884498192089202719),(854,1842030525804879918),(866,1751936540138848260),(867,1396185706023608345),(868,1769950938648330244),(869,1031448573240713380),(870,391839557940879368),(871,279249566853939220),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,9076870067985174610088),(876,1878069772278399068),(877,117656267702335),(878,1769972931565568044),(879,9371972927815626293273),(880,1148544911861473449),(881,153934379556871),(882,9445872506202488275101),(883,15238051006225121468441),(885,628948804112612847548097347605),(886,3318029),(887,8120664112),(888,77380587615850080906035388),(889,3350799),(890,3481873),(891,65289927187903518518485139),(892,101716101103669),(893,1445708811263516697),(894,1153060608197230779),(896,3252503),(897,194070312296477),(900,1531277205123473481),(902,3514649),(903,3547417),(904,3186971),(906,3318043),(907,3350811),(908,3416349),(909,1148557009912316094),(910,3514653),(911,3547421),(912,3383583),(913,250092300902470025000429789206),(914,139104932790487),(915,3547423),(917,3252517),(919,3186983),(920,15089999660526044921902),(921,3252519),(922,139102583488540),(924,139103590449316),(925,14499618272979467206722),(926,238054266839062),(927,1139536064412975190),(928,1819512527466643500),(929,1842030525603495980),(930,125351238377502),(932,170428396429350),(934,1878038431565905940),(935,9298275991627162361906),(937,3547445),(938,563016481123303444),(940,17614096576439003086086871208796790790),(942,139104933036216),(943,14942340130748496445506),(944,1153060606586691772),(945,170426852696089),(946,307041168527758110209454997532),(948,80273342496875),(953,3547457),(954,140204712976574),(955,8412152194057900466201),(956,1013431426018943109),(957,309517049934562005756997263385),(958,32946918275626545650696196),(959,262474119257666047147497807878),(960,139103724937437),(961,125352446582884),(963,1441321209106374676),(964,9445804952206936891567),(965,1153061709051388094),(966,391846156487090201),(967,10939777145),(968,14610298737421724516418),(969,3252585),(970,1878068121400131634),(971,1945622115810689074),(972,3318097),(973,262470492148165809933201719312),(974,3318111),(976,83571407249432),(977,77380034145959580081266857),(979,6973553876831069184024),(981,572017632124321840),(983,5608382222637099352088),(984,127008023109798),(985,14647043593583743614985),(987,756685010740740136),(988,1026900988382969956),(989,1711436585126035507),(990,139103590449189),(991,8302007728900203028615),(992,12618036865013211799574),(993,729663412976517192),(994,1134987379439861884),(997,572024229395660872),(998,9371630605863555358773),(999,1143994578694602878),(1001,963850593599782998),(1002,1035908187637710950),(1003,684627416702812184),(1004,1008886589873487968),(1005,3416421),(1006,3481957),(1007,17614238573113873849913672600012554271),(1008,3449191),(1009,127008962543780),(1011,80273342496840),(1018,9372067512759623164030),(1019,139652339056737),(1022,15301812265),(1023,227056332455986),(1024,262463237855265752722989793286),(1025,1117012568181407864),(1026,684613669652701208),(1027,238050911698966),(1030,572025880273846364),(1031,572025878461734937),(1034,14094443002825301549118),(1035,1153052361860325581),(1038,1711436586065690677),(1039,139653010145367),(1043,9445881522749001547966),(1050,725163654659670032),(1053,8302025743848535490655),(1061,563000534983155732),(1064,13691822245),(1065,140204712960188),(1068,1157556511243518116),(1069,69827109027871),(1076,981897982155882520),(1081,1139534415682314385),(1084,1139548160517439581),(1094,140204444541112),(1095,2150173131189928875084353894891550),(1099,80273342496798),(1110,139103322087600),(1112,9445746397715736240273),(1115,71939609662750368669941926),(1116,572023676686557213),(1117,1148541614803321039),(1119,1148554809681100897),(1121,1121527164602957921),(1123,175930383761439),(1124,21475328059),(1128,1153061708178972848),(1129,9224493560170953719986),(1131,9445872513349582553256),(1137,139653278580805),(1144,1711436586065633325),(1149,170430141210655),(1156,945862663279975253389777682526),(1161,139653278580857),(1163,8120999966),(1165,15301812254),(1167,299613528476531288643668746262),(1171,1261048029516038161),(1172,269899643983874462139260510214),(1174,1116972980930379896),(1176,589887),(1192,1387164214124453908),(1199,1117018059967111209),(1205,115460939060763134205345854),(1210,139653412798585),(1215,126458870571104),(1217,1387137825308483604),(1219,63473212971790566438557358302467293212),(1223,21475328031),(1224,12618036868861838114889),(1225,12618036870511105556559),(1226,2892057),(1227,414368550791331860),(1228,1148557009711014095),(1229,6936804533563372576901),(1230,1720444885033271358),(1232,188022797295638),(1233,229256563826765),(1234,1720444882952806462),(1236,1148556458747240655),(1237,1387141674136125465),(1238,169328817643545),(1240,3383639),(1241,3383607),(1242,140754200355032),(1243,279252315633008660),(1244,34088417435670),(1245,16711950551),(1246,3416445),(1247,4612235510914550038588),(1249,14361501719),(1252,1396185707030241305),(1254,126454038077464),(1255,227057674731542),(1256,37783433354955438108065865),(1257,9150274186628532469809),(1258,140203236565190),(1259,170428463489046),(1261,1148557009912430812),(1262,1585320400450560031),(1263,9408839395470833500310),(1264,210015244755038),(1265,391851654515171353),(1266,3383679),(1267,4686035998008136097852),(1268,262463237855265752722788368388),(1269,69823657410009289765077124),(1270,47833453838367),(1272,1589823998802698269),(1277,977365239832772680),(1278,977347096280104984),(1279,1396185711593791535),(1280,1396185707030372393),(1282,186923150901267),(1284,1116961435118477399),(1285,860284847150874779),(1286,210562987049040),(1289,1148557009912176828),(1290,140204713124056),(1292,51509735027119074365772026651791638532),(1293,977365238222078024),(1294,1148555359436914878),(1296,3416405),(1297,4095636594410358423596),(1298,139103590695108),(1300,3514721),(1301,436900847075967036),(1303,30527664611779644701933609),(1304,3449173),(1305,77682671420237203461447816),(1306,833250051756556328),(1307,1153061709319864508),(1308,1148544913942167758),(1309,210015244730462),(1310,47833588080665),(1311,1139547610426384600),(1312,1116971880478351369),(1313,2629943),(1314,1112492474403037332),(1315,169328347742228),(1316,136905774579798),(1317,1153060608197492924),(1319,2891897),(1320,262470492037476332793191841836),(1321,1564845),(1322,1531292599292977172),(1323,846777897163399315),(1324,1144040764491153481),(1326,66524010545172),(1327,139104932790456),(1328,572025880273715260),(1329,1153060608197550268),(1330,21476401329),(1331,23689936944),(1333,3416373),(1334,1153060607593390268),(1335,1153060606586618013),(1338,2213847999418284015624),(1339,977365239832690760),(1340,436899746759082004),(1341,1040432680737775752),(1342,572024230267830320),(1343,3514709),(1344,140204713124024),(1345,1134990675491397656),(1346,1153058410314768553),(1349,3449209),(1350,2629753),(1351,279252317310787604),(1353,1720444883154198590),(1357,9445854497301470036120),(1358,186921540542484),(1359,1157556511377760452),(1360,14906410433264178659372),(1363,140204443983974),(1366,1540298698364862486),(1367,1720444885033295959),(1368,1031448571898405013),(1369,4686035995257209241638),(1371,1878069772278186061),(1372,170432825540646),(1373,1441185969176182829),(1374,32988905914399),(1375,69823015305254),(1376,25568985148),(1377,140203236532443),(1378,1711554783766782029),(1379,9076816018191838306482),(1381,1157562003633438744),(1382,1261048029516054545),(1383,10201063448),(1384,274854729019115366590001463342),(1385,1585320401322975249),(1386,175930249445405),(1387,17114800344),(1388,3449175),(1389,572025877991907401),(1390,1724930340168548422),(1391,175930383663135),(1393,139103724937379),(1394,9445881522749001547998),(1395,8539156908491013206533252122353686),(1396,1724948482110046239),(1399,140203236311206),(1400,1135026966690889852),(1401,1139514621721690274),(1402,8707894651362471149736),(1403,169328817643556),(1404,29058646064),(1405,10330568534579856269337),(1406,186923151294515),(1407,21475876912),(1408,1139536614974398628),(1409,1823994134646661126),(1410,170428463489062),(1411,1139514621251829917),(1412,13825794191),(1413,4686022487209388245054),(1414,127008962273404),(1415,1108012515215138985),(1416,1153051262079803537),(1417,3514711),(1418,752135224309235720),(1421,756674562896945192),(1423,30528845325008547973685277),(1424,1711437685778645084),(1425,170432825565222),(1426,15053020599040051101762),(1427,9335160511064878801074),(1428,4685689184548448026632),(1429,169333179719705),(1430,126452360855639),(1431,9335174033409303806120),(1433,9335174023513095176360),(1434,436893148883689492),(1435,1387177408264028180),(1436,188022797295686),(1437,572025879535558750),(1438,279256165802983444),(1439,123159866179671),(1440,9445868003702574022860),(1441,139102583455768),(1443,1148555905367113890),(1444,563017030878871612),(1445,69827377405990),(1446,3210102804130436554759),(1447,76473265944715673285705885),(1448,8781663611061588770958),(1449,1531279404817858633),(1452,14021056788620162900045),(1453,69219341839931097863897180),(1454,14021056788618216439828),(1455,68725986730009),(1456,1787965337157812228),(1457,186926976696388),(1459,47833453666329),(1460,1153058408905384089),(1461,68725651185689),(1464,8486258926477447151656),(1465,139102583586856),(1466,9445868003702573760684),(1467,3547447),(1468,9445872500154771898583),(1469,1261048030589820948),(1470,15033172031),(1471,1153061709118496958),(1472,175930383654953),(1473,572025878663061574),(1475,170427859386390),(1477,391846156487090196),(1478,15238541898582558539814),(1479,208924121587804),(1480,15301386245),(1481,1711498158918287452),(1482,9445872497402972487837),(1483,34088081997846),(1485,1783483730447679532),(1486,3726679202635618394132),(1487,77379554481079015601078406),(1488,141303955308668),(1489,851279847053607069),(1490,193520556818461),(1491,1711436584052219964),(1492,14021056788618216505404),(1493,1878069770264805436),(1494,153940822007828),(1495,139653278924926),(1496,106394917931039572162781278),(1497,175936893616188),(1498,139103590695076),(1499,2531609),(1500,169883069726758),(1501,1387137825643986969),(1502,69822545387545),(1503,562997784123482134),(1504,1139547610896007344),(1506,1396239036230049830),(1507,8117414155484079988869),(1508,1148554809681158351),(1509,756683907134595081),(1510,3579082725447514095624),(1511,9445872502354264948909),(1512,11437445230549153341465),(1514,139104932913336),(1515,20892801507336),(1516,279244069295800328),(1517,53332153073695),(1518,9298122869237550063666),(1519,270242367599198216),(1520,69827377725500),(1521,1261037034399662085),(1522,68723637919782),(1523,9076870067985174937806),(1524,229256563433501),(1525,860220517733777428),(1526,136347495751721),(1529,1441255795882713128),(1532,9371909852130196578344),(1533,139653278580777),(1534,1711436585126035485),(1535,4686035992509906411542),(1536,170427859386399),(1537,136354877866025),(1538,1134992876326625373),(1540,1878069770600349756),(1541,1860038328989499417),(1542,139104865665144),(1543,8523538463),(1544,1108009767241474203),(1545,68723033817119),(1546,138553901154425),(1547,175925887311889),(1548,391851654649266201),(1549,68725315641373),(1550,1121531561642467481),(1551,140753461944496),(1552,571978045477560328),(1553,8523404687681248616600),(1554,58488567378209363114513462012817031212),(1555,479138343962291101425352960164701283926060),(1556,136904701649080),(1557,1121523316177813670),(1558,74357239909522245437104278),(1559,1010191112170163810792387452994),(1560,79167588868105),(1561,314470321470415540720478142508),(1563,7969822193993922060423),(1564,3800443658183540654100),(1565,309517049676330112222436499502),(1567,9445746394417134690464),(1568,77379554476576516559077533),(1569,93702598165043754723098630),(1570,136904701575352),(1571,136904298922168),(1572,125909249695949),(1573,9445881522747726225598),(1574,1026906485068210204),(1575,136904701649049),(1576,83571004727320),(1577,69827377684511),(1578,15436029993),(1579,1153060609606852796),(1580,126458199326803),(1581,1108012517093875847),(1583,1022420481855627428),(1584,1022418282630906004),(1585,170432825565206),(1587,8449437547608159789189),(1589,15385147558008279416877),(1590,8301827554674377588872),(1591,1139540462862303355),(1592,1711437685778513980),(1593,1108009767241400443),(1594,126454038732824),(1595,12544155305428878786569),(1596,14020966716627682312237),(1597,1720444885033402430),(1598,8120680496),(1599,69827108929567),(1600,77380661402821425928437922),(1601,138548934672445),(1603,77380587570812985120424005),(1604,170430141087775),(1605,138553766936697),(1606,68727597162525),(1607,1697904893777821703),(1608,210015244501051),(1609,12544240884267293581337),(1610,436893148883689497),(1611,154487558275092),(1612,414368550791315464),(1613,436886549196644360),(1614,1878038432035807252),(1615,1787965337627713540),(1616,93702081476065156072153110),(1617,193520556793887),(1618,4686035998008270356542),(1619,69825498669118),(1621,170428463259667),(1622,186923487027268),(1623,193522570109019),(1624,1148557008100319422),(1625,153933708468243),(1626,4685909895569302077460),(1629,414365252659126292),(1630,16643981375),(1631,1396239036230328358),(1632,136347965653055),(1633,1116962534630105183),(1634,9187325324955051303060),(1636,140203236565158),(1637,15436415097),(1638,8486074297586368815133),(1639,9408947493957323702462),(1640,572010484359102495),(1641,1720545490481061935),(1642,1139547608681193629),(1644,139104932896952),(1645,1261048030589820950),(1646,10330568534579856220180),(1647,3137817),(1648,68723033759766),(1649,1589840493758890006),(1650,193522435891280),(1651,208924121587772),(1652,208915598762076),(1653,4990044759108739292304481195294855),(1654,208915598639163),(1655,1720444884831576111),(1656,51682885410847),(1658,1008898682286506057),(1659,1531274456344371271),(1661,1139542110049312935),(1662,279256163923705876),(1663,170427591024662),(1664,1711436584051941421),(1665,153934379556869),(1666,841831266974935051541877407748),(1667,66522131365896),(1668,1148544913673683120),(1669,214020291254243630300654520572190951052600703864324100),(1670,136903627546777),(1671,123156577427552),(1672,125359359328352),(1673,21476384830),(1674,14094897809210108289103),(1675,175930384293947),(1676,609131789255712101704511144070),(1677,175930249535519),(1678,9335119979764321132676),(1679,139649251532840),(1680,1026940575633997924),(1682,6973625934425107111976),(1683,136347965653079),(1684,1585320401322975301),(1685,9408947493956987895931),(1686,14093884496543492988990),(1687,53171695959888906963146080612499423273),(1688,572017632392921147),(1689,140204444541157),(1690,140204712886460),(1691,139104932896956),(1692,269902968788186869195566759980),(1693,140204444491991),(1694,563017031751573564),(1696,76473007717336732327542916),(1697,1819512527466668073),(1698,1396185707030298655),(1699,981902380337037398),(1701,1878038432035807257),(1702,1711471770773463132),(1703,136347495735337),(1705,29058646076),(1706,572024229194088508),(1707,186923151482948),(1708,1585336894333091871),(1709,1860056472475123774),(1710,9335169515514481582200),(1711,1139540462862303419),(1712,1139547611433017559),(1713,462804790350093479192495440965841130143748),(1715,126450615779369),(1716,572025878327312444),(1717,8301827550826086908040),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1720,193520556679185),(1721,995332902722109448),(1722,1589840494832894014),(1723,4685909895567288541209),(1725,1585335794821480477),(1726,6936804533563708219540),(1727,3579091732646768836616),(1728,8523395679381877997718),(1729,69827377766429),(1730,571990141582049302),(1731,139103724937380),(1732,9076838540037124849798),(1735,140204444541154),(1737,66526292525081),(1738,1139536614974202029),(1739,66498484090639526938181777),(1740,140204444491992),(1741,963817601807622152),(1742,117654522871849),(1743,572017632325533727),(1744,1035945568818085929),(1745,175925014814737),(1746,1531292598285869081),(1747,66526963810396),(1748,140204444541144),(1749,9335183031808640229538),(1750,170427658002457),(1751,170429872594969),(1752,1116958680835891208),(1755,170431214927919),(1756,421967749342159459622477478531062644752388),(1757,7674638256168252850309),(1758,175930249420817),(1760,1711498158918041660),(1761,194069976522757),(1762,3407993),(1765,1531279404817391621),(1766,12545173129389287055380),(1767,131407076188294),(1769,1153058408234418329),(1770,21475876924),(1771,1148557009911980201),(1772,114859317089171251877290004),(1774,125907840303268),(1775,1153047412648550576),(1776,1076430136238653488),(1778,1135006072345427989),(1779,37782842991578435641458692),(1780,9445746397714998100125),(1781,7969822190145161560199),(1782,9335178527112722612397),(1783,125909249466541),(1784,140754200355000),(1787,129757876101284),(1788,767606847874518218509843103762),(1789,999917878961578119),(1790,572025878327296031),(1791,129757876101316),(1792,1121527164602982497),(1794,1531279404817784852),(1795,14020966716625669029933),(1796,1711543788650594349),(1797,572025880273862718),(1798,1639370194458026028),(1799,1540278906820018201),(1800,1062184593451138331420399943700),(1801,1153058408234393753),(1802,1026938369697562697),(1803,1148544913740849359),(1804,572024229797994543),(1805,170982581944430),(1806,8120557590),(1808,2576128491667288936085707345477676),(1809,125909249327253),(1811,1531277204183556121),(1812,169328817643540),(1814,169876224393236),(1815,436886549196644374),(1817,69827377463325),(1818,69825498636310),(1819,13134568224772871233572),(1820,126451957702686),(1821,841883855432596268745192841236),(1824,262470492037476332792856092678),(1827,68727597703235),(1829,436899747228958751),(1831,77380587633863380306436277),(1832,130855843766437),(1833,1139547610023649464),(1835,279256165802811417),(1837,4832272409),(1838,1008926177124515936),(1839,1121527164602982598),(1841,9335047910074916995096),(1842,1819630178432155689),(1843,1153060608197394608),(1844,140203236565127),(1845,8449455562006065258644),(1846,1153061709118496990),(1847,175930249560117),(1848,1040455773166313607),(1849,119687567288493311217205314),(1850,1121523315909140633),(1851,66526628167748),(1852,1648378493358686257),(1853,1387141674136125469),(1854,169328347856925),(1855,32039854985041848588976134),(1856,1022421581635739802),(1857,222108462866476),(1858,1396163717401845785),(1859,11363757328498919055401),(1860,4685909895569301823513),(1861,136904298659993),(1862,210015244730478),(1863,841883855432555728651830894612),(1864,1108016365720846471),(1865,208915598770267),(1866,1697925785169985596),(1867,1396172513494868009),(1868,1531279404146696212),(1869,1261037034399776776),(1870,563016479982411848),(1872,136904701649112),(1873,572025878327058461),(1874,9445872513899338244253),(1875,103374594950228147397926934),(1876,136904701649111),(1877,815249400095998013),(1879,12130544221903226470881691335905116169),(1881,1112492474403037348),(1883,153933305774099),(1885,170428463538214),(1886,14093884496543895789647),(1887,1035947774888738918),(1888,15385039461172331847705),(1889,1531292599561445449),(1890,32947139744644019507281964),(1891,210015244632123),(1893,1711436586065690701),(1894,572025878662783007),(1895,68727597301805),(1896,1711436585125765173),(1900,262474118076930293647676858374),(1901,1819524075560099884),(1902,1878069772278227021),(1905,68916667739741308687400985),(1906,1878056576125386825),(1912,981897982156013608),(1913,9445881522747390468275),(1914,114859316620739711664037924),(1916,1819512527668027438),(1917,756690507694317608),(1918,1008905282778824725),(1919,3557023769),(1920,1540278906820042759),(1922,98966516727829),(1925,1040457421158785193),(1926,1261055726500126740),(1929,14315123785353289572356),(1930,6789217066326523355284),(1931,20669964317),(1932,77380587633858429484122274),(1933,6678405983748827086872),(1934,1396149972701159471),(1935,563005482919698473),(1937,1013431426018992285),(1939,8412372896833289904169),(1941,1139548706112372898),(1942,10330505473189956755478),(1944,3726634156191836741652),(1945,56494339979130904604181674308669743110),(1946,14094753694022032130095),(1947,8486159873128128094281),(1948,14906410421716085211177),(1949,93098061459254595310264324),(1950,227057674961006),(1951,1116978479696379925),(1952,1144000077460652053),(1953,7896021699202881994838),(1954,1008892088639291413),(1956,828758550046359685),(1958,1108012517094187174),(1959,9150598491985956544632),(1960,123151745196057),(1962,15385147558008749203492),(1963,9335169517714511872120),(1964,1117019159478968393),(1965,9445795929614452129967),(1967,1143983581094977623),(1969,770030744659466982855438155796),(1970,1396252231980171289),(1971,136347495620631),(1972,1139548160047980764),(1974,262470492037476332790977044486),(1975,139653412798505),(1979,55617266207344130883035289),(1981,76473007690298641351983261),(1983,1139511872942481555),(1984,463918595878305799),(1985,47833319448601),(1986,9076838540037124849815),(1987,1112515014391406756),(1989,68727597342756),(1991,123153825923159),(1992,106397868775004646683508752),(1993,69825498636313),(1994,1013431426018943123),(1996,14093884496541143916583),(1998,9076811514592278274198),(1999,1153058409173917865),(2004,114861382656092462492909644),(2007,9187455948036412702888),(2008,69824827269145),(2009,71946493676245762537683182017566621702),(2012,4686035992509906747417),(2013,537304365056854306947586474056),(2015,126455716831366),(2019,238051180036143),(2020,309517049787010571166598676524),(2023,136904298537113),(2027,1148554809211273368),(2032,139654620708951),(2035,139105067114660),(2045,1004386285626236952),(2048,4848067889464883355353859535077400),(2050,1121523316176773159),(2054,1950091627557322772),(2055,1153060607593504956),(2056,1116978477548707933),(2059,1076487319165960318),(2066,9372062948129247821877),(2068,125351238369321),(2071,1153051260939264175),(2072,8486074287140672864309),(2075,1117019159478738985),(2078,414378999977025556),(2080,1139547610426024089),(2081,9371513496329989578834),(2084,1035953268821925912),(2086,1878056575454224404),(2092,1035911482078208024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752866 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x383c23082a106d5 0x28844d8849908b2 0x3d8c3838705095e 0x155c3758cdd0bf2) (w 0x18e44a38bfb0ab6 0x15c21f8985000a 0x43c3fa88f7012a 0x311416e886f12ae)) (q (w 0x192c80b81d68543 0x22aa230c37911c6 0x10fc4a380790216 0x12663fa88f712ae) (w 0x1c1c510843f19ed 0x1bcc05386cc8dd7 0x12bc1e3875f0a06 0x15c00286eb097e))) (q (q (w 0xe3c03c810f012a 0x1dc43828721072a 0x1152053c9850e1a 0x1b364ab843f08c2) (w 0x1e408780a7025d 0x255c4a387f511ee 0x49424c848b0a36 0x12441b540a78542)) (q (w 0x2d8426284550d9a 0x28842268cdd01b2 0x26843da87ad0e1e 0x251c1c78395014e) (w 0x2614002810f0932 0x255c04a8057087e 0x207a053c7f511ee 0xa84053886f0912)))) (q (q (q (w 0x12bc13140a792ae 0x17e438281b5097e 0x10fc0028f2d0bf6 0x39c087809500ae) (w 0x15d443787cd068e 0x29c0108957130a 0x2cda053c7f511ee 0x295402b42638532)) (q (w 0x6f40c042a1812a 0x6f61c4815e8303 0x29c3fb8c4f12c9 0xac40d98858814f) (w 0x21bc24389b50622 0x75c2ab8299014e 0x32621c7c1f312e2 0xde44dd8965096a))) (q (q (w 0x1e430381b30fc6 0x251c053838f01ce 0x2ea21c7c1f312e2 0x17f46ff831106f2) (w 0x75c4378487136a 0x29c4dd8965096a 0x29c4dd896516be 0x1d4453f81f312e2)) (q (w 0x7ce1c78753104a 0x2ebc1c7c6bb0c29 0x7ce0fb81f3131a 0x22aa0cfc76d033d) (w 0x49c24cc86f1dfe 0x7ce0f988f7014e 0x17e61bc8dff11c5 0x29a2fdc1ed1e99))))) (q (q (q (q (w 0x343405346cd9d52 0x22aa375c1f30042 0x2e8c69b898d0ef6 0x261446e80050bd6) (w 0x21bc02781d7128e 0x84053845f0dd6 0x1bce366896503e6 0x35c10c80691931)) (q (w 0x18c42c582c10c06 0x1f3c0f78e71074a 0x67a390c99b14ae 0x29c39083031812) (w 0x12d416d86eb10de 0x7cc0108a851742 0x259437988f70c72 0x3c2c471419f8d9a))) (q (q (w 0x1bcc47b819f06f2 0x28ca0cfc1f30042 0x2a1407e8f0b0072 0x75a07ec5570c72) (w 0x2b1c11b46f38bfa 0x37c415c85eb08c2 0x17e43f182510de6 0x23dc03c8c9b06f2)) (q (w 0x18e42ab81d701fa 0x7cc01080a711ba 0x25940cf888b128e 0x1186375886f0d9a) (w 0x108c18b81890591 0x2a1429385211742 0x1f24411804f11ee 0x1ea45108a7f0ee6)))) (q (q (q (w 0x12dc23089711926 0x1bac437819f1116 0x7cc01086cd12ca 0x117c0028639128e) (w 0x138422240a7814e 0x148c19e8a66833f 0xb265298b7483e7 0x1c344de87711c0d)) (q (w 0x892222c3150e0e 0x15a44274461866a 0x72c42c4523896a 0x189a2b4c5571c02) (w 0x2acc40d81dd13ca 0x29a2fcc65718e2 0x2b2c6f84627911a 0x1bae16d8c288d9b))) (q (q (w 0x6ea379cfcf10bd 0x1e5c3b6882b1e6a 0x10fc14c800501a2 0x6ee19f86570622) (w 0x157c2ae867315ed 0x6ee18886570376 0x278207fcffb01fd 0x131406884f91056)) (q (w 0x1f943c985f906de 0x6ec43185a70aae 0xc4407f80a70cae 0x15d43218fcf10ce) (w 0x52c0fb80050c72 0x10fc37580210532 0x314c44e40d18de6 0xb7c44680ff814e)))))) (q (q (q (q (q (w 0x34606888611292 0x13d427d83951c81 0x1467889ed1716 0x39d44a441bb8532) (w 0x34432f80951686 0xb7c063862681a3 0x34425a8e4b1132 0xd8444d436f887e)) (q (w 0x223405384c58cae 0xb7c06884b506de 0x1576028800c86df 0x1d4c6318b23056a) (w 0x157e14c833f16ee 0xb7c1b78bd50815 0x38d414a8a5486df 0x279c41583111442))) (q (q (w 0x12d421f8005155e 0x2d0c291886c852b 0x3461b7885f01a2 0x189c1b7c6570f5d) (w 0x120c43082db096a 0x1b340688d0d07ca 0x148e06882db1a1a 0x1a4423886e1160d)) (q (w 0x1abc3318a1504ee 0x1e9c09145f98c72 0x18e435d8b950bf6 0x3440a585f9014e) (w 0x12dc436884d0ce7 0x12a42918021096a 0x21844dd80d08d9b 0x157463146cd8d9a)))) (q (q (q (w 0x134638882516ee 0x1b86188833f1696 0xa64168855d059d 0x841888ac08abb) (w 0x2d4c42e46f38a46 0x11541bc8dff10c6 0x16f430b8d530f52 0xc44379800b0cf2)) (q (w 0x2b3c29180210d9a 0xad408988008de7 0x1d4c2af8c630562 0xac614c800516ee) (w 0x3602390c483147d 0x318c591810103ba 0x28a456988328f27 0x2c8c5e0875b0866))) (q (q (w 0x1ec42f481dd0412 0x1d7436685230042 0x1c84430885d0c72 0x10ce06886f310da) (w 0x1c844308e630ce5 0x3c14547467381a2 0xcfc2198673109a 0x21b429180210532)) (q (w 0x1e8c43444338de6 0x22fc29e84710a22 0x1a0c21980a70bce 0x1c84430875d0d76) (w 0x34431c86f310da 0x11b2068c0d1024e 0x155c31c85850a76 0x29a093c9b51be2))))) (q (q (q (q (w 0x363c42f84338f42 0x11b643085571376 0x18241258207030d 0x10d460f84cf0a66) (w 0x18a443486a50d46 0x363c2f389a91586 0x217a0c3c6c10c72 0x148e43084830f42)) (q (w 0x61c4278b1f1099 0x10d4199825509be 0x18a443486a50d46 0x363c2f389a91586) (w 0x27f4291885f014e 0x190c3608ea10906 0x218c430814b0c72 0x1c845a1418788da))) (q (q (w 0x29a0c3c861030e 0x17cc1ab446d867e 0x2df4244824c86af 0x21a126c18708da) (w 0x6ec3ab84bf06f6 0xd9a043c43f11f6 0x27f434b88e9093a 0x6ee06886431b52)) (q (w 0x61c243894901fe 0x9fc51785c281ff 0x1d7c56887f1043a 0x1a6c24983e9081a) (w 0x31c41b3c67713c2 0xa640d488251062 0x15d407f8c1d0042 0x9340c380050c72)))) (q (q (q (w 0x195c06888e912ba 0x18207fc1bb014e 0x1d0a030c5750bba 0x3b7401a8ab903be) (w 0x20ac2d18b77137a 0x18c40308e8d1062 0x27f46628adb052e 0x343460e80f71292)) (q (w 0xc54184802110fe 0x3fc1818311062e 0x1431c86430cae 0x344474895d030e) (w 0x183a07fc1bb014e 0x3fc32f8683090e 0x339c1b340ff830e 0x6a4412883118e2))) (q (q (w 0xc4414c80050cae 0x61c62780fe8377 0x61e00a8d4081ff 0x2d0202ac055014d) (w 0x213c28a8bdb0842 0x146c35a85e7117e 0x10cc42f80ff0ce2 0x10ca126c55b10be)) (q (w 0x93443185571b1e 0xcfc0dd424d90be 0x10ce1c487e286cf 0x155c06881d10379) (w 0x37c41c48a9e837b 0x10cc0de81d505ba 0x6f607f8e0101a2 0xa82236c6cb0fc5))))))) (q (q (q (q (q (q (w 0x234c17a8cc501ae 0x3c0de83cd089e 0x8dc20b82a3002e 0x52c068863907e6) (w 0x288470085eb049a 0x363c0538aaf1056 0x224200bc0ff0aae 0x8476681bd8376)) (q (w 0x29c19f8017082f 0x3442ba85571b1e 0x189a00bc67101fe 0x11d401082dd181e) (w 0x5c44f833d022e 0x363c0624017849a 0x12d44a58557067a 0x5c44d80ff002e))) (q (q (w 0x29c25a8404802f 0x31607f82dd111a 0xcf40628f1f0041 0x3444738017049a) (w 0x31610580a6802f 0x101607f8333067e 0x2c2a00bc0171135 0x29c32b84e9096a)) (q (w 0x93407f82dd111a 0x2ce2126c405002e 0x2bbc45f838d09be 0x2c1455781dd014e) (w 0x1dac4d989b113ca 0x934010831106be 0x5e00b80ff080a 0x3022126c67106cd)))) (q (q (q (w 0x343401043678606 0x3442d18854889f 0x343442e80171a1a 0xf5442a4493802e) (w 0x36a47d7888c87ab 0x6f2274c01701a2 0xc4427480a7009a 0x3442ba84930042)) (q (w 0x6f620280ff0ce2 0x3442ba8d0d082d 0x101400b80ff0ce2 0x14746ab875e882f) (w 0xf6c325837903e2 0x20bc4348a211452 0x1a6c1518ac71056 0x17ac42e84b5046e))) (q (q (w 0xa9c0108def0bba 0x218c0dd85571c02 0x195c20b886710aa 0x52c00286390aea) (w 0x5c07f867101a2 0x218a0ddc1bd080a 0x29c24e8da9090e 0x5e00b81bd0376)) (q (w 0x25ba0ddc4871b51 0x6ec69981bd834e 0x126c43441bb802e 0x3c6411b8a130546) (w 0x17d41708d9515e6 0x2f2433186af1502 0x218c43685571c02 0x52c07f80d10376))))) (q (q (q (q (w 0x155c72741bb802e 0x5c4368df105c2 0x199c80041f181a2 0x38040a581f10cca) (w 0x37c41708d9501fe 0x155c00b886d01a2 0x37fc15d876083e3 0xb840f885d31602)) (q (w 0x5c43680d11be2 0x218c43686bb0aae 0x121c0d341f1802e 0x38044b784058d06) (w 0x7c407f80170bd2 0x25bc20281f0882f 0x41045994405802e 0xefc2e98dff07ea))) (q (q (w 0x7c400b80d10816 0x27aa249c405082e 0x192c1c381110826 0x5c0a5851b0d06) (w 0x7c424380ff0376 0x4440c38af08223 0x10142ab84931a1a 0x7c400b80d1082e)) (q (w 0xe242e38dfe8223 0x18e4099800f0816 0xf341e9801701a2 0x4ce20285570222) (w 0x17f42b688511bfd 0x38040998487136a 0x4441e684050aae 0x23d207fc0ff03e2)))) (q (q (q (w 0x3fc00b80d1073a 0x4ce1be88e48223 0x4420c3c6af04ed 0x367407f41118d06) (w 0x444243840b16e6 0x102c04a80d1002e 0x5e00b8111090e 0xf52088c0950815)) (q (w 0x5e07f80d1002e 0x3463bc8f9506e5 0x2ddc07fc44d026d 0x1ed43b5881b0e0a) (w 0xcfc0878e0f0772 0xc5c1984137887e 0x7c677d88f48377 0x6ee32b81bb10f9))) (q (q (w 0x227a1c3c3a50b15 0x3b8c4a4439d87e2 0x256402788ea879b 0x74c32c87e287ab) (w 0xf1c211817c880b 0x329c00282690452 0xd8c1418d2e8453 0x27943b88ec70d3e)) (q (w 0xcfc00287050e1a 0x336c08282288827 0x3db2114c33f0826 0x2b6c108839509e6) (w 0x3cc421f8137101e 0x24e44ac895d11d2 0x102c1e686570762 0x2242108c021000a)))))) (q (q (q (q (q (w 0x347c25a86570522 0xf54687804f11ea 0x1a0c750821108be 0x1ad405383e5002e) (w 0x8a2108c021136a 0x2264148c8911146 0x37dc0e9838907b6 0x13c42ee85fd1bfe)) (q (w 0x29c1f280171c02 0x3cf21cac9b50d6a 0x1184141870500c2 0x42427f8b29025e) (w 0x23a403c8657113a 0x3a841ca89390cbe 0xf9400b86390d06 0x155c4da86b5014e))) (q (q (w 0x4be084812e80c3 0xe56418870f113a 0x197c474807913c2 0x5c3418ea11272) (w 0x26d435a80a707ca 0x404650441380c2 0x2ddc387851713d6 0xcfc34f87ab1062)) (q (w 0x105c59d88f4882f 0x74c15c8237158e 0x17ac2fe8df70356 0x1842098e010bba) (w 0x19443418ea1054e 0x29c1f280170c72 0xfcc2ab89b50d6a 0x37dc15e80d280c3)))) (q (q (q (w 0x38042ee85fd0376 0x29c00b86510762 0x18e40d689b50d6a 0x8410880610816) (w 0x2ac406941bb8d06 0x2efc1c6887f1cbe 0x2574474810f026e 0x6b420581bb1292)) (q (w 0x29c108855700c2 0x1a0c4da86b50ca2 0x5c31c83e51d42 0x401470740618042) (w 0x20b45bb8ad905aa 0x43c19f8e8d1062 0x15f441840d3802e 0x43c19f8e8d01a6))) (q (q (w 0x270c07f40d3802e 0x1dcc5bb870f137a 0x253c74688311056 0x195c00b80d311ce) (w 0x363c05382db0bba 0x5c092848b1852 0x34e010855700c2 0x155c31c8541024d)) (q (w 0x185432f80d30d82 0x8461486c105b6 0x18400b81250916 0x3fe2ab846c81a7) (w 0x16240ee8c211139 0x1e42ab863903ae 0x8407e88e91272 0x49e00b80610906))))) (q (q (q (q (w 0x29c32b83951d19 0x197c09385dd1b1e 0x23a449c80790aae 0x184241802101fa) (w 0x34c07e838f002e 0xb6c67a40d38042 0x256449c802117aa 0x3f6030848301a6)) (q (w 0x32ac3718d0301d1 0x2ddc3878d171702 0x3a619f80050ee6 0x49e03084831a21) (w 0x1db408489a3111d 0x99c1308aff172e 0x3a3420681f51446 0x20c476188f113c2))) (q (q (w 0x195c00287a9104a 0x35c49341bb867e 0x8643188841041e 0x1f640f78e710106) (w 0xc5c43f8a571336 0xd8c1af827d0606 0x15d40dd87730e1e 0x29c19f895d08be)) (q (w 0x5c09382db111a 0x120c4ac89390042 0x34c07e865f00c2 0x2ddc655841e8107) (w 0x147468d311062 0x3f619f8657087e 0x3884022825905ad 0x1dac0fa8c790efe)))) (q (q (q (w 0x1d5c4d989bd1dba 0x17742c581dd05aa 0xcfc32b80050aea 0x1161c684f309f2) (w 0x3a3407e88071061 0x5a022c137008a 0x20c07ec0610232 0x2ddc1d180768233)) (q (w 0x43c40789a10f6a 0x195c19f8044824f 0x30a416d88e500ee 0x43c010893f024e) (w 0x17a47784045802e 0x152c6f484c91682 0x99203bc19b0872 0x92c5a082551416))) (q (q (w 0x29c2f3878b1a12 0x1dc26f8529101e 0x19c400b84390336 0x3c043ac40778d82) (w 0x26c476185551c1e 0x1c1c3828a211346 0x20da093c43f000a 0x6b416d887500ee)) (q (w 0x49c56685a31852 0x43c03080210c72 0x5c022837d1f06 0x35c0d98eaa80ef) (w 0x15542b38ce7052e 0x28843ed89bd0f2a 0x16cc2d6837d087e 0x125c05341278b62)))))))) (q (q (q (q (q (q (q (w 0x2684746884509be 0x1c1c3d6882b159a 0x22144e884a9024e 0x1dc2d685b30b5e) (w 0x84022837d1f06 0x10fc00b810f0ce2 0x168c37588e6808b 0x1160108045126e)) (q (w 0x24dc2d18a8511cd 0x11432f86bd012a 0x82022c0210c72 0x137c1ce40778dd6) (w 0x363c2f386290d46 0x1b7c36080170c72 0x25402b80171276 0x1144a5807711d6))) (q (q (w 0x11604180d30232 0x1de2f9851315c9 0x5c041c125167d 0x34e022851b00c2) (w 0xa9c34b85170901 0xfcc11b82a3158e 0x3e1470085eb0042 0x5c092848b074a)) (q (w 0x18e4022851b00c2 0x308414841198aae 0x5c0b980bb1796 0x2ee0228e010bba) (w 0x184c13e8d9f0521 0xc0405d82c10c92 0x77402f81190c56 0xf41fb83ed07b6)))) (q (q (q (w 0xba462d801b1856 0x2e8c2ee82a7074a 0x49424582a3158e 0x8dc28d8061002e) (w 0x38042f5802107e6 0x17e31c8557008a 0x11cc1b98c110b71 0x101402f8d8908de)) (q (w 0x18e411b82a3158e 0xa9c01083f30aae 0x18400b81250916 0x11470085eb0a36) (w 0x6ac0d8843280bf 0x2bfa02fc05f0026 0x27943b880bb99de 0xf1c13487050e1a))) (q (q (w 0xc5418484ed14a2 0xf3c6538d691616 0x23d419f84b50cae 0x17c02788eb11de) (w 0x5c0228021000a 0x28845c6405f81a6 0x1d9208cc7070e0a 0xd7c11e8cd30e92)) (q (w 0x2ddc1f589e515fe 0x1f443e487c70ee6 0x9a41e382530852 0x18a434785bd0232) (w 0x1bc42c381dd0952 0xffc61185e90f62 0x3bc44778ca70266 0x93c027833f11d6))))) (q (q (q (q (w 0xe3c35d832919aa 0x18e4245805f0ce2 0x1840108125000a 0x34c0b180450a36) (w 0x17e02280c5002e 0xbec0978e37113d 0x16f43b6876f0fb6 0x2e4181860d06be)) (q (w 0x6cc1bb803714ae 0x84c13d806900ba 0x17ac53d8f490aa2 0x7b458785fb0516) (w 0x8416d8639024a 0x82c053833f002e 0xe1a01bc04500be 0x2e6461837703de))) (q (q (w 0x360438284df1ab5 0x86403480590262 0x35ba02cc1ef074a 0x2cec64c81050f66) (w 0xdf41e784b5132e 0x1643dc87c50ed2 0x122c05c85dd0c06 0x3c5406b80fb01e6)) (q (w 0x1840928005006e 0x18e43ae8a850a36 0xcfc00b802105b6 0x11402f820b014e) (w 0x2a142b48044806f 0xdc02cc6390042 0x1ad41aa403780be 0x18e40108a85006e)))) (q (q (q (w 0xe3426f859080bf 0x1c140ee83b91816 0x1e40878cdb17b2 0x42413e8b968173) (w 0x3bc444881dd183e 0x11c4288851315de 0x1840108083079a 0x17c01b83330a36)) (q (w 0x1a5c24e86b5002e 0x17e02288bf0bce 0x179c02f80b9009d 0x18e434b86b5093a) (w 0xdc19980450042 0xde01b8355002e 0x17e022851b01f9 0xc5c21488850451))) (q (q (w 0x1dcc514835f0a4e 0x12d47468831105e 0x8a2030c33f0cae 0x22244c08c9b06f6) (w 0x29a030c07900c2 0x5c01b8061093a 0xe3c0228e010bba 0x5c02f845f009e)) (q (w 0xcc2030c0450042 0x23d40f880a70cae 0x38041c78d8f0bba 0x32bc02a40838aae) (w 0x327c3e487910a42 0x2884214842300e2 0x324c64a8c9b1c5e 0x1404183d50266)))))) (q (q (q (q (q (w 0x117c00b851b0042 0xdc43a84b711de 0x15602f8061008a 0x35b46be82590e81) (w 0xc0c18483151616 0xcfc5f08657079e 0x35c0708889110a 0x25ba02fc005173a)) (q (w 0x3012030c8811b06 0x18402f8083896a 0x164446875d014e 0xb6c0228017006e) (w 0xde02a86390042 0x8400b804f11c9 0x3caa027c037008a 0x2c341f98e4f0bd6))) (q (q (w 0xb6c02785571c02 0x19c404a8bd50d76 0x20c202ac0450042 0x2f8434d831501d2) (w 0x1774053833f0cae 0x23942ab8e011b1e 0x251400b84b5009e 0x34c49f804500aa)) (q (w 0x195c3e5404f806e 0x13c16d888d014e 0x1544a284b50042 0x32ea01bc045006e) (w 0x3946b14045867a 0x35d4290404f81b2 0xdc72d801680ab 0x17e25b844080b3)))) (q (q (q (w 0x26cc030c9c91135 0x6cc30380b98e96 0x34e1878e56818b 0x48c39a85fb1729) (w 0x1174181847f0952 0x39c1be8ec11d32 0x16431c865d0e7e 0xdc04a894b1182)) (q (w 0x3ce5108a6b002e 0x3cc38389c30255 0xdc24580e70a36 0xeea079c017024a) (w 0x23044ed82770ba6 0x2e44d640fb8d7a 0x199405cc6910606 0x3ec05386bd077e))) (q (q (w 0xdc04a80f30916 0x3f631c8017024a 0x5c01b80950171 0x16240f682e08173) (w 0x2e433382370bee 0x2f3c6f888c101fa 0x3ec05385570d7a 0xaac04a80f30916)) (q (w 0x18e400b8125006e 0xcfc41588148173 0x8141bc8303193a 0x2bd46ff86950d1a) (w 0x29c05c85d301fe 0x155c31c8bcf01f6 0xdc155809501ce 0x49424586bd1be2))))) (q (q (q (q (w 0x31205cc0f3002e 0x31600b8037012a 0x11743d48b7700c1 0x29c06287e306f2) (w 0x2e4254834b0596 0xdc04a848b01ce 0x1860798017024a 0x2b8c35d809f0c29)) (q (w 0x308c1ec8daa813f 0x1bc433285cf0b9a 0x12a418186910d2a 0x49419f8b9d167a) (w 0x18e47a880e70532 0x1aec030848300b2 0x2f5401b82ab05c2 0x227a05cc017024a))) (q (q (w 0x5c04f80b9177a 0x2edc0b240b9806e 0x1d5a038c07117c6 0x2d846218443209a) (w 0x3160028733193e 0x314631806d00d5 0x39c14c8005193e 0x120c7a8406b8b46)) (q (w 0x1b601b801700c2 0x12a444885f910e1 0x29fc0848e271c0a 0x26b438387510256) (w 0x15d455380611d82 0x1b407380b9014e 0xdf400b80370b46 0xab46c7406d80b2)))) (q (q (q (w 0x1abc03b88710996 0x18e403080b9014e 0x1a4425489970212 0x1b4181830f1426) (w 0x2e405386af0cc6 0xdf401b801701ce 0x424716406d80b2 0x1a44181889f135a)) (q (w 0x2342062c0e70cc6 0x210c03c88eb0526 0x1d4438689270262 0x39c181868b135a) (w 0x1c6c19980d281e7 0x348426585111102 0x1b406280f31426 0x27c02c8017006e))) (q (q (w 0x2e405386af00ee 0x1c202cc63900c2 0x164341406181c6 0x1b61828b3c80b3) (w 0x1c632b8e1b18c5 0x4c422e83b70a4d 0x16427e801680ef 0x2d7c00b409f806e)) (q (w 0x11d205cc09f006e 0x1db45d940c5867e 0xc4400b89ad14d6 0x3aa402c865f006e) (w 0x338444d40b98172 0x5c01b80f39386 0x2e605c805912aa 0x29fc0968c7708cd))))))) (q (q (q (q (q (q (w 0x1e5430f870f0f5a 0x16c4073843f0f2e 0x2e401b810f0532 0xfa463840fb802e) (w 0x9844de8ad1103a 0x1c43ab84f309f2 0xc446c283c5101e 0x15d432b810f000a)) (q (w 0x195c07d8017006e 0x1c605c809f014e 0x15d4038893f068d 0x1c605c8037002e) (w 0x191c02c82090591 0x2bbc2f3888d08be 0x1d6c5898469071a 0xdc3c583331d0a))) (q (q (w 0x363c3148e6d09be 0x5c05c810f0d6a 0x49444682e100e2 0x5c03880370556) (w 0x120c51e8936802f 0x2a140108b6910ba 0xde6cc86b70c6e 0x24da02cc2db0041)) (q (w 0x3eea038ce53012a 0xfc21f851b0c86 0x251c2418937012a 0xde46ec409f806e) (w 0x3ee2053c9bd193a 0x8205cc947087e 0x136a07dc2db147a 0xf242a2854d0332)))) (q (q (q (w 0x2e449b40fd87a6 0x1c4328803f0c76 0x3f3c42e809f006e 0x3ec4dd8936806f) (w 0xde7e7885d006e 0x2dc201fc335072d 0x311a038c299002e 0x12243218071146a)) (q (w 0x27e5bb8b0480e3 0x3b7433a85610199 0x2e621f89bd1442 0x2e430c83ab05a5) (w 0xa840038155005e 0x204c5bb84b50836 0x20244d8880b1442 0x79416a40078c8a))) (q (q (w 0x7940f382568173 0x3ee278822c819b 0x224205ac0b51db5 0x5c47940ff848a) (w 0x1914479411991da 0x22619e8088824f 0x28c257814f031d 0x9f411f80c10cf6)) (q (w 0x334389831506b6 0x186414f80690f66 0x42c6448f0d1966 0x1dcc08789ed067a) (w 0x1ed4393870f16ee 0x1eb45108da5137a 0x224421f83931c1e 0x20dc43a84390336))))) (q (q (q (q (w 0x1c3c5108acd1b4a 0x43c70787b50f5a 0x23b41c988ef11c2 0x28e473843f002e) (w 0x1a92085c43507f9 0x14b2099c5ef0f12 0xd8444841378d6a 0x32ec066876282ab)) (q (w 0x195c0aa4173867a 0x3de07b802082ab 0x23da0c7c3111095 0x12d4243813702aa) (w 0x26cc0b9413791ea 0xcf41128705088a 0x38240b941558212 0x1f243b98b77137a))) (q (q (w 0x8940aa82450fa2 0x238425a833d0212 0x224400b88ed11de 0x23d4472813710aa) (w 0xf4c288866e826f 0x5ce152802082ab 0x392a0d5c99111c9 0x6b6448843f096a)) (q (w 0x239a0ddca210e11 0x6b647a8137035a 0x2d720ebc0df0f0d 0x5c20f8c7a9104a) (w 0x7c626081f10e3e 0x820fac3250041 0xb7401041c5838a 0x82e15f8020840b)))) (q (q (q (w 0x82107c2c30041 0xb1401042118582 0x8a61638020844b 0x82078c0f10041) (w 0xb6401040f981f2 0x7260e48020845b 0x82127c2b90041 0xc7c01042578546)) (q (w 0x996190802084c3 0x820e5c1cb0041 0x74c01041d183a2 0x9ee15582e283a7) (w 0x76a0eac2ab03a9 0xaec01041db8556 0xa8e19480208523 0x82152ca850041))) (q (q (w 0x2bcc01042ad9746 0xaee62f80208573 0x8215ecc610041 0x39ac01042bf99f6) (w 0xb0e25080208583 0x82162cc670041 0x1bdc01042c79c26 0xb2e75980208593)) (q (w 0x3bf2118c2310041 0x3bcc01042d98556 0xb761558f0485b7 0x82170cf1b0041) (w 0x3ddc01042e3948a 0xc067c3802085d3 0x8218fca570041 0x3e7c01043219bae)))))) (q (q (q (q (q (w 0xca67bf8020864b 0x2cba0b0c2ab02c1 0xaac196437b8556 0x57e155815e865b) (w 0x37921c3c67f0041 0x37bc01042ab8556 0xe161c28020871f 0x82050c0a10041)) (q (w 0x3d0c0104395885e 0x861f98020872f 0xe761c18a9d02c9 0xe8e22c861d1775) (w 0x33821d5c48502a9 0x3f844a943b1822e 0xeee14c8e7a876f 0x1a6c4ce840d111d))) (q (q (w 0xfb42b943c58cae 0xaa21e4c5c90c26 0x29ac05340e381c6 0x95c1308224814f) (w 0xf3615e856e8553 0x1cc21e9cb7b1285 0x132424b43d58612 0x14f460643d98a12)) (q (w 0x34a1f5cf5707cb 0xdec28c40d3867a 0x19a428886a286f7 0x177470543ed8c7e) (w 0x15e04a805687e7 0xc8a1fbc6c1058d 0x16a444343238a1a 0x29ac5108dcc87fb)))) (q (q (q (w 0xb4c0c68b04880b 0x3d5c2a7418d8532 0xc3476c42d3987e 0x6be3a981af1f66) (w 0x12ec0a8816d0a4d 0x13b42db8a510e2a 0x273c67f8cab09e2 0x1c1c38287191366)) (q (w 0x33f40958313060e 0x1f4406b8915129e 0x21f439e88311526 0xcfc06b86cf067e) (w 0x1874246876482a3 0x26cc1688cff04ea 0x8ec38387051442 0x35c67e812b0d9e))) (q (q (w 0x36820b6c163129e 0x2d2a13ac8e7002e 0x167449b441383c6 0x107e00b894d082f) (w 0x10be1e0877d1d25 0x148421484e50ebd 0x1b944aa44338a4e 0xc0c187831110fa)) (q (w 0x110e2cb894a8883 0xda13ac2751295 0x25344a582750b2a 0x226a13ac953002e) (w 0x5c4a681e3157a 0x12241bd89550622 0x9d44738e8b040a 0x9d64a98fcf12a6))))) (q (q (q (q (w 0x13121bdc6e1031d 0x12d41bd444d896a 0x9d4226894886f7 0x254c16f858e84eb) (w 0xfe01f8f1288d3 0x3b43a98d5315ee 0x9d4234895688db 0x29dc66c8e1484eb)) (q (w 0xb7c00b894d14be 0x9d613a895512a6 0x9d4473841f12a5 0x209c124860a84eb) (w 0xc442298c0888d3 0x842229c4b5031e 0x24da237c2a301ee 0x169447344718b4a))) (q (q (w 0x11d613a82c108e7 0xcf4167819118f9 0x72c042820b052e 0x9d4322881316ee) (w 0x9d42398475072e 0x3ec32241918606 0x6460c88936872f 0x50a239c1730421)) (q (w 0x64444d414381ee 0x64613a8a8d033a 0x15ca0cec623199d 0x25da23ac9bd1b82) (w 0x11fe0ee81e31992 0x124e344902f0571 0xd7c40589bd0169 0x2d632288130ee6)))) (q (q (q (w 0x2960528425016d 0x148205bc1d10449 0x2242212c4e3095a 0xe5c44844978112) (w 0x127647088ef0937 0x1a1a0c3c637030d 0x1aec46b44a1860a 0x20b45458126895b)) (q (w 0x2242093c4eb133a 0x14bc18186550306 0x171c24e88e902d6 0x49e479812711ea) (w 0x4de4dd813711d1 0x4dc473843f0355 0x2b6432288f3095a 0x13ac4ce41ab9516))) (q (q (w 0x12760d5882d11ea 0x23bc470849b11e5 0x12ee24e84ad0937 0x186418189ab0545) (w 0x5aa262c6991212 0x127425d88e917e6 0x23d20d5c1ab0ede 0x28a447b8661080e)) (q (w 0x12760d586451022 0x144c28885d31de1 0x6b40c38b7313b6 0x23dc457849d11e6) (w 0x143413b449d8356 0x22bc5b986b30c7e 0x26ec66588f28977 0x13a624e88e90aea))))))))) (q (q (q (q (q (q (q (q (w 0x23ca275c0e7124d 0x2152038c02300e2 0x23cc47280710146 0x23d427488e70046) (w 0x23dc24e88e90976 0x369c47941ab8356 0x3bc224ec4b5002e 0x179c56186b9102e)) (q (w 0x23cc01188e7054e 0x5c09344e9802e 0x3712093c1ab11da 0x8bc474450988a6) (w 0x23dc33084e911ea 0x23b400b88f3024e 0x8e457b41278356 0x8c24e88e88357))) (q (q (w 0x5c47988e700ae 0x12762018034845f 0x144e47b8d1f1c15 0x23d400b88f30bce) (w 0x34ac47b45158bba 0xe1228bc80d0cea 0x26f422985170b7a 0x1b5c322826f1016)) (q (w 0x49c26f85150b12 0x5c47986410aae 0x23da28bc8f5096a 0x198447b45198bce) (w 0x145e09385171636 0x13fc1a78ad11c15 0x12fc16b82591122 0x23dc778880d0922)))) (q (q (q (w 0x171c27485c911ea 0x49c47088ef0b7a 0x23a400b88f30aea 0x161c1cf8e910a2e) (w 0x124632085570b12 0x15ac2b6804306d1 0xda632085570922 0xe8a248c6970a25)) (q (w 0x15ac2b683790366 0x19547b443a381ce 0x279425d88f71d1a 0x5c47986451012) (w 0xda42ee851711d2 0x5c24888f28977 0x12ec47a83690bba 0x22421b4c3690a32))) (q (q (w 0x39c2ae41f983f2 0x4de25681368923 0x239409b859911e5 0x23a209bc36911da) (w 0x239c09380230d42 0x28c02b4127826e 0x239c472807110aa 0x2dcc051c1ad11d2)) (q (w 0x49c05188f286d3 0x15a051c13716e6 0x311c47382051836 0x49e43a84891376) (w 0x26ec473839316cd 0x21d4472812710aa 0x2242093c01711da 0x49c4798875191a))))) (q (q (q (q (w 0x8c15388e6826f 0x131c778812711e6 0x28c09b88f5099a 0x49e09388f31996) (w 0x23ca09bc8ef03f1 0x23d447281371376 0x4de09380a309a2 0x132477886b90645)) (q (w 0x66424280a3099e 0x1c4473813711ee 0x125a038c8e5024e 0x23d442a88e111de) (w 0x1c405188f309a2 0x26ec1b48071824e 0x1444eb407180e2 0x31ac2364127960a))) (q (q (w 0x191414c88131016 0x23ca09bc311031e 0x23a433881ad0a12 0x16f42b541f980e2) (w 0x26f4604867d06f2 0x6b447986451016 0x28c33888e90952 0x1eda191c55700e2)) (q (w 0x2f9c748849f0586 0x15bc28a84d503a6 0x28c33884010c96 0x155c0fc885500e2) (w 0xf41fa818086d3 0x2fe4117418189b2 0x6041b486410c7a 0x65c07b83230606)))) (q (q (q (w 0x20445148ad3106e 0x6b447981f90c8a 0x136447484a911ca 0x215403880a30ce2) (w 0x19c40d688f31996 0x3fa0fcc07111d2 0x204c408870f1452 0x6b447981f90c8a)) (q (w 0x23a447088ef0ce2 0x11a207fc8e500e2 0x315c2e382b90bde 0x23d433188af0d5e) (w 0x3fc02b88e70c7e 0x171c09982b8835b 0x149c21086b118ae 0x23cc32288111452))) (q (q (w 0x28c25488af035a 0x23d4331807111d2 0x3fc02b88e70c7e 0xd7c1998cb0835b) (w 0x1014290876d09be 0x7e6075830f0e06 0x132c269853d1de1 0x12a40d681f910ea)) (q (w 0x23d403888e90146 0x28e07f805711ce 0x23dc038849b11d1 0x349469b41ad8146) (w 0x23d403888e9035a 0x7e605188f701fe 0x7e447a8a350eb9 0x15c473863b0c86)))))) (q (q (q (q (q (w 0x3752117c1ad01fe 0xa8c43a43238df6 0xa442b983790646 0x171c66c8d370606) (w 0x7e40d6822f10aa 0x3fc47a80a311ee 0x3a3a038c07111d2 0x15a051c45d07ba)) (q (w 0x2d8c11240ff852a 0x30242b28f54835b 0x26f425a83110016 0x8be0998b0683f3) (w 0xe7214ac0d70449 0x165408c436981da 0x239403888eb0252 0x2684273800680e3))) (q (q (w 0xa8440489b101de 0x15c322880b1442 0x10fc070903c800f 0x29b208cc0570982) (w 0x5c75f4129899a 0x141c401439d9006 0x315c68e868e8803 0x125e2ca81d888db)) (q (w 0x125a24dceff1135 0x125e0d38c0d002e 0x69a24fc1271db1 0x2c9a24bc4970b3e) (w 0x39b41a9855905ee 0x303426b8cb10c7e 0xfac1f28d5d1006 0x171c1fd86810d0a)))) (q (q (q (w 0x168c738807085ef 0x27947cc8b0487cb 0x15a1a6c34d1366 0x277421940c7818e) (w 0x30944ee87de87d7 0x10ce25a875487f7 0x12ee322833f0d39 0x1b12264c2a910e1)) (q (w 0x310a267c105021a 0x133c5c38e9b0092 0x12679d87290e5e 0x3c5a267c5831609) (w 0x12d44c444d58ea6 0x4042273c01709b3 0x2544ab44e9802e 0x6060c0818a8a0f))) (q (q (w 0x2ddc38787530091 0x202a024c6451026 0x39dc32286170db2 0x5432c8ddc8317) (w 0x14562248c728a27 0x762024c2990091 0x7dc2cb808f002e 0x18a4347408f834e)) (q (w 0x145e2e386bb0ada 0x165c37c8cd9034d 0x10c424941a783ee 0x171c28b84ad0696) (w 0x25340d3808f1182 0x7dc3218275002e 0x5c221894c811f 0x68437e85f08887))))) (q (q (q (q (w 0x23c2188493048e 0x171c256834b034e 0x9d446086970886 0x25340fb86bb0c86) (w 0x8d4221408f802e 0x23e35d808f12ae 0x1c342758b11107d 0xc9422089ad0ea2)) (q (w 0x1c401b84970b8e 0x190c13a885f011e 0xa4466c40378d76 0x165449b408f9a6e) (w 0x69e3108a9a8343 0x1aec32182750d22 0x126c42f4247806e 0x159a192c64304ea))) (q (q (w 0x1e946b787dd0702 0x4342768d05193e 0x1e943ee85668883 0x542221cdcb0706) (w 0x16f4221844102da 0xcfc65a868f0366 0x14fc31082cb01ae 0xc9402c82a505c6)) (q (w 0x1aec48a894f0aa6 0x5c4a6841f00e2 0x2524321827510be 0xc0c12384a9006e) (w 0x54469b894a82a3 0x1aec0d341518606 0x188c106875c82db 0xfbc39c856b1bbe)))) (q (q (q (w 0x69e2e386bb07ea 0x15ac152c3790645 0x252454d86231492 0xb2e321827510be) (w 0x21f405884cb1a8d 0x5b429c81a70596 0x1aec32182750b8e 0x54420f8071006e)) (q (w 0x1c1c53f8e3a8163 0x39c4d684050ea2 0x164245865282db 0x132c6a383ff02da) (w 0x1c435d894f09a6 0x190c13a885f083e 0x2c44a58151006e 0xe0c251416d8952))) (q (q (w 0x32d40d3ccfd0702 0xb2e070833f0646 0xb2c4ab848b1429 0x253c254816d10fa) (w 0x190c13a885f122a 0x252c0a880371292 0x126c190416d8162 0x253c25b82cb12ae)) (q (w 0x217c20f8071122a 0xdc4a4864304ea 0xde058894b02a2 0xdc43e849b0545) (w 0x9d442f816d048e 0x3a5432240378c86 0x255c181885a8163 0xdc4a986bf046a))))))) (q (q (q (q (q (q (w 0x9f463f41519136 0xd2c218889b0c26 0x171c4ab815102d6 0xdc4a986bf046a) (w 0x5b613a85ff02a3 0x26f440987730445 0x88e4088a291016 0xf1c05a80bb07a9)) (q (w 0x195c2d584250ebe 0x20244f288130ee6 0x2d632288111452 0x294205dc21b00e1) (w 0x84210dc4ff09ee 0x72c03842358c62 0x84631982108397 0x91e0788173041d))) (q (q (w 0x21ea165cc4d10f5 0x3c423942e3896e 0x47408f892c8643 0x16541f28976823b) (w 0x174108847c864b 0x7ca02ec11f027e 0x250c453813f885a 0x37ec4e9884709be)) (q (w 0xa1c09f40818102 0x28aa09fc8a7146a 0x1ac423641f3862e 0x211c0cb88868423) (w 0x229c19e813f03e6 0x17423c84df1286 0x47c040813b0c7e 0x4fc1d28c02827f)))) (q (q (q (w 0x18ac11282110142 0x17451a822d001e 0xbfc423413f8c7e 0x1f444438773032e) (w 0x28da0f9c40703e6 0x2843588d3505ee 0x7ce19e81f28143 0x229a09fc633027d)) (q (w 0x4fc4ef84df03e6 0x47c040813b0142 0x9d431f805d146a 0x14344f58c028103) (w 0x47c00781250296 0x3e31f805d146a 0x258404084b50141 0x25b2007c275001e))) (q (q (w 0x8b41608235064a 0x25b4734903680bb 0x29dc02e80710b46 0x15a007c275001e) (w 0x104421d405d8836 0x25c4063893a8103 0x8c1db40a192b2 0x214038413b88be)) (q (w 0x4fe10b8070810b 0x16241c681dd1d4d 0x32fa0f9c10f0b0e 0x299460f421183ba) (w 0xa0c3a142178d4a 0x1ab41af83650672 0x103451142c19702 0x97414e42f79d1a))))) (q (q (q (q (w 0x1dcc3a9835f03ae 0x11ac3778813008e 0x37c18786451a0e 0x75e00b894c808f) (w 0x4a212ec3c10a01 0x198c0b441298d7e 0x24fc1cb889882d3 0xbfe2cc87d4853b)) (q (w 0x3cda192c6b90b89 0xe221a5c8d5002e 0x6c61c583710362 0x302422e83030529) (w 0xeca14ac4b51442 0xd2c3e281b10ae2 0x6c42b887b90fce 0x57c793434b8f8a))) (q (q (w 0x167c3dc415f80e2 0x6c41bb8a2486cb 0xd2c3e1437186ca 0xe0c1b887c48707) (w 0xddc004815e8707 0x200c35d839d0362 0x1f141eb83bf0706 0x261a583d10796)) (q (w 0x57e3eb8eff112d 0x1643ae40098012 0x1f642418d188707 0x1f5c1c180710eee) (w 0xdcc35d863b058e 0x1f141eb83bf06ea 0x15c1a583d10796 0x741a540098012)))) (q (q (q (w 0xd2e5c18056858f 0x3420aac63f02a9 0x3b7402b40d19e46 0xe0e31f83aa86eb) (w 0x15a1c5c5ad1d89 0x16b469c438d9d3a 0xece32b8f348757 0x124a1dbc6b108d1)) (q (w 0x8fc69c43bf8d16 0x21e04380568783 0x1c2006c0e70019 0xa3c03842df85be) (w 0x7160e28070851f 0x1c2149c29300e1 0x824038428b8516 0x23604680708413))) (q (q (w 0x1c2045c08b00e1 0x7ac03841c98392 0x7b60f6807083d7 0x1c20f7c1ef00e1) (w 0x73403841c7838e 0x8361068070839b 0x1c2116c22d00e1 0x84c038405980b2)) (q (w 0x86610c80708427 0xb5a038c21500e1 0x7dc0ea421583ee 0x7de0fb86f883ab) (w 0x1f9a02fc0e100bd 0x1f14004892d06e2 0x2b7c48f88c68013 0xd7a16bc33f0212)))))) (q (q (q (q (q (w 0x221b8cc7d123e 0x1f140d88377144a 0x10460e5856e8013 0x15ac2b7825103a9) (w 0x121c16f865084a3 0xd3c705441b8c76 0x19042c387cf0bba 0xbfc004837713aa)) (q (w 0x104217fc89706e6 0x243eb859d16be 0xf5c4dd8e5d073a 0xddc3f383cb07a2) (w 0x106a20fc1b1125a 0x24b420f844f04a2 0x1f9c17f81b106ee 0xbfe092814a84a3))) (q (q (w 0x85220fc5090f71 0xd8444b421584de 0x1f9a137c7cf0cae 0x10443dc84258b3e) (w 0x110e0d883770883 0x20343e744698b42 0x15ac3ea85bd13aa 0x175c3ec84b50b36)) (q (w 0x110c23487b904a2 0xdcc1e583d707a2 0xddc0d880090296 0x9441b2414b824a) (w 0x109420f42518fce 0x175a0a5c14b0012 0xf440a587d904a2 0x52e17f83cb07ae)))) (q (q (q (w 0x9ba128c2df1d15 0x12d416f86530d6a 0x52c49682510fb2 0x16543dc40098012) (w 0xd2c2c787ce84df 0x121c3e987e70726 0xb7c12887d90012 0x52c49680170faa)) (q (w 0x1f542ce87e68013 0x52c496834b802e 0xc5c4f340098012 0xc445f0414b81fe) (w 0xdce6de8aa086cb 0x9ba004c00902bd 0x6c43f3834b0822 0x5c3ea800906ee))) (q (q (w 0x1694220415f925a 0x57c00483770362 0x33bc17540098fce 0x88a0d8c8f102bf) (w 0x100c40589bd0312 0x6264088a290a4e 0x88e149819b18d9 0x341c40980272019)) (q (w 0x37c1878645008e 0x25f400b8972808f 0xd2e2788e8884df 0x149c29284ed1649) (w 0xa3c145823686ef 0x2e25a800a8797 0x29fc3a988231de9 0x142c20043d18f52))))) (q (q (q (q (w 0x3560a980d487af 0x2562200c3030451 0x16544ad441f8b3e 0x6cc2af81ca884b) (w 0x110e18b8e328883 0x3e607c81c90451 0x72605d8fbf027d 0x45c5ff858f12c9)) (q (w 0x227421f805705be 0x11ae14780ba88d3 0x5c4ad82e708d1 0xc0c0d9851688d3) (w 0x98c15982b512c6 0x19b4404446d8532 0x117c30789630c8a 0x291a239c46912c2))) (q (q (w 0x1a1a23cc031005e 0x1024232447d8616 0x33244ac440988ce 0x24e42cc859f12b6) (w 0x11cc4b2846912c2 0x19144098b770422 0x3aea108c46912c2 0x11961418d431d06)) (q (w 0x31ea1f4c3e90715 0x4ca233c3430bc2 0x5a434682b907de 0x9da099c6630b9a) (w 0x5a631f85110996 0xfb213bc8530ab1 0x6416344698bde 0x71405d42c78026)))) (q (q (q (w 0x16e0f5805b046e 0x220f5c1ed1e99 0x5600a801b003e 0x214200dc4cd098e) (w 0xf2c2b58bb5115a 0x292c29c82f50c52 0x7e2e38671058e 0x5e445b82710155)) (q (w 0xe7c5a884851162 0x79c08a40ab8a16 0x9c65318bb482f3 0x19c416381cb077e) (w 0xe7e02181d485eb 0x171c1c24473979e 0x172c14786128917 0x3f621880fc851f))) (q (q (w 0x1762249c1cb0ae5 0x19631f850d00ca 0x179c684824b04d5 0x9ae21883c28497) (w 0x5202dc05b0425 0x71c2b643c38862 0x8444a4449b8baa 0x12b635683c68947)) (q (w 0x4de0fc84b5026d 0x1419e810906e1 0x11da263c89906e3 0x1aa431582fd1b9e) (w 0x9da23bc63f0d4e 0xb6c1a9863504ca 0x4cc00a85110892 0xbfc331853d0d62)))))))) (q (q (q (q (q (q (w 0xde41b342778c7e 0xb6e0e583cd0452 0xbfe2de83790925 0x2ed41998c4b0029) (w 0x6cc6a98ea50996 0x1d4c78b8af702b2 0xc0c33086b10cc6 0x6421a9c32710a6)) (q (w 0x2541a9822d04ee 0xbfc22e4277864e 0x8b416d80d70866 0x9dc60a84b50a12) (w 0x204c4058a21064e 0x4cc00a42778c8a 0x18fc29e815505b7 0xb1e33882c70d62))) (q (q (w 0x60217fc78707bd 0x302422e830301ae 0x12d45108379007a 0x2e9426f8c80807b) (w 0x56414782550e06 0x14f400a8ea507de 0x198c358866110a6 0x18fc34b878f064e)) (q (w 0x166449b418182aa 0x6041a9c94d051f 0xc9c2848c1500ae 0x18bc71182248303) (w 0x3874080847b0c66 0x62401a83030e86 0x382429384df0806 0x204c3b98da716b2)))) (q (q (q (w 0x33b44088a291442 0x191440589bd19d2 0xb1c60a8005096a 0x6040e585d10c7e) (w 0xb1e1938643091e 0x76604a828f03b1 0x1eec14a83b507c1 0xa0412d82cf052e)) (q (w 0xd43a1833b06c6 0x2d6470485270806 0x204c5bb87731b4e 0x391c4088a291442) (w 0x26f425a8ce919da 0x76460a86451016 0x17440c081cb058e 0x190c13b848f064e))) (q (q (w 0x76604580088303 0xaa4145805b0176 0x8b412380f705d2 0x323444e42778396) (w 0xa56462827710fe 0x22a20c0c18112fd 0xb1e409877306e2 0x52174c22d0321)) (q (w 0x266400d43678216 0xf362e68014876b 0xed400f43df82d2 0x60435c8327182a) (w 0x54424b43b58c7e 0xed449b840b07c3 0x52219c1810046 0xe0c07e81990752))))) (q (q (q (q (w 0xea628686b9090a 0x5641d4840f10c9 0x19c40c0831b0b32 0x2faa224c4330622) (w 0x286c1d4847702c2 0x146c14c840f10ba 0x112428680230d72 0x10cc18886710302)) (q (w 0xa3e14785da82c3 0x5860c0802302c2 0xc941fa8411064d 0x19400a862f086a) (w 0x1ae4242838301fa 0x19c40c0850d02c2 0x9ac00a4161876a 0x9ae35c81cb0792))) (q (q (w 0xed64b983711141 0xed42cc893f098d 0x1914409877318ea 0x604011828f02c2) (w 0x60623c845c82c3 0x40c03f8da31735 0x11aa03fccb3020e 0x18c40d64103838a)) (q (w 0x41e2b9856d06f2 0x6640a141ad8b7a 0xa3e16386448287 0x7400980190011) (w 0x26f45d3848c8027 0x11d200cc4b51442 0x1914058880b06f2 0x2ea058c317003b)))) (q (q (q (w 0x19c0e442c78516 0xc0c0d64067827e 0xed65848070835b 0x16242c683a504f1) (w 0x128c43042799612 0x1240138d068793 0x9e073800514ba 0x133a207c7810cc1)) (q (w 0x10ce322881316ee 0x14244098b771789 0x33240ee84330c8a 0x52219c161081e) (w 0x14f435883ed042e 0x204c3b98c8b0cc6 0x5842f3863d0c8a 0xebc09b81fe8893))) (q (q (w 0x11ae322880b137a 0x9a219c4330892 0x9e0b085750ab6 0x15c205840f0bfd) (w 0x9c20f444982c2 0x11aa013c9390792 0x10cc22480270a12 0x10ce1818d52804f)) (q (w 0x92c70b84350029 0x1ae42868e6d0c52 0x12a45cf446b9586 0x1ae473489d5003a) (w 0x6cc42f81990466 0x1d4c1888f8b1656 0xf844098bdd0816 0x11ac01189370c8a)))))) (q (q (q (q (w 0x58401382990026 0x16f41bc818a804f 0x155c0e5856d0ade 0x4cc1f680148317) (w 0x83a099c53d0d62 0x7ac711823704ae 0x4c2ab80210396 0xf8612b820a8467)) (q (w 0xa3a23ac371113d 0x179c09983951302 0x1eec78e428f8c7a 0x2d6470483c10e82) (w 0x328c2a183eb13ba 0x1449d889f067a 0x28844098b770ee6 0x26f467688111452))) (q (q (w 0xf0625a86451016 0x150c27781670a4d 0x167c44c84071946 0x1dcc00283c11346) (w 0x33b44088a291026 0x12d4322880b137a 0x202c4de8b8f0316 0x179c09984b50c8a)) (q (w 0x9c009828f0c7a 0x1d8c264416782c2 0x77411b88610982 0xa54711818b03d6) (w 0x155c66480210396 0x9c2f3813312c6 0x2ddc00981610c7a 0x862147c6451026)))) (q (q (w 0x107a14ac28b03da 0x59e0b38939051e 0x1e077819f000d 0x2ff20cfc1670891) (w 0x34a449d80070ac2 0x1402e82a11722 0x28a440489b11442 0x202c4de8b8f1022)) (q (w 0x17fc33884b50c8a 0x59c01384b50316 0x7ca003c19f02c2 0x2ddc4d881ff0aae) (w 0xf2432288131012 0x59c2f380071292 0x11d2003c1610c7a 0x2ec8130ee6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,67),(3,140202765918248),(4,9798992004),(5,1711436585126076469),(6,93694924139366755051151366),(7,5172628524015820398903995317010484),(8,1013422626637553797),(9,163),(10,14631420108),(11,2040039),(12,1878069770600284180),(13,139103322218702),(14,8449347444825461063740),(15,9445872502354197839912),(16,127008962355252),(17,15100485719),(18,1261048029516038151),(19,140195853148200),(20,4464589500728956133401),(22,572025879266762781),(25,129659803073003585993244677),(26,8276163990502581445083038784962604),(27,139104932773974),(29,175930383761456),(30,1032518163355671513023814541409),(31,32040223852353383504846852),(34,50579615457300),(35,4464589483685653487641),(36,299612320805108281026602541060),(37,544988887400505369),(38,572010483016966175),(39,462804790350093479192495440965841600028678),(41,4259907860301326860611455543664247617861812296),(42,4685968444013859799102),(43,1015895),(44,136901613223976),(45,460569311695856328558663598120),(46,13909871918819610230809),(47,871612556682229075378530656281),(48,3726571094802541256709),(50,77077507516135194125549774),(51,8486398591398317195304),(53,982962778350955397481045893124),(54,279255616047169556),(56,792724804889280552),(57,279245718563242001),(59,871612556682188538032471351316),(63,29233154995237540616536132591438045982900189470724),(64,77078356169957470822301816),(65,138548934877277),(66,84121834545192),(67,3911101596930207555615),(68,4612231012260845445145),(69,84121834528808),(70,84122371432488),(71,1139547610291675188),(73,386578382959305066761281567924922548912145),(74,2072663),(76,138551150108828),(79,238048428597286),(80,1144039664710877271),(81,841883855432555730301232554004),(82,82209870648138246358401032),(83,15385615950511937593364),(85,77380034145970576338575513),(86,126455515504777),(88,8449347444825461063709),(89,572025880273756247),(90,314474553374939047715848863761),(91,8449455560357066211380),(92,1396172513494818838),(93,828759099466383400),(94,3539065),(98,69827377405974),(99,69825498636361),(101,102266460979345),(102,262474420603587145679784583189),(103,1139537164662710374),(104,8302030241950000717958),(105,29139138748441),(106,7748474770410060284051),(109,69823015329812),(113,11363433067675876794373),(116,130870906009286560878764057),(119,26296571781038489540403204),(120,84122639949876),(121,963839045505818649),(122,671075930386694168),(123,86321931657268),(124,6936804518167793008680),(125,113945944516667357480370207),(126,77380550627781393241464985),(127,69825498636316),(129,828757448319205416),(131,102767402561873950525849652),(133,1139534415682797773),(136,14362312791),(138,102762605791361157845647366),(140,5838708761),(142,9150553418602596302968),(144,14314894102872073764880),(145,1153060608063275196),(147,170428463489031),(148,139103322087612),(151,153933708468232),(153,77078356160950271567216692),(154,9408974510600371904551),(155,126035128925837354389119016),(156,126450682503191),(157,139654621569111),(159,828753601908244520),(160,572017632325795871),(161,68010047175511386971242548),(162,238052790648870),(165,572025878663102551),(166,10404368998033204142103),(168,1139536614907363414),(170,1148544363515281623),(172,126454307168284),(173,1842008535035191302),(174,572013783833526319),(175,7748194942241065057763209997778960),(176,140203168571432),(178,11363649242107861958661),(180,77380661434344975730229405),(181,1139536614907412668),(182,1139534415145410646),(185,12013690932),(186,129757740572709),(187,9445872500154973249752),(188,841831267048722027840272654356),(189,7563957791726800871560),(190,4685968444013859700798),(191,9445746396616225120463),(192,12545173129388817022981),(193,572024229194072095),(195,9408979025201693687970),(196,113945870621598623935774780),(197,69823915254547073863155752),(198,1396145024093380635),(199,68725651185684),(200,8449572657244570042420),(206,1148548762098712766),(208,117654657212502),(209,68727597416501),(210,1945624866401779772),(211,172881056715544448625684516412168887017492),(212,1950092727538851881),(213,1387141674136117293),(214,102767144014679507271655476),(215,39553070138614904739396481145914623626402731278342),(216,520014597561169297225731482786398581620752),(219,3025594820001578426373),(221,1878054376431001673),(222,125358687879268),(223,69827377365021),(224,10773348927599370633253),(225,10773348923201055662084),(226,95118829191208),(227,125905692565544),(228,8486331026406911295528),(229,125905154768936),(230,125905155432488),(231,186925366124611),(232,125905692565556),(233,125905155432500),(234,774709854475821097),(235,136903559790678),(236,689131016531525672),(237,1026915284114505781),(244,9445746397716004708497),(245,1108012517094187048),(246,127005338427432),(247,127004801294376),(248,562982940716466188),(250,103915459944500),(251,101715026550825),(252,1878069770869022773),(253,20871348255),(254,1144052852139499615),(255,125359358943328),(256,89462466222551896017911816),(257,1842126183651811336),(258,136901614051380),(259,138554371768461),(260,101716705206312),(261,846777896962129972),(262,101716705189928),(263,828760198978109492),(264,123155570753623),(265,828759099600830504),(266,105014568730665),(267,96723511450691433710600397),(268,828759099600601128),(269,2576128491666883062675690609803295),(273,8301741978034784763944),(274,846774597487591476),(276,846777896022474804),(277,1445707163271413785),(278,101715093651496),(279,42540468506039465927869314039477977245),(280,1139548159778988084),(281,9076838541685451817000),(282,1022420481855356980),(283,102266259734690),(289,114859316629765052390809620),(290,871594416375427370498096619545),(291,828752501658509364),(292,105016045478050),(293,77380661425344374216720546),(294,572025878998327337),(295,101716839407668),(296,136904298405928),(297,193520556679241),(298,1153035866635477154),(299,12550823988),(302,105784551419031453856014366),(304,103916399468596),(305,169333179719700),(306,139100906020916),(308,1842126184121909273),(309,77077470622648143599534120),(310,1261074419674193925),(311,8053940326),(312,1153060608197230756),(313,14942322109752514502662),(314,117658012811350),(315,8449338455220539523112),(316,9076838540038266011791),(317,136351858229301),(325,11879702568),(326,9408979005958091751510),(328,103916265316404),(329,11879456808),(330,1040432680737505320),(334,572023679639683138),(336,186923486994452),(337,139100905775156),(338,7268589175524580106265),(339,127008962699471),(340,842263300809064500),(341,1134990677303009301),(342,851275997957562420),(344,8782597827190859078643406791180306),(348,1139514621251829812),(349,1022420481855488052),(350,1022418281489924148),(351,1139542110049198132),(352,15090877874001274118185),(353,968358592548855860),(354,8449437545957482864692),(355,828758549710569512),(356,65289927187891973176582196),(357,125354795540508),(361,5192923331156408854785504388055160),(363,96718751587158889660145689),(364,1008889885857587221),(365,633902378470275640024198561844),(366,85772107948053),(367,136901614051368),(368,5608481308422950846488),(369,85768417288264),(370,136351858229289),(371,123152215310377),(372,8449572640197643239464),(373,32038674262801896899411984),(375,126941712344346214680379418),(377,34088417624093),(378,633901773121809521683376537640),(379,945824577910268267877045223468),(381,3449113),(382,1130525566757953671),(383,239480748288977477774971589472576315725421406987649028),(384,1112515014391267380),(397,8389042205),(399,846777895552704564),(400,846777895284269108),(401,4685909881273503162393),(402,9408852908468806017232),(403,15436906617),(404,1139511871331786804),(406,860291444220592181),(407,1121520012541624372),(408,69827176546364),(419,3911169158622004813849),(420,1878070867628875802),(421,572010485164269593),(422,1860056473280094255),(424,14093884489946221633567),(425,126458199482454),(426,2080959),(427,9445881510652964102334),(428,9150157086440144248924),(432,572024229395660831),(434,69827377725493),(435,9335065933273613664462),(436,1531393204875075589),(437,32039855025574245369946130),(438,3911083585281550499844),(439,5608382224286366793752),(440,1441218408325832729),(441,122113314269310600025178129),(442,229256362385485),(443,123323420680535500646907970),(445,4686035998007733166104),(449,9408875429215923265689),(450,8781713155606768705588),(451,9482766002593492795444),(452,13691822212),(453,4021840609816753848364),(454,66526561099848),(455,125909249400884),(458,138546787024920),(459,4686017988557764313119),(462,981897982155620454),(463,887303695665373225),(464,67628085788694),(465,102770058924568306241675289),(467,1139540463332327612),(468,77078319195397383284564121),(469,32946918338680239438708780),(471,208915598762037),(472,68725315641375),(473,14094753694022233456687),(474,7600851282072303632424),(475,77078356160950272976724130),(476,1860034479557951510),(477,169328817643549),(479,76472712488368409553420340),(481,123709689569484),(482,519972560685190730473846523740230540312606),(483,15053020595190753755202),(484,123159664394264),(485,102266460979240),(486,139104127500494),(487,563005485268705353),(488,12581242458804897357860),(489,10331293639958386122772),(490,1842040974185308206),(491,9150598493086072537208),(492,1148541614735728785),(495,633902378470235105978284785821),(496,846779546632224820),(497,279256163923689480),(498,8523413693776159088713),(500,4021840619162602684460),(502,1153061708313092311),(504,3468379739159903068185),(505,1076430138319511614),(507,1121520016703037492),(508,9298280511169976664088),(509,479138343962291097193928092543165833510943),(510,1117016417008582684),(512,828752501322260532),(514,1878051626175340564),(515,193522435891294),(516,1540278906820091926),(517,16913186940),(519,140204712976613),(520,1031448572635545640),(521,572025879065436201),(522,125354527105048),(523,117654657089577),(525,136903627317288),(530,1035951066376306761),(535,940872212478510647980094488580),(537,29059686462),(541,1148557009174118615),(544,1072125291112309804341406187544),(545,8523849757),(546,154489773064237),(547,1144052852273717341),(550,963840147635052630),(551,136903627317300),(552,1144038014772559993),(553,1878126947084279861),(560,8389091350),(561,74357239927539943622254739),(562,14906365385719207501862),(563,1720444885033345071),(564,1153061707037991087),(565,1148544913673740450),(566,93096475620322620222119956),(567,9334881261495541506100),(568,117655865049129),(569,5192923325414048123108663245578281),(571,77380661330763833635692734),(572,169329421623301),(574,1387177408666705940),(575,9408956496201593987111),(581,9335124485017309995060),(584,11437368669356293341205),(585,1062975419294580776),(586,13909885432916423139390),(588,139648178307125),(589,1139536614974136360),(590,67798335410197147198196817669529288748),(591,51509735024641985656570093448408137767),(592,169328750534676),(593,123159664861280),(594,76776087812551869449257115),(595,1144040764491153529),(598,262470492037476332793393225774),(604,1585335794821341257),(605,4686036011202946547765),(610,63476884407356652264681572502118055961),(618,29058572317),(619,1008928926910218396),(620,1135043453593067613),(622,1585320401457192977),(627,1135034107744231517),(628,1040417283883409501),(629,1261048031395127313),(638,138546787033113),(641,2555846082366163931527589801771038),(642,2555846082063747991168796903096350),(643,139654957023358),(644,1031393042265546805),(649,1031444175261040773),(650,9076816018191838232699),(654,12987079838376689000521),(661,2576140869556192473976843096408108),(664,693278461854797997441634811929),(666,14906410421716353761321),(668,1153060609606852828),(670,140204712845519),(673,21475229727),(687,130870905833617037816217624),(699,4021840607618468773892),(711,17114800312),(730,1787965339506745350),(731,1819512527667970077),(733,1531393204606640157),(737,1639370194458083372),(754,1648378493358686254),(767,125358687854678),(768,1932114065640620063),(771,169328347742233),(775,139103255052384),(786,1135033558256656425),(805,127008962617540),(807,169328750534681),(813,208915598770235),(815,138555176222816),(816,140204712960220),(846,113945944534679554886189109),(853,14093884498192089202719),(854,1842030525804879918),(867,1396185706023608345),(868,1769950938648330244),(871,279249566853939220),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(877,117656267702335),(878,1769972931565568044),(881,153934379556871),(883,15238051006225121468441),(886,3318029),(887,8120664112),(890,3481873),(894,1153060608197230779),(896,3252503),(902,3514649),(903,3547417),(904,3186971),(907,3350811),(910,3514653),(913,250092300902470025000429789206),(914,139104932790487),(915,3547423),(917,3252517),(921,3252519),(925,14499618272979467206722),(928,1819512527466643500),(929,1842030525603495980),(930,125351238377502),(932,170428396429350),(934,1878038431565905940),(935,9298275991627162361906),(937,3547445),(942,139104933036216),(943,14942340130748496445506),(945,170426852696089),(946,307041168527758110209454997532),(953,3547457),(954,140204712976574),(955,8412152194057900466201),(957,309517049934562005756997263385),(960,139103724937437),(961,125352446582884),(963,1441321209106374676),(966,391846156487090201),(969,93700274415813142917406773),(972,3318097),(973,262470492148165809933201719312),(974,3318111),(981,572017632124321840),(989,1711436585126035507),(990,139103590449189),(991,8302007728900203028615),(992,12618036865013211799574),(1008,3449191),(1022,15301812265),(1023,227056332455986),(1025,1117012568181407864),(1026,684613669652701208),(1030,572025880273846364),(1031,572025878461734937),(1035,1153052361860325581),(1038,1711436586065690677),(1050,725163654659670032),(1053,8302025743848535490655),(1065,140204712960188),(1069,69827109027871),(1081,1139534415682314385),(1084,1139548160517439581),(1095,2150173131189928875084353894891550),(1110,139103322087600),(1112,9445746397715736240273),(1116,572023676686557213),(1117,1148541614803321039),(1123,175930383761439),(1124,21475328059),(1137,139653278580805),(1144,1711436586065633325),(1161,139653278580857),(1163,8120999966),(1165,15301812254),(1171,1261048029516038161),(1172,269899643983874462139260510214),(1176,589887),(1192,1387164214124453908),(1199,1117018059967111209),(1205,115460939060763134205345854),(1210,139653412798585),(1217,1387137825308483604),(1219,63473212971790566438557358302467293212),(1223,21475328031),(1224,12618036868861838114889),(1225,12618036870511105556559),(1226,2892057),(1227,414368550791331860),(1228,1148557009711014095),(1232,188022797295638),(1233,229256563826765),(1234,1720444882952806462),(1236,1148556458747240655),(1238,169328817643545),(1240,3383639),(1241,3383607),(1243,279252315633008660),(1244,34088417435670),(1245,16711950551),(1246,3416445),(1247,4612235510914550038588),(1254,126454038077464),(1255,227057674731542),(1261,1148557009912430812),(1262,1585320400450560031),(1264,210015244755038),(1265,391851654515171353),(1266,3383679),(1268,262463237855265752722788368388),(1272,1589823998802698269),(1277,977365239832772680),(1278,977347096280104984),(1279,1396185711593791535),(1280,1396185707030372393),(1282,186923150901267),(1284,1116961435118477399),(1286,210562987049040),(1292,51509735027119074365772026651791638532),(1294,1148555359436914878),(1296,3416405),(1297,4095636594410358423596),(1300,3514721),(1304,3449173),(1308,1148544913942167758),(1309,210015244730462),(1312,1116971880478351369),(1313,2629943),(1319,2891897),(1320,262470492037476332793191841836),(1321,1564845),(1324,1144040764491153481),(1326,66524010545172),(1328,572025880273715260),(1333,3416373),(1335,1153060606586618013),(1338,2213847999418284015624),(1340,436899746759082004),(1342,572024230267830320),(1343,3514709),(1345,1134990675491397656),(1353,1720444883154198590),(1366,1540298698364862486),(1371,1878069772278186061),(1372,170432825540646),(1373,1441185969176182829),(1375,69823015305254),(1377,140203236532443),(1378,1711554783766782029),(1379,9076816018191838306482),(1382,1261048029516054545),(1385,1585320401322975249),(1386,175930249445405),(1387,17114800344),(1388,3449175),(1390,1724930340168548422),(1395,8539156908491013206533252122353686),(1396,1724948482110046239),(1400,1135026966690889852),(1403,169328817643556),(1404,29058646064),(1405,10330568534579856269337),(1406,186923151294515),(1407,21475876912),(1409,1823994134646661126),(1411,1139514621251829917),(1413,4686022487209388245054),(1417,3514711),(1418,752135224309235720),(1424,1711437685778645084),(1425,170432825565222),(1426,15053020599040051101762),(1428,4685689184548448026632),(1429,169333179719705),(1430,126452360855639),(1434,436893148883689492),(1440,9445868003702574022860),(1441,139102583455768),(1443,1148555905367113890),(1444,563017030878871612),(1446,3210102804130436554759),(1447,76473265944715673285705885),(1449,1531279404817858633),(1452,14021056788620162900045),(1453,69219341839931097863897180),(1455,68725986730009),(1456,1787965337157812228),(1461,68725651185689),(1467,3547447),(1468,9445872500154771898583),(1470,15033172031),(1471,1153061709118496958),(1472,175930383654953),(1479,208924121587804),(1481,1711498158918287452),(1482,9445872497402972487837),(1483,34088081997846),(1485,1783483730447679532),(1488,141303955308668),(1493,1878069770264805436),(1494,153940822007828),(1496,106394917931039572162781278),(1498,139103590695076),(1500,169883069726758),(1501,1387137825643986969),(1502,69822545387545),(1507,8117414155484079988869),(1510,3579082725447514095624),(1512,11437445230549153341465),(1515,20892801507336),(1516,279244069295800328),(1519,270242367599198216),(1520,69827377725500),(1522,68723637919782),(1523,9076870067985174937806),(1524,229256563433501),(1526,136347495751721),(1536,170427859386399),(1537,136354877866025),(1540,1878069770600349756),(1542,139104865665144),(1543,8523538463),(1545,68723033817119),(1546,138553901154425),(1547,175925887311889),(1548,391851654649266201),(1551,140753461944496),(1552,571978045477560328),(1555,479138343962291101425352960164701283926060),(1558,74357239909522245437104278),(1559,1010191112170163810792387452994),(1560,79167588868105),(1561,314470321470415540720478142508),(1563,7969822193993922060423),(1564,3800443658183540654100),(1565,309517049676330112222436499502),(1568,77379554476576516559077533),(1569,93702598165043754723098630),(1571,136904298922168),(1572,125909249695949),(1576,83571004727320),(1578,15436029993),(1580,126458199326803),(1581,1108012517093875847),(1585,170432825565206),(1589,15385147558008279416877),(1591,1139540462862303355),(1592,1711437685778513980),(1596,14020966716627682312237),(1597,1720444885033402430),(1598,8120680496),(1601,138548934672445),(1603,77380587570812985120424005),(1605,138553766936697),(1607,1697904893777821703),(1608,210015244501051),(1609,12544240884267293581337),(1611,154487558275092),(1612,414368550791315464),(1614,1878038432035807252),(1615,1787965337627713540),(1617,193520556793887),(1618,4686035998008270356542),(1619,69825498669118),(1621,170428463259667),(1622,186923487027268),(1623,193522570109019),(1624,1148557008100319422),(1626,4685909895569302077460),(1629,414365252659126292),(1630,16643981375),(1632,136347965653055),(1633,1116962534630105183),(1636,140203236565158),(1638,8486074297586368815133),(1640,572010484359102495),(1641,1720545490481061935),(1644,139104932896952),(1647,3137817),(1649,1589840493758890006),(1650,193522435891280),(1652,208915598762076),(1653,4990044759108739292304481195294855),(1654,208915598639163),(1655,1720444884831576111),(1662,279256163923705876),(1663,170427591024662),(1664,1711436584051941421),(1665,153934379556869),(1667,66522131365896),(1669,214020291254243630300654520572190951052600703864324100),(1673,21476384830),(1674,14094897809210108289103),(1675,175930384293947),(1677,175930249535519),(1680,1026940575633997924),(1683,136347965653079),(1686,14093884496543492988990),(1688,572017632392921147),(1691,139104932896956),(1693,140204444491991),(1694,563017031751573564),(1697,1819512527466668073),(1698,1396185707030298655),(1701,1878038432035807257),(1702,1711471770773463132),(1703,136347495735337),(1706,572024229194088508),(1708,1585336894333091871),(1710,9335169515514481582200),(1711,1139540462862303419),(1712,1139547611433017559),(1713,462804790350093479192495440965841130143748),(1715,126450615779369),(1717,8301827550826086908040),(1718,122408425186410819356295234),(1719,119688342092277903713206338),(1720,193520556679185),(1721,995332902722109448),(1723,4685909895567288541209),(1725,1585335794821480477),(1727,3579091732646768836616),(1731,139103724937380),(1737,66526292525081),(1739,66498484090639526938181777),(1740,140204444491992),(1741,963817601807622152),(1743,572017632325533727),(1745,175925014814737),(1747,66526963810396),(1750,170427658002457),(1751,170429872594969),(1752,1116958680835891208),(1755,170431214927919),(1756,421967749342159459622477478531062644752388),(1757,7674638256168252850309),(1758,175930249420817),(1761,194069976522757),(1769,1153058408234418329),(1770,21475876924),(1775,1153047412648550576),(1776,1076430136238653488),(1779,37782842991578435641458692),(1781,7969822190145161560199),(1782,9335178527112722612397),(1787,129757876101284),(1788,767606847874518218509843103762),(1790,572025878327296031),(1791,129757876101316),(1794,1531279404817784852),(1796,1711543788650594349),(1797,572025880273862718),(1798,1639370194458026028),(1800,1062184593451138331420399943700),(1804,572024229797994543),(1808,2576128491667288936085707345477676),(1809,125909249327253),(1811,1531277204183556121),(1812,169328817643540),(1815,436886549196644374),(1817,69827377463325),(1820,126451957702686),(1821,841883855432596268745192841236),(1832,130855843766437),(1833,1139547610023649464),(1841,9335047910074916995096),(1842,1819630178432155689),(1843,1153060608197394608),(1844,140203236565127),(1846,1153061709118496990),(1847,175930249560117),(1849,119687567288493311217205314),(1851,66526628167748),(1852,1648378493358686257),(1854,169328347856925),(1855,32039854985041848588976134),(1856,1022421581635739802),(1857,222108462866476),(1859,11363757328498919055401),(1861,136904298659993),(1862,210015244730478),(1863,841883855432555728651830894612),(1864,1108016365720846471),(1865,208915598770267),(1867,1396172513494868009),(1868,1531279404146696212),(1873,572025878327058461),(1879,12130544221903226470881691335905116169),(1883,153933305774099),(1886,14093884496543895789647),(1888,15385039461172331847705),(1891,210015244632123),(1893,1711436586065690701),(1895,68727597301805),(1896,1711436585125765173),(1900,262474118076930293647676858374),(1906,1878056576125386825),(1916,1819512527668027438),(1919,3557023769),(1931,20669964317),(1945,56494339979130904604181674308669743110),(1948,14906410421716085211177),(1949,93098061459254595310264324),(1950,227057674961006),(1951,1116978479696379925),(1952,1144000077460652053),(1954,1008892088639291413),(1959,9150598491985956544632),(1960,123151745196057),(1962,15385147558008749203492),(1963,9335169517714511872120),(1964,1117019159478968393),(1965,9445795929614452129967),(1967,1143983581094977623),(1969,770030744659466982855438155796),(1970,1396252231980171289),(1971,136347495620631),(1974,262470492037476332790977044486),(1975,139653412798505),(1981,76473007690298641351983261),(1984,463918595878305799),(1989,68727597342756),(1991,123153825923159),(1992,106397868775004646683508752),(1993,69825498636313),(1998,9076811514592278274198),(2004,114861382656092462492909644),(2008,69824827269145),(2009,71946493676245762537683182017566621702),(2019,238051180036143),(2020,309517049787010571166598676524),(2027,1148554809211273368),(2035,139105067114660),(2055,1153060607593504956),(2056,1116978477548707933),(2066,9372062948129247821877),(2068,125351238369321),(2072,8486074287140672864309),(2075,1117019159478738985),(2081,9371513496329989578834),(2084,1035953268821925912),(2092,1035911482078208024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752866 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59e35c899905b5 0x332413582090465 0x85a0cfcac30c7a 0x191435c88130ee6) (w 0x26a400a84350496 0x2b0c35c8167033e 0x58431e80130bce 0x1172003c007004e)) (q (w 0x204c3a982b502ea 0x2812013c80b1442 0x65c6cb416781ba 0x204c3b9837082eb) (w 0x2de0fa80b683e7 0x2b1a0fac2bb1c45 0x12e41fd420984ae 0x94c4ee875e851f))) (q (q (w 0xa3420542b59946 0x31543ba8944851b 0xb6e19980070b4a 0xf0663585770015) (w 0x19f21f3c3e70715 0x12d44de8c091c1a 0x369c24e852687d7 0x2884002874316b2)) (q (w 0xcec19a88111452 0x26f433884b5171e 0x168470486451016 0x204c3b982db096a) (w 0x1c322880b137a 0x19dc25f838a85b7 0xb6c5be43358cf2 0x4c2358c5485b7)))) (q (q (q (w 0x1c2d28937000e 0x31f416d83fb8046 0x3324734821485b7 0x107e14c8e86842b) (w 0x1ae44cc817706cd 0x25120bbc50d0c7e 0x8544a54367881e 0xcdc15a8740881f)) (q (w 0x302467683e6866f 0xc444de84b50016 0x3e4421180348017 0x1d0c3cc8b590a4e) (w 0x73c25a8ced0e82 0x399a0e7c9bd1442 0x293c0e743e78d62 0x112662a8006839f))) (q (q (w 0x214c09985ef0571 0x2c0c75b44758c7e 0x73a23dc0050da6 0x12d4680828704fe) (w 0x17345d841cf937a 0x10ec1f684df002a 0x179c13e86b10a7a 0x19a42888a1c87db)) (q (w 0x8541c285c9002a 0x25ba21dc5e7054e 0xa321b3c36707da 0x28a41b38575081e) (w 0x112402b86451022 0x1c16d85a10b4a 0x26f45c781ce851b 0x19c425a86451016))))) (q (q (q (q (w 0x1c16d85a1051a 0xfec00385a51272 0x73e1418ece800f 0x346c0e7827f051d) (w 0xc440d4427f8a86 0x2b0c40b8014851b 0x4aa147c5e70d72 0xb6e14c8db705fe)) (q (w 0x62217fc0751d5d 0x28a418b8d7b097a 0x72c03841899022 0xfb61ff801486cf) (w 0x28740ce81eb168d 0xfa0cec0130bce 0xeac768403f8b3e 0x4c235421f843e))) (q (q (w 0xfee2d289448757 0x6540c980c9029d 0x1d4c2dd888a8193 0x53e4058a211026) (w 0x2d668b80b502bd 0x3a320c9c0fb1131 0x1b220cac5b30b5e 0x124437f845d08f2)) (q (w 0xa6400281271bf2 0x7ac5a7416782ce 0x103e3c085c70936 0x28842e385570745) (w 0x155c207898c8747 0x25d448981370c82 0x19144058007130a 0xe9c5da41378026)))) (q (q (q (w 0xc9c60a85c7074f 0x3b646698362881f 0xc0c182840f0aea 0x12a471481b30482) (w 0x49c0b384910abe 0xcfc1bd80fb1646 0x1422f8137032a 0x204c3a98b770ee6)) (q (w 0x20244f2880b1442 0x167c4a341378c8a 0x1cb413e8f3b15fe 0x434034847b0176) (w 0x9ec683826d0366 0x4940738bbb0256 0xa640038643026e 0x204c3a9870f0ee6))) (q (q (w 0x1c0a741378c8a 0x361a0a7c1370c8a 0xb2c0ac88890882 0x3c5c0ca837b01f6) (w 0x27944098753000a 0x305207dc6451012 0x3ac5f480270b8e 0x202c1938159096e)) (q (w 0x117c07d814e804f 0x158c4b440fb826e 0x1416580291c4e 0x1240418180829f) (w 0x6cc0a7855b1b0e 0x15d407d80e71776 0x1d4c5108137004e 0x191400288131016)))))) (q (q (q (q (q (w 0xb0459240278532 0xd44528404989da 0x49c4f440fb9866 0x2ddc500833f0352) (w 0x1b614d806c826f 0x1dc417d8a290489 0x1e1c19b414f8ede 0x29ac1a080e7029e)) (q (w 0x56638787d10e0e 0x5743d5842705d5 0x57619f84ed02fa 0x1aec29e83df13b5) (w 0xfb452841678026 0x403c181830d14de 0x1b406d83030303 0x4c19f8b9504b2))) (q (q (w 0xd7c52184908353 0x602120c33f009a 0x2e5412c8303060a 0x9040d441818026) (w 0x96c04f41a98302 0x178c34f87ab1062 0x229a04fc33f09da 0x1f441bb427b977a)) (q (w 0x1ab452882b10846 0x57214dc305061a 0xde43de415d9866 0x3b0464e82b712da) (w 0x1db4158ca6b01ce 0xa2457c42c186be 0x35fc29280750fa2 0x1b746b684230e8e)))) (q (q (q (w 0xb041868ef914a2 0x24ac4be8cc100da 0x1c9c064407581ce 0x3ec3d5883104be) (w 0x13c4064c21d0bc2 0x108c2ef817c81f7 0x18b4349417d89da 0x121c0b38498843b)) (q (w 0x17ac4bb41678e4a 0x29bc2ca8b07076e 0x5a44b688030b9a 0x18fc33086b10a7a) (w 0x269474c425f8026 0x1f243e38a2113ca 0x108c0ae85250b4e 0x3be452887eb1ada))) (q (q (w 0x36c036830d0d5a 0xcfc14c892b12fa 0x904157829a82bb 0x24ac4be815d01ba) (w 0x50473c8cd082bb 0x240a98e808283 0x107420c80a90b0e 0x26c11b81db076a)) (q (w 0x65c5e380c30182 0x10b44238293011a 0x156c32081410842 0x13c406485a712ee) (w 0xcfc0b188a706aa 0x1fe43f4822104b2 0x24ac4c5809f0ebe 0x3dea054c01312fa))))) (q (q (q (q (w 0x165432a896d1bda 0x4c12c8b071c32 0x2c9438b80a88183 0x57412c809f160e) (w 0x12cc255845f10d6 0x97c4c5892b12fa 0x169a054c0130952 0x1d7c36a87e900c2)) (q (w 0x43404f80c1164a 0x2a44dc8075020a 0xa6412f898b067e 0x24ac4be84b30956) (w 0x90406d40758952 0x1d603a8942813f 0xc0c2ca8d3712d1 0x6a404f826f127e))) (q (q (w 0x1422f81670d76 0x12a425584b300ea 0x2a62e3860c80eb 0x21c2060c0752021) (w 0x30e25b884d1dfe 0x276c0c385110799 0x30a064c0130a7a 0x30431d875d05be)) (q (w 0x30626c807580ea 0x13f41fc8dd310d9 0x1c5c07d40c39742 0xc140be8b2514a2) (w 0x12ac0268345061a 0x20c0b188a90966 0x5c4bc8981125e 0x30425a80c3128a)))) (q (q (q (w 0x3062ce807580ea 0x1c1c4b68a6b0745 0x39c4a183d30b46 0x1d425a898912ee) (w 0x30cc02484c48187 0x171c32789831316 0x29ac4f287710cc2 0x1c1c382870d12da)) (q (w 0x12a44a183d30b46 0x12cc255892b12fa 0x30c25b888701ce 0x30e03a84b51312) (w 0x211c2ee82871b3d 0xc0c0ba8c491ca2 0x10c026838903aa 0x19842e38dff1316))) (q (q (w 0x353c4b685571b0e 0x12a445380d71312 0x30c43584b500ea 0x28ea061c4b7110e) (w 0xcac6f680490caa 0x1d340ea876d1056 0x6cc4c583790086 0x361c33085c71bfe)) (q (w 0x12a44a185a312da 0x2624495897d00ea 0x30c25b8887096a 0x10e4a180c112ee) (w 0x12dc44181812061 0x1aec25989210956 0x12a4064897b12e6 0x5c25a8979002e))))))) (q (q (q (q (q (q (w 0xa0c55d40c18086 0x124648869f1866 0x26cc5bb876b1062 0x1260f1833f1646) (w 0x18a45da839f0ad5 0x121c39240c38a72 0x1aec2e380c281f7 0x5062ce893a8187)) (q (w 0x1aec5ca82270186 0x14d2061c0130952 0x1c343b882b502b2 0x29ac327870f0fa2) (w 0x1e409888a90e0e 0x2604155886d128a 0x30e2cb80c3125e 0x1244c6415381f6))) (q (q (w 0x121c25984ab15ae 0x54c4c080c3000a 0x1242ce82e28093 0x1d425a80430182) (w 0x126067895a8087 0x218203acad712c9 0x18ec6b08f5101f6 0x1c60e680708183)) (q (w 0x2182060c0430181 0xcd2061c0431ea2 0xecc32b84ff043e 0x20c403a841f13c2) (w 0x165c53589bd0ed6 0x30043ab89b316ee 0x2464188889d03c6 0x106c243801712b6)))) (q (q (q (w 0x197c25f84af0186 0x1d64dd80430182 0x1c1c0d98c871a95 0x171c181813114ea) (w 0x1e42d1896d02d6 0x1afc43580e71286 0xf5c5d6817a8183 0x211c439819b0526)) (q (w 0x30e43580e709d6 0x25dc32081eb1729 0xac418185950246 0x7c4b680c30e0e) (w 0x21ac35f80c11286 0xbec1e940c18026 0x21aa067c3630ede 0x54e03a88a71dfe))) (q (q (w 0xb4c2a4843507ad 0x195c0c141598d7e 0x229c26f850d1316 0x13fc494415d8622) (w 0x3145a48d5500a2 0xd1414c80db157e 0x152435c898b0cae 0x5644c4831102ba)) (q (w 0x229c0cc84851256 0x12a4021896102a6 0x5fc00a405180ea 0x31635f810b16f2) (w 0xbca06dc97d0059 0x1734309810b84fa 0xf5c29b88a7068a 0x221c06281590d7e))))) (q (q (q (q (w 0x144254815d890a 0x10c03a896102a6 0x59c06d898882cf 0x14603a8051110e) (w 0x10d400a8ac302a9 0x262c06dc3251176 0x25840a9848500a2 0x10e254804300ea)) (q (w 0x3af2028c4b512f1 0x294203ac423141a 0x22c08e415389fe 0x59e6ef896c82ab) (w 0x211c520842d1799 0xc645cd416b9286 0x10a46b741758616 0x11602288a682ff))) (q (q (w 0x21ac44380d3114d 0x96c21484ac81a7 0xd7c57f85270a3a 0x1dc43e88b231526) (w 0x1c3438789b313ca 0x229a0c0c33f0e0a 0x10dc11741838696 0x5a440185cd14de)) (q (w 0x18fc358853d0cc6 0x5ac4c4827b1316 0x258402180e716be 0x34e43580d30026) (w 0x149c01883dd06d9 0x1f44303845708ba 0x1c1c3878a6b1442 0x4c11b403181ce)))) (q (q (q (w 0x5ae0098b0682d3 0xae20c3c0130559 0x4c5a741978026 0x7360098b948353) (w 0x9220eac01304a9 0x4c06541db8026 0x87e00983b68197 0x9da113c013077d)) (q (w 0x4c1e5422f8026 0x16e009805a846f 0x4ca120c0130495 0x4c23a41338026) (w 0x184c14988468027 0x3d5c383843109d6 0x1afc2e3801f0562 0x9264a1886b01a6))) (q (q (w 0xc3c0218dfd114d 0x2dac4c4424b910e 0x21ac021824904ab 0x1ea2124c887061e) (w 0x250c649827789aa 0x221c124896d10d6 0x1afc00f42498086 0x95414dc4d104f7)) (q (w 0x92443580d30086 0xdf464b80c28557 0x34c435804301ce 0x924155896d04aa) (w 0x30e4a1886b0086 0xc3c1e984050e0d 0x30c021888701be 0x134406040c390d6)))))) (q (q (q (q (q (w 0x10c12a80c301a6 0x18043ad40c190d6 0xb3a061c34f1d2e 0x1d5c2118a7f02f2) (w 0xeec202851f0ea2 0x137c075829913e2 0xcb44538cb1067a 0x214c2e38573038e)) (q (w 0x1db46ea898b12fa 0x11741bc830f080a 0x1d4453f8e0512da 0x3ac02189431e2e) (w 0xa643a740d3910e 0x37c2ce80d281bf 0x24c45340d39286 0xffc28588b1108e))) (q (q (w 0x5dc4c5815d1eae 0x24ac4be80430d7e 0x3042428887061e 0x9f41be81668127) (w 0x10d421e82f308b6 0x11dc26d80650666 0x1ae41c180db01fa 0x2624016898b0a1a)) (q (w 0x1c7453f8db70126 0x3c5c3a587511366 0x221c4be804301d6 0x258424282991286) (w 0xb6060897701a6 0x204199810b183d 0x409435885e70eea 0x221c4b0802d061e)))) (q (q (q (w 0x17a4055406581be 0x262c0ae8f570127 0x19424286bf02ee 0x2622055c02d0182) (w 0x262a055c0ab0496 0x19401680ab0756 0x2d840488288805b 0x8f436e8b9b0e8e)) (q (w 0x5240a381e706b6 0x36dc187818d067a 0x12440bc40658532 0x24619f8b2302fa) (w 0x1f242f081bb14a1 0xc34182817d0c2e 0xd84653852100aa 0x156278804d068a))) (q (q (w 0x25f44958043114e 0x2ae4bb898b1286 0x262429e8d5d04bd 0x31ac0fc800a81a7) (w 0xd7c5f2876d03ca 0x2e1888299067a 0x6d41f540d381a6 0x34c45340db9eaa)) (q (w 0x250c4bb802d0086 0x304a055c9610156 0x12143df40d383c6 0x3ae268815881bf) (w 0x3ac4c4804306c9 0xb406084850332 0x3f41d4898a81fb 0x2ac0cc848501d6))))) (q (q (q (q (w 0x262a055c0c1005a 0x342c2a140c181fa 0x37408987730e4e 0xc3418287d101da) (w 0x329c2908cb519c6 0x24ac4c584f1009a 0x307a075c33d12fa 0x1ac40408a6f03b6)) (q (w 0x25b2040c5e70eea 0x229a07ec1f908a6 0xb40b1804301d6 0xd7c07e876c81d7) (w 0x26244538311067a 0x258401680eb0102 0xeac060402d8156 0x213a016c02d0156))) (q (q (w 0x2884048408180aa 0x149c3e887c916ee 0xa340d2405580aa 0x2ea048c33f0622) (w 0x34da055c213015a 0xd9404f89790606 0x1da056c01712f6 0x1d4438387c914fe)) (q (w 0x1de07389ad080a 0x329c0be8269185d 0xcfc02ac18100aa 0xc44002898d1302) (w 0x2b403b83031a6e 0xc0c04f40ad88be 0x251c5af89451a6e 0x3a3204fc45f015a)))) (q (q (q (w 0x115c08a86170bbe 0x27943868a7f004a 0x2574236874b0ea2 0xb6400b89bb12b6) (w 0x26ec04f89651272 0x21bc0408860804b 0x14433886510ba 0x9600b89bb004a)) (q (w 0x29e4035817f1969 0x259c1be806101ce 0x117c02a833f0532 0x16544b44055867e) (w 0x1400b805512e6 0x1d4c0b282da80ab 0x38ec3d4877316ee 0x32d408684ed0062))) (q (q (w 0xa6419f89b700da 0x24fc49e893b01ce 0x14012801700aa 0x1ea47e38b9a8063) (w 0x1847028997193e 0x39c471830d060a 0x251c4b880770532 0x14018897b130a)) (q (w 0x24e2018c025002e 0x120c02ac959084a 0xc401280170e4a 0x1845b5865e80c3) (w 0x165443240318062 0xc4431885d002e 0x96021802d004a 0xcb2018c59d1141)))))))) (q (q (q (q (q (q (q (w 0x8342b9406194a6 0x135c1f783f507ce 0x17bc0b580611962 0x32469b85c7043e) (w 0x1862c7851b0c76 0x1860308b5f09f9 0x39c1be8139132d 0x2262035c93d12ce)) (q (w 0x5c0358eff0e8a 0x7dc2c7406180c2 0xb4021802500c2 0x1844dd8f5080c3) (w 0x1944274061805a 0x1d4438e817102de 0x1014159876d0eae 0x398c18182dd109a))) (q (q (w 0x1429e80c91a6e 0xa6400b886510ce 0x21b4005884e80cb 0x5c43280650017) (w 0x213413b8e0480cb 0x14f40648e6305ba 0x219403288630016 0x21942ce885d002e)) (q (w 0x2182005c85d002e 0x94030800b1a76 0x25e2005c02d0086 0x30c4544025849a) (w 0x22aa030c0250826 0x1844bd898d01a6 0x18620d801701f6 0x18407d80910cbd)))) (q (q (q (w 0x5c20d8f6f0836 0xb4005848715ae 0xec4453400b8086 0x140c4d0402d9312) (w 0x278c3a583991362 0x10e02b83111656 0x186566899509b9 0x1a62032c5951285)) (q (w 0x349c4a9406b95ba 0x254c606802c80db 0x6e41e8402d8016 0x7e41e0407796a6) (w 0x3b418889bd1756 0x15a040c4b5031e 0x177463d409f9412 0x10c41208e6c815b))) (q (q (w 0x9d442f40c18a1e 0x32601b89548187 0x39fc03d84290779 0x264c56984e11ce6) (w 0x1e143d687c91322 0x1ee36486e9087e 0x1ec0fc8c6b07d5 0x3e040ad85b50fe6)) (q (w 0x2d7c188843f0532 0x80203dc0ed01ba 0x305c50c846500fa 0x1db43ab87370dd2) (w 0x78c04086d30d92 0xc4421f82991f02 0x1f607680dd16be 0x10a040c087109d))))) (q (q (q (q (w 0x1e34002874b0ffe 0xc4414c8b2b021e 0x2dac25784bf087e 0x78c5dc82628087) (w 0x13b403a40878532 0x2c07980c880eb 0x3f9c29c40d3805a 0x3ce7d880d281d7)) (q (w 0x1ffc7088043068d 0x2cac087874b0ea2 0x2d7c073843f0532 0x3cc069800500ae) (w 0x34e00b893c8087 0x231c44c40f3805a 0x177c1cc806a81fb 0x944bd406b89f2))) (q (q (w 0x21ba012c02d002e 0x31c28d802d1fae 0x42e00580430186 0x26141c9807b031d) (w 0x14016801712f6 0x30c0638057096a 0xb7c2c7800b0086 0x399203dc10b005a)) (q (w 0x1b4c18880db0eda 0x16d43f781b701ba 0x1402b84b5031e 0x10fc14c807b169a) (w 0x25cc00580430186 0x1dc2ce802d002e 0x12d421f807b0622 0x2c02180c300ae)))) (q (q (q (w 0x944433808080ef 0xc4401680770792 0x2c02180c300ae 0xb400b905880f7) (w 0x2b5c01240818086 0x167403d4025805a 0x12240618095004a 0xf24016807b0102)) (q (w 0x96005804300ee 0x217203bc311014d 0x3ca03dc043004a 0x3fc4a34081804a) (w 0x30c02b831b004a 0xb7c2c7800b0086 0x33a2053c07b005a 0xa6403e87ff1036))) (q (q (w 0xb4053818f01a6 0x12d4012843f000a 0x30c02b807b0422 0x379a03ec00b0086) (w 0x2447c080dd01da 0x1ec1288299010e 0x10fc035807d005a 0x10c06180570cae)) (q (w 0x9449f89470016 0x1f42448ad70102 0x213a005c07b005a 0x3a344c24025872e) (w 0x4da016c5b30b5e 0x10e5bb8c63020a 0x3a62023c0470015 0xe5c44d407b8c2e)))))) (q (q (q (q (q (w 0x206003897a80fb 0x32ac093825b035d 0xa6419f8b2315fe 0x19144098b770ee6) (w 0x2c2cf80050016 0x1afc3c0801e810f 0x246003898c803f 0x1c283802712c9)) (q (w 0x244a053c00b0122 0x29c0488007003e 0x3cf2053c00b0102 0x21c40485b30b5e) (w 0x169400580a70c8a 0x38c02140878016 0x1425d800a8087 0x31e00388aa814f))) (q (q (w 0x39bc13683af007d 0x8e43b9870f137a 0x3e2c37788131016 0xfe188800b0c8a) (w 0x21a069c00712c9 0xfe00585a5007e 0x2612043c4350785 0x166401f40db800e)) (q (w 0x351408d403f8016 0xc0008c431db2 0x1c0439587330386 0x11f432b834d02ea) (w 0x1d4c6c38e2910da 0x204c40481b316ee 0x2194433864514ba 0xa64005800710de)))) (q (q (q (w 0x361c4364001807e 0x167c00040038366 0x601f800b082a 0xadc121800310c5) (w 0x202c3a989bd12a2 0x1914186803f1026 0x1c43788650002 0xea000c00b007e)) (q (w 0xb62001c30d0356 0x217c4328027003e 0x2c01f84150002 0xce41f4881c8003) (w 0xc44530869d0686 0x14000886d0cae 0x191440589bd0b3e 0xfc005800710de))) (q (q (w 0x218400f886c8003 0x213c1a2804d0d3a 0x10543228001061a 0x14005800710de) (w 0xfc402803f10ca 0x600585990016 0x171c6ff801b08e5 0x1afc15385571b0e)) (q (w 0x28e410a83568077 0x1694000403f8d72 0x12444140018016 0x127c591404992f2) (w 0xdc4063404d867e 0x3b6003897081c7 0x191400089110325 0x1fc09840f38016))))) (q (q (q (q (w 0x39c32783690256 0x21ec14d88991276 0x24444a28939008e 0x204c3a9870f0ee6) (w 0x2c322880b1442 0x77426f896a808f 0x2ddc19f8b230f26 0x1fe40489e51026)) (q (w 0xb400080f3008d 0x1c322880913ca 0x2c00389470016 0xc3407e40478002) (w 0x251c32288130ee6 0x4023800b000e 0xa643a98042808f 0x24fc4a380bd000a))) (q (q (w 0x4023800b000e 0x11e00389468087 0x253a05ec057126d 0x1c28340e780ae) (w 0x21ec14d893a81e7 0x3fe2ba8c1481fb 0x2a085c0071115 0x444c831110b6)) (q (w 0x2c00080470086 0x10c000885c8087 0x10e25d89568003 0x44e251816d12a9) (w 0x1c48980050975 0x9f46f0411b8016 0x173445684df0c12 0x6c00a80c5086a)))) (q (q (q (w 0x1afc5bc833f0126 0x4242811b1916 0x2c2ff80071226 0x2c193800b03fe) (w 0x44c00380428237 0x10e00080050016 0x37419e81271f65 0x202c5bb80771156)) (q (w 0x29c18886451026 0x1c2ad80050532 0x20ea03bc11b0016 0x177400a869f086a) (w 0x16247ce819901a2 0x39f40ee81011112 0x27941d28b2318c6 0x202403f8b770ea6))) (q (q (w 0xcfc14c86451026 0x155c153801f0122 0x424286410016 0xc0c3c08692803f) (w 0x6cc3a9866715ee 0x126c6c3881302d2 0x258c32281eb0b8e 0x10c3208077003e)) (q (w 0x7e08d800b0aae 0x2040538ccd0091 0x1a7200fc00b003e 0xa3a021c0050db6) (w 0x2a024c6b90182 0x7c00082110046 0x114c5a980a080ef 0x2cc2238947087e))))))) (q (q (q (q (q (q (w 0x202c51080070a36 0x1fe338800b0c8a 0x1c03f804312ad 0x2c2ba80770c8a) (w 0xd3403d894a8087 0x12840d9804d1b0e 0x1254093800d0abe 0x141c19f83970006)) (q (w 0x10c20580bd01ce 0x1c0008125000a 0x1d4c5bb87731012 0x19144058a211026) (w 0x9c005857500ee 0xe005857500ee 0x15c2518509094d 0x2c001816108a2))) (q (q (w 0xc4469e400d8002 0x3600686570016 0x2c00680230945 0x2a006c0570002) (w 0xd4a021c33f0346 0x360058003001a 0x9e00680270015 0x164c4a280fd1271)) (q (w 0x117c013801f0b32 0x2c45c800b001a 0x9c00f85991132 0x36006845f0016) (w 0x7e25f84af0789 0xc4ba80430019 0x11a001c00b000e 0x16940028939053a)))) (q (q (q (w 0x2512006c00b0006 0x1ff4023803b049a 0x166c2d2800d18aa 0x14a006c0030016) (w 0x2adc25189b113ca 0xe3432b880b1012 0x251c322843f0046 0x405e8937127e)) (q (w 0x1c001859b0b4a 0x824000c00d0016 0x413286fc8007 0x402c864c8017) (w 0x4174885e801b 0x16f415d856c804f 0x1694023403b8606 0xfe01f89768087))) (q (q (w 0x31e469680b506c5 0x204c3b98005067e 0x20244f2880b137a 0x31a026c6570c8a) (w 0x12e461d40538112 0x3a3203bca9306be 0x119c03b407b8af2 0x1c3c4f287710fa2)) (q (w 0x195c03a87050e1a 0x1de0fd876280eb 0x1a4520829306cd 0xbdc4f0407f8002) (w 0x24632b8b811a2e 0x20243b989e50086 0x15d432281cf1026 0x1e46d840a198aa))))) (q (q (q (q (w 0x1e46cd40a79286 0xa2c02d40b583c6 0x2f6000818704c2 0x3060008879020d) (w 0x31e5da86291a26 0x6b459040d18b8e 0xe54541801d01bb 0x1dcc51089bd01a2)) (q (w 0x21bc409880b067e 0x8b443580070c8a 0x2cd2073c0010396 0x3c405482e10842) (w 0x16c1098009057e 0x99406b80410516 0xaec15e8379032e 0x72c2e38bb50926))) (q (q (w 0x137c4df40418002 0xc0c711862f0902 0x8dc12b820b041e 0x21408f80bb00ce) (w 0x72c1808233096a 0x72202dc0010cae 0x222a045c0090116 0x16c4c580a98162)) (q (w 0x12d418082330116 0x40e5822f048e 0x203401d801c80b7 0x16c435886f1506) (w 0x39c02083950396 0x6201dc001004e 0x2b4c10787c901ae 0xa4c11b884704ae)))) (q (q (q (w 0x8cc04580850176 0x91c44383171286 0x18fc43584b5045e 0x1041ca803b000e) (w 0x401381cb01ce 0x1c012886e8077 0x31c2012c86b10ce 0x242020c00101ba)) (q (w 0x15d432b833f18f2 0x93c28a867480b7 0x192c2b785bd002a 0x9fc41a803d1bfe) (w 0x2614223810b15a6 0x1904153805b008e 0x62428d8c550aae 0x204c3b98395000a))) (q (q (w 0x20244f2880b137a 0x432288111452 0x262c25a8358807b 0x401d8395007a) (w 0xa446378e8c807b 0x1e042458d870bba 0x20244f285c718aa 0x5a2023c0010c8a)) (q (w 0x17ac148805b9abe 0x1e042458d870042 0x10a048c0010b8e 0x5143e84047808e) (w 0x229c1b08d590c32 0x11c0488c028163 0x300a01ec03b007a 0xec01e80070876)))))) (q (q (q (q (q (w 0x2841ca403d8002 0x37dc62a40478002 0x65c02d40918b8e 0x1e04245805b8bd6) (w 0x171c04881d118aa 0x40da023c001008e 0x12d41ac898b0876 0xec0238943072a)) (q (w 0x1e0481b40918002 0x250c151846f043a 0x2c2050c0010b8e 0x12dc009898b03c6) (w 0x28600080a1110e 0x1e04245802100b5 0x2442e380a112ee 0x401d803d008e))) (q (q (w 0x1c03e89568077 0x1401d8953129e 0x65a012c005004a 0x22c15d8085058e) (w 0x72c1238d87176a 0x2cc054403b8002 0x8bc01d83950106 0x9400381cb01ce)) (q (w 0x2cc088403d8002 0x9cc741404788be 0xc5464783a10812 0x19f43dd80ef155a) (w 0xa842de802f0cea 0x28844de89b11bfe 0x202c404837912f6 0x62473b85a50b36)))) (q (q (q (w 0x3d7c1ca843f0c8a 0xf402380f3130a 0x94003845f000a 0x11c437402f8002) (w 0xbe0128007005e 0xf602b84b50295 0x41c78631016d 0x94017809e808f)) (q (w 0x149c1018b24804b 0x18441b3842100d2 0x1d2468a85dd03ba 0x1b0c3b282ed1d8e) (w 0x27fc11d8029009a 0x6541af80d104fa 0x1c28d833f15fe 0x1c3c5bb87730396))) (q (q (w 0x27944058a211026 0x19144088a291012 0x18a4060402f8002 0x72c2e38bb50546) (w 0x9a4217404d8002 0x3a3c28280e5195a 0x2d647048403006a 0x26342238ce5080e)) (q (w 0xdc4014810b009a 0x26f4514802f130a 0x20443b9870f1442 0x156c32288131016) (w 0xa60128005000e 0x2540258f93088d 0x345473c402f800e 0x11941768ec703c6))))) (q (q (q (q (w 0x65457f835f1a86 0x38a01ac7f9067e 0x340c23d8035130a 0x1c3c4f28a290dc6) (w 0x2024408877316ee 0xa400386451026 0x14c2014c025005e 0xa8c1d3402f995e)) (q (w 0x12a425a89890b8e 0x41a025c0010396 0x451089bd1726 0x57c215852a809b) (w 0x2bfc6728e8d19a6 0x1db43ab87c91056 0x329465384ed009a 0xcfc1818309062a))) (q (q (w 0x432b81cb17c2 0x8a415d8b5a80b7 0x26cc67f8a508107 0xd8c38284451a36) (w 0xcf4122814f1946 0x148467284030212 0x250c45380918972 0x3d9204fc04b12fa)) (q (w 0xfac181804d0c32 0x38244a182690fe6 0x1dcc5bb870f137a 0x156c04f87d10f92) (w 0x27e000804b0396 0x28600981831315 0x27c02b898912a6 0x261a025c0010096)))) (q (q (q (w 0xa0c1f184df13ca 0x33c03c82fd0e0a 0x9644a1848f07a6 0x35c0e880090352) (w 0xcfc1c3820b058a 0x262c34a8693043a 0x4c2e382a30652 0x12d402b898912a6)) (q (w 0x25f4092851b0952 0x20a04fc00102c6 0x26f456240838002 0x328c3ab879b1442) (w 0x3ce2054cce50ec6 0x1b8c23d8ced1c12 0x370c3b9870f137a 0x229a058c7d10f92))) (q (q (w 0x12c4be89430ef6 0x2ce0128029000a 0xd2050c0010141 0x1c344d989e50ee2) (w 0x94c0178d6d0e0a 0x254a01ac5210a3a 0x2cc02b89890142 0x1402582e5013e)) (q (w 0x12e0148025024a 0x1fc438389bd1f51 0x148425c8d6d005e 0x60a04fc51d0cae) (w 0x4c4a940a1896e 0x2ce00080571312 0x8f408283d305fd 0x2b5409581310676))))))))) (q (q (q (q (q (q (q (q (w 0x7c43b6870706be 0x250c05983170032 0x221c79f80a11316 0x9409280050096) (w 0x16466c40198052 0x2bf2012c001072a 0x12dc3b68abf1442 0x21346ea837903c6)) (q (w 0xa8c2b9886510de 0x171c07d808f0606 0x400b8d370026 0x15c0618025072a) (w 0x9600080190c86 0x12d42c7803d2085 0x113c0c88025087e 0xa60008019040a))) (q (q (w 0x19c4025ca8306dd 0x162012c0250052 0x94437858f139a 0x400c80170052) (w 0x273c3828244804b 0x22a4014c10919c6 0x28619f898103fa 0x2de000826107c1)) (q (w 0x2512060c1f50451 0x3466c8ba10142 0x32431d80590b1e 0x21ea050c00100ae) (w 0xa8c2b98947054a 0x171c04780130606 0x15c06489451a6e 0x28a401a40cf8002)))) (q (q (q (w 0xd7c0708771110a 0xa8c18184a907c6 0x34dc35d808f01d6 0x1e400b833f0c4a) (w 0x326201ac001019e 0x15cc2548f4106f2 0x171c04780eb0546 0x4092898d1a6e)) (q (w 0x4d45eb88a881a3 0xd45d080d10026 0x15c06480cf00f2 0x9400280010142) (w 0x1cc05440138032 0x33942018109067a 0xd625a80b1080e 0x251a039c3030105))) (q (q (w 0x16e25a893f00b6 0x1ce32b807317c1 0x32ec4c780d70801 0x22ac000814f067a) (w 0x163c02d8073130a 0x425a81cb00b2 0x78c01a889880b7 0x16c00b893f127a)) (q (w 0x2f5c0f1826e806b 0xd401880790ef6 0x14321801700b6 0x4e00c80250026) (w 0xbec5148253005d 0x30200cc76f0ee2 0x72c02c80258002 0x15c064402f8002))))) (q (q (q (q (w 0xd60a7898e8063 0x17ac245809502d9 0xe5435f800b02d2 0xea02dc0010042) (w 0xbd201dc001045a 0x1afc13d801b0862 0x4009803b10c2 0x20e000820a8077)) (q (w 0x892050c001041d 0x411440a98002 0x30600080f08163 0xc72067c00102e5) (w 0x412b40d18002 0x386000826481bb 0x74a071c0010381 0x415140e58002))) (q (q (w 0x3be000818681cf 0x1dda078c001032d 0x416140fd8002 0x41e00082c8820b) (w 0xc02088c0010461 0x418f411b8002 0x49e0008328823f 0x3d2098c001089d)) (q (w 0x419740f58002 0x4de0008384826b 0x8209cc0010729 0x410240218002) (w 0x3de00080f6828b 0xfda0a3c0010551 0x411341498002 0x56600084108297)))) (q (q (q (w 0x162047c001011d 0x40e540598002 0x576000822c82b7 0x8d20b0c0010641) (w 0x400741658002 0x59e00081c4801f 0x8ba0b5c001048d 0x4135416d8002)) (q (w 0x5c6000848a82df 0x50a07cc00101f1 0x408141438002 0x5ce000818a8207) (w 0x8ca099c0010265 0x40cf41758002 0x5de01d81388003 0x2fb20bcc59b12c1))) (q (q (w 0x44c07d817d8b36 0x5dc09c801300ae 0x26ec2cd886a81f7 0x3ec4308b4302ff) (w 0x3ee0bb81390026 0x106c260801d12c1 0x760ad83c910fe 0x46c711862f1859)) (q (w 0x18c0338485186e 0x5ac0458085027e 0x30e2031c15b02ba 0x8c26089431ece) (w 0x944031802707fa 0x28418180d7003a 0x2ec11b80dd0106 0x5b40b5808b010a)))))) (q (q (q (q (q (w 0x56c2ba801302ba 0x26ec628886a803b 0x3ec00e801310c2 0x16408d800c80c7) (w 0x8c43580678d82 0x74430806310be 0x7607d801302b6 0x4c1e4813102f1)) (q (w 0x110c4434063803a 0x21657486aa8107 0x22e5f68145188d 0x4c045859d13f5) (w 0x18e00e80630b36 0x2182045c1451d15 0x74009806302fe 0xcfc042884e8143))) (q (q (w 0x21ac0f18d9910de 0x16744fe40858046 0x28442f8023010a 0x4c00e806310c2) (w 0x3c4637401d81f6 0x1e042ee85eb0d36 0x5a2031c5c702e2 0x288c042c00304b2)) (q (w 0x16f42e4865b002a 0x31e42ee840d026e 0x4e432b8e0b13c2 0x1dcc4de89e500c6) (w 0xcfc409880b1012 0x19044b080d30c8a 0x5c2ab8021054e 0x74009895b0792)))) (q (q (q (w 0x16e02d8c548143 0x8409b85eb02d1 0x25dc02d886481bb 0x54400589bb01ba) (w 0x15c2e3803b0d7e 0x9f40df403b8272 0x264441897b0156 0x5b408d802502ea)) (q (w 0x96338815b02ba 0xcfc0ee83f30b11 0x5202dc6410aae 0x316c04e800908c6) (w 0x12146b580bf1b76 0x9e421c81990c82 0x190413e8287107a 0x4dc2e480148133))) (q (q (w 0x29f408085dd1f3a 0x1904153833f172e 0xa9c2ab84850132 0x320c719887a8133) (w 0x315402d85a50132 0x1c01286710cae 0x10c00e80a10076 0x1c00e803b004a)) (q (w 0x11c401340258142 0x960508023004a 0x1904004811d19d5 0x31043028546804f) (w 0x446fb851307ae 0x3d3c0cc848501ca 0x1292008c9bb054e 0x9c06781050896))))) (q (q (q (q (w 0x221c0cc80f70022 0x1904024898b0886 0x26ec24289770aae 0x12409d40118ce2) (w 0x44061808b12ee 0x94050801d0076 0x12fc0428a508023 0x2c84749865b002a)) (q (w 0x27842de85c9081a 0x26f44f2813718f2 0x202c40485dd0ee6 0xcfc3228e0b1026) (w 0x195c0108557000a 0x217c012c641054e 0x21ac024802310de 0x444338865002e))) (q (q (w 0x46050801d0076 0x204c3b9815b018d 0x171c322880b1442 0x166c0038965067e) (w 0x12bc447401d8026 0x56c2068041097e 0x2242cd89e11d1a 0x26f4510895d000a)) (q (w 0x191440489e51016 0x117c00e89630cae 0x4c00389650022 0x364c32b807a803b) (w 0x7430789490816 0x44322880913ca 0x76009800712ca 0xc34983f50029)))) (q (q (q (w 0x37fc06e80e10cce 0x25242e382a70c82 0x155c009805712c6 0x9c4ae8024804f) (w 0x1c4b2801d12b6 0x1b9c4a440278026 0x202400e895b004e 0x4400389650c8a)) (q (w 0xde46b9401d8026 0x39c2b980eb1e8a 0x24e469b808f00f2 0x4942e386bb001a) (w 0x8fc7e4400d8c76 0x2d240348bdf09fe 0x4242308d5517c2 0x3bc44e81c904b2))) (q (q (w 0x4c4ae8005017a 0xc0c32b833f02b6 0x9c719887e804f 0x163c4b2802f0606) (w 0x344b1801700b2 0x2f5c44e400d8026 0x340f1893900f2 0x258400b895b0022)) (q (w 0x2c52006c013003a 0xcfc05d821300d2 0x163c05b8965046e 0xb9c087815b00b2) (w 0x5c4ad811910fe 0x258400689490026 0x360088013003a 0x9c400d84310295))))))) (q (q (q (q (q (q (w 0x760ad86bf04f6 0x26ec00e80ff1311 0xc5784027801a 0x7ac6fb81690b92) (w 0x155c01082a70c82 0x740ad802712f2 0x7c020401d801a 0x26f44f285af05ae)) (q (w 0x202470587731442 0x1432288131016 0x31e200fc33f0026 0xa244158027937a) (w 0x263c1b9835d078a 0x1d7c1e3874707aa 0xcfc2f085df0e76 0x794573402f8cae))) (q (q (w 0xee19f81090d8e 0x170c0a687110fd9 0xc2432d83490083 0x38c0194049937a) (w 0x249c395837f012e 0x3345cd8db90dda 0x32ac16680490e82 0x332019c1e5067e)) (q (w 0xcc168812d053e 0xcfc2ad81dd00fe 0x3cca019c94312fa 0x18742c08391075a) (w 0xb5455c810d0c36 0x1f8463c803b0066 0x2ddc3878a21137a 0x20c4415882d105e)))) (q (q (q (w 0x12fc257802f18f6 0x25f432b8013000a 0x7c19f894302c6 0x4422f815b003a) (w 0x3082017c00d1376 0xc5406c82ff019a 0x37f465d85431a36 0x35340264033867e)) (q (w 0x97201dc657137a 0x19d43a0838b0f3a 0x344c054404998f2 0x2084518811501ae) (w 0x43414b829f0092 0xcc2bd82d51572 0x27842338c7b0bbe 0x195c00980050ab6))) (q (q (w 0xec3ab894312fa 0x344dd845f003e 0xcfc008815b003a 0x74017803b1056) (w 0x15ec363402f82b6 0x31ec25f84af078a 0x1db44d989e50076 0x4c002802f0ed6)) (q (w 0x7400f897d067e 0x26ec008845f02b6 0x4400f8083001a 0x56c00689bb08be) (w 0x104177402f803a 0xa7c184865b05a2 0xee06d80528067 0x294369802b08b1))))) (q (q (q (q (w 0x36f47e48741019a 0x79c0f2810908c2 0x1bd43838a2117ae 0x187438687710e16) (w 0x4bc38289b31b5a 0x4bc38289b31956 0x7a45208847114e 0x143435c897d0952)) (q (w 0x5ba015c9bb1286 0x51c11b816908d2 0x10635c815b008e 0xcf406b802b1975) (w 0xae4dd88a70082 0x221c79f84c10089 0xbc01d898b0056 0x26ec0088125000a))) (q (q (w 0xe72015c01d001a 0x37dc0b485c90006 0x84153864103d6 0xe0ad89770aae) (w 0x5a426081470215 0x19040f581731c46 0x7c04085570042 0x56c00e802b0006)) (q (w 0x344dd845f0022 0x764dd817c8007 0x279462a806307f5 0xae19f86451012) (w 0x171c35f800b01b9 0x7401589771312 0x2cc4c5400b9376 0x2e4dd800b0086)))) (q (q (q (w 0x16bc16b80251c71 0x19144098e0b0ee6 0xc005833f000a 0x2fb400ec011001a) (w 0x9600689bb0006 0xae7e484ff139d 0x11840ef82830e0a 0x4246108b29025e)) (q (w 0x1dcc01380e8805f 0xbc1e288311056 0x12bc25f8657067e 0x25f422f8013000a) (w 0x26ec4a180790016 0x20c40568e908027 0x39408f80e90012 0x2f840398303062a))) (q (q (w 0x19040098557067e 0x25f4041802512ee 0x4944dd82e5003a 0x4400680030016) (w 0x2c002803a8027 0x4c008800d0006 0x262c23f80a68017 0x26ec00180130016)) (q (w 0x542001c011001a 0x3a40ad400b8046 0x31e42d78023003e 0x204c3b9880b137a) (w 0x102c70586450cae 0x1c228833f0016 0x2e0018011001a 0x4e205809502a1)))))) (q (q (q (q (q (w 0x3d8c5108375009d 0x306416a839b0eae 0x56c033401d821e 0x31e40198e20803f) (w 0x1dac40d8b7706ea 0x1ed43d68ad903ca 0xe4c3e08c190772 0x10fc0878657067e)) (q (w 0x203c2798c0f0232 0xe40f680708047 0x51c1c4823702d2 0x37dc0ac8e230b92) (w 0x8c4bb85570042 0x25f44a989430106 0x142ad815b003e 0x34001800b0026))) (q (q (w 0x78c00e40218022 0x10fc2ce806b127e 0x44002855b082e 0x253200ec657067e) (w 0x1b400b801d165a 0xc00580130042 0xf640b7401d801a 0x1c3c56688470526)) (q (w 0x25dc1fe87c10f6a 0x43c21f80010232 0x7c4a989431316 0x262c2ce803e8003) (w 0x2d44a6401f9286 0x32a010c017126e 0x17b435186110cd6 0x26841ed84df002a)))) (q (q (q (w 0x36421c83d91ac6 0x30c40378a211626 0x1d6c7b183990736 0x2f4460c8bd90eae) (w 0x46443d88991262 0x156c0f1859d127e 0x3db2011c10f000a 0xdac22a8459097e)) (q (w 0x26cc1dc81e11956 0x2f6427d84f51442 0xcf41f887070e0a 0x24f403c88a115f6) (w 0x18dc011826f18b2 0x1b04010810f1ede 0x74000801f002e 0x14001800b0026))) (q (q (w 0x394a000c00d0022 0x4d44a1400380b2 0x197c4c4400b90ba 0x460848b28801b) (w 0x4e20580311819 0x258200ec1d712a5 0x55409e401f81a6 0x121407b81990286)) (q (w 0x28c293402182ba 0x8e382879f0f8e 0x4e20580f30025 0x246a012c07d1291) (w 0x27940ca83970002 0x9e00286451012 0x9e013800103fd 0x14843e486171dc9))))) (q (q (q (q (w 0xf94004402f9616 0x39c09380f902ca 0xc607b85a302ba 0xc409c84e706b1) (w 0x25b42ca897710d6 0x330c01740318002 0x16544bb803109d2 0x250c000896d067e)) (q (w 0xa2018c02712c2 0xa64be88a7067e 0x88476385950bc9 0x8ec38280d113ca) (w 0x1fe41b1835f04d2 0x35b400c8b250ece 0x12d4259802909da 0x58c19f896d12fa))) (q (q (w 0x337c67740298002 0x345c1e38a5104d2 0xd8c11d8657079e 0xce19f801906be) (w 0x250c00280290305 0x370c6b8402992c2 0xc1c2db8a510da6 0x69c1914039896e)) (q (w 0x38ba01dc33f1aee 0xe4528810d0702 0x17a01cc313060e 0x1dc451082fb1452) (w 0x48201fc76d0ede 0xd8c66986d10072 0xec1838313007e 0x8c4d989e51956)))) (q (q (q (w 0x3cfc25b8d7709da 0x3f46538029110e 0x258419f8031024a 0x14013897d12da) (w 0x59c0b440238002 0x30408280b105f2 0x3292013c0f90012 0x253c0124029896a)) (q (w 0x8e011891512a6 0x96098804b0271 0x25bc014c33f0051 0xa44a240318002) (w 0xbc2ca80508053 0x5c014833f0062 0x18746dc40298046 0x279455b8cab08ce))) (q (q (w 0x370c1e3823b16ee 0xd7c3e887c90f8e 0x27c1348aff1a2e 0x6432b84b500ea) (w 0x24ec4b78967067e 0x25e200cc00112d2 0x22642ca89730066 0x138c27684f10032)) (q (w 0x5c01280050052 0x113406440198046 0x15200cc0190046 0x4012c023002e) (w 0x18ec3ae40198032 0x8c00c803700b2 0x24f400090288033 0xa60118019002e)))))))) (q (q (q (q (q (w 0x4122017c1310045 0x64011801701fa 0x940008029005e 0x3f442f40258002) (w 0x6401282751292 0x6600080230c86 0x43c14023807a 0x40de40258b26)) (q (w 0x8c7c780188053 0x8e4dd896c8033 0x400c894b004a 0x204c2198128804b) (w 0x24c5bc86451a42 0x5c4b686bf090a 0x174322402f8002 0x5c4b6802f10c6))) (q (q (w 0x6419f802512ce 0x25bc000894b12d2 0x117c01440258002 0x37ac0ec4025804a) (w 0x3dc014c143020e 0x57422188810332 0x1ff40008019090a 0x64431814912da)) (q (w 0xbe000894b004a 0x25a448e8089113d 0x8c000802f004a 0x8e000894b0032) (w 0x40118c0f113d 0x96089885e8047 0x58400a80df0011 0x2de40ae812901f2)))) (q (q (q (w 0x52017c4850d7e 0xa2c45683270126 0x1afc0178b7901e2 0x6420a8001090a) (w 0x8c2d080010272 0x9600c851b004a 0x3d416581990051 0x574011859f0886)) (q (w 0x940008019090a 0x8c2d080010bfe 0x3d6a012c001082a 0x1afc00d868b0862) (w 0x22b41eb401b81e2 0x3c4145801b018a 0x6e2428003005e 0x6c014c5a30015))) (q (q (w 0x6e01180190272 0x4c400c80210105 0xa400c401b8036 0x21aa00dc01b0046) (w 0x94061801b1376 0xb40f9401b8032 0x245c34b880913ca 0x86322801b0046)) (q (w 0x48c31081eb1eb1 0x13440738111039a 0x3400189430d7e 0x36bc74c40258a36) (w 0x1c1c3828a211366 0x4240128f3f0256 0x340018943024a 0x254a001c8a70a36))))) (q (q (q (q (w 0x168c0014025806e 0x9400c89bb1286 0x8c00c851b001a 0x57a001c0210036) (w 0x33f4382831513ca 0x3632b86cf0256 0x5a400a81570309 0x18342f585e901de)) (q (w 0x88c0bd82070136 0x40cd82930872 0x26f44f281b0802b 0x4bc59487070e0a) (w 0x9608486570046 0x81c7a785e90c19 0x940348223002a 0x170413381528053))) (q (q (w 0xcc46aa84c30962 0xaa016cb4900ee 0x4438282850502 0x25f44238a41159a) (w 0x464a181091256 0x3403480d70029 0x25dc00880af004a 0x19c401189430b2a)) (q (w 0x11841a7801912fa 0x8c6a784a90212 0x6c0108003114e 0x268c10d89ce801b) (w 0x2ca438387050502 0x25f44238a41159a 0x464a181091256 0x2bc21c82930051)))) (q (w 0x32ec4bb80d70022 0x25f433889430b2a 0x424230834f0032 0x8c5f08315114e) (w 0x8c0068d4f0002 0x3600d80210006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,8523841622),(2,67),(3,2089081),(4,9798992004),(5,123703111778328),(6,136349978976342),(7,631424380373024951038085365846),(9,14362329212),(11,2040039),(12,1835135),(13,8523530264),(14,117655798071382),(15,136354475262048),(16,8523817046),(17,1040484),(19,532371950037404646463723585576),(22,11602063208964359454303861413209804565555234185241),(26,32040113216937033491275801),(43,1015895),(44,16711622696),(48,3579091728798478155793),(50,136347495751781),(67,15101280465),(70,84122371432488),(72,7139717697535322636807432338399257),(88,103366442385556),(92,1396172513494818838),(106,7748474770410060284051),(118,125352782274660),(119,12685000861),(123,10537345173),(124,846777895284154408),(129,101166680703016),(142,9150553418602596302968),(153,1148557009711120599),(157,139654621569111),(160,125351238598697),(167,97020208170706918153904153),(174,12416393256),(178,124807187726484),(179,11611185192),(180,12483674284),(206,77078097838970447452274728),(208,117654657212502),(234,140751448563901),(245,1108012517094187048),(247,127004801294376),(267,96723511450691433710600397),(268,828759099600601128),(277,1445707163271413785),(288,9445881521648483180752),(296,136904298405928),(329,11879456808),(330,1040432680737505320),(373,32038674262801896899411984),(469,140203236532439),(476,1860034479557951510),(560,8389091350),(627,1135034107744231517),(673,21475229727),(711,17114800312),(902,3514649),(903,3547417),(913,250092300902470025000429789206),(1031,572025878461734937),(1124,21475328059),(1144,1711436586065633325),(1161,139653278580857),(1199,1117018059967111209),(1236,1148556458747240655),(1241,3383607),(1245,16711950551),(1266,3383679),(1284,1116961435118477399),(1324,1144040764491153481),(1377,140203236532443),(1382,1261048029516054545),(1385,1585320401322975249),(1440,9445868003702574022860),(1467,3547447),(1471,1153061709118496958),(1493,1878069770264805436),(1523,9076870067985174937806),(1542,139104865665144),(1543,8523538463),(1548,391851654649266201),(1555,479138343962291101425352960164701283926060),(1597,1720444885033402430),(1630,16643981375),(1663,170427591024662),(1688,572017632392921147),(1715,126450615779369),(1745,175925014814737),(1758,175930249420817),(1808,2576128491667288936085707345477676),(1846,1153061709118496990),(1862,210015244730478),(1873,572025878327058461),(1893,1711436586065690701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2752866 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xb2008c5bf1d95 0x195c18b8ea308c2 0x24ac4be834f0212 0x6c0068887114e) (w 0x26ec01180030042 0x68400e40038032 0xe01080230006 0xc00c86970275)) (q (w 0xb542bf8c7a801b 0x564d989e50772 0x6e2bd85791831 0x20c47108b770171) (w 0x4400d8e8d1a62 0x154c00a881b11e2 0x8c32b833f021e 0x46001880f087e))) (q (q (w 0x8c43285950015 0x641288643002e 0x44450400b801a 0x5c0018c0f1146) (w 0x3402b800b000a 0x168c01140038006 0x3400b8d668017 0xc00580230006)) (q (w 0x1640ae886a8007 0xc00080ec8017 0x164c006c00112da 0x5618488c88023) (w 0x3600880650019 0x1c00080031225 0x112c06a81688023 0x474004816703d6)))) (q (q (q (w 0x3c07c80b102ca 0x2c4a9898b0c7a 0x26001886b01ee 0x1f240468ad3108d) (w 0xc0c0778bab052a 0x25b4273837d0012 0x262443589430016 0x7c31e85e70266)) (q (w 0x25dc4c589530756 0x260008003001a 0x6740f782f1004d 0xa54081821902d2) (w 0x211c26f808d0526 0x2eac3e48ad30a42 0x221c18b84bd06fa 0x250c09989890012))) (q (q (w 0x25b41d585e7003e 0x262c00689770c7a 0xc435800b12a6 0x309a004c0110002) (w 0x1f446d180151b7a 0x13bc386870f0ee2 0x4240308acd09ca 0x2ddc67f82ea801f)) (q (w 0xc2418a87d10a86 0xd4048814f001e 0x144a188a70212 0x139c004898912fa) (w 0x179c09983ab003e 0x254c00689770c7a 0x1600180111316 0x4422f8a090025))))) (q (q (q (w 0x221a004c003000a 0x2f9c391816501ee 0x2dfc26f81d51286 0x90408b833d1cda) (w 0x2b0c04389a9114e 0x18f44b685e70d72 0x244b0898b12ee 0x1422f8c0d001a)) (q (w 0x4008886b0016 0x137c115400b8006 0x2d0412086a3042e 0x1ae45618087197a) (w 0x262c4bb863d0bce 0x117c606800912c2 0x44002800d0016 0x2962002c0030002))) (q (q (w 0x40018005002e 0x163a004c003128e 0x16002800900b2 0x144b885a11315) (w 0x250a001c0010006 0x257a004c003000e 0x40028003000e 0x5044b340038012)) (q (w 0x140008003002e 0x1e00285970003 0x24f400285a30001 0x18017000e) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h42 h44 h52 h58 h59 h64 h79 h100 h106 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1010 u28 28),(R u37 Z1959 37),(R u120 Z2889 120)⟩,⟨⟨Z172,Z3953,Z172,Z172⟩,(R u32 Z1190 32),Z2222,Z3192⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,Z1496,Z2404,Z3425⟩,⟨⟨Z718,Z4158,Z718,Z718⟩,(R u42 Z1729 42),(R Z2620 u59 59),Z3649⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3876,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1050 21),Z2011,(R u121 Z2935 121)⟩,⟨⟨(R Z296 u69 69),(R Z3974 u79 79),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2317 101),(R Z3237 u59 59)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z4089,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1533,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3460⟩,⟨(R (R Z828 u79 79) u96 96),Z1809,(R u52 Z2662 52),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3909,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R u57 (R u42 Z2070 42) 57),(R u121 Z3039 121)⟩,⟨⟨Z404,Z3998,Z404,Z404⟩,(R Z1337 u122 122),(R u42 Z2348 42),(R u120 Z3307 120)⟩,⟨⟨Z616,(R Z4109 u100 100),Z616,Z616⟩,(R u32 Z1561 32),Z2479,Z3524⟩,⟨Z905,(R u37 Z1875 37),Z2771,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),Z2188,Z3129⟩,⟨⟨(R u42 Z472 42),Z4020,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1441 u91 91) u96 96),Z2383,Z3339⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4138,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u52 Z2553 52),Z3593⟩,⟨(R u27 Z944 27),(R u37 Z1908 37),Z2824,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1020,(R u37 Z1969 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z179,Z3959,Z179,Z179⟩,(R Z1205 u56 56),Z2268,Z3200⟩,⟨⟨(R u27 Z518 27),Z4045,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u32 Z1504 32),Z2411,Z3434⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R (R Z1760 u100 100) u106 106),(R Z2642 u116 116),Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1061 85),Z2022,(R u121 Z2939 121)⟩,⟨⟨Z333,(R Z3979 u79 79),Z333,Z333⟩,(R Z1282 u91 91),Z2329,Z3261⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4093,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1545,Z2462,Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),(R (R u52 Z2672 52) u56 56),Z3715⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3916,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R u121 Z2102 121),Z3097⟩,⟨⟨(R u1 Z417 1),Z4002,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1352 27),Z2359,Z3319⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,(R u27 Z1566 27),Z2484,Z3547⟩,⟨Z923,(R u101 Z1889 101),(R u120 Z2791 120),Z3759⟩⟩,⟨⟨⟨Z141,Z3935,Z141,Z141⟩,(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z476,Z4025,Z476,Z476⟩,(R u21 Z1452 21),Z2388,Z3352⟩,⟨⟨Z681,Z4142,Z681,Z681⟩,(R u37 (R u1 Z1666 1) 37),Z2574,Z3613⟩,⟨Z959,(R u37 Z1913 37),(R u120 Z2838 120),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1036,(R u101 Z1986 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z258,(R Z3963 u79 79),Z258,Z258⟩,(R u120 Z1224 120),Z2276,(R Z3207 u122 122)⟩,⟨⟨(R u27 Z528 27),(R Z4079 u100 100),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u32 Z1513 32),Z2420,Z3441⟩,⟨(R Z747 u16 16),Z1771,Z2646,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),(R u120 Z2045 120),(R u121 Z2943 121)⟩,⟨⟨Z359,Z3983,Z359,Z359⟩,(R (R Z1310 u28 28) u58 58),Z2339,(R u120 Z3292 120)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4100,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R Z1550 u96 96),Z2466,Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),(R u52 Z1824 52),(R u37 (R u21 Z2719 21) 37),Z3721⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3920,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u42 Z2126 42),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4008,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2371,Z3323⟩,⟨⟨(R Z644 u5 5),Z4128,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1573,Z2488,Z3569⟩,⟨Z927,(R u101 Z1894 101),(R u120 Z2795 120),Z3764⟩⟩,⟨⟨⟨Z156,(R Z3940 u79 79),Z156,Z156⟩,(R u85 Z1167 85),Z2201,Z3158⟩,⟨⟨Z488,Z4029,Z488,Z488⟩,(R u85 Z1475 85),Z2392,Z3388⟩,⟨⟨(R Z697 u16 16),Z4147,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3618⟩,⟨Z981,(R u101 Z1934 101),(R u120 Z2842 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3871,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1040 u116 116),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z284,(R (R Z3969 u79 79) u100 100),Z284,Z284⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2304 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u27 Z532 27),Z4085,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1518,(R Z2434 u79 79),Z3452⟩,⟨Z816,Z1782,(R u52 Z2655 52),Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u120 Z2057 120),(R u121 Z3027 121)⟩,⟨⟨Z386,Z3992,Z386,Z386⟩,Z1316,Z2343,(R u120 Z3298 120)⟩,⟨⟨Z612,(R Z4105 u100 100),Z612,Z612⟩,(R u32 Z1557 32),Z2471,Z3517⟩,⟨Z898,(R u52 Z1834 52),(R u101 (R u85 Z2745 85) 101),Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3926,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R (R (R u42 Z2141 42) u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u42 Z463 42),Z4014,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1434,(R Z2378 u106 106),Z3331⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4133,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u32 Z1608 32),Z2537,Z3575⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),Z2799,Z3774⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,(R u85 Z1171 85),Z2218,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z499,Z4036,Z499,Z499⟩,(R u85 Z1487 85),Z2399,Z3415⟩,⟨⟨Z701,Z4152,Z701,Z701⟩,Z1712,(R u52 Z2600 52),Z3635⟩,⟨Z990,(R u101 Z1938 101),Z2852,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,(R u37 Z1960 37),(R u120 Z2894 120)⟩,⟨⟨Z173,Z3954,Z173,Z173⟩,(R u32 Z1193 32),Z2255,Z3194⟩,⟨⟨Z513,Z4042,Z513,Z513⟩,Z1500,Z2406,Z3427⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,(R u42 Z1732 42),Z2636,Z3651⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,(R u21 Z1052 21),Z2016,(R u121 Z2936 121)⟩,⟨⟨Z300,(R Z3975 u79 79),Z300,Z300⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3258⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4090,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1536,(R (R Z2459 u16 16) u64 64),Z3463⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u52 Z2663 52),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3910,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1083 21),(R u57 (R u42 Z2074 42) 57),Z3052⟩,⟨⟨Z405,Z3999,Z405,Z405⟩,(R Z1338 u122 122),Z2349,(R Z3313 u96 96)⟩,⟨⟨Z617,(R Z4111 u100 100),Z617,Z617⟩,(R u32 Z1562 32),Z2480,Z3525⟩,⟨Z906,(R u37 Z1878 37),(R Z2776 u56 56),Z3755⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z473,Z4021,Z473,Z473⟩,(R (R Z1443 u91 91) u96 96),Z2385,Z3341⟩,⟨⟨Z671,Z4139,Z671,Z671⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u52 Z2557 52),Z3598⟩,⟨(R u27 Z945 27),(R u37 Z1909 37),Z2826,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1023,(R u37 Z1970 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z181,Z3960,Z181,Z181⟩,(R u120 Z1215 120),(R (R Z2271 u100 100) u106 106),Z3204⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,Z1507,Z2413,Z3436⟩,⟨⟨Z723,Z4166,Z723,Z723⟩,(R (R Z1762 u100 100) u106 106),(R Z2643 u116 116),Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1062 85),Z2026,(R u121 Z2940 121)⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z3980 u79 79),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1288,(R u42 Z2330 42),Z3262⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4097,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1546,Z2463,Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1815 u100 100),Z2700,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3917,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u1 Z420 1),Z4003,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u27 Z1353 27),Z2365,Z3320⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,Z1569,Z2485,Z3563⟩,⟨Z924,(R u101 Z1890 101),(R u120 Z2792 120),Z3760⟩⟩,⟨⟨⟨Z149,Z3937,Z149,Z149⟩,(R u85 Z1156 85),(R Z2196 u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u42 Z478 42),Z4026,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u21 Z1455 21),Z2389,Z3357⟩,⟨⟨Z690,Z4143,Z690,Z690⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2588 u116 116) u122 122),Z3614⟩,⟨Z968,Z1931,(R u120 Z2839 120),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1037 u116 116),(R u101 Z1987 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z261,(R Z3964 u79 79),Z261,Z261⟩,(R u120 Z1227 120),(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨⟨(R u27 Z529 27),(R Z4080 u100 100),(R u27 Z529 27),(R u27 Z529 27)⟩,(R u32 Z1514 32),Z2425,Z3445⟩,⟨(R Z748 u16 16),Z1773,(R u52 Z2649 52),Z3666⟩⟩,⟨⟨⟨Z61,Z3895,Z61,Z61⟩,(R u85 Z1069 85),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨⟨Z363,Z3984,Z363,Z363⟩,(R (R Z1311 u28 28) u58 58),(R u42 Z2340 42),Z3293⟩,⟨⟨Z597,Z4101,Z597,Z597⟩,Z1553,Z2468,Z3501⟩,⟨Z883,Z1825,(R u37 (R u21 Z2720 21) 37),Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u42 Z2135 42),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u65 Z450 65),Z4011,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2375,Z3325⟩,⟨⟨Z650,Z4130,Z650,Z650⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u57 Z2490 57),Z3570⟩,⟨Z929,(R u101 Z1895 101),Z2796,Z3767⟩⟩,⟨⟨⟨Z158,Z3942,Z158,Z158⟩,(R u85 Z1168 85),Z2205,Z3178⟩,⟨⟨Z491,Z4031,Z491,Z491⟩,(R u85 Z1481 85),Z2394,Z3390⟩,⟨⟨Z698,Z4148,Z698,Z698⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2593 u116 116) u122 122),Z3619⟩,⟨(R Z983 u91 91),(R u101 Z1935 101),Z2849,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1041 u116 116),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z287,(R Z3971 u79 79),Z287,Z287⟩,(R u57 Z1242 57),(R u101 Z2307 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z534,Z4086,Z534,Z534⟩,Z1519,Z2435,Z3454⟩,⟨Z818,Z1785,(R u52 Z2656 52),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3904,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R Z2059 u100 100),(R u121 Z3028 121)⟩,⟨⟨Z401,(R Z3993 u100 100),Z401,Z401⟩,Z1325,Z2344,(R u120 Z3301 120)⟩,⟨⟨Z613,(R Z4106 u100 100),Z613,Z613⟩,(R u32 (R u27 Z1558 27) 32),Z2472,Z3519⟩,⟨Z901,(R u52 Z1837 52),(R u101 (R u85 Z2746 85) 101),Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3927,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R (R u42 Z2142 42) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z465,Z4015,Z465,Z465⟩,Z1435,(R Z2380 u106 106),Z3333⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4134,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2541,Z3578⟩,⟨Z934,Z1905,Z2804,Z3776⟩⟩,⟨⟨⟨Z162,(R Z3949 u100 100),Z162,Z162⟩,Z1180,Z2219,(R Z3183 u58 58)⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,(R u85 Z1488 85),Z2400,Z3418⟩,⟨⟨Z703,Z4153,Z703,Z703⟩,(R u42 Z1723 42),(R u52 Z2601 52),Z3637⟩,⟨Z992,(R u101 Z1939 101),Z2858,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1017,(R u37 Z1961 37),(R u120 Z2899 120)⟩,⟨⟨Z175,Z3955,Z175,Z175⟩,(R u32 Z1196 32),Z2256,Z3198⟩,⟨⟨(R u27 Z515 27),Z4043,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u32 Z1501 32),Z2408,Z3432⟩,⟨⟨Z720,Z4160,Z720,Z720⟩,Z1735,Z2639,Z3653⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2018,(R u121 Z2937 121)⟩,⟨⟨Z309,(R Z3976 u79 79),Z309,Z309⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3259⟩,⟨⟨Z565,Z4091,Z565,Z565⟩,Z1543,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3465⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R u52 Z2667 52),Z3712⟩⟩,⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4000,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),Z2353,Z3317⟩,⟨⟨Z618,(R Z4112 u100 100),Z618,Z618⟩,(R u32 Z1563 32),Z2482,Z3545⟩,⟨Z920,(R u37 Z1882 37),(R Z2777 u56 56),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3933,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1141 21),(R (R Z2193 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u42 Z474 42),(R Z4022 u100 100),(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R Z1445 u91 91) u96 96),Z2386,Z3345⟩,⟨⟨Z677,Z4140,Z677,Z677⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2560,Z3602⟩,⟨(R u27 Z954 27),(R u37 Z1910 37),(R Z2829 u56 56),Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1026,(R u37 Z1972 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z184,(R Z3961 u79 79),Z184,Z184⟩,(R u120 Z1218 120),(R (R Z2273 u100 100) u106 106),(R Z3205 u122 122)⟩,⟨⟨(R u27 Z520 27),Z4048,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u32 Z1511 32),Z2414,Z3437⟩,⟨⟨Z736,Z4167,Z736,Z736⟩,Z1765,(R Z2644 u116 116),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),Z2029,(R u121 Z2941 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3981,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1294,Z2332,Z3263⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4098,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1547 u96 96),Z2464,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R u52 Z1821 52),(R u37 (R u21 Z2710 21) 37),Z3718⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3918,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1107 85),(R u121 Z2109 121),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u65 Z437 65),Z4004,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1355 27),Z2369,Z3321⟩,⟨⟨(R Z640 u5 5),Z4126,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u27 Z1571 27),Z2486,Z3564⟩,⟨Z925,(R u101 Z1891 101),(R u120 Z2793 120),Z3762⟩⟩,⟨⟨⟨Z150,Z3938,Z150,Z150⟩,(R u85 Z1157 85),Z2197,(R u121 Z3150 121)⟩,⟨⟨(R u42 Z479 42),Z4027,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u21 Z1456 21),Z2390,Z3378⟩,⟨⟨(R Z693 u16 16),Z4145,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2589 u116 116) u122 122),Z3615⟩,⟨Z969,(R u101 Z1932 101),(R u120 Z2840 120),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1038 u116 116),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨Z262,(R Z3967 u79 79),Z262,Z262⟩,(R Z1229 u96 96),(R u37 Z2287 37),(R Z3210 u122 122)⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,(R u32 Z1515 32),(R Z2430 u79 79),Z3447⟩,⟨(R Z749 u16 16),Z1774,(R u52 Z2650 52),Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3897 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u120 Z2051 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z372,Z3989,Z372,Z372⟩,(R (R Z1312 u28 28) u58 58),(R u42 Z2341 42),(R u120 Z3295 120)⟩,⟨⟨Z604,Z4102,Z604,Z604⟩,(R u32 (R u27 Z1554 27) 32),Z2469,Z3505⟩,⟨Z894,(R u52 Z1830 52),(R u101 (R u85 Z2736 85) 101),Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3105⟩,⟨⟨Z455,Z4012,Z455,Z455⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2376 u106 106),Z3327⟩,⟨⟨Z651,Z4131,Z651,Z651⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2511,Z3572⟩,⟨Z930,(R u101 Z1896 101),Z2797,Z3769⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,(R u85 Z1169 85),Z2214,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R u85 Z1482 85),Z2395,Z3395⟩,⟨⟨Z699,Z4149,Z699,Z699⟩,(R u101 (R u65 Z1703 65) 101),Z2594,Z3620⟩,⟨(R Z988 u91 91),(R u101 Z1936 101),Z2850,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨Z288,(R Z3972 u79 79),Z288,Z288⟩,(R u57 Z1245 57),(R u101 Z2310 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z542,Z4087,Z542,Z542⟩,Z1525,(R (R Z2456 u44 44) u64 64),Z3456⟩,⟨Z821,Z1788,(R u52 Z2657 52),Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3906 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),Z2064,(R u121 Z3036 121)⟩,⟨⟨Z402,(R Z3994 u100 100),Z402,Z402⟩,Z1328,Z2345,Z3302⟩,⟨⟨Z614,(R Z4107 u100 100),Z614,Z614⟩,(R u32 (R u27 Z1559 27) 32),Z2475,Z3521⟩,⟨Z903,(R Z1840 u44 44),Z2753,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3928 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R u42 Z469 42),Z4016,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1436,(R Z2381 u106 106),Z3336⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4135,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 Z2542 52),Z3579⟩,⟨Z936,(R u37 Z1906 37),Z2806,Z3780⟩⟩,⟨⟨⟨Z163,Z3951,Z163,Z163⟩,Z1182,Z2220,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z509 u106 106),(R Z4038 u100 100),(R Z509 u106 106),(R Z509 u106 106)⟩,(R u85 Z1490 85),Z2401,Z3420⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,(R u42 Z1726 42),(R u52 Z2604 52),Z3639⟩,⟨Z995,(R u101 Z1941 101),(R u120 Z2887 120),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1018,(R u37 Z1962 37),(R u120 Z2900 120)⟩,⟨⟨Z178,Z3958,Z178,Z178⟩,(R u32 Z1199 32),Z2259,Z3199⟩,⟨⟨Z517,Z4044,Z517,Z517⟩,(R u32 Z1503 32),Z2409,Z3433⟩,⟨⟨Z721,Z4161,Z721,Z721⟩,Z1757,(R Z2641 u116 116),Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),Z2020,(R u121 Z2938 121)⟩,⟨⟨(R Z323 u5 5),(R Z3978 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1280 121),Z2325,Z3260⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4092,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1544,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3467⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),(R (R u52 Z2669 52) u56 56),Z3713⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3915,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u57 Z2080 57),Z3088⟩,⟨⟨(R u1 Z411 1),Z4001,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1340 u122 122),Z2358,Z3318⟩,⟨⟨Z619,(R Z4113 u100 100),Z619,Z619⟩,(R u27 Z1565 27),Z2483,Z3546⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3934,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u42 Z475 42),Z4024,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u21 Z1449 21),Z2387,Z3351⟩,⟨⟨Z678,Z4141,Z678,Z678⟩,Z1659,(R Z2566 u58 58),Z3603⟩,⟨(R u27 Z956 27),(R u37 Z1911 37),(R u120 Z2837 120),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1029,(R u101 Z1985 101),(R u120 Z2909 120)⟩,⟨⟨(R Z189 u100 100),(R Z3962 u79 79),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u120 Z1221 120),(R (R Z2275 u100 100) u106 106),(R Z3206 u122 122)⟩,⟨⟨(R u27 Z522 27),Z4049,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u32 Z1512 32),Z2416,Z3439⟩,⟨(R Z745 u16 16),Z1770,(R Z2645 u116 116),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),(R Z2034 u56 56),(R u121 Z2942 121)⟩,⟨⟨Z353,Z3982,Z353,Z353⟩,Z1305,(R u42 Z2335 42),Z3291⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4099,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R Z1548 u96 96),Z2465,Z3498⟩,⟨(R u85 (R u65 Z873 65) 85),Z1822,(R u37 (R u21 Z2716 21) 37),Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3919 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1108 85),(R Z2112 u106 106),(R Z3101 u122 122)⟩,⟨⟨(R u65 Z443 65),Z4007,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2370,Z3322⟩,⟨⟨(R Z643 u5 5),Z4127,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u27 Z1572 27),Z2487,Z3566⟩,⟨Z926,(R u101 Z1892 101),(R u120 Z2794 120),Z3763⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,(R u85 Z1166 85),Z2198,Z3155⟩,⟨⟨Z480,Z4028,Z480,Z480⟩,Z1470,Z2391,Z3384⟩,⟨⟨(R Z694 u16 16),Z4146,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2591 u116 116) u122 122),Z3616⟩,⟨Z972,(R u101 Z1933 101),(R u120 Z2841 120),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1039 u116 116),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨(R Z271 u5 5),(R Z3968 u79 79),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1235,Z2299,Z3211⟩,⟨⟨(R u27 Z531 27),Z4084,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u32 Z1516 32),(R Z2432 u79 79),Z3449⟩,⟨Z814,Z1775,(R u52 Z2651 52),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2053 120),(R u121 Z3026 121)⟩,⟨⟨(R Z375 u16 16),Z3991,(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1314 u28 28) u58 58),(R u42 Z2342 42),Z3296⟩,⟨⟨Z606,(R Z4104 u100 100),Z606,Z606⟩,(R u32 Z1556 32),Z2470,Z3509⟩,⟨Z897,Z1831,(R u101 (R u85 Z2742 85) 101),Z3735⟩⟩,⟨⟨⟨Z113,Z3923,Z113,Z113⟩,(R u85 Z1112 85),(R (R (R u42 Z2140 42) u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,(R (R u27 Z1367 27) u59 59),(R Z2377 u106 106),Z3328⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u121 Z2516 121),Z3574⟩,⟨Z931,(R u101 Z1898 101),Z2798,Z3773⟩⟩,⟨⟨⟨Z160,Z3944,Z160,Z160⟩,(R u85 Z1170 85),Z2217,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,(R u85 Z1484 85),Z2398,Z3412⟩,⟨⟨Z700,Z4151,Z700,Z700⟩,(R u101 (R u65 Z1704 65) 101),(R u52 Z2598 52),Z3632⟩,⟨Z989,(R u101 Z1937 101),Z2851,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),Z2009,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z291,(R Z3973 u79 79),Z291,Z291⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2311 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,Z1532,(R (R Z2457 u16 16) u44 44),Z3458⟩,⟨(R (R Z824 u79 79) u96 96),Z1808,(R u52 Z2661 52),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u57 (R u42 Z2067 42) 57),(R u121 Z3037 121)⟩,⟨⟨Z403,Z3997,Z403,Z403⟩,(R Z1336 u122 122),(R u42 Z2346 42),(R u120 Z3304 120)⟩,⟨⟨Z615,(R Z4108 u100 100),Z615,Z615⟩,(R u32 (R u27 Z1560 27) 32),Z2476,Z3522⟩,⟨Z904,(R u37 Z1874 37),Z2770,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3930,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1132 21),Z2170,(R u57 Z3118 57)⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,Z1440,Z2382,Z3337⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u52 Z2545 52),Z3591⟩,⟨(R u27 Z941 27),(R u37 Z1907 37),Z2823,Z3784⟩⟩,⟨⟨⟨Z164,Z3952,Z164,Z164⟩,(R u32 Z1187 32),Z2221,Z3188⟩,⟨⟨(R Z510 u106 106),Z4040,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1493 85),Z2402,Z3424⟩,⟨⟨Z709,Z4157,Z709,Z709⟩,(R u42 Z1727 42),Z2613,Z3645⟩,⟨(R u52 Z996 52),Z1958,(R u120 Z2888 120),Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
