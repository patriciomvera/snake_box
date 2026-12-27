import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2752941 : Store4 := (node (node (node (node (node (lf 57349) (lf 69823216705591) (lf 140203907735783) (lf 57349)) (node (lf 10182981046450943836164) (lf 1695823) (lf 141304224686305) (lf 10182981046450943836164)) (node (lf 125906229502117) (lf 4501428942933745877018) (lf 3244363) (lf 125906229502117)) (node (lf 7583703057) (lf 8302034753247350751392) (lf 117659958689846) (lf 7583703057))) (node (node (lf 11074117765) (lf 5704818693) (lf 811091) (lf 11074117765)) (node (lf 1252047979033059334) (lf 7583965261) (lf 3178773) (lf 1252047979033059334)) (node (lf 127005875298439) (lf 68725718491165) (lf 3162467) (lf 127005875298439)) (node (lf 29140413874196) (lf 127558718357668) (lf 125359358771296) (lf 29140413874196))) (node (node (lf 92918464454791) (lf 6912794631) (lf 1153058409375531192) (lf 92918464454791)) (node (lf 2214830093) (lf 5704933395) (lf 3178789) (lf 2214830093)) (node (lf 3288703013) (lf 139103053652125) (lf 3309947) (lf 3288703013)) (node (lf 101717107974313) (lf 136904835899561) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 7674638256168252833928) (lf 181425459019852) (lf 140754468831452) (lf 7674638256168252833928)) (node (lf 10805813393) (lf 1761367) (lf 3326251) (lf 10805813393)) (node (lf 4228243471) (lf 17114603743) (lf 1966192) (lf 4228243471)) (node (lf 8389091381) (lf 139104396091597) (lf 8389091381) (lf 8389091381)))) (node (node (node (lf 1204357) (lf 17114325179) (lf 1974385) (lf 1204357)) (node (lf 99516339626117) (lf 6375989319) (lf 3162371) (lf 99516339626117)) (node (lf 30239724216359) (lf 68725987057755) (lf 3293521) (lf 30239724216359)) (node (lf 132503030833297) (lf 194620404039779) (lf 138550679928886) (lf 132503030833297))) (node (node (lf 1105927) (lf 55531042021381) (lf 2089209) (lf 1105927)) (node (lf 14429642887) (lf 6510223377) (lf 3326229) (lf 14429642887)) (node (lf 26940786663433) (lf 139103322218715) (lf 3178861) (lf 26940786663433)) (node (lf 12148048020) (lf 56631493189671) (lf 139653010145376) (lf 12148048020))) (node (node (lf 95118293082253) (lf 127008023109831) (lf 8523833435) (lf 95118293082253)) (node (lf 8117288054694580748428) (lf 51132995625029) (lf 3309861) (lf 8117288054694580748428)) (node (lf 7315234853) (lf 69825498701915) (lf 100065222246416) (lf 7315234853)) (node (lf 136351858475176) (lf 68727060930661) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 5570207763) (lf 7315529805) (lf 69826438225983) (lf 5570207763)) (node (lf 1351717) (lf 47834259308566) (lf 3277117) (lf 1351717)) (node (lf 16040468655) (lf 17114587343) (lf 92369446043676) (lf 16040468655)) (node (lf 368669) (lf 1080994217999302828) (lf 368669) (lf 368669)))) (node (node (node (lf 4630585349) (lf 516145) (lf 62129789829168) (lf 4630585349)) (node (lf 954862087519248530) (lf 7449731087) (lf 3227907) (lf 954862087519248530)) (node (lf 56628540153895) (lf 53332555767885) (lf 3293533) (lf 56628540153895)) (node (lf 3959857203) (lf 59380406698052) (lf 131955623329876) (lf 3959857203))) (node (node (lf 2617434119) (lf 116561924366468) (lf 2089191) (lf 2617434119)) (node (lf 10537361555) (lf 123709085573265) (lf 3277079) (lf 10537361555)) (node (lf 26391030824968) (lf 139103322218709) (lf 3244399) (lf 26391030824968)) (node (lf 34638307680279) (lf 56631426072614) (lf 139653278580836) (lf 34638307680279))) (node (node (lf 9731956871) (lf 5436383241) (lf 2072701) (lf 9731956871)) (node (lf 999887088542466190) (lf 46734747664404) (lf 3260711) (lf 999887088542466190)) (node (lf 11611185293) (lf 69825364451415) (lf 1376296) (lf 11611185293)) (node (lf 1007675) (lf 68727060930605) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 3984911095072614285324) (lf 69826371108926) (lf 1220629)) (node (lf 55528894308389) (lf 136904298930389) (lf 3350935) (lf 55528894308389)) (node (lf 3288719377) (lf 53332689952801) (lf 126454307012636) (lf 3288719377)) (node (lf 8389042221) (lf 69826572574799) (lf 8389042221) (lf 8389042221)))) (node (node (node (lf 2508919334607006007301) (lf 1613893) (lf 141303419347121) (lf 2508919334607006007301)) (node (lf 47832446984211) (lf 6510223439) (lf 3318163) (lf 47832446984211)) (node (lf 10846928735012546469894) (lf 53332555702301) (lf 3277151) (lf 10846928735012546469894)) (node (lf 11289668611578937106450) (lf 130307766132933) (lf 125358687682646) (lf 11289668611578937106450))) (node (node (lf 2751537159) (lf 5839118407) (lf 1892535) (lf 2751537159)) (node (lf 2214830107) (lf 132505178579089) (lf 3326235) (lf 2214830107)) (node (lf 385069) (lf 139103322218653) (lf 3252619) (lf 385069)) (node (lf 34088551858198) (lf 128108608659625) (lf 136355548954736) (lf 34088551858198))) (node (node (lf 6493974569610265067656) (lf 5369266184) (lf 140754468831452) (lf 6493974569610265067656)) (node (lf 2214830097) (lf 120960776315028) (lf 3195179) (lf 2214830097)) (node (lf 4228259887) (lf 12913288357382577635406) (lf 1753174) (lf 4228259887)) (node (lf 483381) (lf 13429734148748914294828) (lf 483381) (lf 483381))) (node (node (lf 46731190509573) (lf 13758931085) (lf 141304359002337) (lf 46731190509573)) (node (lf 10773348923201055662084) (lf 6376104027) (lf 3227975) (lf 10773348923201055662084)) (node (lf 7583703085) (lf 53332622835744) (lf 139649252048936) (lf 7583703085)) (node (lf 8523341883) (lf 69826438094895) (lf 8523341883) (lf 8523341883))))) (node (node (node (node (lf 155653) (lf 69823216672815) (lf 132507192058063) (lf 155653)) (node (lf 99516339626131) (lf 5436465223) (lf 141303956250849) (lf 99516339626131)) (node (lf 125906229436549) (lf 122060556427418) (lf 3260747) (lf 125906229436549)) (node (lf 91882494582086001678942224) (lf 9445746397716005191840) (lf 125356540198966) (lf 91882494582086001678942224))) (node (node (lf 13221601413) (lf 6778560517) (lf 811059) (lf 13221601413)) (node (lf 12282159251) (lf 62128917192781) (lf 3227925) (lf 12282159251)) (node (lf 1384489) (lf 105181121531399715726917660) (lf 3228003) (lf 1384489)) (node (lf 12349513892) (lf 129757741613220) (lf 126458870415456) (lf 12349513892))) (node (node (lf 92918464454789) (lf 56630687948871) (lf 8523849851) (lf 92918464454789)) (node (lf 6241394717) (lf 6107619411) (lf 3195173) (lf 6241394717)) (node (lf 401453) (lf 8265136760400524181660) (lf 3342715) (lf 401453)) (node (lf 136901614297269) (lf 136905372803241) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1204243) (lf 14631420108) (lf 2089087) (lf 1204243)) (node (lf 15100813469) (lf 52232641372183) (lf 3178801) (lf 15100813469)) (node (lf 7449600047) (lf 14967070935) (lf 2031736) (lf 7449600047)) (node (lf 434221) (lf 139104396091565) (lf 434221) (lf 434221)))) (node (node (node (lf 9798992004) (lf 12819292335) (lf 62129856946257) (lf 9798992004)) (node (lf 117108525670533) (lf 7449731143) (lf 3187075) (lf 117108525670533)) (node (lf 25841275035655) (lf 53332555816989) (lf 3178845) (lf 25841275035655)) (node (lf 132503030800529) (lf 1876069) (lf 139650191573046) (lf 132503030800529))) (node (node (lf 1543577607) (lf 11953940565911115702276) (lf 2040039) (lf 1543577607)) (node (lf 14429905047) (lf 7583965201) (lf 3162391) (lf 14429905047)) (node (lf 26391030841380) (lf 139103053766869) (lf 3309933) (lf 26391030841380)) (node (lf 101167217803412) (lf 61029808136231) (lf 126459138850916) (lf 101167217803412))) (node (node (lf 112710479126669) (lf 5436399685) (lf 8523833403) (lf 112710479126669)) (node (lf 990879889489084564) (lf 51132995510293) (lf 3326245) (lf 990879889489084564)) (node (lf 892973) (lf 53332690001999) (lf 131951059927056) (lf 892973)) (node (lf 136351858458792) (lf 62129722662989) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 3422740499) (lf 6241755205) (lf 69827176546398) (lf 3422740499)) (node (lf 29140078370853) (lf 51682885550102) (lf 3326269) (lf 29140078370853)) (node (lf 1450033) (lf 1843297) (lf 100066027552796) (lf 1450033)) (node (lf 1024045) (lf 1957999) (lf 1024045) (lf 1024045)))) (node (node (node (lf 2483200005) (lf 516129) (lf 62129789599792) (lf 2483200005)) (node (lf 954862087049461892) (lf 4058707078566841466894) (lf 3252619) (lf 954862087049461892)) (node (lf 56627600613383) (lf 68725987057749) (lf 3342685) (lf 56627600613383)) (node (lf 3557187603) (lf 59380406698020) (lf 136353669906516) (lf 3557187603))) (node (node (lf 4764917767) (lf 125358017388676) (lf 2089175) (lf 4764917767)) (node (lf 12550643867) (lf 132505178595473) (lf 3293463) (lf 12550643867)) (node (lf 101716705222821) (lf 123709890928797) (lf 3285391) (lf 101716705222821)) (node (lf 30239992635415) (lf 60480052314150) (lf 131956831289446) (lf 30239992635415))) (node (node (lf 11745239183) (lf 5369282628) (lf 8389615709) (lf 11745239183)) (node (lf 999903581619568782) (lf 50583239688212) (lf 3309863) (lf 999903581619568782)) (node (lf 15906218149) (lf 69825364418639) (lf 1474612) (lf 15906218149)) (node (lf 4228341787) (lf 62129722466349) (lf 4228341787) (lf 4228341787))) (node (node (lf 46731190509587) (lf 15906513101) (lf 1153061708313116862) (lf 46731190509587)) (node (lf 55528088969221) (lf 136354006221012) (lf 3178821) (lf 55528088969221)) (node (lf 7583703087) (lf 53332555735073) (lf 139648446742556) (lf 7583703087)) (node (lf 11658900732827557789724) (lf 69826572574767) (lf 11658900732827557789724) (lf 11658900732827557789724)))) (node (node (node (lf 9463472261) (lf 5704884293) (lf 1007715) (lf 9463472261)) (node (lf 47832446984199) (lf 7583965263) (lf 3326211) (lf 47832446984199)) (node (lf 10847144907794660253702) (lf 68725718556749) (lf 3293535) (lf 10847144907794660253702)) (node (lf 1482805) (lf 130307497435301) (lf 126458199326806) (lf 1482805))) (node (node (lf 2751537157) (lf 6912860231) (lf 1761463) (lf 2751537157)) (node (lf 1946378261) (lf 132506252353681) (lf 3211553) (lf 1946378261)) (node (lf 483373) (lf 139103053717709) (lf 3187075) (lf 483373)) (node (lf 30239925518358) (lf 132506789404841) (lf 138554572243056) (lf 30239925518358))) (node (node (lf 7674566190327676371080) (lf 647245) (lf 17181941996) (lf 7674566190327676371080)) (node (lf 6509830173) (lf 118761551593620) (lf 3244331) (lf 6509830173)) (node (lf 7449485359) (lf 15101321431) (lf 1835104) (lf 7449485359)) (node (lf 483357) (lf 13429788193594314162220) (lf 483357) (lf 483357))) (node (node (lf 46732801187861) (lf 15906611405) (lf 141304358904033) (lf 46732801187861)) (node (lf 10773348927599370608644) (lf 8255152219) (lf 3293511) (lf 10773348927599370608644)) (node (lf 3288670225) (lf 53332488618016) (lf 100067638165556) (lf 3288670225)) (node (lf 4228309039) (lf 13503521126143398363182) (lf 4228309039) (lf 4228309039))))) (node (node (node (node (lf 155655) (lf 11732696719070832541742) (lf 140203907735759) (lf 155655)) (node (lf 117108525670547) (lf 6376005711) (lf 1157564759124410608) (lf 117108525670547)) (node (lf 1026915284316102788) (lf 1810525) (lf 3293515) (lf 1026915284316102788)) (node (lf 97318524493969) (lf 9445746397716005126304) (lf 126456051843126) (lf 97318524493969))) (node (node (lf 13221666949) (lf 55531042086981) (lf 679987) (lf 13221666949)) (node (lf 14429642899) (lf 53331750395921) (lf 3277077) (lf 14429642899)) (node (lf 26940786663461) (lf 105181121517887267174711324) (lf 3309923) (lf 26940786663461)) (node (lf 12349513876) (lf 1892455) (lf 131956428636256) (lf 12349513876))) (node (node (lf 92368171745412) (lf 56630687883271) (lf 8389615707) (lf 92368171745412)) (node (lf 6241361941) (lf 5839151123) (lf 3227941) (lf 6241361941)) (node (lf 7315267629) (lf 1826911) (lf 1179664) (lf 7315267629)) (node (lf 136901614280873) (lf 1117024664621465768) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 1543675923) (lf 5436448837) (lf 69827243663455) (lf 1543675923)) (node (lf 15100813457) (lf 51682885648454) (lf 3277107) (lf 15100813457)) (node (lf 12819243183) (lf 17114587355) (lf 2064508) (lf 12819243183)) (node (lf 434205) (lf 139104127590605) (lf 434205) (lf 434205)))) (node (node (node (lf 1409359877) (lf 17114325175) (lf 62129856946225) (lf 1409359877)) (node (lf 117110136348821) (lf 5302181903) (lf 3195139) (lf 117110136348821)) (node (lf 56628003282983) (lf 68725718605909) (lf 3244381) (lf 56628003282983)) (node (lf 1080961229026328744) (lf 59930162520133) (lf 125358553464916) (lf 1080961229026328744))) (node (node (lf 2617319431) (lf 117111747289221) (lf 2040023) (lf 2617319431)) (node (lf 1270046982634954770) (lf 101553901350691461298487312) (lf 3211543) (lf 1270046982634954770)) (node (lf 22542538801160) (lf 121510733455517) (lf 3342701) (lf 22542538801160)) (node (lf 1499191) (lf 60480052543558) (lf 131956697071716) (lf 1499191))) (node (node (lf 918828891648401540) (lf 4765294601) (lf 8255135803) (lf 918828891648401540)) (node (lf 990879889489084556) (lf 50583239802948) (lf 3211559) (lf 990879889489084556)) (node (lf 11879686309) (lf 69825498701911) (lf 138548129792016) (lf 11879686309)) (node (lf 516155) (lf 62129722662957) (lf 516155) (lf 516155))) (node (node (lf 3025491222364862709779) (lf 7315497029) (lf 69827176546366) (lf 3025491222364862709779)) (node (lf 55528357437477) (lf 999917878962077846) (lf 3277119) (lf 55528357437477)) (node (lf 3288719401) (lf 53332690051153) (lf 116558702215196) (lf 3288719401)) (node (lf 1024029) (lf 69826572574823) (lf 1024029) (lf 1024029)))) (node (node (node (lf 4630683653) (lf 401441) (lf 62129655382064) (lf 4630683653)) (node (lf 954862087519248516) (lf 8781650092566125265038) (lf 3260675) (lf 954862087519248516)) (node (lf 56628540203047) (lf 53332555767837) (lf 3211615) (lf 56628540203047)) (node (lf 3959873587) (lf 55531914428452) (lf 138552693194836) (lf 3959873587))) (node (node (lf 4765048839) (lf 125358554259588) (lf 2089143) (lf 4765048839)) (node (lf 14698127515) (lf 132506252353741) (lf 3326231) (lf 14698127515)) (node (lf 101716168319113) (lf 139103322218701) (lf 3309935) (lf 101716168319113)) (node (lf 34638307581975) (lf 1071984270166769830) (lf 138553901154406) (lf 34638307581975))) (node (node (lf 13892722831) (lf 4698177544) (lf 8389501021) (lf 13892722831)) (node (lf 999903581619536014) (lf 121510599237829) (lf 3326247) (lf 999903581619536014)) (node (lf 15906218125) (lf 12913153249393756520526) (lf 1490998) (lf 15906218125)) (node (lf 8254906427) (lf 68726792429645) (lf 8254906427) (lf 8254906427))) (node (node (lf 46732801122323) (lf 14832738501) (lf 141304359002361) (lf 46732801122323)) (node (lf 55528894275589) (lf 136354476007638) (lf 3227973) (lf 55528894275589)) (node (lf 3288703017) (lf 53332622934096) (lf 117659019165736) (lf 3288703017)) (node (lf 1564735) (lf 69826438291535) (lf 1564735) (lf 1564735)))) (node (node (node (lf 10000343173) (lf 6778626117) (lf 1007699) (lf 10000343173)) (node (lf 1252030384766599174) (lf 62128917192783) (lf 3350935) (lf 1252030384766599174)) (node (lf 10847144912193109417990) (lf 51132995575837) (lf 3318163) (lf 10847144912193109417990)) (node (lf 3557187621) (lf 129757943210180) (lf 131955757547606) (lf 3557187621))) (node (node (lf 2751602697) (lf 6912925767) (lf 2039929) (lf 2751602697)) (node (lf 6241361947) (lf 5839167571) (lf 3293473) (lf 6241361947)) (node (lf 163831125229612) (lf 121510330736797) (lf 3219847) (lf 163831125229612)) (node (lf 34088551759894) (lf 136905372803301) (lf 139654083887216) (lf 34088551759894))) (node (node (lf 7674638256168252850316) (lf 745549) (lf 17181941980) (lf 7674638256168252850316)) (node (lf 6509830161) (lf 120960574849172) (lf 3260715) (lf 6509830161)) (node (lf 4228243495) (lf 140202833862863) (lf 1867876) (lf 4228243495)) (node (lf 1024059) (lf 13429788191944442740780) (lf 1024059) (lf 1024059))) (node (node (lf 46732801122309) (lf 15906480269) (lf 141304224751857) (lf 46732801122309)) (node (lf 125906229469349) (lf 6376087635) (lf 3162443) (lf 125906229469349)) (node (lf 7583703081) (lf 141302345441489) (lf 138550545711156) (lf 7583703081)) (node (lf 8523341879) (lf 13503584177088541343790) (lf 8523341879) (lf 8523341879))))) (node (node (node (node (lf 141838207991812) (lf 12819325111) (lf 140203907735727) (lf 141838207991812)) (node (lf 117110136283283) (lf 7449747535) (lf 1157564758855909600) (lf 117110136283283)) (node (lf 1368103) (lf 53332555817045) (lf 3342667) (lf 1368103)) (node (lf 132503030849681) (lf 6913040483) (lf 131953610063926) (lf 132503030849681))) (node (node (lf 13221798021) (lf 46734412128261) (lf 67076786634802) (lf 13221798021)) (node (lf 12282159239) (lf 7584096337) (lf 3293461) (lf 12282159239)) (node (lf 22542605918217) (lf 105181121531399715324264476) (lf 3342691) (lf 22542605918217)) (node (lf 101167217803412) (lf 61029808365607) (lf 138553498501216) (lf 101167217803412))) (node (node (lf 86321394720901) (lf 12027736550504854511622) (lf 8389615675) (lf 86321394720901)) (node (lf 720662262378037388) (lf 1744981) (lf 3260709) (lf 720662262378037388)) (node (lf 368677) (lf 53332690034775) (lf 85771570872336) (lf 368677)) (node (lf 136351858475188) (lf 1941613) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 3422724115) (lf 6241787981) (lf 69827243532351) (lf 3422724115)) (node (lf 123705863938193) (lf 51682885648406) (lf 3309875) (lf 123705863938193)) (node (lf 11879702671) (lf 14967038159) (lf 2080894) (lf 11879702671)) (node (lf 1024053) (lf 139104127590573) (lf 1024053) (lf 1024053)))) (node (node (node (lf 2483101701) (lf 17114325167) (lf 62129789829200) (lf 2483101701)) (node (lf 117110136283269) (lf 7449862223) (lf 3219847) (lf 117110136283269)) (node (lf 30239321546759) (lf 51133398294557) (lf 3277149) (lf 30239321546759)) (node (lf 3691421747) (lf 55531981545509) (lf 126458065109076) (lf 3691421747))) (node (node (lf 4764803079) (lf 125908377182341) (lf 2039991) (lf 4764803079)) (node (lf 1270064576834273307) (lf 132506252353743) (lf 3227927) (lf 1270064576834273307)) (node (lf 26391030841352) (lf 139103053766813) (lf 3211631) (lf 26391030841352)) (node (lf 34638307680295) (lf 60480052543526) (lf 138553766936676) (lf 34638307680295))) (node (node (lf 918828892453707908) (lf 5436399625) (lf 13946306041455445753914) (lf 918828892453707908)) (node (lf 990879889489035404) (lf 50583239802900) (lf 3227943) (lf 990879889489035404)) (node (lf 15906250925) (lf 69825498701903) (lf 1277980) (lf 15906250925)) (node (lf 483379) (lf 68727060930637) (lf 483379) (lf 483379))) (node (node (lf 84672462880915) (lf 7315628109) (lf 69827176415294) (lf 84672462880915)) (node (lf 29139809902597) (lf 123709622509781) (lf 3326271) (lf 29139809902597)) (node (lf 62125695688745) (lf 53332690051105) (lf 117658213859356) (lf 62125695688745)) (node (lf 3557138461) (lf 62129856897071) (lf 3557138461) (lf 3557138461)))) (node (node (node (lf 4630814725) (lf 4161142816) (lf 141303419347177) (lf 4630814725)) (node (lf 1237015) (lf 1712209) (lf 3293443) (lf 1237015)) (node (lf 56628540137479) (lf 68725987057741) (lf 3244383) (lf 56628540137479)) (node (lf 3691405331) (lf 59380406452260) (lf 139652204838996) (lf 3691405331))) (node (node (lf 1122313) (lf 1630279) (lf 1892567) (lf 1122313)) (node (lf 1286173) (lf 123709085556881) (lf 3293467) (lf 1286173)) (node (lf 8560118009301034123428) (lf 123709890863261) (lf 3342703) (lf 8560118009301034123428)) (node (lf 34088551858214) (lf 132506789404901) (lf 139653412798566) (lf 34088551858214))) (node (node (lf 2951695242168969052168) (lf 5369282568) (lf 68727664902236) (lf 2951695242168969052168)) (node (lf 1318945) (lf 120960776315076) (lf 3162411) (lf 1318945)) (node (lf 3288719399) (lf 12913288357932669026382) (lf 1736788) (lf 3288719399)) (node (lf 12752216218) (lf 68726792429613) (lf 12752216218) (lf 12752216218))) (node (node (lf 29139004465157) (lf 15906480325) (lf 141304359002353) (lf 29139004465157)) (node (lf 10773132750418941878276) (lf 1794139) (lf 3211591) (lf 10773132750418941878276)) (node (lf 62125695672361) (lf 53332622934048) (lf 131952670539816) (lf 62125695672361)) (node (lf 4228341815) (lf 69826438291503) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 10000375941) (lf 6778691653) (lf 1007667) (lf 10000375941)) (node (lf 1252047976952643590) (lf 6510223437) (lf 3211529) (lf 1252047976952643590)) (node (lf 100617059360903) (lf 68725718556701) (lf 3342687) (lf 100617059360903)) (node (lf 3557072917) (lf 129757943210148) (lf 139652339056726) (lf 3557072917))) (node (node (lf 9740061023700435124228) (lf 5839052807) (lf 141303956054201) (lf 9740061023700435124228)) (node (lf 2214830101) (lf 6107603027) (lf 3326241) (lf 2214830101)) (node (lf 12483674284) (lf 139103053717661) (lf 3277179) (lf 12483674284)) (node (lf 855785096552431766) (lf 132506789388457) (lf 139654889193596) (lf 855785096552431766))) (node (node (lf 7674638256168252850312) (lf 745551) (lf 16980476124) (lf 7674638256168252850312)) (node (lf 1297089471455658000) (lf 990910679573102740) (lf 3309867) (lf 1297089471455658000)) (node (lf 7449468967) (lf 15101321423) (lf 1884262) (lf 7449468967)) (node (lf 3959857181) (lf 139104396091621) (lf 3959857181) (lf 3959857181))) (node (node (lf 10182836931262867980292) (lf 8707854109071898083468) (lf 141304224751841) (lf 10182836931262867980292)) (node (lf 125905424130181) (lf 8255168603) (lf 3195211) (lf 125905424130181)) (node (lf 62125695639569) (lf 141302345441441) (lf 116560447045686) (lf 62125695639569)) (node (lf 8523341871) (lf 13503584176538181550126) (lf 8523341871) (lf 8523341871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb922e0c23d05c9 0x11ba2e1c2430696 0xaf417345c58886 0x172620e82cc8b8f) (w 0x107423745cb88ae 0xec421181ba8b9b 0x80c08481b68b9f 0x130426d80f9027a)) (q (w 0x1224248848b0926 0xfb423645d1800e 0x175620f81b88ba7 0x109417345d788de) (w 0x176e0c781b88bb3 0x6922eec2bd059d 0x134209ac1a9026a 0xe1c1d644d18a66))) (q (q (w 0x178615e82e48bbf 0x13fa2f1c3df08b1 0x11e422e45e58a7a 0x17a621083948bcf) (w 0x17ae172841d08d5 0x2722f6c1fd08dd 0x63c0d045ef895a 0x17ce1e3845e8be3)) (q (w 0x126425945f5860a 0x137c28e85048933 0x17aa259c13d04c2 0x1172146c28d0522) (w 0x12742704291860a 0x14e425744e1827a 0x17ae19f82d8895f 0x17de196833d04c5)))) (q (q (q (w 0x118225ac49d0969 0x15722fcc34107c2 0xc4c2b245fb8792 0x17fe1e384608bfb) (w 0x98a300c44908dd 0x10941684603865e 0x137e26f813c8c0b 0x162303c33908b9)) (q (w 0x7b42a74059808e 0x154c0e185548c13 0x18360fe81b68c17 0x154c307c1e70ac9) (w 0x9842f2852e8c23 0x4aa30ac3fb0c27 0xd34172461781d2 0x183420f85ec8c33))) (q (q (w 0x7942a7461b869a 0x187e01e85448c3b 0x136c310c5390921 0x3c40954623800e) (w 0x1c31085008c4b 0x7fc1fd462184c2 0x123c2f7462788d6 0x154a247c007091a)) (q (w 0xf2420a45ef8346 0x18ae0be84148c53 0x1574316c21f0599 0x18c606b805e8c5f) (w 0x18ce05a832f0605 0x6da31ac5f30829 0x18e60fe8637831e 0xe521a0c3410c05))))) (q (q (q (q (w 0x127424d460381e2 0xb3421083908937 0x18ee109837a893b 0x6da31ec44308ad) (w 0x7142a9463f883e 0x160c1e485868c83 0x1916153837a8c87 0xb4a323c2a704ad)) (q (w 0x12440034649843e 0x138429b44918926 0x192e10f85828927 0x4f2326c26d08ad) (w 0x136c09e46238c46 0x1406280826089b7 0xc0e1b280b50605 0x75a1b2c17d0c49))) (q (q (w 0x107c23741d78166 0x1a328c60d0c9f 0xdda244c48b0912 0x7e4249448b862a) (w 0x11ac237816307f6 0x195611783a08ca7 0xb7a32bc18900b9 0xd342bc4659845e)) (q (w 0x2c403745758aea 0x2d4065465b810a 0x9842f285148cbb 0x197e22185ec8bcb) (w 0x108c1c94661869a 0x10841d646638342 0xc7c2ee466585d2 0x19a6029805e8ccf)))) (q (q (q (w 0x33a335c3ed08d5 0xfdc259466d8092 0x10841d8466f87ea 0x19ce20d83ac8ce3) (w 0xbaa33ac67105d1 0xf7c22d4677847a 0x16441f6858e8cf3 0x19f611e82e88cf7)) (q (w 0x96224dc49b000d 0x8f41d9467f807a 0x1a0e1c383ae8d03 0x152a342c3ed0821) (w 0x10522a5c17d02f6 0xaec03046878556 0x1a2e1c383b08d13 0x5340c6468d847a))) (q (q (w 0x1a3e1f68680829b 0x11b2348c33105b1 0x7b42b546938886 0x87c2d746958b12) (w 0x840a881048d2f 0x4161a9828c8043 0x1a0a8c497000d 0x1254003428d891a)) (q (w 0x123626b813c800f 0x4f224ac4d90279 0x13940cc413d89ba 0x6662738198892f) (w 0x98226bc4fd04c1 0x140c13044d989fe 0x1396282826089bb 0xe22130c50704c1)))))) (q (q (q (q (q (w 0x149c1c444e78a46 0x13fe292838889fb 0x113a1c4c5210711 0x150c22745038a7e) (w 0x113e2a0844e8a0b 0x1232255c53b0955 0x14ec26b448d8a76 0xe2629d838889af)) (q (w 0xa32261c53d0985 0x14f424a428d8a7a 0x136629e84d8892b 0x1312251c5390945) (w 0x14e426744c58a72 0x13d629c84f4899f 0x139a27cc53909f1 0x14cc26344e78a72))) (q (q (w 0x1e2998006898f 0x137209ec5330279 0x147425344dd8a66 0x12de28e84b6894f) (w 0x13ea25ec51d0979 0x147428444fb8a3a 0x142628e85108a0f 0x542288c51d0a35)) (q (w 0x147427241518a3a 0x13be27884ee89cb 0x12e2265c4f10995 0x13c426a44b989e2) (w 0x12a627884a889ab 0x12fa275c4f109d5 0x3c433144bf89e2 0x146e078839689e3)))) (q (q (q (w 0x14760c083c90d0d 0x85a290c21f0b61 0x112c2f645238302 0x149e01080ce8a4b) (w 0x14ce16082bf0c41 0xe5229cc2a704b1 0x1c421081ab01d2 0xfa229dc2d3059a)) (q (w 0xfac208415382a6 0xd24300453d878e 0xa7415182608a7f 0x150e08886828a83) (w 0x17d61bd85f50829 0xd8c3194663854e 0x2c4052806e86c7 0x14ac1ee406f8106))) (q (q (w 0x65c0dc40a589ca 0x1a6603882d08c67 0xdda34dc3070599 0x1a7e183869d8692) (w 0x6a22ffc3050bfd 0x4f427446a181d2 0xc2c34e44e983e6 0x1a8e08883b08d3b)) (q (w 0x1a9619f808d05b1 0x1a9e1c383ed0759 0x103a354c10f0375 0x8c11946ab851e) (w 0x23406782dd04f2 0x5640ad846c8047 0x5640ad847084f3 0x135c29483da8d5b))))) (q (q (q (q (w 0x9e2358c1450d5f 0x18fe0ac81570c7e 0xf6a359c015072d 0x108c1d846b5828a) (w 0x5640ab81bc8d6f 0xf54112849c8d73 0x1af601983b08d77 0x1afe0ad81570d05)) (q (w 0xeb2360c3870725 0x1af2361c289051e 0x7d40db46bd8062 0x1b1e1c383908d8b) (w 0xe5a359c0f30d65 0x1ac2364c26b04de 0x112c23746cb84de 0x108c1c846cd83f2))) (q (q (w 0x1b4613783908d9f 0xe5a369c3870d79 0xa1c23543d787ae 0xe5a36ac34f06f2) (w 0x4c09646d788aa 0x1b6e04682dc8db3 0xbb2293c5270351 0x3a41cb42ed868a)) (q (w 0x994134849c8dbb 0xbb611b82ec8dbf 0x11b2370c34f08dd 0xacc02e46e38896) (w 0x92414a46e580aa 0xd9c02a82b30806 0x151c19f854c8493 0x100e23b845c852b)))) (q (q (q (w 0x151e13282690b95 0x137a2a6c53707f5 0x85a2e5c16d02ea 0x13b410246e783fe) (w 0x1bae36684b28dd3 0xb3205dc0bb0601 0xe1c1ca46ed857e 0x150c14583b08ddf)) (q (w 0x8ca2a1c111070e 0xb6e16c82db04ea 0xb32378c009010e 0xd2427246f38bd2) (w 0xd2428046f5869e 0xafc34d46f7869e 0xa96152837a8d37 0x11aa2ebc1fd0bad))) (q (q (w 0x59c0a646f98886 0x12c067405b80b6 0x59e04681a4829b 0xde202dc05b00c1) (w 0x1bee14c82530512 0xe4235fc6bf042d 0xde237ec21d07aa 0x4540db46c38d86)) (q (w 0xa0c1d646ff83f6 0x1b0e3618701850e 0xde2381c52f07f9 0x26c08d47058552) (w 0x17c00d804e8e0f 0xfb4207401b80ba 0x6041e38686809f 0x1c2e1e383908e13))))))) (q (q (q (q (q (q (w 0xde208fc11f037d 0xfb4238470d854e 0x1c4602480608e1f 0x1702389c3e708bd) (w 0x12a413046718ce2 0x52435747158532 0x8e408282928e2f 0x87c1ca410587e2)) (q (w 0xbbc16c4293870e 0x1c6e19884608e33 0xbf617c82fd059d 0x1c7616b802505b1) (w 0x11ca38fc0db0c89 0xaec1c24407880e 0x11ca390c4810577 0xda4239472386c2))) (q (q (w 0xcfc22f4405880a 0x1c9e0bd82168e4b 0xe7a394c1fd08d9 0x7f40dc472b87be) (w 0x8ca397c18f0e5b 0x186a398c3df07c2 0x110c213461b8222 0x60415584128e67)) (q (w 0x1cde0be84128e6b 0x1ce615c804b00c1 0x178a39dc3130599 0x5ec098473d8902) (w 0x1d0619882d68e7f 0xab6156850709a5 0x69a283c1c10349 0x75a3a1c1c101fa)))) (q (q (q (w 0x61c3a2c13f0412 0x19431141898312 0x6dc37f81bb03ee 0x1d2615e82e88e8f) (w 0x1d2e13782f904c1 0x1d3610082030965 0xeb41d8815f0231 0x1d403e849a8e9f)) (q (w 0x53c0aa805c8ea3 0x53e125837480bb 0x131404d86a901f1 0x1aa626f84db02a2) (w 0x26c0dd803505d1 0x1d5609181c88ea7 0x11ca3abc26d04a5 0x104a3acc3eb068a))) (q (q (w 0x9dc118475b854e 0x1d7e18f862c8ebb 0xff23b0c2a906f5 0xcfc22e46138c26) (w 0xa0c20e86188ec7 0x99c20a47658daa 0x9c118476784de 0x8c623e85e2804f)) (q (w 0x41235dc31b0d75 0x2404a410586a6 0x99c36f40098122 0x25618d85468123) (w 0x17c2082c29b0209 0xc44130454781e2 0xe1c30146df860e 0x1da619c85e28c07))))) (q (q (q (q (w 0x17fe31685ff0a35 0x73403286bd0c45 0x6ec09581a102b2 0x566088818f0c6e) (w 0x4440ac81430255 0x56400681a082b3 0x3d40d04159831e 0x188e15e862c81eb)) (q (w 0x117215dc47b0575 0xa5c12b432f865e 0xe7c13a80268ed7 0x9e1ef8231073a) (w 0x9d616887510dbd 0xeb23b6c2f30705 0x1dc61c3876f847a 0xcd6194833504c5))) (q (q (w 0x1dce26c851506ad 0x1dd604c81970375 0x1dde18d864d0599 0x1fa3bcc15f07fd) (w 0x95a3bdc4890942 0x178611c85e1050a 0x1dea3bec14101f5 0x117a3bfc0990136)) (q (w 0xcdc1c247818672 0x57c20942b5856a 0xbbc3a0433782ae 0x104c0a280a48f07) (w 0xc404f4785881e 0x11aa3c3c1b9036e 0x11b23c4c44906a2 0xd4c259478b8baa)))) (q (q (q (w 0x99c1bb478d86a2 0x1374287478f86f2 0x1e4e21785548f23 0x1e5626d84cf0231) (w 0x33a3cbc2830c41 0xa14207415582aa 0xe5a3ccc3f108d6 0x1e6e10f82d1033e)) (q (w 0x1e761a9823905c9 0x68a374c13d0dd1 0x1943bd479f8382 0xd2c1a385008f43) (w 0x1e960ad83fa8f47 0x13ca3d3c21b0c41 0x44431b47a9891a 0x1eb622185d28f57))) (q (q (w 0x12ca3d7c3d10965 0x8f412947b185f2 0x1ed604c82e68f67 0x1c723dbc48f05d1) (w 0x51c24a47b98662 0x106c3b747bb899a 0x4cc0d447bd8ba6 0xb8c0de4133834a)) (q (w 0x1f0600980f68f7f 0x1f0e0a3814b0725 0x13823adc3ed0eb5 0x17023e2c1d903c6) (w 0x1adc30647c78b9a 0x7ac25946b78222 0x180e10f86028f93 0x19d2338c23d0ce1)))))) (q (q (q (q (q (w 0x115a33ac2450136 0x123a3e5c445061a 0x1efc32847cd80ea 0x1efe08881fd0d6e) (w 0x1f3e153834d06e9 0xe8a3e8c21f05a1 0xfd423547d381d2 0xc34376446b869e)) (q (w 0xd4417246ed843e 0x4c23eac23d0586 0x196a3ebc0ed02ea 0x8a41ca40a38146) (w 0x914345465b81e6 0x7e4371468b8226 0x102e20586928fb3 0x1f6e22282f908ad))) (q (q (w 0x136a3eec2a10965 0x50c25947df87e6 0x1f8e221866a8fc3 0x5162098145081d) (w 0x2ba3f2c31106f5 0x125426641d383a6 0x115c133840e8fcf 0x1f9c08d47e9879e)) (q (w 0x7fc0fc84de8fcf 0x19ce33985d28fd7 0x9823f6c2bd0eed 0x22c32c47ef8516) (w 0x1fc620d83ae8cb3 0x1dd23f9c3ed0cd6 0xc4c31647f58222 0x1fe608886708fef)))) (q (q (q (w 0xa923fdc3470965 0x26c24842a5862e 0x1ffe08b86748ffb 0xebe0ae8163075d) (w 0x20063c380070961 0x3c41c381590259 0x14ee10f853a82b3 0x1c9a2f4c21f0bd1)) (q (w 0xa14209480381ba 0x7a43f54805851e 0x202601987a0900f 0x202e15e85c705ca) (w 0x104404883cd0f19 0x7e40ff84690826 0x3407981308123 0x203605f821688d3))) (q (q (w 0x126a407c28905d1 0xac3a448118136 0x44e0898245025e 0xb32122c4810c0d) (w 0x109a368c2250da2 0xa2c37c474985f6 0x137428783229027 0x97e12f8322902b)) (q (w 0xaea40bc2bd0fa1 0x11ec23942bb86c2 0x16fc2008361041a 0x1e9437144018b12) (w 0x206e3f583531033 0x206426d481d89b6 0xce429345318a62 0x894166481981c6))))) (q (q (q (q (w 0x207e24d86df04c2 0x208608887750c41 0x4b409881570239 0x209601a812c9047) (w 0x4ee07d813b0331 0x16f43b4c4810ed1 0x16fa413c5b10b52 0x472414c589086a)) (q (w 0x1df407d812f0272 0x113c213482b9046 0x1334264882a905b 0x982417c28d02a2) (w 0xa241a888318436 0x15ca419c2bd05d2 0x4ba413c5bf104e 0x105241ac12d0efa))) (q (q (w 0x201c10b48378302 0x12ca41cc5cb100f 0x1db241dc6f90516 0x1fb4130483d81c6) (w 0x20fe1a883530886 0x11bc23882fb0fdd 0x20ea3f7c1510fd6 0x20ee37c85c502c6)) (q (w 0x1594420c4790c0d 0x210e2ad85670a9e 0x16f2422c4350aa9 0x133c41548478902) (w 0x212626b85010982 0x212e21381b31069 0x13f426084d51055 0xbec424484d8712)))) (q (q (q (w 0x20bc035884d084e 0x132417d884a9093 0x126c0a8826109fa 0x93411e88490132) (w 0xcc13582bd0472 0x212e24c809c9093 0xb942e382211091 0x7742594849857a)) (q (w 0x77424a484f861a 0x90c41184cd10a3 0x4b40ab8175109e 0x9ac00880170262) (w 0x88411c862090a7 0xb3c42482d090ab 0x1fba424c817057a 0x74421347ef8936))) (q (q (w 0x6a41e386dc83a3 0xc7431046dd88c2 0x1b62310c079061e 0x4c09846d9801a) (w 0x124c3d24857801a 0x202c42b817d02ea 0x1944145815f0c42 0x1943df81fd08e2)) (q (w 0x171c15e82e50066 0x212c2e544938d9a 0xcc03288571097 0x1943668493091e) (w 0xaf417280331092 0x114442144938b8e 0x216603c848e9087 0x15142b080e70575)))))))) (q (q (q (q (q (q (q (w 0x5f42ad85670a9e 0xc14405885702f6 0x216e2f385668577 0x21762b283050ab6) (w 0x212424982bb063e 0x124e20185608577 0x20a6414817d0ace 0x123a42fc19b0575)) (q (w 0x218e17288618066 0x1b340fe85cb1019 0x1e84032815110c6 0xcc42f82cd002a) (w 0x21242e382bd05ca 0x6d4300485f8336 0x87c10d883510aa 0xb9401981510992))) (q (q (w 0x1582431c5c7057a 0x5ec0be85450d12 0x1c4c09f468982d6 0x93409747138416) (w 0x1a2438981bf020e 0x38c066855d0166 0x68400e801f01e2 0x1fbc03181930126)) (q (w 0x171c1728033012e 0xaf4168826b060a 0xb1c004855303c6 0x4c4108864e8013) (w 0x7600880170342 0x1fcc00fc4390abd 0x6fc083873d0ac2 0x157406580b30e26)))) (q (q (q (w 0x6842a780f101c6 0x1fbc004819303ca 0xb4413581e3003a 0xaf41728033012e) (w 0x2618285530b8e 0xb3a031c07d0f99 0xcc2aa80630012 0x154c2e382bd05ca)) (q (w 0x9ac00e87ee8013 0x136a049c2d103c6 0xb42059c49103c6 0x424059807d003a) (w 0x1b3400480990c72 0x10f42a9855b0396 0xaf4172803310be 0x112413040098b8e))) (q (q (w 0x76238846f0516 0x2ce0b6821109c2 0x11c4224828b1029 0x47409740cb88de) (w 0x136c267824d047a 0x79405980cb03fe 0x215410086008167 0x17c407880eb0ba2)) (q (w 0xb94019818f0132 0xb3c168826b0b8e 0x87c41740cd857a 0x934431411d802a) (w 0xf6a0dfc2bd05ca 0x332300c4f10296 0x1742066c5f101de 0x1746078818f01d6))))) (q (q (q (q (w 0x2ca344c85f0aa5 0x171c17280330d9a 0xaf416782d104d6 0xc340f0883a8167) (w 0x9ac17280eb0166 0x2ce15e82cf05a2 0x24e0d081930125 0x171c17280330166)) (q (w 0x18a059c2bd059e 0xb9405981e18066 0x1592059c5c7057a 0x80c26d40098012) (w 0x149400485c503e2 0x264066807d0922 0xb9401986890166 0x2162004c2bd0b8e))) (q (q (w 0x170c41140b380ca 0x12b425884d909a2 0xb3434d8311013a 0x202c00680150026) (w 0xaf417280330166 0xb32059c5c700ca 0xcc3d08315037e 0x171c03282bd05ca)) (q (w 0x14d43d241bf8166 0x112c27084e502ee 0x11c4237801d0516 0x1ab40da81110622) (w 0x215c09682cd0d36 0x6fc00680150026 0xb942e388490166 0x11c2059c009057a)))) (q (q (q (w 0x1ab409787eb02be 0xc1c27284b3049a 0x3ac11c86cd0622 0xaf416782d105ca) (w 0xb9401982cf0126 0xcc03185c7057a 0x18e2e382bd05ca 0xa2c1fd83110f9d)) (q (w 0x18dc238801d0212 0x1d4429b81fd0f56 0xcc0598063019a 0x242e382bd05ca) (w 0x192c2f185868013 0x24e21a85b080c7 0xf7c2de85e70b49 0x18e031809308b2))) (q (q (w 0x123a049c0930b05 0x4c2059c03301de 0x64443080111096 0xb4401980b30342) (w 0x2ce2e382bd05ca 0x18c2de84790b49 0xf1c1ef824b082a 0x86418280930746)) (q (w 0xcdc20085ba80c7 0x93412585b5025e 0x3a403185a7047a 0x18e0b681e701e2) (w 0xc8c285823909ad 0x8f427340cd84d6 0xbec031842709b6 0x7940ec81e7019a)))))) (q (q (q (q (q (w 0x18e07580f1057a 0x8e411e84e509fd 0x644272882c8323 0x13fc21341bf8472) (w 0x64c03181a083e3 0xb9416782d10166 0x18e0048849057a 0x2ce0bb816f09b5)) (q (w 0x14021eec26f07b9 0x472200c31b061a 0x97a08ec23d049a 0x784031425f84b6) (w 0x14962e382bd05ca 0x5ec0be82670559 0x4c42b82591046 0xb34310880b001a))) (q (q (w 0xaf411c823d023a 0x169e032848e855b 0xcc03180650559 0x14942e382bd05ca) (w 0x215427f874880c7 0xb3c16880f104d6 0x8f415e818f0be2 0x4ac08484da855b)) (q (w 0x16ee08887468a4b 0x170e03e80ef0be1 0x192e2e181510559 0x78c0ec85cb0a49) (w 0x544248819f0a4b 0x26c32585c30d13 0x20c4166464b8132 0x93431082cc8d37)))) (q (q (q (w 0x188431647138262 0x1c4c0a380fa8e8f 0x2152389c1510992 0x6cc21385cb089a) (w 0xb34126821b106a 0x13fc38984c90576 0x202c11c8151047a 0x26c172864b1092)) (q (w 0xaf403185c70132 0xaf422280ba889b 0x8e43a340bb863e 0x26404d880b057a) (w 0xaf4172864b1092 0x111622680630b8e 0x111400a82bb0599 0x171c172864b1092))) (q (q (w 0x6fa031c2bd00c6 0xdd4183819d03b2 0x934125821b0262 0xb320cec2bd05ca) (w 0x171c019819d04ea 0x67615e82e50472 0x92c15dc21506f1 0x8e401982bd04ea)) (q (w 0x53e0a782cc84eb 0x6fa13ac2bd04ea 0x64442a819303a2 0x9d40ce4445857a) (w 0x67615e85c705ca 0xb940ce8313029d 0x53e0318009057a 0x6cc0df819103a1))))) (q (q (q (q (w 0x4c409682e51052 0x171c405800d0026 0xc1c1828009057a 0x18c18a83130622) (w 0x202a004c14f1092 0xb341bb801501b6 0x54404419d857a 0xaf42e382cd05ca)) (q (w 0x2124004819c84eb 0x123a004c063029e 0xcc0a884910a4a 0x1d42e382bd05ca) (w 0xaf407887d100fa 0xa0c15d414f8012 0x11a4359817d0d62 0xc1c18883151016))) (q (q (w 0x53c424800900c6 0x18a141c2bd05ca 0x53c4248283033a 0x8a405d8796833b) (w 0x1aec166827506ea 0xb94019819d0626 0x18c15e85c700ca 0x260a788490012)) (q (w 0x18e2f184350b0d 0x2ee23c84770b49 0x160a0a7c23f0889 0x11dc2b0419d886a) (w 0x95a13ac19d00c6 0x8fc42a42838056 0x11dc33c42bb8436 0x15940ce8561088b)))) (q (q (q (w 0x142412f419d8ace 0x1abc0f2852b0696 0xbf40f186c907b6 0x3c415e82cf09e2) (w 0x1136017882487b7 0x2ec2d2c21f0bfd 0x10c42c2464b857a 0x1e8c248868b086a)) (q (w 0xaf423b85ff044a 0x1d403e864b0ac2 0x1abe015812c8c97 0x241ed864b0ac9) (w 0x120429085fe8c97 0xc435745218716 0x207c226c44d05d2 0x14842d4834b068e))) (q (q (w 0x1d432585bf0b7a 0x67407883db00fa 0xc8a0cec009057a 0xf6e26e850f03ca) (w 0x137616782d104d6 0x143e3a8819f0899 0x86c15e852184c2 0x153c240883c8bff)) (q (w 0x17fc16683050ab6 0xd1417082c7087a 0xd441a984dd00f6 0xaf40ce8009069a) (w 0x5d440e464b8ac2 0x10e42da46af82da 0x20541338253047a 0x192c2c485ff059a))))))) (q (q (q (q (q (q (w 0xd3415e84dd00f6 0x674004835306a2 0x10541b683da833b 0xbf40f1826b014a) (w 0x5f440282cf05a2 0x1376136841487b7 0x159a2ffc7671029 0x11e42b3464b908a)) (q (w 0x201417c85fe8d63 0x150426e82608bff 0xf6c0be88050a1e 0x1b7a26ec347057a) (w 0x201426e82cd0a1e 0x137615e83db02fa 0x105413681e30149 0x1482287c17d100a))) (q (q (w 0xb341a8850f04ca 0x1ec26e85ff0c96 0xaf40be880507b6 0x95a0cec19d0012) (w 0x64c24d43db8072 0x13c40d082290e96 0x137607882cf05a2 0x8a40c982890f6d)) (q (w 0xaf416881a109ba 0x1e8c19144dd81e2 0x87c16686c905f2 0x1d43a884910a26) (w 0x113426e807b00fa 0x2415e819d01e2 0xba404c8488833b 0x9ac19180cd0a16)))) (q (q (q (w 0x137604c806c8647 0x109c14783b309fd 0x140c15682610212 0x54424d85d10d52) (w 0x77c05e84dd000e 0x63c17e87530b86 0xaf416782d104d6 0xba2075c5f101d6)) (q (w 0x12440a782ad8132 0x3ac191834d0f46 0xb3c16882fd04d6 0xaf40c787530b86) (w 0x3ac03a868881d7 0x170c15e818f0ea6 0x109c0ea850481d7 0x63c31b83b309fa))) (q (q (w 0x6740758008829f 0x544248852481d7 0x3ac07885f100ea 0x6740c785c30ea6) (w 0x19bc1d940eb857a 0x139c28a810d06ae 0x67628084d90966 0x3aa0eac2ff084d)) (q (w 0x27417440eb83ce 0x98425883238512 0x1f415e8751000e 0x4441d9400780ea) (w 0x19f4126882a89e3 0x126c035850385d2 0x143e3b6855a8a17 0x142c00181cf0331))))) (q (q (q (q (w 0x139413084c909a6 0xb3c168826b05fa 0x13444114199857a 0x12c400b801109a3) (w 0xeb4035809d091e 0x664144828f05d2 0x66615e82d10846 0xf6a09dc4c90275)) (q (w 0x4ec2728289050a 0x6640028001089a 0xb3c16882fd04d6 0x4ee0758009057a) (w 0x17fa0ccc26b0ee5 0xc142b3827502fa 0x18e031856687b7 0x18c05d88470b51))) (q (q (w 0xa3c2b280930e6e 0x18e1828199050a 0xc140ccc73d0ac1 0x201a290c55d0ab6) (w 0x7c2292c17b01b2 0x4c20f8c46507da 0x104412880a50292 0x13940be81f10e6e)) (q (w 0x7c4290856483e3 0xbf409d806306a6 0xb3c168826b0012 0xa0c1744063857a) (w 0xba209dc289050a 0x7c601c88350062 0x4ec27284c9047e 0x5f42fa44658002)))) (q (q (q (w 0xdb41b7856704ea 0xaf41678275860a 0x24031834d0aca 0x148618e85fe80c7) (w 0x140a1edc0c507b5 0x132603284c909a6 0xaf4247811d05d1 0x19e42c3411d802a)) (q (w 0x159404980bb086a 0x44c08e40938ace 0x15ac03984310b0a 0x156c23c8607086a) (w 0xb34049817d0ace 0x24e2b282bd07b6 0x119427284c90239 0xf6e15e80150436))) (q (q (w 0xf6c16680c50bfd 0xd441ed44c982fa 0x1cc310450386a6 0xc140cc855c8ad7) (w 0x140c2ad82bd059a 0xd4415e84c90126 0x242b2809306a6 0xf6a049c06301d6)) (q (w 0xb320ccc3470696 0xd3415e819904ea 0x2403180930aca 0x30c10b406381d6) (w 0x66623384268127 0xe7213ac0bb08b9 0x13262de83df076e 0x140e13a85b10b6e)))))) (q (q (q (q (q (w 0x13c4281817d1009 0x1dcc281c289051e 0x16a604c86328b0b 0x5d40be881b0b95) (w 0x126c00b80110262 0x119427282610a6a 0x7f43df85a906a6 0x16a22c2c2190b0a)) (q (w 0x126a0ccc1970332 0xaf427f81990442 0x5c008812c8b87 0x1612310c7750936) (w 0xb44135830505fa 0x16162b282bd059e 0x5f442b880d0ef5 0x1a2600682588c67))) (q (q (w 0x43c174802f1069 0x130e261828d0136 0x4c2354c0eb0aa5 0x109c0ca85cb0d42) (w 0x1c424d815109fa 0x10c42b84713802a 0x11e4303871300e6 0x93415e867d047e)) (q (w 0x1c4e1e387d28ae3 0x13240be84150262 0x168a264c5b70b62 0x93426485710862) (w 0xaf4171824b0cfa 0x18ca125c2ff0432 0x13f413a84270362 0x1b1423941b180ca)))) (q (q (q (w 0x13c41d883eb0846 0x1a8409544c98222 0x109c0ca81b30b96 0x1c423c84c909fa) (w 0x5403281510936 0x10540a4812a8ae3 0x108c128817d0b76 0x13241d888350176)) (q (w 0xe8a05dc0150222 0x6cc1f285cb0c2e 0x6c42138343032a 0x15c42d080bb09fa) (w 0x8640048345058e 0x1dfc05b81510936 0x19424484c101d6 0x5415e82e90136))) (q (q (w 0xbdc17f824b0ace 0x86c3b940bb8012 0x156a05dc0090176 0x2ec1408503066a) (w 0x3ac03185850432 0x1dca05dc6a90012 0x6c617c817d0a42 0x9d43b9831d104d)) (q (w 0xbe418282890362 0x130c03c88428363 0x19417c83570a2a 0xaf416681b105d2) (w 0xa14129424b8b0a 0xb340d8824b04eb 0x3ac03182bd0176 0x43c24d40bb8012))))) (q (q (q (q (w 0x7f42d48833037a 0x544357880c8363 0x26c3bf86330922 0x54261852f0362) (w 0x1efc0fe85a9057a 0x215c0ba84948363 0x15ac1fd877b0a5e 0x65408781090c66)) (q (w 0x7f40dc81bd0f16 0x109c22584e88497 0x5d40d9853109ce 0x4c42b812d02da) (w 0x18cc062877f001a 0x6c4166824b0136 0xd4c0fe85a90f7e 0x1592125c585057a))) (q (q (w 0x3ac031824b0176 0x65421340bb8012 0x48c22880ba8497 0xd0e11e84f085ef) (w 0xec63ba86d900fd 0x36c130826506f5 0x112e00a877b0936 0xaf4225821b08c9)) (q (w 0x241a3834b01d6 0x132616582f70246 0xba40fb821b037d 0x132404c80670b52) (w 0xd342288063057a 0x48c00482f7068e 0x7460ca81d08993 0x113c10b81af084d)))) (q (q (q (w 0xec4281c1d10b96 0x1b7c27284a909fe 0xb3418a836f0622 0xd2c07582bd0992) (w 0x18c17b834d068e 0x1326091800908a2 0x119427f85030c41 0xdbc18886df09ca)) (q (w 0xaf426482cf05a2 0xd2c228806301d6 0x48c0048347069a 0x94441a44c985ee) (w 0x36c26082cd06f6 0x1b643bd8489062a 0xc44310826084a3 0x19d412882cf05a2))) (q (q (w 0xd1c26481110eea 0x114403182f70696 0x48c0758009057a 0x129426380fa84a3) (w 0x13260a480fa85ef 0xe2421381cf092d 0x1f6c26484c1098e 0x5403183db05fe)) (q (w 0x3ac09d844d000a 0x4ee15e81230012 0xba4213824d1099 0xaf408e806500ce) (w 0xbfc00a812301d6 0x48c075800907b6 0x169c407411d8276 0x54004813b023a))))))))) (q (q (q (q (q (q (q (q (w 0x7c208ec2bd0246 0x129426b84c70512 0x14000807f0942 0x64439987728277) (w 0x1dec17480670512 0x126419141cf8b4e 0x208c26684d309b2 0x73c001800d0026)) (q (w 0x5bc20a41cf8276 0x1e920b7c40f07fe 0x215c3c6846d02ee 0x109c3bd8195035e) (w 0x43c08485350332 0x12a41d884e509ce 0x110c18f831b0802 0xbe407582bd107e))) (q (q (w 0x92a0bbc1230012 0x19403f4199888e 0x5413084a90cfa 0x44c263877c835f) (w 0x1fc3bd84a5089a 0x44e09180eb057a 0x7c631081110b85 0x7c2125c3130bb9)) (q (w 0xaf441f84e508ca 0x241a9835101d6 0xf6a0f8c31b0246 0x241a3834b01d6) (w 0x93615e873b0246 0x112a191c7f50225 0x43e2d481bd021e 0x7741a3834b0f91)))) (q (q (q (w 0xe24132863a8713 0x7b43bf810f03f6 0xc4c39d8015049a 0x2415e834b068e) (w 0x1fa126c12301d6 0xbde002844d05ee 0x47408980650cf9 0xaf4166801503da)) (q (w 0xba414487728227 0x3ac15e87a1023b 0x48c00482f9049a 0x214425643898636) (w 0xa241748447813a 0x215c0b68175109e 0xc6c09d83890006 0x2415e811305f2))) (q (q (w 0x44e0f6812301d6 0x146427381d506ad 0x1dd4084813d09b6 0xa2417b877b00ce) (w 0x9340f5877f05d2 0xb3400a832303ba 0xaf408981ed01d6 0x4720eac1230012)) (q (w 0x93407582bd0efe 0x2417c81ed0226 0xbde0ea831b0246 0xc8e26d84e7084d) (w 0x6cc1c4c1dd08a6 0x213c14482e90367 0x1b640b681750222 0x75418d82f710ae))))) (q (q (q (q (w 0x44c0918009057a 0x4ec3d0867c8227 0x7b422187ed039e 0xaf40758351049a) (w 0x4ee09180090226 0x215c0b68175109d 0xaf41ed82cd0276 0x241a9835101d6)) (q (w 0x48c08984430fda 0x1efc0bb82cc8277 0x44c1a9813b0362 0x48c0758009057a) (w 0x4ee06f82168227 0x3ec095803d02ba 0x13f40b684cb097e 0x109c0f5884d0712))) (q (q (w 0x4a409d40fb88a6 0x13b41028257007a 0x43426f813d097a 0x123c03580fb0766) (w 0xa24142828f05d2 0x7ac0ee84650ee6 0x4a601e80de81f7 0x2417e80eb01f5)) (q (w 0xb3c18d86670496 0x3ee09182bd0226 0xba40b68175088d 0x5c00888530262) (w 0xc6c16884650006 0x3ac08982fd059e 0x4ee15e81230012 0x6440ee81eb0339)))) (q (q (q (w 0x132c26a850b084e 0x3ec1a98443107e 0xb4407584650276 0xc6c125800905fa) (w 0x48c15e8113059e 0x7ac0fd84de81f7 0x66406f85cb042e 0x178425d84ff007a)) (q (w 0x119433384c302a2 0x26414784f101d6 0x7c43b9828905d2 0xc6c12582fd05a2) (w 0x48c0048113059e 0x6ca06fc0fb057a 0x4c4096816d02ea 0x13c406f80170022))) (q (q (w 0x1dcc144828f05d2 0x92c17e82d103e2 0x3ec15e82cf0636 0x37e09180090226) (w 0x99403984650895 0xc541bd82cf059a 0xd2c07582bd01b6 0x37c05d8009068e)) (q (w 0x19c0df40fb8246 0x7dc174834d0576 0x3ec00a877f021e 0xd2c15e82cf059a) (w 0x3ac05d8009068e 0x86c09180df00c6 0x16d2087c2bd059a 0x44e2df81110862)))))) (q (q (q (q (q (w 0xec416884650c41 0xc4436f84a90226 0xd341a380fb021e 0x37c03180bb0696) (w 0x3ac00482bd04a2 0xac17440638246 0x188c03140bb825e 0x196c1c3882281bf)) (q (w 0x1fc000800d0026 0x18c15e87f681f7 0x44e032811c821f 0x172c144810b0175) (w 0x128425384d7091a 0x143a05dc07f0ef6 0x42e2b3856108f6 0x44a08ec21f00c5))) (q (q (w 0x133c07d411385f2 0x134425840fb8946 0x11343bd809d001a 0x3b40ee80ba813b) (w 0xba42ef809d0026 0x3ec2008289051e 0xaf408e82d10226 0x43c03186bb01d6)) (q (w 0x48c00480df05f2 0x4bc0948216813b 0x77425985cb02be 0x1b5c07687eb08da) (w 0x1394221810f023a 0xbe403186bb06a6 0x27441f84bf01be 0xaf43af81230012)))) (q (q (q (w 0x1d343b9409d80c6 0x3ec07683d681f7 0x16a41748289043e 0x27435d82bd0132) (w 0x2417c831300c6 0x115406f409d8246 0x7740f580ba81f7 0x47416880fb0d66)) (q (w 0x37c17c831f013a 0x48c0758009057a 0xb4204ec0630d76 0x196c41040bb8ad6) (w 0xe1c2a1868b0da2 0xfa207dc063057a 0x100c22f827d02aa 0xd34325410f819e))) (q (q (w 0x1aca089c1230012 0x7ca094c4690d6a 0x49c0fb83970296 0x4a403f82590b52) (w 0xb441d887790e6e 0x13ac2958535023a 0xc4436f84e50952 0x3ec06f831506da)) (q (w 0xd2c1a683470226 0x18c0758009057a 0x37a07dc123013a 0x44e04e80fb10ba) (w 0x206208ec09d0ac9 0x20542a782250d32 0x24a094c55b0716 0x1c842b0817d0122))))) (q (q (q (q (w 0x1394292854501ca 0xaf42ad8129063a 0x3ec04e8063068a 0xd4c06f82f9060a) (w 0x47408981230012 0x2609180eb0aa6 0x1542031c13d0a31 0x63c3a940918012)) (q (w 0x1dcc14286aa8127 0x9d204ec3c90fb6 0x24c3a840df8512 0x96c12e835681d7) (w 0x44e107840681f7 0x3aa08ec3a703a1 0x26c35c40eb857a 0x7ec2d482170922))) (q (q (w 0x7740f584de8253 0x1af43a741298252 0x7ec0d7811a825b 0x1fc00285a90eea) (w 0xd2c3d184a3099e 0x1606d8015068e 0x4ee2bd81e70b11 0x4f63f682130ba9)) (q (w 0x15942aa80050251 0xd1c1a587a309ca 0x1615e82cd002a 0x18442ee80710349) (w 0x36c3bf813c82ab 0x9941bd85650aaa 0x54004819b000a 0x18442ee82bd059a)))) (q (q (q (w 0x5540e08090800b 0x1dfa002c611000a 0x55614482e903da 0xd424681fb0379) (w 0x5de03f877b0942 0xe341d484e109f9 0x16a43ba842703f6 0x1dfc174817700ce)) (q (w 0xbfc3ed81eb03da 0x144409440678ee6 0x1dfc1ab813d0a2e 0x97412d801503da) (w 0x552094c2bd059a 0x177415e82cd002a 0x66c002855500ce 0x177415e82cd002a))) (q (q (w 0xaf4166821b03ba 0x5de1dc83a0827b 0x4ec09ec13d0ac9 0x19c15e81548323) (w 0x54002819103ce 0x77415e82cf059a 0x4ec0f3812880cf 0x4f4167800500ce)) (q (w 0x45427f4067857a 0x78c22784db084e 0x1a5c1c5814f03b2 0xaf43b98289051e) (w 0x63c07d81510922 0xea408d40fb8a3e 0x7640f184de8253 0xe2c27f86ff0277))))))) (q (q (q (q (q (q (w 0x3ec17f84270d2e 0x3ac049818f02a2 0x19c2c4857d00ea 0xb3c1668015000a) (w 0x18ba002c2bd027a 0x177403880910e86 0x163088005057a 0x1574033c0fd0351)) (q (w 0xb3c03880910c46 0x3ac41840fb857a 0xb341a583470aa6 0x4f615e82cf0aaa) (w 0x53e2a7807b0aa5 0xb1c19c84791079 0x53c1a2843d05c2 0xb3c2b3813d0ab6))) (q (q (w 0x1600282bd01f6 0x117c024804b07d1 0x10d400240fb819e 0x4740db40058ace) (w 0x103c0ca81f707fe 0x5cc0bc83c709c2 0x155424985f508be 0xc4c18282bd0aca)) (q (w 0x14d436f836f06da 0xc4417c834b09ca 0x1dca08ec435000a 0xb2c18d82f901be) (w 0x3f41d140df800a 0x274207855d078e 0x8642ad80e30216 0xa3c2a780df05a2)))) (q (q (q (w 0xb841638773050a 0xc141a2843d057a 0x1418d809105f2 0xc7c2b2409d8aca) (w 0x103a04ec005013a 0x11e42b08459078e 0xa14147855b0806 0xc14421831d0ee6)) (q (w 0x47404e800505f2 0x37e07e8176813b 0x137204ec09d0aa5 0x5c24885a903a6) (w 0x63c07581a105a2 0x3ae25c82bd0126 0x17fa085c11d0ab5 0x1d44168411d8302))) (q (q (w 0x1dcc1ab826b0a3e 0x3ac286413d85f2 0xbe409e825f0a26 0x272075c2bd0126) (w 0x4a4213413d83ce 0x1409e80ea8253 0x274325810b06d6 0x109c1c780f881d7)) (q (w 0x126c24485050982 0x77c05e81ef09ba 0xc7c2f882d1002e 0x24c0c780eb00f6) (w 0x2415e809d0c96 0x1e7a002c00505f2 0x81c09f401781fa 0xe1c3a7409d8416))))) (q (q (q (q (w 0x160028566817b 0xe4a075c1e105c9 0x8f42af410b81d2 0x1415e82e50862) (w 0x8e415d80ba800b 0x18da05dc30f057a 0x4f61ff877903f6 0x85a002c0050acd)) (q (w 0x4a20aac1fb02e6 0x6e40dd84670406 0x15ac24d869a8253 0x17fa039c07900e6) (w 0xfec16680bb02f2 0x125429b883f044e 0x133426a84d9051a 0x57c0ca80350236))) (q (q (w 0x1e2c0dc81bd0756 0x95203cc2bd05d2 0x2ee11082d1001a 0x20520bbc2210f4d) (w 0xb34129807304ce 0xb44150868880e7 0xa3429b822707f6 0x46c26684d509b2)) (q (w 0x112414583ab02be 0x17b404c84710ca2 0xb94019800903fa 0x60600285c7057a) (w 0x2f20c8c17705a1 0x2f62ae855f0da6 0x66604885070aa9 0xd441a6800900f1)))) (q (q (q (w 0x140fe85a906a6 0x19c36b855c80f3 0xaf400a8013059a 0x16a441f849b0122) (w 0x66403c809b03fa 0xd4415e8191000a 0x140fe85a906a6 0x4e0cc80790136)) (q (w 0x1ca00ac26704a5 0xd441a682bd02ee 0xb8c0fe85a906a6 0x1e400980050136) (w 0x1e404d81910332 0xaf40cc81fd0b52 0x4e002835306a2 0x155415e867d003d))) (q (q (w 0x10e400b80bc80cf 0x242aa806705c6 0xd4c1a884e509a6 0xb442ee826b000a) (w 0x5da033c2bd00e2 0x7f403c85a90136 0x4c03882d100ce 0xd4c1a88091057a)) (q (w 0xfcc2364013800a 0xba4015825480cf 0x7c2aa4073847e 0xaf4172823d00f3) (w 0x154c00981810026 0x120408e85608027 0xe0c2b28259007e 0x38c18d8267093e)))))) (q (q (q (q (q (w 0x53c2ad8007051a 0xb4403a807b00fa 0x66c00482bd00e6 0xd441a683450026) (w 0xb841798305000a 0x143a039c2c7087a 0xb1c0a7855b01c6 0x1cc16640918336)) (q (w 0x12040484073857a 0xabc1c240918ac2 0x4a08ec481017b 0xd44135881503ca) (w 0x666002834d06a6 0x10420cec1e70025 0x66403941af87e6 0xac3b54199833a))) (q (q (w 0xaec17982e90702 0x10f415e82e1058e 0x103c1f6801e8363 0x1a0d9c26504da) (w 0x1d403983510362 0x66c0a7833901c6 0x17742ad819d0aca 0xd14002834d0332)) (q (w 0xce404881b30026 0x156c2b285dd029e 0x10f4170819d0332 0xd341a280130336) (w 0x1e2aa8073000a 0xaf42e380eb05a1 0xc8a039c0070026 0x112424781e30326)))) (q (q (q (w 0xaf406580cd03fe 0x884366803304d6 0x140f2823d043e 0x1c2e382bd05ca) (w 0x3e40d040918026 0x123c26581e30326 0x4c00480910dbe 0x8842e380330596)) (q (w 0xb94002879d043e 0x1cc0ce8007057a 0x1c07585c680e7 0x4c03982bd059e) (w 0x6840a380f8800f 0x109c3cd84fc80e7 0x6e426a84670e96 0xaf4171823d0252))) (q (q (w 0x982048c353031e 0x26424d8177002a 0x2404882e90176 0x4c00382bd0126) (w 0x604002835306a2 0xd4c0bb4009800e 0x24c166800506a2 0xaf400482cf00ea)) (q (w 0x1c0c08013000e 0x159a003c563000b 0x11d422e4009841a 0x24606e87608027) (w 0x205a049c35f0239 0x2ee2ae81ab00e2 0x157a065c4290acd 0x2ec21580e90526))))) (q (q (q (q (w 0x1d7205dc55d000e 0x69c1d0839f004a 0x2ec1e080fd004b 0x171205dc007058e) (w 0xf3c3d740cd83fe 0x2ee05d855281d7 0x158a026c2b10099 0x154c00280bb038a)) (q (w 0x4a60b981ae8177 0xed20a7c1e70175 0x8f4353418187d6 0x53e0a785648333) (w 0x67618d830d0965 0x3220d3c34d0b81 0x8dc0c040c9816a 0x53c23f855a8303))) (q (q (w 0x10ac2af41ab800e 0x1c15e81a7035f 0x53c23a85670356 0x181c2a741a7800e) (w 0x53c0d3807b0ab6 0x1a03dc0bb069a 0xa84129414f8f26 0x6ae2e081ae834f)) (q (w 0x1ee03d8007057a 0x1cbc04d80990321 0x2ec15e835306a2 0x1f442ae407b80f6) (w 0x64610a84148177 0x1c15e807b0355 0xca422e407b829e 0x1c03d80ca829f)))) (q (q (q (w 0x6ae3dd811a80f7 0x1eaa077c0ef0ba1 0xc1436e41b183fa 0x4fa0d9c21f0c5a) (w 0x61c33441bf8412 0x4fe0eb813e830f 0x7162aa81b10abd 0x7120c0c1070301)) (q (w 0x154c21780cb0856 0x73e23e8678838b 0x15420e8c09d01a9 0x4fa0e2c563038a) (w 0x27622f83e7013a 0x177209fc1090c71 0x2ea0e9c45d060a 0x5cc09d40bb857a))) (q (q (w 0x75e01c812e83ab 0x9a0efc2ef0f71 0x1c741194027877a 0xb5c13b84410732) (w 0x11fc198845905e2 0x159c23a81d283c3 0xb1c01380ba83a7 0x2ee30d81ae804f)) (q (w 0x15842af81110d1d 0x15443c980270856 0x1e003807b03a6 0x153a013c14b0821) (w 0x70c0d241d381b6 0x15520f7c0710387 0x7bc2a885670176 0x158c00381c50ab6)))))))) (q (q (q (q (q (q (q (w 0x7be06d870c8177 0x2ee2b184290175 0x1c423f81b30ab9 0x5f440641b3857a) (w 0x6cc00341f18ac2 0x15520d9c1c50176 0xe120e1c0710386 0x1341c241f38562)) (q (w 0x98c071835f019e 0x1184080810307ca 0x11fc19c832f0352 0x153c0e781f0809b) (w 0x1342b3855103fa 0x2ec00380710386 0x158c21481b3038a 0x1360b28472800f))) (q (q (w 0x1a05dc7f10ba5 0x604238400780f6 0x1ee1a686190ca2 0x1ea003c005000d) (w 0x1f5c329410183fa 0x4e00985668207 0x596195833b04c5 0x16f2042c0850bd5)) (q (w 0x1d8c2a74181886a 0x10e42aa41b383ca 0x1fac0ea82168387 0x19e0ff8066838b) (w 0x117206ac05501a9 0xa8420741cf8662 0x3fe07f865483ab 0x7c619883390ad9)))) (q (q (q (w 0x80e0ed81e909bd 0xf2c10e82a104e1 0xb0c2248300840f 0x752106c3510413) (w 0x7563c482610796 0x8220c9c19300d9 0x13943c68327015a 0x4ec15084b70a12)) (q (w 0x117c1e38129082a 0x11440f181d9042a 0x4e409d40ad800e 0x85431a41c5838a) (w 0x158409487e68413 0x11743c08481078e 0x18e404d809901de 0xe9442085670e5e))) (q (q (w 0x153c19f81e303b2 0x3be003855703ca 0x121c2e683bb0201 0x89623181fd069a) (w 0xd2c27085370279 0x82420a870d02e6 0x78c0ec82a7081e 0x11dc2b0845f078e)) (q (w 0x11741d282250ace 0x7942a7833f0ab6 0x18aa09ec0070aae 0xf7c2b08227854e) (w 0x4f42a885470aba 0x3bc2ad845f078e 0x17c40f2854f067e 0x154c0e180070aae))))) (q (q (q (q (w 0xd342e6807a81df 0x6ec01a82ea80f7 0x6cc2ab40358136 0x18e209ec553000e) (w 0x3ba0ddc72f0e0e 0x6cc2a940ef8856 0xcfc07d423988ea 0x8fe19885e681f7)) (q (w 0x2fe07780bf0a9d 0x155439780990159 0x155c2ad83310872 0x159c2b08105000e) (w 0x2b605f80b70aa6 0x5cc26d84cf0375 0x85c0ec81e302fa 0xe9421c855503fa))) (q (q (w 0x2b42b085530ace 0x2fe240813c815b 0x122425081e50101 0x156c05f80ac827b) (w 0x12242508080815b 0x104c1e987de8103 0x140405982a1082a 0x2fe16287b48167)) (q (w 0x155c03885eb0a9d 0x5cc03b813c82e7 0xdac00382e105ea 0x63c1a68035017e) (w 0x3bc05684390aaa 0xb9a03bc5530ace 0x20604085a7058a 0x155a03bc42b00ed)))) (q (q (q (w 0x2b603b8007047e 0x1c2ab80710bd5 0x3bc05682e105ea 0x1da056c5530c3a) (w 0x1c2ab80ad0472 0x3be270854c815b 0x1f3a09ec2330e81 0x4443464173860a)) (q (w 0x8c416a839c8377 0xda4089423187be 0x8ce16185c08227 0x216a11cc7710abd) (w 0x1c7409e423f8662 0x187c098413d8662 0x178a126c54b0497 0x4440ac42518662))) (q (q (w 0x101408981be82b3 0x116c22e83e302ca 0x17040da85cc8227 0xdda0dfc6710cee) (w 0xdea12ac0db0522 0x97e14f825d8632 0x7ec133c16d042d 0x139441c42718406)) (q (w 0x9542b442758d3a 0x153a13bc2e10aea 0x1e3c1bc829904ea 0x1b340e9834d0ec6) (w 0x1d8c13b8567069a 0xec3eb42778226 0xfec297828d092a 0x11c4328879d02be)))))) (q (q (q (q (q (w 0x7f405f809b0b9a 0x26e36681bb0bae 0x156a149c03d0e7d 0x2342a7427784ee) (w 0x215c04042af8aa6 0x99e0ff82668103 0x16ca113c3c7044d 0x6042c381bb0862)) (q (w 0x6062a885ad0b7a 0x58c20883c708b5 0xd1c151817d0966 0x58c20842b18696) (w 0xaf605284b30577 0xac60e681e90561 0x15cc22d853d08e5 0xc1419f837b0562))) (q (q (w 0x7d4386834508ba 0x15440c0817d042e 0x15414b805c8303 0xa540b2862b07d2) (w 0x116c22e83c704f6 0x35c06d80dd0ac2 0x1762a884510302 0x5cc0c0c22708c1)) (q (w 0x154402e856102e7 0x10742e0405d84ee 0x9dc2b042278cd6 0x6340b4804c84f7) (w 0xcfc38f8568809b 0xdda0b4c45d060a 0xf1c18284110eb2 0x7d42b3845b08ba)))) (q (q (q (w 0x6a0c6c17d042e 0xf9c026862b052e 0x15422d8369078e 0xcec0b282950ae6) (w 0x3740c08451067e 0x5a40c680d701b6 0x6e13d805d04ee 0x9ec00d81730aa1)) (q (w 0x8343ee401b8ab6 0x1360f481db0172 0x43a02ec2a304b9 0xc92087c33f011a) (w 0x2fc40841658f22 0x5a42ec803482d3 0xdd201ac0bf0936 0x177a05fc2a30632))) (q (q (w 0x1d941bc41698486 0x1e3c0b9c6cd04ea 0xb4040418d81b6 0x3c430086250262) (w 0x17041278102805b 0x106c1c386528103 0x1b24135839101da 0xcdc09d40ed84de)) (q (w 0xf2c315410386ca 0x6360c685668487 0x634127c34d0acd 0x15441b5801b08ee) (w 0x97616282e8831b 0x158406d817d0cc5 0x154a0c6c551031a 0x26c01680238046))))) (q (q (q (q (w 0x1b3419f80d70b96 0x159c2a7852906ee 0x114426b816509ca 0x10240c68551000e) (w 0xb61b5801b08ee 0xbec2b3821308dd 0x159a04dc37906ea 0x26c16182e50102)) (q (w 0x10241b5801b08ee 0xb41bb82fb0aa2 0x159c109853e8103 0x6c23b802d0102) (w 0xa641bc402d86d6 0x149a04dc02d0103 0x5a213ac33f011a 0x9d403b855f07ea))) (q (q (w 0x26c06b85670a9e 0x6c23b818d005a 0x99428d402d86d6 0x9d41ba855304d2) (w 0x35c2b3854f01da 0x1544016825b0f1e 0x6c23b8409031a 0x6c23b824f06d6)) (q (w 0x1de2b0802d86d6 0x154c2af81591089 0x35c2a7810f015a 0x15440c680770e1a) (w 0x6c21e802d090e 0xa8c121407786d6 0x594322409b8ac2 0x634016834b0ac2)))) (q (q (q (w 0x11440038077068e 0x40c087855281db 0x3b406b83710a9e 0x15440c6856109ca) (w 0x6c21e802d090e 0x1dc1a3834b06d6 0xb62a8802d0136 0x1de06d834d02e5)) (q (w 0x1732016c02d0ab9 0x8aa04dc41d0c4e 0xa9c32382530076 0xffc09c80a481db) (w 0x14bc076823d02de 0x1e1426b84d909e6 0x86438940ed854e 0xf433f84150262))) (q (q (w 0x4b4175410382fe 0x43e2e0823d0842 0x4b61a3830b06ed 0x76c27080a50575) (w 0x150414e821703d2 0x5663c7837902fa 0x11dc2a880770acd 0xdac00d878f0ac2)) (q (w 0xd3423b856680ef 0x6c03b81698ac2 0x5642a8407786d6 0x15420acc12d08a2) (w 0x118c0ac834b01da 0x1dc204805d090e 0x10f40038451025a 0xb41c5836b0036))))))) (q (q (q (q (q (w 0xedc09083b480ef 0x114414c816481db 0x4863c78379000e 0xfac2aa80ed0015) (w 0x17b404286590abe 0x159c2a785c10f12 0x10f417082f50586 0x8dc17d830506d6)) (q (w 0xddc09082c305ca 0xdac00d856108ee 0x1de3868077005a 0x4ac20881110ef1) (w 0x52c2778535040a 0x15042728139028e 0x17d415181cd057a 0x15440b4817d042e))) (q (q (w 0x1dc1a6834b068e 0xe2c1b5801b08a2 0xc141044077805a 0x153a042c2a706ea) (w 0x3b61ef80db0e4a 0xb407680850ac1 0x8242b0402d80ee 0x153c2b3833f08ee)) (q (w 0x36c016834d06e2 0x6e1b5801b00ee 0x108416186130edd 0xb633885c1022a) (w 0x106c1e6874d08dd 0x14e40078395072e 0xc2c13080350446 0xd605f81050f9e)))) (q (q (q (w 0x1402016c2990059 0x107416184cf08d6 0x80a03bc5c1021e 0x1ff2042c4e502aa) (w 0x57c38140998132 0x2fe3b8868d09b2 0x95c12980110455 0x3b427a87a281db)) (q (w 0xdec129826b021f 0x124404c825c8243 0x94c111821d0f46 0xab209cc23d0ffe) (w 0xfc24f828d058a 0x1ffc12982570022 0x1740424011847a 0x17617a86a4807f))) (q (q (w 0x1e3c1bc870d0059 0x2b42af8463010b 0x4e409041478336 0xa9c2494121847a) (w 0xcfc2af80070242 0x66c05681e50a9e 0xa9c0164121828e 0x6c0918011053e)) (q (w 0x4842af80dd08c6 0x42016c19b015a 0x3742af802d06e2 0x48c0cd80ad0242) (w 0x10c42af402d8036 0x21623180850243 0x44a096c12d007d 0x1742a7411388ee))))) (q (q (q (q (w 0x44c2b0812d00bb 0xb842a980850696 0x216016836b087a 0x21406d805d0aa5) (w 0xdac21e82e1005a 0x153c01a8560805b 0xee43b183bb0aba 0xeac2af82250202)) (q (w 0x19442e6847105ca 0x10f42b3834d03fa 0xb6016801b06d6 0xc14201870d0ac1) (w 0x1dc2b3403586ee 0x2b42af878f006a 0xb400d81230336 0x1760168844806b))) (q (q (w 0x48c03b831906ed 0x6c0e081670a9e 0x1742b3802d0aaa 0x155400f80350aa6) (w 0x1742b3401f805a 0x173200fc01f069a 0x1742b385c10426 0xd600f80ad0abe)) (q (w 0x159a02ec1c102cd 0x17401a834d086a 0x155400f80db0a9e 0x157a00dc02d0036) (w 0x12040e7401f815a 0x157c0dd855c805b 0x1c6a01ac5510aaa 0x1de1ef805d8902)))) (q (q (w 0x80a00dc01b0ab5 0xb400d408582a2 0x4060e7801a805b 0x1e24134814b0149) (w 0xfb408286850e6e 0x44e0cc855c814b 0x4b600d86b10201 0x44e01685610226)) (q (w 0x1a14209826909b1 0x1e5408c8179099a 0x174c0fc81ff03fa 0xecc3c4841b0062) (w 0x4141f6876f0cca 0x4e611e85770af2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(3,16979255381),(4,12819292286),(8,3800421136335905292304),(9,139104932823166),(10,51132458647620),(11,125906363785385),(13,1139533865322225751),(14,15053115172981817532478),(15,139100301344855),(16,125355601207437),(17,8412706206638304108596),(18,8560320691076481851556),(19,62129789337645),(22,1139543211171061847),(26,1035953270835970135),(31,34155733477830424946540573),(38,2576145821921144589223178453393437),(39,572019282331623504),(44,53198639728292136364343429),(45,594274089198451683344251977864),(46,1139543212715417813),(49,192968183365676),(51,69827176570927),(55,118209647976595),(57,88255274419400942389723140),(59,1139543212245655765),(60,835638),(61,70126220505421030774784055),(64,53332622827552),(66,207181526985654276),(72,6510313489),(73,9335137992517053178016),(74,68725181653069),(76,1787976884513071108),(77,110621398472192531379150926),(78,9335083946570262364317),(81,117110270566547),(82,314474250848322729730191523881),(86,139103724535895),(89,119688342123799251673104425),(93,4685981961960171225126),(94,77380144799411771899764896),(95,311994743623349231121865490508),(100,8117553768722064375948),(101,2039934),(102,69827377741871),(106,8191286718314249896081),(111,1040457421158785193),(117,37783101318059662709833774),(118,11953940565911384195142),(119,33854018585804027250196524),(122,454892702778163205),(125,626470203840253949153092206737),(127,1044961021926908037),(128,1153060607122939991),(129,1031386442443857937),(130,69826572378191),(133,90716957876322),(135,247617327813474943094565208134),(137,9335079439118182965335),(142,76473450434700800018735264),(143,7010591510958125006983),(144,2089062),(148,69826572550191),(150,1139527812169801815),(153,99517681967252),(154,99517144924297),(156,9372026945720910798888),(157,27112415278),(158,9335079445721628975308),(159,571987392802971689),(162,62129789599789),(166,8117490718327281189009),(167,140754468741339),(168,222652312633348),(169,1080994217999302821),(170,62126098341920),(179,117110337872029),(187,3320796782121629925382),(192,9445872497398878314537),(195,8892267488468502978696),(196,1148550408010178705),(200,62129655382049),(201,3025504733163744821267),(204,572019281996062807),(206,37782363340203724858834988),(211,62127574925380),(213,30829748429673169972142086),(215,2039910),(216,572013781216305193),(217,140754468642869),(221,463926292795285545),(223,572013783833829431),(225,1892406),(226,1819524076029780000),(231,140754468741333),(232,8191178622027588354190),(233,10469777441),(234,123315119582654135857242190),(235,26391030841351),(239,1139534415213011077),(240,1139547610023633080),(247,62128917299229),(248,1139534415614607388),(249,77379554490089513927573649),(257,27112357917),(259,508962289404715020),(262,572007736318550042),(275,572019281996005463),(280,76473745654669071571689685),(281,56631157809239),(284,126451219996759),(287,139103322153086),(290,139104395993245),(292,1085494518219399313),(293,79168058761252),(294,131951059345444),(296,9445872508951536083157),(298,1153060599338090525),(303,53331481591837),(304,224306412503116),(307,69822142816288),(312,1819484488779169821),(316,69827176046639),(321,43985162919943),(326,216055242866692),(328,17181941853),(329,2751758353),(338,563003284902903825),(343,117107988004892),(346,77380144799411770892746909),(365,1026939476591673476),(374,972895727079120967),(382,52232909922324),(385,140202498285725),(410,139103322218702),(411,62127776063527),(416,139103053660317),(417,495452589698506793),(433,139102919516317),(471,56631426015279),(494,13429788191944442880044),(513,140204713058524),(517,4686036006805369921598),(546,140204713058533),(581,436900846605959197),(582,213858904293420),(584,218254266122244),(586,216057927548972),(588,3318039),(589,224851335888900),(590,486444291267928132),(596,3350805),(597,3186967),(599,3252503),(601,3320765255823988736044),(602,3350807),(603,3318043),(604,3350811),(610,3252517),(620,216060075294796),(621,217707194990636),(623,222105241501740),(624,224854020571180),(626,222657145061452),(628,4575053767648745979932),(636,3252551),(637,3318087),(643,100617462030484),(648,3318111),(654,68727060865041),(657,62126567981073),(665,3136320334185749331972),(669,828761844017234005),(671,69825498669118),(672,1837530776884428881),(722,77380586962747861326274601),(724,47832917008403),(738,69827377741886),(740,67626139820100),(741,222105241526313),(742,69825297276990),(743,463909248217432086),(745,572024230469492798),(749,34088551882774),(754,192970331111500),(755,140204712927452),(756,55531042136100),(759,12349374516),(760,30240126828564),(761,16980344941),(763,121510330744989),(764,1153060609002676381),(765,125352715100269),(766,138544975421525),(769,463926292661051433),(770,46733808001044),(772,1278077),(773,136901613240372),(774,69822679760934),(775,2064437),(778,33854018585810625662386222),(779,90712930852902),(781,4685936918815998140457),(782,1278005),(784,123615875099843272185790470),(787,906210496653181138927253831743),(788,563012082606932016),(789,62129655382057),(790,55531511914578),(792,7674638247921714266145),(795,34088551882790),(796,69822679785510),(798,69827377856604),(799,69822679752751),(800,136901614182452),(801,8855464076159572877366),(804,55531511914516),(805,1032246),(806,563017029805252677),(807,69825297104947),(811,72845455256526777146785932),(814,990912325283455124),(815,69827377741879),(816,572025878663061559),(818,495452589698629654),(820,7674638264415596716168),(822,8117346603139205333137),(823,38387490413869084560539692),(824,56631157776422),(825,4685981961960171290686),(829,8855473099851636269140),(832,60480052453414),(833,60480052568102),(834,572019282331623472),(835,62129655119889),(840,1139534415280119956),(841,69827377872958),(842,138550680191030),(846,572010485097168925),(847,572010485097603104),(849,463924642386993193),(850,1139529467276206237),(854,69825296998447),(859,572013782222954537),(861,68726255427661),(863,463926291117498400),(864,59380540940324),(865,463924644199129120),(867,59380540940356),(868,55531578957860),(869,37480832969669508069965873),(870,8523595835),(871,59380406452275),(874,572024229395554336),(877,990909029164687517),(879,1837521980522930254),(880,572024229395554366),(881,69826370846779),(882,8892262985418631422092),(883,69822209974304),(884,4648863265240792809516),(885,38386863166017186210103340),(886,68726255476821),(887,56631627382820),(888,1026939476591943827),(889,454914145604108324),(890,1824027674583752780),(891,1783495277937418316),(892,69827377872990),(893,53331616104480),(894,68726255534157),(895,56628540227631),(896,56631426162767),(898,53332622442513),(899,727939573918184966781059522583),(900,15905726481),(901,130298906689604),(902,62128917299232),(903,572019281996005438),(904,62870636653085369849487496),(906,1247550429136035916),(907,37480832969667857997201445),(908,1013430876867567764),(912,76473450434700800018350225),(913,1153061708313141438),(914,139104060350621),(915,34087612186641),(916,69827176546359),(917,1139543212447015076),(918,69822679760918),(919,69822679785494),(920,1139543212782297220),(922,7584202769),(923,62129789599785),(924,72845344589573134576918664),(926,1139543212245655772),(930,140199410892957),(934,38386715538020300621275180),(938,136351858475049),(939,59928753053766),(941,572019281996030000),(945,140754468642973),(948,1139543212245655709),(951,60480052543575),(952,60480052568151),(955,563017029335531597),(957,1918587496001439842308),(961,1139534415213011140),(963,10256777048639016419346),(964,69826371084375),(965,572017629976780822),(966,38386900045993434027507756),(969,2039862),(970,17531416839961858464342022),(972,572024230469533775),(976,1918587497101152796676),(980,178674532204588),(982,572025879736934462),(984,28715419661567709145317420),(985,56630687957060),(990,4685981961960171429950),(991,572013783363805225),(992,10773132750418941878293),(993,6778798125),(994,27447959598),(995,572013783833829438),(997,68726725238869),(1000,55531042127892),(1002,69825901322327),(1004,8523726907),(1005,68726725271643),(1008,3320765255823988760622),(1009,572025879736934494),(1010,436895898468458528),(1011,30829748429675369062522886),(1012,563017031214809165),(1013,222109872152620),(1016,67627347927078),(1020,463922444504588329),(1021,240189082819664412155060797484),(1024,25994192765705135744663556),(1025,53330475032593),(1026,62128782958640),(1033,572025878461669447),(1051,62129655382033),(1067,26391030702085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752941,get4 s2752941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x159c2b0817d0149 0xe2c23c84510272 0x6c01681010226 0xb8c1d640a58abe) (w 0xfb411c41138836 0xb4096855d0ac2 0x174c089870e8273 0x44e1f681fd0e5e)) (q (w 0x5e426c83d30d09 0xc408c8795099a 0x8f408286650766 0x7fc0fc83ed0f12) (w 0x44c3b7841b0ba6 0x6c03b856107da 0x4b409c80a50246 0x7f41f687bc8227))) (q (q (w 0x155208cc561047e 0x1dc2a98119002e 0x4e405281130036 0x44e05680a58abe) (w 0x46630687070371 0x4e622f81530351 0x934098803700b5 0xdfc0d480e90042)) (q (w 0x15840be845d06fa 0x6c08983310aa2 0x3cc00c4021805a 0x124408486210076) (w 0x81c05984b304c2 0x30c05c80c1041a 0x16a410b81e903b6 0xa40e1817d03fa)))) (q (q (q (w 0x1584005854f020a 0x8fc00cc5510aba 0x1c4043808f011a 0x44c052802d0042) (w 0x6c34880218036 0x23c0468018806f 0x29411f803700e2 0x44c01086f10036)) (q (w 0x9f40304019805a 0x4e422f813504e6 0xde0fe81188043 0xdc211810b0351) (w 0x138426681d5081a 0x3ec2a781db092a 0x148c0a1854501ca 0x2941d28155042e))) (q (q (w 0x1584082855d0246 0x6409681fd005a 0x8202dc01b0226 0x30c02640218266) (w 0x1512026c129082a 0xcc4010845f0e12 0x44c00c802d0ac2 0x8602d80d70036)) (q (w 0x88c01b840d0d9d 0x13840a884cd03aa 0x76c0a18203092a 0x7f42d48155042e) (w 0x17cc026405b820a 0xdf415b813c809b 0x144026816b0c62 0x16c06c85450082))))) (q (q (q (q (w 0x2c2a781050052 0x23c046855d0ac2 0x2941d28021010e 0x48c089801b0662) (w 0x404096802d0032 0x6a200cc0a50386 0x212010c45f0736 0x4ac09881090076)) (q (w 0x6b40e481a4805b 0x29201dc113087a 0x68a01dc03b0386 0xa40be802d01d2) (w 0x1544005854f0ac2 0x1cf411f81fd0b52 0xcc421e81ad0392 0x23404780870032))) (q (q (w 0x70c00d81130076 0xcc4010402d814a 0xb408980df0036 0x1e32010c0a50032) (w 0x193c0de82e3034e 0x125426680370236 0x7f409481e903b6 0x48c2b085670a9e)) (q (w 0x37c10c83a50052 0x23400580170aaa 0x1dc2188021010e 0x3f41cf83c701fe) (w 0x6c01681130772 0x89a00bc0a50032 0x5c2b14019869a 0x60c24684e28037)))) (q (q (q (w 0xa600c85608043 0xd2016c61b0f25 0x95201ac01b085e 0xd340f74037869a) (w 0x1360cd80ac8077 0x1d8c23e80370a9d 0x32c00d855b08fa 0x32c00d40378036)) (q (w 0x158401d854e80b7 0xdc3b1805b0077 0x10fc352405b8ab6 0xec2b3406182ce) (w 0x11d401a80ad00c2 0x6c02d80370ab6 0xde23f81ce806b 0x4aa01ac01b006a))) (q (q (w 0x454341400f801e 0x16e00b85568077 0x11c2030c21f0d8d 0xc0a038c34f07e2) (w 0x7743c64077865a 0xc24130408583d6 0x23e0468718810f 0x19c2052c2ab0205)) (q (w 0xecc1f58473068a 0x561358014815b 0x94a059c5e506a9 0x200205cc7010476) (w 0x3060c7807500fa 0x23a061c2010dc5 0x5e4013408f8666 0x31e02480c6804f)))))) (q (q (q (q (q (w 0x37e16187db05c9 0x3ee40283f10df1 0x3fe1c383af0d7d 0xdea080c32d05b1) (w 0x1c8a04ac313012a 0x504360410387d6 0x19ca085c3cd0d0a 0x189c237411387da)) (q (w 0x96401782468233 0xa641ba411b84a6 0xcb40644129869e 0x4b60a182168193) (w 0x200a098c22f05b9 0x1c2ac413383fa 0x107c30641358aae 0xf6411182528273))) (q (q (w 0x4162728105050e 0x5431e82690ead 0xa1c1418490802b 0xb0c16284b3020a) (w 0x14b437c82eb05ca 0x137c27084db0f1a 0x4f623b81ce820b 0x1f920a0c21f0de5)) (q (w 0x7740ce4143853e 0x36606c8726828f 0x52e00380170b1d 0x1be20a8c2891025) (w 0x173a0a9c287050a 0xb040bb41558222 0x56616982cf057e 0x1b6a0b2c28b04ad)))) (q (q (q (w 0x9bc2994169867e 0x5ae10f82d30fa2 0x12d43c3416f80c2 0xafc16082610e9a) (w 0xd340664173884a 0xf5418d8456819b 0x60e11682de82f3 0x1f2a0c6c4230d45)) (q (w 0x676296826107b2 0x1c12024c0490cad 0x9a422b41a381ba 0x6720d2c31706ea) (w 0x172423641a789c2 0xa841e781908383 0x2f61ae80bc8323 0x11b20e1c26b0c99))) (q (q (w 0x4e60fe81110272 0x72600b80050b19 0x9fa0eac32d0cb9 0x16420f7c2b907c2) (w 0x165a100c017000e 0x166a102c59f000a 0x7242cc414b8296 0x81e37a81c48393)) (q (w 0x15ba104c1eb09c1 0x60a106c56d000e 0x15620c1c2630bee 0xc4060421d886e) (w 0x1cbc31c81a10183 0x6da111c18f03fa 0x3060c781b90182 0x14e029820f01a5))))) (q (q (q (q (w 0x2c402980c70e89 0x112405940538106 0x2c614780b28107 0xfc407540b38e52) (w 0x34e3f3860c818f 0x3b61e483cf01d9 0xdd206ac36901a9 0x98a0a9c153069e)) (q (w 0x11c16e822d0192 0x1e2a064c0e10bee 0x23c2a9420f83fa 0x2360468552811f) (w 0x8961f982790825 0x154a0d4c1a90aa5 0x3f42a940898112 0x72e0cd81ca81fb))) (q (q (w 0x154a0e3c19b038d 0x59c2a9406f80de 0x89e283855282cf 0x7a012c0250aa5) (w 0x5a42a9401f8336 0x66e29d855282d3 0x3d2029c0530aa5 0x163a07ac2290c0a)) (q (w 0x1712115c5930856 0x2c6221846d0162 0x1f8202cc05500b1 0x10443ed81cd04f2) (w 0x1fa437c86930f32 0x1c2cd422d8886 0x19b43a2422b8456 0x8260ee8208845f)))) (q (q (q (w 0x1e3211bc0e30569 0x6da11cc5c503d6 0x1cc43c1418d831a 0x159202ec05d03be) (w 0x4440c641df800e 0xb4c1368172831b 0x5f43ad423f859e 0x91e06d856e8487)) (q (w 0x58e0af81630c6d 0x6f40198197013d 0x12bc088818d0c1a 0xce0fe84db01de) (w 0x1b920cbc02f0935 0xdda126c189008e 0x532127c3490612 0x224067414d867a))) (q (q (w 0xa140ce4047808e 0x89419b87f08113 0x55c3f840cf87da 0xfdc349415784f2) (w 0x9563f584df033b 0x96e31b80310bb5 0x3d2101c63f0405 0x1c2c22f407d80fa)) (q (w 0xd7c0f940f58836 0x19040f0813483e7 0x4d400d855884bb 0x5c09a425d84ba) (w 0x4d401b856284d3 0x17e40a7826284db 0x81433d84810126 0x1340a587710bce))))))) (q (q (q (q (q (q (w 0x79410681f101c6 0x7242ac8007002e 0x4d2003c25d04da 0x1e0038559006a) (w 0x8e201ac08b0191 0x24e0ee816d0422 0x89c07485510496 0x157c11e80150352)) (q (w 0x41406f40c98872 0xa0409584e5021a 0x3a42a882630126 0x89c0ea814d04aa) (w 0x540ee81eb0352 0x324070808d047a 0x182421c855f011a 0x142ab40158aca))) (q (q (w 0x9a42b380150127 0x10ec2ac401585c2 0x2ea06fc0150193 0x79c06f40bb87da) (w 0x65a004c00908c6 0x37e12c8253001a 0x94c006802f0ef5 0x142c0400d84b2)) (q (w 0xaac41b402f8afe 0x82413c86e6820b 0x374152824f04c2 0x1ddc0d3410d8886) (w 0x3f607e8550829f 0x1d120a9c15302e5 0x5ce0c381890e22 0x3ba0c3c2670f89)))) (q (q (q (w 0x193c3948197851e 0xf3c02741a7883e 0x7260e9855a809f 0x10ec2ac84350029) (w 0x7c606e855a802b 0x54102c42f0ac5 0x84c205863c802b 0x35c14b8385060a)) (q (w 0x7be11a81ee841b 0x566060825b02b1 0x84636a824f0dd5 0x15120a5c14b0455) (w 0x11ec05e41f183e2 0x60e0458182817b 0xea0f9c0e503e5 0x56c0ab403b87ee))) (q (q (w 0x31e1f980c682af 0x1542113c0e1045d 0xf042a8422b8786 0x8d61df8550845f) (w 0x154211cc3bb0aa1 0x6142a8418b8316 0x10e0218550830b 0x1542020c0410aa1)) (q (w 0x4dc2a8424b8c82 0x93e09183c4826f 0x72a022c1230089 0x1c5400641238246) (w 0x3cc03481ed00fe 0x50437686490c5a 0x3635d8313043e 0x69a010c2790041))))) (q (q (q (q (w 0x6e40de819502be 0x110c0fe872903d6 0xdb411284b280d3 0x3ce2218317069e) (w 0x27c260800301f1 0x7640f18499091a 0x6e408b81a10276 0xe0c781b70182)) (q (w 0x44a02dc05b0ac9 0x67207cc70f05da 0x2e438b411783fe 0x6761c380610dde) (w 0x68607885e90b49 0x69e11a80fd0e55 0x5ba0dbc3430abd 0xe1c10f807d0172))) (q (q (w 0x3040c786ff0006 0x1d416580de8007 0x37e219855880eb 0x15520b7c557000a) (w 0x15413141b9802a 0x8961e3839e8397 0x9560f381df0ab1 0x5fc34380a50bf5)) (q (w 0x3e007812e814b 0xdea04cc1b50132 0x22604a83770112 0x25609580e90351) (w 0x77427082150111 0x79c00640898626 0x360ba816d0112 0x22602080430015)))) (q (q (q (w 0x4c2021c04300b1 0x1bd438640598116 0xdec18882068117 0xa9c2ab85670e1a) (w 0x55c3e241318866 0x55e0f187eb042e 0x159a098c1310ac1 0x107c010416d8866)) (q (w 0x87c10b817100e6 0x1fac0ec813b0442 0x1d40ab81e30236 0xdec0a1869f04c2) (w 0x1ce0fe81588043 0x1cc09dc43b0aa9 0xb84010836d02af 0x13e426286f5069e))) (q (q (w 0x4c420481430dee 0x1ab410b402182da 0x78c27286eb0fd6 0x50c34f83790532) (w 0x860b680210263 0x155a02fc1cb00bd 0x1ce402f40218042 0xacc131405f81c2)) (q (w 0x62c39c805f02b3 0xc0b181aa80bf 0x18e40fe803108e2 0x1b340c7872d0446) (w 0xe170836f0276 0xb84001812902ad 0xe2ab802102da 0x94a010c21308e1)))))) (q (q (q (q (q (w 0x3a410c812b0756 0x1cdc1e3839f073a 0x10f4127817d0c56 0x10cc2de82a70b6e) (w 0x90c2af40318006 0xc601880030ac2 0x4ae2db86030b61 0x90c2d584870341)) (q (w 0x55e219836b087a 0x79c2da86030b5d 0x16cc30185ac82c7 0xc4095816302ae) (w 0xc621b84330006 0xbf414481610965 0x67c0ec81e304ae 0xaa40d1814300ae))) (q (q (w 0x5ec4018293007a 0xd9c0e8403d81ba 0x2ac15980550092 0x61c36f404981c2) (w 0x19ba02ac34f06de 0x84188830703c6 0x15e02a81310d9a 0x1b2095c0f10281)) (q (w 0x107c0eb81770142 0x26c08d84b302be 0x2bc0f180210232 0x1d429a85cb09ee) (w 0x139426c84b9096a 0x1b3418883070dbe 0x1b602a813106e6 0x124405080af0325)))) (q (q (q (w 0xb2401c8499096e 0x95c26f84db0442 0x8414583f904a6 0x84c00e402183c6) (w 0x84165807504a6 0x4c4366837300da 0x15c183831100aa 0x117a010c0b70812)) (q (w 0x15741ef80490682 0x79c01e85450aca 0x5b42aa80210256 0x187401882e10006) (w 0x16f40c085be8043 0x10f42438313060a 0xdcc12b403186d6 0x4943e28217003a))) (q (q (w 0x18e402a8223024e 0xb84018813f03fa 0x59200ec3110866 0x49c098861506e6) (w 0x154111805708e2 0x5b409f81fd0c72 0xc170801d0812 0x7618883070042)) (q (w 0xb840b6812900e5 0x17a00ec021003a 0x56c077402181c2 0xe621685628063) (w 0x98a01ec1af0ac5 0xd6c0718237023a 0x8dc13140498902 0x15607180bd08f6))))) (q (q (q (q (w 0xd5202bc5fd0aad 0x7f4060405f8476 0x1bd42a0804e80db 0x1dc02a404f8692) (w 0xcfc20140558666 0x10ac014855e80e7 0xcfc00c801280eb 0x158c30e8559035e)) (q (w 0x4e2b280390ab6 0x77c00981350b29 0x4e2b080390ab2 0x159409a80370ac9) (w 0x79c2b180390026 0x26e11884408027 0x1554050c34d037d 0xf42b18567085e))) (q (q (w 0x158a01ec0390ab2 0xf601e80af8852 0x2de1a3834b017d 0x73a05ec48304a1) (w 0x15942b180130906 0x155c01e81e70ab6 0x4c01c82548027 0xf612f808a8027)) (q (w 0x46a027c04f0fc5 0x81c1a784fb04d6 0x1c340e2837b069a 0x1d8c001408b854e) (w 0x183c2ad804d0ab2 0x157c243808b03a6 0x159c2ad8561087a 0xf42a7404d8026)))) (q (q (q (w 0x13c2b2876303a6 0x1f6424384df09c2 0x33c2ac81450006 0xa9c026801907da) (w 0x10f42b0855b0ace 0x742ab403d8026 0x10dc2af401d8026 0x159400f8559009b)) (q (w 0x159c121801f83ce 0xf62b0803d0ab6 0xb1c027c1e700b5 0x4c219855902de) (w 0x20c387403d807a 0x7fc033829b0542 0x112402f4067819e 0xfb40fe87290226))) (q (q (w 0x137c387851100bf 0x63c37f81fd03c6 0xfb401e87d906d6 0x15842ac84330ace) (w 0xf62ac813b003e 0x4c027c005009d 0x16a01ec03d0107 0xd8c024408b800a)) (q (w 0x1604219858a8093 0x1bd404084e48183 0x20606d825f0d3a 0x117c20b8419026d) (w 0x1942f880e90366 0xf424a84ad0f0e 0x71c397818f0dfe 0x41c0fe843d035a)))))))) (q (q (q (q (q (q (q (w 0x7942a7833f0c72 0x15642198567003e 0x5aa067c1d90026 0x1f410f80b900da) (w 0x1da42ae838700c2 0xc0f2855b0a9e 0x7f412d80cf0aae 0x15642198567007a)) (q (w 0x15642b2813b003e 0xe04181e303ce 0x274005820b023d 0x7e051833f00b2) (w 0x157407885f30d81 0x153c055833f003e 0x6c42aa801d03ca 0xc2198567009a))) (q (q (w 0x15743b4854e803b 0x1742ab860303ca 0x13401e801d0ab6 0x10f42b281230006) (w 0x79c2ac80130006 0x2b2001c013009e 0x6143344013847a 0x31c079863c803b)) (q (w 0x7e34985c50a7e 0x21a01ec16f0b2d 0xd8402a404f862e 0x7540a6826280ab) (w 0x1dc43ea866e80b3 0x5d4007828c80c3 0x1ac04f8033095a 0x18340de8241032a)))) (q (q (q (w 0xfd408886b707ee 0x91a007c1fd0272 0x7f424382170ec6 0xd62035c36b08c6) (w 0xdec28882f9100a 0x15bc06d82710e1a 0x18ac1e3806b0e4a 0x16740be843d054e)) (q (w 0xc0d3406b802e 0x83c04b80f880db 0xfa03ec3ed03fa 0x14fc3b1854f0392) (w 0x10f42ad848700e2 0x10cc2b381fd0ac2 0x13201fc0170ab2 0x159c01f82ef00fa))) (q (q (w 0x158400b85590866 0x4ec2b2806d00e3 0x1f62b280170ab2 0x20e21b800f0abd) (w 0x10cc2b380170812 0x1f42b2813b00e2 0x1c62b280170ab2 0x1c42b140398072)) (q (w 0x92c23e809a80e3 0x159c0148003045e 0x92c0f084290ab6 0xa6001842b0abe) (w 0x26c2ad861b0c15 0x157c23e83bd017a 0x1d400180290856 0x1c401b855b0ab2))))) (q (q (q (q (w 0xdea014c0390aca 0x11142b082a70522 0x159c23a876303a6 0x1c401b855b0052) (w 0x2340d440298aca 0xa400181ed0a9e 0x1ca201bc00301fa 0x7d40c6403987da)) (q (w 0x3bc084809480e3 0x1efc0f581dd0062 0xc600181fd0d26 0x1d620480830ab1) (w 0x137c04786f50ab5 0x7b40ee81910a9e 0x1a4c1f981eb042e 0x1d42b0817d0b8a))) (q (q (w 0xc0fe80290ab2 0x7b4157803080eb 0xa420485c506a6 0xc6001807503fa) (w 0xfcc10b81910109 0x15840be85c50d26 0xa40fe80750062 0x82429b4031806e)) (q (w 0xd2c0c681fb07fa 0x4443fc823d0d02 0x13e104804e80eb 0x1ea203ec23d02a9) (w 0xfbc1e880ed03ba 0x20e1558735020a 0x14c11380890039 0x3941b0808d0666)))) (q (q (q (w 0x4414b86090006 0xb1c11e80830a8a 0x15842b384330ab2 0x14e03a8120803b) (w 0x159c21985590812 0x43c20d81c280eb 0x8f43fc87b30d46 0x1d42b08121054e)) (q (w 0x10cc2ac80370ab6 0x159c1c582c70052 0x1c400940758062 0x11ec2af8111047a) (w 0x136a009c5590862 0x5f40fb81eb0132 0x1f40db818d07de 0x10cc2ac83a5047a))) (q (q (w 0x4c2b085670242 0x159c219803700ea 0x1eb2009c0310052 0x3ac315402983fa) (w 0x4c00181b88063 0x5600180148027 0x15542af80390ac1 0x3f412585ee806f)) (q (w 0x1c6112863c8073 0x1bd401982650381 0x7a40ed837b069e 0x99c18a848b04e2) (w 0xce0fe81d30a9e 0x18f434981dd018d 0x3840b940758626 0x20e009855680fb)))))) (q (q (q (q (q (w 0x2ea01cc0030071 0x6a2043c1fd0222 0xc04640958006 0x1fe001807e811b) (w 0x1ba04bc00301ed 0xc011406f8006 0x26600184e88047 0x1e8204dc00302cd)) (q (w 0xc012409d8006 0x23e001808e804b 0x66a04fc00302d1 0xc02340a38006) (w 0x2ae001824a808f 0x1f02056c00301f9 0x1b42b040038006 0x77c007406d8aca))) (q (q (w 0x4d2036c06d0106 0x1b42b2801302da 0x7ac0a3807080db 0x159c34983f707ea) (w 0x2b40fe801302de 0x10b42b1816f0ace 0x20c0368013046a 0x158c055802480e3)) (q (w 0x8d40388559000a 0x960418013015a 0x7ac2128195029d 0x1adc306811702a2) (w 0x5bc2b384430222 0x4c1c5842d0ac6 0x1b6012808300da 0x158c21487bf0acd)))) (q (q (q (w 0x940368559000a 0x65a012c5610106 0x171434981dd03d6 0x158c002821c80db) (w 0x94041855f0856 0x112417c846e804b 0x96012855480e3 0x14a420783dd0599)) (q (w 0x12cc24682a10436 0x1074224823b022a 0x9c2e981130176 0xe2c1f680c303fa) (w 0x10dc2af8083004a 0x9c014855e804f 0x24a013c437004a 0x158c01385590026))) (q (q (w 0x52a01cc0390107 0x20c2158565010e 0x4c01280270072 0x10ac2048036804f) (w 0x9c01280830886 0x9e01e8592804b 0x4c01bc16f0acd 0x940658563004a)) (q (w 0x9601b85628027 0x4e00a80130aa9 0x10406880b50041 0xde07080a900a2) (w 0xdc00580430069 0x4342a2818b01c2 0x1bc32f86e1068a 0x7f40f685610a9e))))) (q (q (q (q (w 0x2e3aa85650886 0xd60408203042d 0xde0fe854f03a6 0x24436586c70099) (w 0x38437d82170a8a 0x27c011821901ae 0x157429f8037067e 0x4c0fe800b08a2)) (q (w 0x2c04d80368017 0x36c01a400b8aaa 0x2c2ab403583fa 0x156421d855b0ab2) (w 0x7ac0ee801e8017 0x7c01f8564803f 0x2c204855503fa 0x10ec2ad85570ac6))) (q (q (w 0x1854061400b8ab2 0x3d4237401f8132 0x7a01bc30506de 0x50c37d863f033a) (w 0x7f429f8217025a 0x1fa00fc21f006a 0x1a4254822900ca 0x54c3378261059a)) (q (w 0x1a4c35d86e1047e 0x110c0f5845703ba 0x14fc163856500ae 0x4c2ae803503fa) (w 0x7c404480208073 0xe42288363003e 0x157401a854f00de 0x1554009800b0ac2)))) (q (q (q (w 0x4bc015809c803f 0x8fc0848857037a 0x115c006806d0dc2 0x110c18981ed03d6) (w 0xda006c00f03fa 0x11c0f7402183fa 0x92413183410096 0x15142af836301c2)) (q (w 0x342b285610066 0x2c1638133001e 0x362aa8013003e 0x1f4420e80b30b99) (w 0x7f418e8071018a 0x1e1c25584c0803f 0x109416081490006 0xb34169849d0282))) (q (q (w 0x1aec0584003843e 0x342ad402b8dda 0x7f41488002801b 0x28a019c0130aba) (w 0x1d5410b821f0042 0x1d42b2803302fa 0x121c0fe853f0aba 0x2c231800d0812)) (q (w 0x10ec2ad85550026 0x2e2ac842d0ab2 0x2a006c0130ab9 0x8e403d40218142) (w 0x6c005858f03fa 0x2c0ef85650042 0x6c10085b88037 0x2c330800b0aca))))))) (q (q (q (q (q (q (w 0x8604585628037 0x69403040338016 0xe1c2e281f90f86 0x4c2ae8443069a) (w 0x6c005803300f2 0x7f43e3855e8037 0x6c005842b069a 0x84200dc01b0f26)) (q (w 0x110c0d280cd03d6 0xd342e28213069a 0x157a019c0330016 0x10ac00d800b005a) (w 0x64005401b8066 0xcc215855f0036 0x8ac220400b8ab6 0x1742ac40198156))) (q (q (w 0x23c2ac401b8ac2 0x6c2b281ed0a9e 0x7c001401b8016 0x15842ab82450a9e) (w 0x6c006800b06d6 0x122001c1fd0aca 0xcd4390401f8672 0x3642a280e50492)) (q (w 0x3c2af801f0a9e 0x7f4001856106b6 0x4ec00585590aca 0x7f401540038ab2) (w 0x342ab800b06d6 0x156409d801b0006 0x155c047854e8007 0xf5431e831b0642)))) (q (q (q (w 0x38c011400f8016 0x2c00285570666 0xc04586090026 0x4c003401b8ac6) (w 0xc32f81de800f 0xc0ef803b010a 0x77c2218179001a 0x342af85570aaa)) (q (w 0x64178842b0006 0x6c0058483085e 0x157c0dd85548033 0x6c2158003001a) (w 0x10bc00d40038032 0x17a001c5610006 0x42c03387d900c6 0x2c1b583ed0e1e))) (q (q (w 0x1574026800303fa 0x4c2b2800b000e 0x7ac3d840078aaa 0x17141f983f103ba) (w 0xf2431e822d001e 0x15540fe85590aba 0x3240098003000e 0x12342608096800f)) (q (w 0x660458006801f 0x3c211800101a5 0x1e340e186c90722 0x17140ee81eb07e6) (w 0x1c1e4863d0d26 0x6400180290886 0xc2000c00d03fa 0xd4410b81dd041a))))) (q (q (q (q (w 0x171407d83f3068a 0x7f4000817d0d26 0x102424280070016 0x10f400c84510006) (w 0x7cc02c400188c6 0x234071851d0a92 0xbc31e83050d2a 0x2c00085830c86)) (q (w 0x1024242800705c2 0x10f400c84510006 0x600a801308c6 0x3400381990005) (w 0x600085628007 0x60008003035d 0xe000816d0ab1 0x7ac3fd40078042))) (q (q (w 0x1b0c152804f06ee 0x3741c381dd01fe 0x2fc05b82328017 0x2c0088299054e) (w 0x2e00083870dfa 0x156c2b380550039 0x1401380070016 0x1824000800d0006)) (q (w 0x542b18555000e 0x2e0008566800b 0x1600580050241 0x14007c4290015) (w 0x2540ae8616800b 0x5ec40181cd0dd2 0xb6a008c001000a 0x4c04681010306)))) (q (q (q (w 0x1f439c8158802b 0x6603b80e10312 0x37c00b80530ac9 0x4002800b0ab6) (w 0x4c011401b8aaa 0x2c00d80ae803b 0x35405380448037 0x38400c8015049a)) (q (w 0x240f580110a8a 0x1cc046856505ea 0x10f42ad8433035a 0x182402d4011800a) (w 0x6c10280110006 0x462b085570016 0x5c2b280550c11 0x6ec2af401581be))) (q (q (w 0x15742aa85630856 0x2c2ab80df002a 0x5600980050022 0x10c42af81030ee1) (w 0x15742b180090006 0x155c09e84290aca 0x4400a800b08f6 0x1aa004c5610026)) (q (w 0x15942b180050866 0x4600080c10812 0x42009c1bb0009 0x242ad800b0042) (w 0x10bc0034011801e 0x18a400640078022 0x1400482a702fa 0x1e2ab80070ab6)))))) (q (q (w 0x1562008c3330039 0x4200ac4330042 0x7b42a2854f01ce 0x2c00a8005014a) (w 0x401380070012 0x401282c7001e 0xc009800c800b 0x192c002842b0abe)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752941 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1566,Z2837,(R u1 Z3 1)⟩,⟨(R Z481 u12 12),Z1958,Z3304,(R Z481 u12 12)⟩,⟨Z927,(R Z2299 u173 173),Z3665,Z927⟩,⟨(R u32 Z1202 32),Z2483,Z4055,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z67 65),(R u36 Z1727 36),(R u57 Z2926 57),(R u65 Z67 65)⟩,⟨(R (R Z537 u12 12) u15 15),(R u36 Z2023 36),Z3412,(R (R Z537 u12 12) u15 15)⟩,⟨Z982,Z2349,Z3765,Z982⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2591 u113 113) u122 122),Z4133,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z173,(R u36 Z1775 36),(R Z3104 u122 122),Z173⟩,⟨(R u30 Z685 30),(R u57 Z2074 57),Z3488,(R u30 Z685 30)⟩,⟨(R u21 Z1077 21),Z2375,Z3871,(R u21 Z1077 21)⟩,⟨Z1422,Z2688,Z1422,Z1422⟩⟩,⟨⟨Z405,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3210 u94 94) u122 122),Z405⟩,⟨(R u79 Z805 79),Z2170,Z3525,(R u79 Z805 79)⟩,⟨(R u21 Z1143 21),(R u79 Z2418 79),(R (R Z3936 u12 12) u76 76),(R u21 Z1143 21)⟩,⟨(R u30 Z1507 30),Z2793,(R u30 Z1507 30),(R u30 Z1507 30)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u79 Z1595 79),Z2859,(R u65 Z21 65)⟩,⟨Z502,(R u37 Z1969 37),Z3317,Z502⟩,⟨Z941,Z2332,Z3694,Z941⟩,⟨Z1224,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4063,Z1224⟩⟩,⟨⟨Z88,Z1732,(R u123 (R u121 Z3026 121) 123),Z88⟩,⟨(R u79 Z556 79),(R u36 Z2029 36),Z3420,(R u79 Z556 79)⟩,⟨Z995,Z2358,Z3810,Z995⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z2610,Z4140,(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z287,Z1808,(R u57 Z3117 57),Z287⟩,⟨Z719,Z2122,Z3495,Z719⟩,⟨(R u21 Z1083 21),Z2385,Z3902,(R u21 Z1083 21)⟩,⟨(R (R Z1445 u76 76) u96 96),Z2764,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z415 1),(R u37 Z1908 37),Z3231,(R u1 Z415 1)⟩,⟨Z883,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3602,Z883⟩,⟨(R u85 Z1159 85),(R u79 Z2428 79),Z3943,(R u85 Z1159 85)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z2802 u117 117),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 (R u30 Z1608 30) 32),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u1 Z39 1)⟩,⟨(R Z508 u76 76),(R u37 Z1974 37),Z3321,(R Z508 u76 76)⟩,⟨Z945,Z2340,Z3747,Z945⟩,⟨(R u57 Z1242 57),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4120,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1760 u97 97) u100 100),(R u123 (R u121 Z3036 121) 123),(R u1 Z102 1)⟩,⟨(R u79 Z645 79),Z2046,Z3427,(R u79 Z645 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2367,Z3821,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1353,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4147,Z1353⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1831 36),Z3158,(R u79 Z331 79)⟩,⟨(R u79 Z772 79),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3503,(R u79 Z772 79)⟩,⟨(R u85 Z1108 85),Z2394,(R (R Z3922 u12 12) u76 76),(R u85 Z1108 85)⟩,⟨(R u30 (R u21 Z1456 21) 30),Z2768,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩⟩,⟨⟨Z459,(R Z1931 u166 166),(R (R (R Z3236 u59 59) u64 64) u191 191),Z459⟩,⟨Z898,Z2261,Z3613,Z898⟩,⟨(R u32 Z1190 32),Z2444,Z3954,(R u32 Z1190 32)⟩,⟨(R u30 Z1518 30),Z2814,(R u30 Z1518 30),(R u30 Z1518 30)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1712,Z2900,(R Z61 u130 130)⟩,⟨Z528,(R u36 Z2016 36),Z3326,Z528⟩,⟨(R Z957 u17 17),Z2344,Z3754,(R Z957 u17 17)⟩,⟨(R Z1256 u17 17),Z2579,Z4125,(R Z1256 u17 17)⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z1770 36),(R u123 (R u121 Z3040 121) 123),(R u36 Z151 36)⟩,⟨(R u30 Z674 30),Z2053,Z3449,(R u30 Z674 30)⟩,⟨(R u21 Z1044 21),Z2371,Z3854,(R u21 Z1044 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2677,Z4162,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z400,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z3205 u122 122) u125 125),Z400⟩,⟨(R u32 Z791 32),(R (R Z2166 u105 105) u122 122),Z3519,(R u32 Z791 32)⟩,⟨(R u21 Z1131 21),(R Z2408 u15 15),(R (R Z3930 u12 12) u76 76),(R u21 Z1131 21)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z2776 u53 53),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩⟩,⟨⟨Z477,(R u101 Z1938 101),Z3293,Z477⟩,⟨(R Z906 u17 17),(R u37 Z2278 37),Z3645,(R Z906 u17 17)⟩,⟨(R u32 Z1197 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4033,(R u32 Z1197 32)⟩,⟨(R u32 Z1557 32),Z2826,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1571,Z2838,(R u1 Z5 1)⟩,⟨Z491,(R u37 Z1959 37),Z3307,Z491⟩,⟨Z929,(R (R Z2325 u105 105) u125 125),Z3666,Z929⟩,⟨Z1205,Z2484,Z4057,Z1205⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1728 36),(R u57 Z2927 57),(R u65 Z68 65)⟩,⟨(R u79 Z550 79),Z2025,Z3415,(R u79 Z550 79)⟩,⟨Z989,Z2353,Z3769,Z989⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2592 u113 113) u122 122),Z4134,(R (R (R Z1336 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z179,Z1782,(R u57 Z3106 57),Z179⟩,⟨(R u30 Z687 30),(R u57 Z2076 57),Z3489,(R u30 Z687 30)⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2377,Z3872,(R u30 (R u21 Z1078 21) 30)⟩,⟨Z1424,Z2691,Z1424,Z1424⟩⟩,⟨⟨Z406,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3211,Z406⟩,⟨(R u79 Z807 79),Z2188,Z3545,(R u79 Z807 79)⟩,⟨(R u21 Z1144 21),(R u79 Z2421 79),(R (R Z3937 u12 12) u76 76),(R u21 Z1144 21)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z2794,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u79 Z1596 79),Z2862,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z503,(R u37 Z1970 37),Z3318,Z503⟩,⟨Z942,Z2333,Z3742,Z942⟩,⟨Z1227,Z2541,Z4064,Z1227⟩⟩,⟨⟨(R u1 Z90 1),(R Z1737 u33 33),(R u123 (R u121 Z3027 121) 123),(R u1 Z90 1)⟩,⟨(R u79 Z557 79),(R u36 Z2030 36),Z3422,(R u79 Z557 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2361,Z3816,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1340 u94 94) u122 122),Z2613,Z4141,(R (R Z1340 u94 94) u122 122)⟩⟩,⟨⟨Z288,(R u36 Z1819 36),(R u57 Z3118 57),Z288⟩,⟨(R Z720 u94 94),Z2135,Z3496,(R Z720 u94 94)⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2387,Z3914,(R u30 (R u21 Z1085 21) 30)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2765,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1910 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z420 1)⟩,⟨Z894,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3604,Z894⟩,⟨Z1182,Z2435,Z3945,Z1182⟩,⟨(R u32 (R u30 Z1515 30) 32),Z2806,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R u30 Z1609 30) 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z43 1)⟩,⟨(R Z509 u76 76),(R Z1983 u167 167),Z3322,(R Z509 u76 76)⟩,⟨Z946,Z2341,Z3749,Z946⟩,⟨(R u57 Z1245 57),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4121,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1761 u97 97) u100 100),(R u123 (R u121 Z3037 121) 123),(R u1 Z103 1)⟩,⟨(R u79 Z647 79),Z2047,Z3428,(R u79 Z647 79)⟩,⟨Z1026,Z2368,Z3823,Z1026⟩,⟨Z1355,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4150,Z1355⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u30 Z3168 30),(R u79 Z334 79)⟩,⟨(R u79 Z774 79),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3505,(R u79 Z774 79)⟩,⟨(R u85 Z1109 85),Z2399,(R (R Z3923 u12 12) u76 76),(R u85 Z1109 85)⟩,⟨(R u21 Z1461 21),Z2769,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z466,(R u101 Z1934 101),(R Z3261 u125 125),Z466⟩,⟨Z899,(R (R Z2273 u76 76) u100 100),Z3632,Z899⟩,⟨(R u32 Z1191 32),Z2450,Z3960,(R u32 Z1191 32)⟩,⟨(R u30 Z1525 30),Z2815,(R u30 Z1525 30),(R u30 Z1525 30)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u36 Z1723 36),(R u57 Z2923 57),(R u65 Z62 65)⟩,⟨Z532,(R u36 Z2017 36),Z3327,Z532⟩,⟨(R Z959 u17 17),Z2346,Z3755,(R Z959 u17 17)⟩,⟨Z1288,Z2586,Z4126,Z1288⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z1771 36),(R u123 (R u121 Z3041 121) 123),(R u36 Z157 36)⟩,⟨(R u30 Z677 30),Z2057,Z3470,(R u30 Z677 30)⟩,⟨(R u21 Z1046 21),Z2372,Z3866,(R u21 Z1046 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2680,Z4163,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z401,(R u37 Z1873 37),(R (R (R Z3206 u94 94) u122 122) u125 125),Z401⟩,⟨(R u32 Z793 32),(R (R Z2167 u105 105) u122 122),Z3521,(R u32 Z793 32)⟩,⟨(R u21 Z1133 21),(R u79 Z2415 79),(R (R Z3931 u12 12) u76 76),(R u21 Z1133 21)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z2777 u53 53),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩⟩,⟨⟨Z478,(R u101 Z1939 101),Z3298,Z478⟩,⟨(R Z908 u17 17),(R u37 Z2284 37),Z3649,(R Z908 u17 17)⟩,⟨(R u32 Z1199 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4034,(R u32 Z1199 32)⟩,⟨(R u32 Z1558 32),(R Z2829 u53 53),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1579 u15 15),Z2840,(R u1 Z9 1)⟩,⟨Z492,(R u37 Z1960 37),(R Z3312 u96 96),Z492⟩,⟨(R Z932 u81 81),Z2329,Z3668,(R Z932 u81 81)⟩,⟨Z1214,Z2485,Z4058,Z1214⟩⟩,⟨⟨(R u65 Z70 65),Z1729,(R u57 Z2928 57),(R u65 Z70 65)⟩,⟨(R u79 Z551 79),Z2026,Z3417,(R u79 Z551 79)⟩,⟨Z990,Z2354,Z3773,Z990⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z2594,Z4137,(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1785,(R u57 Z3111 57),(R (R Z191 u76 76) u100 100)⟩,⟨(R u30 Z690 30),(R u57 Z2080 57),Z3491,(R u30 Z690 30)⟩,⟨(R u21 Z1080 21),Z2382,(R (R Z3895 u12 12) u76 76),(R u21 Z1080 21)⟩,⟨Z1435,(R Z2698 u100 100),Z1435,Z1435⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1906 37),Z3225,(R u1 Z408 1)⟩,⟨(R u79 Z812 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3559,(R u79 Z812 79)⟩,⟨(R u85 Z1157 85),(R u79 Z2424 79),(R (R Z3938 u12 12) u76 76),(R u85 Z1157 85)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z2796,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u79 Z1598 79),Z2863,(R u1 Z37 1)⟩,⟨Z504,(R u37 Z1971 37),Z3319,Z504⟩,⟨Z943,Z2335,Z3745,Z943⟩,⟨(R Z1230 u96 96),Z2547,Z4116,(R Z1230 u96 96)⟩⟩,⟨⟨(R u1 Z91 1),Z1756,(R u123 (R u121 Z3028 121) 123),(R u1 Z91 1)⟩,⟨(R (R Z639 u5 5) u15 15),Z2035,Z3424,(R (R Z639 u5 5) u15 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2362,Z3817,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1341,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4144,Z1341⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1822 36),(R u57 Z3124 57),(R Z296 u69 69)⟩,⟨(R Z721 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3500,(R Z721 u94 94)⟩,⟨(R u85 Z1103 85),Z2388,Z3916,(R u85 Z1103 85)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z2766,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩⟩,⟨⟨(R Z429 u137 137),(R u37 Z1911 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z429 u137 137)⟩,⟨Z896,(R Z2218 u105 105),Z3610,Z896⟩,⟨(R u32 Z1187 32),Z2437,Z3950,(R u32 Z1187 32)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z2811,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 (R u30 Z1620 30) 32),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z44 1)⟩,⟨(R Z511 u76 76),Z2009,Z3323,(R Z511 u76 76)⟩,⟨Z954,Z2342,Z3752,Z954⟩,⟨(R u57 Z1248 57),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4122,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1762 u97 97) u100 100),(R u123 (R u121 Z3038 121) 123),(R u1 Z104 1)⟩,⟨(R u79 Z648 79),Z2051,Z3430,(R u79 Z648 79)⟩,⟨Z1029,Z2369,Z3824,Z1029⟩,⟨Z1358,(R Z2643 u113 113),Z4152,Z1358⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u30 Z3178 30),(R u79 Z335 79)⟩,⟨(R u79 Z775 79),Z2154,Z3506,(R u79 Z775 79)⟩,⟨(R u85 Z1112 85),(R Z2404 u15 15),(R (R Z3924 u12 12) u76 76),(R u85 Z1112 85)⟩,⟨(R u21 Z1462 21),Z2770,(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨Z469,(R u101 Z1936 101),Z3291,Z469⟩,⟨Z903,(R (R Z2274 u76 76) u100 100),Z3635,Z903⟩,⟨(R u32 Z1193 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4024,(R u32 Z1193 32)⟩,⟨Z1553,Z2823,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u36 Z1724 36),(R u57 Z2924 57),(R u65 Z63 65)⟩,⟨(R (R Z533 u12 12) u15 15),Z2019,Z3328,(R (R Z533 u12 12) u15 15)⟩,⟨(R Z962 u17 17),Z2347,Z3756,(R Z962 u17 17)⟩,⟨(R u30 Z1293 30),(R (R Z2588 u113 113) u122 122),Z4129,(R u30 Z1293 30)⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1773 36),Z3052,(R u36 Z160 36)⟩,⟨(R u30 Z681 30),(R u57 Z2067 57),Z3473,(R u30 Z681 30)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2373,Z3868,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2684,Z4164,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z403,(R u37 Z1875 37),(R (R (R Z3207 u94 94) u122 122) u125 125),Z403⟩,⟨(R u32 Z797 32),(R (R Z2168 u105 105) u122 122),Z3522,(R u32 Z797 32)⟩,⟨(R u21 Z1140 21),Z2416,(R (R Z3932 u12 12) u76 76),(R u21 Z1140 21)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z2778 u53 53),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩⟩,⟨⟨Z479,(R u101 Z1941 101),Z3301,Z479⟩,⟨Z924,(R u37 Z2287 37),Z3661,Z924⟩,⟨(R u32 Z1200 32),Z2478,Z4048,(R u32 Z1200 32)⟩,⟨(R u32 Z1560 32),(R Z2830 u53 53),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u79 Z1591 79),Z2841,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z495,(R u37 Z1961 37),(R Z3315 u96 96),Z495⟩,⟨Z936,Z2330,Z3670,Z936⟩,⟨Z1218,(R u57 Z2490 57),Z4061,Z1218⟩⟩,⟨⟨(R u65 Z71 65),Z1730,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z71 65)⟩,⟨(R u79 Z555 79),(R u36 Z2028 36),Z3418,(R u79 Z555 79)⟩,⟨Z992,Z2355,Z3774,Z992⟩,⟨(R (R Z1338 u89 89) u122 122),Z2607,Z4139,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z284,(R Z1791 u33 33),(R u57 Z3112 57),Z284⟩,⟨(R Z718 u94 94),Z2117,Z3493,(R Z718 u94 94)⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2383,Z3896,(R u30 (R u21 Z1081 21) 30)⟩,⟨(R (R Z1443 u76 76) u96 96),Z2753,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z414 1),(R u37 Z1907 37),Z3227,(R u1 Z414 1)⟩,⟨Z818,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3560,Z818⟩,⟨(R u85 Z1158 85),(R u79 Z2426 79),(R (R Z3939 u12 12) u76 76),(R u85 Z1158 85)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z2797,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u79 Z1599 79),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z38 1)⟩,⟨Z505,(R u37 Z1972 37),Z3320,Z505⟩,⟨Z944,Z2336,Z3746,Z944⟩,⟨(R u57 Z1239 57),Z2551,Z4117,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1758,(R u123 (R u121 Z3029 121) 123),(R u1 Z92 1)⟩,⟨(R (R Z642 u5 5) u15 15),Z2045,Z3425,(R (R Z642 u5 5) u15 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2365,Z3820,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1352,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4146,Z1352⟩⟩,⟨⟨(R Z298 u69 69),(R u36 Z1825 36),(R Z3129 u53 53),(R Z298 u69 69)⟩,⟨(R Z723 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3501,(R Z723 u94 94)⟩,⟨(R u85 Z1106 85),Z2390,(R (R Z3918 u12 12) u76 76),(R u85 Z1106 85)⟩,⟨(R u30 (R u21 Z1452 21) 30),Z2767,(R u30 (R u21 Z1452 21) 30),(R u30 (R u21 Z1452 21) 30)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u37 Z1913 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z455 u89 89) u105 105)⟩,⟨Z897,Z2250,Z3612,Z897⟩,⟨Z1189,Z2439,Z3951,Z1189⟩,⟨(R u30 Z1517 30),Z2813,(R u30 Z1517 30),(R u30 Z1517 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2896,(R u1 Z45 1)⟩,⟨Z512,Z2011,Z3325,Z512⟩,⟨Z956,Z2343,Z3753,Z956⟩,⟨(R u57 Z1251 57),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4123,(R u57 Z1251 57)⟩⟩,⟨⟨Z141,Z1765,(R u123 (R u121 Z3039 121) 123),Z141⟩,⟨Z671,Z2052,Z3447,Z671⟩,⟨Z1037,Z2370,Z3825,Z1037⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2674,Z4153,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z378 u136 136),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z378 u136 136)⟩,⟨Z777,(R (R Z2164 u105 105) u122 122),Z3517,Z777⟩,⟨(R u21 Z1130 21),(R Z2406 u15 15),(R (R Z3929 u12 12) u76 76),(R u21 Z1130 21)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2771,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z476,(R u101 Z1937 101),Z3292,Z476⟩,⟨(R Z904 u17 17),Z2276,Z3644,(R Z904 u17 17)⟩,⟨Z1195,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4030,Z1195⟩,⟨(R u32 Z1554 32),Z2824,(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u36 Z1726 36),(R u57 Z2925 57),(R u65 Z66 65)⟩,⟨(R (R Z534 u12 12) u15 15),(R u36 Z2022 36),Z3352,(R (R Z534 u12 12) u15 15)⟩,⟨Z979,Z2348,Z3757,Z979⟩,⟨(R u30 Z1305 30),(R (R Z2589 u113 113) u122 122),Z4132,(R u30 Z1305 30)⟩⟩,⟨⟨(R Z162 u12 12),(R u36 Z1774 36),Z3097,(R Z162 u12 12)⟩,⟨(R u30 Z683 30),(R u57 Z2070 57),Z3475,(R u30 Z683 30)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2374,Z3870,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1388 u89 89),Z2686,Z4167,(R Z1388 u89 89)⟩⟩,⟨⟨Z404,(R u37 Z1879 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z404⟩,⟨(R (R Z799 u12 12) u15 15),(R Z2169 u122 122),Z3524,(R (R Z799 u12 12) u15 15)⟩,⟨(R u21 Z1142 21),(R u79 Z2417 79),(R (R Z3933 u12 12) u76 76),(R u21 Z1142 21)⟩,⟨(R u30 Z1506 30),Z2790,(R u30 Z1506 30),(R u30 Z1506 30)⟩⟩,⟨⟨(R Z480 u12 12),Z1957,Z3302,(R Z480 u12 12)⟩,⟨Z925,(R u37 Z2290 37),Z3663,Z925⟩,⟨Z1201,Z2480,Z4054,Z1201⟩,⟨(R u32 Z1562 32),(R Z2832 u53 53),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
