import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s2430311 : Store4 := (node (node (node (node (node (lf 57349) (lf 53331750395921) (lf 68727664771132) (lf 57349)) (node (lf 2147663892) (lf 1810525) (lf 3293509) (lf 2147663892)) (node (lf 1450033) (lf 486445941139456068) (lf 138553498501216) (lf 1450033)) (node (lf 1026937276964839556) (lf 1144045712428351662) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 13221666949) (lf 5704933395) (lf 9445881521099734106334) (lf 13221666949)) (node (lf 6778363941) (lf 139103322218701) (lf 3293533) (lf 6778363941)) (node (lf 4026941476) (lf 495453140528185382) (lf 4026941476) (lf 4026941476)) (node (lf 14027366537) (lf 1153054011597390000) (lf 14027366537) (lf 14027366537))) (node (node (lf 9731907717) (lf 9003002018649834406036) (lf 3227907) (lf 9731907717)) (node (lf 11879620745) (lf 123710025162959) (lf 1179664) (lf 11879620745)) (node (lf 8389107757) (lf 68727060930605) (lf 8389107757) (lf 8389107757)) (node (lf 7315529805) (lf 2023603) (lf 7315529805) (lf 7315529805))) (node (node (lf 5704425491) (lf 9076798002144061472918) (lf 3162407) (lf 5704425491)) (node (lf 15906250925) (lf 53332622835744) (lf 2080894) (lf 15906250925)) (node (lf 4228358177) (lf 62129856897103) (lf 4228358177) (lf 4228358177)) (node (lf 6375989263) (lf 2023639) (lf 6375989263) (lf 6375989263)))) (node (node (node (lf 1204359) (lf 15101206735) (lf 9445872513900345000124) (lf 1204359)) (node (lf 14698373275) (lf 53332555767885) (lf 3342663) (lf 14698373275)) (node (lf 11216124826914795126800) (lf 1099008066820260036) (lf 139653278580836) (lf 11216124826914795126800)) (node (lf 1468220762757849094) (lf 62129856913457) (lf 1468220762757849094) (lf 1468220762757849094))) (node (node (lf 4764803079) (lf 14698586323) (lf 9445881518900173848766) (lf 4764803079)) (node (lf 15369347237) (lf 53332690034775) (lf 3318163) (lf 15369347237)) (node (lf 1564823) (lf 1108012517094375590) (lf 1564823) (lf 1564823)) (node (lf 118760544960648) (lf 811091) (lf 118760544960648) (lf 118760544960648))) (node (node (lf 11745222791) (lf 1761367) (lf 3318163) (lf 11745222791)) (node (lf 163831125229612) (lf 15101321423) (lf 125353990062096) (lf 163831125229612)) (node (lf 16912982188) (lf 13429788191944442740780) (lf 16912982188) (lf 16912982188)) (node (lf 14832771277) (lf 1859795) (lf 14832771277) (lf 14832771277))) (node (node (lf 5704425477) (lf 15101272279) (lf 3162411) (lf 5704425477)) (node (lf 15906349229) (lf 8302034753247350751392) (lf 131955623329876) (lf 15906349229)) (node (lf 4161142816) (lf 69826438291503) (lf 4161142816) (lf 4161142816)) (node (lf 16040730831) (lf 8389615675) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 2483101701) (lf 15101206733) (lf 2089087) (lf 2483101701)) (node (lf 1318945) (lf 12839366271999406669900) (lf 3260747) (lf 1318945)) (node (lf 16174686381) (lf 1099008066820014244) (lf 139654889193596) (lf 16174686381)) (node (lf 13893165191) (lf 508967238012370992) (lf 13893165191) (lf 13893165191))) (node (node (lf 11208302727) (lf 1744981) (lf 141304358904033) (lf 11208302727)) (node (lf 161635054706694) (lf 69825498701903) (lf 3342701) (lf 161635054706694)) (node (lf 12819341499) (lf 7047274597) (lf 12819341499) (lf 12819341499)) (node (lf 745551) (lf 2023669) (lf 745551) (lf 745551))) (node (node (lf 7674638256168252833928) (lf 51682885648454) (lf 3293449) (lf 7674638256168252833928)) (node (lf 12483674284) (lf 140202699579599) (lf 139647641436176) (lf 12483674284)) (node (lf 1432213954964701230) (lf 139104396091597) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1695823) (lf 16980549861) (lf 1695823) (lf 1695823))) (node (node (lf 5838659591) (lf 6376104027) (lf 3309867) (lf 5838659591)) (node (lf 4228243495) (lf 9445746396616225063072) (lf 125358687682646) (lf 4228243495)) (node (lf 55531042021381) (lf 132507192058031) (lf 55531042021381) (lf 55531042021381)) (node (lf 13893165199) (lf 17114833147) (lf 13893165199) (lf 13893165199)))) (node (node (node (lf 11074084997) (lf 15101206673) (lf 69827176546398) (lf 11074084997)) (node (lf 6509830161) (lf 139103322218715) (lf 3211601) (lf 6509830161)) (node (lf 1532083) (lf 61029808136231) (lf 1532083) (lf 1532083)) (node (lf 1035945575865442438) (lf 1153054011731837136) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 1140924423) (lf 46734747664404) (lf 141304157569248) (lf 1140924423)) (node (lf 15503515783) (lf 12913288357932669026382) (lf 3252619) (lf 15503515783)) (node (lf 8389107771) (lf 68727060930661) (lf 8389107771) (lf 8389107771)) (node (lf 14631420108) (lf 2007219) (lf 14631420108) (lf 14631420108))) (node (node (lf 12013707411) (lf 9076798002144061571270) (lf 3195173) (lf 12013707411)) (node (lf 4094009381) (lf 1843297) (lf 1867876) (lf 4094009381)) (node (lf 1564847) (lf 1080994217999302828) (lf 1564847) (lf 1564847)) (node (lf 6375989319) (lf 17114783959) (lf 6375989319) (lf 6375989319))) (node (node (lf 1237127) (lf 14967087323) (lf 3277119) (lf 1237127)) (node (lf 11879702695) (lf 59930162520101) (lf 139652339056726) (lf 11879702695)) (node (lf 15369609413) (lf 140203773452463) (lf 15369609413) (lf 15369609413)) (node (lf 62128917192783) (lf 17114816699) (lf 62128917192783) (lf 62128917192783))))) (node (node (node (node (lf 155653) (lf 62128917192721) (lf 68726725247036) (lf 155653)) (node (lf 1476558856) (lf 53332555817045) (lf 3342661) (lf 1476558856)) (node (lf 7583703087) (lf 486445941139456036) (lf 139653010145376) (lf 7583703087)) (node (lf 1630279) (lf 1974385) (lf 1630279) (lf 1630279))) (node (node (lf 1105927) (lf 6107619411) (lf 9445881521099734106302) (lf 1105927)) (node (lf 6778298373) (lf 139103053717709) (lf 3342685) (lf 6778298373)) (node (lf 4026941460) (lf 131407143297191) (lf 4026941460) (lf 4026941460)) (node (lf 118761216065732) (lf 1007715) (lf 118761216065732) (lf 118761216065732))) (node (node (lf 1122437) (lf 9002984002601856041108) (lf 3252619) (lf 1122437)) (node (lf 1351817) (lf 140202833862871) (lf 116557896908816) (lf 1351817)) (node (lf 8389107757) (lf 68726792429613) (lf 8389107757) (lf 8389107757)) (node (lf 6241755205) (lf 2056419) (lf 6241755205) (lf 6241755205))) (node (node (lf 172037) (lf 9076798001593970114710) (lf 3211559) (lf 172037)) (node (lf 12684992677) (lf 53332488618016) (lf 123159530176596) (lf 12684992677)) (node (lf 4094042145) (lf 62129856897071) (lf 4094042145) (lf 4094042145)) (node (lf 7449731087) (lf 2056315) (lf 7449731087) (lf 7449731087)))) (node (node (node (lf 9798992004) (lf 16174948559) (lf 9445872513899808129212) (lf 9798992004)) (node (lf 10805797015) (lf 68725987057749) (lf 3162443) (lf 10805797015)) (node (lf 11879702673) (lf 1099008066820260004) (lf 131956831289446) (lf 11879702673)) (node (lf 1468229558850871302) (lf 62129856716849) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 2617434119) (lf 14295916691) (lf 9408965512754617893054) (lf 2617434119)) (node (lf 15369281669) (lf 69825498701915) (lf 3342687) (lf 15369281669)) (node (lf 1107989973884518550) (lf 1108016365720617126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 118761216065672) (lf 811059) (lf 118761216065672) (lf 118761216065672))) (node (node (lf 13892968591) (lf 52232641470535) (lf 3326211) (lf 13892968591)) (node (lf 1433773) (lf 17114603743) (lf 126453501706256) (lf 1433773)) (node (lf 1564735) (lf 139104396091621) (lf 1564735) (lf 1564735)) (node (lf 15906480325) (lf 1859763) (lf 15906480325) (lf 15906480325))) (node (node (lf 10000416900) (lf 15101272277) (lf 3195179) (lf 10000416900)) (node (lf 3288719399) (lf 9445746397716005191840) (lf 138552693194836) (lf 3288719399)) (node (lf 4026925088) (lf 13503521126143398363182) (lf 4026925088) (lf 4026925088)) (node (lf 14027448463) (lf 8523833435) (lf 14027448463) (lf 14027448463)))) (node (node (node (lf 4630585349) (lf 16174948557) (lf 69827243663423) (lf 4630585349)) (node (lf 270353) (lf 12839492374438441861196) (lf 3293515) (lf 270353)) (node (lf 1466419) (lf 1892455) (lf 1466419) (lf 1466419)) (node (lf 15503909063) (lf 508966138500743216) (lf 15503909063) (lf 15503909063))) (node (node (lf 13355786375) (lf 51132995510293) (lf 141304224686305) (lf 13355786375)) (node (lf 11745419399) (lf 69825364451415) (lf 3211631) (lf 11745419399)) (node (lf 9224227824150620029082) (lf 7584161895) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 181425459019852) (lf 2056437) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 5570224147) (lf 51682885648406) (lf 3277079) (lf 5570224147)) (node (lf 1417261) (lf 14967038159) (lf 1736788) (lf 1417261)) (node (lf 1564859) (lf 139104396091565) (lf 1564859) (lf 1564859)) (node (lf 5436465223) (lf 16980549845) (lf 5436465223) (lf 5436465223))) (node (node (lf 1252047976952643590) (lf 6241869907) (lf 3326251) (lf 1252047976952643590)) (node (lf 7449468967) (lf 6913040483) (lf 126458199326806) (lf 7449468967)) (node (lf 1459212463857246212) (lf 140203907735759) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16040845519) (lf 16980599003) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 13221568645) (lf 16174948497) (lf 69827176546366) (lf 13221568645)) (node (lf 15100813457) (lf 139103053766869) (lf 3342673) (lf 15100813457)) (node (lf 1466515) (lf 495453140528414790) (lf 1466515) (lf 1466515)) (node (lf 14564253893) (lf 1085498367919390896) (lf 14564253893) (lf 14564253893))) (node (node (lf 1140924421) (lf 121510599237843) (lf 3162371) (lf 1140924421)) (node (lf 15503581351) (lf 123710025195735) (lf 3187075) (lf 15503581351)) (node (lf 8389107771) (lf 62129722662989) (lf 8389107771) (lf 8389107771)) (node (lf 1679437) (lf 2056439) (lf 1679437) (lf 1679437))) (node (node (lf 1220629) (lf 8191327264458147414166) (lf 3227941) (lf 1220629)) (node (lf 7315234853) (lf 53332690051105) (lf 1884262) (lf 7315234853)) (node (lf 17114325167) (lf 1135037413527748780) (lf 17114325167) (lf 17114325167)) (node (lf 7449731143) (lf 2089207) (lf 7449731143) (lf 7449731143))) (node (node (lf 1761431) (lf 16846135515) (lf 3350935) (lf 1761431)) (node (lf 16040468655) (lf 55531981545509) (lf 125359358771296) (lf 16040468655)) (node (lf 15369674949) (lf 1144046262788341966) (lf 15369674949) (lf 15369674949)) (node (lf 53331750412305) (lf 2072701) (lf 53331750412305) (lf 53331750412305))))) (node (node (node (node (lf 141838207991812) (lf 12396644407632502292496) (lf 9445872513900345131228) (lf 141838207991812)) (node (lf 2147663880) (lf 68725987057755) (lf 3227975) (lf 2147663880)) (node (lf 7583703085) (lf 468429893160960036) (lf 126459138850916) (lf 7583703085)) (node (lf 56630687948871) (lf 62129856946257) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1543577607) (lf 5839151123) (lf 9445881521099733975230) (lf 1543577607)) (node (lf 1315106069726666756) (lf 1135030266232520908) (lf 3211615) (lf 1315106069726666756)) (node (lf 3355738132) (lf 1108016365720846534) (lf 3355738132) (lf 3355738132)) (node (lf 972891882010476680) (lf 1007699) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 1187977) (lf 9003002017000365523092) (lf 3260675) (lf 1187977)) (node (lf 96768164659336) (lf 15101321431) (lf 117657408552976) (lf 96768164659336)) (node (lf 12685099180) (lf 13429734148748914294828) (lf 12685099180) (lf 12685099180)) (node (lf 7315497029) (lf 2056403) (lf 7315497029) (lf 7315497029))) (node (node (lf 5704425477) (lf 123709622509781) (lf 3227943) (lf 5704425477)) (node (lf 11611185293) (lf 141302345474209) (lf 125358553464916) (lf 11611185293)) (node (lf 4161241136) (lf 69826572574767) (lf 4161241136) (lf 4161241136)) (node (lf 4058707078566841466894) (lf 8523849851) (lf 4058707078566841466894) (lf 4058707078566841466894)))) (node (node (node (lf 1089541) (lf 132506252353743) (lf 9335178535360133824700) (lf 1089541)) (node (lf 10403111055) (lf 68725987057741) (lf 3195211) (lf 10403111055)) (node (lf 16174686383) (lf 1062975421309026468) (lf 138553901154406) (lf 16174686383)) (node (lf 14430101703) (lf 508967238281003088) (lf 14430101703) (lf 14430101703))) (node (node (lf 4764917767) (lf 14698602707) (lf 141304359002353) (lf 4764917767)) (node (lf 1368103) (lf 53332690001999) (lf 3244397) (lf 1368103)) (node (lf 4228358203) (lf 9076870067985174806694) (lf 4228358203) (lf 4228358203)) (node (lf 118761216049288) (lf 679987) (lf 118761216049288) (lf 118761216049288))) (node (node (lf 6493974569610265067656) (lf 47834326425623) (lf 3350935) (lf 6493974569610265067656)) (node (lf 1532077) (lf 14967070935) (lf 131951059927056) (lf 1532077)) (node (lf 8523341883) (lf 132507057823949) (lf 8523341883) (lf 8523341883)) (node (lf 15906611405) (lf 1728691) (lf 15906611405) (lf 15906611405))) (node (node (lf 1237015) (lf 123159866687700) (lf 3244331) (lf 1237015)) (node (lf 4228259887) (lf 9445746397716005126304) (lf 139652204838996) (lf 4228259887)) (node (lf 1613893) (lf 140203907735783) (lf 1613893) (lf 1613893)) (node (lf 14966972615) (lf 8523833403) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 2483200005) (lf 123709085556881) (lf 69827243532351) (lf 2483200005)) (node (lf 6509830161) (lf 12839492372788973043788) (lf 3342667) (lf 6509830161)) (node (lf 483379) (lf 61029942616135) (lf 483379) (lf 483379)) (node (lf 15503777927) (lf 141303419363565) (lf 15503777927) (lf 15503777927))) (node (node (lf 7305658333200028598407) (lf 50583239802948) (lf 141304291885280) (lf 7305658333200028598407)) (node (lf 15503581351) (lf 69825364418639) (lf 3285391) (lf 15503581351)) (node (lf 1548349) (lf 7584161893) (lf 1548349) (lf 1548349)) (node (lf 1695949) (lf 2007267) (lf 1695949) (lf 1695949))) (node (node (lf 10134659219) (lf 47834259308566) (lf 3293463) (lf 10134659219)) (node (lf 3288703013) (lf 17114587351) (lf 1753174) (lf 3288703013)) (node (lf 17114325179) (lf 132507057627309) (lf 17114325179) (lf 17114325179)) (node (lf 6376005711) (lf 16443547861) (lf 6376005711) (lf 6376005711))) (node (node (lf 1237139) (lf 8255152219) (lf 3211569) (lf 1237139)) (node (lf 7449600047) (lf 15504023779) (lf 131955757547606) (lf 7449600047)) (node (lf 1459221259950268420) (lf 140203907735727) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 8781650092566125265038) (lf 16980598971) (lf 8781650092566125265038) (lf 8781650092566125265038)))) (node (node (node (lf 11074117765) (lf 1728595) (lf 69827176415294) (lf 11074117765)) (node (lf 1351717) (lf 123709890928845) (lf 3178845) (lf 1351717)) (node (lf 4094058533) (lf 495453140528414758) (lf 4094058533) (lf 4094058533)) (node (lf 14564335815) (lf 9445818464107209818288) (lf 14564335815) (lf 14564335815))) (node (node (lf 1188959098322862084) (lf 9003002018649834406084) (lf 3187075) (lf 1188959098322862084)) (node (lf 1368229) (lf 140202833862875) (lf 3219847) (lf 1368229)) (node (lf 499757) (lf 62129722662957) (lf 499757) (lf 499757)) (node (lf 5436448837) (lf 2023651) (lf 5436448837) (lf 5436448837))) (node (node (lf 172051) (lf 9076798002144061571222) (lf 3309861) (lf 172051)) (node (lf 7315365933) (lf 53332622934096) (lf 1966192) (lf 7315365933)) (node (lf 2089151) (lf 1957999) (lf 2089151) (lf 2089151)) (node (lf 5302181903) (lf 16577781975) (lf 5302181903) (lf 5302181903))) (node (node (lf 14429642887) (lf 14832853147) (lf 3178821) (lf 14429642887)) (node (lf 16040452263) (lf 57731139018789) (lf 126458870415456) (lf 16040452263)) (node (lf 14295801989) (lf 1080995317645164718) (lf 14295801989) (lf 14295801989)) (node (lf 62127843434513) (lf 68727664902236) (lf 62127843434513) (lf 62127843434513))))) (node (node (node (node (lf 1106053) (lf 12396716465226540220432) (lf 9445872513900345131196) (lf 1106053)) (node (lf 2147647496) (lf 68725718605909) (lf 3293511) (lf 2147647496)) (node (lf 7583703057) (lf 130307497681061) (lf 131956697071716) (lf 7583703057)) (node (lf 56630687883271) (lf 62129856946225) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 2617319431) (lf 14430150867) (lf 9445881521099197104318) (lf 2617319431)) (node (lf 11611185285) (lf 1826911) (lf 3244383) (lf 11611185285)) (node (lf 4026826772) (lf 1108016365720846502) (lf 4026826772) (lf 4026826772)) (node (lf 114362498449544) (lf 1007667) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 11745239183) (lf 9003002018649834291348) (lf 3293443) (lf 11745239183)) (node (lf 385069) (lf 140202833862863) (lf 123154966773776) (lf 385069)) (node (lf 16912982202) (lf 13429788193594314162220) (lf 16912982202) (lf 16912982202)) (node (lf 7315628109) (lf 2056371) (lf 7315628109) (lf 7315628109))) (node (node (lf 696341) (lf 14564384981) (lf 3326247) (lf 696341)) (node (lf 15906218149) (lf 9445746397716005191888) (lf 126458065109076) (lf 15906218149)) (node (lf 4161241120) (lf 69826438291535) (lf 4161241120) (lf 4161241120)) (node (lf 14966989007) (lf 8389615707) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1409359877) (lf 123709085573265) (lf 9445872510601273245884) (lf 1409359877)) (node (lf 999887088542466190) (lf 68725718556749) (lf 3244363) (lf 999887088542466190)) (node (lf 11879686289) (lf 1099004218327990436) (lf 139653412798566) (lf 11879686289)) (node (lf 15503843527) (lf 508967238281003056) (lf 15503843527) (lf 15503843527))) (node (node (lf 4765048839) (lf 14430134419) (lf 141304359002337) (lf 4765048839)) (node (lf 161631296610310) (lf 69825498701911) (lf 3309933) (lf 161631296610310)) (node (lf 8254890043) (lf 62129454243941) (lf 8254890043) (lf 8254890043)) (node (lf 647245) (lf 67076786634802) (lf 647245) (lf 647245))) (node (node (lf 7674566190327676371080) (lf 52232641372183) (lf 3178761) (lf 7674566190327676371080)) (node (lf 1532079) (lf 17114587355) (lf 138548129792016) (lf 1532079)) (node (lf 8523341871) (lf 132507057823917) (lf 8523341871) (lf 8523341871)) (node (lf 15906480269) (lf 9224480056518695862450) (lf 15906480269) (lf 15906480269))) (node (node (lf 5838659603) (lf 1794139) (lf 3260715) (lf 5838659603)) (node (lf 7449485359) (lf 9445746397715736690848) (lf 123159664394326) (lf 7449485359)) (node (lf 55531042086981) (lf 132507192058063) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040714439) (lf 13946306041455445753914) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 4630814725) (lf 16175079633) (lf 69826438225983) (lf 4630814725)) (node (lf 794657) (lf 123709890978005) (lf 3178833) (lf 794657)) (node (lf 417811) (lf 56631493189671) (lf 417811) (lf 417811)) (node (lf 127008023109831) (lf 132507191877809) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1122313) (lf 50583239802900) (lf 141304291786976) (lf 1122313)) (node (lf 1892519) (lf 12913153249393756520526) (lf 3342703) (lf 1892519)) (node (lf 499771) (lf 1941613) (lf 499771) (lf 499771)) (node (lf 1794255) (lf 2007251) (lf 1794255) (lf 1794255))) (node (node (lf 10403094675) (lf 51682885550102) (lf 3178789) (lf 10403094675)) (node (lf 7315267629) (lf 17114587343) (lf 1835104) (lf 7315267629)) (node (lf 17114325179) (lf 139104127590573) (lf 17114325179) (lf 17114325179)) (node (lf 7449747535) (lf 17114783975) (lf 7449747535) (lf 7449747535))) (node (node (lf 14429642899) (lf 6376087635) (lf 3211583) (lf 14429642899)) (node (lf 4058562945784431820814) (lf 1876069) (lf 138552827412566) (lf 4058562945784431820814)) (node (lf 14295867589) (lf 140203773452495) (lf 14295867589) (lf 14295867589)) (node (lf 1712209) (lf 17114816731) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11074183301) (lf 5839167571) (lf 69826371108926) (lf 11074183301)) (node (lf 3020201989) (lf 139103322218709) (lf 3277149) (lf 3020201989)) (node (lf 3422855189) (lf 468430992672604198) (lf 3422855189) (lf 3422855189)) (node (lf 14564253833) (lf 1153054011731607728) (lf 14564253833) (lf 14564253833))) (node (node (lf 1122439) (lf 8117540287063797563540) (lf 3195139) (lf 1122439)) (node (lf 1450149) (lf 15101321435) (lf 3342715) (lf 1450149)) (node (lf 1024061) (lf 68727060930637) (lf 1024061) (lf 1024061)) (node (lf 6241787981) (lf 2023635) (lf 6241787981) (lf 6241787981))) (node (node (lf 5704425491) (lf 9076770979996205891734) (lf 3326245) (lf 5704425491)) (node (lf 12685025453) (lf 53332622934048) (lf 2064508) (lf 12685025453)) (node (lf 4228358193) (lf 69826572574823) (lf 4228358193) (lf 4228358193)) (node (lf 7449862223) (lf 2023655) (lf 7449862223) (lf 7449862223))) (node (node (lf 2214780949) (lf 9224371956933029675162) (lf 3227973) (lf 2214780949)) (node (lf 16040583343) (lf 59930162274341) (lf 131956428636256) (lf 16040583343)) (node (lf 125908377182341) (lf 1144046262788145326) (lf 125908377182341) (lf 125908377182341)) (node (lf 62128917192781) (lf 68727664902204) (lf 62128917192781) (lf 62128917192781))))))
set_option maxRecDepth 65536 in
private def p2430311 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144e0c282ad04a1 0x94a28ac3e50839 0xe9420e4517843e 0x103c1d9840a8a33) (w 0x102e03381228767 0xc42207c0670101 0x292186c30d076a 0x10ec21e831188ae)) (q (w 0xf2c193451b800a 0xd7c20d43c18782 0x147e1d682528a3b 0x8fe12383b7047d) (w 0xf4c20283c50481 0xf4c1f88404848f 0x148e10f82368a43 0x63412d83bf04c1))) (q (q (w 0xbcc18d425b8582 0x149625e848c84c3 0x942293c3f10811 0x64c12f45298752) (w 0x14b61f284188a57 0x944297c3a50831 0x14ce0bb823c8a63 0x106a29ac21f0471)) (q (w 0xfc4203453787ca 0x14ee21785268a73 0x8fa29ec33109f5 0x10640a8453f82ee) (w 0x11522a0c3a7022a 0x12a424944498892 0x115606481b308e2 0x14c22a1c37501a1)))) (q (q (q (w 0x10220eec1dd03c6 0x11ca0f1c281026a 0xcaa239c0c9089a 0x554068453187be) (w 0x15161f9827e82ab 0x3222a3c3ad0471 0x7bc1c0447188e2 0xd4c08883a08703)) (q (w 0x152e28c82528a93 0xc3a2a6c3e50801 0xeb4091454f82f6 0x6cc29284b28aa3) (w 0xfc421044b386d6 0x154e25c84408843 0x123a2aac00508da 0x154e0d980050aa6))) (q (q (w 0xc0a2abc4b9091d 0xabc12845598746 0x112e226844a8ab7 0xb7a226c3e507f9) (w 0x19c11b455d812e 0x158609f84008abf 0x158e1cf80e10731 0x4fc2b2c09702cd)) (q (w 0xe642b1835a8acf 0x15a61fc80d086b7 0x110622184410009 0x202221c473096d) (w 0x7141fe44b780da 0x2d605a80d08ad7 0x48a2aac5550191 0x4fc033856d874e))))) (q (q (q (q (w 0x11b406445618ac2 0x15be1d1830088db 0x492247c48f0365 0xd5c185457180ce) (w 0x15d61d3841c8ae7 0x10ee21e843b0009 0x95a21ec0670a45 0x464099452380da)) (q (w 0x15e61f884228aef 0x110a2bdc21f04a9 0x107407a836b029a 0x5fc187436b8832) (w 0x15f60ae842a8887 0x10022bfc063010d 0x10aa2c0c123074e 0x89c12e415782ae))) (q (q (w 0xd040a183fe8b07 0x6cc29284a48683 0x55e1fc81568a4b 0x3360a380cd0291) (w 0xe3a0a3c13f07fd 0xd7c20c4149866e 0x8b415d825887f3 0x1dc117825e8b0b)) (q (w 0xbcc18e458787c2 0x162e0f7837e8b13 0x16361b3836908a9 0x163e150821105e1) (w 0x160a2c8c33907fd 0xd2c203458384ca 0xce0198328880f 0x552225c44b0009)))) (q (q (q (w 0x6540d5415582b6 0x164e1af838e82b7 0x9022cac2f3063d 0x5e41844597853e) (w 0xdd42b44599869a 0x11fa1bac429084a 0x11fe0ba81b30aae 0x109e21383bb0851)) (q (w 0x153a12dc26904b5 0xf442b9442987aa 0x110e1ea84428a9f 0x120eec2b503b9) (w 0x10fc0024447888e 0x162228004887f 0x322222c4690191 0x11bc064446988d6))) (q (q (w 0x11ae24581b28193 0x6ca237c48d0365 0x124c0d9448b8922 0x6ce24a81b2891b) (w 0x11821f7c4bf07dd 0x12ec22244618976 0x11ae25d846a888b 0x10fa22cc4bd08b1)) (q (w 0x12f4234443f897a 0x11be25e846e88d3 0x119222dc4b908b5 0x12e424244658972) (w 0x1625a8004890b 0x122a064c4b50191 0x12a4228448b896a 0x1206254848088a3)))))) (q (q (q (q (q (w 0x1282243c4a9090d 0x12a422344918952 0x1236254848c888f 0x119a22fc47b08bd) (w 0xeac092446788f6 0xb1e16381b888f7 0x8fc115817d0015 0x124e1e9829f0482)) (q (w 0x155224ac13f09bd 0x6b2250c117022a 0xca2254c21702f6 0x12e605b84b587be) (w 0xd6425dc0e90811 0x8fc0e583c5097b 0xa7c12383d30482 0x91e08381688397))) (q (q (w 0x12fe272833509d1 0x155e19883350a15 0xc9a25ec4bd0809 0x151c0914573816e) (w 0x16761f884248b37 0x167e0fc81ff0365 0x10622d0c33b0365 0xe322d1c59f07d6)) (q (w 0x1422945a58676 0x24425b400580e6 0x12de1ec859c88a7 0x14ca2d3c2670481) (w 0xd7c18d45a98546 0x7fc17145ab85e6 0x16be1f285908b5b 0x106a2d8c3e90801)))) (q (q (q (w 0x12da2d9c0ed01de 0x125a2dac42d02ba 0x962103c20708d6 0xd1a24bc3dd0326) (w 0x99c12e45b781ae 0x10b421045b9844e 0x16f60ae859c8b77 0xc7a2dfc42d096d)) (q (w 0x3ac2c445c1805a 0xbcc18145c381de 0x7640ef831a8b8b 0xae01585c08b8f) (w 0xe7a2e0c1bd02e5 0x17c14a45c986da 0x123c2458441093e 0x169e11385a68b97))) (q (q (w 0x16dc2e6c4730961 0x5341f6841c8b6f 0x17460c983248b9f 0x10622e9c2f30055) (w 0x175615882e103ae 0xeba2ebc14d02cd 0x15bc1ff42f985f2 0x89c133852a8adf)) (q (w 0x17660a5841c8a57 0x106a2edc07b0255 0x10b429345dd87da 0x177e1b683268a4f) (w 0xc9a09cc1390bad 0x5422ebc3710176 0x89c24b415188f2 0xd7420c447984ce))))) (q (q (q (q (w 0x17860c981aa892f 0x12320dbc1b70549 0xb8a155c2b10556 0xf2419442018402) (w 0x6340dc42b184c6 0x6f60de83008bc7 0x6e0d5801b0345 0x12dc21080ff06f9)) (q (w 0xd6e1b9835a896f 0x17961a882a30a41 0x5a22f3c1e906fd 0x171c17045e98b86) (w 0x17ae01781888b8f 0xd140ba8481095d 0xf9e1f38400895f 0xc6a2f6c0370189))) (q (q (w 0x171c2f7c1d703a6 0x17c608983ae8b8f 0x6622f9c20905dd 0xf6c2bc45f583da) (w 0x17e621984048bef 0x5d2018c0310065 0xc2a019c43b08fa 0x7740f2447d85ea)) (q (w 0x7600e804c83bb 0x136135817b0479 0x796179832f0605 0x9de1388277046d) (w 0x9022fdc2f5079d 0xb9a010c23d0042 0xc922fec21704d2 0xf742e84325831e)))) (q (q (q (w 0x18060bd82428bff 0x10a2301c45b0149 0x7cc1bf460585ea 0xb2616482e68c0f) (w 0x16a2300c3d50c01 0x89c13385a987a6 0x182e1af85368c13 0x1802306c17b047d)) (q (w 0xbd4187460f8456 0xaee15d85448c23 0xcaa203c3d1080d 0x15822a2c3dd0326) (w 0x5ec0d146138516 0xc2230ac18d0416 0x10b420246178792 0x18661e883f10696))) (q (q (w 0x4aa2bec3db0af9 0xd6a30dc3db02ba 0x83621881b5041a 0x14aa1adc0fb06fd) (w 0xf5c195452b87ba 0x3cc057432b86da 0x12e2079c31b063e 0x1a4225461d85ea)) (q (w 0x8b415d461f80c2 0x8440dc422d8532 0x5542fb42118412 0x3a409880d08577) (w 0x48a2fbc409080a 0x50c20044a18942 0x29c08780c48c43 0xa7429940418082))))))) (q (q (q (q (q (q (w 0x180e301846c8a67 0x94a311c1d30315 0x99c300452f8a5e 0xf5c2bc4625844e) (w 0x4d4206462786da 0xe4c0b58281066e 0x41c101809905c6 0x174617a85d08133)) (q (w 0x18a61f282af0831 0x18ae1ea817b0489 0x49a2d6c2890b59 0xa52316c13500b6) (w 0xabc2ae462f837e 0x85c13582f08abb 0xa9c0fb82e08c63 0xf4c13285968c67))) (q (q (w 0x10b43134265844e 0x12a613584a88b2f 0x16222cac3310b29 0xcc42e946278662) (w 0x1361ea804c8c6b 0x124a30ac2670c29 0xcbc2d5449384d6 0x16ae19885c4865f)) (q (w 0x6da25bc3d9096d 0xa240d941b7836a 0x28c09245c58506 0x18e610b82ec8c6f) (w 0x179a2dec3db0b79 0x9ac17340fb81f6 0x129415c463b842e 0xcec18042b988de)))) (q (q (q (w 0x9060cd8240894b 0x15ae147856b0469 0xd1a2acc5590b21 0x18f6182830101b6) (w 0x16161ee81930b09 0x18fe1f582b30831 0x1152320c4890315 0x102a321c2b3056a)) (q (w 0x83c0dc440b822a 0x10bc2de420f842a 0xed41e48244842b 0xb840df82de8c8b) (w 0x1926245849e8c8f 0xbd42b9462f8c5e 0xf421d844e8ae7 0x11b423280ae889f))) (q (q (w 0x193615a841e8c97 0xa42327c06709a5 0x512328c46b093a 0x123a065c0cb019e) (w 0x10aa067c2ad0552 0xf7c2b9465382aa 0x123c242818a8cab 0x196603380828caf)) (q (w 0xb8a32dc0670a69 0x112c320465d812a 0x4ac0c185228c83 0xcb61ef832d0a47) (w 0x59232fc09702d5 0x25c0b44661827e 0x19961f283fe8cc7 0x1632333c21d046d))))) (q (q (q (q (w 0x274093458d850a 0xcf419d84548cd3 0x19b603186368cd7 0x6ca337c1150241) (w 0xf4c2d34671856a 0x19ce033859a8b4f 0x167a33ac14d0bb9 0x19de16f82e1050a)) (q (w 0x19e603780710895 0x19ee1f4813b07fd 0xfe233ec1350765 0x6fc1c9467f87ca) (w 0xff40df838c8727 0x1ec2c141bf867e 0x53423843fd87c2 0x87c2b54583829e))) (q (q (w 0x1a060ed81b28ad7 0x802341c3a30639 0x3d418e4201851a 0x7dc0d2468581e2) (w 0x77c0ea8390834b 0x91e04982468d0f 0x95210ac2cb0429 0x1a2633c844b030e)) (q (w 0x14b2345c275075d 0x1a3615a825103b6 0x122e245849f0525 0x19e413b84a30525) (w 0x8e40e1825504a2 0x9b224fc21f046e 0x1a3e0d481a7042e 0x128c14981b10315)))) (q (q (q (w 0x20c03886790912 0x9240c1868f006e 0x188e31182508d1f 0xf9a2cbc15d0b2d) (w 0xd0c1ff43e7850e 0x12740ec846a8d23 0x70c13b8293093e 0x11ae10f82370472)) (q (w 0xab404086790b89 0x127e10f823705b6 0x1a4e20683e30831 0xca34ac1c30065) (w 0x4c23f46978026 0x1a6612a808303b2 0xb6c34dc013010d 0x87c11c8237093e))) (q (q (w 0x145c13b869885b7 0x87c11b82390386 0xf942b581b2893f 0x49a2b5c2b3056a) (w 0x1a0234cc13d0142 0x160c20e841f04ea 0x5c434c8679088e 0x1c403781c300ce)) (q (w 0x5060a086908d03 0x122a348c2170345 0x107420f83eb03b6 0x1a7e1b2841e8d3b) (w 0x4b61f6812d0839 0x123a1f6c3db0255 0xc32143c28f050e 0x4ec337448f8696)))))) (q (q (q (q (q (w 0x8dc34a82388cdf 0x9d409783ee8d2b 0xf6c0aa859c825f 0xf441f8840506ae) (w 0x10bc21684fe87df 0x10b42de43ef87de 0x108409885428d43 0xc2407183bd06ea)) (q (w 0x101c1a583d1091e 0x71c1c940e387e2 0xdd634382710916 0x11721c9c2b30ce1) (w 0xc22203c1750902 0xbd418446718786 0x1a960c182548d47 0xd3e054834f0619))) (q (q (w 0x292353c02b01e5 0xa412a46a985fe 0x17c33c80850896 0x482355c21f012e) (w 0x1140d346ad874e 0x4dc09e84708d5f 0x1ace20380a48d63 0x1152071c42d01c5)) (q (w 0x19435546b5827a 0x10f414584d68d57 0xb6e03382da8517 0x49c1f7816306e9) (w 0x4c00b84fb010e 0xa04153846b02e2 0x19c10f82390a02 0xa2e145843d05b6)))) (q (q (q (w 0x10ec17f80db0621 0x49c1d3801707fe 0x1c403786730246 0x4fc2bd82db80ce) (w 0xb6413882b903b2 0xae621e828f0516 0x118422280b101ed 0xc6c0b18161027a)) (q (w 0x7840ef849d022a 0x49423d812703b2 0x42458293010e 0x11ac0e18013002e) (w 0x87c15c80670472 0xa2c16c843d04e2 0x3de10a84de8163 0x54e0ac815301a1))) (q (q (w 0x8e2058c0b109c1 0x87c35586790d36 0xb840e985c483c3 0xdc0d241e183c2) (w 0x157a0d2c08705c2 0x786128809703c2 0xa2e058821f0a2e 0x112c17d812f075d)) (q (w 0x8e409281230c6e 0x2cc0248034825f 0x2ce09f82da8093 0x4bc15cc0170d29) (w 0x24c263412f824a 0x6a401b8045010e 0x9440c1823902da 0x924118826d00ce))))) (q (q (q (q (w 0xa2e14580b1043e 0x4be11c812f046d 0xb6e09e80a10241 0xa2c28b80b301ed) (w 0x4f428d40f78162 0x25c0d2428b802e 0x924118850304da 0x8e40b682510306)) (q (w 0xe420d2c21f00ce 0x8142d5834706c6 0x5a40b28093023a 0x1a6423885c30d0a) (w 0x1a54223849b0962 0xb6411c81c30cf2 0x4541d5855f034a 0x1bc0598067025e))) (q (q (w 0x9440c2851700e2 0x9b6058821f01ee 0x21c04986af09a1 0x844136816d0026) (w 0x70c0c1848b04de 0x614033823905b2 0x157c05981a504a2 0x2c407b8517043e)) (q (w 0x1a3c0e8837e84db 0x14c40ac81710c82 0x187405b812b0a12 0x44c136850f07be) (w 0x5b40d282d9025e 0x157c05982390386 0x1bc128818300ce 0x8c428b806d00e2)))) (q (q (q (w 0x2c607b80b1043e 0x2ce03a80790015 0x106a07bc4b909b5 0x162c2b9412f86ca) (w 0x7820d2c3df0c3a 0xe1c0b241d1843e 0xffc1a085830836 0x5920f0c3e5027e)) (q (w 0x5c354426d8b66 0x4fc1ff812701b6 0xc461b2838e84df 0xf942b5845f04dd) (w 0xd1e033865b0162 0xacc15781c30915 0xd1c32d80b1056a 0x11041434347887a))) (q (q (w 0x8e411a806100d2 0xa1c22d826e846b 0x76c11a83e50466 0x87c128802d0a5a) (w 0x1840348554846b 0x153411b8621025a 0x14b401680f5046a 0xf9428a851704a2)) (q (w 0x4b61a380b1043e 0x21c00b8161024d 0x1a0403786970d2a 0xb40e18233043e) (w 0x9440e881c30d3a 0x196c0968517043e 0x2c621e80b1068e 0x48c06cc0d90149)))))))) (q (q (q (q (q (q (q (w 0x746036861a825b 0xc9a054c0a90a9d 0x1104067423386e2 0x8d608f8304819f) (w 0x51a136c14f04d9 0xa1e09f826f8ada 0x14c2188c1030621 0x5c2cd434786ba)) (q (w 0xec41de830e86c7 0xdc6013831e861f 0x8e217dc2fb0471 0x17341a24375802e) (w 0xb7631182dc87df 0x6940acc1590255 0x84c1d0443d816e 0x61c0c2855288c3))) (q (q (w 0xd1e0c1834688d7 0x1a52101c2030721 0x11fa1bac12506ea 0x8dc001848b8512) (w 0x49224dc3750472 0x122a06cc12301b2 0x111c2c1448b8002 0x48c1458570893b)) (q (w 0xf7c21e428b80ce 0x46411980d0887b 0xf7c0a9812b0796 0x166c15c81268467) (w 0x131e083816a8573 0x16720f1c1e30245 0x14561f8842303e6 0x8e228dc36f0a61)))) (q (q (q (w 0x187c244454f85fa 0xb7610f823705ba 0x154e27f833509f5 0x14c21bcc379064d) (w 0x45c34a455f831e 0x14d434d80328ad7 0x15ce038806f0067 0x141e28383330a09)) (q (w 0x146a2e2c06d093d 0x2d41bc418f831e 0x34205ac3d701a2 0xfd42eb83b306a6) (w 0xc921bcc4090786 0xdf42bc432586de 0x82610482c88767 0x126c11b848b0471))) (q (q (w 0xece28a83b28593 0x562098c1310289 0x40c35840bb8176 0x2ee1ef80ba82b3) (w 0x1742245c2690b09 0x35c2db449b87ba 0x15e619985928a37 0xac22c2c3db0ca5)) (q (w 0xa434b42b187ba 0xafc14c82e68b27 0x4ac0a5841e8b6f 0x173629883cb06ba) (w 0xeee1dd83c70255 0x6ac29881eb06fd 0x65405c80350092 0x5b4338840c806b))))) (q (q (q (q (w 0x87c29a82370502 0x2e60b0856c8093 0xb8420c841f00ce 0xabc2ad81d303b6) (w 0xa0c32b41db843e 0x94c01682dd0512 0xabc2ad81db043e 0x16dc0dc41eb843e)) (q (w 0xe9c03382c885bb 0x76c18a863f0832 0x2c410f82af0ab6 0x6560ca800a83b7) (w 0x143a164c59709c1 0x19f218ac5090662 0xbf40dc812706a2 0x14d411b828109b2))) (q (q (w 0x57428a80b100ce 0x10b42de82cf07b6 0x2c41648315043e 0xc5629e84fc8593) (w 0x15ec12886790725 0x5b40e181710d1e 0x8c40338535046e 0xc4c0f58393843e)) (q (w 0x1b42e683288a13 0xf7c2ad82530306 0x142427d853d855e 0xb241fd821f016e) (w 0xfec18983928a13 0x15b628482c905b2 0x152403385c50465 0x15b42848433042e)))) (q (q (q (w 0x7ac27e4509816e 0xb2405885090662 0x14140ed84fa83d7 0x76e164850903d6) (w 0xb241fd83310725 0x7ae0ed82d90162 0x58431c82a70ae9 0xcc14582b90122)) (q (w 0x70c140807100de 0x19c29a8237093e 0x10cc164821f03d6 0x4d415c403383b6) (w 0x127c024807100de 0xf4417b821f00ce 0xce019834b0093 0x76e26d833109b1))) (q (q (w 0x2c426e833509b1 0x155c28341eb8066 0xf0c1da84088517 0x69607f81a48593) (w 0x70c24f80970ae5 0xbdc29a821f046e 0x54c095439383d6 0xdd41ef80b70226)) (q (w 0x1bc27e835700da 0xccc024849f00e2 0x2c410f839309fe 0x19c0f582f70066) (w 0x14ec0d2812a8093 0x49c09281350226 0x5b41408611013a 0xcc10f8535046e)))))) (q (q (q (q (q (w 0x2dc1ef865507a2 0x18740c1857b00da 0x126024806703d6 0x69626e833309b5) (w 0xce01980b10092 0x1282024c1170249 0x7ae34c81270146 0x8fa17bc07104a5)) (q (w 0x5fe0bf8443003e 0xd5e274859709d9 0x14821bac3df06f1 0xde61e983f10976) (w 0xa9c0ae83770855 0x6e42ae82df09c2 0x5640b4439387be 0x10ae2c1815982ce))) (q (q (w 0x9540ec80290c81 0x48c1d681170a3e 0x3240a8449f826a 0x5461ad80c48193) (w 0x6521adc10303d5 0xf3408d84b90042 0x179c19340218796 0x17540a786b4832b)) (q (w 0xe9411185190246 0x14f42e78647075a 0x78c16f44bb855e 0x16f430d82a70226) (w 0x1b425d84ed07e2 0xcc27180970102 0xa6c15181b883c7 0x63e1ba818f09d3)))) (q (q (q (w 0xa0426b855d09c1 0x78c05b818e86eb 0x4042f64505816e 0x135a283c16b010e) (w 0x2742838509812e 0x4d405b8521824e 0x106c28145058a0a 0x1b4040809702c2)) (q (w 0xd742c580ff0776 0xb241f183270972 0x2dc1ef83750812 0x135c04b83928a93) (w 0x10240e682810536 0x78c2a483f10a72 0x73605b8521016e 0x2dc0e681350a41))) (q (q (w 0x78e0828582839b 0x13820e6c5050399 0xe4e05b80970976 0x135a282c6690a0d) (w 0x130a1c9c42d0726 0x31425f810f0132 0x49405a809d0152 0x186c08983cb0232)) (q (w 0xfc420880b706ae 0x384274840c8153 0x2d41bb809d018a 0xf2c08c83c1024a) (w 0x186c1f880b70226 0x4d428240b5816e 0x1b401b80a9016a 0x2dc04b8081010e))))) (q (q (q (q (w 0x110a054c03309ae 0x2d617a80ab8156 0x7341c980a9086d 0x14c41e085228153) (w 0x146420c814b06ba 0xf7c157853d074a 0x2040e884ec81c3 0xf4c27180970976)) (q (w 0x2dc01980a90772 0x2dc0c784d28153 0x63e14f84d28233 0x12e407f81190b15) (w 0x102416483bb064e 0x3fe0c780b707be 0x12e404e81ef02a1 0x44c1e583c1024a))) (q (q (w 0x11ec1824119816e 0x10ac22380110026 0x136427084dd066a 0x10cc01b8119087a) (w 0x141409a813d01fe 0x21c036806f00e2 0x54605b80330102 0xa9c175819d05d9)) (q (w 0x1b425c818304ae 0xcc0c780ff0592 0x6761e185f681ff 0x162c20d863109d9) (w 0x67419384b906ba 0xf7c09580bb0296 0xe5c07d419d816e 0x60c06282ed0a62)))) (q (q (q (w 0x147c12a8037054e 0x67207dc3ad0106 0xe9c04e80fb00da 0x4d409181270226) (w 0xcc05b818f01fe 0xc0c0e2864281f7 0x4742ba812f060a 0x168207fc3a70756)) (q (w 0xd94188864d0c7e 0x18dc33c844108da 0x1bc34c813701fe 0xd6c0b240ff80e2) (w 0xcd407fc07101fe 0x6520cec4c9099a 0x39420680510786 0x2dc1ef80c501ce))) (q (q (w 0x54c0228051821e 0x13840a580bb033a 0x2dc1ef812b087a 0x54c02884c081cb) (w 0x2ec0728083006e 0xf7c05b818f0256 0x10c00540518066 0x46c08c803101cb)) (q (w 0x3fa073c3df0796 0x137426c841b0712 0x31401b808309c2 0x5941d3809d0202) (w 0x52c09a8123024e 0x2dc095843d00a2 0x13a028c0e707be 0x2341ac820f039e))))))) (q (q (q (q (q (q (w 0xfd4099840d0112 0x11c00e80c4809f 0x10402780d10216 0x2dc00580b50982) (w 0x63c269807500f2 0x2c006849f0252 0x1e403a8083006e 0xc4c019805100da)) (q (w 0x24c07d843301ce 0x2a410a81510122 0x341e984d2801b 0x1ac40f5400d8066) (w 0x53c0b081ea803b 0x59c0f1816a8083 0x13e0098304808f 0xd442d483c50bf1))) (q (q (w 0x11c06386b080a3 0xfc01a40478856 0x2dc070403580f2 0x2a608a8122811b) (w 0x9ac0bd82190359 0x3861a3852e818f 0x4f409380d502d5 0x3ee13581ca81cf)) (q (w 0x3ec07fc26b0c19 0x16c14f863b053e 0x912080c2a7001a 0x1912085c4b90336) (w 0x135a087c3c90482 0x125c19641018202 0x17641e183c707c6 0x16c07d411987c6)))) (q (q (q (w 0x3402d829f01fe 0x1b4070825681f7 0x46420283530466 0xf4c14f80fb016e) (w 0xcc269810109ae 0xd424940e1811a 0x10dc208805b04d6 0xd600680e10822)) (q (w 0xd407dc03309a5 0xd421984d6806b 0x8201ac08d01c2 0x186c1e583cd0216) (w 0xd42704021816e 0x87435280f6806b 0x2c0be82450c8a 0x84036807500f2))) (q (q (w 0x861e9805b0626 0x6e41bb82d70af9 0xfc4010829b0546 0x3607d800d006a) (w 0xacc010c22304a5 0x5ec30b8600806b 0x8f203ac3d30696 0x1e61e9829b0452)) (q (w 0x79c1a980df0739 0x37e1d6855a811b 0xf6c15d808d0841 0x9ac104408d86e6) (w 0xdf421340e1853e 0x1aa07bc0cb0262 0xb6c325410180aa 0x16aa08cc3ad0217))))) (q (q (q (q (w 0x5ac0f5851b023e 0x52c059812a8237 0x4a63248294823f 0x4ce1b0818504c1) (w 0x1a820a8c2af09c1 0x71c0944161854e 0x1742254129871a 0x4a4171418f80c6)) (q (w 0xc5c2f883ec8253 0x5ec0d340ad815a 0x5ac08e81e4832b 0xc6a08ec38b070a) (w 0x113a0cdc3a90496 0x204042822500c6 0x67612b818704a6 0x20411180630b95))) (q (q (w 0x72e32382df04a6 0x167428a82cf0371 0x149c09a85650296 0xf6c1e9842d0bca) (w 0x7ec01481ca8297 0xb840ce808504ae 0x39601f80e48397 0xea411185c70c5d)) (q (w 0xa040a584dc839b 0x88c317414b85be 0x4741d741cf84a2 0x130208ec2f30c4e) (w 0x47426c8195008a 0x5743178275015a 0xcc1fd8183049a 0xf4c1f8809903ee)))) (q (q (q (w 0x191c0e7806d03f2 0xf4c04c819d03f2 0xfec01982e105be 0x13a04cc14b07e2) (w 0x18f2027c57f0146 0x112c24184b10b82 0xc32056c2f3009e 0xd2c0bd81950186)) (q (w 0x1c405681f709b2 0x191c0e5806f0306 0x13741fd803305c2 0x9d41fc84e0815b) (w 0x144c12880ad0c5e 0x191c01983fb039a 0x136c04c82df05c2 0x11ec3534099801a))) (q (q (w 0x21c12786790022 0xab409440ad8102 0x119c056411d8552 0x18c02e8688815b) (w 0x167c08e40ad815a 0x2b60cd80ad0552 0x47626e81610131 0x47608e81510131)) (q (w 0xd741f882a70af9 0xcc04c811d015a 0x136c04c815107f6 0x76c04cc097001a) (w 0xa6c04681b8815b 0x10b430c85390bca 0x4aa046c34b07a6 0x2f61e583bd017a)))))) (q (q (q (q (q (w 0xf4c322862d0819 0xb641ba811d8786 0x123c184809d011a 0x2b41a583d302f6) (w 0x69404c408d801a 0x142046c00d011a 0x146135829f07a6 0x160c24c82470409)) (q (w 0xcf419d848d08de 0x1a1204cc38f0722 0x45c21f40ad8756 0x105405783af08c6) (w 0x6d407b40af8d0a 0x14ec1bc82cb097a 0xa7c1e983f1085e 0x19ac082857881ef))) (q (q (w 0x162431f81870c96 0x5341af832f0266 0xe9c0854105829e 0x16241308419030e) (w 0x462085c14f029a 0xc6412b82510c6a 0x192c03186988233 0x9840cd8187015e)) (q (w 0x53417984170b12 0x24c04340af829e 0x4ae04684d68253 0xb6c31a806f0aa9) (w 0x173c2ba854b06d2 0x4ce2ba866d083e 0x9ac028821705b9 0x146095843301c2)))) (q (q (q (w 0x147c11282db0939 0x71408d40e184a6 0x28403f83050b56 0xebc2c186b1003a) (w 0x384037824d088e 0x104c08c831f030e 0x53c0a682f30216 0x13c0318040803b)) (q (w 0x1c40c382568083 0x4ac07b84e0809f 0x13c020406f80a2 0x41417980af003a) (w 0x2642e1864a803b 0x17740c383a705b6 0xd7c197851d0b12 0x4cc15a82b309ba))) (q (q (w 0x136404683fb003a 0x76028828b00de 0x8ac07282110359 0x9ac0bd804d00f2) (w 0x136c00e812b053e 0x7bc1be401d801a 0xeec13180fd0646 0xf6c2128427078a)) (q (w 0x1462a882368083 0xba2037c337028d 0x14a203cc2bf052e 0x12da03fc5ef03aa) (w 0x74269408d885e 0x13d2050c0330133 0x2240a240af898e 0xa64204840501d2))))) (q (q (q (q (w 0x85c057408987e6 0x4d4044822d098a 0x24405083f30812 0xa6417382eb0136) (w 0x22c12e84d48113 0x2241d883b704fe 0xa6417583f30142 0xeb408b82b88113)) (q (w 0x9a40c682588117 0x6c00540a18582 0x9a416085f2815f 0x384229825a81c3) (w 0x1f403b800a81c3 0x214007808080ef 0x1f614281b2801f 0x2140138029063d))) (q (q (w 0x12c41a440f78c6a 0x7fc2d2410588e6 0xe9c037830c8217 0x4fc0938123013a) (w 0xcc00e84e280df 0x46e0e386508233 0x100a095c525056d 0x5b417f823f0502)) (q (w 0x51611082368267 0x17ac18d406180c2 0x1ec30d414b863a 0x41c049816a82c3) (w 0x88c15982f6830f 0x19c02e8291088e 0x20a0c6c49100c6 0x194223419b804e)))) (q (q (q (w 0x10bc044405f80be 0xbcc34285e88113 0x6b61ea847c833b 0x5aa0dac28d05c5) (w 0x2a06ec0dd01ae 0x172200fc01f00b2 0xd5423040598862 0xb342f1825e8397)) (q (w 0x1ec11386090b72 0x1e003806a839b 0x8fa0e7c34d0d45 0xe5420441a18342) (w 0xf242ff83c5081a 0x3f419441d1876e 0xdfc1ee819305ea 0xbc32540fd86f6))) (q (q (w 0x236161808c805f 0xdcc16883d90b75 0xfc0c8819483b7 0x1e00480068323) (w 0x1612004c42d0bc9 0x1dc29541958a86 0x74c03f407782fa 0xed41d885de80ff)) (q (w 0x8e41d6812482fb 0x8a4003824283c7 0x77c13884b283cb 0x107420d80ef070e) (w 0xf940a381c702ca 0x17ea0b2c13f0a9a 0xb141fe41df87aa 0x22615e808883cf))))))))) (q (q (q (q (q (q (q (q (w 0x176a0f5c26b0a65 0x17402441f987c2 0x3de19880f68093 0x70c04185930af5) (w 0x7ee29a821f046e 0x145c00181d908fd 0x137a0fdc57b03f6 0x1c40fd42058066)) (q (w 0x14d40e182fd0116 0x15841f381270246 0x814058813f00ce 0x5e60bc81ce8117) (w 0x73e0a383430b05 0xf0c2b480f9064d 0x7427340f987ae 0x4141c641fb8066))) (q (q (w 0x75c0ea852c840b 0x3c407a832083af 0x8a414b804c81e3 0x3d604a84ce809b) (w 0xaa40d9859f0369 0x18ea0d9c677055a 0x53c22241b58862 0x1ec16a85b88413)) (q (w 0x3bc190420f87b6 0x3c6078816901d6 0x85614c82a10371 0x13aa10ec2bd058d) (w 0x135210fc4f70116 0x71425740fb81f6 0x89614e853e838b 0x8920e6c2670399)))) (q (q (q (w 0x36c093422584d6 0x8b60a18665044f 0x13ba0fdc1fb09e5 0xf840e641198232) (w 0x906146858c839b 0x11a121c1370815 0xce42ac42458556 0xdbc0cb8530848f)) (q (w 0x861548020832f 0xce42b78133048d 0xc6018815a8267 0x4aa00dc2110035) (w 0xb340dc412b87d6 0x9ac10882e882b7 0xbec2b84247809a 0x92e03383ab0752))) (q (q (w 0x18a2126c13f0b01 0x35435642418482 0x4f406e816b028e 0x37604b808081ab) (w 0x5c60b885470c6d 0x4e009801103c5 0x93e0348363024d 0x13da129c2690bc1)) (q (w 0x956275850103ce 0x10040a381c70689 0x175422a4257827e 0x97632e84c084b7) (w 0x7dc10b821b09ae 0x97e140817b0346 0x180400f83df03bd 0x5e4152822904f6))))) (q (q (q (q (w 0x740db81990c0a 0xb6412f83d50492 0x13a403784de803f 0x189402d861502f6) (w 0x46200fc01f09aa 0x7c26b4179853e 0x23e172808e836f 0x7b40f881ef073e)) (q (w 0x40402b81b90182 0xc3c300801900d6 0x13410b817b077e 0x6e200cc4a9053a) (w 0x21a0efc2f5064a 0x85c04782ef0122 0x15c02a805b006e 0x7c42fa800b0c1e))) (q (q (w 0xa7400c81df0332 0x97c0db84a9009a 0x660db84a90086 0x64026c1e709ad) (w 0x12a41524019803e 0x1d41e4803f0b32 0x6400381e50c02 0x1aa003c17b07aa)) (q (w 0x8fc1e4822b02fe 0x5ec1ea8007047a 0x2c1058190800f 0x97200cc22b0372) (w 0x54426a401f8502 0x18ac02d806e80af 0x5ec10d81f7003e 0x1ae14d81b8803f)))) (q (q (q (w 0x3d400e80950989 0xc2404e811c80eb 0x5ec1ea834b091e 0x7dc171828109be) (w 0x99c10d801f00ea 0x8a40dc401f800e 0x1d400f84d680eb 0x1c13582130416)) (q (w 0x1c13584d6803f 0x69c0f6858480eb 0x2ac00c408f86e6 0x34200cc2290b32) (w 0xb5c0fa81570096 0x7cc035404b86e6 0x38c21686190732 0x1ae0bd834b0012))) (q (q (w 0x9f40ca80cd0aed 0x2560aa83f704f2 0x99c055c01d09a9 0xe040d340cd800e) (w 0xe841cc80c1021a 0xe406740c1886a 0x3c16f81d5040e 0x8402482e3010a)) (q (w 0x6e40dd84d5012e 0x2f41cd806d06e6 0x3040aa8095017e 0xc24351830d013a) (w 0x9ac133838307aa 0x5ec1a78281003e 0x3e0038075019a 0x482010c27b0549)))))) (q (q (q (q (q (w 0xf541e78113092a 0x8ec04e8021060e 0x9ac066800f069a 0x157427b4021800e) (w 0x841ed84e1089a 0x334003828104ce 0x86007833700ea 0x6e4047819f0095)) (q (w 0xb7a01cc3c3012a 0x99c01c809700ae 0x8418784290502 0xd3c066800f069a) (w 0x1d400f800702f6 0x16c0bd806e801f 0x7c03584de8043 0x37c09240218042))) (q (q (w 0x69a01cc4d50306 0x16c00f80390186 0x138404e800704ce 0x7e0bd80750042) (w 0x8b412040398852 0x19ec27084db089a 0xc3419b84df09aa 0xe417a801f091e)) (q (w 0x99c0bd805b0042 0x18aa003c075000e 0xf5400386450032 0x6d2003c00f02f6) (w 0x4e412d400f8596 0x5ac146828501ae 0x15340a3809704da 0xb9a00cc3e5027e)))) (q (q (q (w 0x4dc054401f8422 0xe60a7869e8043 0xc2c0b6809d03c5 0x1a0a025c0670612) (w 0x5c202bc5b301d6 0x22400f406980d2 0x7e13482c3085e 0xfc41d980cb0811)) (q (w 0x19d40a7864280d7 0xd7c305867f037e 0x772037c3e50682 0x1d60eb8367056a) (w 0xce276803309f1 0x23e03980030079 0x2561f8842f0809 0x4aa058c3330161))) (q (q (w 0x71c17140bd8382 0x15e0778056817f 0x1d2060c3e504d9 0x1940094075830a) (w 0x19617980f68027 0x18c04180110249 0x30e1d6856a8023 0x32e11c81c302e9)) (q (w 0x33631a80270cb1 0x17e02f8145088d 0x33e124800d03f5 0x48c00ac0150149) (w 0x11a409d81150cde 0xc405740d188b2 0x126c17a80fd03d2 0x20a018c19307ba))))) (q (q (q (q (w 0x8fa014c029005a 0x6e4005827900aa 0x84c105803f0086 0x138a005c1a30352) (w 0xb602d80670c4a 0x14da01fc13b0151 0x13fa02ac14f06d2 0x13f418a8333000e)) (q (w 0x29e05380c48153 0xdb402c856301f1 0x57403d804080b3 0x116c256404185aa) (w 0x9cc34540af814a 0x2be0578256818b 0x3c41c881d308fd 0x35e064815f033a))) (q (q (w 0x10206fc1070405 0x35c0ac40418872 0x48c11c828308a2 0x45c1108145007a) (w 0x941ae800501be 0x90c2be85ad0026 0x142426d808701ce 0xfc403380dd09ba)) (q (w 0x92420882d50082 0x101c06c404189ae 0x184c2da84de81af 0x36c0e240dd85aa) (w 0x10406e84d681bf 0xa2400b80d68083 0x88400bc2370472 0x4c06180050ae2)))) (q (q (q (w 0xcc40438081004a 0xb540ae85bf0a1a 0x69404b80670c26 0x37c2cd40d78492) (w 0x4fc143824f024e 0xb540ae85bf0a02 0x19c199833109fe 0x10602080d709fa)) (q (w 0x28414080670ccd 0x7e1ec808d003e 0xa3c06d82ff0d65 0xa1c12781270b36) (w 0x137c033813f0ac2 0x85200fc01f011b 0x10c42fe808d03b6 0x7e020801f0586))) (q (q (w 0x10601f83ef050d 0x3241f480af0cdd 0x424100804100c6 0x59c07680d108ea) (w 0x4fc04b80d50cbe 0x7e00f84d28083 0x7c046c08b09a9 0x48c05680c8803f)) (q (w 0x7c26940a1807e 0x1940c480f2803f 0x5bc252406585e6 0x5e2a78016815b) (w 0x2dc25c83cb02c1 0x7e046801f0326 0x1642b181550845 0x10c41b683d7042e))))))) (q (q (q (q (q (q (w 0xfc19c801480b3 0x117c239867b0cde 0x197c0d980d50206 0x134a00ac13f012e) (w 0x4ec2d8408d803e 0x346107808c815f 0x10c0e481010341 0x64c29581a90346)) (q (w 0x107a06bc17704ce 0x12a05cc4190172 0x29a025c2f50696 0x46c1ff40438086) (w 0x8ca053c3e50a9a 0x43c19340db816e 0xdb405b832b02fa 0xddc2af40dd87b6))) (q (q (w 0x38e1f5848c81bf 0x136203cc0790371 0x1432075c4db0caa 0x2ac26f40ef83f6) (w 0x102c301812681e3 0xc6c017831c81eb 0x19c13284ec805f 0xe1c01740f780b6)) (q (w 0xeac05086610206 0x136c0d684d88143 0x2742c883ff066e 0x4fc0918127074e) (w 0x4fc0c384c0813b 0x143c06884f281f3 0x12e1e8804a81fb 0x40628880d109ed)))) (q (q (q (w 0x8cc27d80b50165 0x160c05b80d30282 0x640c684fd09c6 0x4fc2a681c702ca) (w 0x198a059c3e5028e 0x193a02bc057029e 0x34407b40b583ce 0x50c113826e81ef)) (q (w 0x132c24d84c88213 0xd74075410d898a 0x43e012808681d7 0x202089c2f90249) (w 0xeac11a410f821e 0xcec0de838c822b 0x6ac11780e48237 0x122c10882c504b2))) (q (q (w 0x3960c983dd04d2 0x204043810f011d 0x4761f5859e811f 0x41412285a30719) (w 0xe32082c67508e6 0x3ac08281ff017e 0x2dc2a284d4817f 0x4161ae80eb89b6)) (q (w 0x91420c811d05c1 0x41433a810b08e6 0x94a05fc097017e 0x13c427d848b0422) (w 0x114086410b8caa 0x7f4071410b8216 0xe4406c833b0226 0xec08b8053071e))))) (q (q (q (q (w 0x11440478073020e 0x43c04380810892 0x5e412340e388b6 0x134c23c84f109de) (w 0x754102410d84aa 0x43413b82b7035e 0x11e426a410d854e 0x58c028411389a6)) (q (w 0x9dc24682930d0e 0x434089824b015a 0x38c04880b9054e 0x11b425184ab020a) (w 0x136c010847308e2 0x5243494051817e 0x2b620f813502be 0xcdc2028493086d))) (q (q (w 0x29408d81730602 0xf8c1d180ad0242 0x107c20c84e90a82 0x134c15381f307a6) (w 0x10441c182550226 0x11dc011845b06ba 0x11a42368483088e 0xd7433a847308e2)) (q (w 0x19c031805d01d6 0x2fc26d805100b6 0x138406884d48047 0x134c0e684d480a3) (w 0x7c27040a58202 0x8c052801f8462 0x4bc33180bc8047 0xe40a783910d0e)))) (q (q (q (w 0x144081831106ca 0x2ec30340238046 0x1ec29882b10796 0x13d40c980b7096a) (w 0xa042d340398a16 0xa9c04082df00b6 0x296295847900da 0x7440d3863304c5)) (q (w 0x8e4140813502da 0x45c02980610246 0xdc009806d000a 0x19c0438081021e) (w 0x1860c980a509a6 0xac408881cb02b5 0x2dc03d80db032e 0xf840c98061086a))) (q (q (w 0xe426d84d505b2 0x13fa030c411012e 0x107a036c4f501ca 0x10c1ae82a7023e) (w 0x151415883cb0222 0x2dc25c807b01b6 0x1354036819307ba 0x144011806109b6)) (q (w 0x12402980168047 0x940098005022e 0xb3406b81b8802f 0x1392021c47905a6) (w 0x5c04340618c3a 0x134c04b8067081e 0x136c0118043002f 0x154c2c380308087)))))) (q (q (q (q (q (w 0x64c06881e704ce 0x115c10481688063 0xf406180d9020e 0x21c22880250026) (w 0x90c03380470102 0x2dc03d82b0807b 0x42c1ae80b9054e 0x184033803d0126)) (q (w 0x64c1c183350062 0xc403b800a807b 0x64c295847904ce 0xc606880388017) (w 0x1402480530a9d 0x19c0408087004a 0x6c0c0403980d2 0x122c34884330b1e))) (q (q (w 0xe404884d704d2 0xc4269804b09b2 0xf426f800b0326 0x2e01184db0086) (w 0xdc022812909a1 0x3dc245821104a6 0x3f408080430a06 0x2e26a80d10016)) (q (w 0x92406780f1043d 0x54c0fc400b8016 0x64c05b84b90796 0x2e00584db01a6) (w 0x2c077800d09a9 0x171c032400b89be 0xec08b80d905e6 0x116c232808f00e6)))) (q (q (q (w 0x11b42288449090e 0x204043810f08e2 0x193c04b802101ce 0x2c0e6824900ae) (w 0x138412481cd002e 0x2ac07d400d81a2 0xca006c00d002f 0x4b42b8401b811a)) (q (w 0x32a011c0670186 0x10ec240805f00a6 0x19c011845708ba 0xa406685948047) (w 0xd9c0c4403180ce 0xeac017c02f01e6 0xc00080730022 0x118c23884870892))) (q (q (w 0xc7a000c02108d2 0xe014802b0336 0x3641d58117088e 0x11c422284570002) (w 0x113c04140018042 0x45c04f8003000a 0x24c09181270756 0x600080e7027a)) (q (w 0x118c2388487005d 0x924000400388d2 0x4601684fa800b 0x16c008826509a5) (w 0x9c2ca4005800a 0xc2e980290106 0xbcc12480210d32 0x2d402684e28023))))) (q (q (q (q (w 0x2c00680050022 0xadc24284a6800b 0xfac18d81d90296 0x53c20d841f0746) (w 0x1a64001401186d2 0x90c00082f30062 0x4400280670003 0xe005800d0492)) (q (w 0x2002c09909a9 0x1404580670022 0x6005800d0006 0x134a001c0a909c5) (w 0x34189800303ce 0x8a001c00b0002 0x2040438013004a 0x854178400580ce))) (q (q (w 0x1374219821701c2 0x1404884d704d2 0xcc4006800300ce 0x5c00580010666) (w 0x140c0f384ec8003 0x4c4035400381a2 0x87400481eb077e 0x10bc074821105ce)) (q (w 0x13e404a853b0112 0x741e9817904d6 0x7c001801b0232 0x2c00680010626) (w 0xe00c800189be 0x234276400580a2 0x5406e84dc8013 0x2bc14084db09c2)))) (q (q (q (w 0x3b4064803f00b6 0x197c04b80d50ace 0x140458009027e 0x1f2001c0010006) (w 0x1fc170400b851a 0xdc4042400d855a 0x63c34486790752 0xa34142800b08d6)) (q (w 0x2e006805d00c6 0x5400583310081 0x32401f80af012e 0x159c32f80d501da) (w 0x1400c813f012e 0x62a001c0010006 0x88c01a825100e2 0x3d2002c1b10566))) (q (q (w 0x141488067049e 0xd0419f84870922 0x15342d7866503c2 0x2e09f83e50182) (w 0x37c10c809b00f1 0x138426d80f9016e 0x272006c22504d6 0x22c004800d00b6)) (q (w 0x1ba005c00b09ae 0x114063400d8666 0x16c09980f909b2 0x284091401184d6) (w 0x4fc14380210212 0x4426b40138666 0x2c400680090026 0x2e09f800b0666)))))))) (q (q (q (q (w 0x13640b2818d039d 0x71c14083e501fe 0x16c09f854d0cca 0xa42006c08b09a6) (w 0x11cc24484a3000a 0x22c00680210212 0x153433281c70182 0x19c0594005827e)) (q (w 0xeb4346836a801b 0x3408481230c86 0xf9427f8165029a 0x153433281c70182) (w 0x160058005027e 0x138426d805909b9 0xc005800509ae 0x45406240058002))) (q (q (w 0x136405382f30662 0x9ac07f823f02da 0x134c02d8281027e 0x22c09f854d00ea) (w 0xacc02784a0801b 0x49c1f780a308aa 0x1d402a80210212 0x4fc2a68665038e)) (q (w 0x4400684d68023 0xa5c0da400d8016 0x138410682cb0372 0x16c11284dd000e) (w 0x1e045800907f6 0xa04270800f09b9 0x22c0048007049a 0x2c002800d09ae)))) (q (w 0x1352002c0010006 0x19c003c4d303ce 0x2600184d7000a 0x49c17f80c101e9) (w 0x93c08482870b36 0x240028007027e 0x14400184d70002 0xa)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2430311 : (runProg 5 (evenMask 217) (s2430311,get4 s2430311 0) p2430311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h92 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u90 := (R u92 (R u91 (R u84 Z1422 84) 91) 92)
  have u96 := (R u92 (R u91 (R u84 Z1425 84) 91) 92)
  have u124 := (R u92 (R u91 (R u84 Z1429 84) 91) 92)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u26 := (R (R (R Z3944 u14 14) u78 78) u90 90)
  have u32 := (R (R (R Z3946 u14 14) u78 78) u96 96)
  have u60 := (R (R (R Z3958 u14 14) u78 78) u124 124)
  have good : Claims4 f s2430311 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2026,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z3 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2329,Z3639,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1182,(R (R Z2562 u58 58) u178 178),Z4139,Z1182⟩,⟨(R Z1763 u97 97),(R Z2858 u117 117),(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z2074 57),Z3258,(R u65 Z70 65)⟩,⟨(R u26 Z901 26),Z2369,Z3747,(R u26 Z901 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1857 100),(R Z2911 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩⟩,⟨⟨(R u84 Z179 84),Z2166,Z3321,(R u84 Z179 84)⟩,⟨(R u84 Z1027 84),Z2413,(R (R Z3896 u14 14) u78 78),(R u84 Z1027 84)⟩,⟨(R u32 Z1515 32),Z2768,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u37 Z1908 37),(R u121 Z2938 121),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u26 Z469 26),Z2221,Z3498,(R u26 Z469 26)⟩,⟨(R u85 Z1106 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3960 u14 14) u78 78),(R u85 Z1106 85)⟩,⟨(R u32 Z1609 32),Z2812,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u37 Z1973 37),(R u121 (R u91 Z3041 91) 121),(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z2042 100),Z3207,(R u65 Z25 65)⟩,⟨(R u79 Z660 79),Z2340,Z3651,(R u79 Z660 79)⟩,⟨(R Z1205 u20 20),(R Z2588 u116 116),Z4147,(R Z1205 u20 20)⟩,⟨(R (R Z1787 u33 33) u36 36),Z2866,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z2096 121),Z3262,(R u1 Z92 1)⟩,⟨(R u84 Z922 84),Z2383,Z3756,(R u84 Z922 84)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R Z2644 u116 116),(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨(R (R u100 Z1868 100) u116 116),(R u57 Z2926 57),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z2170,Z3326,(R u79 Z343 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u79 Z2417 79),Z3910,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z2778 u53 53),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u101 Z1933 101),(R u121 Z2942 121),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u26 Z479 26),(R u100 Z2254 100),Z3517,(R u26 Z479 26)⟩,⟨(R u85 Z1111 85),Z2483,Z4120,(R u85 Z1111 85)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2824,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩,⟨(R u101 Z1987 101),(R u57 Z3112 57),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z2048 100),Z3211,(R u1 Z38 1)⟩,⟨Z777,(R Z2351 u14 14),Z3666,Z777⟩,⟨(R u84 Z1221 84),(R Z2593 u116 116),Z4167,(R u84 Z1221 84)⟩,⟨(R u100 Z1798 100),(R (R Z2884 u64 64) u184 184),(R u100 Z1798 100),(R u100 Z1798 100)⟩⟩,⟨⟨(R u65 Z117 65),Z2117,Z3298,(R u65 Z117 65)⟩,⟨(R (R (R Z960 u17 17) u20 20) u27 27),Z2390,Z3817,(R (R (R Z960 u17 17) u20 20) u27 27)⟩,⟨(R u85 Z1475 85),(R u60 Z2649 60),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z1879 37),(R u121 Z2930 121),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨Z405,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3357,Z405⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2425,Z3917,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1579 u15 15) u27 27),Z2793,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z1958,(R u121 Z2977 121),Z1958,Z1958⟩⟩,⟨⟨(R u12 Z521 12),(R u37 Z2278 37),Z3524,(R u12 Z521 12)⟩,⟨(R u21 Z1140 21),Z2487,Z4125,(R u21 Z1140 21)⟩,⟨Z1732,Z2839,Z1732,Z1732⟩,⟨(R u101 Z1997 101),(R u121 Z3132 121),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u100 Z2055 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z64 65)⟩,⟨(R u32 Z797 32),Z2358,Z3690,(R u32 Z797 32)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2613,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z1817 u97 97),(R Z2906 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3316 u96 96) u124 124),(R u12 Z146 12)⟩,⟨(R u84 Z972 84),(R Z2406 u15 15),Z3854,(R u84 Z972 84)⟩,⟨(R u32 Z1504 32),Z2764,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2934 121),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u65 Z440 65),Z2217,Z3489,(R u65 Z440 65)⟩,⟨(R u21 Z1081 21),Z2435,(R (R Z3953 u14 14) u78 78),(R u21 Z1081 21)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z2802 u117 117),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u37 Z1969 37),(R u121 Z3037 121),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R u101 Z2304 101),Z3610,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u85 Z1156 85),Z2548,Z4132,(R u85 Z1156 85)⟩,⟨(R u100 Z1750 100),Z2850,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2019,(R u121 Z3144 121),Z2019,Z2019⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2031,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z5 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2330,Z3641,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1191 32),(R (R Z2563 u58 58) u178 178),Z4140,(R u32 Z1191 32)⟩,⟨Z1765,Z2859,Z1765,Z1765⟩⟩,⟨⟨Z88,(R u57 Z2076 57),Z3259,Z88⟩,⟨(R u26 Z903 26),Z2372,Z3749,(R u26 Z903 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2639,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩,⟨(R (R u100 Z1865 100) u116 116),(R u57 Z2923 57),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z2167,Z3322,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2414,Z3907,(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u26 Z1518 26),Z2771,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u37 Z1910 37),(R u121 Z2939 121),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z2222,Z3500,(R u26 (R u12 Z473 12) 26)⟩,⟨(R u85 Z1107 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4115,(R u85 Z1107 85)⟩,⟨(R u32 Z1620 32),Z2813,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u37 Z1974 37),Z3105,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u100 Z2043 100),Z3208,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z751 79),Z2341,Z3661,(R u79 Z751 79)⟩,⟨(R u84 Z1214 84),(R Z2589 u116 116),Z4150,(R u84 Z1214 84)⟩,⟨(R (R Z1788 u33 33) u36 36),Z2869,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z2100 121),Z3263,(R u1 Z102 1)⟩,⟨(R u84 Z925 84),Z2385,Z3757,(R u84 Z925 84)⟩,⟨(R u91 Z1393 91),(R Z2645 u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u100 Z1869 100) u116 116),(R u57 Z2927 57),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨(R u79 Z346 79),Z2181,Z3327,(R u79 Z346 79)⟩,⟨(R u85 Z1060 85),(R u79 Z2418 79),Z3911,(R u85 Z1060 85)⟩,⟨Z1553,Z2790,Z1553,Z1553⟩,⟨(R u101 Z1937 101),(R u121 Z2943 121),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R u100 Z2260 100),Z3519,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u21 Z1130 21),Z2484,Z4122,(R u21 Z1130 21)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2829 u53 53),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩,⟨(R u101 Z1988 101),(R u57 Z3117 57),(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u100 Z2049 100),Z3226,(R u1 Z39 1)⟩,⟨(R u32 (R u12 Z794 12) 32),(R Z2353 u14 14),Z3668,(R u32 (R u12 Z794 12) 32)⟩,⟨Z1235,Z2594,Z1235,Z1235⟩,⟨(R u100 Z1799 100),(R (R Z2885 u64 64) u184 184),(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨(R u65 Z118 65),Z2135,Z3304,(R u65 Z118 65)⟩,⟨(R u84 Z968 84),Z2394,Z3820,(R u84 Z968 84)⟩,⟨Z1496,(R u60 Z2652 60),Z1496,Z1496⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2931 121),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3427,(R u1 Z421 1)⟩,⟨Z1076,(R u79 Z2426 79),(R (R Z3950 u14 14) u78 78),Z1076⟩,⟨(R u91 (R u79 Z1591 79) 91),Z2794,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u37 Z1959 37),(R u121 Z2978 121),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),(R u37 Z2281 37),Z3525,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1142 21),(R u57 Z2490 57),Z4126,(R u21 Z1142 21)⟩,⟨(R (R Z1734 u33 33) u36 36),Z2840,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u101 Z1998 101),(R u121 Z3137 121),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u100 Z2056 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z65 65)⟩,⟨(R u79 Z812 79),Z2361,Z3696,(R u79 Z812 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2615 u59 59) u179 179),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u100 Z1846 100),(R Z2908 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩⟩,⟨⟨(R u12 Z152 12),Z2144,Z3317,(R u12 Z152 12)⟩,⟨(R u91 Z980 91),Z2409,Z3866,(R u91 Z980 91)⟩,⟨(R u26 Z1507 26),Z2765,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z1905,(R u121 Z2935 121),Z1905,Z1905⟩⟩,⟨⟨Z459,Z2218,Z3491,Z459⟩,⟨(R u21 Z1083 21),Z2439,(R (R Z3954 u14 14) u78 78),(R u21 Z1083 21)⟩,⟨(R u91 Z1597 91),(R Z2804 u117 117),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z1970 37),(R u121 (R u91 Z3038 91) 121),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R u101 Z2310 101),Z3613,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u85 Z1159 85),Z2551,Z4133,(R u85 Z1159 85)⟩,⟨(R u100 Z1752 100),(R Z2853 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2020,Z3158,Z2020,Z2020⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z2033 u36 36),Z3205,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2332,Z3645,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1197 32),(R (R Z2565 u58 58) u178 178),Z4141,(R u32 Z1197 32)⟩,⟨Z1782,Z2862,Z1782,Z1782⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z2080 57),Z3260,(R u1 Z90 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R Z2379 u78 78),Z3752,(R (R Z906 u17 17) u20 20)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2641 u116 116),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u100 Z1866 100),(R u57 Z2924 57),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z2168,Z3323,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1038 84) u116 116),(R u79 Z2415 79),Z3908,(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z2776 u53 53),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u37 Z1911 37),(R u121 Z2940 121),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u12 Z474 12),Z2250,Z3501,(R u12 Z474 12)⟩,⟨(R u85 Z1108 85),Z2477,Z4116,(R u85 Z1108 85)⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2815,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩,⟨(R Z1983 u167 167),(R u57 Z3106 57),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩⟩,⟨⟨⟨Z35,Z2045,Z3209,Z35⟩,⟨(R u79 Z761 79),Z2343,Z3663,(R u79 Z761 79)⟩,⟨(R u84 Z1215 84),(R Z2590 u116 116),Z4152,(R u84 Z1215 84)⟩,⟨(R u100 Z1796 100),(R (R Z2880 u64 64) u184 184),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z2102 121),Z3292,(R u1 Z103 1)⟩,⟨Z936,Z2387,Z3813,Z936⟩,⟨(R u21 Z1449 21),Z2646,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u100 Z1870 100) u116 116),(R u57 Z2928 57),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩⟩,⟨⟨Z400,Z2185,Z3328,Z400⟩,⟨(R u85 Z1062 85),(R u79 Z2421 79),Z3914,(R u85 Z1062 85)⟩,⟨(R u32 Z1557 32),Z2791,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u101 Z1939 101),(R u121 Z2944 121),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z512,(R (R Z2272 u76 76) u124 124),Z3521,Z512⟩,⟨(R u21 Z1131 21),Z2485,Z4123,(R u21 Z1131 21)⟩,⟨Z1712,Z2837,Z1712,Z1712⟩,⟨(R u101 Z1995 101),(R u57 Z3118 57),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2052,Z3227,(R u1 Z43 1)⟩,⟨(R u12 Z795 12),(R Z2354 u14 14),Z3670,(R u12 Z795 12)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2600,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u100 Z1801 100),Z2887,(R u100 Z1801 100),(R u100 Z1801 100)⟩⟩,⟨⟨Z139,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3313 u96 96) u124 124),Z139⟩,⟨(R u84 Z969 84),Z2399,Z3823,(R u84 Z969 84)⟩,⟨Z1500,(R u60 Z2658 60),Z1500,Z1500⟩,⟨(R u101 Z1889 101),(R u121 Z2932 121),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3428,(R u65 Z434 65)⟩,⟨(R u21 Z1077 21),(R u79 Z2427 79),(R (R Z3951 u14 14) u78 78),(R u21 Z1077 21)⟩,⟨(R u91 Z1592 91),Z2795,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z1960 37),(R u121 Z2980 121),(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R u37 Z2284 37),Z3546,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u21 Z1144 21),(R u121 Z2516 121),Z4129,(R u21 Z1144 21)⟩,⟨(R (R Z1735 u33 33) u36 36),Z2841,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨Z2009,(R u121 Z3138 121),Z2009,Z2009⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z67 65)⟩,⟨Z883,Z2366,Z3742,Z883⟩,⟨(R u26 Z1293 26),(R (R Z2616 u59 59) u179 179),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u100 Z1849 100),Z2909,(R u100 Z1849 100),(R u100 Z1849 100)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z2164,Z3318,(R (R Z164 u20 20) u36 36)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2411,Z3868,(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2766,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u37 Z1906 37),(R u121 Z2936 121),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),Z2219,Z3495,(R u26 (R u12 Z462 12) 26)⟩,⟨(R u21 Z1085 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3957 u14 14) u78 78),(R u21 Z1085 21)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z2806,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u37 Z1971 37),(R u121 Z3039 121),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u91 Z558 91),(R u101 Z2311 101),Z3632,(R u91 Z558 91)⟩,⟨(R u85 Z1168 85),Z2557,Z4134,(R u85 Z1168 85)⟩,⟨(R u100 Z1753 100),(R Z2855 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2021,(R (R (R Z3179 u58 58) u64 64) u190 190),Z2021,Z2021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2034 u36 36),Z3206,(R u65 Z19 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2335,Z3649,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1202 32),Z2574,Z4144,(R u32 Z1202 32)⟩,⟨Z1785,Z2863,Z1785,Z1785⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z2093 121),Z3261,(R u1 Z91 1)⟩,⟨(R u84 Z921 84),Z2382,Z3753,(R u84 Z921 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R Z2642 u116 116),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩,⟨(R (R u100 Z1867 100) u116 116),(R u57 Z2925 57),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z2169,Z3325,(R u79 Z334 79)⟩,⟨(R u21 Z1044 21),Z2416,Z3909,(R u21 Z1044 21)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z2777 u53 53),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u37 Z1913 37),(R u121 Z2941 121),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R u100 Z2251 100),Z3506,(R u26 (R u12 Z475 12) 26)⟩,⟨(R u85 Z1109 85),Z2482,Z4117,(R u85 Z1109 85)⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2823,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩,⟨(R u101 Z1986 101),(R u57 Z3111 57),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2046,Z3210,(R u1 Z37 1)⟩,⟨(R u79 Z772 79),Z2346,Z3665,(R u79 Z772 79)⟩,⟨(R u84 Z1220 84),(R Z2591 u116 116),Z4153,(R u84 Z1220 84)⟩,⟨(R u100 Z1797 100),(R (R Z2881 u64 64) u184 184),(R u100 Z1797 100),(R u100 Z1797 100)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z2106 121),Z3293,(R u1 Z104 1)⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),Z2388,Z3816,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u21 Z1456 21),Z2648,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z401,Z2188,Z3351,Z401⟩,⟨(R u85 Z1066 85),(R u79 Z2424 79),Z3916,(R u85 Z1066 85)⟩,⟨(R u32 Z1562 32),Z2792,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u101 Z1941 101),(R u121 Z2945 121),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u12 Z516 12),Z2276,Z3522,(R u12 Z516 12)⟩,⟨(R u21 Z1133 21),Z2486,Z4124,(R u21 Z1133 21)⟩,⟨Z1729,Z2838,Z1729,Z1729⟩,⟨(R u101 Z1996 101),(R Z3129 u53 53),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u100 Z2054 100),Z3231,(R u1 Z45 1)⟩,⟨(R u32 (R u12 Z796 12) 32),Z2356,Z3689,(R u32 (R u12 Z796 12) 32)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2610,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z1808,Z2895,Z1808,Z1808⟩⟩,⟨⟨Z141,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3315 u96 96) u124 124),Z141⟩,⟨(R u91 (R u84 Z971 84) 91),(R Z2404 u15 15),Z3825,(R u91 (R u84 Z971 84) 91)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2753,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u101 Z1895 101),(R u121 Z2933 121),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488,(R u65 Z437 65)⟩,⟨(R u21 Z1080 21),(R u79 Z2428 79),(R (R Z3952 u14 14) u78 78),(R u21 Z1080 21)⟩,⟨(R u79 Z1595 79),Z2797,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u37 Z1961 37),(R u121 Z3036 121),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u91 Z554 91),(R u37 Z2287 37),Z3608,(R u91 Z554 91)⟩,⟨(R Z1154 u151 151),Z2541,Z4131,(R Z1154 u151 151)⟩,⟨(R u100 Z1749 100),Z2849,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2011,(R u121 Z3143 121),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z69 65)⟩,⟨(R u26 Z900 26),Z2367,Z3746,(R u26 Z900 26)⟩,⟨(R u26 Z1296 26),(R (R Z2618 u59 59) u179 179),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u100 Z1853 100),(R Z2910 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z2165,Z3319,(R u100 (R u84 Z177 84) 100)⟩,⟨(R u92 (R u84 Z1026 84) 92),(R u79 Z2412 79),Z3872,(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z2767,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u37 Z1907 37),(R u121 Z2937 121),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u12 Z463 12),Z2220,Z3496,(R u12 Z463 12)⟩,⟨(R u85 Z1104 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3959 u14 14) u78 78),(R u85 Z1104 85)⟩,⟨(R u32 Z1608 32),Z2811,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u37 Z1972 37),(R u121 (R u91 Z3040 91) 121),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u12 Z566 12),Z2325,Z3635,(R u12 Z566 12)⟩,⟨(R u85 Z1170 85),Z2560,Z4137,(R u85 Z1170 85)⟩,⟨Z1758,(R Z2856 u117 117),Z1758,Z1758⟩,⟨Z2025,(R (R (R Z3180 u58 58) u64 64) u190 190),Z2025,Z2025⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2430311 ok2430311)
