import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2728273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255651) (lf 57349) (lf 57349)) (lf 99517413499013) (lf 35738289045536) (lf 598057)) (node (node (lf 40133852274697) (lf 1597512) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 6241755205) (lf 2056403)) (node (lf 12147925139) (lf 12550856883) (lf 1761367) (lf 3195139)) (node (lf 14832607387) (lf 16845889723) (lf 140202833862871) (lf 3342667))) (node (node (node (lf 106662426886276) (lf 11274838056) (lf 106662426886276) (lf 106662426886276)) (lf 100617059377319) (lf 680003) (lf 15906676941)) (node (node (lf 9731940485) (lf 17047249022) (lf 9731940485) (lf 9731940485)) (lf 4228243495) (lf 6375989319) (lf 8523833435)) (node (lf 47832447000599) (lf 846777897163571364) (lf 8255152219) (lf 3326229)) (node (lf 999903581619568790) (lf 12953559227) (lf 53332689952801) (lf 3309923))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 56630687948871) (lf 16040911055)) (node (node (lf 13892968591) (lf 125359358771296) (lf 13892968591) (lf 13892968591)) (lf 35737416622121) (lf 8781650092566125265038) (lf 68726725247036)) (node (lf 14429642899) (lf 135801968320663) (lf 1567320846287716428) (lf 3260711)) (node (lf 15100813465) (lf 1564735) (lf 15504023779) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 12214689846) (lf 13355786375) (lf 13355786375)) (lf 385059) (lf 647235) (lf 140753462198448)) (node (node (lf 10403094675) (lf 16913358972) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 1008921229322190992) (lf 9445881521099197104318)) (node (lf 828750302635278484) (lf 106115288604825) (lf 16980353229) (lf 3211583)) (node (lf 417827) (lf 140200686117047) (lf 61029808365607) (lf 98966247473176)))) (node (node (node (node (lf 155655) (lf 589859) (lf 155655) (lf 155655)) (lf 810742502202318980) (lf 106115691323553) (lf 909419)) (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 14832771277) (lf 1728691)) (node (lf 99516071190661) (lf 33538661834773) (lf 51682885648406) (lf 3293443)) (node (lf 990895282853200020) (lf 1548349) (lf 17114603743) (lf 3227987))) (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (lf 127005875314855) (lf 1728707) (lf 15906480301)) (node (node (lf 11610988677) (lf 15435874376) (lf 11610988677) (lf 11610988677)) (lf 7449600047) (lf 7449731087) (lf 16980598971)) (node (lf 10256777027746147745798) (lf 846777897163456660) (lf 14967087323) (lf 3277079)) (node (lf 35736342700049) (lf 16980091067) (lf 53332622835744) (lf 3244397))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 118211393151111) (lf 16040714415)) (node (node (lf 2951623176328392572936) (lf 138553498501216) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 35737416572945) (lf 53331750395977) (lf 1153060609606910140)) (node (lf 14429905047) (lf 9076626847213796245654) (lf 16980353243) (lf 3244331)) (node (lf 10805780625) (lf 69823350956087) (lf 59930162520101) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 1679555) (lf 140753327751344)) (node (lf 14161240211) (lf 12953460905) (lf 12470404365078690807826) (lf 141304359002337)) (node (lf 155037179535378) (lf 864792845495894168) (lf 53332690001999) (lf 3326271)) (node (lf 29139809902597) (lf 12819325111) (lf 131407143297191) (lf 13087473688)))) (node (node (node (node (lf 548883) (lf 15435874339) (lf 548883) (lf 548883)) (lf 1368103) (lf 9445602264933595545776) (lf 1958123)) (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 13758931085) (lf 17114783927)) (node (lf 1220741) (lf 32988906012692) (lf 999917328870719638) (lf 3293449)) (node (lf 10805797015) (lf 35738221977645) (lf 140202699579599) (lf 3277149))) (node (node (node (lf 2508919334607006007301) (lf 15771959336) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127005338427527) (lf 15369609413) (lf 9298226494919463764140)) (node (node (lf 1216014783430647814) (lf 17046683720) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819226791) (lf 16040730831) (lf 9372081034554964132026)) (node (lf 118207768879251) (lf 34088551858214) (lf 16846151899) (lf 3326241)) (node (lf 1297071879269580816) (lf 12953559213) (lf 1153045214564942032) (lf 3244399))) (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 101716168319113) (lf 1035941177349128326) (lf 140203773255855)) (node (node (lf 7674638256168252850316) (lf 15772450916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783081) (lf 12396576851988690042896) (lf 2089087)) (node (lf 13745439023113) (lf 101717107974313) (lf 16980386013) (lf 3178801)) (node (lf 15100813457) (lf 11732417495893935570990) (lf 129757741859012) (lf 123154966773776))) (node (node (node (lf 13745036271623) (lf 123158187999296) (lf 13745036271623) (lf 13745036271623)) (lf 1925295) (lf 1794255) (lf 811091)) (node (lf 29138736029701) (lf 3691421747) (lf 14698602707) (lf 141304358772929)) (node (lf 1794203) (lf 4094124083) (lf 69825364418639) (lf 3227975)) (node (lf 55528894275589) (lf 140200551833775) (lf 1108012517094375590) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 17046683683) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 9445602263833815416992) (lf 68726792429645)) (node (node (lf 756683911430455428) (lf 1925315) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 1695823) (lf 2056315)) (node (lf 30238247673875) (lf 103915996995749) (lf 9076798001593970114710) (lf 3178773)) (node (lf 10403111055) (lf 11658630518499585720364) (lf 9371954918371161194702) (lf 3293535))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 1035927981531652230) (lf 1630279) (lf 69826438094895)) (node (node (lf 11745239183) (lf 14362173526) (lf 11745239183) (lf 11745239183)) (lf 16040583343) (lf 13893165199) (lf 68726792364093)) (node (lf 100615582834823) (lf 105015777091735) (lf 1810525) (lf 3309861)) (node (lf 1581217) (lf 139100905971885) (lf 1153045214564843680) (lf 3252619))) (node (node (node (lf 2582715319200744800263) (lf 117659958689846) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 828759099802173576) (lf 5436416009) (lf 17248936145)) (node (node (lf 1543675923) (lf 15772467302) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 15101206733) (lf 69826371108926)) (node (lf 17593863946248) (lf 101717107875993) (lf 16980386013) (lf 3244349)) (node (lf 123708011454617) (lf 12953575611) (lf 129757741613220) (lf 138548129792016))) (node (node (node (lf 40133315338245) (lf 15772155968) (lf 40133315338245) (lf 40133315338245)) (lf 3288703013) (lf 1679437) (lf 2023651)) (node (lf 99516071190675) (lf 3691405331) (lf 14765670548) (lf 17248821441)) (node (lf 10403094669) (lf 12819341499) (lf 123710025195735) (lf 3195211)) (node (lf 125905692598437) (lf 1581121) (lf 843849) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 12885426211) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 35738154827808) (lf 1621351947657871400)) (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 7315497029) (lf 2056371)) (node (lf 10268876933) (lf 12282388627) (lf 52232641470487) (lf 3227907)) (node (lf 12684894357) (lf 12550824091) (lf 15101321431) (lf 3178833))) (node (node (node (lf 1089541) (lf 13087604776) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 811075) (lf 15906676909)) (node (node (lf 112709673787525) (lf 14362001480) (lf 112709673787525) (lf 112709673787525)) (lf 3154436111) (lf 7449731143) (lf 8523833403)) (node (lf 47832446984211) (lf 846777897163571348) (lf 6376087635) (lf 3162391)) (node (lf 999903581619568782) (lf 139101174472891) (lf 53332555735073) (lf 3228009))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 3288670217) (lf 56630687883271) (lf 16040911023)) (node (node (lf 927837190414786694) (lf 126458870415456) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622097) (lf 1712209) (lf 141304224653501)) (node (lf 118209782145171) (lf 7010591510958326464662) (lf 15101305051) (lf 3309863)) (node (lf 12953329809) (lf 35738356244535) (lf 1876069) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 15772074038) (lf 11208351879) (lf 11208351879)) (lf 876591) (lf 745551) (lf 130857723101360)) (node (node (lf 12013707411) (lf 17046683755) (lf 12013707411) (lf 12013707411)) (lf 12953460909) (lf 1728595) (lf 9445881518900173848766)) (node (lf 828746454143238280) (lf 864792845495992488) (lf 1826911) (lf 3244351)) (node (lf 811043) (lf 12953575599) (lf 56631493189671) (lf 100065759117336)))) (node (node (node (node (lf 286727) (lf 14362001443) (lf 286727) (lf 286727)) (lf 1026919682631073957) (lf 106115557171377) (lf 876643)) (node (node (lf 92918464454791) (lf 15301640259) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 15906513101) (lf 1126035161941164210)) (node (lf 10268876933) (lf 29140480991253) (lf 47834259308566) (lf 3326211)) (node (lf 990895282853200012) (lf 35738222026805) (lf 140202699612375) (lf 3277139))) (node (node (node (lf 2483200005) (lf 125355600674856) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 1859779) (lf 139104127590605)) (node (node (lf 13758472325) (lf 876616) (lf 13758472325) (lf 13758472325)) (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 17114816731)) (node (lf 10256777044238822162438) (lf 1499191) (lf 16846135515) (lf 3195163)) (node (lf 53328528744465) (lf 106115557138605) (lf 53332488618016) (lf 3309933))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 92919941079177) (lf 127007486173319) (lf 140203773452495)) (node (node (lf 2951695233922430500872) (lf 139653010145376) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11215908654132681343016) (lf 44535388905489) (lf 1153060609606779068)) (node (lf 118209782145159) (lf 9076653869361651826838) (lf 1810651) (lf 3260715)) (node (lf 12953329817) (lf 69823350956079) (lf 7315693605) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 1794253) (lf 1007715)) (node (lf 7748434236364146507923) (lf 11879653521) (lf 1761491) (lf 141304359002305)) (node (lf 155037179789339) (lf 864792845361676440) (lf 69825498701911) (lf 3350935)) (node (lf 55528894308389) (lf 140200551866551) (lf 1108016365720846534) (lf 10201137176)))) (node (node (node (node (lf 9518817198302440767492) (lf 876579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 9445602264933595545760) (lf 1925347)) (node (node (lf 92919001325701) (lf 876611) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 15906611405) (lf 16577781975)) (node (lf 1482901) (lf 29140413874196) (lf 1108007568553951382) (lf 3326217)) (node (lf 12819112091) (lf 68723839311925) (lf 14967038159) (lf 3293533))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 13758931077) (lf 1957999)) (node (node (lf 9731956871) (lf 123159664394326) (lf 9731956871) (lf 9731956871)) (lf 11745419407) (lf 14027448463) (lf 2072701)) (node (lf 10268893319) (lf 34088551858198) (lf 14967070875) (lf 3178789)) (node (lf 1297089473536073744) (lf 139101174472877) (lf 1013431976714698912) (lf 3285391))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 828759099802173604) (lf 5436416071) (lf 9372022478413690945710)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 15101206735) (lf 69827176546398)) (node (lf 18143619768329) (lf 101717107974297) (lf 1843421) (lf 3211569)) (node (lf 15101075617) (lf 11732696719620923932718) (lf 129757741858980) (lf 125353990062096))) (node (node (node (lf 22541666164743) (lf 125357211287616) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 1925327) (lf 679987)) (node (lf 1243006692703223812) (lf 3959857203) (lf 14430134419) (lf 17249050849)) (node (lf 12550627475) (lf 4094124059) (lf 12913153249393756520526) (lf 3293511)) (node (lf 88255274378863047984037892) (lf 17114325175) (lf 1108016365720617126) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 1597507) (lf 68726792429613)) (node (node (lf 756688309476966532) (lf 16912449603) (lf 756688309476966532) (lf 756688309476966532)) (lf 3288719399) (lf 5436465223) (lf 8523849851)) (node (lf 47830433718291) (lf 103916265447589) (lf 1794139) (lf 3227925)) (node (lf 12819062927) (lf 11658900736126696767532) (lf 1843297) (lf 3318163))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 47834058006599) (lf 13503516619794991923246)) (node (node (lf 13892722831) (lf 15772336214) (lf 13892722831) (lf 13892722831)) (lf 16040452239) (lf 16040845519) (lf 68727664902236)) (node (lf 118207768879239) (lf 101717107859607) (lf 68725987057755) (lf 3326245)) (node (lf 1843361) (lf 16980091061) (lf 1153045214430625952) (lf 3187075))) (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 828759099802157192) (lf 360328107062231048) (lf 17248919761)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 11879702673) (lf 123709085556881) (lf 9445881521099734106334)) (node (lf 17593863929864) (lf 106115288703145) (lf 16980353229) (lf 3277117)) (node (lf 123708011454609) (lf 140200686117051) (lf 1892455) (lf 139647641436176))) (node (node (node (lf 22541666164741) (lf 138551351017536) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 5436448837) (lf 2023635)) (node (lf 10268876947) (lf 12282405043) (lf 14094467220) (lf 1157564759124213952)) (node (lf 12684845205) (lf 12685107355) (lf 140202833862875) (lf 3244363)) (node (lf 99517145063557) (lf 35738356260897) (lf 843817) (lf 139648178307096))))) (node (node (node (node (node (lf 286725) (lf 548899) (lf 286725) (lf 286725)) (lf 125905692565637) (lf 106115691421881) (lf 1925227)) (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 7315628109) (lf 1859795)) (node (lf 12147957909) (lf 12550824083) (lf 47834326425623) (lf 3252619)) (node (lf 846764701211852940) (lf 16845856923) (lf 140202833862863) (lf 3293521))) (node (node (node (lf 1409359877) (lf 11274879016) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 1614019) (lf 16980484301)) (node (node (lf 11611021453) (lf 15033172040) (lf 11611021453) (lf 11611021453)) (lf 7449468967) (lf 5302181903) (lf 17114833147)) (node (lf 47832446984199) (lf 828761849185206420) (lf 6376087579) (lf 3211543)) (node (lf 999903581619536014) (lf 12685107381) (lf 53332622934096) (lf 3178861))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 216195324652584968) (lf 98531217785703672605851654) (lf 17114718415)) (node (node (lf 1187857) (lf 15033262176) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 53331750412361) (lf 139104127525053)) (node (lf 12282159239) (lf 9076653869361651925158) (lf 139103322218715) (lf 3162411)) (node (lf 15100813457) (lf 69823350956091) (lf 7315693667) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 483363) (lf 12175328519692063703106) (lf 1153052362329948336)) (node (node (lf 10403111059) (lf 17047576702) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 6107619411) (lf 9408965512754617893054)) (node (lf 828750302635278472) (lf 864792845495992472) (lf 53332690034775) (lf 3277119)) (node (lf 1351717) (lf 140200686117039) (lf 61029808136231) (lf 105563317338136)))) (node (node (node (node (lf 548871) (lf 15033172003) (lf 548871) (lf 548871)) (lf 1026915284316102788) (lf 141300197728441) (lf 1007723)) (node (node (lf 92919001325703) (lf 15302418532) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 14832738501) (lf 17114783975)) (node (lf 12147957909) (lf 33538661720085) (lf 51682885550102) (lf 3350935)) (node (lf 990895282450497676) (lf 68723839311931) (lf 14967070935) (lf 3342675))) (node (node (node (lf 4630683653) (lf 126455112319016) (lf 4630683653) (lf 4630683653)) (lf 100617059360903) (lf 1613893) (lf 139104127590573)) (node (node (lf 13758734477) (lf 1925192) (lf 13758734477) (lf 13758734477)) (lf 11879702695) (lf 14027448519) (lf 17114816699)) (node (lf 10268893331) (lf 34638307680279) (lf 14832853147) (lf 3244315)) (node (lf 53330676293657) (lf 12953559221) (lf 141302345490641) (lf 3342701))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 101716705222823) (lf 127008023044231) (lf 140203773452463)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215841098488869093392) (lf 53331750395921) (lf 1139548160517701820)) (node (lf 1253401) (lf 9076653868811560468630) (lf 16980353243) (lf 3309867)) (node (lf 15100813465) (lf 69823216705591) (lf 486444291670442020) (lf 9664266256))) (node (node (node (lf 7305658333200028598407) (lf 12885491776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 1925325) (lf 1007699)) (node (lf 1220629) (lf 12953460881) (lf 1794259) (lf 17249067233)) (node (lf 1269907) (lf 1531963) (lf 69825498701903) (lf 3178821)) (node (lf 29140078338053) (lf 17114325179) (lf 1108016365720846502) (lf 117657945423896)))) (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 9445602264933595480224) (lf 2056427)) (node (node (lf 92919001391241) (lf 1925187) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 14832738445) (lf 16577781943)) (node (lf 12147925125) (lf 32988905898004) (lf 1108003719927611542) (lf 3260685)) (node (lf 14966595739) (lf 68723839311917) (lf 17114587351) (lf 3342685))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 819750800968704134) (lf 15369543813) (lf 69826438291535)) (node (node (lf 96216999387271) (lf 125358687682646) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 14966972615) (lf 68727732019293)) (node (lf 12282175639) (lf 30239925518358) (lf 14698569883) (lf 3195173)) (node (lf 1319065) (lf 16980123837) (lf 1153045214564941984) (lf 3309935))) (node (node (node (lf 4764917767) (lf 13087719478) (lf 4764917767) (lf 4764917767)) (lf 792726454291169416) (lf 44535120453641) (lf 17248936173)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 123709085573265) (lf 69827176546366)) (node (lf 17593863946260) (lf 106115288719529) (lf 139103322218701) (lf 3260721)) (node (lf 106113677861009) (lf 11732696719070832541742) (lf 125909249589412) (lf 126453501706256))) (node (node (node (lf 40133852209159) (lf 126456722931776) (lf 40133852209159) (lf 40133852209159)) (lf 128655344124076) (lf 1794243) (lf 67076786634802)) (node (lf 1243022085866012676) (lf 3557187603) (lf 14698569875) (lf 17249050817)) (node (lf 14698111123) (lf 8254890043) (lf 12913288357932669026382) (lf 3342663)) (node (lf 99517413531813) (lf 17114325167) (lf 9076870067985174806694) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 100066832859176) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 565315) (lf 13429720636300764741676)) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 6376005711) (lf 8389615707)) (node (lf 30238247673863) (lf 101716973625493) (lf 6376104027) (lf 3277077)) (node (lf 855771900466610318) (lf 11658900734477227950124) (lf 53332690051153) (lf 3162467))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 56630687899719) (lf 13503584176538449985582)) (node (node (lf 11745222791) (lf 138552827412566) (lf 11745222791) (lf 11745222791)) (lf 8781505959783715618958) (lf 14966972559) (lf 68727664902204)) (node (lf 118209782161559) (lf 135802102669463) (lf 68725987057741) (lf 3211559)) (node (lf 10805780625) (lf 16980091053) (lf 6913040483) (lf 3219847))) (node (node (node (lf 10134560903) (lf 125356540198966) (lf 10134560903) (lf 10134560903)) (lf 368675) (lf 647245) (lf 15906513073)) (node (node (lf 3025491222364862709779) (lf 139653412798566) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751766697) (lf 14027432081) (lf 9445881521099734106302)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 1810637) (lf 3309885)) (node (lf 303139) (lf 106115691372719) (lf 7449927751) (lf 10200834072))) (node (node (node (lf 40133852209157) (lf 139650862661696) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 6241787981) (lf 2023603)) (node (lf 12147925139) (lf 12550840499) (lf 120960373522580) (lf 3162371)) (node (lf 12684845197) (lf 16845873339) (lf 15101321435) (lf 3260747)) (node (lf 125906229469349) (lf 35738289143856) (lf 827465) (lf 11274616867))))) (node (node (node (node (node (lf 548869) (lf 1597475) (lf 548869) (lf 548869)) (lf 125906229436549) (lf 141300197744829) (lf 893035)) (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 14027432133) (lf 1859763)) (node (lf 1253525) (lf 1482805) (lf 51682885648454) (lf 3260675)) (node (lf 990879889287708812) (lf 9224227824150620029082) (lf 15101321423) (lf 3162451))) (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 1630403) (lf 16980484269)) (node (node (lf 13758505101) (lf 15301640264) (lf 13758505101) (lf 13758505101)) (lf 4228243471) (lf 7449862223) (lf 16980599003)) (node (lf 10256632912558071889926) (lf 846776247694688404) (lf 4501428942933745877018) (lf 3227927)) (node (lf 1318945) (lf 139100906021045) (lf 53332622934048) (lf 3195245))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121824421) (lf 127008023109831) (lf 17114718383)) (node (node (lf 44533509398537) (lf 15772418144) (lf 44533509398537) (lf 44533509398537)) (lf 35737416605713) (lf 53331750412305) (lf 1153060609606910172)) (node (lf 14429642887) (lf 9076653869361651925142) (lf 15101305051) (lf 3195179)) (node (lf 15101075617) (lf 35738356211759) (lf 6778806309) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 139650191573046) (lf 11208417415) (lf 11208417415)) (lf 876603) (lf 1695949) (lf 140753461969072)) (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 5839151123) (lf 17249067261)) (node (lf 828750302635262088) (lf 833265998702641304) (lf 69825498701915) (lf 3309887)) (node (lf 29140078370853) (lf 17114341567) (lf 495452590436827174) (lf 10201096216)))) (node (node (node (node (lf 286739) (lf 15301640227) (lf 286739) (lf 286739)) (lf 1026919682631049348) (lf 7121298999747529801888) (lf 1941739)) (node (node (lf 84122371432581) (lf 15435874371) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 15906480325) (lf 17114783959)) (node (lf 12147925125) (lf 32988906012708) (lf 1108007568553951430) (lf 3227913)) (node (lf 990895282853150860) (lf 68723570860085) (lf 17114587355) (lf 3178845))) (node (node (node (lf 4630814725) (lf 11275165736) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 11953940561512599404548) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 16912449608) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 14966989007) (lf 16846119099)) (node (lf 100615582834835) (lf 34638307581975) (lf 14967070931) (lf 3293473)) (node (lf 53330676293649) (lf 139101174472885) (lf 141302345375905) (lf 3211631))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 101716168335497) (lf 963883583311200390) (lf 131407143362735)) (node (node (lf 7674566190327676371080) (lf 15301697636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215908654132681342992) (lf 53331750363153) (lf 1153060608667254972)) (node (lf 18143619768341) (lf 106115288719541) (lf 15101305037) (lf 3326251)) (node (lf 12953329809) (lf 69823216672815) (lf 125909316706469) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 1695939) (lf 1007667)) (node (lf 29138736029715) (lf 1466419) (lf 1728659) (lf 17249067201)) (node (lf 1532059) (lf 4228358203) (lf 69825364451415) (lf 3227973)) (node (lf 55528894341157) (lf 12819292335) (lf 1071983720075411622) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 16912449571) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 9445602264933327044768) (lf 1941613)) (node (node (lf 684626317392527492) (lf 1597547) (lf 684626317392527492) (lf 684626317392527492)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 16577650871)) (node (lf 1237015) (lf 103916265447603) (lf 1108007568553853078) (lf 3326223)) (node (lf 10805764239) (lf 68723570810925) (lf 17114587343) (lf 3211615))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 1035923583082487942) (lf 1026932878448541828) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 16040714439) (lf 68727731888189)) (node (lf 14429659287) (lf 34088551759894) (lf 9224371956933029675162) (lf 3227941)) (node (lf 1319057) (lf 12685058221) (lf 9445746397716005126304) (lf 3342703))) (node (node (node (lf 4765048839) (lf 12214403126) (lf 4765048839) (lf 4765048839)) (lf 828755251310133384) (lf 4899528713) (lf 16040960209)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 14027448465) (lf 69827176415294)) (node (lf 13745371906056) (lf 106115288719513) (lf 15101305037) (lf 3178813)) (node (lf 123705863905425) (lf 106115691405495) (lf 1062975421309026468) (lf 15771762704))) (node (node (node (lf 13745036271621) (lf 12885778496) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 1053962173398220994) (lf 2056439)) (node (lf 10268876947) (lf 3959873587) (lf 14765670596) (lf 141304224555201)) (node (lf 14698373275) (lf 4501284810151336230938) (lf 12913288357382577635406) (lf 3162443)) (node (lf 95119098552453) (lf 9371810785588751548590) (lf 843877) (lf 15771828248)))) (node (node (node (node (lf 1597587) (lf 105564391079976) (lf 1597587) (lf 1597587)) (lf 88859811120685952352403462) (lf 581699) (lf 16980484325)) (node (node (lf 1207006484530044932) (lf 17046683715) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449485359) (lf 7449747535) (lf 8389615675)) (node (lf 47830433718279) (lf 103915996881045) (lf 6241869907) (lf 3293461)) (node (lf 999887088542466190) (lf 106115557187765) (lf 53332690051105) (lf 3228003))) (node (node (node (lf 13221601413) (lf 12080185396) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 47833655336967) (lf 17114718439)) (node (node (lf 13892706439) (lf 139652339056726) (lf 13892706439) (lf 13892706439)) (lf 1450033) (lf 16040714383) (lf 68727664771132)) (node (lf 12282159251) (lf 105015642742935) (lf 1567305453124927564) (lf 3227943)) (node (lf 12953329817) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 745549) (lf 140753462198480)) (node (node (lf 10134659219) (lf 16912449643) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 15101206673) (lf 9445881521099733975230)) (node (lf 720660063086346376) (lf 101716973658265) (lf 2072797) (lf 3162431)) (node (lf 319523) (lf 12953575607) (lf 7449927719) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 589891) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 7315529805) (lf 2056419)) (node (lf 1220755) (lf 12148170899) (lf 14765555860) (lf 3187075)) (node (lf 14832328845) (lf 12819325083) (lf 123710025162959) (lf 3293515)) (node (lf 125905424130181) (lf 35738289143840) (lf 827433) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141a474c43d0a0d 0xd2a475c4410ad2 0xca21a1c3430cfa 0xd2e0878201076e) (w 0xca2476c2fb068d 0x1b5a477c10f03f6 0xa340c248f18d36 0xf9413a48f38516)) (q (w 0x19b436b43db87b6 0x23de24880ae91eb 0x23e61d6835d0645 0x23ee34785910a1d) (w 0x9a41e782130661 0x1c14399874903e6 0x4c37e87030dfe 0x23fe15d80c291fb))) (q (q (w 0x240633e86870bd9 0x240e33d86810db5 0x13e430f8043086d 0x13b435386c709ee) (w 0x161c2be8476920b 0x24263398508920f 0xcca485c68109f1 0x1a94363490d85e2)) (q (w 0x24463478512921f 0x4cc0104913826e 0x19ec28b4915825a 0x1ecc3a045118a22) (w 0x1d060e081648a2f 0x245e1af835d103d 0x24661ec83e304e9 0x1b2a48dc1bf02c9)))) (q (q (q (w 0x13e248ec6a50dd6 0x1ef43bc491f821a 0x248e35286ca9243 0x9d2492c3af1239) (w 0x1654488492787ea 0xf9c36f491189d6 0x1a441f983469253 0x24b630f85d09257)) (q (w 0x24be40f835910a1 0x24bc1ab83611039 0x1f7c1aa87e4925f 0x2142497c92f0fc6) (w 0x144a498c87d1256 0x19b436949338b06 0x1f9249bc507126b 0x24e648b87df06b6))) (q (q (w 0x9d249dc6a50d91 0x24f60fa81fd11a2 0x9d249fc3c90dad 0x1ba449149418446) (w 0x25162fb88c09287 0x49a395c7bd0e55 0x6d40ce47258e4a 0x252616e8274928f)) (q (w 0xa8e15382a30661 0x67a4a5c2e90831 0xbc4189494d836a 0x254630f86ce929f) (w 0x206a4a9c6830d91 0x245e48b883906c2 0x11943a6879b0efd 0x191c13a495584d2))))) (q (q (q (q (w 0xbfc19149578c22 0x40401049598202 0x1294254893692b7 0x12a61748410894b) (w 0xd1a49bc1f50651 0xf9c20b495d8782 0x1c343a7495f837e 0x13ac27c474f84d2)) (q (w 0x258e348834692c3 0xd0a4b2c8f50a0d 0x1b2a4b3c3df044e 0x1aa413a49698776) (w 0x244e2ca891292d7 0x13e2393c7b90e4d 0xd6441b496d8abe 0xd4c40e496f9036))) (q (q (w 0x9d24b7c96f06be 0x18943674971850a 0x1a542f949738ac2 0xeec19149758452) (w 0x25e6110834292ef 0x20e24bdc3eb04e9 0x96a4bec84303b2 0x57a4bfc1fd05d2)) (q (w 0x1a8436b4981839a 0x19ec34483489307 0x261e2aa85b0930b 0x9a24c4c6910691) (w 0x5d429b474d8e9a 0xba4333417589ea 0x263617484169317 0x263e31382df0cd1)))) (q (q (q (w 0x24524c8c8f50a11 0xd2248ac137110a 0xbec4bb49938d2e 0x4e4097802092ef) (w 0x265e1748258932b 0x2656450899510cd 0x22c24ccc4471145 0x4544ad499b8b2a)) (q (w 0x267621a84fa92b7 0x1afa4cfc4eb0a25 0xf2419849a18d36 0x269608181669347) (w 0x12d44d3c5330b31 0x1d124d4c1a5033a 0x3cc13487190f76 0x26b6357868a9357))) (q (q (w 0x1eba4d7c6730621 0x26c631d84651242 0x1a9436d49b38796 0x20e04187be936b) (w 0x4c3a487b90e05 0xe9c1dc8274936f 0x26e6178830e874f 0x14da4ddc56b0a0d)) (q (w 0x10024dec1710a9a 0xbc419849bf8792 0xea41de82749383 0xfda4e1c18f0753) (w 0xdfe0d2819f06fe 0x3aa1fbc70d0e15 0xa2c13a470b85fe 0x23b4192832307d2)))))) (q (q (q (q (q (w 0xc04345470d85f6 0x271e1808274938b 0xc4a4e4c3c91381 0xf5c20949cb83ca) (w 0x273e1c48414939b 0x1984256862908ed 0x197a4e8c4270cce 0x9d24e9c6670512)) (q (w 0x6dc3e449d58d5a 0x105c1d8891893af 0x5624ecc1b90832 0x1c0c00949db822e) (w 0x122c31847038e0a 0x682382c6610cce 0x1fc0ac49dd82de 0x27863a787b693bf))) (q (q (w 0x1aea4f1c11702a9 0x271c1a344838906 0xbec19049e5845e 0xc041c0868a93cf) (w 0x27a6117827513ca 0x1b524f5c22504e9 0x5bc0c549ed8782 0x26de4db826893df)) (q (w 0x16aa4f8c6170d75 0xc1434549f3899e 0x1d263a4826893eb 0x27de412822910ad) (w 0x9d23bdc77b08c9 0xe9413a49f9873e 0x5c429b49fb876e 0x27fe355858f13fb)))) (q (q (q (w 0xa5a500c28b0645 0x19bc49f4a03814a 0x281e050818e940b 0x282604280810f81) (w 0x1b5a505c62d0ba5 0x1bf40094a0d8cde 0x45c28646fd8dfe 0x275630a89d48dff)) (q (w 0x103a507c5630b4d 0x1a9436e4a118386 0x18ec1e289e09427 0x278636986d70552) (w 0x13e250ac2f10669 0x28660768a178a72 0x286e28586730669 0x142a50ec4350ba9))) (q (q (w 0x3c40ad4a1f8ce6 0x288e0dc840e9443 0x622512c5630a25 0x2940684a2782da) (w 0x28ae33786be9453 0x2a40c74a2d8622 0x28c617280d0945f 0x13f2519c43509fd)) (q (w 0x15ac41a4a3581da 0x5b40754a37904e 0xc0c51dc0ff1473 0xfb43724a3d89de) (w 0x2144114881e947f 0x290e04780ce9483 0x622522c11702b9 0xe0c3454a4782e2))))) (q (q (q (q (w 0x24843cb4383870a 0x290a1c2c57708ca 0xdec1df45778142 0x28fe3568a3e9243) (w 0x100a521c2b30185 0xeac4fc4a498592 0x292e03f87d093f3 0x13fa526c5830b65)) (q (w 0x13ac27d4a4f885a 0x199c245866094a3 0x104c16b89f894a7 0x2e40694a55882e) (w 0x2966052818e94af 0x145252dc57f0a1d 0x297634b814309e6 0x1f3252fc4eb0a29))) (q (q (w 0x9d2530c08500fe 0x256a531c3a10762 0x17042f6495b884e 0x10641ee8a6294cb) (w 0x298c4e64a67882e 0x299c17182d904ea 0x299e0868324939b 0x241e41e884b120d)) (q (w 0x104c20c82e31231 0x29ae26985b894d3 0x16e2536c5830b71 0x17d2537c4d30afe) (w 0x29ce3198a718872 0x27e448c82ad082d 0xb8448c4a758756 0xaf253bc4130832)))) (q (q (q (w 0x246416b8a798172 0x29dc1d589f914ea 0xf7417182748757 0x29d6209841907ae) (w 0x198253dc22f0689 0x5bc1c34a7d8df2 0x2a062a886ce94ff 0x2a0e34883e10689)) (q (w 0x2a1601a80370651 0x622543c6330bd5 0x17ec4544a8982de 0x8d2546c6011517) (w 0x2a3e158833f00ce 0x25c2548c61f0d91 0x1842f84971855e 0x2a5605e81a49527))) (q (q (w 0x13ea54bc5630349 0xe42ea4a99821a 0x2a7634383209537 0x2a6254fc6870649) (w 0xfdc0094aa189d6 0x170434985f087ef 0x2a9611983489547 0x34a553c0b90349)) (q (w 0xfc44bd4aa98166 0x2aae103832492f7 0xbec47682b10691 0x2abe30b8664955b) (w 0x23b2558c69514f5 0x28041924ab38d2a 0x2ad633d84f89403 0x1b72386caad0e19))))))) (q (q (q (q (q (q (w 0x154427c4ab793aa 0xecc1d182749573 0x2af634186dc9577 0xd0a55fc5c10bd5) (w 0x1a6c36a4ac187be 0x1b7c32389d49587 0x4d44954ac58dc6 0x249c5624ac785f6)) (q (w 0x249e346863f147e 0x2b26363867f0bad 0x275413a83ed0dbd 0x1b8433b86e29597) (w 0x1b8e25f88fe8dc3 0x290a47bc03f11ed 0x185435848ff80c6 0x194e30886528d63))) (q (q (w 0x113a228c42708a1 0x109421b444f884e 0x18c63078630886f 0x23e2521c353158d) (w 0x181c30e48f9820a 0x87e0ef821e8c3b 0x13a210ec1df0439 0x107421744e98842)) (q (w 0x111620f8444885f 0x18ea31ec6090c79 0x182c2df463b8c12 0x7ce0ee81f28b7f) (w 0x15da4b3c14512cd 0x1a544f245778392 0x9b613689d093cb 0x24124e8c1c314ed)))) (q (q (q (w 0x15c4252490588ea 0xeae0e183aa894b 0x23f24f4c69513d1 0x1c2400948fd83ba) (w 0x1c0638080128e13 0x9a2009c7070025 0x1d1c13447078e8a 0x9a63a582688e8b)) (q (w 0x11923a3c77708c9 0x1df4232474b8ef2 0x1de63bf84648eef 0x13a2232c78108c9) (w 0x1e2c274477d8f12 0x1e063c684e88eff 0x16fa274c78709d1 0x1e842df47878f3e))) (q (q (w 0x16fe3ce85be8f13 0x1c8a3afc7bb0ebd 0x1eec38347238f76 0x1d1e3dd87468e0f) (w 0x16fa274c7bb09d1 0x1ef439a45bf8f76 0x1e2e3de87a68e6b 0x1d12380c7bd0e01)) (q (w 0x1ef43a547458f7a 0x1c3e3dc870e8e97 0x1cda38dc7b90e35 0x1ee439f47378f72) (w 0x1dbe3dc876e8e7f 0x1e8a3b8c7b90ee1 0x1ee43be478d8f72 0x1e1e3dc87868efb))))) (q (q (q (q (w 0x1d5238ac7b30e29 0x1ecc00947558f66 0x9a63d982688027 0x1c423bbc7b30eed) (w 0x1e6c38f47118f36 0x1cbe3cd872e8e3f 0x1e123b9c79b0ee5 0x1e6c3c947858f36)) (q (w 0x1e663cd87988f27 0x1de2384c79b0e11 0x1dac3b447798f36 0x1c5e3b587168ed3) (w 0x1c4a39dc76b0e75 0x1dac39047138ed6 0x1cc63b587308e43 0x823b5c8990041))) (q (q (w 0x10a4010446f88de 0x109621280208853 0x823cdc8070041 0x106c010479d912e) (w 0x109e21380208837 0x82215c42b0041 0x11d4010446988d2 0x1e7e411802088eb)) (q (w 0x823d0c88d0041 0x21ac01047a39102 0x1ece44e80208f4f 0x823dcc8a10041) (w 0x215401047bb910a 0x201e44880208f7b 0x823f4c7e90041 0x20f401048239112)))) (q (q (q (w 0x863e58020907b 0x11da00fc01f08ed 0x7423b40198032 0x11de1aa8966803b) (w 0x16fa3c4c1e30f11 0x78c3c345bf83c6 0x1f2e4f283428f0f 0x1e9a42ac46b1209)) (q (w 0x175a435c139025e 0x14e434286c10c2e 0x229a440c4ff09f6 0x26da442c6010bfe) (w 0x7a4444c2f505e6 0x832446c3150622 0x8361928a01006e 0x224609c812f0849))) (q (q (w 0x8a444bc6950be1 0x188426c865e9133 0x228614986ca913b 0x24160fe82ff0649) (w 0x19824b3c97b12c5 0x10fc38149b78c7e 0x2796284850d09ce 0xbec53bc1fb0649)) (q (w 0x22c42fe88d4958f 0x21742fe8856959b 0x16c626985b0959f 0x247c568c4ef0849) (w 0x17f44224ad389fe 0x17f44574ad5907e 0x18fc4804ad791a6 0x4e4097879e95b3)))))) (q (q (q (q (q (w 0x2b7611485ec95b7 0x2b7e34885c10c7e 0x1b2a570c3dd082d 0x18cc36a4ae38abe) (w 0x2b9633f86990bea 0xca2573c0410641 0xa244b54ae98226 0x1b7a4b5c6cf0d96)) (q (w 0xb5c13a4aeb8d4a 0x46438142e185c2 0x2bbe1e0840e95db 0x29fa4c1c5671305) (w 0x13c44de4af185fa 0x3aa4dec6a70b1a 0xbfc2798af38282 0x1e8457ac0fd02da))) (q (q (w 0x4c3944af78142 0xbe4199412b8256 0x278a57cc1190e53 0x2bee2078343034e) (w 0x219a57ec68f15d5 0xcca57fc3df07ce 0x1aa43654b018ce6 0xe74134875a9607)) (q (w 0x4e009871c873b 0x157c38ec11309f1 0x2c1608a841a8eb7 0x7c3d34b078202) (w 0xcc2584c019003a 0x85419a4b0b8cde 0x6400e87b8961b 0x1bac5754b0f91ca)))) (q (q (q (w 0x2c4e1f384149623 0x237a576c11d15d9 0x2c56303860d0d7a 0xa5a1ccc7570731) (w 0x43c0c782010926 0x1e8457b82750032 0x2ec05c817102de 0x23440d281a10166)) (q (w 0x9a43b2429795ea 0x13e2249c36f07a6 0xfc21b4af781da 0x44c0c784fd0922) (w 0x2c5e30686ba8923 0x1afa58cc2f70ce9 0x1a3c3724b1b8d3e 0xa7414f86d4963b))) (q (q (w 0x2c86076815a963f 0xca419382fb06d1 0xa6c5858b1e9647 0x1bbc5894b0b853a) (w 0x2c9638387509627 0x1e0e26887470f05 0x2c9e17d834f0645 0x26d2594c3ef14f1)) (q (w 0xfcc5754b2b8dce 0x1a5c0a4899e965b 0x2cc63738afc965f 0x2cce14e829b066d) (w 0x1b0258bc607162d 0xe3458d4b3584f6 0x2ce60e18b12966f 0x3d259dc5c90ce9))))) (q (q (q (q (w 0x6e458940138026 0x2cfe2ca887c967b 0x10425a0c63f0ccd 0x1bd44284b4387c2) (w 0x1bd44344b4590ca 0x1b4a5a4c89b168f 0x1b5a5a5c60d0c12 0x21f25a6c3c50d46)) (q (w 0x239a5a7c6e70dea 0x2d465a7887b0dde 0x13f25a9c63f0dc1 0x127c3694b5589d6) (w 0xffa5abc56d0b52 0x13ac38e4b59878a 0x2cee35a8b3a8e3b 0xc9a5adc0450849))) (q (q (w 0x743d04b5d81da 0x2cd25afc019003e 0x18fc3724b3584fa 0x2d8e11f833496c3) (w 0x13f25b2c1c31551 0x2da62758b678226 0xd325b5c3c10dad 0x21e45844b6d8292)) (q (w 0x2dbe27584909613 0x1b5a5b8c7b10c75 0x1a8c36a4b738ada 0x2dde32289b496eb) (w 0x24ee1dc86271275 0x2de605d84d701a1 0x13024f6c63313d9 0x2ec26b8641088e)))) (q (q (q (w 0x157c3ec4b7b8b26 0x2df637389228fb3 0x6e456282e30829 0x18725bfc6ef07ce) (w 0x18ea5c0c7790f56 0x643d04b838f6e 0x1b945478518970b 0x2e1e31f85ec951f)) (q (w 0x1d325acc38d16b1 0x10025c4c2c1058a 0x8bc2f64b8b8796 0x743dd4b8d8c86) (w 0x2e3e45d801f0032 0xf525c8c5ff1169 0x1a142f54b938eca 0x19fc3724b958a32))) (q (q (w 0x2e665a68954972f 0xcca5cdc6a90d99 0xf6c5624a05940a 0xf6c55b4b9d8dde) (w 0x2ade37782e305b2 0x2c9e1d68113164d 0x2e7e17681c30829 0x23d25d0c6330da5)) (q (w 0x123421b4ba38782 0x4045d2c4f909f6 0x6dc0674ba7802e 0x1b225d4c0bb09ae) (w 0x12742d34bab8d52 0x26d415c8aca975b 0x1b2249dc93b15fa 0x2bf613a83a70c4e)))))))) (q (q (q (q (q (q (q (w 0x12345d7c019086d 0x17aa5d8c4f909f6 0x2b125d9c6db0cfe 0x159c3bc4bb587ea) (w 0x159c3bd4bb78ada 0x26645ca4bb98ada 0x7c58749998c82 0x745c24b0f91ca)) (q (w 0x165444f4b8591a2 0x2eee29c85a6972b 0x27e25dec4b70dc9 0x27441d58a550572) (w 0x13342d543ab8386 0xb8c16c827494ab 0x2f063418324977f 0x1aea5e1c2db01a1))) (q (q (w 0xf245024bc58d3a 0x17ac15a8234940b 0x2b9c1914bc78be2 0x2f26279842895cf) (w 0x63a5e5c69b0da5 0x156c4874bcd814e 0x2e40684bcf8c4a 0xfd436e4bd185b6)) (q (w 0xfbc53d4bd38c8e 0x44c4fd832294f7 0x2f5e05980cc97ab 0xd445ecc5fd1049) (w 0x20ac1a8885c97b7 0x2b3c4428bda97bb 0x9d25edc88517ba 0x198c51f82df05aa)))) (q (q (q (w 0x2f862ca86e497bf 0xc9c198821115b1 0x1aec30b8bde95b3 0x2f8e2b188ad0d3a) (w 0x17341e081e515b1 0x19ac1c481130dca 0x1aec360866f0d32 0x2f8c1c2847b0c32)) (q (w 0x169c2618563093a 0x17dc454863f0b56 0x1b442fe88ab10fe 0xda42cd86fb0d1e) (w 0x11ee0a68bdb0656 0xfb40ad893d16b9 0xcc414b807d05de 0x2ccc14d811715da))) (q (q (w 0x1c1c14c83c70802 0x18743d287a9036e 0x1aec35f82830712 0xe143e9869d05d6) (w 0x132426784c50ac6 0x21cc59b85ab0b4e 0x233c407888b114e 0x166c37d86d108f6)) (q (w 0x5345ed832b06d2 0x11ee2478436852f 0x2f7a335c6ab13f9 0x1a3c36884c31336) (w 0x2f7a56cc63f115a 0x2d765d78487091e 0x111c4cc81970981 0xa4c33580190922))))) (q (q (q (q (w 0x123c318899b086e 0x1a3c36884c315b2 0x18fc27588ad0a72 0x14f436883850b52) (w 0x65e43f88ab0a76 0x19ac0cb849916b9 0x17dc454863f1336 0x17f445684eb16d2)) (q (w 0x1bec0cbc68f0da2 0x2f6c19583690b36 0x266614b8539029a 0xfd415e824f01a5) (w 0x12444fd86470172 0x133c3e982eb036e 0x124645388d10986 0x23344cdc63f17bd))) (q (q (w 0x2e142fc8487091e 0x12442d483850932 0x2da42ca8af50cd6 0x233c44588a709d6) (w 0x14f429d899911a2 0x1a3c36882970a72 0xcac1b4859b0df6 0x16aa14bc14d17b6)) (q (w 0x2c941664491975a 0x2b6603782549333 0x2c961e382190661 0x1c24576821b0669) (w 0x1e9a5aec74d0e92 0x34c06a80b30142 0x22c04887a6975b 0x13c42a5866a97b7)))) (q (q (q (w 0x2eb426e84d71612 0x1f1c57a82eb17b6 0x6b40d5881f167e 0x1b444428297034e) (w 0x20aa14bc59b0df6 0x20b25ecc88517b2 0x7d45744bdf8bee 0x1b0423c83890c62)) (q (w 0x266c5f18617070a 0x22b443f88a90c7e 0x130c2b185fd0bee 0x124458b85ab0b4e) (w 0x2aa2318c68f0da2 0xe2447787a10116 0x1a7417581b70d7e 0x133c1c28af50fa6))) (q (q (w 0x16ac2d384c30992 0x233c44588a70922 0x266a248c6d10c62 0x65a318c487091e) (w 0x2e120cbc4910a72 0x266c3e9848f16f6 0x234434784c3099e 0x18c45c247d38b2a)) (q (w 0x1f4c2d483850932 0x23342ca8af50cd6 0x229c2758b690bf2 0x65c46888cf1116) (w 0x124429c853d0a76 0x3420cbc68f0da2 0x198a019c0d30066 0xb1c20143858c7e)))))) (q (q (q (q (q (w 0x18c611083448923 0x1bec14b819717b1 0x17f443641978b36 0x250423a466b90e6) (w 0x28fc58481f503f6 0x137426b825904b6 0xbac5ed8bad0cb2 0x21e459f87c715ea)) (q (w 0x69c0d681ab103e 0x1b444428297032e 0x65e2cd86fb0d1e 0x114214bc3930d79) (w 0x642134659896e 0x13ec2a7854301be 0x16a23e9c06909ee 0x8724cdc1ab099e))) (q (q (w 0x4141914aa9824a 0x4b4099879e95d3 0x2e1637986c6967f 0x13fa5edc5630a0d) (w 0x187c3634be38aa2 0x2aec5df8ae097cb 0x2a9253aca750746 0x1a2454c4aa58d2a)) (q (w 0x1a3431f8ab69533 0x24ce09b8932956f 0x2a4a5f3c6170bb1 0x18843344a9380be) (w 0x2fae116834297d3 0x29d25f6c6eb1425 0x2e40ce4a758dea 0x20942fc882c97df)))) (q (q (q (w 0x58402e816697e3 0x2fd654f85d497e7 0x174a5fbc0a501a9 0x174a5fcc6230406) (w 0x17042e84bfb8b82 0x4fc0a2879e97fb 0xed42af891c97ff 0x46c08f83f69803)) (q (w 0x300e3bd846513ca 0x2aaa252c4a50955 0x52c52f44ab821e 0x14ec2b285a694bf) (w 0xe5459a8402980b 0x77c0f08330980f 0x302e090850a9813 0x137c22d80810f91))) (q (q (w 0x303620e841f0986 0x303e210841f1815 0x1a2a4a5c35b1295 0xf2444f4c118b82) (w 0x13dc02184f89827 0x305e04989a4982b 0xca419182ff16b5 0x306e0d681549833)) (q (w 0x13e460ec0e10835 0x14b429a8c1f982a 0x308632386e08a6b 0x227a60ec10b1839) (w 0x307427c4c239376 0x18fc2fb888e984b 0x19d434d889f0db6 0x309e44584230842))))) (q (q (q (q (w 0x222a614c5fd10fd 0x17f4037882112fe 0x107420f845b0c02 0x25fe6078882883b) (w 0x226c5a483b50d95 0x1a3c4944c2b87f2 0x106a494c69b113e 0xffa616c0e10222)) (q (w 0x1b1c1c486e71826 0x17f44454c138d9a 0x16da618c61f185f 0x30d63798c3389be) (w 0x223c5b0c68d16c1 0x118420f863d0bce 0x1d3c3db889f0846 0x224c4028c0708c3))) (q (q (w 0xf0c1e483c70782 0x30de047815e8c7b 0x6d431e81af0f92 0x9d405c87c88c7b) (w 0x118444a8277058e 0x18f42cf86b70806 0x6d40b681a50836 0x158c33a869902de)) (q (w 0x141c08b832d065e 0x2014210841f0a16 0xf1c1e084231126 0x18f660e83c30792) (w 0x225405080b91385 0x1a9455a86e49387 0x1b8e4e186e2956b 0x69461cc1170a15)))) (q (q (q (w 0x157c20d8ab50dc6 0x108420f81b502da 0xf2444f8c1d0782 0x108420f8c388dc7) (w 0x20141638460956b 0x30dc20d44619126 0x18f4371889a986f 0xeec503841a8c7b)) (q (w 0x6bc3e4816d0abe 0x107c5ed863c8dc7 0x1b9c365463d8842 0xe242af8b7c97b7) (w 0x7f41944c3987fe 0x18fc36d4c3b86be 0x107c4dd4c3d8d1a 0x30e444f4c3f8842))) (q (q (w 0xea261cc63d187e 0x3340c7836305a6 0x23c4e180a102ba 0x157c486841b022e) (w 0x1b8c3e4883b02da 0x225461c81a7035e 0x214c4348c1d0c7a 0x2cd414d89aa8dc7)) (q (w 0xff4188869f0b3e 0xe4c4e0867507fe 0x224c402842105e2 0x1e2118011000e) (w 0x20844d5c60110fd 0x1f240b68c369387 0x2cd660e81a7035e 0x35405d84dd0031))))))) (q (q (q (q (q (q (w 0x1f2404780a1019a 0x6d415f88950592 0x20841af88ee986f 0xe240b6841b186e) (w 0x20ec59a840107fe 0x142c2838117000e 0x107c31e86e31136 0x214c0a685350842)) (q (w 0x1c9c3a4453590d2 0x2014486838b0252 0x36008800d1126 0xe72008c4eb1849) (w 0x2c2c0068893100a 0x5341ff840104f6 0xdd61ba8b188c7b 0xc9a371c4230842))) (q (q (w 0x2a8457a82ef16b6 0x1a6c41d81070cea 0x1084585863d001a 0xe24441814d0846) (w 0xffc371840104f6 0x18f62758912801b 0x220c0068913913e 0x2c6609b8b34801b)) (q (w 0x2c6400683c91225 0x364418869110e 0x108c21082f10ce9 0x221c29a800c9227) (w 0x107c285400d90a6 0xe40af45358842 0x208258ccc1d09fe 0x30960498b358c02)))) (q (q (q (w 0x70429a81171631 0x4600680111106 0x106c07080e909f1 0x91c2f640118022) (w 0x2c662c286e081d3 0x6420d4c378c8a 0x4261cc4d3003e 0x692006c00d0aa6)) (q (w 0x6fc0b040118966 0x21fa072c0e51883 0x106c0df8167184a 0x3960068c1d01ca) (w 0x270a60ec6930a29 0x3600680e506c2 0x257a072c3b50d9d 0xd846204c2585d2))) (q (q (w 0x30e626c8c389887 0x270c0fe835b0651 0x311e617887e988b 0x311662383ad1889) (w 0x3112624c5890dc1 0x165c3704c45960e 0x157c3664c4b8c8a 0x108434c8674989b)) (q (w 0x157c60f4c4f8846 0x307e607888309d6 0x1bbc628cb951251 0x19d434d889f0d32) (w 0x303c44184230842 0x20ec1788c1f1136 0x214c00687e7188a 0xc9c3438a1c988b))))) (q (q (q (q (w 0x81c21a8b550302 0x303c441816d0836 0x38458241818fce 0x2f9c36040e18302) (w 0x10d40f28b550a72 0x30b40b6841b061e 0x38441d82f10726 0x1f9c4348c0f1106)) (q (w 0x214c0068c45188e 0x303443f40e19136 0xc9c0fd83688303 0x382582cb070646) (w 0x214c00687e7183e 0x3860df8412801b 0x2f9e28984b50a29 0x572606c55f12c1))) (q (q (w 0x13ea60fc1bd012a 0x1f22616c4f9091a 0x23c622c87f13e6 0x314c0d787c898a7) (w 0xb8420a4c53811e 0x315e164840098ab 0x24fa61cc8951871 0x316e44f8c598d36)) (q (w 0x144a62ec54f09fd 0x2e5262fc50f00d2 0x1462630c56318b2 0x187c2e94c63828e) (w 0x187c312843698cb 0x31a6040815898cf 0xc42635c56b18b1 0x3b44404c6d85e2)))) (q (q (q (w 0x2206187831103ca 0x1a3431f822b14c9 0x17f4410888f1116 0x31be43f86010bf2) (w 0x31c6046836104b1 0x108420f8c6f1845 0x275c0d24c23801a 0xf245ca81470166)) (q (w 0x31be3e488830782 0x2ccc13d82f71331 0x31bc20083ff0666 0x56443f86010102) (w 0x308c0068893100a 0x31be3f381ad10a6 0x133c3e4808b16c9 0x20ec1ad841d0986))) (q (q (w 0x227c34d867505e2 0x20845a482e90dde 0x108c210887f0c02 0x19bc1994b6590d2) (w 0x346378b6498e7 0x1a3c4cf4c6f90a6 0xbc46278c1298eb 0x9ec43f839d1862)) (q (w 0x10041ff8b0b0dc6 0x1acc1e48893100a 0x112428c46e38abe 0x31e60d686e298ef) (w 0xfe42cd86d10df6 0x3442987e716ca 0x31f62fc888e98f7 0x45c63d8c75113d)))))) (q (q (q (q (q (w 0x31be611888318de 0x2e542ca86e30df5 0x2d941fc81ad18de 0x166c429800d0fce) (w 0x25b2371cc231106 0x31d62758c6f820e 0x166c1fc86fb1106 0xd740868c4098f7)) (q (w 0x320648c840e98ff 0x1a6c4898c7f1075 0x31ec4348b471136 0x2d1e44f88830276) (w 0x113463dcc7d10fd 0x1a3c09d84eb0a2a 0x308c44186e3168e 0x1b2a371c853001a))) (q (q (w 0x2344e14b478d02 0x31f6083815e9847 0x3461181b50266 0x1f24267841c9847) (w 0x208444a835b0756 0x16921d5c87f0c02 0x5fc06a441d8986 0x16942d384c3034e)) (q (w 0x1a6c6284c7f8a72 0xba40458c7f1856 0x208443f899b0f92 0x303c34c88831356) (w 0x1f9c1d5883b1226 0x226c2af8c2a9357 0x158c48986991252 0x24a41d5883a9253)))) (q (q (q (w 0xeae3f389ab12fe 0x24a6607899f1105 0x220c4d5c69318f5 0x214c61187e7181e) (w 0x220c0a38c611252 0xeac434889b181e 0x1b8c61187e7001a 0x31e43f3492990a6)) (q (w 0xeac43486a5113e 0x1b2c0bd84f88757 0x341d584eb0abe 0x24a442986e31846) (w 0x214c61187e712fe 0xeae37986ca82f7 0x1b8e33b868118bd 0x160c27589ab18bd))) (q (q (w 0x11341158aa29253 0x220a4d5c5f9111e 0x220a494cc0f1252 0x2a8e08b813b0a6a) (w 0x2a8c63e808d1669 0x24a43f381c11547 0x221c429800d10fe 0x154c2db400d82f6)) (q (w 0x24a6174866882f7 0x220c2758b2109f1 0x7143e48081181e 0x7343f3887f034e) (w 0x316c44d4b2190a6 0x1be437986ed10d2 0x308e2d985bb0ac6 0x308a615c01d1871))))) (q (q (q (q (w 0x14bc48f4c398302 0x16d426c84d31856 0x2b4a297c8950b76 0x2a8c1038b5b0202) (w 0x196c43f85d30ba2 0x30e43f3852f1846 0x31ea297c8531642 0x3aa297c52f0b82)) (q (w 0x4c407c82ff09e6 0x2b4e27784f88cb7 0x14be2a9852f188d 0x2eaa590c6a9177d) (w 0x22546154bab8c3e 0x155c6114c2b89a6 0xf241fe4c3989b2 0x15e4283888298a3))) (q (q (w 0x244c34c85370ac6 0x13b40068421083e 0x30e42a98c231856 0x214c297883b0376) (w 0x12bc25886e08a5f 0x13dc34086c69847 0x16e2245c4870916 0xf241994c2b83b2)) (q (w 0x48462dc2f11873 0x31ee2788c5e98f3 0xc3a245c4890915 0x29c06a4c7d8726) (w 0x21fa641c4dd18ff 0x157c3678c859862 0x21a444d8b49076a 0x9ac5ca8b9c990f)))) (q (q (q (w 0x298c44f868f112a 0x303c4418869112a 0x2e545bf4c8990a6 0x220c44f868f10d2) (w 0x32266448853181e 0x270a3acc71b0eb1 0x21a41d681b91296 0x322434d89131076)) (q (w 0x214a4a5c853190e 0x2d96297888716ca 0x1804410835b14ed 0x2c1c579841b10fe) (w 0x19d441d82ef16ca 0x1bbc44f869b1226 0x303c44184eb1296 0x108c2108869190e))) (q (q (w 0x26624a5c853001a 0x2cc444d86bd04fa 0x56444f8b950102 0xf041e3832d0792) (w 0x2c141c483ff0806 0x2014177866f05ee 0x6b41fc814d1126 0x14bc443894b0c02)) (q (w 0x10d42ec432d90a6 0x1b7c37281970caa 0x227c1ff868f0782 0x318433a86990d36) (w 0xfe421184210d66 0x20840fd8501035a 0x221c4a5887f0c02 0x226a0cbc8530a5e))))))))) (q (q (q (q (q (q (q (q (w 0x2c141c481970776 0xcb44a583f9029a 0xb541294b0590fe 0xc5e44a8317074e) (w 0x224e44988051331 0x268c10883171899 0x1a0c410894b10a6 0x227c373893a862f)) (q (w 0x14e42d38563062e 0x6b444a8c311826 0x14bc443894b0c02 0xc5e341867d10a6) (w 0x1f244eb80a10309 0x19d41c486b713e6 0x2c1418b889b032e 0x342118421065a))) (q (q (w 0x20840fd8b07035a 0x221c4a5887f0c02 0xbfc57941978a5e 0x3458381970836) (w 0x26ac623419789d6 0x25fc4e1819710fe 0x157c609419790a6 0xc5e34c88530c3e)) (q (w 0x94c449821108c1 0xafc0f28279065b 0x100c18783c1078e 0x1a6c34f8c6107fe) (w 0x6b418b889b0726 0x1a640a683f906ca 0x221c60788831226 0x20ec178894b0a5e)))) (q (q (q (w 0xc5e11d8853032e 0xafc0f281ef0659 0x100c18783c1078e 0x1a6c34f8c6107fe) (w 0x1a6442982f10726 0x3214609432d8476 0x222c196889b0abe 0xfe41b281ad062e)) (q (w 0x220c4898699029a 0x252c2978887181e 0x270c42981971076 0xc5e3248660832f) (w 0xcb609d81310835 0xf04230c00710d1 0x158c61386e50dde 0xbc40cb852f110e))) (q (q (w 0x18fc34685c30d32 0x1a6c44f85f7111e 0x220a35bc8531226 0x1adc49dc5070c7a) (w 0x65c3f38421083e 0x214c489869b113e 0x24ea35bc55f1136 0x65c3f38421083e)) (q (w 0xcb4085899c9277 0xcb6275868f0a26 0x221c1e083e708c1 0x11860cb88530a5e) (w 0x223c003832f0bcd 0x1bbc319863f10d2 0x108c20f86df0dca 0x65c429852f110e))))) (q (q (q (q (w 0x133c43f40078ac6 0x6f462245e78f92 0x45c23081a1034e 0x158c19688830a6a) (w 0x14bc443800d1276 0x227c29c81970fce 0x226c42989130d36 0xcb635b888b0abe)) (q (w 0x10d443f8aa30835 0x1f9c550800d0cb6 0x4dc0af4461832e 0x10da32dc1970fce) (w 0x30b4230865b0072 0x69c230c4eb1542 0x107c28385a71106 0x43429788870842))) (q (q (w 0x118232dc1970fce 0x11860cb87e7021a 0x179c0cb81bd0fcd 0x221c23081a70b56) (w 0x6d43f344618a5e 0x13bc38545e7832e 0x16c4348c530836 0x6840cf815f07ce)) (q (w 0x14d444f81170bce 0x107c23088831376 0x14bc443800d0842 0x158c0cb87e7021a) (w 0x14e4196883b0cb6 0x234049841a801b 0x67e228850e80b7 0x16a196c22b04ad)))) (q (q (q (w 0xd7c0fe825b120a 0x95c4a0841a88c3 0xa1c02d8a1d05fa 0x11844828a9f064a) (w 0x30a444581fd1876 0x1f9c44a835f021a 0x17b20cbc9c3032e 0x2e544414461846a)) (q (w 0xf0400386e50a0e 0x17b410889c1066a 0x170444f868d0c7e 0x223c44586990d36) (w 0x107c2fc85fd1226 0x65c41d82f10842 0x1e43f889b10a6 0x1c00686e7121d))) (q (q (w 0x179e13c88928a6b 0x179a32dc10d12c1 0x6bc1fe829b047a 0xc3c60983c91392) (w 0x1b1c35183891692 0x244c627889f0d9a 0x65c41d82f10a6a 0x34429852f110e)) (q (w 0x1c623861f0d66 0x362788512800f 0x65e34b813d133d 0xd241a1830112e1) (w 0x8a41ac825704b2 0x17e4300888f1042 0x4f4297c007112a 0x14d643f80070d2e)))))) (q (q (q (q (q (w 0x17c2ea80370835 0xd1c1a186870606 0xd6459a45e7800e 0xc0c1a446b7800e) (w 0x2084114805b0f93 0x214e2fc8601111e 0x1c09e86970d6e 0x214e42980068d6f)) (q (w 0x14d643f86b70a69 0x1c35bc3591385 0x175407689ca9117 0x179c177868702c6) (w 0x227c34883f31256 0x107c28589bb022e 0x220c44580070842 0x290c44f45e78a6a))) (q (q (w 0x20ec28380070ad6 0x220c210841f0bce 0x16c4e145e78a6a 0x179e2f3888680b7) (w 0x220c4458ab50e81 0x250a29ac5e70a6a 0x41c0b047418aa6 0x222c2f381c11127)) (q (w 0x222e34a888e8bcf 0x14d42f3812f00b5 0x8a412b405b800e 0x14be429852e8a6b) (w 0xd322f3c6f312a1 0x1b9c36348538d2e 0x311a44dc6a50c3e 0x154427b405b80b6)))) (q (q (q (w 0x1544374890e9277 0x250e11483489283 0x252e01c804302c5 0x1c2fc888b0a5d) (w 0x14be00386b710fe 0x224443f8435185d 0x16e02d80070a5e 0x14be0fe80f90649)) (q (w 0x2dda35bc5810db5 0xa34104488b8b0a 0x1a441f9834c92ff 0x26761a883229333) (w 0xcd24d5c39307fd 0xfb457849c39212 0x9d44ea89fb1397 0x2f224ebc2e505b6))) (q (q (w 0x1a4c2888513089a 0x7f417e83208a23 0x252616889489547 0xea432182d50cc1) (w 0xb5412c4ab58d9e 0x1a541a24af1844a 0x2c1634685ea95e7 0x17b42f78693089d)) (q (w 0x121428e8464960f 0x271634a89c49663 0x2cd631f868d0be5 0x2d261e683cf12a9) (w 0xa2c5b2c0450411 0x2e562e98b778ba2 0x2e6a5e4c5c11131 0x1fa25cdc2750752))))) (q (q (q (q (w 0x1fdc00c801d003e 0x13bc080870a9827 0x4844848332984f 0x30be1bc82749853) (w 0x30c636586c70526 0x1af401583f71661 0x30ee18786bf0622 0xc42622c1350685)) (q (w 0xe5c35f48899112 0x111c25e8518988f 0x4245004c4f8186 0x18be31785d698a7) (w 0x1cdc0928b0d03e5 0x2c363a687490e12 0xe5c18782810d81 0xcd402b850a98c3))) (q (q (w 0x126c2224c85824a 0xf242b58990990f 0x7740f08c7c9913 0x3236080879a9917) (w 0x1452318c3dd0c61 0x45453b4c8f827a 0x4e4097879a94ef 0x324e53b879a9923)) (q (w 0xbec1a482270202 0xd412b4c9586a2 0x5143cd4c9783f6 0xd4419f8c971933) (w 0x19c649433f81be 0x325406f833f068a 0x203a19fc35105f6 0x326e0fe8c958bee)))) (q (q (q (w 0x325c3cd805d04ae 0x20441a880df0682 0x27ea1a0c33f0d2a 0xd4417d8321102a) (w 0xd0c1578252992f 0xd041a88c970442 0xcfc34a88111936 0x14e427184f8867f)) (q (w 0x205c34d89a10cea 0x78c40a81e1074e 0x4fc64c43418712 0xd0411083ef0686) (w 0xbec191832503f6 0x324a19fc33f06a2 0x2064495813f028a 0xcfe1a882fb067e))) (q (q (w 0xd061a882fb14ed 0x1ff2532c22f14c9 0x1dc43d84c938bf6 0x32663008808992f) (w 0xcfe19f8c9b8ffa 0x75e26f81d701a5 0x56a49ac9350a11 0x187c5fd4c9d80fe)) (q (w 0x1e6a650c1fd193f 0x328e00c801d003e 0x1ff2652c4e31571 0x48419a4ca78c02) (w 0x18fc3468a129953 0x7840ef89a29957 0x32be3bb877e995b 0x32c637286810a31))))))) (q (q (q (q (q (q (w 0x32ce0f081df1951 0x32d634d856b0da5 0x1c2a65bc1b502b9 0x2343cd84ef02da) (w 0x45c1af8cb70126 0x77c19f8801066a 0x1f740868ca703c2 0x202419f88011966)) (q (w 0x32e634686de996f 0x45c65b89111015 0x20640f081df066a 0xcfe19f8801195a) (w 0x188c4fc8aa304e9 0x7f412985d3044a 0x1ff417485c106b6 0x20542fe8601101e))) (q (q (w 0x2002488c33f1006 0x24444044cad9812 0x17bc2568b069223 0x1bbc31f8704996f) (w 0x32060df8c809977 0xe7e1ad839f1545 0x241454f8a9b0f35 0x2524129825b00be)) (q (w 0x200c1ad8815073e 0x323254dc1fd067e 0x94c02f8a9b006a 0x7f41cf894904b6) (w 0xcfc401881506b6 0x325448888111926 0x263201ac9111022 0x12dc227433f87c2)))) (q (q (q (w 0x2340ae49118bda 0xc0c3cd498d8272 0x26340ae83490126 0x59a3cdc6950452) (w 0x77c19a498d8126 0x45c0b04a9b83c2 0x2a6e40181cb1536 0x200c54d8361194d)) (q (w 0x1e6e3cd8ca69537 0x3244300898d0ff9 0x72c2fc88110f36 0x2a6c400880306ae) (w 0x1ffc08388091916 0x322c3ff479b806a 0x152c651498d806a 0x143254dc8150aba))) (q (q (w 0x2a4c2274c8b829e 0xba42f682590c82 0x1ff42e082291792 0x17f43008811101e) (w 0x244444c4c8d8bf2 0x140464688089223 0x2022646c98d1006 0x323434a88110bf2)) (q (w 0x32341aa8c9a991b 0x2002646c98d1006 0x1e6c3ee8c8d1952 0xd123cdc1e103be) (w 0x7841894c8d8602 0x324601a87ff03ba 0x324e2ff8a91101d 0x2b8a64ac3890821))))) (q (q (q (q (w 0x1a0427e4ae38712 0x3861b080e0994f 0x20643528ae3061d 0x1e6c40b81dd1392) (w 0x7840ef80350ffe 0x1ff45908c929953 0xc3c1c480e1082a 0xd43ff81dd102a)) (q (w 0x200c0df8c090782 0x1e6c40b81e11952 0x1e6c37a88169643 0x2541698a569813) (w 0x272437388189927 0x77c5908c091006 0xd43ff879b102e 0x2d1c55c4b218fba))) (q (q (w 0x2b8c3408c6e968f 0x3ca604c79b102e 0x3c002839b0eb2 0x1f723acc26504ba) (w 0x7740f0830f1812 0x16ea604c0350ffe 0x1bcc40b4ca9895e 0x1d6265ecc090f36)) (q (w 0x1a8433a47598f36 0x32fe0f181e109ca 0x49e1fd81271321 0x15ac007800b0b52) (w 0x330e23e85409983 0x330466181270b4d 0x1b9c40c856b197e 0x1c6439087230f2a)))) (q (q (q (w 0x3244187875901e6 0x2c846048cbd101a 0x3c005800503c2 0x1ffc3cd881703ba) (w 0x6b42d34005806a 0x329440b400b8ad6 0x1bcc57141278f36 0x78c09386750d32)) (q (w 0xc3c076879b102e 0x1ffc64881e103ba 0x2c093c80d006a 0x315447b4721800a) (w 0x1a0414a83df09fa 0x1b2c367816f1002 0xed40c781891966 0x1440a8c9101da))) (q (q (w 0x1e6c40b85510dee 0xf4447a4723838e 0x53c3ab85090ebe 0x32cc18785a70736) (w 0x1c8c406856b1922 0x7740f087211006 0x1e6c132826104ba 0x1c8600280350ffe)) (q (w 0x16a40a783d11321 0x1d743af87931986 0x98412e839b0eae 0x9762b5879b04ca) (w 0x2d5c24d866d1375 0x11f43c7874704c3 0x9740d685a91986 0x324465f8cb3061e)))))) (q (q (q (q (q (w 0x20140ee81e10ad6 0xd43ff879b1026 0x2992002c721000a 0x14093425d8d2a) (w 0x49e1808a7e800b 0x2f6a132c4c30b51 0x1a9418783890abe 0x7740f080051032)) (q (w 0xd43ff879b102e 0x14345398934800b 0xd0c1a281170d0e 0x25b21cdc56b0d2a) (w 0x2054651449b81da 0x1c8e1c4830e8e43 0x19a432484870e41 0x11410482d50cc2))) (q (q (w 0xef41d485d30ba2 0x2f944a8867f0d4e 0x1c8601a88150c3e 0x1ffc0ee81e10e45) (w 0x157c3904723806a 0x13f421685cc8e43 0x77464880ed09d6 0x185c002880b03c6)) (q (w 0x1c8440787230d9e 0x136433445cd8abe 0x13ac55c47218c4a 0x26342e688168e47) (w 0xf041aa8cac8b9b 0x200c17484150832 0x32643fe81b90b9a 0xc3c1c485cd1006)))) (q (q (q (w 0x78401a87ff03ba 0x159c3be8bb88b9b 0x144098805001e 0x13e42238a9a801f) (w 0x13ac2fe880f1792 0x20423abc0051016 0x3b440487570bf2 0x1be42e647579922)) (q (w 0x20040ee894e8eb3 0x1d7601a87ff0eae 0x169c2d584c9001d 0x19d440484f90a72) (w 0x1bd427588170d36 0x45c62187dd029e 0x78c0f081df066a 0x20042e680051016))) (q (q (w 0x3b43ac880d0eae 0x2a6c27c400f8eba 0x1a5c2898515096a 0x7840ef89a31002) (w 0x1440584eb1006 0x268c0a4880083c7 0x7840ef80ed03c6 0x3c40180051016)) (q (w 0x1bbc401400f9922 0xc4a0efc817131a 0x1ffc0ee81e10936 0x1440584eb006a) (w 0x3c40c85cd03be 0x16c3f340059936 0xd62118788801f 0x16fa02dc4230f0d))))) (q (q (q (q (w 0x1b9c65541dd8846 0x7861a88ac683bf 0x29ea0f1c2ed1671 0x303c007449b8d2a) (w 0x173634b8a5e8b7f 0x14ba3abc6071661 0x152442a452f86be 0x6060c0800e8eb3)) (q (w 0x2b923aec693189d 0x1a3c547475f8cee 0x1e260db8bac8f0f 0x17be2f786790be5) (w 0x2e9a297c2ff0a5d 0x17fc46645f389de 0x242c4b4479b8bf6 0x2fc23eec55f0226))) (q (q (w 0x20c3f547e7951a 0x7c4189408394c2 0x1ffe37489b48ffb 0x19a2400c6ed1865) (w 0x1eaa401c62705ca 0x123c36747858f0a 0x139c08d850a891f 0x20263488b2c900b)) (q (w 0xdc61b783710661 0x32e2405c12102ad 0x2d7a406c6a50dd6 0xee4367480f91a2) (w 0xd7c57448118c4e 0x205608d85089027 0x15d240bc5ff1069 0x238c3a5c74b0f2e)))) (q (q (q (w 0x10f42854797913e 0x48c17c83349033 0x25a60ec816690ab 0x24c4c6c1bf02cd) (w 0x23624c8c35d021a 0x17e446d4a5f8bf2 0x29ce32686e494cb 0x229453dc5fd1181)) (q (w 0x4cc0968822951f 0x4341d683289537 0x92c4c64ab986ba 0x263655c835d021a) (w 0x13ec212808d132d 0x434191868905fe 0xeb44c6899106ba 0x264665485b4931b))) (q (q (w 0x16da55cc5590d99 0x16922abc4d90aae 0x1dfa563c51f0a46 0xbec4ce4ae58a46) (w 0x2ba60d48490933b 0x62415b8291185d 0xade0d0894d030e 0x253608089050be5)) (q (w 0x5c2c181410a21 0x1a842b786d29643 0x2cc663986d4965b 0x255259cc7750889) (w 0x2d7e002856f0ae2 0x2e9e26d84d50031 0x13f25d6c6e91011 0x11f42d34bdb8d0a)))))))) (q (q (q (q (q (q (q (w 0x144f0447d8b52 0x2236002888c93c3 0x1c0237ec0050df9 0x141fb4701800a) (w 0x1c0e002870287ef 0x1d32384c0050e11 0x143a7474d800a 0x1d2600287488e9f)) (q (w 0x1d12383c0050e0d 0x141344745800a 0x279600289e484d3 0x2e62095c0050255) (w 0x144aa4b99800a 0x2e260028b8892ab 0x4a1cec0050739 0x142494013800a))) (q (q (w 0x2bb60028aec8927 0x300a5aec00516b9 0x145a44bf1800a 0x222600288889693) (w 0x2c32601c0051875 0x130c3344005800a 0x13144aa4b0d857e 0x1c243a1821c9813)) (q (w 0x21742fb885e981f 0x30ce3bb8790985f 0x1c243a64c3b9986 0x1e0c16389549887) (w 0x31564808348989f 0x1ce2639c5c115b9 0x208a648c1f30e12 0x231c00f8019003a)))) (q (q (q (w 0x326e1fb84649933 0x328e2b0854d1825 0xffc20183c31711 0x8641e789c0994b) (w 0x1a5c0a185129953 0x6540c74cab89e6 0x12342474195831a 0x96401b8252891b)) (q (w 0x32b634186c6891f 0x2ab2659c9eb0bdd 0x1e3c29f4aad86a6 0xac648478f8e8e) (w 0x1052648c30f0622 0x141a65cc2930512 0x1c9265ec5710876 0xd444f347258e02))) (q (q (w 0x8ac22685f0997f 0x15943bd4cc18d26 0xa7c31d4cc38ad2 0x259c11089c6998b) (w 0xd4c55549c78686 0x25ec37241098212 0x250e34a8942998f 0x332617881210665)) (q (w 0x20c2665c2290be9 0x31ca666c60105d2 0x1842274c738d2a 0x2b7634a8adc999f) (w 0x2a62668c4390bdd 0x4345f983231832 0x184c30880e89533 0x17b403585ea81d3))))) (q (q (q (q (w 0x334e30986111833 0x111266ac1050fed 0x318a66bc77b0ee2 0x4f41a44c63889a) (w 0x336e2fc88ac99b3 0x1a2a4b4c10b12d1 0x184c30a84eb0d2e 0x337e34686dc99bb)) (q (w 0x15ac670c1211385 0x17ac10886931176 0x338e30986110bde 0x2ce2672c1210a19) (w 0x1a6c35d4b3987ee 0xd3421c86fe99cf 0x33a634a85f50dff 0x22b2675cc4d11c1))) (q (q (w 0x19cc6054ccd999a 0x2d942e84ced866a 0x139c33a4cef8ba6 0x33ce091850899e3) (w 0x58a5f6c68d17d9 0x22b267ac13101f6 0x1941bf4cf78c02 0x33dc4184cf980d2)) (q (w 0x9c40db8cf899f7 0x15ac0908a0499fb 0x34062b5850c99ff 0x109a230c44d08c1) (w 0x7240af810301ee 0xbec1a98a669a07 0x13ac09b85129a0b 0x6b42b587f71176)))) (q (q (q (w 0x1a4c45d4d078ac6 0x113a683c56b1a0e 0x2c1431e8d0999a6 0x1fdc68388e50d1a) (w 0x184c2398611035a 0x1002683cccd10f2 0xf046668879057e 0x184430a868d0dca)) (q (w 0x218a685c8c71a0e 0x1a4c2f68229137e 0x342c472856b1176 0xafc30986111a0e) (w 0x231c67d8ccd10f2 0x234449e85d29a0f 0x184c307827304e2 0x184c3088adc84e7))) (q (q (w 0x340408b8d02927b 0x1a4c21c8cfd1176 0x1fdc04a85ed0bde 0x10040d787d7035a) (w 0x239449e88630792 0x231c15f86130c22 0x2b7667d8ccd10f2 0x84467eca0d0661)) (q (w 0x341c47283c915ba 0x21e467d893d10c6 0x33541944add999a 0x27041c481ad1096) (w 0x84412683fd0802 0x1b9407485ed0782 0x24f44318add0d1a 0x184c3088615118e)))))) (q (q (q (q (q (w 0x33ec6668879057e 0x43c07e876a81d3 0xf041fe83890652 0x184430a868d0dca) (w 0x8ac6668879057e 0x1dae67d8247049a 0x268c1c482ef0641 0x91c3b588e518a2)) (q (w 0x33ec15f8211049a 0x302a3b5cccd10f2 0x2c1a56ec1211602 0xf2420081a719f2) (w 0x17b42f7868d11ca 0x11cc13886110ed6 0x21e419582bf0c26 0x2ae4470476b999a))) (q (q (w 0x18541fe83890726 0x333443c82bf0c1e 0x239434686e49573 0x184430a83c10792) (w 0x1dac55c884a9603 0x333443c8b0101d2 0x18541c98cea81d3 0x24ea3b5c3890c1e)) (q (w 0x13ac60a4ab989d6 0x24f44314b018aa2 0x3a667d80e919ab 0x1a3447283c912c9) (w 0x22ec49e85ed10c6 0x184c308806b089a 0x158c67d8ccd10f2 0x1d12675c43901d2)))) (q (q (q (w 0x3a267cc73d04fe 0xf2467e4d018b2a 0x21e46808d0391ca 0x8440748563199a) (w 0x1a4c30886130bda 0x11cc675844f19aa 0x1a546654cd599f6 0x17ba665c6130c22)) (q (w 0x2c146814ceb8c22 0x332c4318ceb0422 0x333443c86130c22 0x3354074856319f6) (w 0x2f865f088e481d3 0x2f82665c2fb0689 0x184430a83c10792 0xf2434788e497c3))) (q (q (w 0x1a3c35b4be197c2 0x255230ac6110c2a 0xec0c446b78552 0x15c46014ccd8316) (w 0x33ae0d6840099ab 0x3a4680ccdb11b1 0x340e035845081d3 0x184430780e90cc1)) (q (w 0x342e34d86bc9a0f 0x17b443182111391 0x34363098611127a 0xf24687c56b0dad) (w 0x344e2b585a49a23 0xc3a622c3c11889 0x1942284d1583d6 0x184437786609a2f))))) (q (q (q (q (w 0x2d7268cc0e90c1e 0x1d2268dc0f101de 0x17f44564d1d95da 0x15ac6724d1f84e6) (w 0x184c30785d099cb 0xc4413f87489a43 0x1f40a88aed129e 0x54617888950c0a)) (q (w 0x17f42168d2111a1 0xf3c1e6815108b6 0x2c1c10889c1066a 0x347c42582f11982) (w 0x130c30984730c22 0x1a4c23088ad0872 0x338c21c8ce51176 0x3a4331861304e2))) (q (q (w 0x2394195860f0c22 0x20c20a8cd011a32 0x1804418442d84e6 0x22b452f893d08c3) (w 0x1be4463815110c6 0x3bc64d415190f2 0x338e179830e94bf 0x34062b686350da5)) (q (w 0x5463fb81511a0d 0x9cc0db85c316dd 0x16ac1c4884b0a72 0x8445f083ff1382) (w 0x130c2708863089e 0x24f45828cd30bda 0x11cc2368611070a 0x166c07486130c1e)))) (q (q (q (w 0x2364230868d035a 0xfe42cd86fb0bf2 0x2dbe3fb81510d66 0x22ec66080c306fd) (w 0x236449e88630242 0x6a40ac81170bf2 0x16bc26f87d70102 0x9c430886630b5a)) (q (w 0x3a4309860f08e6 0x2932061c6ed07f2 0x30c46342718aa6 0xdfe38387a48187) (w 0x1fdc5b780c308c1 0x4fc51d40c382a2 0x22b2230c4ef0606 0x183c30886610186))) (q (q (w 0x337443140c381d2 0xc3c45d83c905de 0x16a43b5856b07fe 0x174c261884b03ca) (w 0x1844468866304e6 0x17f407486130c1e 0x239446381ad115a 0x198447086e70de6)) (q (w 0x18440a880c319f6 0x30e3fb80e90c1e 0x5463a482150e05 0x9ce34e851d0d75) (w 0x16b608d811f07ed 0x16be34f838f0d79 0x113a3b5c35111d9 0x6b44d547d780d2))))))) (q (q (q (q (q (q (w 0x23b61aa84168fef 0x484027804d19d9 0x8743a2873c9357 0xf2c1e2874c9477) (w 0x23b61ef88ec949b 0xcda519c1111465 0xfc0c74b6f8422 0x18042fe842c97c3)) (q (w 0x335266ec8ad085b 0xccc47880530246 0x238434d83931392 0x18441e486610de6) (w 0x3a444a860f0c0a 0x24f443182f1118e 0x33dc4188cdb11b2 0x29f2470ccdd1096))) (q (q (w 0x231c074860f0c22 0x22ec3498d0c94fb 0x20c466d88d911c2 0x21e466e884b19ee) (w 0x140422748e194fa 0x1a345828cd308e6 0x236430988e111ca 0x185253ec61119b6)) (q (w 0x239453e88bb0dda 0xc3a30ac8c711c2 0x1d14380839103da 0xa942f2821d0e7a) (w 0x49447a86d91376 0x28144e483c90246 0x2d3444a860505e2 0x3ca0f6c6150ad6)))) (q (q (q (w 0x17aa302c7490e36 0x14f452a48959a12 0x23862b28464918f 0x1d22502c1250e05) (w 0x1c640794a558786 0x1a3444a46fd8dfa 0x225630984730c22 0xff44e0823d061d)) (q (w 0x29f60e58892847b 0x239262bc1af18ad 0x10b4425889503da 0x20c449e8863115a) (w 0x22ec66d88d919ee 0x57408b89c283db 0x15ac12c80ed0422 0x7940ea8095129e))) (q (q (w 0x22542e984e111ca 0x22b42fe88d10cc6 0x21e41b0898d1096 0x11b430888bb03da) (w 0x3a4309860f08e6 0x218c30a859b0186 0x236467b8831127a 0x92c67a40e999b6)) (q (w 0x17442e98b5b0492 0x2c1c45685fd11a2 0x33dc41880e91982 0x184c0618cdb11b2) (w 0x30e30884730c1e 0x3a6039811f02ad 0x142a0eac5891759 0x7b62d683f70886))))) (q (q (q (q (w 0x69403182b3046d 0x6ec4cc83f300c7 0x10b62908674846f 0x2f2a11bc589046d) (w 0x15c4283846d8946 0x14862c4880088e7 0x183e1f986ed0dc1 0x77a308c63f0b12)) (q (w 0x186c35e461387e6 0x20061e08ac28c2b 0x2032418c76107a5 0x1a7c35e480d87ce) (w 0x17862f086749097 0x213a431c5e5066d 0xec456248799256 0x7bc18a489596fe))) (q (q (w 0xe5430a48ad8722 0x4141a989768c2b 0x23461a989889177 0x17c246cc38d1095) (w 0x2dac1a348e58466 0x234249ec6770d32 0x182c33a48d185f6 0xe4418a460b8c1a)) (q (w 0x1a84232497783ce 0x1b6436b84a31313 0xbc40f388fc958b 0x2cc03648fd83d6) (w 0x1a8c1b786d680db 0x18fc2e08b04960f 0xd63bc803496ff 0x338a5d6c3b510a1)))) (q (q (q (w 0x1b142eb4cd3871e 0x336e056818e99ab 0x337637986f510e1 0x2c424bfc03d12fd) (w 0x372671c69107c2 0x17045c340dd8246 0xf8436f4b878d1a 0x1bcc4214cf58d22)) (q (w 0x33ee33f85d099ef 0x1ffa683c6f310b5 0x1ca23ffc68d0c9a 0x85c22247298246) (w 0xf6e06183da842f 0x246213ac0c304e9 0x30c3e549198186 0x27a606189e88f97))) (q (q (w 0x2762386c0c30e19 0x30c38249d98186 0xea606183a88e0b 0x27e24fdc0c313f5) (w 0x30c53149f98186 0x29a60618a6894c7 0x25c2493c0c3124d 0x30c4bd49718186)) (q (w 0x274606189d092f7 0xe9a55dc0c31575 0x30c56543a78186 0x259e06189669597) (w 0x25aa00cc0c30031 0x30c170496b8186 0x76061801c85c3 0x2bf200fc0c3003d)))))) (q (q (q (q (q (w 0x30c5d84afd8186 0x2e760618b9c9763 0x2f525d7c0c3175d 0x30c5df4bd58186) (w 0x1f4e06187d2977f 0x29d255bc0c3156d 0x30c4e64a758186 0x30c60618c30939b)) (q (w 0x2ad24a4c0c31291 0x30c4eb4ab58186 0x2e6e0618b9a93af 0xada5d3c0c3174d) (w 0x30c64042b78186 0x32ee0618cba9903 0x32ca663c0c3198d 0x30c4f54cb38186))) (q (q (w 0x30e06189c693d7 0x20e4427880d108d 0x3c06c8724901b 0x6fc0e387ee8e4b) (w 0x342600c883c938f 0x1d32686c1450685 0x1c1c1cc4d19878e 0x1d2e5a4874a8733)) (q (w 0x347e00c801f0f79 0xb6c690c6431651 0x744034d23845e 0x23b2692c019003e) (w 0xbc464248ed85d2 0x2fd60fe8bf49a4f 0x34a659e864714c5 0xf9c37782e90dc2)))) (q (q (q (w 0x7c00e8d089a57 0x34b631185d29a13 0x117c2ba4d2f83f2 0x2524207445f88ba) (w 0x7c3cf45759232 0x252420b4d318032 0x104c1eb89489a67 0x25245704d358832)) (q (w 0x2b8669a83a31576 0xe9c69ac3f51841 0x34e61fa82749a6f 0x9d41808191070d) (w 0x28402340c38186 0x6461c986c0808f 0xff21c3c66f061d 0x34ee1878c9104f2))) (q (q (w 0x34f61c583910e99 0x142a69fc3870d7d 0xfd45394d41887e 0x2a43de4a738d1a) (w 0x6240b7816d04ea 0x4946a04d43831e 0x35161c889549a83 0x2df63738d3716f9)) (q (w 0x6641d482d30199 0x34de0508187031e 0x5626a3c0b90199 0xb7c13a407180e2) (w 0xea46a14d4985aa 0x352e0b782749a87 0xea40c78189014a 0x353e39981f29a9b))))) (q (q (q (q (w 0x9d265fc1fd197d 0x30a1f4c3ef07d2 0xf8420882d105ba 0x35462a68b088187) (w 0x354e2c785971611 0x1fa215bc16d056d 0x32626aac0fd021e 0xc3a6abc58f0b2e)) (q (w 0x250a6acc39103de 0xb7c3304d5b8606 0x746984d5d8c7e 0x347e00e8d1e9a63) (w 0x250a1ebc3d704e9 0x2a2413a4d5f85f6 0x1a1c44c4d618752 0xa8410e4d639286))) (q (q (w 0x359e42a87291acb 0x15d26b4c22915e5 0x1a1c1a2457582de 0x35b62ba81889ad7) (w 0x2ba6b7c40f05ba 0x614207849505ce 0xb9e2ba89191ada 0x2b8224ac1c710b5)) (q (w 0x17b22bac6f7038e 0x4b415b4d6d93d6 0x106416e8918856f 0xf741eb40e181c2) (w 0x2ab634a8aac87af 0x35c609f81451045 0x350a6b9c3ef12f1 0x17ba6a1c2250456)))) (q (q (q (w 0xa041874d758cae 0x35e626985b69aef 0x1be44e64d7b8de6 0xfa44ee8274939b) (w 0x1be4379887a9afb 0x360658f83fc9aff 0x33ee5f2861f19f5 0x360e247820f04a5)) (q (w 0x5826c2cbbf0829 0xe626c3c1350382 0xf5c4bc4d898506 0x363666782589b17) (w 0xb9a6c7c1f91415 0xb9e1d688ef126e 0x272a477c6430bd9 0x27ca49bc27513aa))) (q (q (w 0x4840aa49cb835e 0x36462c38d7a93e7 0x1b1416a86490cc9 0x1bcc5f24665874e) (w 0x2a7450582748d8b 0x96c15683a71546 0x4b43de4a0b84ae 0x364e04687b89547)) (q (w 0x3656049808d0f65 0x365e08289fb0651 0x17b26ccc7031985 0x282a6cdc6d50c66) (w 0xa6413a4a0b83fa 0xbf40fa82749b3b 0x367e4fd83230652 0x83a6d0c1ab0fb5)))))))))) (q (q (q (q (q (w 0xa9436a4da3802a 0x369e32886e49b4b 0x10aa5dacbb51595 0x282c6328093011a) (w 0x1c12505c1fd0a5e 0x36a653183b10c8e 0x15562a285551a11 0x240425b8d491b19)) (q (w 0x8a44a18d630602 0x36061e58d809ac7 0x17ba6c6c07502ad 0x4cc5514dab8c66) (w 0x4cc09687b89547 0x36be15682389b5b 0xcd4249c2a10925 0x18726d9ccc91b63))) (q (q (w 0xfb44ee4db586fe 0x36de25b8cce93bb 0x16ea6dcc3ef0699 0x4e43d14dbb89b2) (w 0x5c40c34dbd825e 0x124e1cb84929b7f 0x326a6e0c73f1985 0x310a64dc4430882)) (q (w 0x10e46d54dc38436 0x371622785f49b57 0x284a68cc3c31a31 0x284e346864d07ea) (w 0xecc1d189191a65 0x25aa070c1bf01c2 0x23bc13a4d3385a2 0xfa41a686870602)))) (q (q (q (w 0x1a940614dc78d2a 0x34da061c35515c2 0x372604a8aa30206 0x372e09681330f4d) (w 0x37362c785971a3d 0x2b2a6e7c3a90d95 0x1b2465186270b2e 0x1a945e983a90d96)) (q (w 0x15862b08d509597 0x23f267cccf90439 0xabc4b548fd83d2 0x3746032844e9aa3) (w 0x1a9436e84bb15d5 0x277e0d589de9ba7 0xf6a6eac1ab1939 0x189c48c4dd78c4e))) (q (q (w 0x376e36484111bb3 0x18fc0ef8dd70cc1 0x17fc4604dd7956e 0x187c1074ddd9052) (w 0x378640b88d49bbf 0x17b25f6c64d17d9 0x17fc3f84de38c9a 0x379e2ff881a9bcb)) (q (w 0x31c42274de9908a 0x32cc30f84ad0fe2 0x2aec32186670cc2 0xe8c1d989eb05d2) (w 0x37ae177849a98e3 0x2aec1d983db17d9 0x15d61aa857487b7 0x1e8a5f6c9191b09))))) (q (q (q (q (w 0x361600f8019003a 0x1252699cd330829 0x8846c144958242 0x2eac5df4d8386aa) (w 0x1a9c3208b089757 0xa142468a910cc2 0x174c67785d10516 0x21cc43a861f0b82)) (q (w 0x123611d85ff0bf6 0x378a6aec6271ab9 0x378e346827513d6 0x21b26f6c6250cd1) (w 0x193c2f64def8c02 0x1aa4584827513d6 0x2c3a327c6770d4e 0x9d26f8c63f0c82))) (q (q (w 0x2e343678df38c4e 0x37d6365867f0d52 0x113a6fbc2db14ad 0x36442f78dc7028a) (w 0x37e61d481bb045e 0x198262ac69518a9 0x37f64778dfb855a 0x37ea6ffc12704e9)) (q (w 0xa142e942b5856a 0x15343664dfb99de 0x8446d5454d8d4e 0x34e61f68d389c03) (w 0x19fc3548b8d04e9 0x37e63218df89c07 0xef41d485590a02 0xea41de8df89c0b)))) (w 0x1bf3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,1108007568822427798),(7,548888),(8,8191295734861366821014),(9,2435204416456364179460),(12,119860593524869),(14,119860593524871),(15,119860593524883),(16,657604719426961424),(25,7674638256168252850309),(26,262474119626695511910847709250),(35,7231862348606625349765),(45,218259904036963),(49,69521425837986203972141206),(54,7305658333200229924999),(56,144128933447737351),(65,83572547723273),(97,77380661434330680267301033),(110,26297162090371741957390355),(112,9445872482560236658841),(114,1153060608667254977),(116,391835709247488007),(132,8449433044008532385925),(147,1126004373065261239),(149,25994340335139282386731012),(168,17613609726801645310645872814238875652),(186,1126021967399051411),(189,1153045214564843680),(192,15101206595),(200,563009333223759925),(202,1004423675800354956),(203,122060220588185),(207,74357424408490929508958342),(234,140204712927415),(235,8301827550826086908040),(238,213861857525859),(239,140204712976574),(240,824258248953725061),(241,140200686092433),(246,1012666085185398941849200246788),(249,10773348923201055662084),(262,68915560935102388437680265),(267,807160482324201356930176049158),(270,10847144907794660253702),(271,10847144912193109417990),(283,77077507516117049700319382),(286,19647332235249081842548777),(302,1071983720276615343),(304,4685909891720273322016),(306,114905475432480),(308,1806001728584532012),(310,9445804942310728138925),(312,123709488234656),(313,68726725271643),(314,12483674284),(331,563017030878896181),(337,30239925592079),(346,140753327480999),(347,8191345248616261517459),(368,106115355779217),(371,7121271974300468117652),(395,1153051260871901359),(406,8523224517304988532871),(415,77380661164109754487087264),(416,100617462030469),(417,855785096552431766),(421,101167217877125),(440,33539064520742),(442,441397847553171511),(447,1643872141999194156),(449,1108009767241474203),(450,1148547662855405744),(451,67623992074276),(460,32038895677780574549164076),(461,571985728915503451014106456151),(462,37480611392548597437677612),(463,1031430430090764457),(467,139100905971886),(468,16980091054),(469,1139548159779504316),(491,106115691372716),(493,1148557008704118973),(500,12819292332),(507,1842008532686258180),(525,80273342496835),(526,114905475432540),(530,108311694327940),(531,109411205955716),(532,116008275722372),(533,124804368744580),(534,441403896880578610),(535,1459221259950268420),(539,125358017388676),(546,12027736546106405347334),(551,117661570228358),(552,126457663250566),(559,1576329145255452749),(560,1499283),(562,15053020595190753755202),(564,112709740839044),(566,572025878461669447),(567,113809252466820),(569,572025877991931983),(570,120406322233476),(571,106115154387079),(573,130307430326404),(574,53332622811168),(577,563017029805252677),(581,140754468610253),(582,9445872482010211549225),(583,828759099802173573),(584,292766964148076561),(585,311998672742776795077575876647),(586,58337386136381010359820311),(589,1040432681274720431),(594,38387453479846891496267846),(596,9445602264933595545769),(597,1031425481885761669),(628,1751949738842415122),(648,1040453574142902404),(651,3285287),(656,1148541614802862225),(663,1031423831812808851),(666,8523224525001905701000),(678,139104060399804),(682,9335065932723052249140),(683,1153045214564819104),(688,1139532215585603648),(698,1139534413736370345),(699,936832844864536709),(726,15089828501747556081668),(727,68726724976693),(728,1153045214564942031),(735,5839020087),(742,118210789040263),(752,4501505510174120886311),(755,1139536614907412668),(759,130857387475110),(761,15302303891),(770,262460819450183656762079592452),(773,7181320242),(775,1148548761964495031),(776,140203236532407),(777,140204712976567),(778,563017030409134125),(782,1639370194458083372),(791,8449626711987856973988),(792,74356059178275094828277929),(797,1648378493358686254),(798,17114521753),(807,5132071145447398808062694136291392),(809,1144045712428351662),(812,131407076188294),(813,120960708944025),(818,633901772826603069157905178793),(821,15302393920),(856,1144052860663316666),(859,2251609936497372893390938420232236),(866,1139548160047980764),(880,1153061708313116862),(881,138003609215111),(894,2435078315666797805572),(895,609126650398519927660924878935),(896,1769950938648330244),(897,1787965337157812228),(898,9445868003702573760684),(899,1751958533056086060),(900,1823994134176776196),(901,7748447747163028619411),(902,9076626847213997441172),(903,3252489),(904,3318025),(905,3350793),(906,3285261),(907,3350799),(909,3252501),(910,14765711541),(911,3318037),(912,1153060607928934576),(913,139103322169492),(914,1992356458997481521156),(915,3252503),(916,47832917008403),(917,3219739),(919,3318049),(920,3350817),(922,3219749),(923,3252517),(925,3350821),(927,3252519),(928,140204712927420),(930,1769972931565568044),(931,14352044320389790793794),(932,1783483730447679532),(933,17614218290707897049534109230584750124),(934,1819512527466643500),(935,1842030525603495980),(938,3285297),(939,15053034108739421585474),(940,17181941979),(941,16980263093),(942,571993285661066193087746924678),(943,9261305965378909757502),(948,3350847),(949,9076653868811761819798),(951,3252549),(952,3252551),(953,3318087),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1787978535861379090),(959,1801489334743490578),(960,1837518131762454546),(961,262470492148165809933201719312),(962,2990417),(963,5172633490890096238072543470485671),(964,62871226962398830050476096),(965,3219821),(966,3252585),(967,32040076413534073967444034),(969,3318109),(971,76771438557433324471173196),(972,3318111),(973,15436906537),(974,80273342496875),(975,756685010740740136),(976,1026900988382969956),(977,80273342496840),(979,864771401797632064),(985,1134987379439861884),(988,1143994578694602878),(989,963850593599782998),(990,819735405523927094),(996,9076626847212990808211),(997,8523251547150365327510),(1001,8301980702354099962007),(1003,117661570228375),(1004,121505699561488),(1006,17181941941),(1011,1884328),(1012,684627416702812184),(1019,4612122903329531928601),(1022,454892702778163205),(1023,9408979015306290380975),(1024,105011884302446),(1025,1153060606787821713),(1026,47833453633555),(1027,1035908187637710950),(1028,1153061709319749815),(1029,391843405828882440),(1030,76472749255711231345950772),(1031,1026940575633997924),(1032,1153060607593193645),(1033,846776247694729369),(1034,423386199231766547),(1035,139649252048997),(1036,463918595878494230),(1041,1008886589873487968),(1048,14462814842529937571886),(1054,810728206269186100),(1061,68726724984891),(1065,7932955736241568268438),(1066,47832447107091),(1073,4095641094161963606038),(1077,7084373967159050666048),(1084,55617340021349719261298740),(1088,8449491560009442959410),(1090,1867817),(1092,2150098844208105591415719610859524),(1093,9445881522749001441487),(1094,2150098844208105591415721020260358),(1096,887309742174822532),(1097,101165808427158),(1098,9445881518899099869374),(1099,1040455772025577638),(1100,1040455772025577641),(1101,140204712960220),(1102,1153052361860325581),(1104,9445872513899875238061),(1110,454899300049461268),(1117,139100503318681),(1123,563003284902903825),(1128,9408663735840623763606),(1132,68726725025851),(1136,1010191112170186332089059213378),(1138,9076838540037124972679),(1140,463922444504809545),(1141,463924093772251215),(1142,1153027619761234080),(1143,1108012517094187174),(1144,69827377741886),(1145,779213455983067284),(1146,69825297276990),(1147,108313439240333),(1148,106115020243097),(1149,1148536116574019782),(1150,21103644531929143198848045331077283846),(1151,113260906021007),(1152,130857387319462),(1153,1153061708313116883),(1154,8449437547607555735699),(1155,1013432525396541492),(1156,51682885394454),(1157,16846127252),(1158,34088551882774),(1159,1153061709319864540),(1160,609136323133382032338839715974),(1161,67074706038837),(1162,84122774044758),(1163,833250047998459944),(1164,12953575596),(1165,869295893421146248),(1166,1148557007965921468),(1167,120960373399705),(1168,9298023808193998979227),(1169,1153061709319733436),(1170,1148557007965921461),(1171,1153061707843354796),(1172,1153051260939149481),(1173,1148519072331612310),(1174,139103590695108),(1175,833201119059836952),(1176,58035228545044531001163830),(1177,1108009217821393049),(1178,572017632124526614),(1179,1148521271220617388),(1180,833265441161150488),(1181,139103322128580),(1182,75866884406893704238850142),(1183,572024229194113079),(1184,140204713017569),(1185,8523224525002509721750),(1186,125359358795872),(1187,855768601864618126),(1188,106115355779241),(1189,887310291930628229),(1190,101167217844371),(1191,30240126828564),(1192,1153060608197492924),(1193,1153060608666992819),(1194,262470492037476332793191841836),(1195,140203773083820),(1196,103366442524819),(1197,109413554888838),(1198,9076626847213796114495),(1199,9445881489759491457177),(1200,14765711508),(1201,9408695262688423854230),(1202,572008835561603134),(1203,9408668240540568223894),(1204,8301904129062719258757),(1205,9445872497403912134830),(1206,16980263060),(1207,833250047327371304),(1208,105015844151461),(1209,140754468577468),(1210,1071983718196240553),(1211,292763115857453076),(1212,7010591510958125162646),(1213,140200551833772),(1214,6641553030194527731764),(1215,98967322140813),(1216,1013394038865428616),(1217,69825498669118),(1218,950360688727212182),(1219,9445872500154973159629),(1220,123315119627687931564097602),(1221,1153052360450777257),(1222,106115020169369),(1223,1153060606787821737),(1224,1153045214430617760),(1225,7932928714643804045462),(1226,9371635123209427206198),(1227,869295894495019144),(1228,1148518522240155798),(1229,436900845800595473),(1230,846777347407683732),(1231,135254830145686),(1232,69827377725500),(1233,571992890495352870),(1234,828750302635163781),(1235,9371954918370892693659),(1236,628941247698974383220416757902),(1237,391843405828792327),(1238,9076816018191502762162),(1239,45633759518740),(1240,274854729019115366590001463342),(1241,21103746043025664075431042373938323519),(1242,9445881522749001547998),(1243,1153061708178972848),(1244,32989040255012),(1245,572010484829143110),(1246,16980336855),(1247,571992890495336480),(1248,34088551882790),(1249,423386197419933718),(1250,9224412492627606724791),(1251,106113677393944),(1252,571992890495377446),(1253,436899746289295377),(1254,1013416031379972256),(1255,9445602264932790042685),(1256,1153027620096901265),(1257,140753461969069),(1258,140204578291884),(1259,140199880695953),(1260,140750441873584),(1261,83015275585544),(1262,1148539963320828054),(1263,436871705521209361),(1264,314473646127153998484904353836),(1265,83015275585556),(1266,119989355976491107170304004),(1267,846777897297813668),(1268,571996610207115187458072174742),(1269,1040433780048076967),(1270,131404458352762),(1271,990895284665188492),(1272,130300517498972),(1273,391843406298685460),(1274,9224480046622017282195),(1275,1040423327975784488),(1276,106115557138606),(1277,12685058222),(1278,1126021967399051474),(1279,140202498285778),(1280,828761849185280148),(1281,8707709976289488437393),(1282,119989097627488584571437060),(1283,8117414157133011886213),(1284,756683907134595081),(1285,9335083926778918805657),(1286,69825297104947),(1287,122602056810528),(1288,7121298999747529801873),(1289,1153061709319823535),(1290,30240126844950),(1291,14094073949),(1292,14093623317),(1293,391851654179504150),(1294,125909249327237),(1295,47833453846550),(1296,238708374114467845),(1297,869299194305118384),(1298,1108003719927218271),(1299,990895282853150867),(1300,7674638263316085088398),(1301,68725651243059),(1302,563000534983155732),(1303,8117414164280642797701),(1304,7674624745369370738828),(1305,15369732229),(1306,120960373522453),(1307,9371909852130196578344),(1308,945853788350218387),(1309,262474118076930293647676858374),(1310,12282151059),(1311,1148553160883421371),(1312,8523260544995784310824),(1313,140200014946457),(1314,6789122479188067024919),(1315,990912327162527892),(1316,292766963879641105),(1317,8264789916147530276873),(1318,14905541226988472623148),(1319,14765162565),(1320,14430011540),(1321,140753461944496),(1322,119687567144360528807575596),(1323,7674638264415596716168),(1324,8117414164280642797713),(1325,9076811512392852299974),(1326,118210789040275),(1327,17614096554156082120614521895129235460),(1328,79167588868105),(1329,12953559214),(1330,138553901154377),(1331,828761849185206425),(1332,1153027620096901280),(1333,1153045214564835488),(1334,1153045214095081632),(1335,1153045214095073440),(1336,9076870067985174544455),(1337,1148555359436914863),(1338,1139516820946346144),(1339,828761849185247365),(1340,8781505959783715618961),(1341,125359358738505),(1342,106115221364886),(1343,1126004373065261234),(1344,1153060608667295932),(1345,9408708773487305965734),(1346,846777897163235461),(1347,1108012517094375535),(1348,990895284665188500),(1349,15435628585),(1350,1884201),(1351,15302656096),(1352,1153060609606852796),(1353,1108012517093875847),(1354,8191210148874247389319),(1355,855771900198109279),(1356,846777897163423897),(1357,1008890439305035872),(1358,1022420481855627428),(1359,1022418282630906004),(1360,118210654806169),(1361,819739254955474998),(1362,8523224525002509566087),(1363,8191210148874247389329),(1364,727939573918184966781059522583),(1365,8449437547608159715461),(1366,8523220020303169265814),(1367,1153052360450637933),(1368,8523251547150365376687),(1369,8523251547150365401238),(1370,9445872506202891190441),(1371,140203236270257),(1372,139103322169540),(1373,139101174472878),(1374,9445881518900173586611),(1375,1108016365720871110),(1376,869295895434543254),(1377,69827377872958),(1378,1010197459362776192571587182654),(1379,53332421533776),(1380,77380587570812985120686244),(1381,9445881522749000843288),(1382,17047519358),(1383,15302311990),(1384,116011698274436),(1385,14765162643),(1386,15302295604),(1387,16913301628),(1388,792726454291169289),(1389,6752265019837868179496),(1390,391851654649405465),(1391,1148544913941913769),(1392,77380587377133459648880800),(1393,140754468945981),(1394,1801492083522560018),(1395,846777897163571333),(1396,292766964148019217),(1397,9445881522749001416894),(1398,14647012062339038109700),(1399,7121289990348714803263),(1400,1040432680737775752),(1401,8523251547150365376678),(1402,14429888659),(1403,14765670421),(1404,34088551653395),(1405,3914975527546003584288477463912468),(1406,9445872513896452366510),(1407,106115690905654),(1408,139103322169477),(1409,1153060607593251003),(1410,1148548762367180998),(1411,69825297096763),(1412,981897982156210240),(1413,69822679752751),(1414,140753326710833),(1415,1144034165945630846),(1416,9408979023552426025150),(1417,1148524020469465248),(1418,16912310332),(1419,8389484636),(1420,9445881514501254799550),(1421,68725651243067),(1422,9408965508355497582782),(1423,69827176046639),(1424,127008694263955),(1425,58035376132517817715196052),(1426,463906499438460975),(1427,12953510069),(1428,8781474434586324025489),(1429,1148557009711120606),(1430,69826371084375),(1431,14899929271),(1432,572017629976780822),(1433,30239858483222),(1434,140203236311206),(1435,68725651284027),(1436,252563344724350999821138575364),(1437,37782953708079925550268453),(1438,140200686092464),(1439,756688860172288040),(1440,1153061707843240112),(1441,77380661164111953577566384),(1442,1157525168114368566),(1443,9445872500154838778004),(1444,2576128490155799620174094440783916),(1445,8523702366),(1446,69825297129531),(1447,141304223744064),(1448,141295700901952),(1449,1153061707843354814),(1450,120960709066900),(1451,572024229395554336),(1452,572025876515348512),(1453,108312969494662),(1454,144296838723706290810476723457673614475268),(1455,2576128491667288936085707345477676),(1456,1148555359436914878),(1457,2029367050631890780169),(1458,887308094182588581),(1459,120960373522613),(1460,120960709066933),(1461,105011884277854),(1462,9076766462650871070886),(1463,91813382119446),(1464,1783486482179801134),(1465,572024229395554366),(1466,69826370846779),(1467,71335072983966311997833381),(1468,932341890627543180),(1469,127008023109777),(1470,1148557008100360373),(1471,140203236565190),(1472,269902968788186869195566759980),(1473,1837529677708247086),(1474,1139548160517742812),(1475,140203236565158),(1476,14905446628855839596585),(1477,571992890025566240),(1478,1108012517094252719),(1479,981902380337037398),(1480,125358687567913),(1481,14757962747159199006766),(1482,8707894651363075195048),(1483,9408947493957323702462),(1484,21103644601263457654040081686669410348),(1485,1139540462862188716),(1486,1148553159809441964),(1487,1153027620231151761),(1488,131400163344478),(1489,105011884048467),(1490,125358419640452),(1491,1013429776952729733),(1492,113809185407112),(1493,9445872502352050094257),(1494,1139514621787897910),(1495,1026940575633998021),(1496,1026940575902449812),(1497,77380661402830224773333190),(1498,1153061708849987756),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1501,121502545199136),(1502,77078245480477032680317118),(1503,12953534641),(1504,1130504673687797908),(1505,7674633752568625479820),(1506,68726725247067),(1507,74357461319984127709347974),(1508,1040457421293019305),(1509,69827377872990),(1510,8117490733720645304465),(1511,140754603188429),(1512,936844940499099788),(1513,1153061709118619823),(1514,101167217918126),(1515,6493974569610130817159),(1516,1867944),(1517,124809335308436),(1518,8412548563055132721192),(1519,126455112310824),(1520,8117454704923626340485),(1521,139103322013844),(1522,1153060609606852828),(1523,1108003719927685270),(1524,1153047412648550576),(1525,7010591510958125006983),(1526,9445602263833949601952),(1527,7010550965915685666961),(1528,17614177713508382658974751463701684228),(1529,828750302635262087),(1530,8449491592453157101716),(1531,7674638263316085088392),(1532,125909249466541),(1533,129757876101284),(1534,129757876101316),(1535,824251100920053800),(1536,17114833089),(1537,170161456337575601869779096912309474443270),(1538,563003285842878496),(1539,563000535318634528),(1540,17614238560735380151456110419145769004),(1541,391858252256043033),(1542,16980304020),(1543,252559716987521837668862312452),(1544,9224480049372071608498),(1545,981897982155882520),(1546,14765670533),(1547,828755250907390085),(1548,1108016365720846471),(1549,436884899660742676),(1550,1040449725517054102),(1551,6789163011584847675537),(1552,1153061707239112879),(1553,1153061706366836926),(1554,9445881489759491399833),(1555,99516138307731),(1556,423386197889835033),(1557,9445746397715199697049),(1558,14094540948),(1559,126459139506230),(1560,9445872513898734149806),(1561,12876304794493026664514),(1562,9335065933273747423377),(1563,1153061707440578750),(1564,571992890495352854),(1565,307041169708493862060008505410),(1566,1153061709118496990),(1567,69825498636355),(1568,869295893421146260),(1569,262463237744553761983627837444),(1570,828762947891437631),(1571,563017029805056045),(1572,1153061708313141438),(1573,140754602811582),(1574,139105000063164),(1575,144294679032498808326202026140991415001134),(1576,571992890830938160),(1577,6789217068525815013509),(1578,8781690611767021191318),(1579,436884902143926289),(1580,572025878461554743),(1581,571992890495377430),(1582,123708817047700),(1583,1108007568553951367),(1584,563000534513369133),(1585,9076838537839242788999),(1586,139103590695076),(1587,139104127328388),(1588,328780366661992465),(1589,4686035998007800373303),(1590,32989040254996),(1591,16980263065),(1592,5192923326018068189456621086998552),(1593,1071983720276615337),(1594,16980304025),(1595,74357129229057803783684231),(1596,4685864843627626668057),(1597,1108007568822427783),(1598,562985691106394148),(1599,7674768869354546274440),(1600,7121289990348714901657),(1601,923334691372802184),(1602,391858251249369095),(1603,12027736547755672788998),(1604,4685909891719199383574),(1605,3468379737510098706453),(1606,9076653871010986516646),(1607,9076766473646994022553),(1608,2028404386586195586886435954900998),(1609,7674633757517434527889),(1610,9445602264933327044669),(1611,3006791),(1612,1008926177124515936),(1613,2150190460839210870385628521054212),(1614,184665178586120209),(1615,139103724937380),(1616,1139537714687156393),(1617,1139532215585275928),(1618,122105418783588137889505312),(1619,138003474841748),(1620,572013781216305199),(1621,122060220588179),(1622,1153060608667254963),(1623,262470492332655769768214151186),(1624,631423777755100336306609701014),(1625,8781690619463803961513),(1626,572025879535558743),(1627,8781690634858510205062),(1628,9445800424966601416864),(1629,77078319199902630703136940),(1630,572004986935435337),(1631,1031427681043259561),(1632,1040455773166313607),(1633,119687567288493311217205314),(1634,1648378493358686257),(1635,77078245480485829779841196),(1636,391847256133115929),(1637,9076653869361651949734),(1638,990895282853200005),(1639,117661570228361),(1640,130857387212871),(1641,68723436593188),(1642,76473007717346079250292900),(1643,2150187984958800258232302042628102),(1644,74356870835014338048475289),(1645,8117490733721517818004),(1646,141304223498304),(1647,9445881521099197178046),(1648,423386197419933721),(1649,1148557008100139191),(1650,4685909891719534927897),(1651,69827377856604),(1652,4827785482278566801817606686490711),(1653,436884902143983641),(1654,3210048751038498021398),(1655,8707894651362471149736),(1656,549493036447842323),(1657,423386199232012307),(1658,9445881521098123124919),(1659,1157564204535513140),(1660,2150187976193350061137708989063174),(1661,1153060608197492932),(1662,572008833883758630),(1663,4685909891719199383577),(1664,572024229798355023),(1665,126457663250599),(1666,100617461989529),(1667,1157564204669730870),(1668,981897982156111924),(1669,69827377856572),(1670,855785096552431751),(1671,572024229395619902),(1672,4686022487208918261815),(1673,572010485164728400),(1674,454896551270432809),(1675,126457663250575),(1676,14905446628856175190060),(1677,144296838723706290810587421937615168020501),(1678,2150098843603716468584700197396484),(1679,981897982156128310),(1680,8523220017554390302865),(1681,127005875363985),(1682,1035947774888738918),(1683,391858251249393671),(1684,140203773141168),(1685,140202632290473),(1686,125909249400996),(1687,125909249401001),(1688,981897982156013608),(1689,633901772789642017670159474848),(1690,140754602934447),(1691,5131994374424177701526197203173509),(1692,17114325164),(1693,16616688747296235092697038377055305734),(1694,14905446628856040955950),(1695,563000534983155748),(1696,391858252457369607),(1697,5132021624519657917793249841545270),(1698,17614096554156082120668584884350394414),(1699,6494042131851214160008),(1700,12483698857),(1701,11678351515),(1702,9335043388883304874129),(1703,14315123785353289572356),(1704,9445872497404113551537),(1705,1148540514217754688),(1706,815235105438089240),(1707,1148541065248735328),(1708,454899300049502253),(1709,8523224525001905586323),(1710,9445881522747994382505),(1711,8523224525002711048342),(1712,9335043388884110278804),(1713,8523359633541422194838),(1714,10847144917140509089798),(1715,88859811269309687924940806),(1716,8523251547150365376681),(1717,9076820505846466666662),(1718,74357719596934551211180201),(1719,544751954966973252719281963156),(1720,1008906931979452512),(1721,828762948495548566),(1722,1067480119307190438),(1723,490925348289396781),(1724,9445746397716005118112),(1725,9335065933273747808416),(1726,8191178623127905370262),(1727,141302344679488),(1728,572024227247915055),(1729,564558995337248886891071504553),(1730,119860593524808),(1731,1013411083510292628),(1732,32947139582506186584784942),(1733,58337460022479933414908054),(1734,328776518169952263),(1735,1139536614974136489),(1736,1139534415548506272),(1737,76773025234156882953797758),(1738,9297920205609078169724),(1739,828761848916770969),(1740,2150175607069896720337864199553028),(1741,74357461319966531831939134),(1742,12483657775),(1743,828761848916811924),(1744,9371594577066535952409),(1745,1026919682631049351),(1746,572024227046481959),(1747,77078245480477032680243375),(1748,77380661429846322429010096),(1749,127004733988935),(1750,1143998428126150782),(1751,1035927981732978822),(1752,2555846072693576652372803670343702),(1753,171519926963825246001728762837231802195990),(1754,32947139744644019507281964),(1755,131406002446473),(1756,9076622340865188479126),(1757,1153045214430601376),(1758,824242854582845512),(1759,990912325283381388),(1760,89162190343223924555874370),(1761,17614360195764928077432756408097587204),(1762,609138438938087858917432672390),(1763,1040432130780610710),(1764,5131994378353518697202214621028406),(1765,864775251229179968),(1766,1148540514217672758),(1767,1153060609606779054),(1768,117661570228367),(1769,9445881522749001294014),(1770,436871705521192977),(1771,1153061709319823553),(1772,139104127295679),(1773,77380587633843586546991280),(1774,125359359328352),(1775,9335119953376310501508),(1776,139653278924926),(1777,9408879933363091505321),(1778,125354526449688),(1779,98967321616436),(1780,125356406538292),(1781,1040432681274695731),(1782,1153060606788083888),(1783,12885426217),(1784,1076487319165960318),(1785,139104127238318),(1786,77380587615850080905953463),(1787,936844940499099784),(1788,76473081499818225913274551),(1789,8707894651362471190696),(1790,77380329325407001470845103),(1791,9224227824150351560876),(1792,127001042673703),(1793,9335183040058936975532),(1794,9335092956518698901591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728273,get4 s2728273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57a703c3e90349 0xa540c24e09826a 0x382e1f487ca852b 0x34f2706c13502c9) (w 0xfa46ff4e0f8e12 0x36126ffc6cd0c5a 0x34c2708c58f0b2e 0x1cc0ac4e138b1e)) (q (w 0x385650983a880e7 0x1b2a70bc58f1a49 0xbcc4aa4e159c2a 0x36e61178db89c33) (w 0xc3a70dc64d04b9 0x40c5034e1d83ce 0x281e34a8db88207 0x30405e82bb1b89))) (q (q (w 0x42617d81088577 0x2a8a6afc3511abd 0x1ba44454aa3826a 0x1c8637987209117) (w 0x9c2290c1c50a41 0x1a545c642718376 0x331e3488cc6971b 0x37259cc41f1671)) (q (w 0x27ec49b40dd85f2 0x27360e989cc926f 0x309219fc6ef067d 0xd840704c2586c2) (w 0x2b861aa8ae081c3 0x335a505c35f1415 0xd6c1734cd7883e 0x326e20f8c9a85cf)))) (q (q (q (w 0x24f2159c2b30575 0xf9c44a42bb8d06 0x24f60048d66912b 0x2b2a061c6eb0185) (w 0x19fc3274acb8dce 0x2b1620f8ac48c9f 0x350a6b3c1b91add 0x1bbc6d44d438452)) (q (w 0x36a60db8dc89adf 0x13e24f0cb4b13c1 0x44c2af83230d12 0x139c06e4db98776) (w 0xcfe1aa833e81bb 0xb9a07bc0f7056d 0x1bbc44a42b78372 0x22565a58ac485cf))) (q (q (w 0x36a2562c3b51add 0xea46ff4d6f826a 0x34de0db8d369b53 0x1ffe57587ff1861) (w 0x2bf2575c0851015 0x12b42f54dc587da 0x1b3c3548df29b93 0x387e1d48dff8d96)) (q (w 0x19fc3548d8f04e9 0x7f46324e219b52 0x6a4040815a9c47 0x19dc341834c9c4b) (w 0x358c25b87d69c4f 0x35f23ebcc731792 0x18ea553c3e9154e 0x37140ef4c73992e))))) (q (q (q (q (w 0x284e37386a51426 0xc4a64bc1710341 0x2c1c1ce4e2983d2 0x33ac1ff82c1058a) (w 0xfd46d34e2b835a 0x6ec2db4da78b2e 0x38be26a85b69c5b 0x1e6e3cd8bdf1055)) (q (w 0x38c641485fb1185 0x23726f2cde50fbd 0x1b62719c8350bf6 0x15ac4dd8cfd1c02) (w 0x15142be85b499fb 0x20742ff885c9c6b 0x38e61e48cfc9c6f 0xd1a71dc67711dd))) (q (q (w 0x2fea71ec6790d0e 0x25ea5bbc5c116ee 0x357637381df1aba 0x38fe6a4826d1bc5) (w 0x30f41f68b050b1e 0x1a9437381df0c7e 0x5de0bb85369c83 0x14de46a85f711b9)) (q (w 0x1b62721c9451185 0x1a1c319834d0782 0x10e408b85f10bde 0x15ac34a89bb0a12) (w 0x391e1ac8d629c8b 0x1b9c5c38247136d 0x1f5a4dbc61f17f6 0x156455a4e4986b2)))) (q (q (q (w 0x141a2acc6f30c3e 0x5143dc45dd8bba 0x4160828d9e9c97 0x367e1d38b0304e9) (w 0x17f4726c5f71151 0x229c2fc88cc9c9f 0x333c6594e519c9e 0x2bc6137864315e2)) (q (w 0x7400f80190855 0x395633f86ca9ca7 0x324272bc5711671 0x26ca72cc25f0716) (w 0x26ce47a86d316ae 0x387a72dcdf91be9 0x348e3e8855f1a46 0x28e272ecb5713c1))) (q (q (w 0x7c44444a3989de 0x141a72fc8ad062a 0x1dcc3bc8c870a3e 0x398608f8508990f) (w 0x179a731ca4d07fd 0x16ca732c61f16ee 0x15ac4064e6789aa 0x338c51b480d8ac6)) (q (w 0x338c3fd4e698ac6 0x392735c5630ad6 0xf6c48e40e58abe 0x39be32186669cdb) (w 0x25aa738c04109fd 0x382a739c41505ae 0x15242ad8df113a6 0x14e400585ab0986)))))) (q (q (q (q (q (w 0x100c12083149ceb 0xaee2b582ba8483 0xe2436586a51162 0x21408b8e750482) (w 0x180441f815b02aa 0x157c49188669ceb 0x2e2469e84010796 0x46c38483890716)) (q (w 0x56c0aa807b0482 0x1c41b886101d2 0x158c40449239cea 0x202600585a7106a) (w 0x228635288a1121d 0xaec36582930d8d 0x202429c88a1106a 0x20740aa81171c16))) (q (q (w 0x1b1e1fc836b1246 0x158c2b58ce31161 0x202624686010b4e 0x243e57f81df1161) (w 0x70c7398a571575 0x130c3e683df05da 0x1bc487856b0b52 0x12343008dd502b6)) (q (w 0x202636388090a72 0x11545f884e51375 0x209422ac07d098a 0x16a429c8e6d106a) (w 0x39a40ad85a708fa 0x2024410882f103e 0x2742404c6c70a02 0x3754487c7c5175a)))) (q (q (q (w 0x2024428881d06ce 0x6b424646c78d8e 0x2aec1178d209013 0x1acc3ec82ed082a) (w 0xed473947d987be 0x387c16c84149247 0x1f641ef8a57876a 0x1f660d581a71012)) (q (w 0x1f041ef855f1245 0x6b40d387d9103e 0xd9c48747d98356 0x6b40d587d910a2) (w 0x189c62646c78d8e 0x1f2c1a383bd0d06 0x2e223ecc36b0d2a 0xffc67587090716))) (q (q (w 0x24c443c88e3113e 0xfcc1e086830576 0xea431386cc9013 0x1c2473148799c16) (w 0x212441d8839109e 0xe24487c6e70622 0xbbc34186270d9a 0x24c613b8695068e)) (q (w 0x243c5a8866f1a1d 0x189c366838907fe 0x9dc49883c11012 0x1b1c359855f1c16) (w 0x46c0ad807b01d2 0x243e1b58155022e 0x382c135868310f1 0x2fc615d88789263))))) (q (q (q (q (w 0x9ac498892b106a 0x55408b855f1c16 0x16a2487c36b121e 0x1bd4487426184c2) (w 0x180442b490f8d8e 0x243c671c81d1263 0xfcc5f8887c921f 0xdac70587d904d6)) (q (w 0x2144364d0f8abe 0x6b4687811702ae 0x39a6177834c9a1f 0x243c36386f51a1d) (w 0x39d637a881e9a1f 0x243c0d686c71a1e 0x1b1c48781ad168a 0x7ac3f846c78d66))) (q (q (w 0xe24145831517f6 0x2e62487c6270d9a 0x260c36c82c1093e 0x243c3e583c10802) (w 0x169c2d4847d0a72 0x3c3fd856b0576 0xaee3f289770fea 0x25ec2b18bbb1141)) (q (w 0x1b9c35281df187a 0xaee3ef82bb1143 0x13dc6268da908f5 0x8cc1a489850d06) (w 0x28f40c781110fd2 0x9ac052855f077a 0x69c0d78e0b0f7e 0xaee3f286950576)))) (q (q (q (w 0x139447a84a30d6d 0x11f4284850d126a 0x1fea35bc56b169a 0x1fd400786b71142) (w 0xea46f583108d6f 0x284088818f0712 0x4fc3df87e90abe 0x1adc0d381af028a)) (q (w 0xdac4bb82bb022e 0xaee3ef87e10fca 0x39a235bc9511bc9 0x2aec18883d7045e) (w 0x228634a83890766 0x2284487c55f0d6d 0xaec3f081170dea 0x24d24c2c6c70fc6))) (q (q (w 0x243c37587fb150e 0x7ac1c487f10b82 0x242421c83130622 0xaec73589850a1a) (w 0x1f843ef87e30d2a 0x90c20042bb8d8e 0x1b2c34183470782 0x123412083890d2a)) (q (w 0x56c08b836b0abe 0x1b1e3138a808487 0xa4c1ff8cad12b9 0x382c2a886c70712) (w 0x45c121881f1052 0x232a121c69506d6 0x1002363c6f30dce 0x1c241c58a4d1712))))))) (q (q (q (q (q (q (w 0x231444389770482 0x1ec36386f319ba 0x90c0ad811f0236 0x90437988288483) (w 0x20fa120c2bb0486 0x1bae40d82438c02 0x9060aa8ce30482 0x27a2487c6011161)) (q (w 0x1a0434183490c4e 0x1a545408e550d96 0x8bc1d4495d8aa2 0xe2418882ef0692) (w 0x1a540d48d2312ba 0x2a4a246c36b091a 0xb9441180cd0cfe 0x62c088819b10f2))) (q (q (w 0x2941de826b031e 0x382c2af87d9147a 0x1bcc34a836b0fa2 0x33740d381a90337) (w 0x45c12082bb091a 0xa2454980cc891b 0xd2434186870d9a 0x20f4144c2330166)) (q (w 0xef4052818f0222 0x154470587c3147a 0x123441c88430352 0x69c1b582bb022e) (w 0x37ca246c6950482 0x1b2c34186a90936 0x142a3ecc5511502 0x19cc17a89091cae)))) (q (q (q (w 0x22c43ec83890622 0xaec45285db03aa 0x1ec04280e906d6 0x66a0eac48d02ae) (w 0x63a0cdc07f034e 0x1e8c3ecc0a10222 0x25762a8808514c2 0x242428584a11671)) (q (w 0x25724bbc67305ea 0xc441c48145027e 0x7540cd88a512ee 0x3a412081a70576) (w 0x12340ab807b010a 0x55c042883f0bb6 0xa243cf419b891a 0xef4052818f0222))) (q (q (w 0x154434a8e0b147a 0x6645d380ce83ab 0x444037818702e2 0x45c5ff81570142) (w 0x6a42a887c103aa 0xaec0cd881f1052 0x338c12081a706d6 0x66e05d81a48333)) (q (w 0x12bc06941d58b0e 0x389a120c0bb034a 0x1054365896b045e 0xf7c2af86f50513) (w 0x210c0cc81171142 0x214452448d8576 0x292c0ad495d82ae 0x257424681a70386))))) (q (q (q (q (w 0x123615d81991052 0xf7c4aec8a10511 0x1bdc2a8896b822e 0x1bdc2a88e72930b) (w 0x229c31683d693d3 0xe24540808313d2 0x25dc189831103d6 0x26140ab808500f6)) (q (w 0x25de07486f70bb6 0x45c1ef83b50511 0x20fa144c6f70aa2 0x25dc1448157010a) (w 0x1b2c3408c148513 0x2ce24bbc6f70aa2 0x142c250804f08ae 0xc4433982f51212))) (q (q (w 0x2ffc01189770712 0x25ac2ed83df12ba 0x25ac0ab85510dee 0x1bdc2a882891036) (w 0xa260cc848d038e 0x1062246c3f91759 0x5524aec4131aa2 0x12344ae81a7092a)) (q (w 0xd9c42d85510dee 0x66615d81990512 0xc540f58e650fe1 0x12362a886b68513) (w 0xaec3f785510511 0xa260cc87df0fc2 0xa241c486f30919 0x6660cc82bb0fde)))) (q (q (q (w 0x94c247828f041d 0xaee1348b928513 0x24d2246c2af04e9 0x1a5448846b78c66) (w 0x2a46ce49118452 0x6240c78d3d02de 0x25ae01181110e12 0xf5c364828f04a5)) (q (w 0x250c1a186830812 0x1026570822906aa 0x1f5c1d98d831575 0x1a541aa8df505d2) (w 0x3512364c6f70aa2 0x23d41888b570796 0x11f4339866d09ca 0x25de2b58e45169a))) (q (q (w 0x261634a855f1be9 0x100c0ad82bf15b1 0x6b40d48d2293d3 0x8a418a81e513d2) (w 0x263c4f18dc69497 0x6b42b585a90986 0x8a45258843109e 0x26bc72249e39aba)) (q (w 0x278c41c887110fa 0x8a46ae89850712 0x9ac7108acc930b 0x25da4d7c2291b8e) (w 0x15ac5a58e450842 0x45c2af89ae92ef 0x8a40d6897702aa 0x389c4f685ec92ef)))))) (q (q (q (q (q (w 0x189c366867f0d32 0x1f424d7c6951b8e 0x4440d4806f1a6e 0x45c6b8815502ae) (w 0x25dc114855f135e 0x25de37389770d8e 0x1f441d482eb1a41 0x7944f481ad0352)) (q (w 0x8a44bb8389062a 0x19b427289b292ef 0x6b42b5847d1c8a 0x212441d8843109e) (w 0x8a42ed86e712ee 0x17040ff8a1c92ef 0x6644bb89849367 0x17bc48086fe92ef))) (q (q (w 0x23d436983c10c66 0x1a542b58e450cda 0x21c41148b4f0dff 0x25de0cc898512ee) (w 0x22624c2c67f1861 0x14d244cc42b084e 0x226419c83e903ee 0x396a19cc145027e)) (q (w 0x14042a886950de6 0x11ec366453592ee 0x1394350852692ef 0x121c21b45278ade) (w 0x45c4508408886f 0x1bd457081a702aa 0x30e1ed80c28813 0x102442186ff109d)))) (q (q (q (w 0x14d406185750452 0x156c6e640c38332 0x1a347368b1107b7 0x1ffa204c86715fe) (w 0x1a9434686e90b12 0x15d62ac8ace8a6b 0x16a423e845510ad 0x56c43080070ad6)) (q (w 0xf6c4c24455835a 0x39040ef8bd3187a 0x219c352868d0dce 0x21442ba885b08aa) (w 0x199a1edc1990186 0x30d426f85630d6e 0x215c04087c505d2 0x1bdc0aa8157034e))) (q (q (w 0x11562a88e6d10ce 0x347c3538bad0d95 0x12541748d910e42 0x166c37b855108aa) (w 0x376452b445587f2 0x69c37a855f01ca 0x9d455d8b02892b 0xba4333898f0c86)) (q (w 0x169c2618539168a 0x10242b584950b52 0xf6c1fc845510b6 0x30e0cc86b30186) (w 0x5ae292872b02d5 0x1a543798e051be9 0xf6e06185510fc6 0x1bfa204cd5d0ff5))))) (q (q (q (q (w 0xbcc18844558452 0x1f8c22a8408892b 0x30c0cc83db0fde 0x17d43438af28187) (w 0x23d421c86330782 0x1a54284850d126a 0x18cc53885068333 0x33e21edc6d911ea)) (q (w 0xf3c1e688771356 0xcd462d880b18da 0x484178894f0666 0x18cc6688adc8813) (w 0x4845b781211662 0x210c2a885348a4b 0x20e442781211836 0x15d61e485248a6b))) (q (q (w 0x176c20486b79072 0x1bc12b44098476 0x79419a880b0422 0x14d409082f1129e) (w 0x30c19583650812 0x1cf40b585088813 0x303c10e84e701ba 0xa8403a807d06de)) (q (w 0x332419a880b18da 0x484195800705e2 0x154437b892281bb 0x14d62738c0e82d7) (w 0x210c40689c30a12 0x14941e083cf02d6 0x1f404081a70f86 0x1c405815500ea)))) (q (q (q (w 0x10241fc81210656 0x176c061823b01ba 0x5ac600884e82d7 0x8ec06185db01ba) (w 0x182c3a240dd8812 0x874607873d09ce 0x9c4d5827f06de 0xcd44058c6d0542)) (q (w 0x1c178894f1992 0x24d20b5c1210656 0x33944e184099c02 0x1ffe07f883c8e57) (w 0x30c11d816b107d 0x5aa06ec0dd0bb6 0x484178894f16c6 0x206c575883e9143))) (q (q (w 0x176c06e880b1142 0x3fc51340dd8186 0x14241e785349143 0xcac0038c291386) (w 0x9e420145358242 0x3852491c391062a 0x48439549858abe 0x11e44aa472b8ad6)) (q (w 0x15bc2b882a51826 0x1d7c49f86d50896 0xcac00386990d4e 0xeac10883c90fea) (w 0x494091896b0fd2 0x1fec4508c5b1392 0xcac00387410376 0xe441c583890fea)))))))) (q (q (q (q (q (q (q (w 0x34443fd43ab8abe 0x38e2225c6990d4a 0x1d061e4856b11ea 0x1b2c3a086e70ff5) (w 0x1f942af87ef0896 0x1f9463683ab0712 0xeae06e87e10186 0xa943f887fd181d)) (q (w 0x1ca436a862d00a6 0xf0448c89c10666 0xd9c34c823b1a66 0xe244ae86cb0d9e) (w 0xcac0038c6d138e 0x39b43fd87e105e2 0x176c2cd86f70aa2 0x112e1d580dd0186))) (q (q (w 0x11ec3198d8f1ad9 0x1aa460a84f70da6 0x395433b86810d32 0x262a37bc6cb0d9e) (w 0x169460984c30c82 0x1bdc29c85490ab6 0x257237bc7ef0ad6 0x16a42d281a70a72)) (q (w 0x27443df87eb099e 0xcac2b586f706ce 0x1fbc63683890756 0x30c06e87e10896) (w 0x39b46e98ca28187 0x30c3fd868d07ce 0x33f2061c0dd0756 0x143206ec56b11ea)))) (q (q (q (w 0x49419a844b80ae 0xeac37a80c28def 0x16ec2458c128187 0x166c4e38e351322) (w 0x2aa44e443ab8aa2 0x157c6e7475f98b6 0x262e1128e1e92bb 0x19dc33f86991b35)) (q (w 0x95466785ee931f 0x16dc6bd865d0cae 0x2ebc6a487208caf 0x1a9c2f684fd0c82) (w 0x19dc33f86810d52 0x368c227465d8aa2 0x16dc6ba8d7b0cae 0x215c6fc86ca8caf))) (q (q (w 0x170c2fe898b0cba 0x19762a880ed0a02 0x17b425b801d089d 0x13f44f584310be2) (w 0x19dc34086a90d4e 0x1a5472d47218b82 0x14042ac89c790ba 0x1976061865d0aa2)) (q (w 0x387c5c6868509f1 0x197442d89e38abe 0x33a232ec0c301da 0x19fc34186991742) (w 0x13f24f4c69916d6 0x27b634086a7175e 0x271c2ff8df91039 0x155c6c889ed0d96))))) (q (q (q (q (w 0x154473285510376 0x3b42808563138f 0x45c0cc4a278186 0x20741d48e0b045e) (w 0x7c2124a4b877a 0x29c621a8431003a 0x292e6988a4b12e5 0x7c543c42909f9)) (q (w 0x2aa600e8019175e 0x161c2be88851495 0x30c0768501138e 0x387a4e3c5511cca) (w 0x289c4e34a4b845e 0x276c70549c786d6 0x348c135807f0352 0x20a4438855f1c3e))) (q (q (w 0x19741b589c710b6 0xa2616a82888cbb 0x2ad470f898b0c3e 0x197422a83650abe) (w 0x271e52586fe9317 0x130c32f861f1c6d 0x387c0d685a90c86 0x15ac2af89c710a2)) (q (w 0x226232ec65d1316 0x1084283465f827e 0x128c5b8441f883e 0x262e286893513ca) (w 0x24441d48145135d 0x1a544b6868511de 0x271e28082290abe 0x20a44edc6011149)))) (q (q (q (w 0x3b43798d07138e 0x1b324e3c65d0186 0x23bc2f683a90caa 0x25b4513c6810d0a) (w 0x1f140db8d4295b3 0x25b44cd867b144e 0x2ce2513c55f10ae 0x11545134ae1809e)) (q (w 0x2252513c56b01da 0x16b41a3847d0782 0x26ec2848117029e 0x107c4b6868909c6) (w 0x22562b580f101da 0x2252575c11717e1 0xdac5138ce30d2a 0x30c32e89c7144e))) (q (q (w 0x1b2c340896c8cbb 0x3b432e83b50abe 0x138c4b648958186 0x197437a8894938f) (w 0x22567328de88cbb 0x278a503c689140d 0x20dc513c0c301da 0x47c0394b038cba)) (q (w 0x128c272878280e7 0x14344ef8509126a 0x8bc3008aeb0ad6 0x16a423e83c10736) (w 0x11541b5881b1c56 0x33dc2b581ad0abe 0x212435988391606 0xe6e32e88371076)))))) (q (q (q (q (q (w 0x140436484551085 0x142415488f48d93 0x22524c5c98b126a 0x27a2364c6c90aa2) (w 0xed42af86cb1496 0x1bd43648843101a 0x197441b839b07f2 0x9ac32b439b8bb6)) (q (w 0x6ec70f8ab50ac6 0x21c466e850d0ab2 0x8ec607872b00ae 0x1c09085db0a02) (w 0x195e2af82110656 0x19764b98d9113d9 0x337473281bb0d96 0xe24395855f10e2))) (q (q (w 0x207c10a88fd061e 0xf3c1e688770cae 0x4846648c5b066a 0x856178832b000e) (w 0x387c55a82250511 0x852144c6f30ab2 0x1adc07680f101de 0x349a10ac39b0186)) (q (w 0x8ec6078559938e 0x48419a832b000e 0x195e66483cf05e2 0x1ade20782d71a99) (w 0xf041da81b90825 0x176c32b83671992 0x3c41cd832b01da 0x85437a80c301de)))) (q (q (q (w 0x270c22585348827 0xed45a345358242 0x210c32bc5510dea 0x1ada364c0ed0e56) (w 0x1ade0e183b50abe 0xe6c10a84130d91 0x6a463442158186 0xffc1e28b888737)) (q (w 0x1a944c244138806 0x203669e8ca48d93 0xd9414486011069 0x195c2af80ed13c6) (w 0x85406186c701da 0x18942bd8aa88513 0x250461e888b1136 0xa24312c6a50d1a))) (q (q (w 0x30c2af86c701da 0x1b244654289842a 0xa2431288b08caf 0x30c076855f0cae) (w 0xaf2144c2150d8e 0x89416980b907ea 0x18960db8d4d0c9a 0x1424285856915c1)) (q (w 0x303a326c159138e 0x193232bcd270542 0x2b644f1464d8bb6 0x1b1e2af86950452) (w 0x1a04344849b10f1 0x2140ac896d022e 0x20241a3488b8abe 0x382c13588790d06))))) (q (q (q (q (w 0x222c3268117023e 0x3c443e836b035a 0x157c34a832b01de 0x3b414486c7106a) (w 0x184e10a86130186 0x1bd457f81b914ad 0xcac10a855f0c26 0x21f40d6880c8c27)) (q (w 0x277c1b387db0d6e 0x15643848c0f0476 0x332419a83c10542 0x238c433812105e2) (w 0x3c410a80ed0bb6 0x1c14480c301de 0x1b9c36442898c26 0x3422144c2890ab3))) (q (q (w 0x30c42c785970ab6 0x1b9c0ef8c3d17a6 0x854427868d0d4a 0x139428442158512) (w 0x1d7a309c56f0513 0x289a326c7490e7e 0x3c37e46b78de6 0x6ec2f3865c8d8f)) (q (w 0xac187838915c6 0x316c09281230d8e 0x3b435b87e305e2 0x8543f085510186) (w 0xeac3f2465d8de6 0x1fec37982150cba 0x33ca1d5c2150fde 0x6dc6a6465d89ce)))) (q (q (q (w 0x1b2630087ea8d6f 0x1bf610a84550fbe 0xc3c1c48c671899 0x8c01584ff0d02) (w 0x3b4363855f12da 0xbc42b586f70cba 0x30c1d586fd0fc6 0x30e10a87e10ff6)) (q (w 0x1b1c39284e70a11 0x8446d589ba8757 0x15ac4d188f50db2 0x84c4e046fd8792) (w 0x157c3124725879e 0x1a3410a8aca8ebf 0xe470440c38186 0xd640978d5a9013))) (q (q (w 0x21e62ff8872901b 0x222e07d810b1045 0x24ea44ac0b3019d 0x6400f8429084a) (w 0x26443ac84d9003a 0x23f637985510b76 0x25ce061896d8382 0x2a427e8a0704e9)) (q (w 0x8cc4d740a9807e 0x6240b780a91046 0xe240838a3d031e 0xc543408af68153) (w 0x2fec5bb81e50d9a 0x2a60548ddd0c3e 0x187c6fd8dc90cc5 0x32643208ddd0b82))))))) (q (q (q (q (q (q (w 0x391c05485490ab6 0x30c09a86950a02 0x26163a78b828153 0x2a606181b50151) (w 0x377a4d7c3d70f95 0x263c12a8c4d051a 0x582146cd49011a 0x5bc411828d06c6)) (q (w 0x624450818f12d6 0x53400783890abe 0x30c08383f9118a 0x49408b83c90e52) (w 0x216c4e4821118b6 0xac363428d8152 0x25ae1788c6d061e 0x4944b581b50519))) (q (q (w 0x5341e48c5b0e52 0xa36054885b0186 0x1b3c354862717d9 0xe242af89c78d96) (w 0x79464f88c093c7 0x20a44f1830f1a2a 0x337443881bf01c2 0x2a442d82f1051a)) (q (w 0x2a64b988cb0186 0x2a605489731085 0x24745488549101d 0x31b2146cbcf0d4a) (w 0x34d44ae497381da 0x30043528bcf1aa6 0x278e25a844e92bb 0x2dda4f4c6490579)))) (q (q (q (w 0x6e44e349ed8c3e 0x1a241a24a078abe 0x17e445846898cf6 0xed61da8a06944f) (w 0x9040ce89a70349 0x17f443942418172 0xba41ad8410934f 0x9d42c78d34940f)) (q (w 0xebc1d983a31a12 0x349251ec3e71896 0x247414685490bee 0x2f3c6eb8c4b147a) (w 0x7d4190428d87ce 0x376c48c868306b6 0xebc174835b140e 0x15242ad8df0923b))) (q (q (w 0x187c4a88bab0cc2 0x289c46e881711aa 0xa34427891d075e 0xfb61f68c4a902f) (w 0x1f32503cafd1612 0x1a9c5384a3d93be 0x30f2525cbe519f6 0x158c6144ab58af6)) (q (w 0x165c69a4acb8782 0x2b8655d8dfe95b3 0x9d2571c3e71895 0x1aa46c78d49062e) (w 0x2aea575c61f0cfe 0x1faa18bc2e9062e 0x25b4581c7f10bfa 0x2c4639f87b092db))))) (q (q (q (q (w 0x24ea575caeb1495 0x13b4637493b8852 0x2d1e0e68990968b 0x2d0a5a7c67b09f9) (w 0x161c2dc4b4386aa 0x20446cf4b6389a6 0x2dbe1e6874c96d7 0x385a5b8c58f101d)) (q (w 0xfb46924b778b2e 0x2df469a854915fa 0x2f3c352884716ee 0x2bf6160840087db) (w 0x2f3c4928d5316f9 0x354c69a8a06924b 0x2f3c35289250a92 0x3712146c307051a))) (q (q (w 0x24963528c4b15b2 0xa942518c730889 0x283419889bb0bca 0xf2409288f50db2) (w 0x2df2503c56b1912 0x203a56cc92516e2 0x203e56c8549124a 0x1f9a492c3cb15f9)) (q (w 0x2b664a8830713da 0xc7e564831f09f9 0x29c43248dfd0fcd 0x206c18fcb6b063e) (w 0x1a0433f86770c3e 0x2b644a88be50d4e 0x2b262fd88468c93 0x192456c895113da)))) (q (q (q (w 0x19fc34086a7063e 0x187c5f289510cee 0x100c58685aa863f 0x7c21585d08c93) (w 0x2546538801d0032 0xc7a56cc90f1069 0x9d218fcbd90abe 0x19743634afd85b6)) (q (w 0x7c2158cd4961b 0x152400e801914e2 0x4d45604b718ab6 0x2dde30b85d09583) (w 0xc7a5bec10d09f9 0x135c0694b839cea 0x1e7c0538089003a 0x40c0c788a102e2))) (q (q (w 0x1502081c1070312 0xd7454c45419866 0x2a6603d85ac86bb 0x238a5c9c07b1441) (w 0x15ac1304ba19696 0x1b4c154863a974f 0x2eb633688f51757 0x141c284805519ad)) (q (w 0x180437a886c80ab 0x2eb25c1c31f1706 0x31325d7c7790f6a 0x1d6e1dd875b0d02) (w 0x30ec22984e50a0d 0x2e9c2d385a908fa 0x53400786b31777 0x40a5e9c835105e)))))) (q (q (q (q (q (w 0x2e416d8cef0776 0x6bc3e086b704d6 0x2e0c41281b517a6 0x1f9c2e0831f0dce) (w 0x2f6430f855f020e 0x9dc34c89e08207 0x22ec4f68cef189a 0x2e0c5d38a0710ae)) (q (w 0x1f9c2e085db0c3e 0x1b9c08186011162 0x361245dcbd9063e 0x198c1dd84d70a9a) (w 0x9ac16d864319de 0x22ec0d787cd0d6e 0x174421881030c02 0x157c08387e70b82))) (q (q (w 0x40e5c18bd90c3e 0x187c3f3875b0185 0x28da081c10317b2 0x40c2b586e7121e) (w 0x205a081c31f0a02 0x257443e42db8dea 0x41c6498d4c863f 0x1504350893f0f8e)) (q (w 0x53400786b3036a 0xa94326454d8a72 0x27241e483910db2 0x19365a58b4d12d6) (w 0x307a350c4e5175d 0xd6409a87cd020e 0x1bd4494475b90ae 0x22ee37a80e0902f)))) (q (q (q (w 0x24a64338e4711b9 0x17bc16982b90481 0x1d7c04a86b71ade 0x41c42f87c51a86) (w 0x187c40b886c85a7 0x226c50388b08ebf 0x1d7e081875f127f 0x2e0e09a8d731c41)) (q (w 0x21b25d7c98d10e5 0x1d6a4c6c83f131a 0x48c502475b835e 0x1acc5a8831e8247) (w 0xf0c3a24a058ad6 0x6f40838d4c97a7 0x19fc2fa41bd8f8a 0x1acc5a8895c8beb))) (q (q (w 0x3bc1fb495d8da2 0x1bd448e4be581e2 0x21f45a883b4923b 0x5aa5f8c6b317db) (w 0x128c2f28b3901e2 0x24d45f64b3980ae 0x40c11d86b31672 0x2ce6090850d0cba)) (q (w 0x21f44278113056d 0x11143b98742856f 0x13c27380128e87 0x554284850d004a) (w 0x18ea3b9c41f02b2 0x2fb64c18b2d0796 0x215a60ac13f1c95 0x3840814c1f8bf2))))) (q (q (q (q (w 0x17e43f580e18dea 0x1fca619c5f910da 0x40c45d8c358186 0x1b9c18f4c4b9866) (w 0x133c2a6431f8da2 0x169c13088770206 0x15ac2d484c308fa 0x214418f887d10da)) (q (w 0xc7e6198c351896 0x4842fc8b391385 0x2ce62fc883e8a9b 0x150433386331659) (w 0x16a42d3847d0986 0x2fc42b582611742 0x40c35982e90dea 0x1532130cc01000e))) (q (q (w 0x21d44288a0512ba 0x53410a82611072 0xe243244261863e 0x187c44d8a910a72) (w 0x98472886e70d4a 0xafc1328666863f 0x30f41e085630802 0x1b9c18f863f03be)) (q (w 0x3582132c6a504c2 0x281c617431f8abe 0x15062fc85db0a6e 0x130c29c875f10ad) (w 0x22c22a6c5a90b4e 0x9842a0854d0ad6 0x2b322a0c2650bf2 0x394456782f10dfa)))) (q (q (q (w 0x25922a6c26104ca 0x281c1e485a908a6 0x192642f88dd0ad6 0xe242af87211899) (w 0xbc44a7830f01da 0x40c2e08d8f0a02 0x114c35085068e43 0x15ac5d385a908fa)) (q (w 0x1c84430886710ae 0x187c3248bfb03ca 0x99413080070a9a 0x1d0442344538a82) (w 0x9842298837109e 0x22c2130c54104ca 0x1b9c146426599fe 0x114e5d787f0851b))) (q (q (w 0x388c3f283af1539 0x24e42298a0b03fa 0x282c3f544538476 0x17e42ed81031ca2) (w 0x40c48e886c8a83 0x2f3c407454d8bf2 0x12bc4da46a18dce 0x2dc433c86650c8a)) (q (w 0x7f4711889b1522 0x40c35086e70d4a 0x17e413246658bee 0x98433285410a9a) (w 0x1faa132c5f910ae 0x114e22985fd131a 0x153613083070206 0x21f2332c91d10e9))))))))) (q (q (q (q (q (q (q (q (w 0x40c332872b05b6 0x247442842db860e 0xa342a682db0ccb 0xb6e13282610206) (w 0x284c1f6c6e707d9 0x1d04566454d860e 0x40c2a686491942 0x153616d826504c2)) (q (w 0x15343f18a0b159d 0xfb22a6c2610206 0x322446e43ed860e 0x30f21f6c12107da) (w 0x1a9437381df1596 0x24f43a18c0a83bf 0x26ac2b4801309ce 0x5540ac8773004a))) (q (q (w 0x2352324c1210bfa 0x77c39586491942 0xc1c081823b07da 0x77c509885e83bf) (w 0x1c13082db0a9a 0x2fb402a43ed84ca 0x47c64387b5175a 0x2c3b985a908fa)) (q (w 0x1565d3856b0bfa 0x219c02a8ca110b9 0x77c430885f07da 0x40c13282db0a9a) (w 0x1561308307000e 0x21b4072c6f501c9 0x396072887483bf 0x187c07285f903bd)))) (q (q (q (w 0x307c42f40e59ca2 0x30c070866a83bf 0xc1c22940e181ca 0xd84638841884c3) (w 0x3132132c2e90dea 0x193c178830f0712 0x79421882651072 0x17045fd8d8f0ba2)) (q (w 0x140407085c30c3e 0x15413080c3034e 0x2142070c0e50206 0x98406180e11176) (w 0x1992070c0e50206 0xc1c14682b70e56 0x394070814d042a 0x157c49f40e18206))) (q (q (w 0x1bdc32e864c81cb 0xbc444d88dd0ad6 0x40c11d88470abe 0x8542fc80e4842b) (w 0x38402a81ad1ca2 0x1f8c2fc875a81cb 0x1fca10ac1ad10be 0x85407285411416)) (q (w 0x3840d681031ca2 0x156456640e580aa 0x85656a82f10dfa 0x7943908741109d) (w 0x8544db861f17f6 0x23d44dd42158206 0xb4c2b583c10872 0x18940de89290482))))) (q (q (q (q (w 0x41c6b7809505d6 0x30c10a87c50abe 0x69c081859b0a02 0x176c02a80e1035e) (w 0xd7c6dc41bd81ca 0x1fec3a087e2842b 0x3940de82151426 0x15408180e1035a)) (q (w 0x3862fc886c80ab 0x12c44a840e590ea 0x205c33087590916 0x39430f82e90dea) (w 0x13942ee8b2c837b 0x40c0de8e50842b 0x123c174866a837b 0x8a46b181391132))) (q (q (w 0x39ba120c359101a 0x197a130cb6b05aa 0x30c1a08d5f028a 0x1540de85010482) (w 0x392406142418206 0x6f412082659942 0x6f602a81030a02 0x2eea120ca2711b9)) (q (w 0x157c5c1428d8ad6 0x40c02a8e5106b2 0xb4e59c8846856f 0x22a216dc55f1135) (w 0x11f41468c3b042a 0x30fc5d385a70b52 0x1faa10ac56b1696 0xfb63f9828d8bf2)))) (q (q (q (w 0xb6c1208215035a 0x39440de86b3056e 0x357422a8acc837b 0x9940818055037a) (w 0x1540818501037a 0x40e0e3881e80ab 0xd320dec4ed13fd 0x3ec6c94215828a)) (q (w 0x47c221850c84cb 0xb6e2738814856f 0x114e2a88aeb0d89 0x2d1c5a28a7117c5) (w 0x24ea245c5510dd2 0x3ec085801d14e2 0x1ba42458b47168a 0x122e4a0862b0aa2))) (q (q (w 0x2294229c6f308a5 0x39443f380550bf2 0x15362fc88a48a83 0x39422acc2f31cb1) (w 0x1f9c2a088c308a6 0x1ac227454180aa 0x2a3a2eec5eb0bda 0x5344b6462580aa)) (q (w 0x8cc10a462b8c4a 0x19261378b6a842b 0x2bc4667831b04a9 0x352432184d30bde) (w 0x27ac3658b6b04c2 0x1bcc2a888110c92 0x19fc4778d9e84c3 0x19244f582610cee)))))) (q (q (q (q (q (w 0x98637985511022 0x8a41a886951995 0x150431580c28637 0x18942a0850104c2) (w 0x1b0c5ca426197b2 0x18ae06c86c68c4b 0x229402a86011051 0x6d418f464980aa)) (q (w 0x2a46f1826f020e 0x17046c780550186 0x1924650854104c2 0x2a218fc54104c2) (w 0x150402a80c30916 0xad471d405584c2 0x1bcc2e086c50c3e 0x15441308541074e))) (q (q (w 0x15442f3831f00aa 0x1d4202ac261063e 0x380a054c2cd0e0e 0xf3436b42618cee) (w 0xe2c18742b58d46 0x303c39e81f10e8a 0xccc0928d59043a 0xc7e17889c10e52)) (q (w 0x2e342f5826d04e9 0x337c33f86ab0d5a 0xf84377863f156e 0x20bc30088aa874f) (w 0x7442db448b95be 0x1506531841083a3 0x238c46b848b119d 0x17f4455448b90c2)))) (q (q (q (w 0x17e4455448b8916 0xa5c43b448b8916 0x190455f45e79092 0x218459788b88c93) (w 0x193e5f084fe8c9b 0x122c32685631695 0x88417485408917 0x54610981508a83)) (q (w 0x84e2be85430b65 0x16ca326c5871ccd 0x23b2008c5870022 0x6bc2d4465f8df2) (w 0x14542c984508ccb 0x54457683348d43 0x54617880ef01e2 0x17b42f5806b0469))) (q (q (w 0x1b2e02a886e8d87 0x25e2374c5f9116d 0x1ac1a646fd86aa 0x189c1d986ce8e43) (w 0x209c2fd88b68d9f 0x1d0e5c888268e83 0x62c0c4803b015d 0x282404188248077)) (q (w 0x1d6e34b8c8e8107 0x2c120dec54b0379 0x5523afc64b088e 0x1d223b9c159004a) (w 0x2e1a406cc07166e 0x2732407cb7f00d6 0xe5c70e481186ae 0x226e2f78a8c902b))))) (q (q (q (q (w 0x28721d5cb0d0755 0x119245dc207153e 0x2c23e88f58a76 0xf5434d8b570ad6) (w 0x6b43a787450ec2 0x2476161878287ab 0x310a494cb330801 0x1dcc0ac82f7009a)) (q (w 0x2be44948333066e 0x109c214850e9277 0x1f2c15c8c54927f 0x197a4a0c26b045e) (w 0x154420465f838e 0x1e3e242878e92a3 0x65a4aec3c91661 0x13ac34b813d0d42))) (q (q (w 0x12e425f8cb08d43 0x114225fc1a50d1e 0xf345ba4451895a 0x25b629d8bc492cb) (w 0x16d24c6c55309fd 0x150c2da49b78912 0x2816712802093ff 0x1c72503c1a91939)) (q (w 0x15bc7304a0b8aa6 0x3bc29f870909ca 0x2cba3c9c79301e2 0x5245534a138b06) (w 0x2a4605c8a62944f 0x14f429d856912a9 0x2a7e29c8b66953b 0x9ce27282730a0d)))) (q (q (q (w 0x1aac3568e3f1609 0x1bb461e863f0cfe 0x2afe336850a954f 0x2b2e09781390f75) (w 0x2bae04680930f75 0x4a380c0ef0e01 0xcac00387291992 0x28ae5158d14960b)) (q (w 0x2c3a524c1af1491 0x2a7226ac4d509b6 0x16ac2d4829d0786 0x197226dc40307fe) (w 0x16aa54ec93d1b82 0x1922586c4c90a7a 0x1147384649888e 0x2cce31085d0965f))) (q (q (w 0x24ca59cc58d0019 0x9940b0493389d6 0x59a132cdad02ca 0x704132810b006e) (w 0x2d1629c8d3e84cb 0xc525a3c1e5165e 0x2d9e1c98d3f1432 0x18042e08cc11069)) (q (w 0x1ee25b5c8b10482 0x18045b5883503fe 0x2dc60808b6b9162 0x1ee458784490b99) (w 0x2dd607f855d0a96 0x11243458531161d 0x317c2e685cf0862 0x1ee434b84eb09ee))))))) (q (q (q (q (q (q (w 0x1044a7886716ea 0x3b4427831305de 0x11265b880ff03ca 0x145429484b514e1) (w 0x2dc634984eb0a22 0x1a2c295864914e1 0x2dac3498b7101ce 0x173c02284eb0482)) (q (w 0x17ac25d850e8b9f 0x173c27c44bb8d26 0x112622484eb09f6 0x173e03a805302b1) (w 0x2dae2ae854b0031 0x296e349844714b5 0x36ea224c4491599 0x9f42014b758a9e))) (q (q (w 0x89c3dc4b838506 0x244441a4b9192b2 0x22c412086010b82 0x2e862e08896972b) (w 0x2e847198355132d 0x2e54033805d00d2 0xba42478c1480cf 0x378429b83550452)) (q (w 0x1d5c35e406780ce 0x1124033448f9a7e 0x7b4250848e80cf 0xbd448480f10a16) (w 0xc3c18a866f0ce6 0x6e457f840e891f 0x2e561aa832b05d2 0x2e541458d8b14c5)))) (q (q (q (w 0x2ddc35e4b9586aa 0x14e433780ed17b6 0xc3c18a820b16ca 0x213c1c4828b1a7e) (w 0x82e0f2805511ce 0x12bc2d380cf1b41 0x9d406081a50ac6 0x15744658b0f02de)) (q (w 0x63c29685390aa6 0x82401b8041030a 0x169a5b2c97f07ae 0x28842d688e191c2) (w 0x1fc4ef81ab118e 0x2c3c24c8b790fb6 0x14e42a9855d1196 0x238c479818f0a5a))) (q (q (w 0x15447381b9113e 0x1be420a452d850a 0x37544658aff16ef 0x13542cc4baf906a) (w 0x6740688533095e 0x1f6c57f80b3034a 0x10407f87b9175e 0x2d94142852d01da)) (q (w 0x20d44bf820b0372 0xcac45f884f172a 0x2bfc5598e328083 0x82e020834f0656) (w 0x25e41a189f91721 0x82c0fa81fb07ae 0x11240338041069e 0x19e0fe8acc8083))))) (q (q (q (q (w 0x332419a84931371 0xbc409083f911c6 0x199a105c05511ce 0x7941054285996e) (w 0x112445f8067109e 0x10656c804110ce 0x213a105c2f118f9 0x10443e820b00ce)) (q (w 0x112445f805511ce 0xd3e487883503ca 0x26ac405893d01e9 0x1c7c39e8d650002) (w 0xf0c19a8d190e8a 0x3d60908333078e 0x7ec29b8c151285 0x170c177884f06a2))) (q (q (w 0x47c03882cc87af 0x1d343a287090ea6 0x124e20183ff053a 0x142c250851d0f2d) (w 0x13560d6814f1212 0xc5469f80f10926 0xf5c1c982f505e6 0x79444f88e3106a)) (q (w 0x21f445f805511ce 0x186c30c85ff0ce6 0x112445f805511ce 0xf5e1a788670082) (w 0xaea26ac67309a9 0x2e0c20183ff053a 0xc5469f848509aa 0x7f4427839305e6)))) (q (q (q (w 0xf5c46a890f106a 0x15447381e511c6 0x10443e8449117e 0x267456c43d7869e) (w 0xa5c1c4884f0226 0x239c33783d70d7a 0x21f422488bf00aa 0xd3e1a788670082)) (q (w 0x31f442780671069 0x15447381e5069e 0x112445f804110fa 0x213a020c8b10c02) (w 0x1ee4277894d16ce 0xdc56c8251011a 0x22fc02a88e703ca 0x3de0da80f680cf))) (q (q (w 0x6d41a7cdad02bd 0xc521ebc067020e 0xbd416382c30c0a 0xe4c63e840305e6) (w 0xf5c01181fb109e 0x1fec47381e511c6 0x112445f80550082 0x213c1c98b46858f)) (q (w 0x22fc02a88e703f6 0xd640ae43d78892 0x59a26ac867132a 0x239c105884f06be) (w 0xf5c26ac4d500aa 0x79416387db0392 0x1fec0338107117e 0xd3a163c4490082)))))) (q (q (q (q (q (w 0x351c3ed434f820e 0x100c5248275057e 0x63c1bd83890516 0x231c3ed43d7830e) (w 0xa640608955019e 0x28aa067c89f11c6 0x81442788d50726 0x34fc42742058402)) (q (w 0x5bc0c28389074a 0x130c067820504ea 0x16ac58785650ad2 0x152c2d38c07166e) (w 0x7941eb85390aba 0x33e01e805511ce 0x33c4658553165d 0xb1c41a81b5069e))) (q (q (w 0x1043fd810700ce 0x1352033c449117e 0x33e08381a703ca 0x6160c38921031d) (w 0x33c01e81fb03ee 0x41c0d383f900aa 0x1f6c01e8ba8819f 0x232c58781af09aa)) (q (w 0x33c2a9855d0a96 0xf608381a703ca 0x1f6c0d782651195 0x2b6401e8251012a) (w 0x1fec22488bf00ce 0x305c6d6403d8082 0x19e0e5836114fa 0x21f2067cdb10665)))) (q (q (q (w 0xf402087fb00ce 0x15e4006403d95b2 0x1062c68a70801b 0x2632033c54b09f1) (w 0xe456841f7820e 0x7dc5f9816709f2 0x2d020e6c1cd0aa6 0x4c428a42058dda)) (q (w 0x12bc2448d0884cb 0x10c462e42c78a52 0x29c26e8bd0869f 0x11265bc865287af) (w 0x24fa257c4dd1bd9 0x135628881470282 0x29bc2aa8dbb1a11 0x136468445118eb2))) (q (q (w 0x11342e6451589a6 0x14ce53184148a5b 0x298c1d886430e09 0x155626e8d088a6f) (w 0x166653482d914c5 0x23c22e6c9d90372 0xc1407546058ad6 0x144c298868a8ca7)) (q (w 0x1a2a071c0df01c6 0x13ec2958b7101ce 0x1a4c27580e309f2 0x1a4c32440e38b82) (w 0x14ae3108bfc81cf 0x39c684853194e2 0x33044d9883d01c6 0xb4c30085c11036))))) (q (q (q (q (w 0x6ac0ad4649907e 0x19263248ad48e0b 0x1c0a00bc01701c5 0x682071c07d00ea) (w 0x68a3cbc1490372 0x113a487c40f1522 0x2b54490cb7f101e 0x6bc2d5493f85a6)) (q (w 0x26562a18514931b 0x5b40dc83d90345 0x8ac4c6883d1072 0x135c2f78cb30f86) (w 0x342425884ad0966 0x122416385390986 0x170469789951086 0x20fc300881b1366))) (q (q (w 0x213a163cad505a6 0xb1c238893f1a26 0x265442185390986 0x30f2163c6491082) (w 0x240c47d43d98dde 0x1b52238c4b1095a 0xa40ad44b38792 0x3422014c0770192)) (q (w 0x1a3c59540c98176 0x240e322859111f7 0x2f3a4c6cbab0dad 0x6dc51349958dce) (w 0x15b426285a4933b 0x289e324884093f3 0xb1e2dc82c70b69 0x148e29180db195d)))) (q (q (q (w 0x3072534c68f1739 0x50c1a44a91889a 0x2b82559c6970606 0x41c4c04ad18dea) (w 0x1ffe08887fe9303 0x2c1c4aa839507a1 0x1a6c36b8bcb0552 0x2dd256cc7790ece)) (q (w 0x152c4fe4ae18df2 0x2c1e2a58dbe93fb 0x298a587c1ab18d1 0x1ffc053819517a2) (w 0x2cc06847ff8386 0xbb40e180a70ffe 0x298c4f747ff8a72 0x2d5216bc2d705c2))) (q (q (w 0x1bbc5a949ef886a 0x2cbe13d893a9657 0x1b7c61882b91369 0x331a4dac6e70d4a) (w 0x3c4380495792ae 0xde4143848c8e03 0x3c4013894e86f3 0x20c0ab448d9442)) (q (w 0x113c25a8bbc8107 0x10cc0518496968f 0x13d627a89ac8147 0xbec191833b0e15) (w 0x97415c834c8e17 0x113a12ec695045e 0xd3425b82b98286 0xe0400d88970bda)))))))) (q (q (q (q (q (q (q (w 0x170417d84ef0d16 0x40438549ad8d2a 0x1a2c1c1837d135a 0xbec2e0869509de) (w 0x1c2e08083268707 0x9d410185d30526 0xe0c17d85c1045e 0x9d418e8d2c935b)) (q (w 0xbec06f825d0692 0x1a542e089ad0706 0x174c149832681bf 0xae412e431d8406) (w 0x12dc06f831d04ea 0xe0c4d688970bda 0xbec2e086950036 0x29c4599801c8037))) (q (q (w 0xd341c0868b09da 0xbec2f4844f00d2 0x17045c68bf904ea 0x1e7a06fc6410d2a) (w 0x97610387a30c02 0x287421242b98466 0x2f2415c431d8baa 0x37c2f88233063a)) (q (w 0x37e34a85c10036 0x8cc21382070639 0x6c2e085ed0bd6 0x97206fc0df0d2a) (w 0x170400d831d03fa 0x1a5422688e48037 0x170406f801b040f 0x37e34a82148037)))) (q (q (q (w 0x2a9210ac2030c5d 0x29c42e8425d8272 0xd0c17d836a8573 0x14744d8431d869a) (w 0x1b5c36a829f094e 0x12143598b1507fa 0xe4c4d0869b052e 0xe061808970853f)) (q (w 0x1b0414e847f12a9 0x301c59b840307fe 0x17a61b78d888707 0xa8433686bb0d7e) (w 0x4846148ce10a12 0x13c0268a1a8c5f 0x74626f81d08daf 0xcdc3b980571609))) (q (q (w 0x225e0908add13e6 0x81461e82af13a9 0x16a429d8c08855f 0xcd2472c47d0b4e) (w 0x18c24b8c3331aca 0x9f435e463186aa 0x2f2a4d6c39507fa 0x2a964788a1b8552)) (q (w 0x355a571c6ef15c5 0x4f45654b058b12 0xf761ee86fc9597 0x22ea0eac1c503a9) (w 0x13cc1324115822a 0x11c62c8847084cb 0x27f237ec69716d9 0x1bd41da48bb89da))))) (q (q (q (q (w 0xe9e34883a6876b 0x12ea25fc597097d 0x1a4c26a44bb888e 0x1e5e1ef879689ab) (w 0x26122f4c6070bd1 0x73c16b49858c12 0x279620f89e485af 0x2bc218bc6f5062d)) (q (w 0x1bd452b49fd84d6 0x24a61e3892894af 0x24722a0c3550a81 0x534041426384c6) (w 0x10e02188088107 0x2032131c263189d 0x2d2c56c4809962e 0xe0e58b8382901b))) (q (q (w 0x63a48eca65115d 0x29964bf81850516 0x179a0c2c8f70309 0x1aac55a45e78c0e) (w 0x15f47164ab58dda 0x17ec46d45478a8e 0x2bc630b8d0a95b3 0x2ba25a9c97b1919)) (q (w 0xab42f64b65872a 0x2d9e346867f13aa 0x2db669285f91b09 0xd630580350ce9) (w 0x20ca5b8cdef103d 0x20fa5c8c8af0c02 0x206a5cac8570036 0x2e54300881d0036)))) (q (q (q (w 0x11942b7898c972b 0x26e23dbc9890f6e 0x26261cb8d0b0502 0x109c214875b0f79) (w 0x1a7428e86be8eb7 0x4c409d88228a3b 0x298c052818a8d3b 0x317a5d4c3e31232)) (q (w 0x36125d5c68f0b02 0x2a025d7c5430a9e 0x134c2d94a818de6 0x2b4e07f8ad29777) (w 0x26de2c189b714d9 0x217a536c4df1785 0x15fc2d84bbd8d2e 0x11b6250846c8b63))) (q (q (w 0x127e24f849d1795 0x7fc21a8bdb0ba9 0x2f1669782749787 0x100a4bcce3d12f2) (w 0xc045e24bc98726 0xea46264bc58d0e 0x156c2a48b6c979f 0x1bd433084b11496)) (q (w 0xba4728861f102e 0x15441944b18fce 0x27fe2be89fe902f 0x7f41cf894904a5) (w 0x179449a4a4b86b6 0x97c1e1893a96db 0x25346ca493b84ce 0xba41b08416929b)))))) (q (q (q (q (q (w 0x2f1e2278bc697c3 0x1b7a5f1c0a504e9 0xaf25f6c6ab0b1e 0x8c611885ef00ca) (w 0x2d0236bc04b0dad 0x150c48f4b418dde 0x25340b34bf189da 0x6d45c8810d06be)) (q (w 0x2fce30088ae929b 0x2da24c9c2fb1325 0x2a640ad4c098abe 0x15ac5524a9982aa) (w 0x16042c2893e982b 0x274c157493f9086 0x18fc55a86e10a2a 0x305e16982af8dda))) (q (q (w 0xcca60ec38d07fd 0x10cc27f4a1f943e 0x2bf61728afc983f 0x2034617cb831a15) (w 0x169c23e83d50a76 0x2d6460a8b5711e2 0xf562b5869b035a 0x1ed42b5869b1319)) (q (w 0x20ec4248b570ef2 0x14f429d869b0bb6 0x169c0a680c3109a 0x17a435f4c318ad6) (w 0x206a2f4c69b19ce 0x145c0a9821f048a 0x1d94286804908ee 0x11b441e827b04fe)))) (q (q (q (w 0x20343ec839907a2 0x20ec424838906de 0x23c40d388390656 0x87c122427f88c2) (w 0x1d1428b828104fa 0x87e1e887610eca 0x9140f28bfb1bd1 0x17fc30e436f9036)) (q (w 0x1bfa1ccc7530f16 0xe64167836f0422 0x47c0a9821f04be 0x342c30b846d0a1a) (w 0x14e429d853d04fe 0x1f0c60a88f10bd2 0x30c42ed856b0356 0x212441d832b07aa))) (q (q (w 0x206c0a680c3109a 0x14ec29e89b108aa 0x32d460a88f10bd2 0x20ec424856b07aa) (w 0x30c42685db0656 0xd320a9c84f029a 0x1bac114821f9202 0xf04319850d022e)) (q (w 0x1a544788bcb08da 0x15c40a680c3109a 0x11e445d8d0884ff 0x197c41c8a4d0ef2) (w 0x2cb436a82770ac6 0x18cc32082751796 0x1a1c180890111de 0x1a5441d88490d06))))) (q (q (q (q (w 0x2134114827f0d36 0x244213fc14d0186 0x18cc36a83c101be 0x8a428086950bda) (w 0x213434d8ad50b82 0x37e13f814d0186 0x342a13fc0a51461 0x180440d42cf8f1e)) (q (w 0x54c41f884301be 0x2e5206fca27109e 0x4d43f041538656 0x2f1456a436f81be) (w 0x25bc1b789431282 0x37c3f082431036 0x2e1c56a40df8656 0x379c06fc0df0452))) (q (q (w 0x9d44ea89c48487 0x90c0a9884486df 0x13142d440df81be 0x37e06f82d282a7) (w 0x1aea121c3830b55 0xe0e29e85a508fe 0xe661ee8bc5068d 0x1ab435f89491929)) (q (w 0xf561f08cf50d32 0x1f821eec3c70e0d 0x115606f88370e56 0x27c223bc4d70aa9) (w 0x18cc4d886630a76 0x37434d83cf196a 0x212426184c9098a 0x31ac41c82e91076)))) (q (q (q (w 0x21044a8884d0bf2 0x210c06f88370c92 0x145e16986eb107e 0x37c41b80dd05a5) (w 0x155642186491082 0x298a395c53b1361 0x8ec48b8c8113fa 0x26c424c845505d2)) (q (w 0x344c1c18cb50a76 0x34bc28b8555079e 0x2b5416985f90b82 0x213434d8c6b1072) (w 0x192442089510ad6 0x20dc41d8849107e 0x1156375884301be 0x309228bc6ef17c1))) (q (q (w 0x115442785558dde 0x11dc63f47658dd6 0x6bc3e182eb012a 0x6f42628d090b52) (w 0x213c3758843107e 0x20e40da849908aa 0x131642185690eca 0x10e42208b35108d)) (q (w 0x484670850d0422 0x20dc2b484c50fc2 0x210c22a884f01be 0x21c22b8804898b) (w 0x1b5c3b9871307ee 0x20e222bc12102b2 0x132441f47139a56 0x20ec424845708ca))))))) (q (q (q (q (w 0x301426286eb0476 0x37c41b88430fc2 0x115e2808951109a 0x210c22b84cf107d) (w 0x16840d6862e88af 0x210c3f0884908ae 0x254442680df106e 0x6b438944578a02)) (q (w 0x115c2d285ab0ac6 0x1f8422a884f0dd6 0x1ffc68444579086 0x1f0c5718d2b08ee) (w 0x210c0d681ab1072 0x213c0de87e10dd6 0x10f441f45a188aa 0x1b5c0098a9d100a))) (q (q (w 0x16840ac81550ee6 0x1f8409084570a7a 0x37c41b883b1092 0x254442686eb0476) (w 0x2a7222bc8430a02 0x48c1fb84e71032 0x211440782d28b43 0x1684011883d0bfa)) (q (w 0x20ec29e877b08ca 0x20fc262853b1092 0x115442786eb0476 0x20dc2808951109a) (w 0x10ba317c84301be 0x10fc36b845b0bfa 0x3dc317842f8002 0x20dc2b1859d107e)))) (w 0x1db429c845701be 0x212441d853d0e8e 0x254442688430a76 0x262c4c50a02)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,1108009218089869462),(7,548888),(8,8302025738899525206166),(9,2435204416456364179460),(11,1040457422702567571),(12,119860593524869),(13,127008962437301),(14,119860593524871),(15,119860593524883),(16,657604719426961424),(20,2951623180726640427013),(25,7674638256168252850309),(26,2474706541639984282934696663859250),(29,66498447197157976790220944),(30,17047003262),(32,1031446924644434117),(33,887309742644600965),(35,7231862348606625349765),(42,2072663),(45,218259904036963),(49,69521425837986203972141206),(51,14698561684),(54,7305658333200229924999),(56,144128933447737351),(57,391835709717291015),(65,756683903913345044),(81,8707854109071897665669),(84,32038674262801896899411984),(97,1139537711398584407),(100,8043699249427126542388),(103,311992928795593608199726792726),(110,8522967772538641825847),(111,12282396724),(112,12885745728),(113,14647043593583743614985),(114,15436611648),(115,127008962699471),(116,391835709247488007),(122,17614339965350921695959654504300085273),(123,122060555886739),(129,1013402285940146216),(130,828761848916811929),(132,1031424932129742981),(138,125906430894213),(145,14647106643980540108804),(147,1126004373065261239),(149,25994340335139282386731012),(168,65965089389670053909351535265074847765),(169,436900846203641888),(181,30830818381368988665061396),(186,1126021967399051411),(187,9224371956933029675195),(189,1153045214564843680),(192,15101206595),(194,5111711973284187490642955926143120),(200,563009333223759925),(202,1004423675800354956),(203,122060220588185),(204,571983915489803958286568579094),(205,8191286718314249896081),(207,74357424408490929508958342),(222,2089179),(230,123707407409300),(232,1153045214564941969),(234,1013423728363749521),(235,8301827550826086908040),(238,213861857525859),(239,15436529718),(240,824258248953725061),(241,140200686092433),(246,1012666085185398941849200246788),(249,10773348923201055662084),(251,15101100185),(258,1148544913673683120),(259,1040455773166428295),(261,562985691240636452),(262,68915560935102388437680265),(265,123709756670112),(266,8449626711987857039533),(267,807160482324201356930176049158),(270,10847144907794660253702),(271,74357719596914759800504470),(280,8781690615065086386311),(283,77077507516117049700319382),(286,19647332235249081842548777),(288,17047535742),(289,2535541388632694783153534759567392),(302,8523224525002509590663),(304,1139548709937668268),(305,17614096561584327188257083269163991089),(306,1108003719121936531),(308,1806001728584532012),(310,9445804942310728138925),(312,15101255888),(313,563009333156831302),(314,12483674284),(319,936843840987472014),(322,77380034145971123476807814),(324,51683154124822),(326,10201391128),(330,8744603462786767601812),(331,563017030878896181),(335,38388006918186353922916405),(337,30239925592079),(343,9408879932815751675956),(345,9076838540038198648975),(346,69825297080375),(347,463922444504342535),(348,1062975421309206734),(349,38085074311363111413989420),(355,9445746397713320378420),(359,2576175536713659902444099661742140),(361,15436513332),(363,990898032773046412),(365,51682885181459),(368,106115355779217),(371,140204243140801),(395,9335115464621499588777),(397,1040435979809628329),(398,609124534778335596562311479446),(399,144296673280162957671179105701973771796520),(406,8523224517304988532871),(412,8523256050199297187976),(415,1148524020133863584),(416,100617462030469),(417,855785096552431766),(421,101167217877125),(423,125909182554260),(430,869298094323531929),(439,77077544414123640489361580),(440,33539064520742),(442,441397847553171511),(444,12819341489),(447,1643872141999194156),(448,860288146155643045),(449,563017030140936269),(450,1148547662855405744),(451,67623992074276),(460,609135717452879030319060426902),(461,328798508603850769),(462,37480611392548597437677612),(463,1031430430090764457),(467,140203236270263),(468,16980091054),(469,3468379712220525805572),(474,2072769),(490,5192928275057367433058014058225756),(491,112711687209105),(492,1148555359436914881),(493,609136323133165828765366542398),(494,117571946960034927953240108),(500,12819292332),(502,15436283928),(507,1842008532686258180),(516,69820151979125755559075862),(521,122106193731489567527477280),(525,80273342496835),(526,114905475432540),(527,6308945987),(530,108311694327940),(531,109411205955716),(532,116008275722372),(533,124804368744580),(534,441403896880578610),(535,97926201482583545144074247),(539,125358352932996),(546,12027736546106405347334),(548,628945781760990156851004973196),(549,423386196346060807),(551,117661570228358),(552,126457864577158),(553,139103590686889),(554,123157382946868),(555,1008905282778751028),(559,1576329145255452749),(560,1499283),(562,15053020595190753755202),(564,112709740839044),(566,69827377619015),(567,113809252466820),(568,1153061706769506511),(569,572025877991931983),(570,120406322233476),(571,981899629812654132),(573,130307430326404),(574,53332622811168),(577,563017029805252677),(581,7181353014),(582,247727118711201797),(583,2535556242401123408411066957504534),(584,292766964148076561),(585,1182057924753260983506807394971399410128404484),(586,32989308690452),(589,1040432681274720431),(591,69827377635407),(594,38387453479846891496267846),(596,9445602264933595545769),(597,1031425481885761669),(599,1153060606586519697),(600,16980426945),(601,572024230267854903),(605,1040455773166649551),(607,9408807865323961450646),(610,8264952045187849969716),(618,127008492937348),(621,170158797699022539169002621727426616852512),(628,1751949738842415122),(634,9076816018189959184531),(648,77380587521265689953566772),(650,1013429776953016372),(651,9408708776784901177497),(654,68725852823612),(656,140202833838225),(657,262472003489930288054682533909),(658,8522967767039405907993),(659,572007736318550042),(661,127008962617540),(662,127008022913159),(663,1031423831812808851),(664,1040457422635385037),(665,9445602264932790157472),(666,314467601055266492132563820548),(667,77380550654806287996919984),(672,9445602264933259878567),(675,140752589643984),(678,15033229408),(682,140200685936793),(683,1153045214564819104),(684,247607957531442167461206704134),(688,1139532215585603648),(698,8522967767039607234585),(699,936832844864536709),(716,1153027619828408480),(720,4561042779112421436030262873390506371004284932),(726,15089828501747556081668),(727,68726724976693),(728,1153045214430683343),(735,5839020087),(742,17181450424),(743,328784215422476295),(750,9076870067985174937806),(752,4501505510174120886311),(755,864790092891242603),(756,38388006873149258003284014),(759,130857387475110),(761,15302303891),(762,9261373541367915528358),(770,572025878663061566),(773,7181320242),(775,1148548761964495031),(776,140203236532407),(777,69825095983126),(778,563017030409134125),(782,1639370194458083372),(786,77682818994189793674821800),(789,108099036849946628),(792,9076667379610442653865),(797,1648378493358686254),(798,17114521753),(804,14429880372),(806,1013430876330262673),(807,990895282853150853),(809,7748474768760792842387),(811,138849662721518068680408353185193921757188),(812,131407076188294),(813,120960708944025),(814,51682885427219),(815,123708011634857),(818,436900846270685201),(821,15302393920),(836,950363987329343654),(846,8265109703064537825376),(848,1035946124077375622),(856,1144052860663316666),(859,1139531663681945745),(865,74357719596934550942761128),(866,1139548160047980764),(867,108097937136992260),(868,10200883224),(869,139102583783488),(871,1153060607593291949),(875,47832446869511),(880,1153061708313116862),(881,138003609215111),(884,126458199195721),(885,12080971828),(891,423386197420032007),(894,968378385771675814),(895,8523220012053610373207),(896,14499438108649850052614),(897,1787965337157812228),(898,436862909092601864),(899,1751958533056086060),(900,1823994134176776196),(901,846776247694688403),(902,9076626847213997441172),(903,3252489),(904,3318025),(906,3285261),(907,3350799),(909,3252501),(910,14765711541),(911,3318037),(912,74356280566225577106915463),(913,139103322169492),(914,571987392802971689),(915,3252503),(916,47832917008403),(917,20771439044079435365527062735395242030),(919,3318049),(920,3350817),(922,3219749),(923,3252517),(925,3350821),(927,3252519),(928,126458199867478),(929,125358688239702),(930,1769972931565568044),(931,14352044320389790793794),(932,1783483730447679532),(933,17614218290707897049534109230584750124),(934,1819512527466643500),(935,1842030525603495980),(938,3285297),(939,15053034108739421585474),(940,17181941979),(941,7932789082711437377590),(942,571993285661066193087746924678),(943,1148544913740849359),(946,1008912431483920436),(948,3350847),(949,9076653868811761819798),(951,3252549),(952,3252551),(953,17593863946245),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1787978535861379090),(959,1801489334743490578),(960,1837518131762454546),(961,262470492148165809933201719312),(962,2990417),(963,5172633490890096238072543470485671),(964,62871226962398830050476096),(966,3252585),(967,32947139726638968994381890),(969,67294743390343628106073905321132367893),(971,999917327729746074),(972,3318111),(973,15436906664),(974,80273342496875),(975,756685010740740136),(976,1026900988382969956),(977,80273342496840),(979,864771401797632064),(985,1134987379439861884),(987,1010197459362812227416389943362),(988,1143994578694602878),(989,963850593599782998),(990,819735405523927094),(996,9076626847212990808211),(997,8523251547150365327510),(1001,8301980702354099962007),(1003,8523427204028574392489),(1004,990895282853126277),(1006,17181941941),(1011,1884328),(1012,684627416702812184),(1019,4612122903329531928601),(1022,454892702778163205),(1024,105011884302446),(1025,1153060606787821713),(1026,47833453633555),(1027,1035908187637710950),(1028,14610384306913283522592),(1029,391843405828882440),(1030,2576175533086661015109635825705014),(1031,140203236565127),(1032,123708011634841),(1033,846776247694729369),(1034,562979093835259945),(1035,92367298945064),(1041,1008886589873487968),(1048,14462814842529937571886),(1061,68726724984891),(1065,7932955736241568268438),(1066,47832447107091),(1073,4095641094161963606038),(1077,7084373967159050666048),(1084,125357210992681),(1088,8449491560009442959410),(1090,1867817),(1092,2150098844208105591415719610859524),(1093,1008890439170834528),(1094,2150098844208105591415721020260358),(1096,887309742174822532),(1097,101165808427158),(1098,7674566190327542120583),(1099,391847256132943897),(1100,8523220013704153186436),(1101,130855172620329),(1102,1153052361860325581),(1104,120958896832659),(1110,454899300049461268),(1117,16779034843),(1123,563003284902903825),(1128,9408663735840623763606),(1132,68726725025851),(1136,8275485590898055752009130818682912),(1138,20771337609746077662833545067477958688),(1140,463922444504809545),(1141,463924093772251215),(1142,1153027619761234080),(1143,1108012517094187174),(1144,69827377741886),(1145,779213455983067284),(1146,1010196854899879905402200621122),(1147,108313439240333),(1148,106115020243097),(1149,1148557009174118615),(1150,16980385952),(1151,113260906021007),(1152,130857387319462),(1153,140204712845519),(1154,8449437547607555735699),(1155,1013432525396541492),(1156,51682885394454),(1157,16846127252),(1158,34088551882774),(1159,549703715124096755021718438033),(1161,67074706038837),(1162,84122774044758),(1164,12953575596),(1165,869295893421146248),(1166,16913318012),(1167,120960373399705),(1168,1148544913942167758),(1169,292763115857379348),(1170,571992889958408224),(1171,1153061707843354796),(1172,292764215503224854),(1173,1148519072331612310),(1174,139103590695108),(1175,833201119059836952),(1176,12214255657),(1177,135255031472281),(1178,572017632124526614),(1179,140199880671404),(1180,833265441161150488),(1181,19949674366113580356673558),(1182,10847144930335655264275),(1183,1148540512606355508),(1186,125359358795872),(1187,855768601864618126),(1188,106115355779241),(1189,887310291930628229),(1190,138550613057660),(1191,30240126828564),(1192,139102583685172),(1193,1153060608666992819),(1194,262470492037476332793191841836),(1195,9408965499556988379308),(1196,103366442524819),(1197,109413554888838),(1198,572017630178107414),(1199,9445881489759491457177),(1200,14765711508),(1201,9408695262688423854230),(1202,69826370822199),(1203,9408668240540568223894),(1204,8301904129062719258757),(1205,2213857015963320467462),(1206,68726725288027),(1207,833250047327371304),(1208,88859811125191751070040070),(1209,81917643251765),(1210,1071983718196240553),(1211,76473782489603824617488516),(1212,69218013773456227924517014),(1213,140200551833772),(1214,6641553030194527731764),(1215,98967322140813),(1216,123705327009928),(1217,69825498669118),(1218,4095636594410358423596),(1219,9445872500154973159629),(1220,572025875844210733),(1221,314467601055266502029913276420),(1222,13503588686185123004494),(1223,1130530511204114494),(1224,1153045214430617760),(1225,7932928714644005372054),(1226,17114833101),(1227,869295894495019144),(1228,1148518522240155798),(1229,436900845800595473),(1230,999917327058567313),(1231,135254830145686),(1232,69827377725500),(1233,571992890495352870),(1234,828750302635163781),(1235,125357211066432),(1236,628941247698974383220416757902),(1237,391843405828792327),(1238,563017027993190445),(1239,8523265057949247438998),(1240,274854729019115366590001463342),(1241,127008962322565),(1242,1148557009710989532),(1243,1153045214095057056),(1244,32989040255012),(1245,572010484829143110),(1246,16980336855),(1247,571992890495336480),(1248,34088551882790),(1249,423386197419933718),(1250,9224412492627606724791),(1251,9445872497404247769248),(1252,571992890495377446),(1253,436899746289295377),(1254,123708011643063),(1255,9445602264932790042685),(1256,1153027620096901265),(1257,140753461969069),(1258,140204578291884),(1259,140199880695953),(1260,140750441873584),(1261,15033172009),(1262,1148539963320828054),(1263,436871705521209361),(1264,38387896237737305700835372),(1265,122609909424262),(1266,14647138180724011745284),(1267,846777897297813668),(1268,7637807827213723418766),(1269,1040433780048076967),(1270,9335092958717722132648),(1271,1031445275376517253),(1273,391843406298685460),(1274,9224480046622017282195),(1275,1040423327975784488),(1276,572010485164662857),(1277,12685058222),(1279,140752589643936),(1280,828761849185280148),(1281,8707709976289488437393),(1282,361522017745159093962343129108),(1283,292756517445337105),(1284,756683907134595081),(1285,15101255861),(1286,69825297104947),(1287,122602056810528),(1288,7121298999747529801873),(1289,15101255863),(1290,30240126844950),(1291,14094073949),(1292,14093623317),(1293,572025878461538351),(1294,125909249327237),(1295,391851654649405462),(1296,238708374114467845),(1297,869299194305118384),(1298,1108003719927218271),(1299,12080300084),(1300,7674638263316085088398),(1301,4612140932571314167849),(1302,563000534983155732),(1303,8117414164280642797701),(1305,15369732229),(1306,120960373522453),(1307,9371909852130196578344),(1308,97866602414227),(1309,262474118076930293647676858374),(1310,5313099181977376071702),(1311,1148553160883421371),(1312,8523260544995784310824),(1313,140200014946457),(1314,6789122479188067024919),(1315,990912327162527892),(1316,436884902009708561),(1317,1031430429688012966),(1318,14905541226988472623148),(1319,14765162565),(1320,14430011540),(1321,140753461944496),(1322,119687567144360528807575596),(1323,1139531664957358240),(1324,8117414164280642797713),(1325,1040455223410835663),(1326,118210789040275),(1327,17614096554156082120614521895129235460),(1328,79167588868105),(1329,12953559214),(1330,623988277804270927761212965012),(1331,828761849185206425),(1332,1148539965200146604),(1333,1153045214564835488),(1334,8301823051074750234764),(1335,1153045214095073440),(1336,125908712800453),(1337,1148555359436914863),(1338,1139516820946346144),(1339,828761849185247365),(1340,8781505959783715618961),(1341,125359358738505),(1342,106115221364886),(1343,1126004373065261234),(1344,139104060448956),(1345,9408708773487305965734),(1346,846777897163235461),(1347,8117450179332826775684),(1348,990895284665188500),(1349,15435628585),(1350,1884201),(1351,15302656096),(1352,1040449725516660871),(1353,1108012517093875847),(1354,8191210148874247389319),(1355,855771900198109279),(1356,123615875086324776118198292),(1357,1008890439305035872),(1359,115461875736669),(1360,118210654806169),(1361,84122774044726),(1362,69827377741871),(1363,1148544913673797801),(1364,8412706209390170570900),(1365,8449437547608159715461),(1366,8523220020303169265814),(1367,1153052360450637933),(1368,8523251547150365376687),(1369,968375087236694163),(1370,140203236532443),(1371,140203236270257),(1372,139103322169540),(1373,139101174472878),(1374,9445881518900173586611),(1375,67625804152854),(1376,869295895434543257),(1377,69827377872958),(1378,1148543262258602160),(1379,53332421533776),(1380,126455917215785),(1381,824242854582845526),(1382,17047519358),(1383,15302311990),(1384,139102986444974),(1385,1802387),(1386,15302295604),(1387,16913301628),(1388,138553901154345),(1389,6752265019837868179496),(1390,391851654649405465),(1391,1148544913941913769),(1392,123708817023136),(1393,17114456257),(1394,1801492083522560018),(1395,846777897163571333),(1396,292766964148019217),(1397,7895967656007152246870),(1398,14647012062339038109700),(1399,7121289990348714803263),(1400,130300651741244),(1401,8523251547150365376678),(1402,14429888659),(1403,14765670421),(1404,34088551653395),(1405,3914975527546003584288477463912468),(1406,12483698833),(1407,106115690905654),(1408,139103322169477),(1409,15302066200),(1410,140202699489376),(1411,120407261872268),(1412,981897982156210240),(1413,69822679752751),(1414,563003284903239712),(1415,436889297707253777),(1416,3006759),(1417,1148524020469465248),(1418,16912310332),(1419,8389484636),(1420,9445881514501254799550),(1421,68725651243067),(1422,9408965508355497582782),(1423,69827176046639),(1424,127008694263955),(1425,58035376132517817715196052),(1426,463906499438460975),(1427,12953510069),(1428,8781474434586324025489),(1429,1148544913472233662),(1431,17613609744134922034277388468646780950),(1432,572017629976780822),(1433,125909249663172),(1434,140203236311206),(1435,68725651284027),(1436,135254628819094),(1437,37782953708079925550268453),(1438,140200686092464),(1439,756688860172288040),(1440,1148544912532709552),(1441,77380661164111953510400169),(1442,995364241152581668),(1443,77078245480472634096861318),(1444,2576128490155799620174094440783916),(1445,8523702366),(1446,69825297129531),(1447,135804451586196),(1448,141295700901952),(1449,77078097640791172657283238),(1450,120960709066900),(1451,572024229395554336),(1452,572025876515348512),(1453,108312969494662),(1454,144296838723706290810476723457673614475268),(1455,2576128491667288936085707345477676),(1456,1148555359436914878),(1457,140752589545632),(1458,562985690569318417),(1459,9408970011955728621740),(1460,120960709066933),(1461,14832746629),(1462,38387195225429858958237718),(1463,122106193731488467680346156),(1464,12886278208),(1465,572024229395554366),(1466,140752589529248),(1467,8301904132363603280032),(1468,932341890627543180),(1469,127008023109777),(1470,990907379897245849),(1471,140203236565190),(1472,269902968788186869195566759980),(1473,59927746158624),(1474,1139548160517742812),(1475,140203236565158),(1476,14905446628855839596585),(1477,571992890025566240),(1478,127008761110703),(1479,981902380337037398),(1480,16912810108),(1481,238713322386694149),(1483,9408947493957323702462),(1484,21103644601263457654040081686669410348),(1485,1139540462862188716),(1486,1148553159809441964),(1487,1153027620231151761),(1488,1040457421293019302),(1489,105011884048467),(1490,125358419640452),(1491,572010484829118496),(1492,8117436692174384349329),(1493,1148541614467727495),(1494,13503588675189469765710),(1495,123709890871368),(1496,1026940575902449812),(1497,77380661402830224773333190),(1498,1153061708849987756),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1501,1013431976714690720),(1502,1112515566226948150),(1503,12953534641),(1504,1130504673687797908),(1505,1031445272289509509),(1507,609136323133382044984095867014),(1508,562985691106377760),(1509,69827377872990),(1510,8117490733720645304465),(1511,139105000063150),(1512,936844940499099788),(1513,118780872779649556926545964),(1514,101167217918126),(1515,6493974569610130817159),(1516,1867944),(1517,124809335308436),(1518,8412548563055132721192),(1519,126455112310824),(1520,9445602264932320280729),(1521,102266259513485),(1522,15089733919008555704326),(1523,1108003719927685270),(1524,1153047412648550576),(1525,7010591510958125006983),(1526,1153061708849963198),(1527,7010550965915685666961),(1528,123709756448921),(1529,16912449577),(1530,8449491592453157101716),(1531,7674638263316085088392),(1532,125909249466541),(1533,129757876101284),(1534,129757876101316),(1535,824251100920053800),(1536,17114833089),(1537,170161456337575601869779096912309474443270),(1538,563003285842878496),(1539,563000535318634528),(1540,139102650925237),(1541,391858252256043033),(1542,16980304020),(1543,252559716987521837668862312452),(1544,9224480049372071608498),(1545,981897982155882520),(1546,572025878663061551),(1547,1148541614937243700),(1548,1108016365720846471),(1549,436884899660742676),(1550,562985691710447648),(1551,120960037585029),(1552,1153061707239112879),(1553,1153061706366836926),(1555,99516138307731),(1556,423386197889835033),(1557,9445746397715199697049),(1558,14094540948),(1559,4686035980413802225696),(1562,9334863232799689334808),(1563,1153061707440578750),(1564,571992890495352854),(1566,1153061709118496990),(1567,69825498636355),(1568,869295893421146260),(1570,828762947891437631),(1571,563017029805056045),(1572,1153061708313141438),(1574,139105000063164),(1576,571992890830938160),(1577,6789217068525815013509),(1578,8781690611767021191318),(1579,436884902143926289),(1580,572025878461554743),(1581,571992890495377430),(1583,1108007568553951367),(1584,563000534513369133),(1585,9076838537839242788999),(1586,139103590695076),(1587,139104127328388),(1589,4686035998007800373303),(1590,32989040254996),(1594,16980304025),(1595,74357129229057803783684231),(1596,4685864843627626668057),(1597,1108007568822427783),(1598,562985691106394148),(1600,7121289990348714901657),(1601,923334691372802184),(1602,391858251249369095),(1605,3468379737510098706453),(1608,2028404386586195586886435954900998),(1611,999919526551486614),(1612,1008926177124515936),(1613,262474421489161483201370275844),(1615,139103724937380),(1617,1139532215585275928),(1619,138003474841748),(1620,572013781216305199),(1621,122060220588179),(1625,8781690619463803961513),(1626,572025879535558743),(1628,9445800424966601416864),(1629,77078319199902630703136940),(1630,572004986935435337),(1631,1031427681043259561),(1633,119687567288493311217205314),(1634,1648378493358686257),(1635,9408965508355497320620),(1636,391847256133115929),(1638,990895282853200005),(1639,117661570228361),(1641,68723436593188),(1644,74356870835014338048475289),(1645,8117490733721517818004),(1647,9445881521099197178046),(1648,423386197419933721),(1650,4685909891719534927897),(1651,69827377856604),(1653,436884902143983641),(1654,3210048751038498021398),(1656,549493036447842323),(1663,4685909891719199383577),(1664,572024229798355023),(1665,126457663250599),(1666,100617461989529),(1669,69827377856572),(1670,855785096552431751),(1673,572010485164728400),(1674,454896551270432809),(1675,126457663250575),(1676,14905446628856175190060),(1677,144296838723706290810587421937615168020501),(1678,2150098843603716468584700197396484),(1679,981897982156128310),(1684,140203773141168),(1685,140202632290473),(1687,125909249401001),(1688,981897982156013608),(1690,140754602934447),(1692,17114325164),(1693,16616688747296235092697038377055305734),(1694,14905446628856040955950),(1695,563000534983155748),(1696,391858252457369607),(1699,6494042131851214160008),(1700,12483698857),(1701,11678351515),(1703,14315123785353289572356),(1706,815235105438089240),(1708,454899300049502253),(1711,1040432131384615062),(1715,66498041377804352138584212),(1716,8523251547150365376681),(1717,9076820505846466666662),(1720,1008906931979452512),(1721,828762948495548566),(1723,490925348289396781),(1724,9445746397716005118112),(1726,8191178623127905370262),(1727,141302344679488),(1728,572024227247915055),(1730,119860593524808),(1731,1013411083510292628),(1734,328776518169952263),(1739,828761848916770969),(1740,2150175607069896720337864199553028),(1746,572024227046481959),(1747,1148555360443424943),(1750,1143998428126150782),(1751,1035927981732978822),(1753,171519926963825246001728762837231802195990),(1754,32947139744644019507281964),(1755,131406002446473),(1758,824242854582845512),(1759,990912325283381388),(1761,17614360195764928077432756408097587204),(1763,1040432130780610710),(1765,864775251229179968),(1768,117661570228367),(1770,436871705521192977),(1774,125359359328352),(1778,125355601100824),(1783,12885426217),(1787,936844940499099784),(1795,8191178622027588354190),(1797,1040432681274671254),(1798,828762947488784520),(1799,2150098845719558045365482201071620),(1800,140202699489352),(1801,9408843893572164190248),(1804,2150158270771006118239079124811820),(1805,1148544913941913775),(1810,328798508603834385),(1811,1130507972356915350),(1812,238718270792957957),(1815,77379554490089513927573649),(1816,126458870956128),(1825,126459139850336),(1830,15435866184),(1831,1884261),(1832,1884388),(1833,124809201172684),(1838,314473645979557527896218501152),(1839,2150185501824687082370019671310342),(1841,122106193731489567527501856),(1847,1153048512159940783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35406980a70191 0x3260da82eb012a 0x210c26184cf0f86 0x131441f85a90dd6) (w 0x115c22a884f037a 0x11dc06444c59086 0x6bc3e180c9837a 0x210c26285551072)) (q (w 0x115c22a884f0dd6 0x213c06486ea88ef 0x210c4e587c308aa 0x115a064c47708ae) (w 0x32441c44558eca 0x326513883f08aa 0x3242cd893f182d 0x115e0e080c888ab))) (q (q (w 0x3244a886f30a21 0x145427684f888ef 0x154c47885630b66 0x20dc1e480c9020e) (w 0x213422a884f01be 0x115641c845708ee 0x10e419b82111135 0x21345618add0c66)) (q (w 0x192442089510242 0x20dc1e484550fc2 0x115e40d883901be 0x158c2c08c291081) (w 0xabc06480df106e 0x213c22a87e10192 0xf0462442af88ae 0x1bb431f82af0192)))) (q (q (q (w 0x2b240648457109e 0x17c11c42af9036 0xf242928a268473 0x1f8406f8839106e) (w 0x2a9a22ac2d308aa 0xb4c22a884f0b12 0x2fa2157c0c9055e 0xba4483845589b2)) (q (w 0x20fc56a86011036 0x115e06482af0df2 0x20440580ed1b7d 0x137c28a87c3015e) (w 0x26cc69781c70b6e 0x115c06f88371082 0xba422a82d30b82 0x2b5441f86011036))) (q (q (w 0x192406482af0df2 0xb4e08e8d8c81bf 0x37a22bc6331001 0x241a06fc0c90aa6) (w 0x25f437c82c715c2 0x3242cd82af07f2 0x345a064c0df0fc2 0x161453540df8972)) (q (w 0xb1e2c28d78855f 0x2dfc40789e31655 0x18fc2e086c288ef 0x1a9c36244c58d1a) (w 0x115418b8b8f0a8a 0xc5e1d18bbf0c3e 0x115645a85fd1145 0x27b45464317862e))))) (q (q (q (q (w 0xc1c18b8743104e 0xc5c30f8a80862f 0x114c22a45118e86 0x17e445145118a22) (w 0xebe1d780c88a2b 0x12042414317862e 0x15ec2c28b8e8903 0x150c2698b8e8907)) (q (w 0x15165ba85b50b72 0x17c3d981011209 0x252408a8a4b04b6 0xd6c02a81fd073e) (w 0x2d72080c05515ae 0x17045fc439f8232 0x15ee3218a788aab 0x6dc0d1817d17a1))) (q (q (w 0x18fc30741a38172 0x183e37989868b73 0x57c0b0809506c5 0x1ca41e38a5486c7) (w 0x1ce439b871f01e6 0xeaa317c02b03e6 0xb5c6a346498dee 0x6b420142d794c6)) (q (w 0x1b162a58a468d87 0x6dc0be8bef14c5 0x1b542538b808dd7 0xf8c531471391e2) (w 0x107620e80d087c7 0x2c2239cc0551145 0x4ec54847658a62 0x16662cc89d88edb)))) (q (q (q (w 0x14da3c5c5e519c9 0xc3412245378816 0x86458582aa848b 0xa8e1e782a30c6e) (w 0x3c41e9838f18d9 0xe0c3bc8c9b0ece 0x143433684e50882 0x864664850905b6)) (q (w 0xaae1788121066a 0x1b92186c02b0755 0xa846e143ab8bea 0x17d6178890d066a) (w 0x6721a0c3410191 0x366225ec1a1097a 0x375403985a701b2 0x1d9e0d589df118e))) (q (q (w 0xd0a3e1c2f519e1 0x2dd23f0c05f00ba 0x61a3ffc6f9038e 0x1e8c07684fd007e) (w 0x68408b81450106 0x16dc26f846102e2 0x1fac37c865f0afa 0x2d8c6c2403f89da)) (q (w 0xf7c37c8553007e 0xfe40887ff038e 0x4d470582e3081d 0x20e1d8835707be) (w 0xd5c0418135135d 0x16de3f38083837e 0xe845e18dbd12f1 0x1afc1ab8539020e)))))) (q (q (q (q (q (w 0xba420783891ca2 0x22bc19f88b10d36 0x16dc1ef835714ea 0x322041c083037e) (w 0xd542544357964e 0xb8c47b84fe8743 0x12a620a818f05da 0xf7c29c80ed0372)) (q (w 0x2e7c6ea87cc8b6f 0xf7c1d088250b6e 0x2e321d0c8a50fd6 0x16de3f38bd90b82) (w 0x1a2427c465f8476 0xd5447685410306 0x14e41ef865f104a 0x27a21d0c3a114c6))) (q (q (w 0xaf205bc22d016e 0xe8205ac22d016a 0xdfa1d0c03f0106 0x342c188861d05e6) (w 0x15063b083d086ff 0xe3c4aa874516e6 0x2f2a1bfc69b06fe 0x2a5a31cc56d0c72)) (q (w 0x1f340e7880d0166 0xd541cc41cf90fe 0x1af40e78dd5104a 0x1a5c0a586391702) (w 0xfe41bf8c151146 0xf7c455887f0656 0x22c434d853b0a7a 0xed445783a10dde)))) (q (q (q (w 0x20c3f5803f114a 0xa0418a41cf8b86 0x197e1cb8d0b0733 0x222438186390ef5) (w 0xc4418a82f503e2 0xba41138afa8fff 0xe242ff882506aa 0x1240e788a70ffe)) (q (w 0x14f41ef88ab10fe 0x22c4452865f0a76 0x22bc3f583a10dde 0x73e01f8083076a) (w 0xba43e68dd51049 0x11843d147ff85da 0x20946ea87cd0fb2 0xf7c1c4840f06aa))) (q (q (w 0x1ffc0dc81cf0a72 0xfc45280830fd6 0xdfc31c8b80839f 0x35a4726437f8cbe) (w 0x7ac41283550c73 0xc4418a82ef06fe 0xcac1fc81cf1a16 0x14f41ef88ab10fe)) (q (w 0xe8437788b10a76 0xfc45283b5115e 0x18cc11082bc839f 0x1f345e58a630172) (w 0x69c0d5859f081e 0x15ac5d6437f86aa 0xc2c33a877d0bee 0x18e22e4c0ef0b92))))) (q (q (q (q (w 0x17262e4830f05de 0x229c5e18ad30f45 0x3b429c8d0b0b92 0x1de43da877b06aa) (w 0x2d5c23283f70092 0x1a6c1ef82e906fe 0x22ac1d086ef1162 0x22bc452853d0a76)) (q (w 0x3c443f803f076a 0x20c3f581cf01de 0xdfc1c48d6686ff 0x3b429c83df06aa) (w 0x27bc5ec437f839e 0x1cc45184610f46 0x2d5c23283f70092 0x172641288ab10fe))) (q (q (w 0x2c1c5bc84dd1b09 0x1f640508a6317a2 0x2f8c0ca463985da 0x6740d28a6302de) (w 0x1e8c0a280b3016a 0x118417686330c72 0x6ac2cf87cd1796 0x3bc1bf81b90b92)) (q (w 0x1a6c0e780ed01e2 0x14ec1d086ef1162 0x22bc1ef85390a7a 0x1fac01f88a5076a) (w 0x29451e40b58106 0xa6460a82750256 0x1afc1c783970e9a 0x2cf40b788b10d36)))) (q (q (q (w 0x6e4455818f0312 0x1f9a0e7c87f0e12 0x8b405e82bd0c86 0xf7c19581cf14c6) (w 0x2a220e7c049104a 0x6e416c8bbf14c6 0xe862db8a6286ff 0x11840e787a30c9e)) (q (w 0x22bc45287eb01de 0x73e1bf81b9076a 0x29c13a80b71b09 0x193c3e687a3014a) (w 0x5bc0b8816d1baa 0x73c1d0818f0312 0x22941ef81b906fe 0x2d404187eb007e))) (q (q (w 0xe9c3f340b7904a 0x2745278030839f 0x7a40dc83a1031e 0x1fac05b80f100f6) (w 0x1072018c8250106 0x6740d281790ac6 0x1f343d180b3028a 0x1ffc6ea84610222)) (q (w 0x22941ef80ed0372 0x2d404187eb007e 0x51425e407b904a 0x34c019817f0136) (w 0xce26b80bb16f2 0x1f34362855d1b0a 0x20943f587ff1baa 0x17145c0409b8372))))))) (q (q (q (q (q (q (w 0x169c29185670cea 0x1f340d58767118e 0x1a6c3f588ab10fe 0x2741768032813b) (w 0x1b142ae8d850932 0x339c04d80f10612 0x1a6c35f8389072e 0x22941da88af07be)) (q (w 0x2d404187eb007e 0x6e403d8031104a 0xb9c2ae8e108067 0xc401988b10d22) (w 0x69c507403180f6 0xd54377833f07aa 0x1afc1c48a228067 0xba401988b10d36))) (q (q (w 0xf7c05a803106aa 0xfc45283b5115e 0x1e1430e403186ae 0x2e42019c47f09a2) (w 0x1fe203dc8bd0202 0x15445b4083929a 0x27602a88b28137 0x150205ac0551169)) (q (w 0xa4c14a40b78e8a 0x297a080c8f30ba6 0x34f4209417f81e2 0x13d400f4295924a) (w 0xc440778c90867f 0xf562c78c968743 0x94a209c66f052d 0x732145c2870516)))) (q (q (q (w 0xe543a741cd820e 0x11fe2098310883b 0x3432268c3f11561 0x27ec0c744f587be) (w 0x22bc06188a28a83 0x190422385ee8187 0x1716089870c8b6f 0x23ba2e4c4610f3d)) (q (w 0xbfc3854639844a 0xa262b282888c9f 0x1c2e00c8b6b183d 0x2b40c781930319) (w 0xe4c63640ad8aba 0x64e1e18c1c831b 0x1d9e092843f0a19 0xc7a3c2c93d01e5))) (q (q (w 0x1ed61fe831f8536 0x3464092802b0e11 0x215418783111ab2 0xcac00389c1066a) (w 0x192c58c47ff85e2 0x8f6178823c9003 0x13b403348118726 0x20661e4881080cf)) (q (w 0x32240dcc270191 0xc64366410d821a 0x1a9c2a484ed1822 0x20de00c84288633) (w 0x19cc17c8d410025 0x32241cc32b000e 0x7441b483b8226 0x544d98bc6906f))))) (q (q (q (q (w 0x1a9c608483d8b82 0xc1419f483f89da 0xcfe576890c860b 0x1af2420c0e302b1) (w 0x1d22421c3971aee 0x1c40a8c6d02a2 0x2b4a422c2f10656 0xf0c1ee48478aa6)) (q (w 0x13c42c6817687bb 0x13c61d680c882ef 0x34c21bec37d0d61 0x40c4ff8ae116c6) (w 0x29c427b410387f2 0x212609b8c408d63 0x21362ca868f05cd 0x20d2427ca9f0191))) (q (q (w 0x5b425e4889909a 0x29fc5df8b129137 0x34d433b867d14c6 0xf9c2b186ef05ce) (w 0x2aba173c8350372 0xe2453186c10c8e 0x1f0437781e305da 0xb9c2d284c3099e)) (q (w 0x209441a8c011066 0xc3c0a6830c85cf 0x3241b382f118da 0xc361958389075a) (w 0xdfc4cd81070fbd 0xc340f18b130f82 0x1d9c0dc86ef0b32 0x14e44128889104e)))) (q (q (q (w 0x16820f1c83505ce 0x4843b981590dae 0xdfe3b7842e861b 0x298c13a8cdb1a61) (w 0x6944ee80bd017e 0x1684011879f167e 0x1f7c08380f706fe 0x167c6618465061a)) (q (w 0x78c2b185690b3a 0x14e429d853d037a 0xf9c0dc882505ce 0x30044198889104e) (w 0x2fe41a882f1042 0x384a0f1c1cf1039 0x2b9c06442e78b2e 0xeb65df8b3c86ff))) (q (q (w 0x78a0cdc5970335 0x55a05fc835017e 0x11da0f1c07d01e2 0x73c5c384c50562) (w 0x1f9a0e7c7e717b2 0x2fc4148835156a 0x73e0e78834885f 0xb8c3f3863f04d9)) (q (w 0x1a3c275850f14d2 0x1bc421781cf0b02 0x2fe41a80bf1052 0x322081c6f90205) (w 0x2d2440641cf9272 0xec405742e391e2 0x11ac0dc86c5160e 0x1e7c0888b06815f)))))) (q (q (q (q (q (w 0x33426e80b31a62 0x2941728b7901aa 0x35c0db881d133a 0x1f40718a0915da) (w 0x158c0ad815500de 0x20845dc86d1146e 0x39c5ec407d905e 0x18422840d58fce)) (q (w 0x37c0528a29019a 0x1f64450879e81af 0x10be6178a4c8763 0x27bc2198b071551) (w 0x6dc5b580a116aa 0x11ae50580c888a3 0x183a23bcb791a61 0x16545da459989b2))) (q (q (w 0x54e2b481528b3b 0x38e41080e31049 0x1f0405381b71129 0x330c2d484c3018e) (w 0x11e4417882101c6 0x34c2063c06f0236 0x164c69840e38b1a 0xbfe17f80c88237)) (q (w 0xa744918e190621 0x169a2d2c3ff0806 0x44c2a0460f8a76 0x28c059879e8227) (w 0xefc14382931452 0x1adc0b6816f14c6 0x28e0538187031e 0x5bc0c583790339)))) (q (q (q (w 0x2254068805d15fa 0x44407f879f0166 0x1760538bd10146 0xe1a051c6f50d9d) (w 0x2e0c201829704f2 0xd7406442878722 0xe1e1db80c886bb 0x322100c2010191)) (q (w 0x23e406441f583ea 0xc8619080c8876f 0x322192c3250191 0xc8c064434b8696) (w 0xc9e19380c88647 0x322194c3290191 0x3f4064410f821e 0x3e607c80c881fb))) (q (q (w 0x3221adc35b0191 0x7ec064435f86be 0xd461a880c883f7 0x3221a9c3530191) (w 0xbf406442fb85f6 0xe961d280c885fb 0x3220fec1fd0191 0xc1c1b542038406)) (q (w 0xd9e183836686d7 0x8221b2c30706c9 0xc1c1074209860e 0xefe18383be841f) (w 0x3221ddc3bb0191 0x247c06443b98772 0x19de4f380c88a83 0x322367c70d0191))))) (q (q (q (q (w 0x2a1406446d793f6 0x1c3652180c88de3 0x3223b7caa10191 0x2aac06448899402) (w 0x23b657a80c8912b 0x3220f0c1e10191 0x2da4064420d841a 0x23de59180c891e7)) (q (w 0x3222f9c5f30191 0x2f7406448f997aa 0x1c7638e80c8920b 0x322255c4ab0191) (w 0x299c064490794ee 0x245e62980c89223 0x32232dc65b0191 0x275c064452f8a5e))) (q (q (w 0x204e40980c8923f 0x3223eec7dd0191 0x424064493992b6 0x1dae3b580c88213) (w 0x322468c8d10191 0x357c064493f9aaa 0x250e55680c89283 0x3224a4cbf50191)) (q (w 0x32fc0644937926e 0x256e6cb80c892a3 0x30d218dc31b0191 0xc1c3124979860e) (w 0x45608a80c88c4b 0x3224becb7d0191 0xc1c4bf495992b2 0x6e00d80c892ff)))) (q (q (q (w 0x179a4c3c30714c9 0x85406445e7860e 0x6161838184842b 0x3224e5cbf10191) (w 0x253406449939326 0x275e5e080c8929b 0x3224efcc090191 0x20c06449e39a0a)) (q (w 0x1ee03d80c88107 0x3222e2c5c50191 0xc1c1b14105820a 0x193e32780c886c7) (w 0x322061c3070185 0xc6406445558aaa 0x32608980c88633 0x22da02ec30700b9))) (q (q (w 0x2bb40ab4113898a 0x51409f87ba860f 0x22d41aa87d6898b 0x17f445b87d7904e) (w 0x279e01f85f90c02 0x71c20b83e30831 0x22fa20cc2e90df2 0xf042b1848311e2)) (q (w 0x2f845708545117a 0x151637c81d911fa 0x1d3428d87990ae5 0x300c269838f171e) (w 0x158c253855702f6 0x1a6c56188f1054a 0x144448c88bd04ee 0x243419888bf023a)))))))) (q (q (q (q (q (q (q (w 0x166c1e083e715f2 0xbc437c88831172 0x15143f6841906b6 0x300a0bdc9e710b2) (w 0x1a6c56188f10c6a 0x22fc2c48d2a8a23 0xcc408e8c0f0a22 0xbc444188b9121a)) (q (w 0x31b407789b90056 0x22f453182990712 0x216420c835b062e 0x10542a287ed13ce) (w 0x209c17486f902f6 0x1be42c48c208a23 0x22dc5fd85368a37 0x342c1e6861716ba))) (q (q (w 0x144428d88bf1312 0xac0778a630532 0x26e463688bd03ca 0x5ec20a8389062e) (w 0xba437c88831172 0x1fb420c835b05e2 0x279c42c88270a8a 0xd9c2e6417b838e)) (q (w 0x5ec11d89e70df2 0x106630088a2862f 0xbc419a87251a39 0x146e0788e288a23) (w 0x79c4e083cd0a21 0x1e1c2f741e783d2 0x192c4ba867f0d0a 0x7a622385910ebe)))) (q (q (q (w 0x144635682fd0d15 0x151636b8a59126d 0xe9617e83a5064d 0x10722b9c4eb0d61) (w 0x6ec2ab441d871a 0x270c204850c8d63 0x226414586f08813 0x4fc0a283e90672)) (q (w 0x8a41a889410636 0xce65a48ac28517 0x1a3c355858b0db5 0x2c046338ab88b17) (w 0x11f43bd46f19502 0x1e1e078814f0e06 0x269a44cc01b1109 0x23f643684d51366))) (q (q (w 0x1d962fe876510e5 0x21b42758a5b0af2 0x250447e8b709283 0x250633e832491fb) (w 0x25d617486ef1685 0xa24d9c601104d 0xa616680b1099a 0x156469d83911475)) (q (w 0x1336242861c8163 0x279e1c986bf052e 0x25524f4cbb711c9 0x26cc45149ed96ae) (w 0x27c617783249367 0x353a4fdc4ef1749 0x44c3a149fd87ba 0x145a089c8270bf6))))) (q (q (q (q (w 0x44a28bc8bf07ce 0xcac377841705b2 0xb6628b88bf07ce 0x252228bc2ff1471) (w 0xcb43744743886a 0x2bac45187430f76 0x26cc08681fd0a5e 0x16bc0f584cc865b)) (q (w 0x2e3a266c25f19a6 0x1aac5a08a531846 0x22dc55b863f19be 0x14be41386ef0bf6) (w 0x44e29783e50225 0xf9643782e91a51 0x294c611858f171d 0xf941f386e10cce))) (q (q (w 0x44c43786ef05d2 0xe9c3a0411390de 0x18c21f2c11310de 0x25d45318647157a) (w 0x44c1f0869107ca 0x2322089c86f0dde 0x1af21f0c3930aa6 0x13b441b43e58cde)) (q (w 0x30413a44ed89de 0x19142cb84c1147e 0x14be03487208983 0x1762318c01b1c61) (w 0x14d2374c6230406 0x4846708ce516da 0x1c8607885358ad6 0x8233cc679172d)))) (q (q (q (w 0x2f923a0c7e90e0a 0x24d23a1ca9900e6 0x16e43f348378ad6 0x80447b45b98b12) (w 0x444495836b0dae 0x2d844ea879f0d06 0xc74230822f0466 0x1b4405f869107e6)) (q (w 0x2f24063879e91ef 0x20ec088815b02aa 0x31e40b81ad01da 0x1b5c149836b1c15) (w 0x2ac2198195092e 0x1f9c11782330f3e 0x15742d484c3018e 0x1654173882708c2))) (q (q (w 0x1a441f9831d0ac6 0x16e441487df035a 0x2ae36880bf103e 0x258a063c8f717bd) (w 0xe4c14383a105de 0x2fc40f882106d6 0x20920cac7df0da2 0x6c3f3429382a6)) (q (w 0x176c3f344979056 0x10be21783fe8b73 0x2f6434a85c10bb9 0x3542988d3091ef) (w 0x30da06ac7e717b2 0x6ec5dd49358dda 0x2f624a4c5530b0e 0x34c42dc882d0a62)))))) (q (q (q (q (q (w 0x38943ef49499292 0x20943e080ed020e 0x252410984df00ce 0x40e081881f0376) (w 0x1da4284812107a1 0x84e4d887b709ca 0x84c2f4838f0d7d 0x209421e89b10a76)) (q (w 0x32d4410882f07f2 0x1a6c1c188f1182a 0x20a440b846d0ad6 0x16e439545e98206) (w 0x11b42f4881f0016 0x305465a8821105e 0x40c414856b0706 0x26c22f4c8170d36))) (q (q (w 0x20bc0d685b9174e 0xe0c60a8cb51042 0x16e640b869b0ad6 0x1cae40687870621) (w 0x126468088f71059 0x16e440f83570e56 0x207433984e5023e 0x17a467289bb0a1a)) (q (w 0x15ac31982db0706 0x20844178cb50d36 0x40c41488170a02 0x207c0d6829286af) (w 0x40c4148357017e 0xc9c10189368527 0x8b417d883b0dae 0x1e7c18e81951056)))) (q (q (q (w 0xfcc23080ab018e 0x16b440e80230d22 0x208408b811f0242 0x13c1fb40ab829a) (w 0x2ac286877302b2 0x169c23e853b08ca 0x205c410882f05b6 0x2fc40f81ad106a)) (q (w 0xa4c081882906ae 0x65603a8824809f 0x2dac2d584c30981 0x255c34084fd109e) (w 0x158c40f81ad16b6 0x9bc00a84610d22 0xd5c05f8835126e 0x80e0818829009e))) (q (q (w 0x1a0434c8a170d7d 0x80c193838912ae 0x158c40b893704de 0xbec1ab8835009e) (w 0x80610083268407 0xbec101826f870e 0x2ffc06384968407 0x4c40284390406)) (q (w 0x1dcc2b1814d1042 0x5640ca815501da 0x13c41a881f035a 0x40c4148357017e) (w 0x20243ab884a818f 0xa7438183f70576 0xe4c1438bc901de 0x20bc40e80c70fee))))) (q (q (q (q (w 0x13c14988171042 0x5640ca877302aa 0xd5c05f881f035a 0x28ea063c1031052) (w 0x285414380ef16ba 0x80e494893b05e2 0x1c4421e88c7010d 0x6b468c80f512aa)) (q (w 0x1c3c186808681eb 0x301c29e8cc308ca 0xbe440280f516ca 0x24a444b82030026) (w 0x5640ca80c71276 0x208441781550ee6 0x2fc40f81ad102e 0x13c2b2829306ae))) (q (q (w 0x2092043c1031052 0x119429e85ab0992 0x13c2b280870156 0x2fc40f81ad0526) (w 0x20844178357106a 0x13e0818829102e 0x25bc08681b502c1 0x1e6a043c04f0fbe)) (q (w 0x2ac40438adb0212 0xbec44483e911f2 0x1f7c40e896f021a 0x2efc2074087809e) (w 0x6fc1db84f105fa 0x2fc2b588f10782 0x20a440b881f039e 0x2ae02787df0206)))) (q (q (q (w 0x11da063c4cf0cc9 0x247c2a280a50aba 0x209207ac937037a 0x40c41480ab018e) (w 0x66c1eb8d308213 0xaf410889c3022e 0x3d41fa86470172 0x4243e081bd123e)) (q (w 0x205c6358835021a 0x2ac02787df036a 0x4260818829010e 0x16844be84e31a81) (w 0x65623c80230866 0x6543cf8b3f1529 0x330c23280f7104a 0x208441784790aba))) (q (q (w 0x3de2b285690ac6 0x65648f80a116f1 0x11943a7841d0921 0x1f040d788c70326) (w 0x3040d28b3f032a 0xa641fa80f71a62 0x158c0de8821105e 0x1072060c5650ad2)) (q (w 0x34641ff84010586 0x6bc463877908ca 0x24dc07a82770f82 0x4242b485650182) (w 0x2ac6358835036a 0x2084417810d010e 0x1f7c0818829102e 0x48c1444087809e))))))) (q (q (q (q (q (q (w 0xac26387490ef2 0x31b426d83c31a32 0x2f2414e88c70416 0x2ae1c981af07fe) (w 0x54c5ec85c31701 0x2cdc425853b104a 0xffc14e80ab0576 0x6bc46382871792)) (q (w 0x40c4148821105e 0x1b4405f881f0726 0x172055c817010e 0x28a202ec55d09ba) (w 0x66c4ee8d3915fa 0x2ec26b8577167e 0x1f0402e8d3105ce 0x1f7c0da80870156))) (q (q (w 0x16a2055c1bd009e 0x14ec5d38bc904c6 0x26845a681af018e 0x30634d83830726) (w 0x2ba07ac5f91361 0x2f6427e8a71086a 0x3d424c8cbd09c6 0x133c68985390a76)) (q (w 0x314060881f104a 0x41c0438821105e 0x305465a804f0fbe 0x28dc41a869b0706) (w 0x205c08188290a02 0x2c1c08b86ea8183 0x10ec698850d0d8a 0x1f7c0da81070932)))) (q (q (q (w 0x2612062c825009e 0x23a462386bf06e6 0x3d4272853b0a4e 0x2084417805d018a) (w 0x13c3ef81b5010e 0x1a6c1c18c15196a 0x40c41488f10782 0x20d440f8825102e)) (q (w 0x40c4148501146e 0x2092060c0c10f82 0x14ec1c1882f01ea 0x21c34d83931342) (w 0x40c4148cb5182a 0x2f62062c821102e 0x314680882d17f6 0xa5c29c8617130e))) (q (q (w 0x3041fc83931342 0x2ac41a8a370d36 0x205c02a8501036a 0x41c04381031052) (w 0x209a027c04f0fbe 0xe6a043c04f0c7a 0xaec24682cd15da 0x1c1c3a88749035a)) (q (w 0x100c410882f053a 0x6b414387f70726 0x2ae05f881f1052 0x20742ca81490a25) (w 0x30640f868f0786 0x1fdc06080ab1049 0x2fc40f80870fbe 0x13ac0818829106a))))) (q (q (q (q (w 0x27b2043c04f104e 0x14f429d827d16b2 0xa5c0d68d810806 0x2ae34d83931342) (w 0x19406f80a50eb9 0x35f407681a5031e 0x158c03e81b90a32 0x20745e586970292)) (q (w 0x20bc1e08b490552 0x14f429c88251042 0x19614c8a630a76 0x1d3c03285fd0e25) (w 0x2d5c29e8465104a 0x20bc29d88210d36 0x27bc02485c8817f 0x3c4077882b07ee))) (q (q (w 0x197c30d881d01da 0x14ec23280bf1312 0x342c35f85390a7a 0x207c027882709d6) (w 0x2d5c41788210156 0x21c08188290d36 0xc242fe8034817f 0x1b5403e85230c6e)) (q (w 0x2084417806511e2 0x1a6c5ab8825104e 0x17f430e4035872e 0x25543d2803519ce) (w 0x13ac410882f0e8e 0x2d5c412804f104e 0xe5c08188290d36 0x1962b3860e806b)))) (q (q (q (w 0x2fc0328b0d0069 0x21c055881f104a 0x20bc41081031052 0x5c44bf818a806b) (w 0x1f9c06a8bfb0a96 0x1864415804f104e 0x21c29e8ce70c2e 0x1f60818829034e)) (q (w 0x1c1c5db8a1b1305 0x27e43d287ab1702 0x69205fc6b90c3a 0x2cc1e0849901c6) (w 0xec447882e3028e 0x20bc29c853b0b3e 0x209c08188291042 0x339c1c481a7009e))) (q (q (w 0x1f42fe805d017e 0x21c4128389072e 0x1f040d3882f1042 0x40c41480350356) (w 0x2fe2c6811a80fb 0x30602780d5104d 0x1e5c062c367121d 0xbb405f80c102e2)) (q (w 0x167c47883c100ba 0x6ac3e0807d0d7e 0x13c4138035034e 0x2ac40f814d0d36) (w 0x20840818829010e 0x2ea40624035905e 0x35203ec1b90f2e 0x17405f807d02e2)))))) (q (q (q (q (q (w 0x2efc0a6804f104e 0x266c3e081b906da 0x1760818829104a 0x148c39b8b3b03e5) (w 0x3c402e856d1772 0x1afc18885390a7a 0xe3c42582f319a6 0x2ac40f803504be)) (q (w 0x40c4148821105e 0xd6043869b009e 0x41c27c854b01a9 0x209c27580350fbe) (w 0x15745e64035809e 0x3042a5871c80bb 0xd601a804f104e 0x1d6436686250631))) (q (q (w 0x327c2e085490d4e 0x1f9c060861f0d26 0x209c01a883317b2 0xe2c24a4035809e) (w 0x284087818e809f 0x21e13c89b880fb 0x2fe4e080531219 0x38ba060c66f18c1)) (q (w 0xd8401a40c58b0e 0x38e05f8a3a81ab 0x243439e83c717a5 0xbc400480d912e2) (w 0xf3c6d289c081b3 0x2e4c384829481eb 0x40e088845081ef 0x42600d828b1bc9)))) (q (q (q (w 0x127c31a85710949 0x42608483ec8237 0xf04007828d053e 0x1afa0c5c3df0fca) (w 0x254401a41cf9432 0x62c1f987fa8407 0x97e1e4829e8317 0x98e1e7898916dd)) (q (w 0x6d425e88ff128d 0xb840e1841684fb 0xa3622989b28517 0xa4e14685fd1169) (w 0x2c7c5c542a99146 0x1de4232842f083a 0x1a6c0d788c700ca 0x96e12d80348587))) (q (q (w 0xc8a170c4f10651 0x7f401a42e38d0e 0x3e417f832483fb 0x247c5fb893685cf) (w 0x6fc1ae42ed9bee 0xc26341832285f3 0x244217cc4f105f1 0x23401a430d85de)) (q (w 0x97617d825c811b 0xd20e7c1cf18d9 0x265c01a425784ae 0x2adc2568666863b) (w 0x1bbc5bf863f1242 0x1d7c33f83d886af 0x308c64c435d8b22 0x1aac55b8a531682))))) (q (q (q (q (w 0x18fc34683e70dba 0xcbc22543618dde 0xbc46ac87ff1476 0x24844604373878e) (w 0x24dc1c983fd06e6 0xb7c16a8d4906da 0x8ec2ed88c5057e 0x23241b088711166)) (q (w 0xdcc3da43b1813a 0x2cd21b9c3930ffe 0x14341dbc2110872 0xf6609083d799c2) (w 0x95412c820f06bd 0x333c227806b002a 0xdec096881a802b 0xd7c48382e308d2))) (q (q (w 0xdb411583731116 0x231400a8cb3166a 0x1a1c11d85db110e 0xf643f7868d0bba) (w 0x2484460863f0762 0xd84438809d1192 0xe4c4b940159166 0x1224243897d17b6)) (q (w 0x1a1400a8629070a 0xec41ec87ef0bba 0x165c459809d1192 0x1a3431f8595160a) (w 0x562b1836110e2 0x9dc1e383c31a39 0x8444f589c1066a 0x31b40f282530056)))) (q (q (q (w 0xbc41c98c7d06ca 0x2e1c2aa89ea80d7 0x1a3400a8a3f151e 0x18f43f7806b0c7e) (w 0x23ec4648a3f1a92 0x1a3431f8887118a 0x216c00a836110e2 0x10e41088cec80d7)) (q (w 0x83e09085eb0bda 0xf0456e83b7066d 0x18fc090820f0cf2 0xe4c40942e38d1a) (w 0x94a1b9c6870712 0x27021bdc35f03ea 0xdec69c431f863e 0xdec112810486f7))) (q (q (w 0xff418f82bf06be 0x17041e088c106e6 0x176c44388c50cf2 0xb8c3f7823b0c7e) (w 0xd8443880151192 0xd7c0fa830c820b 0x109a186c9c10662 0x7d44eb891701f2)) (q (w 0x1ffa18fc68306be 0x34bc460831f0726 0x9d418683c116c2 0x17b460c8211147e) (w 0x1fbc08285eb0c72 0x22cc04e88c905c6 0x18fc462801500d6 0xd84438885b0d1a))))))))) (q (q (q (q (q (q (q (q (w 0x5456f8a8e802b 0x542e08ddc802b 0x1ae49c8326802b 0x12cc082c4a71309) (w 0xc7e3378a0d061b 0x2fc198c02b0c55 0x1b5a1bdc90d06e7 0xd4417d83450442)) (q (w 0xab426e80d0870b 0x29c2ae80c90172 0xf540cd8c130193 0xfcc34882fb069a) (w 0x2ca4328870a81a3 0x65438543b1837a 0x4fc49f87e9037a 0x1c343df80d1028a))) (q (q (w 0x1f9a068c1a7035e 0x51409f87e90682 0x1dac031834c876f 0xbec2c483f3076e) (w 0x3443f78691034e 0xbec11b40638e1a 0x3441a8892a81a3 0x32464c40d185f6)) (q (w 0xfcc4cc83d50336 0x69c17d80d10fa2 0x32603181ad0352 0xbec19d84ab1289) (w 0xec2068cd711186 0x8020cdc10f123e 0x3440cd89370dae 0x1f446b8810f05f6)))) (q (q (q (w 0x842a9852081a3 0x1ac45f680188337 0x66c2c486ed126a 0x3443488145027e) (w 0x18c0d481ad0192 0x326308806387e6 0xc6c00d81ad1bb9 0x379403180c907e6)) (q (w 0x18c00d83f30636 0xd4c26888f88193 0x18e03182fb0192 0x4d408681a702c1) (w 0xe143f340c986a6 0x2d6c0a28bea81a3 0x118427e894107de 0xbec2a9883b11f2))) (q (q (w 0xfbc068419b8cf6 0x20ec47c83230936 0x1f42068c19b05f6 0x1fba0cdc7bf035a) (w 0x332100c1a9035e 0xd0405c82ad041a 0x2841f4834511f2 0x35c408788950696)) (q (w 0x1e6a066c2fb0b8a 0x35c4087889503c2 0x25420f0c69505f6 0x390c7188d730dae) (w 0x6b4066869503c2 0x344100819b0212 0x29b2066c0c9034e 0x422068c0b90142))))) (q (q (q (q (w 0x1bcc3ee40c98192 0x5b407e81888213 0x62641d818883c3 0x7560a281d50039) (w 0x29c0ea8425150d 0x6240b8883b031e 0x63a03ec1e100fa 0x1f41f480a51076)) (q (w 0x10a419e868a80fb 0x394c1be819d003e 0x15f40be80a7003a 0x2e453680d10b0e) (w 0xe1c36b83e90346 0x1f2068c4df05f6 0x33408480d10aa6 0x1f32031c063034e))) (q (q (w 0x3341a880350c02 0x18e03180c90352 0x6b403186311bb9 0x18e06683510192) (w 0x1e8a03ec05510b1 0x3363d080c98bfa 0x2e62068c51d0c1d 0x332032cb5700ca)) (q (w 0x1ecc212842b125a 0x5c62c084828213 0x13120bbc6af02ed 0xd4c12e417d8292) (w 0x63e100819a8313 0xb1a0cdc60d0bcd 0x44438541a38dda 0x786233853083ab)))) (q (q (q (w 0x312100c1c50c99 0x190c11840c5838a 0x836347859c838b 0x26c2118c6071b69) (w 0x181c5c042378c12 0xab61f186ea84bb 0x3602163c39308fd 0x70c16b431b8d36)) (q (w 0x46e220811a85af 0xd2191c40d0a6d 0xb7c01a42dd85ba 0x7d60fa803485bf) (w 0xd2168c2d10069 0xd5401a42e985d2 0xcf61ad80348677 0xd2175c2eb0069))) (q (q (w 0xb5401a4247848e 0x936126803485ab 0xd204ac0950069 0x24401a40938126) (w 0x22e04580348123 0xd20fdc1fb0069 0xd4401a434186b2 0x88611080348697)) (q (w 0xd2111c2230069 0x8ac01a4225844a 0x8a611480348457 0xd20fcc1f90069) (w 0x93c01a41ff83fe 0x9261248034849f 0xd2125c24b0069 0x89c01a425184a2)))))) (q (q (q (q (q (w 0xd361af8034844f 0xd2129c2530069 0x95401a425984b2 0x8d611d8234806b) (w 0xda2104c23b0411 0x8ec04c42558476 0xd4611d836a8133 0xffa11dc23b06cd)) (q (w 0x17521a9c401165e 0x28d44a7435583fa 0x8a467387bd0a72 0x2dfc34985f10f72) (w 0x185c0f285f9100e 0x109c15c85d50f46 0x42423784750852 0xd66215842506aa))) (q (q (w 0xd641adc6010f45 0x1754147820886b3 0x8a42f842098ba2 0xd7e348803c851f) (w 0x13da1b3c41318f9 0x10a40f28425168a 0x257a1b4c1090726 0x1b04084436b81aa)) (q (w 0xdf41c48c8086fb 0xba408384fd0a72 0x10a41b387a701aa 0x17440f281f90c2e) (w 0x42421584250baa 0xac411a4367819a 0xac61ad8366846b 0x1094086842909f5)))) (q (q (q (w 0x1a5414742b18562 0x18fc21385ea851f 0x1e821b3c7b90856 0x298a064c0c906b2) (w 0xf7c1a1840f0442 0x13da1acc33b0292 0x74c570899109da 0xdf637c84250aa6)) (q (w 0x1e8a1c2c3931459 0x1fa42dd84df140a 0x109427f80ed0562 0x397c15b89e0870f) (w 0xc6c2398b5f0462 0x6ec1c386ed0f72 0x1ad4242867305e6 0xb1c18883150502))) (q (q (w 0x154c27f80ed070a 0x106c1be87a70726 0xac43f484250f3a 0xdf606487bb0212) (w 0xf7c174833b082d 0x31b418a87bd03d6 0xf7c66487bc870b 0x1eec15887e90782)) (q (w 0x2d9473143878192 0x1fc3a043b18352 0x10545cf82e90042 0xe1c0dc8a2d0712) (w 0x8608482b10fd2 0xe2420a835b05d1 0x285203fc3870372 0x48466485f50cae))))) (q (q (q (q (w 0x105c19d87bd076f 0x175c3d08a2b05d2 0x19b434f86170502 0x34fc35f86c103ca) (w 0x8407880ef00fe 0x1e7420d81b9070e 0xac43f4842b084a 0x208c06487bb0212)) (q (w 0x3bc1db402186fa 0x1af41c287bd0cda 0x2cf420b83890676 0x7c417485cb0b5e) (w 0xe1c0dc81ef03d6 0x1e7415887e90dde 0x3243dd81090836 0x13dc31084ec80ff))) (q (q (w 0x79403f87a10bae 0x2b8c29c842b084a 0x2cf2010c6ef0042 0x26e43de407f85d2) (w 0x2cf420b83890676 0xd6c0dc86ef05d2 0x210a010c3870042 0x1c043a2811f1212)) (q (w 0x3c429a83d10ec2 0x15ac4788c150d36 0xe1632f80b683d7 0x334c1ad81eb129e) (w 0x1ee42b588f1182a 0xdf441187a70042 0xac43f480c90f76 0x7ae20d879d0212)))) (q (q (q (w 0x103c1c485cb1a15 0x7c429a87bd0676 0x109417485d50f42 0x6e447883c10856) (w 0x1eec01087b90ad6 0xdf441181090192 0xd6c0f282b10fd2 0x3da010c7a703d6)) (q (w 0x133440441eb80e6 0x3bc38487031712 0x1cc5c987ad111a 0xd9a0f8c3930e86) (w 0x1e842fb88070d1a 0x2ac3dc83690baa 0x4243ce841b0042 0xdf4411842b084a))) (q (q (w 0x2a2010c2b10fd2 0xa9418f40a9963e 0x426199833705ee 0xe0c15a84a30425) (w 0x181460a8cb519ca 0xc7e34d856b18d6 0xf2425986150211 0xd6c1aa41098d36)) (q (w 0x10942158021019a 0x10f40f18c0e819b 0x9c189436780ae 0xd2189c0f102ae) (w 0x24721b4c2eb0452 0x2b621becad71742 0xd21c3c2270466 0x371c1dbc2df03f2))))))) (q (q (q (q (q (q (w 0x1804034806107a3 0x22bc56b891d06fa 0x5241e84061870e 0x32655980c8870f) (w 0x32201bc03704a2 0x2fea064c3410126 0xdc6e382518c46 0x12dc22783870292)) (q (w 0x180434a85c10bda 0x22bc56b891d06fa 0xc7619d831c806f 0xdf634b834119b1) (w 0x267a01bc061006d 0x43c13740618d26 0xcf4208426f8d06 0xb7c16a8274870f))) (q (q (w 0xf56114825887a3 0x13ac219811109f9 0x8a419d8a8287b3 0x188421885d887eb) (w 0x13dc3428b328823 0xb82209c54f0862 0x178c50a42e19076 0x106e33881211816)) (q (w 0xf6a20ec09312d1 0xd0c1a483c10d0e 0x1a541148199022e 0xf6e04680cc8333) (w 0x334c188802b03e5 0x1cd43a2838f05e6 0x10a647e887485e7 0x10ae09c812f0199)))) (q (q (q (w 0x10be099812d0199 0x278a0b9c1730ca5 0x7fc50e443383f6 0x10d4528443b8b82) (w 0x390c114831c887b 0xf4218ec8c10bfe 0xd041be82590602 0x110621a876e86fb)) (q (w 0x2322225c2a51475 0x12d4681445198ea 0x119e11480c888a7 0x17cc17f81fd0649) (w 0x36bc12b4469869a 0xe0412c447584b6 0x9d21c0c3430692 0x25ec18083430442))) (q (q (w 0xb7c12d447792ce 0x11fe54d816288fb 0x208c18e81ff04ad 0x8a41a08139025e) (w 0xa7a18ec54d1186 0x8a41a08887188a 0x10cc41144839186 0xbec0c48349025e)) (q (w 0x230c11483410d2a 0xb7412c44918a9a 0x8a41a0831d135e 0x124424188711186) (w 0x140404e88c90a9a 0x33409787c8863b 0xc74241c08d0126 0x230c34a83410452))))) (q (q (q (q (w 0x67218ec9db0a9a 0x19f448c82750566 0x5b40b980eb0202 0x574046882309de) (w 0x10ec06a8a9b020e 0x97c43881bf0c02 0x232418e885b110e 0x230c2e08501013a)) (q (w 0x1092075c8a50a9a 0xd5417389411832 0x170421d834d03fa 0x12cc3198601021a) (w 0x229407582f910e2 0x216c2a688c30d36 0x140404e88c9063a 0x153446140eb951e))) (q (q (w 0x3ac46583610203 0xbc016894e82e7 0xbe3a28830805b 0x1422159c38f0929) (w 0x40218ec50b0942 0x120c12c43618452 0x232c348834106c2 0x2e1c460436181d6)) (q (w 0x22942fc85fd1186 0x332212c0eb1196 0x234049824b05ce 0x4340fd847e8497) (w 0x232412d81e50416 0x5cc4388501013a 0xf040b6827c88ff 0x92c0668a9b1382)))) (q (q (q (w 0x11fc0468093012a 0x494198424b8422 0xd34105818d142a 0x216c21282110496) (w 0x5cc438814d06c2 0x92e280809d1192 0x34e450a811704f9 0x3ac465895b02de)) (q (w 0x4d423b416f8422 0x934123816f10b6 0x2d4a0b7c0eb1196 0x2a6c0b042478d22) (w 0x3b412b81b50126 0x24dc105818d03ca 0x3ac465824710b6 0x274464817310e2))) (q (q (w 0xbac16a816f0a02 0x91e12582df07a2 0x147422f831d0e95 0x3ac443865d09ce) (w 0x1e64280809d1192 0x5cc43888c51a32 0x3464197871f01e6 0x53446281ef0ffe)) (q (w 0x2324105802b0726 0x5cc4388501013a 0x23045c38100849b 0xbc418883fd049a) (w 0xd341a0839310b6 0xbac16a816f048e 0x92c15f82df07a2 0x5cc43880eb1196)))))) (q (q (q (q (q (w 0x276c280809d1192 0x5ce242823082df 0x2f5a123c2291741 0xe0412b424b8116) (w 0xf2c31b8ac2849b 0xcbe2b582b684fb 0x170407383190571 0xc66349861f193e)) (q (w 0x17c13a81f504b5 0x11c4333405f8446 0x114c65543618c8a 0x24c06480cd14ba) (w 0x89447740c9811a 0x188c16f86688703 0xff60fe85d885bf 0x1a3c2c08bab033d))) (q (q (w 0x29c431083fc833f 0x8144e98b66884b 0x74c2ab42058c7e 0x74e0e9853288a7) (w 0x94a22fc223012d 0x64066405f80be 0x150c00cc01f003a 0x30ac5ba85b509a6)) (q (w 0x29bc00c401d83b2 0x71c00fc9b713fe 0x27fc2c3801888e3 0x760ec801d16ea) (w 0x190c11281c50509 0x7e412842858b82 0xba414281d284a3 0xe41158096850b)))) (q (q (q (w 0x7f41aa825b04a6 0x7e42e940398b82 0x24c01040978c5a 0x11fe1818477811a) (w 0x1b3a241c1f50ced 0xc9207cc12f01f2 0x52c4c9449183f6 0x120a0a5c34b044e)) (q (w 0x22ca1dcc34b0772 0x35c69c448382de 0x1b8c32c850e81af 0x1a3c36f86e10d02) (w 0x7cc39b87a8892b 0x126e6418018892f 0xe7a250c19b11bd 0x18c3f144a39246))) (q (q (w 0x195458e44a5835a 0x1ba433f820d1a72 0x8362ca835507fa 0x3321aac51f0859) (w 0xb5402f825b0126 0xb9c083895b074a 0x27f202fc1fd069a 0xe4c14383ff0bee)) (q (w 0xd3419643fd8416 0x10b624b89e6865b 0x125224bc0bb0031 0x269224ac3e70b2a) (w 0x8c416344bd8396 0x10b466944c18566 0x130407882bb0d3e 0xbcc3a982cd118e))))) (q (q (q (q (w 0xa1c36183ff053a 0x3182166c393035a 0x642216c2870b3e 0x10b432441918c32) (w 0x82c01582f10c5e 0x7d423e442d831a 0x2f605e82bc88fb 0x932261c4830fdd)) (q (w 0x8a409e834108ce 0xf52262c5c1040e 0x4bc1f5847707a2 0x24041a08c5515e6) (w 0x621f5c63f0452 0x19fc102875f09b2 0x2ad43768581187a 0x162c1ae8018898f))) (q (q (w 0x2eca1aec63f0dde 0x19fc53944c98d1a 0x962268c68d0702 0xd7226dc2d5044a) (w 0xba4377863f14a6 0x22c0a3806c86bb 0x1c6226ec44d0456 0xac079837b07ba)) (q (w 0xf760f780f381b2 0x138e39f893d0e05 0x84450a81071489 0x13241e8826c89ef) (w 0x1a342c48a3f124e 0x9b63768ab50c7e 0x9d2264c23f129d 0x203c11a44fb8a22)))) (q (q (q (w 0xbc440a4235970e 0x1afc14186ba89fb 0x14261c78b1a8507 0x100a183c3070e91) (w 0x2112162c2c5072a 0x142e1e383c30726 0x126a0f8c2c103e1 0x7c2047c195011e)) (q (w 0x7c60d686c3050e 0x1bb455a889d0031 0xdec10542c18c7e 0x2c942518c1a86f7) (w 0x31da24dc1ad05e2 0xdec0c644a3828e 0x143e2a4801886f7 0x1a3c4ca8903136a))) (q (q (w 0x61c0b680208a23 0x1574053808b0122 0xfb2290c2eb1906 0x29c12545238c7a) (w 0x29e0818019019a 0x1234636838b0935 0x393c4fe449b835a 0xa1c0ef848d0416)) (q (w 0x12840d6891d0fee 0x1b9413f89d48a4f 0x191426b80bb057a 0x285400c83c10422) (w 0x53c1758521121a 0x6f41fe81a7031e 0x23240c680ed01e2 0x128429388c310b6)))))))) (q (q (q (q (q (q (q (w 0x148c0a6868f0a22 0x83621a820c831f 0x29a1fec1fd0069 0x109472840a7836e) (w 0x3942212c1bd0032 0x109425180cd041a 0x63c275868f11da 0x83657285e0831f)) (q (w 0x28541e082110755 0x111c28c8117121a 0xeae275868f0c96 0x1f9410580f30319) (w 0xf046538b6081e7 0x2bb450a442581da 0x19e41c089d48a47 0x62293c63f16c2))) (q (q (w 0x1a1c5b0875f015a 0x1b5c066832704de 0x13ac63188ed037a 0x280a137c83b0d1e) (w 0x104432284e114c6 0x188c0fc82df0cc2 0x9ac37782e91ca2 0x3920fcc68f173a)) (q (w 0x1bbc24a418f831e 0x17f4166418f831e 0x12562fe89fc85bf 0x10960c684250fed) (w 0x121c212876510d9 0x6431486630912 0xeac25080f3037a 0xf4431e835d0bb6)))) (q (q (q (w 0x2b3c2888ad704ee 0x1a3c51f827504a2 0x2a3c0c784d10c7e 0x134451f827504a2) (w 0xeae0c7863f0d1e 0x17042aa822509f5 0x7d41374425970e 0xeac2688a3f04ea)) (q (w 0x63e347818f0c7e 0x392137c11113dd 0x393c0fc83ed059a 0x1444368891d0202) (w 0x63c195848b032e 0x1fdc00a41f98a02 0x19ac58186790782 0x8a45c385ed006e))) (q (q (w 0x1a3c0fc863f06ba 0x560c781970a22 0x13ac36789390a31 0x334087849083f3) (w 0xd2c0a581f90286 0x1a3c0c7801505f6 0x1ab41e88360802b 0x131c0cf86450db6)) (q (w 0x13ac34780150dda 0x63e2858810802b 0x67e2888bf30029 0x22120fcc6010029) (w 0x4c4010810b087a 0x7e43f5851318be 0x8600a84eb0d1e 0x22ac42b818f10d9))))) (q (q (q (q (w 0x84426801503f2 0x152c0ba4021833e 0x2fec15c8b5b0d56 0x203c1b7862317fa) (w 0x22140f48e1b0b82 0x84546801509d6 0x7e44524021802a 0x170410a84fa82eb)) (q (w 0x37c05c8a710032 0x1a3c28c81a5097e 0x65408140df89d6 0x11044424103836e) (w 0x144c62f8131019a 0x65600a84eb0d1e 0x51c28c80d701bd 0x6dc08180cd18c6))) (q (q (w 0x23b4275868f123e 0xc245b040d7837a 0x315c1c483c1151a 0x20ec06b87cd1492) (w 0x654442825510da 0x35e00a81f90042 0x35c5ce85551519 0x8400a868f110a)) (q (w 0x5444c8a8c81af 0x860ba802101ae 0x8400a84c71519 0x8608582b0802b) (w 0x320a00ac5950029 0x81c1f640d78392 0x13ac0868c2c81bf 0x5d61c984508207)))) (q (q (q (w 0x65654681e11109 0x11da0cfc2291669 0x696114837d1566 0x7a65ac82c30151) (w 0x6dc641849701a5 0x7e626b801881a7 0x34e1758c8301a6 0x183430484b30915)) (q (w 0x95604b8b9a842b 0x381a158c5610c3e 0x135c05d827f0b26 0x383a05dc1b70292) (w 0x1c941e4823d017e 0x205468a8230847b 0x34e0db80d28613 0x38940ad87c500de))) (q (q (w 0x187c2e0825486bb 0xd8634186cc84ab 0x118417580bb014d 0x9d41808346814f) (w 0x164c02040bb87d2 0x1bcc0c1801e8083 0x3320c1c7230de2 0x1ac400c43478116)) (q (w 0x68e0dd81a30dda 0x6204cca930131 0x1bcc2cc87590b62 0x6e448c8a5686df) (w 0xf8c0d040a38146 0x6e40a0816d1142 0xdf621d80cc8343 0xeae275869318c6)))))) (q (q (q (q (q (w 0xc8c20a8a2f1231 0xb5a1f1c1b90b9a 0x6e43ec80a10122 0x228415681868143) (w 0x5b60dc80ff02da 0x318a0c3c1b906b1 0x15fc2b942ad8d26 0xb743e542d78af2)) (q (w 0xcec0c383df0292 0x114619d89cc86b3 0x2ea244c6f9003d 0x61c0a482dd05a2) (w 0x33205dc33b0d2e 0x152c00c416d82da 0x352c01d41878aba 0xe3c1cb87488077))) (q (q (w 0x29e4de80a68923 0xdba238c6f908e1 0x11da1b7c55105ae 0x246c424849781f6) (w 0x42c21e44bf826e 0x10f60ec84888217 0x24ca0d2c3410349 0x125c0b044898d26)) (q (w 0x1bbc1b5416582ca 0x131e284802e86d7 0x62268c9d5198d 0xb5e2bf82d70a9e) (w 0x11be237813b17cd 0x96a0cbc2d7032d 0x1f6a11cc2530472 0x210466142d78736)))) (q (q (q (w 0xbc46d944e18b3e 0x8a42f644fb8242 0x1f0c5ae450b8b82 0x8a46b5828e8a23) (w 0xf8a147c6950676 0x103a1f1c2e90876 0x1c2289c1b914c6 0x39bc0e940718356)) (q (w 0x8a412945198df2 0x19fc5a345318676 0x14be2f689010a5e 0x14ce11483f3166a) (w 0x68e2a981bd0345 0x1b143578291077d 0x1af2148c8bb160e 0xefe34d89a10f1e))) (q (q (w 0x374229ac2291b8d 0x9d229bc9a90972 0xba41b5454385ba 0x151623b815c86d7) (w 0x153e21a8b4f1079 0x153c10480af14e1 0xa644ea454f8b82 0x126432589550dca)) (q (w 0xd040cc45578d1a 0xd2423f824c8abb 0x11fe1a086950452 0x2cc010c0fb0041) (w 0x6d4230854481f7 0x15160838341026a 0x141a036c23300d9 0x8ce21c85371746))))) (q (q (q (q (w 0xd8a2b0c55f0d6d 0xbac04a81d701f6 0x125c70640fb8382 0x75e1a081c11b0e) (w 0x13e21b1c12f08ed 0x81461e449789da 0x15b62c2820589a6 0x13d6066822709e9)) (q (w 0x14ec284457388c2 0xc4c1448c9a8aef 0xb6c178812119ca 0x51406645798ad6) (w 0x167c16d8c9a8afb 0x1e2c4e1457f8a7a 0x1f1a2c0c56b106e 0x1616037808101a6))) (q (q (w 0x19821a3c091068d 0xb9431180a50892 0xc6c44640a584d6 0x19144e9897a85cb) (w 0x27ec0664449926a 0x162e390816a8b0f 0x1c3a48a3b0a45 0x2c2c07145238656)) (q (w 0xf244e48215137e 0x1cb22c8c1ad18f2 0x159c486816915da 0x1a8c15a83cd06ee) (w 0x26e4015832b000e 0x5a6178831101de 0x77433a8ac709d1 0x142a0eec1f30e66)))) (q (q (q (w 0x246414543778d2a 0xa2e4e883a30766 0x131a1d1c1691089 0x2afc2cf81ad1086) (w 0x303c1b387670b9e 0xcd407880ef0542 0xbc40b581211992 0x26e04d88da8767)) (q (w 0x31843a4802f067d 0x2ef219fc2f10a12 0x46411e44c78d26 0xe5c291411998b6) (w 0x217a11ecc6d05a6 0xacc18345958176 0x16661108344860f 0x150a2cec05511cd))) (q (q (w 0xd14207830105a2 0x2172168c33b07be 0x21d2180c85f17f6 0xc422a1c7d51c4a) (w 0xab406643e587ca 0x6cc265845a8b43 0x132e39784818902 0x133424287930f55)) (q (w 0x7e440144cd8b5e 0x2e7c4e389190a92 0x15ea0e1c6f50386 0xa2c55d8405044a) (w 0xba437a84af0386 0xa2e04087048387 0x21440d689bd06b9 0x70e14587c50386))))))) (q (q (q (w 0x22fa1aec2eb04a5 0x5443341138226 0x2b4713440590b2 0x26f41de8bcf0032) (w 0xda2056c26b0292 0xa2c0ad87db00de 0x237400a88b68517 0x2fc14d80b0895f)) (q (w 0xf244e489bf15f2 0x124095457b85e2 0x33407880ef161e 0x29c23085430faa) (w 0x157c137857b10be 0x230c2588875035a 0x22dc4478e510bfa 0x394448e88b706de))) (q (q (w 0x70e0e1885a8a87 0x39c2e083810561 0x150c34983b50cd6 0x23042af82548563) (w 0x2be405881ad0532 0xf244e4857b05a6 0x2c600381c305e2 0x70e62d814f0af5)) (w 0x17042af838104a9 0xac405881c3159e 0x1c2a186930bfa 0x163))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,4685909894469454929945),(6,1108009218089869462),(7,548888),(8,8302025738899525206166),(9,2435204416456364179460),(10,2089175),(11,1040457422702567571),(12,14631420108),(13,127008962437172),(14,140752589430937),(15,140752589611168),(16,10268876934),(20,27771541841931476980144017406425353823809196572677),(22,37936842579973),(23,38085074315869460088864812),(24,12953509960),(25,32946918298147842523758608),(26,792724804889280552),(27,138550747381884),(28,571997515942213160755727335464),(29,66498447197159077107204240),(30,17047003262),(31,123708011634760),(32,125909048418501),(33,887309742644600965),(35,7231862348606625349765),(39,35738087759892),(42,2072663),(45,218259904036963),(46,923341288442593425),(47,125904349462568),(48,127008492937366),(49,100609676443681),(50,1416267481563032150045984118791972550156320800),(51,1794196),(53,7342650915933889019956),(54,69822771817639228734505095),(56,436862909226819591),(57,391835709717291015),(61,1135024766794563636),(62,139102583701558),(63,140200686092328),(65,138546787024920),(67,270246217769164845),(69,79723788034088),(70,84121834545192),(71,631415312986687511497087688756),(72,79723788017704),(73,84121834528808),(74,84122371432488),(75,1139536614974136360),(76,74357461319954437875204137),(77,126458199507046),(78,139103255052384),(80,990898030625464360),(81,16980345025),(82,77380624437279531621154961),(83,1139528915506831400),(84,314473646126955815360006520848),(85,314474552821496176064613228569),(86,626468994434787476055535173780),(87,986394431199510660),(88,23112492616430215888971864666186146944629602582553),(90,139103523487844),(91,32038895686787773938122796),(93,118210453495848),(94,8781505959783715618951),(95,34088551882759),(96,563017579560869933),(97,8523359615945275932725),(98,1153045214430617745),(99,436900845800923153),(100,8486470648441861120040),(102,9798992004),(103,311992928795593608199726792726),(104,563003285842657312),(105,119856499327016),(106,106115288473640),(107,923334690903040136),(108,2150187977402165231815292388286483),(110,8522967772538641825847),(111,8338896695852117581848),(112,12885745728),(113,17614339903451804111510816558892253223),(114,15436611648),(115,127008962699471),(116,391835709247488007),(117,1008890437694128215),(121,31904555134614786122544183983099674648),(122,572024226576769071),(123,21103644531931258745191346493158735878),(124,9076626847212118368308),(125,557131052833066601951359574056),(126,10000425012),(128,15436873824),(129,118211258556468),(130,4095636603756207259692),(132,38388006918205595376345110),(133,125908511039621),(134,10268876852),(135,10000310324),(137,117656200593472),(138,125906430500916),(140,2576128482901764992557662467203076),(141,572025879065714767),(145,14647106643980540108804),(147,1126004373065261239),(149,25994340335139282386731012),(165,968374534258720808),(168,65965089389670053909351535265074847765),(169,436896997912944672),(178,6789122479188200562728),(180,38386973711363192876605465),(181,30830818381368988665061396),(182,8117436669633389183108),(183,123155570753623),(184,1148541615004549206),(185,4021840619162602684460),(186,67707778687474452799135797),(187,120960977658043),(189,1013427576855248936),(190,100615448461398),(191,2150158270771006118239077379776518),(192,15101206595),(193,16980386007),(194,5111711973284187454607561032073269),(195,1810638),(196,1040432129505288244),(197,860288144343277592),(198,562985691240636436),(199,37782842865465004040462361),(200,4612140932572455116853),(201,562985691509088288),(202,14631411753),(203,8449622215536330334361),(204,69822255308792517060386856),(205,105561505751093),(207,1148544911861538856),(208,999920077985292435),(209,17114603742),(210,8523364136589279535144),(222,2089179),(225,172881056735834277104712083414569294438421),(226,1040435979339817095),(230,15101001881),(231,7748195527985669267509),(232,1153045214564941969),(233,9445746381771072995502),(234,14631420037),(235,1013410531740393512),(238,1360484308933389308519641613150380963592814596),(239,15436529718),(240,127008962724045),(241,328791911534084101),(243,2576128482901396048662391750434841),(244,1416267481563032150041148046574120163411820576),(245,21103644583925043069408127609045458962),(246,1012666085185398941849200246788),(248,20771337609743961784390299934842495001),(249,10773348923201055662084),(250,95118829191208),(251,15101100185),(252,119860794851473),(253,90718635196456),(254,125905154768936),(255,125905155432488),(256,123709823770769),(257,1031427681042202664),(258,9445881510652964225231),(259,1040455773166428295),(260,8449626707035758698537),(261,562985691240636452),(262,8113265932381745753840366622400530),(263,74357719596934544566444057),(265,95042822815491960840291923270454037870851494013943833),(266,69826169716801),(267,807160482324201356930176049158),(270,10847144907794660253702),(271,74357719596914759800504470),(272,100617059360808),(273,96218475716648),(274,127005338427432),(275,100616522227752),(276,127005875298344),(277,127004801294376),(280,4021840609816753848364),(281,5152286701149998012228166157582423),(282,9408879935012694573097),(283,33551455035463848864268334),(284,69520023849412203543560232),(285,833265996822650921),(286,1393940871580876130030904057024434259196280836),(288,17047535742),(289,2535541388632694783153534759567392),(290,18438074320190232779202568),(291,1040457421293019176),(292,101716034101288),(293,6493974569610130808872),(294,74355727132368820700774440),(295,101716033871912),(296,127008962355240),(297,828759099600830504),(298,9335092958719802458152),(299,828753601908244520),(300,828759099600601128),(301,828759099466383400),(302,32946918338680239438708780),(303,38388006918186353922859061),(304,1139548709937668268),(305,122106193817080500637327413),(306,1108003719121936531),(308,1806001728584532012),(310,140203236532264),(311,125908847091845),(312,15101255888),(313,563009333156831302),(314,12483674284),(318,572025879065534511),(319,936843840987472014),(321,68727664771117),(322,77379775882546343673577512),(323,562985691106353184),(324,53332421566486),(325,345765269962138808210502305887939830423572),(326,1139536614907363414),(327,8523287580895656468520),(328,76170517976484247296442421),(329,1139534415144861769),(330,122106193731489567057715232),(331,563017030878896181),(335,38388006918186353922916405),(337,572013781216280623),(340,139103322161238),(341,1405117106305249999676573964665131479547158553),(342,1040453574143393927),(343,1153061707440578720),(345,68723436593172),(346,69825297080375),(347,463922444504342535),(348,1062975421309206734),(349,38085074311363111413989420),(352,1148544913942257870),(353,314474552821496182661750202385),(354,562985690569449504),(355,563009331411722260),(358,20937876497286396509990052579611312153),(359,2576175536713659902444099661742140),(360,74356059196289492532330536),(362,11879702568),(363,76772102775315870530084886),(364,529896674274061642701094961207),(365,51682885181459),(366,106114751766568),(367,20937876497285488930181626069671804953),(368,106115221454900),(369,9408879931157423513625),(370,172884213733369724469429574436891945762822),(371,828752501658509364),(372,12953460776),(373,11879456808),(374,9408776314285026508852),(377,973058653721331985961728704552),(380,12953264180),(381,12282388532),(382,12550823988),(383,12013690932),(384,8707682948089889194038),(386,9076816011044274528403),(387,170158797070188605132299327490936994332676),(388,2535571094356827459098052686889001),(390,2576168107864461350941290377101356),(393,238718269719232517),(395,8301998709602628845621),(396,1139537714687434804),(397,572025876515356719),(398,47834259382294),(399,2576175536713881281385732613005337),(400,846777896962129972),(401,9298199470020815724729),(402,828760198978109492),(403,846774597487591476),(404,846777896022474804),(406,8449572640197643239464),(407,4685936918815997894663),(408,166646381895917574),(412,21104030006664844438919634463823945772),(413,106115288719400),(414,106115287646248),(415,171523084265750343799997953649853990117380),(416,101717107744808),(417,855785096552431766),(419,80274080735272),(421,101717106917416),(422,101715093651496),(423,125909182554260),(424,864792843481686057),(425,262463238002880242657853120534),(426,53882311630898),(427,1148544913942167745),(428,1040449724376080424),(429,80273342496809),(430,828753601908318248),(431,135801968304254),(432,1139540462862303411),(433,6752197464743005823016),(434,864792845495762997),(435,118430394334162628607013271436267014504466),(436,8523220010955307024424),(437,140200685805608),(439,139103590686935),(440,33539064520742),(441,18740379584585983085174805),(442,441397847553171511),(443,1071983720276615208),(444,12819341489),(445,4611978786491718869016),(446,1040457417802956840),(447,846777896961876020),(448,1108012517094187048),(449,563017030140936269),(450,21104029996748629407316374589932945428),(451,77378373754336014173110312),(460,490925348289355796),(461,328798508603850769),(462,37480611392548597437677612),(463,144296838723706290810476723457673614516228),(464,2028404386586195586886435954958342),(465,21104029996758602934634219489259233305),(466,102815344263220),(467,140203236270263),(468,16980091054),(469,8523427208428700975144),(470,140200686092474),(471,139101174472756),(472,1000293939749523462320833110033),(473,1405117106305229717264854176301542919436042265),(474,2072769),(475,1031419433564831784),(476,1139511322648936488),(477,16980090932),(479,314474552821491685659997913148),(488,12483698728),(490,8523224525002375233576),(491,77077543819580861120192534),(492,120960709140613),(493,689131016531509288),(494,17614340000013242795954800303074902037),(496,9298154361448183603253),(497,633901470964137082470997729320),(498,563009331076177940),(500,12819292332),(501,9408879909721375940648),(502,15436283928),(506,9408879915220948369448),(507,1842008532686258180),(510,8449401510561984184360),(514,100064014549046),(516,8522967770889374326806),(520,15369609380),(521,15369773261),(524,14362001449),(525,3800475183379724541977),(526,8301904129062719234088),(527,6308945987),(530,77078097838974297084166184),(531,109411205955716),(532,1013428126544085056),(533,100615582834820),(534,20771337617174625109414866504196096024),(535,10268893316),(537,824242853374230568),(539,125358352932996),(541,127008962027560),(542,123709488111769),(544,1031442522436575284),(546,12027736546106405347334),(548,9445881507353288368311),(549,274854729018971232707811794950),(551,117661570228358),(552,123708011634728),(553,1153045214564819137),(554,15302574166),(555,131404458352765),(559,52896666505286962776145960),(560,1499283),(562,15053020595190753755202),(563,69823399006939383589814312),(564,689132116713570344),(565,15101255732),(566,69827377619015),(567,74356870952121120821756036),(568,15101255873),(569,572025877991931983),(570,69520023849405603923410984),(571,689131016530862120),(573,130307430326404),(574,828757448319205416),(575,8523220004908327936040),(576,47854743451543814529770974363353620488),(577,123159664861280),(580,127008694263961),(581,7181353014),(582,247727118711201797),(583,2535556242401123408411066957504534),(584,14610384314609596538926),(585,1182057924753260983506807394971399410128404484),(586,2150116176880181836671726846779396),(587,120960105152660),(589,2150190462954056241911740909166612),(591,69827377635407),(592,138551350878261),(593,9076798001593970188423),(594,5608247083309310836769),(596,77379369892027893688828052),(597,1031425481684066356),(599,126452293746774),(600,16980426945),(601,572024230267854903),(605,1040455773166649551),(606,869295893421031557),(607,7932969247588527546408),(608,309515235771033296773925142548),(609,123159664394264),(610,74357461333504272507281448),(611,135804115271734),(612,2029380561430907093001),(613,67294702889898209170989152619953659912),(614,172884213530612483844347676568154527703061),(616,9408911456361258533036),(618,127008492937348),(621,1040432680737505320),(622,1040449721154461736),(624,144295842390985996104586373734242491482130),(625,982955222011022847953982242820),(628,1751949738842415122),(630,14161658060),(632,12953559092),(634,7121271975398436012072),(635,55616749635453623172784181),(637,2555846079644937008645069045334041),(638,562980193548214313),(644,68725651234869),(645,9076870067985376010280),(647,139103053660364),(648,91300921871206619983361405282044152583069686500106244),(649,869299194036617390),(650,14362140758),(651,82473305399348),(652,8523409186332134064304),(653,238718270792998917),(654,68725852823612),(656,7563885727534887116840),(657,144296672407940112621933042039261132537860),(658,8522967767039405907993),(659,77078097838970447452274728),(661,127008962617540),(662,127008022913159),(663,5172623587370113991914023571349670),(664,8523265057399021797416),(665,77078097870500594256896040),(666,1040432130780479528),(667,76775054650753708889211030),(672,120960373170228),(673,38217881051877165148645530872519655449),(674,100615582031912),(675,140752589643984),(678,15033229408),(679,314458960648986496864002617872466550628393),(682,127008962355252),(683,2843659470609965209974618256561378944575029292),(684,247607957531442167461206704134),(686,69822218280196380820168744),(688,139099899068561),(694,1153061707843379407),(697,869295895434264616),(698,8522967767039607234585),(699,563003285842649141),(700,2576128494085509559741533143867417),(702,100615448576132),(703,170158797820741759521592808424928622878724),(704,38387195238940656766492694),(706,65893541047519554344001545),(707,125354258776196),(709,314467601165946956575693668377),(712,21103563479045126758733730425925337113),(714,8486470653935996026920),(716,74355948497810652570968104),(718,139646433460311),(720,8523395679382683140228),(722,17614096554156082120668584334258864148),(726,15089828501747556081668),(727,68726724976693),(731,127008023109798),(735,5839020087),(742,17181450424),(743,328784215422476295),(759,130857387475110),(761,15302025268),(773,7181320242),(777,69825095983126),(778,563017030409134125),(797,1648378493358686254),(804,28412966742138079974432772),(807,103365100068916),(813,120960708714548),(815,572025875709927444),(821,15302393920),(836,950363987329343654),(846,8265109703064537825376),(848,1035946124077375622),(865,436884902009765913),(866,120409141018772),(867,108097937136992260),(868,10200883224),(869,139102583783488),(871,9076626847211917049908),(891,423386197420032007),(894,968378385771675814),(895,8523220012053610373207),(896,14499438108649850052614),(897,1787965337157812228),(900,1823994134176776196),(906,3285261),(907,3350799),(909,3252501),(914,571987392802971689),(915,3252503),(916,47832917008403),(919,3318049),(920,3350817),(923,3252517),(924,16980295752),(925,3350821),(927,3252519),(932,1783483730447679532),(933,17614218290707897049534109230584750124),(934,1819512527466643500),(935,1842030525603495980),(938,3285297),(941,7932789082711437377590),(946,8523377660035162775616),(950,1040449725516685447),(951,118210654576692),(952,3252551),(953,17593863946245),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1787978535861379090),(959,1801489334743490578),(960,1837518131762454546),(961,262470492148165809933201719312),(962,5963711797206095015914076960366596),(964,62871226962398830050476096),(966,3252585),(967,32947139726638968994381890),(969,67294743390343628106073905321132367893),(977,80273342496840),(993,549493036447866899),(1001,8301980702354099962007),(1003,69823362158503722635411496),(1004,990895282853126277),(1008,855785096552194183),(1019,4612122903329531928601),(1022,454892702778163205),(1024,9445881510652964102334),(1026,47833453633555),(1029,391843405828882440),(1031,140203236565127),(1036,4686035980413466746921),(1052,26296830048979516374818820),(1053,1220660),(1055,9335160513814328991922),(1057,563017027187785773),(1059,1843347),(1065,7932955736241568268438),(1066,47832447107091),(1073,4095641094161963606038),(1077,7084373967159050666048),(1084,125357210992681),(1088,8449491560009442959410),(1090,1867817),(1096,887309742174822532),(1097,101165808427158),(1101,932349587208978579),(1110,454899300049461268),(1123,563003284902903825),(1128,9408663727593414115380),(1132,68726725025851),(1136,8275485590898055752009130818682912),(1138,20771337609746077662833545067477958688),(1141,463924093772251215),(1142,14429610036),(1144,69827377741886),(1145,120960709066804),(1146,1010196854899879905402200621122),(1148,101167016558644),(1150,1040455223410688064),(1152,130857387319462),(1154,8412548518521824772136),(1157,16846127252),(1158,34088551882774),(1161,67074706038837),(1162,84122774044758),(1164,12953575596),(1166,16913318012),(1167,140199611998260),(1168,1148544913942167758),(1170,571992889958408224),(1172,292764215503224854),(1175,833201119059836952),(1176,12214255657),(1182,10847144930335655264275),(1184,1112490274037334068),(1185,8523220017003157962804),(1189,887310291930628229),(1190,138548733771828),(1191,30240126828564),(1193,1153060608666992819),(1196,103366442246196),(1198,572017630178107414),(1199,9445881489759491457177),(1200,14765711508),(1202,69826370822199),(1205,2213857015963320467462),(1206,68726725288027),(1208,88859811125191751070040070),(1211,76473782489603824617488516),(1212,9334737104521325355032),(1216,123705327009928),(1217,69825498669118),(1218,4095636594410358423596),(1220,572025875844210733),(1221,314467601055266502029913276420),(1222,13503588686185123004494),(1223,1130530511204114494),(1229,436900845800595473),(1230,999917327058567313),(1231,135254830145686),(1232,69827377725500),(1233,571992890495352870),(1235,125357211066432),(1237,391843405828792327),(1238,563017027993190445),(1244,32989040255012),(1246,16980336855),(1247,571992890495336480),(1248,34088551882790),(1250,9224412492627606724791),(1252,571992890495377446),(1253,123709756219444),(1255,9445602264932790042685),(1258,140204578291884),(1260,140750441873584),(1263,139102650925108),(1264,38387896237737305700835372),(1265,100616321048628),(1266,14647138180724011745284),(1268,4516073786916184632641059841157147779404234784),(1271,1031445275376517253),(1272,828752501322186803),(1273,391843406298685460),(1274,9224480046622017282195),(1275,1040423327975784488),(1283,292756517445337105),(1288,7121298999747529801873),(1289,15101255863),(1290,30240126844950),(1291,14094073949),(1295,391851654649405462),(1296,238708374114467845),(1298,1108003719927218271),(1302,563000534983155732),(1305,15369732229),(1309,262474118076930293647676858374),(1312,8523260544995784310824),(1316,436884902009708561),(1318,14905541226988472623148),(1328,79167588868105),(1329,12953559214),(1336,125908712800453),(1341,125359358738505),(1342,106115221364886),(1349,15435628585),(1350,1884201),(1351,15302656096),(1352,1040449725516660871),(1361,84122774044726),(1362,69827377741871),(1371,140203236270257),(1372,139103322169540),(1375,67625804152854),(1376,869295895434543257),(1377,69827377872958),(1378,1148543262258602160),(1381,824242854582845526),(1382,17047519358),(1383,15302311990),(1384,139102986444974),(1387,16913301628),(1390,391851654649405465),(1393,17114456257),(1394,1801492083522560018),(1396,292766964148019217),(1398,14647012062339038109700),(1399,7121289990348714803263),(1400,130300651741244),(1401,8523251547150365376678),(1403,14765670421),(1404,34088551653395),(1407,106115690905654),(1408,139103322169477),(1409,15302066200),(1413,69822679752751),(1414,563003284903239712),(1416,3006759),(1418,16912310332),(1419,8389484636),(1424,127008694263955),(1426,463906499438460975),(1432,572017629976780822),(1436,135254628819094),(1438,140200686092464),(1445,8523702366),(1446,69825297129531),(1448,141295700901952),(1450,120960709066900),(1451,572024229395554336),(1452,572025876515348512),(1453,108312969494662),(1456,1148555359436914878),(1458,562985690569318417),(1465,572024229395554366),(1467,8301904132363603280032),(1469,127008023109777),(1471,140203236565190),(1474,1139548160517742812),(1475,140203236565158),(1478,127008761110703),(1490,125358419640452),(1491,572010484829118496),(1494,13503588675189469765710),(1495,123709890871368),(1496,1026940575902449812),(1500,119688342092277903713206338),(1509,69827377872990),(1511,139105000063150),(1522,15089733919008555704326),(1523,1108003719927685270),(1529,16912449577),(1533,129757876101284),(1534,129757876101316),(1538,563003285842878496),(1542,16980304020),(1543,252559716987521837668862312452),(1546,572025878663061551),(1548,1108016365720846471),(1549,436884899660742676),(1558,14094540948),(1564,571992890495352854),(1566,1153061709118496990),(1567,69825498636355),(1571,563017029805056045),(1574,139105000063164),(1576,571992890830938160),(1579,436884902143926289),(1580,572025878461554743),(1581,571992890495377430),(1585,9076838537839242788999),(1586,139103590695076),(1589,4686035998007800373303),(1590,32989040254996),(1594,16980304025),(1596,4685864843627626668057),(1597,1108007568822427783),(1602,391858251249369095),(1605,3468379737510098706453),(1613,262474421489161483201370275844),(1615,139103724937380),(1617,1139532215585275928),(1620,572013781216305199),(1626,572025879535558743),(1628,9445800424966601416864),(1629,77078319199902630703136940),(1630,572004986935435337),(1633,119687567288493311217205314),(1634,1648378493358686257),(1636,391847256133115929),(1638,990895282853200005),(1639,117661570228361),(1641,68723436593188),(1651,69827377856604),(1653,436884902143983641),(1663,4685909891719199383577),(1664,572024229798355023),(1669,69827377856572),(1673,572010485164728400),(1676,14905446628856175190060),(1677,144296838723706290810587421937615168020501),(1679,981897982156128310),(1690,140754602934447),(1692,17114325164),(1693,16616688747296235092697038377055305734),(1695,563000534983155748),(1701,11678351515),(1708,454899300049502253),(1720,1008906931979452512),(1727,141302344679488),(1747,1148555360443424943),(1750,1143998428126150782),(1755,131406002446473),(1758,824242854582845512),(1763,1040432130780610710),(1765,864775251229179968),(1783,12885426217),(1797,1040432681274671254),(1800,140202699489352),(1810,328798508603834385),(1832,1884388),(1838,314473645979557527896218501152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc0f0c1e10031 0x9441c0818704ea 0x2b5c0bbc0e70b82 0x2c62a186930162) (w 0xc0c1038b5b17f9 0x20fc2e0861f193e 0xac634987650cd6 0x116408b8a250b51)) (q (w 0x1a4c0d6815b02aa 0x2e3412a42d389d6 0xb4a12ac8c10b82 0xac42af825515ee) (w 0x8a41ac80370b6e 0x150c2fe84eb0162 0x70c1da886e806f 0x2712058c883129e))) (q (q (w 0x984320827509da 0x216434a850b171a 0x2ff40f284310162 0x170430f8c9f04a2) (w 0x17f401b88bd116a 0x1aa41e840378a86 0x11ec21b8b850cd2 0x2ae42a88b0106de)) (q (w 0xeaa058c2930de6 0x22f456b85831642 0xde2a180370162 0x70e566803d193d) (w 0x95649084b516fd 0x1a9437388b5187a 0x22f20e1c1c3002a 0x17f40e188e7002a)))) (q (q (q (w 0x11426a41c3895e 0x187c64f856317fa 0x22e446f88cf0da6 0xdc306860911ae) (w 0x1bfa01bc5fd0386 0x162c43280458452 0xa120e1c5010136 0x33246bf887b0782)) (q (w 0xa4e280809b18f2 0x190422780690a69 0x219434a850b048e 0x70c46482510526) (w 0x1052034c5010136 0x1a456b41c38646 0x2192034c03700aa 0x2b5c2e0850b041e))) (q (q (w 0x26c473868d0c7e 0xdc02a80690a02 0x78c4c540378c02 0x3142a381e080d3) (w 0xce2062c4df0aa6 0x2d5c4c6863b0ace 0x7720f0c69b161a 0x268407880ef0b46)) (q (w 0xbc434d8c6d1372 0x118c5d641dd9312 0x8f20f1c77d15ca 0x19d40f1800301de) (w 0xe3c248826900b6 0xbcc3d781e103ba 0x1a6c07a898905e2 0x78624f898c83bb))))) (q (q (q (q (w 0x230c42f85fd03b9 0x33211ec00711ae 0x158c63182938342 0x1a4c27585390876) (w 0x66c58b88cf1696 0x1c2fe81dd1172 0x1a4c0bb41dd847a 0x22cc11e8a7b02ef)) (q (w 0x342a0eec03703ba 0x2632158c3970c36 0x2b3a169c7b11772 0x8f40ee885902ee) (w 0x165443a41dd806e 0x5dc439423d916e 0x1f5c437433986b2 0x2ac11e85fd0672))) (q (q (w 0x1bf211ec32b0916 0xbbc43487f70782 0x220c33a822906b2 0x8f42108423111e) (w 0x17f4118423d8d36 0x52429a82770673 0xf1414b89a1090a 0x21c41c9829f0796)) (q (w 0x221c46188b306b2 0xdc34d81dd047a 0x104156829283bb 0x17040c3826f0412) (w 0x77211ec4eb01ce 0x11c421441dd8c02 0xc5e18b886e8527 0x77401b825f0526)))) (q (q (q (w 0xeae23888508527 0x137c08b839b0f89 0xeac2c18271133e 0x115c28c43ab898e) (w 0x2162210c6f90cce 0x77400382930756 0xc5c22884288527 0xce218bc29303ba)) (q (w 0xa5c242831b0cbe 0xeae1c989a10d36 0x94421d817d0a69 0x118c28e89e08847) (w 0x18543a787950a7e 0xa7c1e28423116a 0x12145098883116e 0xe4c14b89a10636))) (q (q (w 0xa4c195848b062e 0x7742cd80370d36 0xa4e37c85cc83bb 0x12020eec60103b9) (w 0x15c43a5872f00ea 0x98c38485cf06ce 0x3bc3098a1500d2 0x332407a88c501e2)) (q (w 0x162c0b589890242 0x2840b643178d36 0x144c12780d30a96 0x14dc2f7822b044a) (w 0x18cc3e283c1022e 0x6e44cd88f100d2 0x21442b58cb505d2 0xdc18b885f10b6)))))) (q (q (q (q (q (w 0x1c0ee85010da2 0x98c265874a82db 0x273a115c9890d36 0x66c58a86f905d2) (w 0x1d42e781a70456 0xf0460783670ae2 0x3bc3098a1500d2 0x48466480f501e2)) (q (w 0x166c34d86b302d6 0x2b0c08288f08457 0x41632f82b3016e 0x134c26c80af0031) (w 0x154c21083e309be 0xba437c86b301da 0xec1288ace815f 0x154c531845303a2))) (q (q (w 0x41414c8aa50ac6 0x214437c81c7015e 0x5b4115885f10c2 0xee0ee8037000e) (w 0xe243448a171341 0x6e4289840f0442 0x2be174833b07be 0x21d44388a410dfd)) (q (w 0xa64289416d8656 0x23120e8c3df0676 0x2ba115c609196a 0xcac0e8810501da) (w 0xdc115816d05d2 0x19aa057c03b03ba 0x41608b853504a2 0x1f1c26f82eb0f11)))) (q (q (q (w 0x4140ab806f0102 0x416228887508c2 0x55e2d7878f0a11 0x2de05b89851585) (w 0x2dc1cb82cf0505 0x1a6c2b7857102ae 0xf0408b821e816f 0x2f2c47880690c66)) (q (w 0x16b402c40698d2a 0x11e42328be5087e 0x2b0c00c82a1054e 0x16607886330c82) (w 0x161402c850b0cd5 0x15bc2b880b70522 0x3b40dd80690ac6 0x29044348695020a))) (q (q (w 0x166c228819b10ea 0x1acc01d832b015e 0xee30081dd006e 0x66c00380ab10b5) (w 0xacc1d5405987f2 0x230421d8d7080d3 0x8a413b86151b8e 0x2ac3c988c3149a)) (q (w 0x12141fc819b053e 0x1a6c14b83931342 0x221a02ccc7900b2 0x1a402c80af987e) (w 0x184c65e83be80b3 0xa1c421814f0ce6 0xf141d58793149a 0x12141fc819b053e))))) (q (q (q (q (w 0x1a6c14b83931342 0x158c0dd85b280d3 0x166c0348181083e 0xe4c4d0853900b2) (w 0xdc0ee803b0c02 0x21f400a886e8077 0xe9c1ac88be80b3 0x540bb8acc80d3)) (q (w 0xec25786010226 0x12340cd8494816f 0x82c36182790fee 0x4160d6839307f2) (w 0x14ba0c0c0151599 0x22fc31f819f07e6 0x1a5411484230302 0x6062578105080a))) (q (q (w 0x6ee45980151195 0x137c16b41818302 0x160c4cf8271022e 0x60413688bf0d26) (w 0xdc05b8601095e 0xf429840b78076 0x227c46e83b310ce 0x70c20b418191c6)) (q (w 0x219c66483c1050a 0x232c37c8451038e 0x237443e82e90302 0xcec4ec41818d66) (w 0xecc17486ef10be 0x235c44788c310ea 0x1a142e08bb08387 0x83c07685970b1e)))) (q (q (q (w 0x18fc346816b05c6 0xd5c5628b3c83a3 0x67a0eec85105d2 0x14cc0ee419f8a5e) (w 0x70c346863f03a2 0x2dc280803b006e 0xba41f381d28387 0x162437688751a6a)) (q (w 0xdc0c081c304da 0xc8a0c0c0b70076 0x13844f241c3850a 0x1dec07880ef0b5a) (w 0x16940e9c4650486 0x6b46028153161a 0x66c1c9888f1186 0x74c14541dd87f2))) (q (q (w 0xf40a98b0d10ce 0x232c0d68105180a 0xfe40cd8393113e 0x41416f41d383ba) (w 0x216a082c3f90336 0x18fc08281d10a66 0xdc0ee81d30d1a 0x60405b85010076)) (q (w 0x68e2c481a2820b 0xd743ed41d191ba 0x28541b2839b0422 0x2dc01d832b0242) (w 0xda20e9c18107f2 0x17f42ac41dd868e 0x2884077811f0926 0x38940d4839b16ca))))))) (q (q (q (q (q (q (w 0x11840ee87db0102 0x227c01e81d310ce 0x66c08281d10726 0x2dc0c0803707f2) (w 0x4140e8826d0076 0x226a01bc6010076 0x1b1406680190282 0xd4206808b0122)) (q (w 0x5a201ac1b904a6 0xbc468d403b871e 0xbc4592839e8103 0x22e400a88e2816f) (w 0x1f603e8864820b 0xf920a0c6cb10f5 0xda0c0c3970732 0x4a44b840378bf2))) (q (q (w 0x1cfc0f980030002 0x3d424887270e6e 0x327c63687f90d36 0x1fcc3fa894f03ca) (w 0xbc43f680150ff6 0x17f4001c0370fc6 0x1fb43f283591606 0x1fe2094c0370fe6)) (q (w 0x26240e8c1e5193e 0x4a45818037129e 0x1fcc3f283590fc6 0xdc3f680150ff6) (w 0x19fc10380cc8253 0x11840568bcf0222 0xbbc37e41d384d6 0x81e1c9818b0622)))) (q (q (q (w 0x9d406684f31389 0x327c04b81ff04c2 0x8a406f82070ff2 0x17041c085fd0006) (w 0x1fb434981291606 0x1fc2001c0370fe6 0x22b418a865f03a2 0x4a40018391006e)) (q (w 0x1fb400a87fb0fe6 0x15245684003806e 0x170430f83810572 0x78a04bc69301ce) (w 0x9a402d867501b6 0x94413a836d0e92 0x1fd407a82f30f5e 0xd643f182f10006))) (q (q (w 0x1a6c34985c10702 0x1fec3f980970ff2 0x17f401b87ed002a 0x36e01b87e51606) (w 0x2c0c04b89890ff1 0x1f941ac87e301b6 0x1fb400a87fb0fe6 0x25dc5aa40db806e)) (q (w 0x328c0bb80230712 0x1b1c4b585b7131e 0x272406c80bf0422 0x543fd87f30792) (w 0xc07687ed0fea 0x2b2011c03701b6 0x5242db85350c4e 0x1fcc01187e30452))))) (q (q (q (q (w 0xc07680370fda 0xe440438c508007 0x21e0a485348047 0xf2c1e28173052d) (w 0x1a6c1c989a1053e 0x17f400780030ff2 0x1fb400a87fb01b6 0x21c3f14003806e)) (q (w 0x36c00182770046 0x1fcc3f680150ff6 0x36dc4804003806e 0xf7c1ea8af3051e) (w 0xba43f1892f0452 0x78422d40878fca 0x19d44b885050a06 0x16c000802d004e))) (q (q (w 0x253c1598749000a 0x1cf449e87af05e2 0x634d80f505e6 0x127c016802508b5) (w 0x26343a4812308da 0x1a6c07a82b50812 0xf0437c8284800b 0x15ac31d87ef1586)) (q (w 0x1ebc00080050ae2 0x2c0c2fe80f505e6 0x1fe43fa800f0d36 0x140404387e512f2) (w 0x1600180370fe6 0x198465d81b91971 0x18fc1ab86ef07ce 0x14043f282e912f2)))) (q (q (q (w 0x9600180370fe6 0x943fd89890009 0x1fe428087f3010e 0x1601b800312f2) (w 0x1fc40a2813f06f9 0xce413b82b10a6a 0xc6c3f183c5090a 0x97c14f89a11a16)) (q (w 0x1fe41c987f3001e 0xc002803712f2 0x1fe43fa80f2804b 0xc00283f912f2) (w 0x62c0cf4027806e 0x16e31f868d0452 0x1fc469c82550a4d 0x82c01381ef04ee))) (q (q (w 0x1fec346805b0fc6 0x25e43fc8005004a 0xdc3f980030a02 0x334c1b983328007) (w 0xa002c2f1079a 0x156c28740038bf2 0x20042248234804b 0x9e376892109a6)) (q (w 0x22fa001c6010005 0x38c4e44037981a 0x5445a405b8792 0xd6442b408791aa) (w 0x189c0e940ad90da 0x27dc2db81490a6a 0x22a206cc8af10ae 0xed445740db8006)))))) (q (q (q (q (q (w 0x5a206fc00310da 0x37c06c85910716 0x229206cc0db0006 0x36445780df8306) (w 0x5445840d98006 0x36606c800301c7 0x36606c80031145 0x1404061c0c30135)) (q (w 0x21b206cc00301b2 0x8c051c55f0146 0x3ce00180151162 0xc0c2ad83d90199) (w 0x26f42c988530032 0x13744ce814907d2 0x2b41c88ae90f9a 0x3cc4fb885704ee))) (q (q (w 0x2b600180d91152 0x22ba06cc3e90df9 0x30c05680f38006 0xc05140ad8006) (w 0xbc428d81188147 0x22c4051832b000e 0xc05680151156 0x28c01888568147)) (q (w 0x113403640318006 0x382c1de87d9019a 0x45c0378461036e 0x157c0d6815502b6) (w 0x37e00180de80db 0x1b6503806d0f99 0x292416480530489 0x3dc53087cd02b2)))) (q (q (q (w 0x1b407680ef0ac2 0x6b40a48e0b04d6 0x1404245885701be 0xd44436800310fe) (w 0x28c05680030062 0x5400188b101b6 0xc0618003115e 0x2854264880a8063)) (q (w 0xb6c0f540538242 0x21b2036c56b035a 0xc01885db0962 0xffc1c580b68147) (w 0x8541e48c5b0046 0xda056c32b000e 0x2b4082849b01da 0x6b4195848d000e))) (q (q (w 0x33201bc0150a02 0x29c44f780410946 0xe241b040ad89d6 0xedc17a80d90622) (w 0x33403b82270256 0x118430f826f0f9a 0x215c728855f014e 0x56c025806f0a02)) (q (w 0x2b45aa404b82aa 0x26f4230804b01da 0x215c72886970abe 0xc01b81ad0bb6) (w 0xc01880a310fe 0xdc0018738806f 0xe441c58080806f 0xbc4592832b000e))))) (q (q (q (q (w 0x9e41e180808097 0x12c20183ff1372 0xcac00381ad0936 0xc2025c2f1164a) (w 0x40201bc0370bf6 0xc401b85db0306 0x2d402a828c80ef 0xdc2fb8077013a)) (q (w 0x15ca018c0f30062 0x243bf40378676 0x1ff433a896d0a46 0x1e3430185c70b96) (w 0x31b407a849104d2 0xd6442b82f1129e 0x228c45488ab10da 0xc432f82b30d36))) (q (q (w 0x6843d140098006 0x61c00c80a10b1a 0x1c43e6852116f6 0x148c0dc8049023a) (w 0x228c45488ab10da 0x1a6c07a803b1312 0xc400480ed01e2 0x2ec42b40098006)) (q (w 0x24024c8a310da 0xacc1c240098006 0x11b46458ba680ef 0x15dc109409d8ad6) (w 0xe0c03b809d046e 0x15ac60a8cb511e2 0x2461f822b0b16 0x26018869b0b36)))) (q (q (q (w 0xfe40cd887f0155 0xc400180090143 0x28e07188a28013 0xbe01780bf0a45) (w 0x29e00480030145 0x5642cf8b17067d 0xa8460789ab0dee 0x48407880ef142a)) (q (w 0xbc40b585bf1992 0x1a0c6d38a62815b 0x6f40dc81d505a2 0x215c01b868d07ea) (w 0x22a443688b113ee 0xc400480a7015a 0x3bc24940ad8006 0x5ac2df848d0786))) (q (q (w 0xfe40cd87f70726 0x384205bc1ad050e 0x2d8431f8663090e 0x22a445884ff1216) (w 0x16bc07685390c2e 0x2dc15d82b30a12 0xa1c1e0829d057e 0x6b43fb819b0d86)) (q (w 0x29c05683f90726 0x2601880030012 0x1c2468aed02a9 0x5e40ce40a78656) (w 0x3340a3824b0166 0xd2056c0ff0222 0x1b1429080d3049e 0x6e420a840f015a)))))))) (q (q (q (q (q (q (q (w 0x8344e0403585d2 0xf0456188f115f2 0x29c0d587cd006a 0x31b44a7838903ca) (w 0x21b4040874904d2 0xcac00388a31156 0x262417882a30d36 0x38c08940358076)) (q (w 0xc40048049006a 0x17dc16640358006 0x66c02580a10093 0xc4001803507f2) (w 0x14ec4d040358012 0x2f9438184650922 0xe0c2bc807701e2 0x15ac05582db11e2))) (q (q (w 0x30fc680822b182a 0x2062cd869b065e 0x1f0c1e987030ec5 0x27ca050c60d04ce) (w 0x15a42cf853d02fe 0x16fc05082ab067e 0xc4c144841b1992 0x285410c821b05e2)) (q (w 0x23d2050c0810242 0x15fc28640a78a7a 0x21b2056c2890b3e 0xf941c4807f80fe) (w 0x22c2059c8b104ba 0x23ac059407f80fe 0x28b4339853d0a76 0x17dc03f83890622)))) (q (q (q (w 0x1c2059c0810302 0x1c60788be50b5a 0x231c03880a711c1 0x2de1c4807e80e3) (w 0x19cc247884303e5 0x1cec0f685ad157e 0x2ee29e80a71936 0x34fc36082810065)) (q (w 0xe2406880bb0b56 0x3c4040807100fe 0xce2fb80b301de 0x19b442180b70741) (w 0x15a447582b70ce6 0xce04085f70066 0xc2c55f84430741 0x1fc1c4848f0d7e))) (q (q (w 0x1fe0608c4680e3 0x2b403f85f700e1 0x2cc0788033029e 0xc018887f0102) (w 0x352a019c009006a 0x103c1108ccd05ba 0x1a440dc82d1006e 0x2bfc19d85390712)) (q (w 0x2c5c58a886111c6 0x20435980330336 0xc400480350142 0x66c02580488067) (w 0xd4040803307f2 0x21ba004c0310012 0x21b2019c8b302f6 0xde452803588e2))))) (q (q (q (q (w 0xca024c2e916ed 0xde0048003006e 0x12e436803f10ad 0x1fe0b58071914a) (w 0x1be402481c30525 0x69c45288a910da 0x285451d804d02b2 0x26241e683cf0782)) (q (w 0x1263598cc90242 0x27c16580cb0365 0x1e5438a87550e62 0x121424e853f0f22) (w 0x13ec01786bd02ae 0x147c336850d1086 0xcfc642805702b2 0xa84607804d00a2))) (q (q (w 0x33240908049142a 0x3bc03882f10b7e 0xc4001807f01e2 0x1442017c0370012) (w 0x32a44c483cd0626 0x16fc66481210836 0x1532024c69b05e2 0x31b2024c0490096)) (q (w 0x55a026c18109f6 0x1e541e9853f08ba 0x1343808be50ec2 0x86c10c833f06aa) (w 0x48420d8313142a 0x1c417885bf1992 0xc01b802f0092 0xc45580090062)))) (q (q (q (w 0x141c08f8444805f 0x118c2b784e50c26 0x15f2024c53f006f 0x77429a88a703fe) (w 0x29343e682770562 0xa7c3c984610762 0x66c454887f10ae 0x342c2428c7907f2)) (q (w 0x122026c3931342 0x6043a787750f2a 0xfe40cd804d009e 0x268468584850636) (w 0x9b445840498726 0xbc02488a51152 0x12600180310012 0x23c40a782871499))) (q (q (w 0xefc3c9856f0c26 0x46c1fc819b10fe 0xe4c4d08d0b090a 0x6042fb8230809b) (w 0x342c242827d009e 0x13602683931342 0x404027c1a31161 0xc02485db009a)) (q (w 0x126018802f0012 0x3b4451855312c1 0xc45280030092 0x31b442b404d8012) (w 0x1241c988a31426 0xc4017804d0006 0x260048003114a 0x22ac0c78a1310ad)))))) (q (q (q (q (q (w 0xd4451402f9146 0xc0188009005e 0xd60a88490805f 0x126183823f03cd) (w 0xd61d1803b0069 0x1a6c4898049129d 0xbc428d89890e4a 0x229c11e8a8c8077)) (q (w 0x2ac451886d0bfe 0x126455887f114a 0x1c944c480350075 0xc0178048806b) (w 0xb92017c0090062 0x604260403b8726 0x3a40c0803a8093 0x184c23983be8077))) (q (q (w 0xa54184814f0ce6 0x14c01d804a809b 0x13201dc87f1156 0xc6c26684850f26) (w 0x1a6c1c989a1052e 0xfc11d82928097 0x166c01d804b10da 0x24017887f1156)) (q (w 0xda01dc0030062 0xe0c16982370ee2 0x32d42b58081013a 0x23c403b869b182a) (w 0x30542b5806d006a 0xec11580af114a 0x240188003005e 0xd600180a3005f)))) (q (q (q (w 0x2a2a01bc5ff0011 0x22c401b88a7004e 0xd428080090006 0x1ab40934037805e) (w 0xe4c0f8403b875a 0x191c11680bc807f 0x1184531840b019a 0x17340ea823b0076)) (q (w 0x21b43778ae307ce 0x22c445281bd007e 0xc400188ab10fe 0xbc01a80370012) (w 0x1152001c0030fd6 0x267288003034a 0x12dc23f8139089d 0x1a541bb8247098a))) (q (q (w 0x340cb402f8006 0x230c45b813d0d2e 0x260018009005e 0x3624182a91179) (w 0x2a3c22a84890005 0x2bc45fd402f9ca2 0xbc41c9830f03ca 0xc06a81cc8063)) (q (w 0x104c0b88204806b 0xc445f89210dda 0x2164006803510de 0x2401780030906) (w 0x3341a78304801b 0x13ac13a876d0042 0xe04073843b04a2 0xc600186930b82))))) (q (q (q (q (w 0x35421d869d14f9 0x534007825f10e2 0xc442d81bb0006 0xde004800d005e) (w 0x21c40f281751371 0x216c4648097193e 0xc00680370062 0x73a006c02f0012)) (q (w 0x21d2018c69b0726 0xc2758031087a 0xc41b788da8063 0x230c25788b710be) (w 0x26004802f001a 0x4ec23b84bd0199 0x72006c1650262 0x354006401d8df2))) (q (q (w 0x224423f400d8006 0x75c567402f8006 0x24001816f0006 0x534007825e8063) (w 0x2402a8ad70006 0xc00e866a806f 0xc4001816f006e 0x11dc12b40318012)) (q (w 0xfac23f803d025e 0xde00183410452 0x5bc018826d1599 0x1f4a018c0090006) (w 0xbc320852b09da 0x10ec1bb824708fe 0x3b424b402f8006 0x2ff402480110862)))) (q (q (q (w 0x185c24281c11546 0x14e41e083cb052e 0x1a6c1c989a1053e 0x14040a6800f00fa) (w 0x612008c0030b86 0x34ec1f081f7020e 0x10bc07d80bf0e52 0x4417883c90382)) (q (w 0x5340078251005e 0x2402a85c302de 0xfe4018843b0006 0x57c42384768023) (w 0x372c00080ed0077 0x21ec43689890382 0xbc01a885110ee 0x1542e1814d001e))) (q (q (w 0x240b780310876 0xb02000c0110006 0x11da008c6ed0ada 0x36b427c815f09de) (w 0x1b0407685390382 0xe4c5fd8617058e 0x10ec008859d007a 0x240b780310006)) (q (w 0x21f2017c0010006 0xa01ac011006a 0xbc01a403d82ca 0x24001816f0002) (w 0x75c0b740018062 0x3942017c0030012 0x10bc01d40318002 0x220407684350382))))))) (q (q (q (q (q (q (w 0xbc42f82f1031a 0x404d83930062 0xc004816f0a02 0x1074217803c805f) (w 0x21d40ec80d50063 0x240b78001005e 0x4d423f40018006 0x58a004c00310b2)) (q (w 0xbe1a0813d08ce 0x13ac3b68021159e 0xba01ac0030012 0x347a017c52d0042) (w 0x1d6c0108017185a 0x131c25d876d098a 0x10ec2e0800909d6 0x262ed8003006a))) (q (q (w 0x9d44ea84ef13e9 0x203c1c08251084e 0xdc433868d16fe 0x174a010c5c10876) (w 0x41c0ae85ef0492 0x18cc04a82330c2e 0x32d43e281b51a16 0x1f455180c70726)) (q (w 0x1b442b5804510ae 0xc21d85c10042 0x176c00085010b36 0xdc56780218012) (w 0x15ac2ae8ace806b 0x40018021006a 0x10b2004c0090bb6 0x149a010c003029a)))) (q (q (q (w 0x248412884b51a72 0x239c01ac68d16fe 0x2428085c30042 0x1542ed80010942) (w 0xf74010403b87f2 0xc0a6820b031a 0xec56b80218002 0xfe42ed80550942)) (q (w 0xd445f403b8012 0x11601d803f82ee 0x28c02285fd010d 0xcc4188403b8076) (w 0x116001814d061e 0xc3e781070ac1 0x6bc2b18061117a 0xa6c15284010db2))) (q (q (w 0x1141c5805b0532 0x8c4d180bf042a 0x176c000890d022e 0xec00483c905e2) (w 0xc0a6800f053e 0x2401d83c90bb6 0x401d83c901ba 0xb62004c0090bb6)) (q (w 0xc06a81cb001a 0x257a006c00900b2 0x3544738b51156e 0x154004800310f6) (w 0x1cfc3c24023801a 0x494022403b8e36 0x534324404585e2 0xc44187802b0006))))) (q (q (q (q (w 0x14f4284404985e2 0xa840248cc307a6 0x1d8c022890d142a 0xc4458a802b0076) (w 0xc0a6800f061e 0x19aa015c00105e2 0x3443e8501006a 0x45c01e403b8012)) (q (w 0xe5c17881bf019e 0x2400680550056 0xec06a80230bb6 0xdac471400d8006) (w 0x36001803b001a 0x3443e83eb10a1 0x2b3a011c0030012 0x140401b886706ae))) (q (q (w 0x162011c00d0046 0x34011840500d2 0x11b4053400d8012 0x133c03c8d1308b6) (w 0x53400788e50362 0x1d34397874f0006 0xad44c48b4b182a 0x138c436802d0ad6)) (q (w 0x21ec60a80490922 0x154001814d001e 0x15ac5a582f10dee 0xba420740238002) (w 0x1240df83c10712 0xc06a856b11e2 0xba457780dc8057 0x3542b580490712)))) (q (q (q (w 0x8c0018001037e 0x362ed8009001a 0x19ac21d886b08fd 0x3400488510006) (w 0x2b3c12889188047 0x534004892f081e 0xc0e5800d05d2 0x101c333402d8046)) (q (w 0x333c25c84ad057a 0x136c32182250bde 0x24bc280802d14c6 0xc0a68009001a) (w 0xf52016c02305d2 0xba4016847f06c6 0x534004800d125e 0x1d92006c0230006))) (q (q (w 0x21b409b8be71672 0xc43784eb0d26 0x224a011c00d0012 0x3540068093122a) (w 0x13dc12c402d8006 0xba400180d5005a 0xc01181bf0046 0x21bc01788508047)) (q (w 0x21641148ac0805b 0x8c016814d125e 0x12fc0018009001a 0x8c016814d125e) (w 0x260018009001a 0x36004802110e9 0x1d3c3bc80a70321 0xf0c68c85690aca)))))) (q (q (q (q (q (w 0x35641c9837b0092 0x5340078b25085a 0x2407282f10006 0x247402a84a1001a) (w 0x16d2006c0550012 0x162437682af175e 0x42fc88b10382 0xc00684830006)) (q (w 0xc1b588dc8003 0x22c2006c5f90012 0x4001800d06d6 0x12bc2fc80a28003) (w 0x77a000c0090002 0x400480030a8a 0x39463581de8003 0x57a006c0010012))) (q (q (w 0x211c5198477085e 0xc0e081070aa6 0x3424180091ca2 0x154004891d0006) (w 0x2401581de801b 0x120c0ec80308043 0x3406a80010042 0x154004891d0006)) (q (w 0x42a280028003 0x2428a88b68003 0x97c43a40018002 0xc0a6800f10be) (w 0xc63a88ae801b 0x236a010c5f90002 0x24001802118ea 0x177c56140218002)))) (q (q (q (w 0x244e4800d0792 0x39400481df0042 0x5400482410012 0x12fc000400d8002) (w 0x36006800301aa 0x1a8406482270499 0x4f434b83410012 0x60008003001a)) (q (w 0x42758a911519 0x29c2004c0030276 0x42c0668209002e 0x39c2e080030012) (w 0x260008a8d110a 0xc0a680050565 0x1b1402e8018800b 0x860338a70801b))) (q (q (w 0x12d425c827f09a1 0x2e1c5bf84d7045e 0x2372011c63f1242 0x1ce2015c8d517f6) (w 0xb600086010012 0x430080091145 0x14e4006854e805f 0x26141c48ce70932)) (q (w 0x14024886d0462 0x3c42b825f09fa 0x32d454685fb0012 0x1a6c2b58383182a) (w 0x22bc01781b5020e 0x18040a685ff005a 0x17aa002c0030002 0x1434a81350a6e))))) (q (q (q (q (w 0x23c431983c1036a 0x24368856b196a 0xb4457802f0b36 0xc54685c10c02) (w 0x11450a40058002 0x1f340e4802310ae 0x21b410883931492 0x144588357170e)) (q (w 0x22bc0178009151a 0xc0008601005a 0x21b2002c001110a 0x9c4588819003a) (w 0x180401688af151a 0x2400284830002 0x3600088850006 0x8402182010131))) (q (q (w 0x41c0fb85531302 0x4d454686950b82 0x18040e0800d10ae 0x2400284830002) (w 0x600088850006 0xd34234894108dd 0x1104275810d03fa 0x99406640038002)) (q (w 0x16349876d088e 0x940028a8d0005 0x13ac220894d0cb6 0xeec62640098002) (w 0x1804196400d8002 0x244a680550e72 0x5dc48e40098002 0x764578601117a)))) (q (q (q (w 0x8603e801b1239 0x140400487f919fe 0x109a011c001003a 0x1a3421d842509de) (w 0x96000880f16fe 0x14042fc809b0c02 0x22bc01188e7003a 0x17e4292809a8047)) (q (w 0x741e48501115e 0x2472004c0090ff2 0x239c01188c90022 0x7428080210012) (w 0x13c425440098002 0x1ea010c0010aa6 0x74004887b0a02 0x19fc00640098002))) (q (q (w 0x40fe861f18ca 0x22c1fe400d8012 0x7600082d50446 0x8e54680010631) (w 0x13ac21a80410b41 0x340118008805b 0x1ce4300800c8047 0xb2004c0230012)) (q (w 0x14a463d400d91da 0x25041738019019a 0xd34001865b0882 0x10441f68003821a) (w 0x1fb2011c1fd02ee 0xa016c001065a 0xb2001c00103fa 0xa011c0010046))))))))) (q (q (q (q (q (q (q (w 0x117a001c0010206 0x94c11c825b03b6 0xba437c801f022a 0xcf400181fd02ee) (w 0x402f40038002 0x7c63587e4803f 0x732016c0230012 0x9d2017c001069a)) (q (w 0x261414c883b074a 0x2fec128861711b2 0x23c42fc85710fe6 0x1a6c3f58ac3135a) (w 0x41e4800903fa 0xb4261802f0fca 0xb82011c0230a02 0x7f4011802d867a))) (q (q (w 0x1453840238002 0x13ac3b680cd002e 0x2a3400084410ede 0x145a002c0230832) (w 0x31ac00440178002 0x19ec60c402f9bde 0x154c519835b0a82 0x454685c1108e)) (q (w 0x272c00c8a8d0c82 0x3ac000810d069e 0x1b240118005005e 0xbe436440058046) (w 0x20ec01040198002 0x12010c0010df2 0x7e2002c0230032 0x28a00cc2ed01ae)))) (q (q (q (w 0x22400c40238c02 0x23c2178017019a 0x6f40da810d123e 0x10e413940198002) (w 0x2dfc70882310aae 0xf1c46389210aaa 0x6541ca838d0782 0x292462b81af151a)) (q (w 0x22ac28080190f9a 0x21b41958007037a 0x42e1800905f2 0x1400f80231162) (w 0x2a3200cc01f0c02 0x8c28088b1004e 0x8c00c816f0c02 0xfb200cc01f000a))) (q (q (w 0x143fd8015006a 0x643f540058032 0xb2002c0050c02 0x7a200cc00103fa) (w 0xf2467581ad135a 0x22a4680801910da 0x22ac45281770d36 0xcac00388a30146)) (q (w 0x24402340278012 0x9d400e80cd086a 0x23b41d281b7014a 0x7600081fd1076) (w 0xbe17f80fd0649 0x21ba018c1771185 0x7a46754037805a 0xf240d689ad16e6))))) (q (q (q (q (w 0xee34d832b000e 0x235c01d802d01c9 0x17e400481fd02ee 0xc62fc80310002) (w 0x22e4459803b006d 0x9c00481fd0062 0x12ba018c001000a 0x9c01885f9007e)) (q (w 0x40164027800a 0x1c2c0831e805b 0xe2018c1210656 0xcf417483891422) (w 0x185c43889191a16 0x230c5fd857504a2 0x8ac01888a50bf2 0x400481fd029a))) (q (q (w 0xff41d283d0806f 0x2154108800103fa 0x3b403789ab0026 0x6b460d81590ee6) (w 0x9c090832b000e 0x644368001000a 0x139c305877a8033 0x1d441c801309c6)) (q (w 0x2c340a981590ee6 0x1c2fc81ad1836 0x409082890656 0x21f401280e48027) (w 0xe600480370026 0x202c19a80ed13e1 0x96c129806f0422 0xcf409081fd05d2)))) (q (q (q (w 0x6401c803d8002 0x40200cc005004e 0xdc00c88cb004a 0x228a00cc027000a) (w 0x22fa012c00108d6 0x9e000846b0346 0x9d446c82991309 0x22dc5fd82510c2e)) (q (w 0x24235883b074a 0x129c2fc800103fa 0xf2462c84b3135a 0x2401280270d36) (w 0xcc47e80e4804b 0x9600c859b004a 0xcac012800302f5 0x179445440038032))) (q (q (w 0x12cc2ba8a1f066e 0x13c090869b0792 0x2401e886d004b 0xbdc21f844a804f) (w 0x287c4d683370c12 0x17e41e484b31872 0x2b72019c1210d36 0x17bc15e84390782)) (q (w 0x195413a82250172 0xac46e80c50c46 0xe940d183d10fb6 0x40fe85c31076) (w 0xcc2fc81210736 0x9d2015c009004e 0xc9a019c3d1038a 0x33401982fd1076)))))) (q (q (q (q (q (w 0xf0468583890c9e 0x10ec12885250c2e 0x242fc887517f6 0x392019c00103fa) (w 0xac019887d0022 0x140018027007a 0x401740038032 0x2d641868c588033)) (q (w 0xb14011869b124a 0x8e0048a8d0bb6 0x1f3445284df04e1 0x18040d681a91146) (w 0x8e00280030046 0x2154402831d042d 0x1c3b8870309ce 0x1d22013c1210656))) (q (q (w 0xb1404280271156 0x24a40c9877300e6 0x9e004812102b2 0x6b400480251149) (w 0x140118601004e 0x3447940238006 0x39c00088a3030e 0xc30088a3151a)) (q (w 0x24640e38020801b 0x22a418f8555114a 0xcac00388ab10da 0x8600085fb0012) (w 0x962cd822b0061 0x8c00186010041 0x2a32002c005001a 0x1404458886d06ae)))) (q (q (q (w 0x3401180030c02 0x17e411b4003800a 0x169c0a98c150a76 0x1a6c2b58cb50706) (w 0x1f8c00d83ec800b 0x24c4006c001003e 0x6c546401f8006 0xc00f800d0002)) (q (w 0x1f140bb801c801b 0x1bec2528b570586 0x534359802d10a2 0x7f442d8861000e) (w 0x101442c869b0da2 0x400680090006 0x219c01a81de803b 0xb442884a5000a))) (q (q (w 0x14040fe8007029a 0x442d800910ae 0x24c4001800d003a 0x2404193400d8006) (w 0x342c11286430712 0xc04128861704ea 0xe9400485c310be 0x219c00081fd1076)) (q (w 0x215c2fc81df0022 0xc498800d0006 0x95c1bc87e08007 0x4113834b04a6) (w 0x80c00c84ab019a 0x417d81fd0696 0x4001801b151a 0x33404984748007))))) (q (q (q (q (w 0x3600083208013 0xca2008c0010649 0x407e40198002 0x76000810e8037) (w 0xbf200fc00105f5 0x41d740218002 0x9e00083ba8047 0x1dba015c0010d9d)) (q (w 0x4476402f8002 0xce00085f28063 0x23e201ac0010739 0x448240378002) (w 0xf6000837e8073 0x250a01fc00111a1 0x423540418002 0x11600089588087))) (q (q (w 0x278a023c00113bd 0x404140498002 0x136000807a8097 0x13c2027c0010219) (w 0x417c40518002 0x15e000834c80a7 0x1aa02cc0010679 0x40c4405b8002)) (q (w 0x17e00081fa80bb 0xd2a030c00100c5 0x40fa40638002 0x1a6000838680cf) (w 0xee2035c00101f1 0x423e406d8002 0x1ce000814a80e3 0x9d2000c0010865)))) (q (q (q (w 0x221402b40218042 0x1d60018b030006 0xbc09b894b1749 0x2c0c00184eb009e) (w 0x1152017c00300ea 0x2b5a017c02f0006 0xc44282150076 0xab45ad805a80eb)) (q (w 0x18cc72889010bde 0xad44b282110ac6 0x85413d803506e2 0x6b44df83ff1616) (w 0x11c00183c909d6 0x1d43598031004e 0xf2c4f48a4c804f 0x2d5c16180a90802))) (q (q (w 0x1a6c5868b590c2a 0xc0138ace8063 0xa43bb4027805e 0x2b943a8871707ee) (w 0x6b444284e90f02 0x2c4466240298006 0xa41ba85bd043a 0xdc44b282b516ae)) (q (w 0x47413d80350d46 0xffc57c8b0b1306 0xf2401d8ceb06a6 0x9c42c88b51172) (w 0xbc0038885035a 0xc33540078006 0xc5474007800e 0x332003c007004f))))))) (q (q (q (q (q (q (w 0x332014c045007a 0x1cc015801b003a 0x52434b888500c6 0x4201ac003005f) (w 0x1a008c01d00be 0xea40144035806a 0xfa41a18221044e 0xa6031801f00da)) (q (w 0xa445e80311145 0x2214031801102fa 0x7c01a8883116a 0x1c030832b0916) (w 0x50c01540298006 0x1cc00880cd0036 0x6e34b801f00c6 0xa60018029151d))) (q (q (w 0x1c014802f10dd 0x24c1ed40078006 0x2464207402982ba 0x1a2017c0510372) (w 0xc601182e90dea 0x2c0a00cc05f0031 0xba01ac00300a6 0x164016806705d2)) (q (w 0x33400e8018805b 0x1e01680068033 0x221200cc0450031 0x1e003801d8006) (w 0x19c31389530019 0x16437a80311232 0x154025400d8046 0x8401b4023800e)))) (q (q (q (w 0x19aa010c4db00e2 0x8c003800318d6 0x140467f8140805f 0xbe003802f004a) (w 0x17dc00185f9114d 0x403580cc8063 0x233442e805d0d2a 0x2b3a01dc00300ae)) (q (w 0x104454403d8006 0x401b85fd1b7a 0xec02b803d003e 0x18c0c583448003) (w 0x1f8c1148695003e 0x8c01880010fe6 0xfbc1a14001805e 0x2472011c0630442))) (q (q (w 0x26a01dc5db00aa 0x1f4031803b0332 0x6201dc56b0a02 0x18c11082270752) (w 0x1c017803a8033 0x17dc30a8e5c8077 0x15ac428885d035a 0x1e0a020c0030d36)) (q (w 0x16a400282c30a76 0x2bc1158b570016 0x1c2b581ad0706 0x3840b640058d36) (w 0xbc0208005000e 0x601d80070002 0x4003805517e5 0x30541628064800b))))) (q (q (q (q (w 0x2e2b5869b0706 0x342c30a833910ad 0x2c03083fb10ba 0x30544788b4d0706) (w 0x1c2b58c6b0456 0x21e4001800f0d36 0x3e00180050002 0x1c057822b0015)) (q (w 0x40078879035a 0x132000c003000a 0x400e8501001a 0x9401a4005800e) (w 0x160008005000e 0xf400f801109e9 0x14019800100b2 0x600188850006))) (q (q (w 0x1600180b511a5 0x257450f88630211 0x9a003c1210792 0x180405840018002) (w 0x234c0018001114e 0x1404002400b8006 0x10c45a40058016 0x10ba005c0030002)) (q (w 0x360b081670126 0x13c00080570382 0xc44280030fe2 0x179417b8984801f) (w 0xcdc61c8571054a 0x316456e84b3135a 0x3c34d83c90242 0x8a002c0050016)))) (q (q (q (w 0x4401b84610afa 0xc42e8039003e 0x160018005110a 0x21cc149888500b1) (w 0x160018001000a 0x2005c0031605 0x3e00184550086 0x100403782bf07a9)) (q (w 0xd2408b806102b2 0x1a5411483450782 0x2c0a00ec01f00c6 0x32011c00300ae) (w 0x2c00081c1009e 0x15d404d400b8046 0x2cc419b8add0bca 0x140403e81210792))) (q (q (w 0x14003800e801b 0xc007800d159e 0x18c02c866b000f 0x3942006c0030016) (w 0x1e0018007003a 0x1c00082930cd5 0x17fc005800d0006 0x543fd4001800a)) (q (w 0xa2002c0010fda 0x1e0da8107002e 0x4445f8acb007d 0x18c00f801b0032) (w 0x15402580050002 0x88401b40058096 0x62c3fd8691068a 0x2e000801f00c6)))))) (q (q (q (w 0x124215835f0055 0x7c008800b009e 0x1662005c00100c6 0x1a44031801f07e2) (w 0x18c00f8036801b 0x4566400d801a 0x5422a400f8006 0x22008c003001e)) (q (w 0x10bc099812d00be 0x161a003c057000e 0x15c0108093011a 0x2c0c0038003009e) (w 0x158c1eb40078006 0x230a004c12105c6 0x26c45480130346 0x3c0188009002a))) (q (q (w 0xc56780070022 0x160058004800f 0x74000800d11b9 0x160038031000a) (w 0x14c3f5400790da 0x215c0048e508017 0x5408980070016 0x40018005001e)) (q (w 0xc00289a68003 0x3c0068001005a 0x3110a 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h78 h79 h81 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3985,(R u1 Z3 1),(R u1 Z3 1)⟩,Z926,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z159,(R Z4080 u100 100),Z159,Z159⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨(R u106 Z495 106),(R u121 Z1274 121),Z2170,Z3319⟩,⟨(R u78 Z707 78),(R u85 Z1488 85),Z2414,Z3670⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4020,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z967,(R u37 (R u1 Z1677 1) 37),(R u120 Z2791 120)⟩,⟨⟨(R u78 Z284 78),Z4102,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨Z522,(R Z1336 u122 122),(R u37 Z2284 37),Z3420⟩,⟨(R u79 Z773 79),(R u78 Z1529 78),Z2444,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,Z1782,(R u120 Z2838 120)⟩,⟨⟨(R u79 Z346 79),Z4133,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1187,Z2009,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),Z1387,(R (R Z2354 u14 14) u42 42),Z3503⟩,⟨(R u79 Z810 79),Z1553,(R u121 Z2516 121),Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1049 21),(R u37 Z1878 37),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u65 Z437 65),Z4159,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R Z2059 u100 100),Z3261⟩,⟨(R Z614 u108 108),Z1437,(R u78 Z2375 78),Z3608⟩,⟨(R u21 (R u1 Z847 1) 21),Z1586,Z2607,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3993 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z930 u81 81),Z1640,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z172,Z4086,Z172,Z172⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨Z499,Z1294,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u78 Z720 78),Z1500,(R u79 Z2418 79),Z3701⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4025,(R u1 Z40 1),(R u1 Z40 1)⟩,Z971,(R u101 (R u65 Z1703 65) 101),(R u120 Z2795 120)⟩,⟨⟨(R u78 Z290 78),(R Z4107 u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R u121 Z3138 121)⟩,⟨(R Z534 u15 15),(R Z1340 u122 122),(R u101 Z2304 101),Z3427⟩,⟨Z794,(R u78 Z1536 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z1017,Z1809,(R u120 Z2842 120)⟩,⟨⟨(R Z375 u136 136),Z4139,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1199,Z2022,(R Z3206 u122 122)⟩,⟨(R u79 Z557 79),Z1391,(R u106 Z2361 106),Z3521⟩,⟨(R u78 Z814 78),Z1560,Z2548,Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4065,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u65 Z450 65),(R u120 Z1226 120),(R Z2086 u42 42),Z3293⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1445 u124 124),Z2387,Z3612⟩,⟨Z897,(R u79 Z1591 79),Z2639,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4003,(R u1 Z16 1),(R u1 Z16 1)⟩,Z936,Z1654,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z179,Z4090,Z179,Z179⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u121 Z3038 121)⟩,⟨(R u106 (R u78 Z503 78) 106),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2218 u108 108),Z3357⟩,⟨(R u79 Z751 79),Z1511,Z2425,Z3746⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4029,(R Z61 u130 130),(R Z61 u130 130)⟩,Z981,(R u106 Z1755 106),Z2804⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4113 u100 100),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1166 85),(R u101 Z1987 101),Z3155⟩,⟨Z542,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3475⟩,⟨(R (R Z798 u14 14) u15 15),(R u78 Z1540 78),(R Z2482 u108 108),Z3821⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4050,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1029,(R Z1814 u100 100),Z2852⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,Z1213,(R Z2034 u56 56),Z3211⟩,⟨Z567,Z1422,(R u106 Z2367 106),Z3545⟩,⟨(R u78 Z818 78),(R Z1574 u15 15),(R (R Z2588 u116 116) u122 122),Z3909⟩⟩,⟨⟨⟨Z146,Z4070,Z146,Z146⟩,(R u85 Z1068 85),(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨Z473,(R u57 Z1239 57),(R u121 Z2102 121),Z3300⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1452 21),Z2399,Z3645⟩,⟨Z903,Z1597,(R Z2644 u116 116),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,Z1658,Z2770⟩,⟨⟨(R Z190 u100 100),Z4094,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1129,Z1958,Z3105⟩,⟨Z515,Z1319,Z2222,Z3412⟩,⟨(R u79 Z761 79),(R Z1521 u14 14),Z2429,Z3755⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z988 u81 81),Z1765,Z2826⟩,⟨⟨(R u79 Z334 79),Z4127,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1170 85),(R u101 Z1997 101),Z3178⟩,⟨Z546,Z1373,Z2329,Z3495⟩,⟨(R u79 (R u78 Z806 78) 79),Z1544,(R Z2486 u108 108),Z3854⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4055,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1040 u116 116),(R u52 Z1837 52),(R u120 Z2893 120)⟩,⟨⟨(R u1 Z408 1),Z4149,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1217 120),(R u120 Z2051 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1428,(R u78 Z2371 78),Z3601⟩,⟨Z822,(R u79 Z1582 79),(R (R Z2593 u116 116) u122 122),Z3916⟩⟩,⟨⟨⟨Z154,Z4074,Z154,Z154⟩,(R u21 Z1077 21),Z1905,(R u121 Z2936 121)⟩,⟨Z488,(R u57 Z1251 57),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u120 Z3310 120)⟩,⟨(R u78 Z702 78),(R u85 Z1475 85),Z2409,Z3663⟩,⟨Z922,Z1606,(R u60 (R u52 Z2655 52) 60),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3987,(R u1 Z5 1),(R u1 Z5 1)⟩,Z927,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R u52 Z2670 52) u56 56)⟩,⟨⟨Z160,Z4083,Z160,Z160⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨(R u78 Z496 78),(R u121 Z1277 121),Z2183,Z3321⟩,⟨(R u78 Z709 78),(R u85 Z1490 85),(R u79 Z2415 79),Z3689⟩⟩,⟨⟨⟨Z35,Z4021,Z35,Z35⟩,Z968,(R u37 (R u1 Z1678 1) 37),(R u120 Z2792 120)⟩,⟨⟨Z286,(R Z4104 u100 100),Z286,Z286⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨Z528,(R Z1337 u122 122),(R u37 Z2287 37),Z3422⟩,⟨(R u79 Z774 79),Z1530,Z2450,Z3795⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u52 Z1008 52),Z1785,(R u120 Z2839 120)⟩,⟨⟨(R Z349 u69 69),Z4134,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1190,Z2011,Z3199⟩,⟨Z554,Z1388,(R u106 Z2356 106),Z3505⟩,⟨(R u79 Z811 79),Z1554,Z2541,Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1052 21),(R u37 Z1879 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1223 120),Z2064,Z3262⟩,⟨(R Z615 u108 108),(R Z1442 u124 124),Z2382,Z3609⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1587 79),Z2610,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3997,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z931 u81 81),Z1643,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z173,Z4087,Z173,Z173⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u106 Z500 106),Z1296,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u78 Z721 78),Z1501,Z2420,Z3703⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R u101 (R u65 Z1704 65) 101),Z2796⟩,⟨⟨(R u78 Z291 78),(R Z4108 u100 100),(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1154 u151 151),(R Z1983 u167 167),(R u121 Z3143 121)⟩,⟨(R Z538 u15 15),Z1341,(R u101 Z2310 101),Z3443⟩,⟨Z795,Z1537,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1018,Z1810,Z2849⟩,⟨⟨(R Z376 u136 136),Z4140,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1204 u56 56),Z2024,(R Z3207 u122 122)⟩,⟨Z558,Z1392,(R u106 (R u78 Z2362 78) 106),Z3522⟩,⟨(R u78 Z815 78),Z1562,(R u52 Z2554 52),Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R u57 Z2923 57)⟩,⟨Z455,(R u120 Z1227 120),(R u121 (R u106 Z2093 106) 121),Z3294⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1446 u124 124),Z2388,Z3613⟩,⟨Z898,Z1592,(R Z2641 u116 116),(R Z3928 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z941,Z1655,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z181,Z4091,Z181,Z181⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u121 Z3039 121)⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2219 u108 108),Z3359⟩,⟨(R u79 Z753 79),Z1513,(R u79 Z2426 79),Z3747⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,(R u106 Z1756 106),Z2806⟩,⟨⟨(R u79 Z331 79),Z4124,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1167 85),(R u101 Z1988 101),Z3158⟩,⟨(R u79 Z543 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3488⟩,⟨(R (R Z801 u14 14) u15 15),Z1541,(R Z2483 u108 108),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4051,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1037 u116 116),(R u52 Z1824 52),Z2858⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,Z1214,(R u120 Z2045 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z570,Z1423,(R u106 (R u78 Z2368 78) 106),Z3546⟩,⟨(R u78 Z819 78),(R Z1577 u15 15),(R (R Z2589 u116 116) u122 122),Z3910⟩⟩,⟨⟨⟨Z149,Z4071,Z149,Z149⟩,(R u85 Z1073 85),(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨(R (R Z481 u14 14) u42 42),(R u57 Z1242 57),(R u121 Z2106 121),(R u120 Z3304 120)⟩,⟨(R u78 Z650 78),(R u21 Z1455 21),(R Z2404 u15 15),Z3649⟩,⟨Z906,(R u79 Z1598 79),(R Z2645 u116 116),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,Z1659,Z2771⟩,⟨⟨(R Z191 u100 100),Z4099,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u57 Z3106 57)⟩,⟨Z516,Z1325,Z2276,Z3415⟩,⟨(R u79 Z764 79),(R Z1524 u14 14),Z2435,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z989,Z1770,(R Z2829 u56 56)⟩,⟨⟨(R u79 Z335 79),Z4128,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z547,Z1375,Z2332,Z3496⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z1545 78),(R Z2487 u108 108),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1041 u116 116),(R (R Z1840 u44 44) u164 164),(R u120 Z2899 120)⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1218 120),Z2052,Z3258⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1431,(R u106 Z2372 106),Z3602⟩,⟨Z823,Z1583,Z2594,Z3917⟩⟩,⟨⟨⟨Z155,Z4077,Z155,Z155⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R u121 Z2937 121)⟩,⟨(R u106 Z489 106),(R u121 Z1265 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3313 u124 124)⟩,⟨(R u78 Z703 78),(R u85 Z1481 85),Z2411,Z3665⟩,⟨Z923,Z1609,(R u60 (R u52 Z2656 52) 60),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,Z928,Z1633,Z2700⟩,⟨⟨Z161,Z4084,Z161,Z161⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨(R u78 Z497 78),(R u121 Z1280 121),Z2185,Z3322⟩,⟨(R u78 Z718 78),(R u85 Z1493 85),Z2416,Z3694⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4022 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120)⟩,⟨⟨(R u78 Z287 78),(R Z4105 u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R u121 Z3132 121)⟩,⟨Z532,(R Z1338 u122 122),(R u37 Z2291 37),Z3424⟩,⟨(R u79 Z775 79),(R u78 Z1532 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1010 u28 28) u148 148),Z1788,(R u120 Z2840 120)⟩,⟨⟨Z353,Z4135,Z353,Z353⟩,Z1193,Z2016,Z3204⟩,⟨(R u79 Z555 79),Z1389,Z2358,Z3517⟩,⟨(R u79 Z812 79),Z1557,(R u52 Z2542 52),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1053 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1224 120),(R u57 Z2076 57),Z3263⟩,⟨(R Z616 u108 108),(R Z1443 u124 124),Z2383,Z3610⟩,⟨Z883,Z1588,Z2613,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3999,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z932 u81 81),Z1645,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z175,Z4088,Z175,Z175⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u121 Z3036 121)⟩,⟨(R u106 Z501 106),Z1305,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u78 Z722 78),Z1504,(R u79 Z2421 79),Z3706⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,Z979,Z1712,Z2797⟩,⟨⟨(R u78 Z293 78),(R Z4109 u100 100),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z3144 121)⟩,⟨(R u79 Z539 79),Z1353,(R u101 Z2311 101),Z3445⟩,⟨Z796,(R u78 Z1538 78),Z2469,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1020,Z1811,Z2850⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R Z1205 u56 56),Z2026,(R Z3209 u122 122)⟩,⟨Z565,Z1393,(R u78 Z2365 78),Z3524⟩,⟨(R u78 Z816 78),Z1566,(R (R Z2566 u58 58) u178 178),(R Z3906 u100 100)⟩⟩,⟨⟨⟨Z139,(R Z4067 u100 100),Z139,Z139⟩,(R u85 Z1064 85),(R u101 Z1892 101),(R u57 Z2924 57)⟩,⟨Z459,(R u120 Z1228 120),(R u121 (R u106 Z2096 106) 121),(R u120 Z3298 120)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1447,Z2390,Z3632⟩,⟨Z900,(R u79 Z1595 79),(R Z2642 u116 116),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,Z1656,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z184,Z4092,Z184,Z184⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u121 Z3040 121)⟩,⟨(R u106 Z505 106),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2220 u108 108),Z3376⟩,⟨(R u79 Z754 79),Z1515,(R u79 Z2427 79),Z3749⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4033,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z983 u81 81),(R u106 Z1758 106),Z2823⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,(R u85 Z1168 85),(R u101 Z1995 101),Z3166⟩,⟨(R u79 Z544 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3489⟩,⟨(R u79 (R u78 Z804 78) 79),(R u78 Z1542 78),(R Z2484 u108 108),Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4052,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1038 u116 116),Z1825,(R u120 Z2887 120)⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,(R u120 Z1215 120),Z2046,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1425,Z2369,Z3548⟩,⟨Z820,(R Z1579 u15 15),(R (R Z2591 u116 116) u122 122),Z3911⟩⟩,⟨⟨⟨Z150,Z4072,Z150,Z150⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z484 u14 14) u42 42),(R u57 Z1245 57),(R u121 Z2109 121),(R u120 Z3305 120)⟩,⟨(R u78 Z651 78),(R u21 Z1456 21),(R Z2406 u15 15),Z3651⟩,⟨Z920,(R u79 Z1599 79),Z2646,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,(R u37 (R u1 Z1666 1) 37),(R Z2776 u56 56)⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨Z520,Z1328,(R u37 Z2278 37),Z3417⟩,⟨(R u79 Z771 79),(R Z1525 u14 14),Z2437,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,Z1773,(R Z2830 u56 56)⟩,⟨⟨(R u79 Z343 79),Z4131,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1180,(R u101 Z1999 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z548,Z1377,Z2343,Z3500⟩,⟨(R u79 Z808 79),(R u78 Z1546 78),(R u57 Z2490 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1045 21),(R u37 Z1873 37),(R u120 Z2901 120)⟩,⟨⟨(R Z429 u137 137),Z4153,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1219,(R u120 Z2053 120),Z3259⟩,⟨Z612,Z1432,(R u106 (R u78 Z2373 78) 106),Z3603⟩,⟨(R u21 (R u1 Z836 1) 21),Z1584,(R u52 Z2600 52),Z3920⟩⟩,⟨⟨⟨Z156,Z4078,Z156,Z156⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨(R u78 Z491 78),(R u121 Z1268 121),(R (R u106 Z2168 106) u122 122),Z3317⟩,⟨(R u78 Z705 78),(R u85 Z1482 85),(R u79 Z2412 79),Z3666⟩,⟨Z924,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u52 Z2661 52) 60),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R u1 Z7 1),(R u1 Z7 1)⟩,Z929,Z1636,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z164,Z4085,Z164,Z164⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨(R u106 (R u78 Z498 78) 106),Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u78 Z719 78),Z1496,(R u79 Z2417 79),Z3697⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120)⟩,⟨⟨(R u78 Z288 78),(R Z4106 u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨(R Z533 u15 15),(R Z1339 u122 122),(R Z2299 u173 173),Z3425⟩,⟨Z777,Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3811⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z1016,Z1808,(R u120 Z2841 120)⟩,⟨⟨Z372,Z4136,Z372,Z372⟩,Z1196,Z2020,(R Z3205 u122 122)⟩,⟨(R u79 Z556 79),Z1390,(R u78 Z2359 78),Z3519⟩,⟨(R u79 Z813 79),Z1558,(R u52 Z2545 52),Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1057 21),(R u101 Z1889 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R u57 Z2080 57),(R u120 Z3292 120)⟩,⟨(R Z617 u108 108),(R Z1444 u124 124),Z2385,Z3611⟩,⟨Z894,(R u79 Z1589 79),(R (R Z2620 u59 59) u179 179),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z934 u81 81),Z1653,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z178,Z4089,Z178,Z178⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u121 Z3037 121)⟩,⟨(R u78 Z502 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2217 u108 108),Z3353⟩,⟨(R u78 Z723 78),Z1507,(R u79 Z2424 79),Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R Z1737 u42 42),Z2798⟩,⟨⟨(R Z296 u69 69),(R Z4112 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 Z3150 121)⟩,⟨Z541,Z1358,(R u101 Z2313 101),Z3473⟩,⟨Z797,Z1539,Z2481,Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,(R Z1813 u100 100),Z2851⟩,⟨⟨Z401,Z4142,Z401,Z401⟩,(R Z1206 u56 56),Z2029,(R Z3210 u122 122)⟩,⟨Z566,Z1421,(R u106 Z2366 106),Z3525⟩,⟨(R u78 Z817 78),Z1571,Z2577,Z3908⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,(R u85 Z1066 85),(R u101 Z1894 101),(R u57 Z2925 57)⟩,⟨Z462,Z1235,(R u121 (R u106 Z2100 106) 121),(R u120 Z3299 120)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u21 Z1449 21),Z2394,Z3635⟩,⟨Z901,(R u79 Z1596 79),(R Z2643 u116 116),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4013,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z1657,Z2753⟩,⟨⟨(R Z189 u100 100),Z4093,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1128,Z1957,(R u121 Z3041 121)⟩,⟨Z512,Z1315,(R Z2221 u108 108),Z3390⟩,⟨(R u79 Z755 79),Z1518,(R u79 Z2428 79),Z3752⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z985 u81 81),(R Z1761 u100 100),Z2824⟩,⟨⟨Z333,Z4126,Z333,Z333⟩,(R u85 Z1169 85),(R u101 Z1996 101),Z3168⟩,⟨(R u79 Z545 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2325,Z3491⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1543 78),Z2485,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4053 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1039 u116 116),(R u52 Z1828 52),(R u120 Z2888 120)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,Z1216,(R u120 Z2047 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1426,(R u78 Z2370 78),Z3598⟩,⟨Z821,Z1580,(R Z2592 u122 122),Z3913⟩⟩,⟨⟨⟨Z152,Z4073,Z152,Z152⟩,Z1076,(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨(R u78 Z486 78),(R u57 Z1248 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3306⟩,⟨(R u79 Z660 79),(R Z1470 u157 157),(R Z2408 u15 15),Z3661⟩,⟨Z921,Z1601,(R u60 (R u52 Z2649 52) 60),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,(R u37 (R u1 Z1672 1) 37),(R u120 Z2790 120)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4101,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨Z521,Z1331,(R u37 Z2281 37),Z3418⟩,⟨(R u79 Z772 79),Z1527,Z2439,Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4038 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,Z1774,(R u120 Z2837 120)⟩,⟨⟨(R u79 Z344 79),Z4132,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1182,(R u101 Z2000 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z550 79),Z1384,(R (R Z2351 u14 14) u42 42),Z3501⟩,⟨(R u79 Z809 79),Z1548,Z2511,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R u37 Z1875 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1221 120),(R u120 Z2057 120),Z3260⟩,⟨(R Z613 u108 108),Z1434,(R u106 (R u78 Z2374 78) 106),Z3606⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1585 79),(R u52 Z2601 52),Z3922⟩⟩,⟨⟨⟨Z158,(R Z4079 u100 100),Z158,Z158⟩,(R u21 Z1081 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u121 Z1271 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3318⟩,⟨(R u78 Z706 78),(R u85 Z1487 85),Z2413,Z3668⟩,⟨Z925,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 (R u52 Z2662 52) 60),Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
