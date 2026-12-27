import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2745630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214362166) (lf 57349) (lf 57349)) (lf 12282355879) (lf 1794243) (lf 2023651)) (node (lf 11342520455) (lf 12819243183) (lf 414377900465750036) (lf 3162371)) (node (lf 86321931657349) (lf 9076653869361651826838) (lf 139103053652125) (lf 3342687)) (node (lf 120407060603027) (lf 139650796044470) (lf 1062975421309026468) (lf 139648446742556))) (node (node (node (lf 1597575) (lf 15301640259) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 1695823) (lf 2056315)) (node (lf 26939175854089) (lf 11879686313) (lf 1108007568553951382) (lf 3293461)) (node (lf 17044108140551) (lf 12819341499) (lf 52232909938719) (lf 3252619)) (node (lf 8117414157133615890572) (lf 1728707) (lf 1958123) (lf 11274616867))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 53331750412305) (lf 68726792364093)) (node (lf 14161191059) (lf 12550824083) (lf 16846119067) (lf 3260715)) (node (lf 100615582834835) (lf 4094009373) (lf 1008928926708973774) (lf 138548129792016)) (node (lf 811043) (lf 1630279) (lf 9298226494919463764140) (lf 15301640227))) (node (node (node (lf 11208351879) (lf 16912449643) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 6107603027) (lf 69827176415294)) (node (lf 46730922074117) (lf 846777897163456660) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 88520954929301) (lf 1564735) (lf 1153045214564941984) (lf 15771828248)) (node (lf 125906229469349) (lf 114362498449544) (lf 16040730801) (lf 123156577386536)))) (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 1384489) (lf 7315529805) (lf 2056403)) (node (lf 11342520453) (lf 16040452263) (lf 117112082825364) (lf 3252619)) (node (lf 117108257235077) (lf 101717107875993) (lf 9298167940976408625308) (lf 3178857)) (node (lf 119859250954395) (lf 4161241136) (lf 135255903977638) (lf 12080021534))) (node (node (node (lf 1089541) (lf 1597547) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 5436465167) (lf 8523833435)) (node (lf 114910844690577) (lf 1466419) (lf 1794139) (lf 3326231)) (node (lf 47830433718279) (lf 16845889723) (lf 69825364418591) (lf 3309947)) (node (lf 423372451913875470) (lf 55531042021381) (lf 68726792429645) (lf 12214255651))) (node (node (node (lf 1105927) (lf 15772336214) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 1712335) (lf 68726725247036)) (node (lf 14161240211) (lf 32988906012708) (lf 68725987057755) (lf 3211569)) (node (lf 118209782161559) (lf 68723570810909) (lf 53332690051153) (lf 10200834072)) (node (lf 1859747) (lf 1695943) (lf 1958095) (lf 1335403))) (node (node (node (lf 7305658333200028598407) (lf 139654889193596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 14430150867) (lf 140203773386943)) (node (lf 46732801187861) (lf 34088551858198) (lf 139103053766869) (lf 3244363)) (node (lf 101715094446217) (lf 4228309039) (lf 13060772240729089523746) (lf 10469269532)) (node (lf 6641602578041397330052) (lf 630851) (lf 140753462198448) (lf 138549740404776)))) (node (node (node (node (lf 548883) (lf 138550679928886) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 14027432133) (lf 1728691)) (node (lf 11342651529) (lf 3288719377) (lf 51682885648454) (lf 3350935)) (node (lf 117110136348821) (lf 101717040758936) (lf 53332690034719) (lf 3178861)) (node (lf 51131384569877) (lf 491568) (lf 1108016365385072806) (lf 14227767326))) (node (node (node (lf 2483200005) (lf 17046683715) (lf 2483200005) (lf 2483200005)) (lf 828759099802173576) (lf 14027448519) (lf 16980599003)) (node (lf 1204243) (lf 3959873587) (lf 6376087635) (lf 3178789)) (node (lf 47832446984211) (lf 1548349) (lf 105785658223678075989245982) (lf 9663922192)) (node (lf 123705863938193) (lf 13758931077) (lf 16980484325) (lf 1335363))) (node (node (node (lf 4764803079) (lf 15033262176) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 1712333) (lf 1153060609606910140)) (node (lf 29138736029715) (lf 103916265447589) (lf 68725987057749) (lf 3277117)) (node (lf 963853893275631750) (lf 139100906021021) (lf 6510313552) (lf 100065759117336)) (node (lf 55528894308389) (lf 1630343) (lf 16040714415) (lf 17046683683))) (node (node (lf 13745036271621) (lf 4228259887) (lf 14430134419) (lf 9445881521099197104318)) (node (lf 83418980840614172431630340) (lf 105015777091751) (lf 139103322218709) (lf 3178833)) (node (lf 828750302635278484) (lf 8523341871) (lf 7315693637) (lf 100066027552796)) (node (lf 30239724216359) (lf 745539) (lf 140753327751344) (lf 13087703092)))) (node (node (node (node (lf 1335429) (lf 14362001475) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 15906480325) (lf 17114783927)) (node (lf 918828891648401540) (lf 11215841098488869093392) (lf 423386199232135190) (lf 3211535)) (node (lf 1237015) (lf 4094124059) (lf 69825498701903) (lf 3211631)) (node (lf 121508719763613) (lf 680003) (lf 909419) (lf 876574))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 876591) (lf 16040714439) (lf 16846119099)) (node (lf 5570224147) (lf 12550840499) (lf 14967070931) (lf 3309863)) (node (lf 47832446984199) (lf 68723570860085) (lf 140202833862871) (lf 116557896908816)) (node (lf 1335331) (lf 125908377247941) (lf 16980484269) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 15301697636) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 1712273) (lf 2089087)) (node (lf 15944596496389) (lf 846777897163571364) (lf 68725987057693) (lf 3227973)) (node (lf 1677901844) (lf 139100905906333) (lf 141302345490593) (lf 117657945423896)) (node (lf 99517413531813) (lf 14027382981) (lf 16040960209) (lf 11274838056))) (node (node (lf 84122371432583) (lf 3154436111) (lf 51132995510293) (lf 141304359002337)) (node (lf 117108257235091) (lf 7010591510958326464662) (lf 139103322218653) (lf 3342685)) (node (lf 1269787) (lf 69823216672799) (lf 130307497435301) (lf 117658213859356)) (node (lf 11745435815) (lf 1679555) (lf 811059) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 11745419399) (lf 1053962173398220994) (lf 2023635)) (node (lf 9731907717) (lf 16040468655) (lf 50583239688212) (lf 3187075)) (node (lf 99516339658901) (lf 9076653868811560468630) (lf 8265136760400524181660) (lf 3195235)) (node (lf 120409073885339) (lf 139650796044462) (lf 129757741613220) (lf 286750))) (node (node (node (lf 1335443) (lf 15302418532) (lf 1335443) (lf 1335443)) (lf 101716168335497) (lf 5436465223) (lf 8523849851)) (node (lf 44533509398543) (lf 11879686289) (lf 1108003719927611542) (lf 3326229)) (node (lf 30238650343447) (lf 12685107379) (lf 69825364451359) (lf 3187075)) (node (lf 52231030431767) (lf 1859779) (lf 1925347) (lf 11275624488))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 53331750395921) (lf 68727664902236)) (node (lf 10403111059) (lf 1482805) (lf 9224371956933029675162) (lf 3309867)) (node (lf 118207768879251) (lf 8389107757) (lf 1144037465621479630) (lf 139647641436176)) (node (lf 1351843) (lf 47834057990151) (lf 1957999) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 16913358972) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 5704933395) (lf 69826371108926)) (node (lf 46732801155093) (lf 1499191) (lf 123709890978005) (lf 3342663)) (node (lf 101715094462601) (lf 4228341815) (lf 1153045214564843680) (lf 138548666662936)) (node (lf 125905424130181) (lf 13289160840) (lf 17248919761) (lf 125355600674856)))) (node (node (node (node (lf 286727) (lf 125356540198966) (lf 286727) (lf 286727)) (lf 26940786663461) (lf 6241755205) (lf 2056371)) (node (lf 92919001391241) (lf 16040583343) (lf 990909030104334484) (lf 3260675)) (node (lf 117110136316053) (lf 101716973658265) (lf 1826911) (lf 3211625)) (node (lf 981886983818403986) (lf 4161241136) (lf 130857051930790) (lf 12214255646))) (node (node (node (lf 1409359877) (lf 1925315) (lf 1409359877) (lf 1409359877)) (lf 828759099802173604) (lf 6375989319) (lf 8523833403)) (node (lf 7674638247921714299016) (lf 3691421747) (lf 6376104027) (lf 3244315)) (node (lf 47832447000599) (lf 12550824091) (lf 69825364353055) (lf 3342715)) (node (lf 423372451913842702) (lf 11953940561512599404548) (lf 68726792429613) (lf 12215148598))) (node (node (node (lf 1006706695) (lf 138552827412566) (lf 1006706695) (lf 1006706695)) (lf 1925295) (lf 15101206735) (lf 141304224522429)) (node (lf 7748434236364146507923) (lf 32988906012692) (lf 53332555816989) (lf 3309873)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 53332622934096) (lf 10939990040)) (node (lf 1351717) (lf 13893165191) (lf 1958063) (lf 1925283))) (node (node (lf 1122313) (lf 15906349229) (lf 14698586323) (lf 9445881521099734106334)) (node (lf 46732801122309) (lf 30239925518358) (lf 121510733455517) (lf 3260747)) (node (lf 101715631349897) (lf 4228309023) (lf 1876195) (lf 10940022812)) (node (lf 8412490009117514285188) (lf 745549) (lf 130857723101360) (lf 139649252048936)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650191573046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288670245) (lf 14832771277) (lf 1126035161941164210)) (node (lf 9887797121270329483268) (lf 3288703017) (lf 51682885648406) (lf 3178761)) (node (lf 117110136283269) (lf 101716906541208) (lf 53332690001999) (lf 3244397)) (node (lf 414347110381682700) (lf 1597507) (lf 827433) (lf 14362001438))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (lf 828759099802157192) (lf 14966989007) (lf 16980598971)) (node (lf 1543675923) (lf 3691405331) (lf 14967087323) (lf 3227941)) (node (lf 30238650327047) (lf 4094124085) (lf 123710025195735) (lf 9663963152)) (node (lf 123705863905425) (lf 15369674949) (lf 15906676941) (lf 1597603))) (node (node (node (lf 2617434119) (lf 15772418144) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 15101206733) (lf 1153060609606779068)) (node (lf 46730922074131) (lf 103916265447573) (lf 53332555767837) (lf 3277119)) (node (lf 963870385950048390) (lf 103915996946589) (lf 141302345490653) (lf 10201096216)) (node (lf 55528894341157) (lf 14430101703) (lf 17114718415) (lf 17046986878))) (node (node (lf 22541666164741) (lf 3288719375) (lf 14698569875) (lf 9445881518900173848766)) (node (lf 83418980840616371454885892) (lf 101717107859607) (lf 123709890928797) (lf 3293521)) (node (lf 828746454143238280) (lf 8523341855) (lf 6778560549) (lf 10469531676)) (node (lf 30239321546759) (lf 876635) (lf 1007715) (lf 116560312827956)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 13758931085) (lf 2023639)) (node (lf 1171471) (lf 11879702697) (lf 122609976533143) (lf 3178773)) (node (lf 17044108140563) (lf 8254890043) (lf 53332689936415) (lf 3285391)) (node (lf 8117288054694580748428) (lf 811075) (lf 876643) (lf 1925150))) (node (node (node (lf 11074084997) (lf 14227955796) (lf 11074084997) (lf 11074084997)) (lf 483363) (lf 16040845519) (lf 9372081034554964132026)) (node (lf 10134659219) (lf 12148170899) (lf 16846151899) (lf 3162411)) (node (lf 84022336846697872777953286) (lf 4094074925) (lf 140202833862863) (lf 117657408552976)) (node (lf 303139) (lf 125907840311429) (lf 15906480301) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 15772450916) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 15101206673) (lf 69827243532351)) (node (lf 29139004497941) (lf 846777897163571348) (lf 68725718556749) (lf 3293509)) (node (lf 13745371906056) (lf 851282596235411612) (lf 141302345474209) (lf 123155503644696)) (node (lf 95119098552453) (lf 13356277897) (lf 16040960177) (lf 13087604776))) (node (node (lf 9731907719) (lf 7449468967) (lf 50583239802948) (lf 17249067233)) (node (lf 99516339626131) (lf 9076653869361651925158) (lf 139103053717709) (lf 3211615)) (node (lf 10404368998033204142098) (lf 96114251522628260181950494) (lf 129757741859012) (lf 123155772080156)) (node (lf 100616656707719) (lf 1794253) (lf 679987) (lf 12080472116))))) (node (node (node (node (node (lf 286725) (lf 116560447045686) (lf 286725) (lf 286725)) (lf 12282290311) (lf 5436448837) (lf 2023603)) (node (lf 92919001325701) (lf 12819226791) (lf 120960574963908) (lf 3195139)) (node (lf 117108525703317) (lf 101717107974313) (lf 9298167940976811344028) (lf 3228003)) (node (lf 102265051635858) (lf 139650796011694) (lf 16577519783) (lf 1335326))) (node (node (node (lf 1597587) (lf 876611) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 6376005711) (lf 8389615707)) (node (lf 44533509398537) (lf 11879653521) (lf 1108007568553853078) (lf 3211543)) (node (lf 47830836387863) (lf 12685107355) (lf 69825364418639) (lf 3195259)) (node (lf 279240221072211982) (lf 1613893) (lf 2056427) (lf 12080021539))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 1513254010252525584) (lf 68727664902204)) (node (lf 14161207443) (lf 29140480991253) (lf 1810525) (lf 3326251)) (node (lf 100615582834823) (lf 8389107741) (lf 1144036915530088654) (lf 85772107743256)) (node (lf 1368227) (lf 1468216364241534982) (lf 1648378493627121710) (lf 876579))) (node (node (node (lf 13355901063) (lf 17046683755) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 6107619411) (lf 141304358985951)) (node (lf 29139004465157) (lf 34638307680279) (lf 139103322218715) (lf 3162443)) (node (lf 88520954912905) (lf 4228341791) (lf 1153045214430625952) (lf 139648178307096)) (node (lf 125906229502117) (lf 13960265864) (lf 17248690353) (lf 11275165736)))) (node (node (node (node (lf 548871) (lf 12214689846) (lf 548871) (lf 548871)) (lf 26940786663433) (lf 7315497029) (lf 1859795)) (node (lf 10268844169) (lf 1450033) (lf 120960574849172) (lf 3293443)) (node (lf 99516339626117) (lf 101717040857256) (lf 53332690034775) (lf 3228009)) (node (lf 119859250946194) (lf 507964) (lf 135255098441894) (lf 548894))) (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 7449731143) (lf 114248139091603012690067514)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 6241869907) (lf 3277083)) (node (lf 30238650327059) (lf 16845856923) (lf 105784551419033653416149022) (lf 83572547584016)) (node (lf 88521223381137) (lf 14295867589) (lf 13429720636300764741676) (lf 548899))) (node (node (node (lf 1543577607) (lf 139652339056726) (lf 1543577607) (lf 1543577607)) (lf 1532067) (lf 14027448465) (lf 139104127525053)) (node (lf 1220629) (lf 29140413874196) (lf 68725718605909) (lf 3277107)) (node (lf 118209782145159) (lf 103916399665309) (lf 6510329948) (lf 92369177608216)) (node (lf 29140078370853) (lf 1761479) (lf 17114718415) (lf 16912449571))) (node (node (lf 13745036271623) (lf 1433647) (lf 14295916691) (lf 9445881521099734106302)) (node (lf 83417800140907063963435012) (lf 34088551759894) (lf 139103053766813) (lf 3293515)) (node (lf 6789122479188201341064) (lf 8523341879) (lf 1876069) (lf 92369446043676)) (node (lf 8412526040113556504708) (lf 647235) (lf 1153052362329948336) (lf 100067638165556)))) (node (node (node (node (lf 1106053) (lf 14227767363) (lf 1106053) (lf 1106053)) (lf 3288670217) (lf 15906513101) (lf 2089207)) (node (lf 86321394720901) (lf 3288702993) (lf 47834259308566) (lf 3211529)) (node (lf 6641530511650192507012) (lf 4228358203) (lf 69825498701911) (lf 3309933)) (node (lf 88521223397517) (lf 565315) (lf 24160010280) (lf 15033171998))) (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 16040730831) (lf 17114816731)) (node (lf 3422724115) (lf 92484965266054652776169490) (lf 16846135515) (lf 3309861)) (node (lf 47830836371463) (lf 4094124061) (lf 140202833862875) (lf 98965710602256)) (node (lf 88521156264080) (lf 14295801989) (lf 15906676909) (lf 14227767331))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1843409) (lf 1139548160517701820)) (node (lf 29139004465171) (lf 101716973625493) (lf 68725987057741) (lf 3350935)) (node (lf 1253401) (lf 139100905971885) (lf 123710025212065) (lf 13087473688)) (node (lf 55528894275589) (lf 118211393151111) (lf 17114718383) (lf 98967321215016))) (node (node (lf 22541666230281) (lf 7449485359) (lf 8043744303020015894674) (lf 9408965512754617893054)) (node (lf 86321931657363) (lf 100617327796375) (lf 139103322218701) (lf 3277149)) (node (lf 828750302635278472) (lf 69823216705591) (lf 59930162274341) (lf 13087506460)) (node (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 1007699) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 15906611405) (lf 2023607)) (node (lf 9961593105863934074886) (lf 11879702673) (lf 1108007568553951430) (lf 3227925)) (node (lf 30238247673875) (lf 4228341811) (lf 69825498701855) (lf 3309935)) (node (lf 8117414157133615939732) (lf 1614019) (lf 1007723) (lf 16912449566))) (node (node (node (lf 13221568645) (lf 15772319828) (lf 13221568645) (lf 13221568645)) (lf 876603) (lf 8781650092566125265038) (lf 2072701)) (node (lf 10403094675) (lf 12550856883) (lf 14967070875) (lf 3195179)) (node (lf 84023517438318590189256710) (lf 4094074909) (lf 140202699612375) (lf 123154966773776)) (node (lf 319523) (lf 125908377182341) (lf 139104127590605) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 138553766936676) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 1728595) (lf 69827176546398)) (node (lf 46731190542357) (lf 828761849185206420) (lf 68725718556701) (lf 3211591)) (node (lf 1677901832) (lf 1135011022429913260) (lf 1153045214564942032) (lf 125354526933016)) (node (lf 125905692598437) (lf 13960265924) (lf 17248936145) (lf 116559507521576))) (node (node (lf 92919001325703) (lf 7449600047) (lf 50583239802900) (lf 17249050849)) (node (lf 117108525670547) (lf 9076653869361651925142) (lf 121510330736797) (lf 3293535)) (node (lf 10404369013426366930962) (lf 140200551866551) (lf 129757741858980) (lf 125354795368476)) (node (lf 12282306727) (lf 1695939) (lf 67076786634802) (lf 138550545711156))))) (node (node (node (node (node (lf 548869) (lf 117659958689846) (lf 548869) (lf 548869)) (lf 6715398561535624495238) (lf 6241787981) (lf 2056419)) (node (lf 10268778629) (lf 11745419407) (lf 120960574963860) (lf 3227907)) (node (lf 99516071190661) (lf 101717107974297) (lf 9298167940976811278492) (lf 3342691)) (node (lf 119857237680274) (lf 4228358193) (lf 135255903977670) (lf 11274616862))) (node (node (node (lf 873787397950718084) (lf 1925187) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168319113) (lf 7449747535) (lf 8389615675)) (node (lf 97317584773257) (lf 797232803100295312) (lf 9076798001593970114710) (lf 3277079)) (node (lf 30238247673863) (lf 16845873339) (lf 52232641437727) (lf 3219847)) (node (lf 423372451913875478) (lf 55531042086981) (lf 1941613) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 15101206735) (lf 68727664771132)) (node (lf 12013756563) (lf 33538661720085) (lf 53332555817045) (lf 3178801)) (node (lf 118207768879239) (lf 68723570810925) (lf 1843297) (lf 10200793112)) (node (lf 1466531) (lf 14430101703) (lf 2089199) (lf 1925155))) (node (node (node (lf 13356032135) (lf 17047576702) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 5839151123) (lf 141304358756543)) (node (lf 46731190509573) (lf 34088551858214) (lf 123709890977949) (lf 3195211)) (node (lf 101715631349909) (lf 8523341883) (lf 1859683) (lf 10469228572)) (node (lf 125906229436549) (lf 13960249480) (lf 140753462198480) (lf 15771959336)))) (node (node (node (node (lf 286739) (lf 15772074038) (lf 286739) (lf 286739)) (lf 3288670247) (lf 7315628109) (lf 1859763)) (node (lf 11342585993) (lf 3288719401) (lf 1761367) (lf 3326211)) (node (lf 117108525670533) (lf 101717040857240) (lf 69825498701915) (lf 3342697)) (node (lf 1286173) (lf 507952) (lf 135255903748262) (lf 1597470))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 828755251310133384) (lf 7449862223) (lf 17114833147)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 8255152219) (lf 3293467)) (node (lf 47830836371475) (lf 9224227824150620029082) (lf 105785658228184424664121374) (lf 85771570872336)) (node (lf 123705863938201) (lf 15369609413) (lf 13429788191944845393964) (lf 1597475))) (node (node (node (lf 2617319431) (lf 125359358771296) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 15101206733) (lf 1153060609606910172)) (node (lf 15944596496403) (lf 32988905898004) (lf 53332555767885) (lf 3309875)) (node (lf 819738705199775878) (lf 139100906021045) (lf 6510329936) (lf 98966247473176)) (node (lf 29139809902597) (lf 14430036103) (lf 17114718383) (lf 16912769148))) (node (node (lf 22541666164743) (lf 3288719399) (lf 14698602707) (lf 9445881521099733975230)) (node (lf 83418980732527781374738436) (lf 101717107957927) (lf 123709890928845) (lf 3342667)) (node (lf 720660063086346376) (lf 4228243487) (lf 6778806341) (lf 98966515908636)) (node (lf 1368103) (lf 745551) (lf 140753461969072) (lf 12080144436)))) (node (node (node (node (lf 1204357) (lf 14228676692) (lf 1204357) (lf 1204357)) (lf 216195324652584968) (lf 14832738501) (lf 17114783959)) (node (lf 112710479093893) (lf 3288670225) (lf 51682885550102) (lf 3293453)) (node (lf 7822230220957683957892) (lf 4094124083) (lf 53332690001951) (lf 3342701)) (node (lf 103914654638235) (lf 581699) (lf 893035) (lf 15301640222))) (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 483375) (lf 14966972615) (lf 17114816699)) (node (lf 3422740499) (lf 12282405043) (lf 14832853147) (lf 3211559)) (node (lf 47832447049751) (lf 8389107771) (lf 123710025162959) (lf 9664225296)) (node (lf 123156108116112) (lf 15369543813) (lf 16980484301) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 139653010145376) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 15101206673) (lf 1153060608667254972)) (node (lf 46732801122323) (lf 103915996881045) (lf 53332555702301) (lf 3178821)) (node (lf 13745439023113) (lf 139100905971869) (lf 123710025113761) (lf 116558433779736)) (node (lf 88255274378863047984037892) (lf 14430036103) (lf 17248936173) (lf 100066832859176))) (node (node (lf 9740061023700435124228) (lf 4228243495) (lf 1744981) (lf 17249067261)) (node (lf 99516071190675) (lf 105015642742935) (lf 123709890863261) (lf 3293533)) (node (lf 828750302635262088) (lf 69823216705567) (lf 486444291670442020) (lf 116558702215196)) (node (lf 100617059377319) (lf 1695949) (lf 1007667) (lf 123157382692916)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 8707854109071898083468) (lf 16577650871)) (node (lf 113261375774854) (lf 97318390276241) (lf 999917328870719638) (lf 3277077)) (node (lf 47830433718291) (lf 4501284810151336230938) (lf 69825364451415) (lf 3342703)) (node (lf 8117414155484147122316) (lf 1630403) (lf 1941739) (lf 17046683678))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 1712209) (lf 68727732019293)) (node (lf 12013707411) (lf 12282388627) (lf 14698569883) (lf 3244331)) (node (lf 84023517546408279781031942) (lf 8389107765) (lf 140202699579599) (lf 125353990062096)) (node (lf 417827) (lf 8412670172895966150788) (lf 139104127590573) (lf 15033720928))) (node (node (node (lf 10134610055) (lf 139653278580836) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 5839167571) (lf 69827176546366)) (node (lf 29138736029701) (lf 846776247694688404) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 1677885448) (lf 1135011022429847708) (lf 1013431976714698912) (lf 10201423896)) (node (lf 99517145063557) (lf 114362498449544) (lf 17248936113) (lf 117659019165736))) (node (node (lf 10268778631) (lf 11879702695) (lf 46734747664404) (lf 141304291885280)) (node (lf 117110136283283) (lf 9076626847213796245654) (lf 139103053717661) (lf 3318163)) (node (lf 102814874558611) (lf 140200551833775) (lf 125909249589412) (lf 138548935098396)) (node (lf 11342766215) (lf 1925327) (lf 2056439) (lf 139650057355316))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe32316c59d0c59 0x1814180486b86d6 0xadc17e42f985f2 0x21b631186608603) (w 0x117c249486f86f2 0x190c2fa847a90e3 0x21d62fa866090e7 0x125a43bc41b0131)) (q (w 0x38c16548798a2e 0x127243ec2ab10f7 0x56243fc6170a7e 0x105c0cf488181c6) (w 0x183c2c448838836 0x4ac0ac48858c0a 0x180c304866a910f 0x684192818c9113))) (q (q (w 0x17dc174488b8336 0x124a447c661111b 0x182424348918bf6 0xba244ac64f1127) (w 0x226609b88978556 0x11f244dc62f0c9d 0x185c250489d88be 0x22863118646913f)) (q (w 0x89e16f822705b5 0x124a451c1370929 0x229622f81370a52 0x127e24f86030949) (w 0x1222252c537078e 0xb2a453c113076a 0x22ae19e88a981b6 0x1fe243cc12510f1)))) (q (q (q (w 0x20e2456c7fd0b62 0x121a457c83f0b62 0x1c9c37348b18216 0x22d631786529167) (w 0x15ea45bc45f0921 0x7f42c648b98b62 0x163245dc3cd0c36 0x22ec3a648bd879a)) (q (w 0x128a45dc7510eb2 0x17d432e48bf879a 0x230e1d684849183 0x127a462c62f0ca1) (w 0xdb433048c7879e 0x232e33c88b49193 0xb6a352c6a50275 0xeb424648cd8c0a))) (q (q (w 0x234622a8564919f 0x2012469c2ab0599 0x195a46ac7ed0216 0x42c42048d78b62) (w 0x1bfc37648d98ffe 0x236e11f83f50d86 0xb6a46ec1fb05fd 0x238607f88df8576)) (q (w 0x194a471c3cf004d 0x1a4436248e58662 0x11a424346c5847e 0x23a630c82fc91cf) (w 0x1242475c067045d 0x7ec17c48ed90ea 0x23c61ab865291df 0xe3a479c633049d))))) (q (q (q (q (w 0x13fc24348f586c2 0x1f5418487ec91ef 0xc2c18387d691f3 0xc243b848f991f2) (w 0x10441f248fb8eda 0x1a4435448fd87c6 0x97c127413b8276 0x23fe2db86568d53)) (q (w 0xf3c25149018a02 0x13f407e848c9207 0x14542a74905875a 0x242615f8026920f) (w 0x242e0fe861d0b1d 0x93a486c35705b5 0xe7c471490f86fa 0x15662ac865291c7))) (q (q (w 0x8ba488c1af0f29 0x11fa489c1c3038a 0x14cc463491588be 0x24663148660922f) (w 0xbfa48dc5b10bcd 0x157248ec6030c22 0x186417f491f89ea 0x248e2fd847e9243)) (q (w 0x8c2361c6c3047d 0x13e4478492583fe 0xf4448482fe924f 0x8ca484c1fd0c3a) (w 0xa842f849298542 0x21d4249492b8b72 0x1e143c78026925b 0x1e4c0a381430f1f)))) (q (q (q (w 0x24c630f82fe925f 0x9a486c2b71219 0x20cc40981450282 0x24d625a86129267) (w 0xf9a49bc4fd119d 0x1cc249cc43f00d6 0x199431d493b852e 0x12ee12582490976)) (q (w 0x5da31dc36d05cd 0xdac3c846658202 0x24fe1d9857e927b 0xf9a4a0c6390c25) (w 0x25161d6894388a2 0x15324a3c5fb0595 0x22cc38c49498a2a 0xdc44a5c5c507ea))) (q (q (w 0x253e2628484929b 0xe3a4a8c3450721 0xdcc3a3495386e6 0x255e317866a92ab) (w 0x1afc4acc7210d0d 0xd54127495b8026 0x2564374495d869e 0xb224acc3f50026)) (q (w 0x1c84374495f8556 0x258e28a849092c3 0xe3a2dec5bd0af5 0xaac173496586da) (w 0xd441ac824e92cf 0x27e143809e86a3 0x32a347c6910d1d 0x18d430946918576)))))) (q (q (q (q (q (w 0x25ae15e861292d3 0x25b623d83a50af5 0x93a46fc0fb11bd 0x434486496f857a) (w 0x25ce311864292e3 0x184a4bac36d12cd 0x3a423e49778c62 0xcfc165497989a6)) (q (w 0x16ec201497b8556 0xe7c2f785e90862 0x17bc13185e692fb 0x26062f385c112ff) (w 0x260e13f821f040d 0x125a4c2c637049d 0x4940ae49878256 0x262e06e876e9313))) (q (q (w 0x4a4c6c43f0aa1 0x11f2343c6890d0e 0x191a344c2cd0bf6 0x14743c4498f867e) (w 0x22da4c9c54d1323 0x1d40ae49958a2a 0x25024ccc743132f 0x1b1438f499b88de)) (q (w 0x267e2068642933b 0xbf24d0c28d071d 0x268e0e2820112de 0xb624d2c0cd0905) (w 0xca430949a7856e 0x71412789a3057a 0x7e412749a98402 0x26b61b0865e9357)))) (q (q (q (w 0x8fa4d7c0e311a5 0x169c321495b92b6 0x38c2fb82ca9363 0x1f544c7c98f067e) (w 0x26d6268898e9367 0x190a35fc6bf047d 0xfd24dbc47d0bea 0xd3412746e98dd2)) (q (w 0x17d4323434d86a6 0xb7a4dcc47b06a7 0x26ee1ab88f10c16 0x120a4dec06b02bd) (w 0x99416d49bf89a6 0x270e07182cc9383 0x23224c5c0e31315 0x15f24e2c63b0bee))) (q (q (w 0x48c17649c78b7e 0x272e2fb86609393 0x1a0400949cd8c76 0xde44e446818d06) (w 0x2726269847c8d07 0x1e724e7c36b0f39 0x134c2a649d1824a 0x275608c849693a7)) (q (w 0x270a4c2c5a51309 0x11ea4ebc1bb037e 0x49c0ae49d9874a 0x27761b9879293b7) (w 0xbb24efc3730f11 0x18bc33649e186d6 0x260e0e2898293c7 0x1e2a4f2c4d30ee1))))) (q (q (q (q (w 0xd9c4ce49e7824a 0x1974330827d0b8a 0x27a615582ea933b 0xbaa4f5c3ad07cd) (w 0x15fa4f6c4950bf6 0x17ec24a49ef877a 0x27ce19f864493e3 0x191a4fac0df02bd)) (q (w 0x27e616589f78bee 0xbf24fdc5170f39 0xef424649fd8552 0x28064c4879c93ff) (w 0x280e3ef85150fd5 0x259a502c0e90595 0xcfc1644a0786d6 0x282e1b986609413))) (q (q (w 0x184a506c4690941 0x184a507c32d0656 0x22cc37d44bb8976 0x14c629888b387ea) (w 0xe42508c09102ed 0x17d42484a13852e 0x285e132835e942b 0x145450cc6231191)) (q (w 0x287619f83909437 0x1e5250fc3af0af5 0x11a42444a2186d6 0x282e2948a0a9447) (w 0x28962f784150bd1 0x289e011801f02a1 0x2272514c0dd0ee1 0x97c16c4a2b89ba)))) (q (q (q (w 0x28b613186510c16 0xe0a517c4dd08f9 0x542518c241048a 0x93a519c017002a) (w 0x14cc24e4a358baa 0x11c42514a3788de 0x28ee30f814b1473 0x91415c81eb05b1)) (q (w 0x28fe262855c947b 0xb72520c56b0b11 0x290e08381770076 0x1592437c52910dd) (w 0x14dc2b14a45889e 0x21c3324a478896 0x170c1e085908ccb 0x21a4294879c9493))) (q (q (w 0xe40b84a4b9096 0xc8450b4a4d82ea 0xb8250bc2dd05b6 0x80417d4a4f8206) (w 0x294e2e1858694a3 0xa1417b8063040d 0x295e2d8865094ab 0x1632354c2810d51)) (q (w 0x42c2444a5980ba 0x297630782d894b7 0x164252fc60f05b9 0x11542f74a618c36) (w 0x1a3e347801294c7 0x127a532c6150b11 0x186c2c64a678a72 0x81417f4a698ad6))))))) (q (q (q (q (q (q (w 0x29b6190838294d7 0xb72487c37f121d 0xa2417d4a6f83ce 0x1864317837f0cda) (w 0xc0414282fe94e3 0x18745284a73856e 0x29d630e830094a3 0xc061808a7314d9)) (q (w 0xb72536c3d107c9 0x14e444f49c19382 0x5c00a815294e7 0x156e2ad817682a7) (w 0xb6a53bc6231415 0x2572180c2b70602 0xf92538c2b714e2 0x13c42434a7988aa))) (q (q (w 0x287e2d98a1e94f7 0x28ba529c3c114a5 0x15ac2c34a7d81d2 0x2a0601e848894ff) (w 0x29e2541c6230cbd 0x173c4c24a8587a2 0x1b62543c6730cde 0x1b661d583f512c2)) (q (w 0x25863ce81371021 0x160632786070b01 0x19c633885ff0ce5 0x19ce01f826703d5) (w 0x27a43bc04110ed 0x71452a409f80c2 0x19ce0e1867294ab 0xefa23ac3a108e9)))) (q (q (q (w 0x71410343bf873a 0x17062cf85c0840f 0x7a20f5c1c303d5 0x70c0f641e98386) (w 0x1aa60e186a883db 0x16b22d7c5970b5d 0x6f40fa45ad8b2e 0xad60df82b483eb)) (q (w 0xf121d5c3950755 0x16642e243c5872e 0x15a62cd85688b8b 0x24920ebc1bb03ad) (w 0x1f4c49949258102 0x2a2609b89e09267 0x268a516c3551459 0x91c4be49a38c3a))) (q (q (w 0x28f61268a3c92fb 0x26a2484c39f1211 0x1a3400949a98c3a 0x1a1634280128d1b) (w 0x8fa009c68b0025 0x1af411f468b8d76 0x8fe360823e8d77 0xad235ec6cd0569)) (q (w 0x1b941fa42b58d9e 0x1b3637383f48d83 0xfd2367c6eb07e9 0x1bbc1fa46e58dda) (w 0x1b9e382856887eb 0x15a2375c7070ad1 0x1cac31645698e06 0x1bbe392862c8ddb))))) (q (q (q (q (w 0x1a2a316c7290c59 0x1c8c360468b8e46 0x1a1639386848d83 0x1b3235dc7270d75) (w 0x1c9c2b446cd8e4e 0x1bbe39386ee8ad3 0x1aca34ec7210d39 0x1c8436f46b38e42)) (q (w 0x1c0e390870c8dbf 0x4a373c7210dcd 0x1c6c11f40138e36 0x1b3e38d86ce847f) (w 0x1a8234bc6ff0d2d 0x1bfc35746a18dfe 0x1b6e37f86da8d5f 0x1bca370c6ff0dc1))) (q (q (w 0x1bfc37b46f38dfe 0x1bf637f86fc8def 0x1b92346c6ff0d19 0x1b5435146e58dfe) (w 0x1b5641580268d47 0x9a1fec3fd004d 0xe7401343a18742 0x1bfe3d78026873b)) (q (w 0x9a382c829004d 0xe7c01343938726 0xe8e1d18026873f 0x9a1fcc3f9004d) (w 0x1f6c01344018802 0x1c3641180268e0f 0x9a38dc817004d 0x20cc0134721905e)))) (q (q (q (w 0x1c9640d80268e47 0x9a393c803004d 0x207c01347298eaa 0x1d563f880268e57) (w 0x100a013c775004d 0x1ecc2014025804a 0x6e00d84028eeb 0x1dd2010c0210805)) (q (w 0x1f2c36a44038f96 0x1bfe0dc86fe8dab 0xe4a382c7c90e09 0x7241d143938f62) (w 0x1bae0e086ea8747 0x1b9a2b4c1c10ad1 0x1e8c38346e78382 0x1c363e1870c8e0f))) (q (q (w 0x1c8238dc7b70e35 0x1f4c39147218f9e 0x1c963dd87248e47 0x1ca2393c7ab0e4d) (w 0x1efc39547298e96 0x1d563d387548e57 0xbe2013c76b004d 0x6c1d047759346)) (q (w 0x22242e687af8042 0x14ec3d747b388da 0x11ac2cf85b70f66 0x13c4243889508da) (w 0x1ece03f8a848f5f 0x123423683b50741 0x1dfa3e5c4f1090e 0x256a3edc33d067e)))))) (q (q (q (q (q (w 0x73c3f8c2af055a 0xf9a401c2cf0596 0x206e22a88178766 0xb744e0803b03d5) (w 0x11541db83e6903f 0x5140a0839c9047 0xdac09b82e89053 0x20be30e858c9057)) (q (w 0xa841ad483383fa 0x195c32785f10c66 0x114c2f348958b62 0x14ec01049a38b66) (w 0x9ac3294a8b8a6a 0x8bc12f81ec951b 0x2262547c1ff124a 0x243c474489986f2))) (q (q (w 0x2a4e1b9838c9523 0x2a5607c81090e0d 0x17a254bc33d1525 0x14843724a998b8e) (w 0xdac4094a9b8a4e 0xaac4154a9d86e6 0x20a41cf83e2953f 0xb72550c141028a)) (q (w 0x2a9615b8aa383be 0x2a9e19f83450edd 0x2aa648e81fb0741 0x14ec555c44b0ab9) (w 0x2abe236839c955b 0x2212558c48d1162 0xd144354ab38b8e 0x5140a08754956b)))) (q (q (q (w 0x2ae60fe8588956f 0x18642b58abb8b8e 0x2afe262854c957b 0x18842c885c30cbd) (w 0x18ac4644ac18c0e 0x2b0e02182d89193 0x256251eca3d0572 0xb2a4acc46308c2)) (q (w 0x98c4794ac59246 0x19ba479c6570ca6 0x28f416d4ac78c5e 0x4743434a3d8572) (w 0x246628789189593 0x57a565c0fb0e35 0x14442a64acd81b2 0x4fc00986a6959f))) (q (q (w 0x2b4615982e8827f 0x131c23d4ad3823a 0x2b5e287854c95ab 0x185c5634ad9898e) (w 0x2b762638ace95b7 0x2b7e069811b02b1 0x194a570c5fb05d1 0x8fc3684ae38c66)) (q (w 0x4c34f434b8696 0x1b462658ad68d3f 0x2b5e1bc851d0cc5 0x2b9607f81130725) (w 0x121a573c36b0f19 0x2bae27f8ae98222 0x21fa576c41d0ca5 0x13ec4614aef878e))))) (q (q (q (q (w 0x2bce089848695e3 0xb9a57ac0cf0d19 0x7cc1754af78bee 0x6c010872295f3) (w 0x20c0574afb90ce 0xddc3304095812a 0x1bc090815c815f 0x2b260938ac886ef)) (q (w 0xba257ec14d0e45 0x13442a84aff8246 0x167432288609603 0x3342434b038b2e) (w 0x2c1e2ce8642960b 0x191a584c2b10bf9 0x9d432f4b0b8c4e 0xe5423d4b0d84e2))) (q (q (w 0x9d43314b0f8732 0xadc1884b1184e2 0x2c32589c2e105be 0x2bde138826f15ee) (w 0x1bc622286c10de1 0x2c5630d83cd0939 0x255a2d7c2570b5d 0x19dc56d4b178cee)) (q (w 0x5340a5872095b7 0x9c413782ec9633 0x2c1e2cb8b069637 0x2c2a58ec2550c91) (w 0x1a7c0794b1f866e 0x1cc070815e81e7 0x120c1d389588d3f 0x17ba590cb0f08fa)))) (q (q (q (w 0x5f40d44b238b8e 0x57408d8684964b 0x10a404e4b2786ee 0x34c06784e09653) (w 0x1ba436786870dea 0xb7c30586529657 0x16bc3628716965b 0x166432e45af8b2e)) (q (w 0x18ac3304b2f8b3a 0xf342c34b3186ce 0xe3259ac5c71667 0x109c32e4b378662) (w 0xe3259cc5190a9e 0x11a45744b3b86ce 0x2cfe023839c967b 0x2d0619b83650719))) (q (q (w 0x1c32592c2731649 0x229c24383cf01fe 0x5625a1c4690946 0x276a5a2c469160a) (w 0x8438649db80de 0x2c725a3c01b004a 0x101423d4b1d84ae 0x2d2e2e386749693)) (q (w 0x163a5a6c469117d 0x122a5a7c6170b8e 0x19825a8c4690222 0x70c59f4b5386c2) (w 0x464285849e967f 0x2d5e28c866096ab 0x197a5acc36f071d 0x13fc3b34b5b8c56)))))))) (q (q (q (q (q (q (q (w 0x2d7e2e6895696bb 0x2d861aa85b91189 0x2d0e5a281191685 0xe7a5a2c6771169) (w 0x10244394b63804a 0x1c542d64b65880a 0x1c7c2e24b678dca 0xddc56f895a96d3)) (q (w 0xa4c1478b410d3e 0x19d452a84a692b7 0x21744ad879696d7 0x21642e385ef0cee) (w 0x256e14688210f82 0x19fc32185a70be1 0x151c31e862309a2 0x153c34c8b2896db))) (q (q (w 0xdcc1bb8b270352 0x67c3cb81790a3a 0x21741ab8b130ce6 0x33406e877d16da) (w 0x256c42f869f02be 0xa5c147873f08b2 0x8240aa828d042a 0x2d0c41c88210f82)) (q (w 0x1532339c5930c36 0xa144ae4b2789a2 0x217433b8b4513c6 0x18345b5850b164e) (w 0x2d3c2e385870c0e 0x186c42d87c30412 0x217c4a987969653 0x20e43398b2916db)))) (q (q (q (w 0x164c1e6861b1686 0x2ca6285854c8ce7 0x1e5a5a1c469093a 0x256c42f854d0a3a) (w 0x1cfc22c8b431072 0x164c1e6861b052e 0x18345948b6a92b7 0x2d3c2e385870c0e)) (q (w 0x256c5b6861b0412 0x164c1e68673098a 0x256e2e385888ce7 0x1b0a594c3371675) (w 0xe3a59dc28f0526 0x8042c44b4386e2 0x19dc5b04b6b8b96 0x2dbe2c9884496db))) (q (q (w 0x8439246738ce6 0x2dc642480250036 0x161a1bdc6d306f5 0xf342e384a70c1a) (w 0x2dce30386748da7 0x2d3c369858714aa 0x1b4e1e6861b0b8e 0x187c1e7814d0945)) (q (w 0x2d84487866e94ab 0x236a337c62f0cee 0x118423d4b619662 0x2dde319865496eb) (w 0x2c525bcc6990139 0xa241274b1588d2 0x181c319858d0b0e 0x2dee32b86530b72))))) (q (q (q (q (w 0xf922edc5db0ca1 0x18cc3284b7d879a 0x2e0621386f096ff 0x1a1a5c1c5cb0b1d) (w 0xdde1bb8adf0d3e 0x1b925c2c021167d 0x1ba25c3c5190a1e 0x163a5c4c5190a1e)) (q (w 0x2b525c5c5c90792 0x9457d4ad588c2 0x170c3314afb90ce 0x2e3e2218550971b) (w 0xb625c8c4d90a99 0x16325c9c1c70386 0x20425cac4a70c1a 0x44c0134b9789a2))) (q (q (w 0xf3c5b14b998222 0xd141c64b63878e 0x2e7607f839e9737 0xf9a5cfc469114d) (w 0xf3424f43b18762 0x2e8e03d83e49743 0x2e9647e83bf07c5 0x81a5ccc0ff1731)) (q (w 0x2e9e2c685870512 0x2ea61f2803d07b9 0x12225d5c3bf07b9 0x2b0c16d4bad81fe) (w 0x134c47887709587 0x53424f4baf898a 0x11c41d04bb1879e 0x2ed6311865c9767)))) (q (q (q (w 0x226a5dbc5cd1301 0xb6a5dcc5b709f6 0x202a5ddc111069a 0x2d625dec7e3060a) (w 0x3745174b598522 0x2efe2b8847a945f 0xba25e0cb0f1029 0x1c525e1c12306d6)) (q (w 0x1c562d683ab0db6 0x2f1623e825d0066 0x2f1e2d483a710e5 0x8c25e4c06b0459) (w 0x171c2f54bcb851a 0x2f3e14a8390979b 0x2d3a5e8c5a70c91 0x12725a7c3cd03fa))) (q (q (w 0x185c59a4bd38a7a 0x278609189e0966b 0x2f561d480e10905 0x141628483fb0a09) (w 0xe32284c3b303d5 0x9241c24bd786da 0x1fc38343818702 0x21c0838176870b)) (q (w 0x2f6e30c89e297b3 0x193a2acc5550ab1 0x142c2484bdd8cfa 0x2f86278848c97bf) (w 0x29aa5f1c5b10c9d 0x16c52c4a6b8c3a 0x2f962d985f094b3 0xe825f3c1490941)))))) (q (q (q (q (q (w 0x145c2a64be980fe 0x2fb609b887097d7 0x2fbe0b8805902ed 0xf82284c3b50a11) (w 0x1b5c1d54bf1887e 0x27040f546d78d02 0x2fd6235848a97e7 0x2fde2da81e50af9)) (q (w 0x15f25fcc5170a9d 0x15ac2bd4bfb8ad6 0x128a5ffc5a717fb 0x14242464c0188d2) (w 0x300e21f85ec8a13 0x1212602c3cd07b9 0xecc2424c0788d2 0x302e28482dc9813))) (q (q (w 0x29ba606c4550be1 0x2c741c84a6f821a 0x11542b14c0f8686 0x12ac258847c9823) (w 0x6f40df82e68963 0x305609584949827 0x69436186af02f9 0x1cdc1c780a1052a)) (q (w 0x1dcc3d681b102ba 0xe641cb8c14982f 0xe64071847e9833 0x15ac3094c1b872a) (w 0x307e15582ca983b 0x1282610c36d1061 0x1142434c238186 0x3740ac4c25890a)))) (q (q (q (w 0x30a626e88a0984f 0x2cfa615c4d1161d 0x30b617082db0576 0x2052617c0db02b1) (w 0xdac1c74c3188fe 0x126629484989867 0xe4a4dfc0dd137d 0x4dc3c64c35817a)) (q (w 0x30de1cc8397092a 0x2c3a61cc51513a5 0x42461a4c3b89ba 0x30f622a855c986b) (w 0x123261fcc191031 0x1e32620c10f076a 0xecc4104c438246 0xb2c19e8772988b))) (q (q (w 0xe4c3f7810f0556 0x311e06680bd15ca 0x19dc610cc210719 0x312632a864f0662) (w 0x8b2623cc47090d 0x93c04481f90536 0x1f640c081830726 0x134c2c981cb0ee6)) (q (w 0x16e44108bc10aee 0x205462485a70b62 0xe5441387b1188e 0x12dc25f84c10736) (w 0x2b9c1c64183905a 0x19f4329833115cf 0x2074625c4b70982 0x121a0c1c82d0306))))) (q (q (q (q (w 0x12dc25f8c4d986a 0x314608c84a0989f 0x2de20c1c1831001 0x6941a186bb0142) (w 0xe345a08b1b02ba 0x20943d683ed071e 0x2de6091836b001a 0x228e1cc83971145)) (q (w 0x6bc629c4550abd 0x12dc25e8c3b0ee6 0x315e1a28c2898ab 0x205262cc1af0ee6) (w 0x1e3262acc4f18aa 0x1d4c5bcc17916f2 0x60c4008c5518b7 0x317661b881898ab))) (q (q (w 0x20545bc8c4f0ea5 0x60c62a881d1856 0x46424a41839002 0x161a627c399072e) (w 0x18542e98c558792 0x318633b865298bf 0x1a8404980f10325 0x1eb459d82970d2e)) (q (w 0xfa40088007104a 0xae415d818a800f 0x1c3ec830b05b6 0x1dcc19e83350fde) (w 0x9545a284c509fe 0x5e41c6838f0662 0x1e61a847702aa 0x24e18581e105c1)))) (q (q (q (w 0x3c630a85c70cd5 0x64e1cc839712c5 0x200234bc33f0719 0xcd43b94c35986e) (w 0x2ac05686bb032a 0x1cdc04e808b0d32 0xfb42a7843f0146 0xa3400688250f5a)) (q (w 0x9cc04d838d04aa 0xdac1c781790352 0xac410782e68137 0xa5c04e86990d76) (w 0x954139809b0fb2 0xfb41c6838f0352 0x5e400688250f5a 0x229c3f7409b86d6))) (q (q (w 0x20b4061833f0726 0xe342348007113e 0x20b2003c78d06d6 0x2f0461584c5168a) (w 0xe341988007102a 0x26c285851d1062 0x1e40e878d06d6 0xe6c1cc831b1611)) (q (w 0x30d40038818813b 0x3132003c1831002 0x25c44540ab88d2 0x209c1c981870036) (w 0x6560d78186812f 0x157a34cc0cd08fd 0x25a584c537088e 0x2c241c981870202))))))) (q (q (q (q (q (q (w 0x2c2630d8b32812f 0xa5c1c74b338ad6 0xdb43ec8737189b 0x5bc4188091011a) (w 0x2f406480c314e6 0x19f42ae4097812e 0x3164227882d0ab2 0x29cc2528831004a)) (q (w 0x3240618325065a 0x25c0d781950312 0x25e41380ab102a 0x4dc1cc83970931) (w 0xe641cb84948157 0x17f437e862c865b 0xdb41b182e50a5e 0x2f0461d8191071a))) (q (q (w 0xe541cc83ed122a 0x124440a83f10736 0x1c04b8c5c85cb 0x308a04bc8010306) (w 0x185c2b181950192 0x1e3445188190a72 0x9400d839287db 0x104c2acc44b0933)) (q (w 0x19ec1f646fd904e 0x228e1a288a087db 0x13c4279882d0ee6 0x1bf41f68831098a) (w 0x20040c18007012e 0xfb62628b0e800f 0x1e04b8007102a 0x128a04bc3b30911)))) (q (q (q (w 0x9a40f446fd8c36 0x308e0488172961f 0x156245fc61b117d 0x2ea45d5455988a6) (w 0x303422a85b71757 0x31665e1878c9877 0x20b4400800718b5 0x27412a85ae98c7)) (q (w 0x1eb41c7838d0aee 0xfa61f4839b072a 0x784127882104da 0xc440e581d906d6) (w 0x5fc16d82df0f1a 0x200441387b106ae 0x5fe06380bd0c7a 0xfa41c782730349))) (q (q (w 0xc440e581e11042 0x48c19282db05be 0x5e43c6818906d6 0x1d4c06380bd1002) (w 0x9ce2b5893e818f 0x1c0c1817f018d 0x3162063cc630c7a 0x31c0bfc7ef0556)) (q (w 0x31e40080070ea6 0x30941f4c469187d 0xc422d7c39309e2 0x319616d82df03be) (w 0xd5c63282b90319 0x11fc06680dd0ee6 0xe541cc8c1b0fde 0x60c2d78753102a))))) (q (q (q (q (w 0x318c40080070ea6 0x2d122d7c0c70726 0xd5c23b8bc1098a 0x1fbc1ca89bf0ee6) (w 0xd2a633c7531836 0x2bdc04e8c6984aa 0xdb4635c38f071a 0x306c4df8c671062)) (q (w 0x18f41ca88250f5a 0x2b946324c678ea6 0x1fbc15588aa98cb 0x62c195832518ca) (w 0x20543a98183031e 0xe4c2d7881d18ce 0x318c4008007018e 0x13fc1f48c46818f))) (q (q (w 0x319c40a80c70ee6 0x1d4c63185af103a 0x17f2003c801000e 0x31e1cd83990c42) (w 0x4040d0803702dd 0x60e055878c806f 0x1222195c2ab15fd 0x1a5a1f4c487082e)) (q (w 0x209c2ac45af86d6 0x1e3454f88188ab3 0x286441848ab8a72 0x22ae28588ab15ff) (w 0xcaa623c36d0cbd 0x14a43c6432b86f2 0x127403284a098c7 0x31b6082818698cf)))) (q (q (q (w 0x15f21eac3d5093d 0x18c2514c6f8b62 0xaac1b682e898e3 0x10cc229802098e7) (w 0x31d62b08565097a 0x1e3263bc3b30af5 0x8457788310a3a 0x121c26284b70a9a)) (q (w 0x31e6234882707d2 0xe3c1c6827918d1 0x2f0c1b581a50562 0x1e3441287ad13c2) (w 0x20546158c271836 0x2064003817918f2 0x1d4c0ac80cd186a 0x11a457842799002))) (q (q (w 0x18cc260818a984f 0x1d4c62182788983 0x41447b42799002 0x5ba634c4691887) (w 0x31e61ca83990d32 0xe6463dc2ab0bf9 0x26c3c64c7d8736 0x51c1e7849f0a16)) (q (w 0x1c61a881904f2 0x11241f3409b9002 0x31fe1e788fc84f3 0x19ca640cc2b1059) (w 0xc940c24c839832 0x306660c8752830b 0x62c1ad84bf1162 0x194c327832504d6)))))) (q (q (q (q (q (w 0xf8a0c5c4f10982 0x60c41844c187a2 0x740c581838cf2 0x26c40e8801000e) (w 0x61600e81848317 0x20c405582e50659 0xe641cb81851196 0x207440a877307da)) (q (w 0x26c40080070316 0x124428585608157 0x13e440e8399072e 0x26c40e80ab035e) (w 0x26c40e88010306 0x61a055c8011832 0x740c34183897a 0x1eb463541859896))) (q (q (w 0x20720c3c36d104a 0x1824633418b8cfa 0x65c32942e58bfe 0xb940c584f90ac2) (w 0x20740558819030a 0x61640080070136 0x1e34091836b034d 0x5e43a981850a16)) (q (w 0x19f463a41859002 0x12f40c1819509f2 0x51c463801d104e 0x1c0558819030a) (w 0x245a055c09b103a 0x33404b4185828e 0x316c0c28c5c8317 0x40c3f74185905a)))) (q (q (q (w 0x5bc24f88ab0306 0x1fc00e8147079e 0x245463688148307 0x60c40c8395019a) (w 0x2de43a9801d032a 0x5bc0328a788307 0x1d4c0ca807f0306 0x61400e882d16f2)) (q (w 0x1c04d881d0156 0xebc1ef40079002 0x13cc5e0409b889e 0x33448a40ab898a) (w 0x61655a87728307 0x656400878d035e 0x30340cbc2830bcd 0x19f446b85b112ba))) (q (q (w 0x1ec422a8195105a 0x1741d04195904e 0x24fc01d83dd08da 0x115440d83b31812) (w 0xdac62642e58f62 0x3743b981b10e6e 0x20543c6812302b2 0x2cdc0cf42e585ca)) (q (w 0x1dcc0d8887706d6 0x48c0ac80cd01ba 0xcb63c68801000e 0x15fc196893f1029) (w 0x1f640f0857d0b6a 0x20040ca875305ca 0x19ec57f882c832b 0x157c2b2850b0cfa))))) (q (q (q (q (w 0xcb6010855885cb 0x12321f6c45505c9 0x6541f645598766 0x305a0cac56b1002) (w 0x21ac5ac836b013a 0x6c43c687370246 0xe6423f80dd0ee6 0xfc41ca8011104a)) (q (w 0x11c406540119002 0x2760a180f70576 0xfc625289170041 0x115461b8b7d1031) (w 0x22ae236848690ef 0x4440a491795ca 0x463a98393122e 0x115417280910102))) (q (q (w 0x21de4008877007a 0x21dc48bc5930fb1 0x4243bc1951042 0xf9c04880810112) (w 0x11541728877122e 0x460ca88211002 0x20b405581850f19 0x12620c2cbc109e2)) (q (w 0x16c45bf41958042 0x112c413832c8933 0x20042628184865b 0x209c0ca40118022) (w 0x65614085ec830b 0x208a1eac14707a9 0x26c1f84877810e 0x26e03f8147079e)))) (q (q (q (w 0x15fa1f8c46d012d 0x13dc1724aff8ad6 0x6bc1f64b7988a6 0x11fc26280e90ee6) (w 0xe6460d87531782 0x4440a87ef072a 0x14dc0c243ed9002 0xdb41c54b7f8a66)) (q (w 0x6bc62c8752981b 0x14cc2488818982f 0x31f431084c30a16 0x11ac0038399072e) (w 0x2de427982e5065a 0x443f782ab182e 0x130a172c3ed1002 0x2b9a196c5350c6a))) (q (q (w 0x1fbc1728773067a 0xf92008c8010022 0x21c1ef42e58122 0x186c1e6858e87db) (w 0x2de60958c7295cf 0x192260bc0f90725 0x145c3c64c19867e 0x316623888be9897)) (q (w 0x295a40fc091103d 0x20c262dc62f06ae 0x61c2628357168a 0xe544df8bc10ee6) (w 0x2004615882d08ee 0x306c3f78011103a 0x31b622485ee98d7 0x2f0c1548b3718c9))))))))) (q (q (q (q (q (q (q (q (w 0x20040aa878d06d6 0x7d2632cc6b102a 0x95410686bb0d6e 0xe3c58d886b02ba) (w 0xdac5e189e10562 0xaec06581190f1a 0x1eb45728c650726 0x2004003800d104a)) (q (w 0x36635881508d2 0xfa45c584b30041 0x186c58a81ff090e 0x320a106c469104e) (w 0x200410687d9012e 0x20542348011103a 0x22fa006c00d18d6 0x3406681590232))) (q (q (w 0x30fc635881508d2 0x36400817f1002 0x5fe1fe807f07c5 0xf1c22483b307b9) (w 0x20960e58582841b 0x25a48bc091122d 0x18341e5803b182e 0x15ec2c183dd07ce)) (q (w 0xf241f24c178766 0x1d4c2c987d90122 0x16c460b4c3f801a 0x30fc4104c178892) (w 0x343a98449182e 0x30fe1b0838c982f 0x13ec2748c170309 0x1fc21983de982f)))) (q (q (q (w 0xe4a632c147093e 0x1a5a635c1470286 0x1884285867506c2 0x188c41885c70c2a) (w 0x20742a6880118fa 0x305c41684c50022 0x442a6881c982f 0x31ac463839298eb)) (q (w 0x1c234809d114e 0x31d4285800d0ea6 0x305c3f7880118ba 0x2141c948c7898a) (w 0x11ec40a4c1780fa 0xe541cc84c5118e 0x31d62348487118f 0x3e463589030725))) (q (q (w 0x343a98c750212 0x20b4615881508d2 0x317430d8011103a 0x18ec41849039002) (w 0x11bc0f784c30a7a 0x11242ec81850b1e 0x16dc04883cd16fa 0x164c31087d90c36)) (q (w 0x1c1cd83990bfa 0x240c463800d0ea6 0x20041558c351032 0x231c33b889a800f) (w 0x31c32a4c2b9206 0x20041558903118e 0x30ac6104c5d800e 0x31741988801000e))))) (q (q (q (q (w 0x2d140c38830800f 0x231c0c7818786ae 0x1c3f789030c7a 0x134c5e04c219002) (w 0x4440e84771783 0x317608588e69857 0x1dca635c33110d5 0x317440a8c211782)) (q (w 0x207441080070fde 0x231c00687530022 0x1dca003cc351032 0x317440a8c2b030e) (w 0x231c00687530586 0x240c61a88190c7a 0x31c624400d9002 0x200400687ef0556))) (q (q (w 0x240c00385b1118e 0x361d98c06800f 0x2d8c0c28a3b02fd 0x4600388270f62) (w 0x1dcc40a84d30901 0x32c06680f501f2 0x2dfc1c9881d057e 0x11bc2508a55097a)) (q (w 0x187c1ca83990022 0x464a180070292 0x4403f8c590725 0x1282008c0070292) (w 0xf341f140c788de 0x30c2008c011010e 0x18342bd417f8216 0x15fc01d8392830f)))) (q (q (q (w 0xbe430782bf00b6 0xbfa240c00705fa 0x2c3c2bd44bd857e 0x2072400c60d0afe) (w 0x142c3c6851718a6 0xe5c23d8491098a 0xfc440a83950732 0x5ac043807f0726)) (q (w 0x5a6008881902d2 0x20720b5c45507cd 0x240e0d788c79896 0x3a408c816f0ee6) (w 0x11fc24a8491019a 0x250e1ca8399072e 0xcf416781cb15fd 0x122408280cd0ee6))) (q (q (w 0x1fbc0b48943102a 0x4440c8007060e 0x20b43ed8648961f 0x231c26284f109e6) (w 0x4242d3848d0922 0x2c3c30688010af6 0x1fbc0b48943102a 0xe641cb83070612)) (q (w 0x5a60088819000e 0xe641cb8c4b0921 0x250e0088819118f 0xcf41c64b0f903a) (w 0x205408587ef16ff 0x125424881a308fe 0x6bc066878d0ee6 0xe5c627817502e6)))))) (q (q (q (q (q (w 0x20640b483950732 0x232a0d1cb0f0022 0xcf441687730156 0xd841c68331067e) (w 0x2ae00386190902 0x2c3c0558c631061 0x4440c83970922 0x460d181690732)) (q (w 0xe541cc80cd02fd 0x5fe14b87368157 0x7840d983910fb2 0xb6c16e81710662) (w 0x443f782b70156 0x465878169000e 0x1640a080870725 0x4600381a30022))) (q (q (w 0xfc2055c1fd045d 0x243c3ba416981f2 0x68e00388270f62 0xc0a240c67d11ad) (w 0x19dc32747378c3e 0x1f62587c62f0b62 0x2f06003859303fa 0x1154603c09107cd)) (q (w 0x20842c987d91843 0x464a1881d0022 0x250e27886791135 0xb72615c1fd05fd) (w 0x1140b94c318216 0xfec2a14c35807a 0x183c484858c9893 0x2f042c982ff0fb2)))) (q (q (q (w 0x1ec41d983b51042 0x1c30e8011000e 0x1f642c98c449783 0x440038bc10612) (w 0x2f041da88289783 0x2f0600887b1000e 0xbe415e828b049d 0x1ec40fe81dd05fe)) (q (w 0x1952622c007104e 0x60c0b94c4b898a 0xe541e683db1032 0x313e5e088150022) (w 0x1ac046817f042d 0x206448a80cd02e6 0x7bc10283931476 0x20541ca8c4f0b1a))) (q (q (w 0x1c414861d1782 0x15ac0e580110f62 0x6460c8838c82ff 0x5c40d7847b0ee6) (w 0x20641b08915019a 0xe4c15f8a3b05fa 0xe64627858d040a 0x18745e08815072a)) (q (w 0x1ec400388290ad6 0x64c40c4c538022 0x68c4d4883108e2 0x1c2b58827138e) (w 0x163410283931902 0x15ac5e08815189e 0x5fc00887b11052 0x1c30e8c53103a))))) (q (q (q (q (w 0xafc60b822e82ff 0x7f42c482ff188a 0x1ec4414817f0fb2 0x15ac003861d0022) (w 0x20620bfc011076e 0x68e08c8149092a 0x209e0f080f705b9 0x1c1cc83970345)) (q (w 0x207e40f81728347 0x5fc410891702e5 0xe541cc86990346 0x2d7a0bfcbc1102a) (w 0x99c0f441a38a76 0x28ec10283928d33 0x20841db83cd14d2 0x5fc18487d90b26))) (q (q (w 0x32a48bc011000e 0x614065c4730302 0x5bc1ed85870b92 0xbbc102839301ea) (w 0x20a42b5861d075e 0x1f642c98821076e 0x1ec4003817f0612 0xf6c63c41858022)) (q (w 0x18745e088150b1a 0x20841db88290ad6 0x5fc18487d90b26 0x61400887b1000e) (w 0x3a43b984911206 0xe5c48b8819122a 0x2f0440a83950732 0x1c0bf83070fde)))) (q (q (q (w 0x5fe18282da8023 0xf7a0c2c089045d 0x10641df42ef8106 0x2eda481c3dd1752) (w 0x245e33d83f70896 0x1c6a4d4c89105d5 0x20f4010801b004a 0x3dc083871a96bf)) (q (w 0x12841eb8bb2976f 0xb625d9c61b093e 0x17a216cc1e10572 0x195c1a885cb0536) (w 0x7e414d82309783 0x311630e82fa982f 0x161a627c45f0929 0x12ac1fa4c538c2a))) (q (q (w 0x186c5a64c63881e 0x25ae30e896a969b 0x31d62e386150b1d 0x99463cc04703d1) (w 0x15ac4194c7d8af6 0x93c1a88b769903 0x35c075868e96ef 0x321626889b89907)) (q (w 0x6c01080250e51 0x3fc3484c878ec2 0x243c5ed4c8988da 0x4ac44882e897b7) (w 0x9ac190824e9917 0xb2a646c6530c9e 0x11bc5e947f18fe2 0x13bc4614bd38c2e))))))) (q (q (q (q (q (q (w 0x4e457c81d69187 0x1b0c35f868d0d66 0xb2412d864895f3 0x15c24a4c8f868e) (w 0xf12648c13905d6 0x145c3c14c938846 0x282264bc871192b 0x32663d281bb037e)) (q (w 0x6a264dc08d0e65 0x254c1b9817d0146 0x6b431686ad0e66 0x101c3b486e50d9e) (w 0x15344e98add0846 0x117c2fe849117f2 0x8ec0e0800f037e 0x28e28b87c50f5a))) (q (q (w 0x18b629483731259 0x128a356c51d0a99 0x44c55147ad8292 0x23760a688dc8f8b) (w 0x2a92551c3730f05 0x327e1828c9d820e 0x32860a281410dfd 0xadc6158305193a)) (q (w 0x30aa64ec3050c3a 0x562651c305056e 0x1d246518ca58232 0x18b2651c0cd193a) (w 0x32a63c18ca7824a 0x186430f87d10f72 0x328e64e87491946 0xe341b081fd05f5)))) (q (q (q (w 0x186418282b70662 0x1d243c18ca70fa2 0xc1415b82db193a 0x2a9437f4c9d9946) (w 0x237465182ff0296 0x7f415b861f060a 0x17aa64ecc9d0f72 0x8045204ca388aa)) (q (w 0x164c3e085cb1483 0x32ae64e87a10c3a 0x1f04534c3cd14d1 0x25dc0124cad8b26) (w 0x15ec59f83af08e2 0x12724bbc5b10afa 0x17f432e845d0a16 0x17244bb87cd0c46))) (q (q (w 0x8142c387d10b86 0x6fc65683cd166a 0x15ac30e81c10f8e 0x26c24bbc5930f82) (w 0xecc604857b098a 0x17f422e845f0f6a 0x6fc2e387d10c46 0x924d8c56b0382)) (q (w 0x16cc37f824f0c72 0x24fc2bd81e703ca 0x17f422f87b50766 0x1f1c0dc81bf0c42) (w 0x16241028cab0382 0x1f042b585870792 0x32743d0861d0b26 0x19ec64a87bc995b))))) (q (q (q (q (w 0x188c28587d11112 0x184c22e85fd0922 0x26c42c383c1195a 0x15ac30e81c1037e) (w 0x164c3e089770f72 0x26c615b8c9d0f42 0x117c64acc4b08f5 0xecc12787b50c66)) (q (w 0x15f42bd81e5074a 0x26c43e6895d0b62 0x1f1c0dc89770f72 0x1f042b58cab056e) (w 0x26c664e87a10b26 0x2cd2460c8c10925 0x1d40af4c9d8ad6 0x32b62d88bfa9957))) (q (q (w 0x184416e4caf83c2 0x8401286fe9963 0x7944e34cb38036 0x32de2348096996b) (w 0x278e2e3861513c5 0x32e6609836b0f05 0x197265dc43f0a9d 0x2fc265ec6230a2a)) (q (w 0x134444e4bf180d6 0x32fe1b58c12913b 0x26c64d88cb90f51 0x2e0a65cc43b0041) (w 0x26c464c4b8383f2 0x33061d9848a9933 0x1632636c5cd18d9 0xbea661c1ff07a2)))) (q (q (q (w 0x275c3d24cc5857a 0x13144ec4cc79362 0x1da419e82c893b3 0x1e940dd81bf035e) (w 0x332633e88d11362 0x13e423e80e90ed1 0x33244d887a5098a 0x1d2422f8c990f9a)) (q (w 0x46464b4cc9998e 0x1ef40488c9782da 0x1ac1c382169997 0x304c175811902da) (w 0xe1e0dd81bf037a 0x325c0438ca102e1 0x1e8416483870f52 0x1e940dd81bf1996))) (q (q (w 0xf121c3c7bd1362 0x10ac28686ef0dba 0x2c24a88710a2a 0x1b7622f8c990476) (w 0x145c286813b0dd9 0x8ec007800b0a2a 0xefc2d886548017 0x13140d080410836)) (q (w 0x10623b83a508f6 0x124465d83c107c1 0x117c64c86dd0016 0xa5c64d400b8f7a) (w 0x104005806b042e 0x32643e681bd05c6 0xcc40e085fd0c42 0x25e43b481bb0592)))))) (q (q (q (q (q (w 0x117c4d887a50f7a 0x6fc66387491992 0x26c41c387a1061a 0x2e66387491992) (w 0x1f44020c67713c5 0x1ea4609897506c2 0x6f41c3800b0612 0x331c3a48c990f9a)) (q (w 0x2e4d887a51992 0xb32051c0a30f05 0x26c43d281bb037e 0x2c11dc0cd0277) (w 0x1d2466487bd0146 0x1da2005cc99198e 0xcc419e865309fe 0xe1e27f86528147))) (q (q (w 0x28e4d880a30f49 0x310a36ec09102dd 0xcf405187690c12 0x2c3da8c990f9a) (w 0xb243a489b10f4a 0x26c43d281bb037e 0x326433e87cc8147 0x18a42fe46ed8146)) (q (w 0x1bbe0e081bf08ca 0x1534270c40709c1 0x1f4428a86ef120e 0x3bc35186f90cee) (w 0x1ef409d82c9067a 0x140df80a30dda 0x32643e681bb001e 0x164d887a50016)))) (q (q (q (w 0x17d44b1400f9952 0x2902051cb390846 0x13fc63046a38c3a 0xb2406d83310ed2) (w 0x3c3e8862f059a 0x1ed40dd81bf000a 0x1e9464c87cd0016 0x164c3d040059362)) (q (w 0x1ee40a481710612 0x1f1c659400b800a 0xedc04383e2801f 0x1bbe0a18c588ddb) (w 0x127c47e846f1971 0x1bfc0a38a59117e 0xf342c386ed0dde 0x1ee43e3861b0ad6))) (q (q (w 0xbac3d446ed800a 0x6fc0de81190292 0x1f0237fc0050f72 0x25da376c5930dda) (w 0x1f043d08a570c16 0x1ee40b8800b0612 0xcc409d80cd000a 0x26c43d281bb0592)) (q (w 0xc24611400b837e 0x1ccc14b87a102e3 0x1da400581ad071e 0x4ec06682c9067a) (w 0x26c43d281bb037e 0xb22005cc130f52 0x16dc46287338662 0x6fc29f853d001e))))) (q (q (q (q (w 0x1e9400287b90376 0x2a8c3e847bd9362 0x1ef600587bd12ef 0x2c1b08adb12ed) (w 0x1bfc00287b90f7a 0x13fc4eb87b48017 0x3a3dec9b10f4a 0x17a42f885d10822)) (q (w 0x15ec02381e90536 0x18c41ac83510afa 0x16c45f188d70c0e 0x1f1e4d887c70372) (w 0x1e940dd81bf0e65 0x1ef43e347339362 0x15da3e3c00b0e92 0x1ed4234848b074a))) (q (q (w 0x6ec09d80cd01c6 0x1e9400287b90382 0x1ccc32b85a71362 0x1d243de87c70f82) (w 0x16e432b41bb8016 0x16dc22985f08383 0x1da406d813a8e67 0x1e9400587490376)) (q (w 0x11a453d400b9362 0x326400587cc8377 0x18ec0b887a88017 0x5c60df81bd0dfe) (w 0x6f664c88f70f99 0x36c3da876908d2 0x3340b88749198e 0x26c43d280050f72)))) (q (q (q (w 0x8ec0b941718276 0xc2455481bf810a 0x1ee423881b90292 0x331c3a4423b800a) (w 0x1ee423487b50476 0x6f43b4423b800a 0x8ec09d80cd01b6 0x331c3da89b10f4a)) (q (w 0x7ec0df83f8837b 0x23a417c800f057e 0x227c333853d0a7e 0x6f43a481490612) (w 0x143dc81b90476 0x2e0b887d10016 0x1e0c0058cbf0f51 0x2c37687a08017))) (q (q (w 0x4ec234818a801f 0x1f043a48cc70f6a 0x2c3d08593001e 0x1d4a002c0050f72) (w 0xe6c373400b8022 0x461cd86ea801f 0x2a09dc39b0ad1 0x42c5db41719836)) (q (w 0x6e61828aa48317 0x2aea0dec67b1559 0x187c46e41bf8c2a 0xe6e33b8c5a8477) (w 0x209a2b4c59718c5 0x136c5e346678616 0xffe1ff89168dcf 0x2a3a375c67b0f5d)))))))) (q (q (q (q (q (q (q (w 0x42c55846ed802a 0x19be30c866e8dff 0x2d2a3a4c5ff1581 0x270460547538c2a) (w 0x1e0e33e8c3a8ed3 0x162e2c586010b1d 0x1bb22c7c2bb0ccd 0x136c5b246678102)) (q (w 0xf8c0228ba48ddb 0x1e9605d8a388f43 0xfd23d4c1d111a5 0x2bd23d7c4c7099e) (w 0x2e1206cc00501b2 0x224c47847b5804a 0xb323dcc4ff0222 0x1436b47bd83aa))) (q (q (w 0x1f0633c89568daf 0x1f1e31884ed11e1 0x15923e6c4190cad 0x47c24a47d188ae) (w 0xc5c173482788ce 0x4ac0ad4893862a 0x23a642d8b4691bb 0xd562dc83550cad)) (q (w 0x8ba48bc11f0925 0x1faa4bbc07d03f6 0x5408b49798b26 0x1bec2974117803a) (w 0x20c443286fb8d9a 0x275e0898b9c9363 0xacc17549e3890e 0x267c23d4a398262)))) (q (q (q (w 0x1a6c076499f89b6 0x30c2520c0050d02 0x2132547c10b17e6 0x1e7a551c51d0a2e) (w 0x2a8e55187930a2a 0x4dc29483791259 0x28d62d08a34925b 0x4ac09881391481)) (q (w 0x5fe15b817e9483 0xba417380530279 0x186c1e68a36827b 0xbbe1da82ee85cf) (w 0x28de314851f0cb9 0x2a9609285291181 0x148609285210925 0xf12554c88d0cbd))) (q (q (w 0x149446d4aad8dc6 0x21ea558c0050a3e 0x1834245487b855a 0x153c203854c9577) (w 0x2676002899c880f 0x1a02401c0051005 0x140094681800a 0x1a1600286848027)) (q (w 0x1a3a4acc00512b1 0x14343468f800a 0x1a36002868c8d0f 0x1b12361c0050d85) (w 0x1435f46c5800a 0x1a2e002868a8d7f 0x8fa35dc0050d75 0x14590423f800a))))) (q (q (q (q (w 0x4fe002813e9583 0x236a56dc00516c1 0x1459d48db800a 0xd2e002834a95eb) (w 0x2caa1bbc00506ed 0x140794b21800a 0x2b260028ac881e7 0x320a3f8c0050fe1)) (q (w 0x1457c4b2b800a 0x2be619f88a0800b 0x2cee03e81fb0461 0x2d1e34686b903e9) (w 0x2d2e3b183091021 0x1bd627086cf0de9 0x21125b0c4b30a85 0x1a343614b6584e6))) (q (q (w 0x1bc414a88da970b 0x2ede26288e6973b 0x2ae25e3c88505fd 0x97c2f54bf38ad6) (w 0x1a043494c0b84d2 0x1a3435a469380ee 0x1aac5924c1383ae 0x2c9634686870d86)) (q (w 0x1caa60dc5250cc5 0x214c012801b0042 0x16dc22885e69877 0x316e34783f498b3) (w 0xe341c8836315e9 0x187c0a584a098c3 0x16c42f84c6388e2 0x1f3620b87cc9907)))) (q (q (q (w 0xf7a64bc1d10599 0x309401c8c998826 0x8aa64dc3ad07d2 0x26aa650c2310076) (w 0x32a62c589ab838a 0xb2416580311825 0x1a9634286a49827 0x32ce289850d0dd1)) (q (w 0x25ba65cc2750b89 0x25be17c8a9103ee 0x281265fc90f0ce9 0x18746154a05867a) (w 0xed4084848c9857 0x1f1618287c4998f 0x3326155812b05d1 0x31da5f9c61d17e5))) (q (q (w 0x2ae263bc5a30b3e 0x19c2c34ab98c3a 0x1b7c1e24ccb8b12 0x52417f46df8dd2) (w 0x5d405d8176999b 0x1b5607c86d4999f 0x19b2668c10902ed 0xf042c54cd38c2a)) (q (w 0x2ab63478aac99ab 0x275618183c113a9 0x335e17585fb1829 0x7f41e0880f0256) (w 0x21242c4858703de 0x33662d085a31612 0x31e62be8c790af5 0x212266dc0f9073d)))))) (q (q (q (q (q (w 0x29dc3cd4cdd879a 0x19f443183cd1092 0x116c2f3867b10ce 0x91c15385a10b3e) (w 0x24b43cd4cdf8496 0x187430d880f1092 0x19ec43385a30b0e 0x16842cf845b0bce)) (q (w 0x337c1258247054e 0x92e28b879a848f 0x20f463b859310b5 0x203a153c49108be) (w 0x314c30e886712ca 0xa342d185a10b0e 0x11405e839e8f37 0x216e1988390817b))) (q (q (w 0x33741e0824b054d 0x1f9c12388530f36 0xadc1838a8e848f 0x1f9e2128c5a854f) (w 0x2a3e2d185a11571 0x2ae60958ae11829 0xdb443386150ce9 0x26842d085a506c2)) (q (w 0x1694547880e8b4b 0xdb447645a5848e 0x1b52476c61510ce 0x46441e81730212) (w 0x33643b089a9116e 0x88442483c10a16 0xf440f7821f0b0a 0x2a3c40785a5079a)))) (q (q (q (w 0x162210fc2470f36 0x2124407821f11da 0x1e6c1e083cd151e 0x168412385a50a16) (w 0x276432a421f8b46 0x91e15b82fa8443 0x1b122c2c27d11b5 0x8ba2d2c3330676)) (q (w 0x1b8a36ac08503be 0xd0c46d47618d1e 0x203e08c83028f37 0xa3447a483d86c2) (w 0x2a3e33d85e691db 0x190a570c6b30d7d 0x31c262dc625099a 0x1b1438f4c7180ce))) (q (q (w 0x31de31186448e3f 0x11ea66cc10b05b5 0x7441644cdd88be 0x338656486be99bf) (w 0x562671c515130d 0xab41644ce5823a 0x33a6345871099cf 0x212421f824b0a9d)) (q (w 0x151c33f8b350bd6 0x87c2d1859f0b42 0x38c167424b8c7a 0x33b629283f499d7) (w 0x16841258ca310a5 0x16842f4821f0b3e 0x2122125c21f0b3e 0x17ac21f8b09120e))))) (q (q (q (q (w 0x87c2d1859f0b42 0x19f4429867710ce 0x16842f4824b10c6 0x1a1a10fc21f0b3e) (w 0xe42125c6bf03e6 0x12ac321459f8686 0x4a434745a18c4a 0xce432245a3823e)) (q (w 0xe9448a48498c4e 0x1440278cd690a7 0x1aec35b48638256 0xd9c361486783ea) (w 0x117c4cf490786e2 0x1cde1c187369947 0x160a4ffc10f13fd 0x7bc1764cef87b6))) (q (q (w 0x33ce21388da99e3 0x33d635f869d01dd 0x145c09b88911055 0x2e3e26a8b8e99ef) (w 0x259a67cc3630d7d 0x1a9a105c38b0416 0x236a009c13d0026 0x1a9e5ac813d8882)) (q (w 0x33ee1b081ef12cd 0x33f6037812902b5 0xe2a3b0c7611925 0x33fe15a831d062e) (w 0x26ea493c67d124d 0x2ed24ddc67d09f2 0x34062928491085a 0x340e1e089bd07c5)))) (q (q (q (w 0x572682cc930921 0x191a683c12900de 0x1e1a684c4cd0c4a 0x16ac3224d0b824a) (w 0xc7618e82b49a1b 0x1972687c5a30f5d 0x1e52688c6550c42 0x189c3224d139196)) (q (w 0x345601786d68c4f 0x56c215802f0db1 0x102c43884b1092a 0x12c622f847d08fe) (w 0x5725a4cb490aa1 0xb3a68bc68f00a2 0x187417f4d198c82 0x165c2ce89f29a37))) (q (q (w 0x347e07187889a3b 0xad2690c1250f11 0x108c2a74d238d1a 0xcec0e982ce9a4b) (w 0x34361a18d0c9a4f 0xf72694c67d11a1 0x1fc3904d2b88aa 0x34be29a8c869a5b)) (q (w 0x34c608183071219 0x24825c6cb8d0b15 0xcdc3134921860e 0x34ce2168d108c4f) (w 0xbf269ac2050b19 0x2d4e2ff862116a6 0x17f2490c2b71241 0xb3a69bc59d0b36))))))) (q (q (q (q (q (q (w 0x2ba69cc1cd0676 0xc5433040af8c56 0x15ac6294d3b8c56 0xcfc4304d3d8b8e) (w 0x6bc4684d3f9606 0x350e30c83029a83 0x351626d84cd0dd1 0x351e42784f90ef9)) (q (w 0x1afa673c33919cd 0x1b5a6a4c36506de 0x1b5e23e847f0816 0x35026a5c5f70c85) (w 0xfc34c4d4189f2 0x71c0e282fa8d33 0x353e2e38cd29a9b 0x256a676c51f19d9))) (q (q (w 0x1c4a4adc6150ad6 0x1c4e2fe85ad001e 0x1fda6a8c1450e55 0x1b6c35a4d538cfa) (w 0x1c826abc3ab1aab 0x181c2bd4d59828a 0x357620285509ab7 0x357e30a85d50f81)) (q (w 0x7a2568c13115a1 0x22b45fe4d618b7e 0x87c12748ad8ff2 0x1dd610f8774849f) (w 0xd321a8c21f06a1 0x87c4c0434d843e 0x1aa610f86a89303 0x2572487c21f121d)))) (q (q (q (w 0x87c538495d843e 0x2a4610f8a9094e3 0x23ca00dc21f0035 0x87c01048f3843e) (w 0x9610f80248043 0x19ba545c21f1515 0x87c5bd466f843e 0x2eee10f8bba96f7)) (q (w 0x26a5b1c21f16c5 0x87c646409b843e 0x2f6e10f8bda991b 0x2dda5e0c21f1781) (w 0x87c3da4b77843e 0x32fe10f8cbe8f6b 0x26aa654c21f1951 0x87c4b749ab843e))) (q (q (w 0x25be5838860843f 0x1a926a8c1411aa1 0x1f4a352c00b0166 0x358e0e287c312b6) (w 0x1bea6b2c01b0ea9 0xda436146fb8856 0x6c01287269acf 0x35ae01287209ad3)) (q (w 0x35b6227844715f5 0x2cac6b7c2ab1921 0x940108d649ae3 0x35d62da857c9ae7) (w 0x35de0e381c305b9 0x35e600d80250e0d 0x35c268fcd1f0e8d 0x17dc1644d7188be))))) (q (q (q (q (w 0x35f62e389809af7 0x35ae00d80211ad5 0xb2460982530715 0xccc19d86c29aff) (w 0x360e1a2876c9b03 0x191a6c2c1af1421 0x24453c4d879af6 0x323427a8c869b13)) (q (w 0x1f0456385d50ba6 0x19e4317874b0c2a 0x3636071875c9b17 0x1cc2488c9110ecd) (w 0x236a6c7c767035a 0xa941184d918676 0x2bfe0f08afe9b27 0x289e0e28a2705fd))) (q (q (w 0x5626cac06d02b9 0x5144774d97824a 0xa6c150824e91df 0x30ba6cdc22d1b33) (w 0x1ac40eb4c2f824a 0x57c5f8854e8d63 0x1a9607586a497e3 0x257210fc90f043d)) (q (w 0x316432885f10506 0x17b26cec5b708a2 0xd3c4ae8d990b9e 0x16dc32786510826) (w 0x840134d9f8c5e 0x1026d0c01b004a 0x1d4267dcc7519f6 0x35644084a299452)))) (q (q (q (w 0xcec0e982c89ab3 0x369615f8c2a9b47 0x17a26d3c2530721 0x35e26d4c5c70542) (w 0x846b44d798042 0x37448687809ad3 0xadc6154dab819a 0x30ac30788329b5b)) (q (w 0x36c613b81f49b5f 0xfd26d9ca3915a2 0x2b6420385a30846 0xe5c28a80e10a9e) (w 0x36de0fe8c449b6b 0x1a3a6dcca770f0d 0x8a26ddc0d301c2 0x1e226dec95d0502))) (q (q (w 0x241c5414dbf994e 0x197c65c838a9b83 0x3716586838a9b87 0x356a6e3cb831919) (w 0x36ba6e4cbe30b62 0x6bc36e49099212 0xb2c12c81d68dbb 0x40c6c24daf859a)) (q (w 0x1e0406e87649b0b 0x1dec06e875a9b97 0x373e094868c9b9b 0x117c4388db50921) (w 0x36f616b8dbc9b6b 0x1622047c08f1b25 0x19f43e84d938b96 0xa6c2e885ec9ba3)))))) (q (q (q (q (q (w 0x21c26e9c95d0c9a 0x19f45f14dd58a2a 0x293e1ab8a4e9baf 0x93a2dfc5bf049d) (w 0x23ac6c449c7938e 0xfec2a248eb8122 0x11542ae83bf086e 0xfee33e8c211b12)) (q (w 0x30841fd84f5077d 0x30846cf83be87f7 0x29744e34dd98cf2 0x8cc13f895d05b2) (w 0x78404882d9845e 0x40c1a682e0938f 0x78448982d89bb7 0x377602b8aac85b3))) (q (q (w 0x21b26efcbeb0e8d 0x7641274de186e2 0x378e16d82e10572 0x218c0ae4de5869a) (w 0x37a61e08c149bcf 0x1dc26eac12b1ba9 0x9207dc72701f6 0x1e226f5c4e709ee)) (q (w 0x13c3494ded914a 0x37c61b587889bdf 0x30d26e9c44b1ba5 0x18543e0415382a6) (w 0xebc2c147c18ba6 0x142c0784c358b66 0x139427a8d729be7 0x37161b88dc49beb)))) (q (q (q (w 0x12426fbc8a50f39 0x37ee1f18df98782 0x162a6fbcdf71021 0xd45624dfd8b86) (w 0x3806300857e9bff 0x21c4175842b1bb9 0x16b26eec45f092a 0x1a1c6a44ce999d2)) (q (w 0x3416682854a9c07 0x37f24f3c12b13cd 0xd423f4dfd8782 0x221236bc2cd0dae) (w 0x28d662282bd146a 0x343a570cae103ad 0x117c23f847d0752 0x38161e08bf09a1f))) (q (q (w 0x31ba6b3c3631acd 0x1ed2703cdd70c0e 0x3724318844b08a6 0x22566eb8e07112a) (w 0x221a6e4c02d059d 0xaac5024e0981c6 0x2e0c1a88b7a940b 0x382e1a8865296f7)) (q (w 0x362c6af84e51919 0x357e3a5862f158e 0x31ba6c5c0e90f01 0x10ec5634e0d8386) (w 0x162a707c62f0cda 0x15cc23f4e118b92 0x38562e485ee9c27 0x15fa70bc5c90bcd))))) (q (q (q (q (w 0x15fa6b0c57b1ac2 0x163270cc3b703ce 0x2cac3714e1b80c6 0x341622f847d1a0a) (w 0x164c3b684f90fc1 0x164c4274d479a8e 0x31bc3e14e1d8fc2 0x70c0e487a30b26)) (q (w 0x7f404882309c3f 0x25e64bc885e9c43 0x1622489c0911225 0x164c3ae4e238baa) (w 0x389e2c987d49c4b 0x1543b04e298ff2 0x21c42a580b301ce 0x145422f847d12c6))) (q (q (w 0x181c4b640e789a6 0x16c446b8a57098a 0x25b61e4858a8ec3 0x22da641c4551905) (w 0x4ac43848b7872e 0x234c2b989149c57 0x38be63d87fa9c5b 0x2024718c5cb14c5)) (q (w 0x38461e48e109c67 0x366419183211889 0x38d62b982ce8647 0x36a271bc1f70461) (w 0x26ac7114da98b72 0x16f2711c615049e 0x112470a45bd875e 0x171c2e48afa9c73)))) (q (q (q (w 0x38f62dc824e9c77 0x181c3198b6b0cae 0x9842f44e3f8ca6 0x181c5b54e418b72) (w 0x2dde30e865516ee 0x31525e3c61d178d 0x9fc2f44c558b92 0x39162e78bda9c87)) (q (w 0x179a1acc35106b2 0xa247214e478ba2 0x31e412f857c8513 0x18c427686549c87) (w 0x392e0f78dfc9c93 0x93a726ca0b0f2d 0x393e303863316d6 0xd42728cd970f0d))) (q (q (w 0x1e1a729cbdb0baa 0x11042a74e558a2e 0x39663468d809caf 0x1cc22dfc6330b7d) (w 0x37b43f64e5b811a 0x194c2df86569bdb 0x131464645bf86a2 0x397e31088e49cbb)) (q (w 0x1a8a2dfc4f90b7d 0x7341644e618baa 0x32425f84749cc7 0x32615e896b065e) (w 0x23ba23ac2b70f89 0xc146d644bf8612 0x23be18489768f8b 0x1cca0d1c6790345)))))))))) (q (q (q (q (q (q (w 0xc2459d47338cfa 0x1b5618586d492ef 0x361259dc67d1a81 0x7247064d418616) (w 0x320e33e8c829b0b 0x25625b5c61d16d5 0x119429049598732 0x32fe30c8cbe8a43)) (q (w 0x22b25cac61b1729 0xe5c55648ad8c7a 0x34561cb8d14955b 0x367a513c1c7144d) (w 0x38c3524d9f8cee 0x271e18589c68d4b 0x378a6d6cd771bc9 0x19dc1ac4de39726))) (q (q (w 0xe561ca86d886b3 0x1e0a36cc3970dbd 0x182c5a946df9906 0x2d4e1698dbc8f07) (w 0x357a6d9c0091b65 0x19f46e94d5f8c2a 0x2676597899c9b7b 0x237a6e9cc371bb9)) (q (w 0x14468a4ddd86ae 0x357e33c8d5e9a2b 0x131426988f10e89 0x3796452879691e3) (w 0x38f2706c4310b0d 0xd4432986570c66 0x399645287469c7b 0x399e2ff860b0605)))) (q (q (q (w 0x13141d28d5b0ca9 0x39a603f83e49ab7 0x295c12786071969 0x179c141895d0932) (w 0x113c223801a9cd7 0x2bb657688c4889f 0x37666ec81531841 0x198a735ce6b1905)) (q (w 0x11c0554e6d94a6 0x39be0488c2107f6 0x54e610815307f5 0xfee18589c71bb1) (w 0x1daa4e3c06b07c1 0x1e2a3b5c74b01ba 0xd3c51e4dd997d6 0x104142895a947b))) (q (q (w 0xa0425986709ce3 0x16c46ce85e90a06 0x25742e7839b17c6 0xe6e33b862f14ae) (w 0x36763a680dd0ed9 0x39ce3f680e90ee1 0x2ab26c5cd8b0ffd 0x4ac60a82ed00ae)) (q (w 0x39d6568845f01c2 0x14d454580251ac9 0x36ac4094d658a76 0x366471b4dab8eca) (w 0x38de0bf834f12ba 0x54a73bc95d1bc5 0x39246e5415387f6 0xb441d287b508fe))))) (q (q (q (q (w 0x2fec2bd8c550b7a 0x217c30e85b10ad6 0xc4422f87eb0b26 0x164c3cb43fb8626) (w 0xd2a73dc7871cf3 0x1d343af828f0526 0x14a44a98a93015e 0xb0c31e8e7b194e)) (q (w 0x27645bb4e7d831e 0x16c42b581e50af6 0x2c4c70f845f1cfa 0x356c23e49d986ae) (w 0x258a589c45f122a 0x1df25bbc5151c0a 0x387461c876d0b26 0xb4472782209ab7))) (q (q (w 0x15ac5fd8cb50af6 0x27646ad85b10c3a 0x387c188831308be 0x2db448780408443) (w 0x1d32702ce1f13b3 0x38745bb8e7d9c4a 0x39fc2d88b129cff 0x3341698915074a)) (q (w 0x117c70283fb0442 0x36d2110c3130622 0x313a169c515165e 0x17bc1e08281101e) (w 0x187410085cb0b16 0x13e42c98d9c87f7 0x351c23e80dd0eba 0xfea407c547098a)))) (q (q (q (w 0x203c71f895d08aa 0x387c15b845f0c3a 0x1154735480f8cfa 0x387c33e880f0b62) (w 0x88611083110626 0x243c2dc8e410ca1 0x18bc33b80410b8e 0x145469289628ca3)) (q (w 0x131c36c480f88be 0x124c02a8d05099e 0x258c4078b1388be 0x1e5a407c45f0a2a) (w 0x387459d877d152e 0x5540058859101e 0x38d448a4d059c52 0x23ec692c0e9067a))) (q (q (w 0x1f9440787e11676 0x19444bc8d050b26 0x387c17183071c52 0x23ee11081550016) (w 0x3c42858bed1015 0x23e26a3c62f0cee 0x142c6a3859317da 0x18bc33b80f11cf6)) (q (w 0x23ec18682c30442 0x273472586629a8f 0x202a4e6c51512c6 0x229473d4de59bca) (w 0x37942c988f91c0b 0xc341618d4712f2 0x245247dc22111f6 0x16f457d8e491b16)))))) (q (q (q (q (w 0x9942bd83a518aa 0x16c45fd856b18f2 0x3444216899c9a8f 0x188422f851512c6) (w 0x16f461d499d8caa 0x682688c56b18aa 0x1fdc074877b1222 0x19543108a0b133a)) (q (w 0x11ec3b084c50cfa 0x99c6a38915019a 0x194463c825104ca 0x387c22f83070c3a) (w 0x15ec1d28bfb0442 0x3a647d85b10ad6 0x17fc3188c5515f5 0x32562d88c948443))) (q (q (w 0x80c4c183d90bd5 0x93c2e58d930b0e 0xb4464a85ff0c66 0xe94074830d196a) (w 0x117c2b58bfb0af6 0x3a647d85b11c3e 0x11544ae85cf0bcd 0x18bc33b839b14ae)) (q (w 0x2cbc40748fb8b62 0x37e46294de58a2a 0x2afc6464df98a16 0xf0463a82851c6b) (w 0x10470f845f0922 0x18bc33b80f10a16 0x23a42c98d789c83 0x390470e81a30a6a)))) (w 0x171c078861518b2 0x720c62f0cee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,548888),(6,125908847091925),(7,26643038307),(8,27381235811),(9,14290539747242876090180290210366013444),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(27,66497856775238581711192197),(32,17114833086),(71,101166412513425),(73,8449455562006065258644),(74,7674638256169058181253),(75,125908377288852),(77,1031448024155627655),(78,968373436022988947),(79,13825794191),(81,572010484829134927),(85,828762948092854408),(87,69825297080351),(94,7342691439533838475398),(99,1108007568822427798),(100,619038331847659695132846284983),(101,8080475631340185878675),(108,14942159953224739758086),(115,4685909891720541650973),(116,1139512421825306709),(120,140754603163870),(121,207993875794555023565875363844),(125,55012803184930330922893340),(139,954862087519248519),(157,26374602851),(158,17614238560735380151424580822902341649),(159,212945636025492529259076435972),(169,344403642885941658365610510517076485226649),(180,125908376821907),(181,15101100168),(184,5704802357),(191,846777347407683732),(193,81919455436868),(194,828755251310133381),(195,129757741736132),(197,815235655193903188),(200,51131451678741),(201,69825498636355),(202,9445804952206936891567),(203,1153051260939018415),(209,1148557009711014095),(220,824258248953725061),(221,1139534415213011092),(222,140202833838287),(223,140202900644009),(224,1153060607593250989),(235,10773348923201055662084),(244,810742502202318980),(245,1026915284316102788),(246,1026919682631049348),(250,1324083581899038726),(259,819750800968704134),(261,2287666511357753499685),(262,125908511531215),(271,77075810226505036154028182),(272,9372085538154054516862),(275,6936791021115222950025),(285,7932928714643804070023),(287,1806001728584532012),(291,9076653869361651949734),(293,17613609726801645310645872814238875652),(295,102266259734690),(313,15369674916),(316,13893140616),(324,140753327480999),(339,68916630855267512113897604),(346,14905230450026009223186),(361,4685909891720541315093),(364,9335083926778918805640),(370,114362498228377),(371,15101288663),(375,959381083127947397),(380,855785096552431766),(384,76775866172376166591283348),(398,14905252968024146075666),(401,57128534202866403550478498),(405,571987392802840601),(406,9408852908469007302810),(421,307041168527758110209454997532),(422,851279847053607069),(424,1139514621251829917),(425,68725651431484),(426,1153060607593193645),(428,9408978992213727133853),(443,14647097636780345909273),(445,120897230824728158263427102),(448,17047216310),(450,6198795139782940852264),(451,9445872513898264363165),(457,80273342496835),(458,32040223973969267557703684),(461,77078356084381381119352994),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(469,1459221259950268420),(472,114362967720069),(479,1026937276964839556),(482,179225630400518),(490,999917328669024391),(500,117112082899092),(502,936857587298803845),(504,125908376780947),(506,15053020595190753755202),(508,923326993851793540),(509,77378927125127530443104341),(510,932334193106534532),(511,1148556458747240655),(512,986377388634980484),(513,119860593524899),(515,6510329933),(551,123709689569413),(570,959367338091946117),(576,1139536614907412668),(588,1153060608197230779),(591,122060220711062),(594,123709488226454),(600,262473514684107295087332081684),(605,636377351596137203326682284207),(606,9076626847212990808211),(607,855784545856987271),(608,13154451591),(624,105181121517887267174752284),(642,1135030266232471708),(644,8117526753722108256404),(656,50033617788953),(664,2555846082063747991168796903096350),(684,125908847075476),(685,77681785940469776760602760),(692,15053034108739421585474),(704,77380587570812985120686244),(706,2251609936497372893390938420232236),(709,15973531814),(711,1031423831812808851),(719,8389001261),(720,68726725271643),(721,15089828501747556081668),(722,1842030525804879918),(726,1639370194458083372),(727,68723168157727),(734,139103590695117),(735,77380587539285585618550941),(736,1135037413527748780),(738,201218077605934),(749,9445872513900009193649),(787,8389492795),(790,69824827088918),(797,69822679760934),(808,140204712583330),(818,828750302903738501),(819,1026921882191208583),(823,9408979010355669147810),(824,1153061708313116862),(825,8412530502476195242009),(832,1751936540138848260),(833,571987391796207641),(834,1769950938648330244),(835,1787965337157812228),(836,414377898519330836),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,7748447747163028619411),(841,19948751844240868136501252),(843,8389115957),(844,98967322140813),(846,3252501),(847,46731995848709),(848,3318037),(849,130857253134511),(850,25691666153878105062809606),(851,17614238560735380151424580822768017425),(852,105015844151461),(854,69825498677279),(855,3318043),(856,14315123785353289572356),(857,3252517),(861,1769972931565568044),(862,14757656497436332810258),(863,1783483730447679532),(864,14352044320389790793794),(865,1819512527466643500),(866,1842030525603495980),(870,14499618272979467206722),(871,14794766178158820032578),(872,69825498669085),(873,140202632470696),(874,815244452427931781),(875,2028451434957260068077355105665030),(876,3911115110478942625798),(877,3318085),(878,8301796027828255506580),(879,1139534415011561648),(880,3318087),(882,14942340130748496445506),(883,68726255427661),(884,14610298737421724516418),(885,9408979012006949699732),(886,68725181653069),(887,14429659283),(888,32039854998555396720312336),(889,3318097),(890,20605184100368234344513846969725632540),(891,3318109),(893,2555846082366163931526489954598942),(894,118211594469526),(895,66498779207020608142491780),(897,3252585),(898,80273342496875),(899,756685010740740136),(902,1026900988382969956),(905,36876259338859306325262380),(906,4021840609817492029444),(909,954843394345042004),(911,1652879341253935148),(912,1134987379439861884),(913,1143994578694602878),(914,963850593599782998),(915,819735405523927094),(916,684627416702812184),(917,1008886589873487968),(921,139103322087600),(923,628938526582790517986870739094),(932,1130512369262256190),(937,140204511576254),(938,810728206269186100),(944,9445872502351713706066),(948,66498779220541854063067284),(949,734172511369601045),(954,855785096552480918),(961,9261094287949012394078),(967,80273342496798),(973,2535563670948496279326199804018734),(976,1026937276561793160),(978,1108003719121903763),(980,454893802491289620),(982,9076766473646994022553),(983,123314344747336099095494722),(985,15100747911),(986,981897982156251301),(988,1153060607123431581),(990,454892702778163205),(992,1148557008301703375),(994,100617462030486),(995,1153060607526084765),(997,9335065928322052685958),(998,1153060606586691772),(1000,1153045214430232721),(1005,138548934582325),(1011,2150170653798360943369593620054020),(1016,2150098844208105591415719610859524),(1024,8449559153044570308740),(1025,2150098844208105591415721020260358),(1031,38387305919405101037404213),(1035,125908377272456),(1037,125909182619784),(1039,68915560935102387431063700),(1041,125909181988997),(1042,129757741613093),(1043,47833453633555),(1044,7268841412844082880644),(1045,47832447205407),(1047,124258102993062),(1049,124258102993065),(1054,9076622340864583655447),(1060,68726724976693),(1065,108307734503444),(1069,1548336),(1073,391843405828792327),(1075,32038674249289998237229062),(1077,4026982431),(1078,69827377741886),(1079,572025877991710751),(1080,51682885672982),(1081,563009333223923780),(1082,69825297276990),(1083,125909182128261),(1084,436896997308620825),(1085,382838957635182617),(1086,382838957366747161),(1087,1148536116574019782),(1088,46732801155094),(1089,7564052382712138514580),(1090,15973376166),(1091,47832447000596),(1092,1153061708313116883),(1093,66498963579883003948712076),(1094,67624126308374),(1095,572008833883758614),(1096,51682885394454),(1097,33539064520742),(1098,633901773121827542677144805532),(1099,34088551882774),(1100,572004985123282975),(1101,1153061709319864540),(1102,563003285574426644),(1103,1148539965200285846),(1104,69827377725500),(1105,69827377725469),(1106,572004987136565279),(1107,117112082702469),(1108,270245118056046617),(1109,120960574455955),(1110,1139518469944672308),(1111,1067469668241670228),(1112,990909030104211609),(1113,12950091770787864870978),(1114,1153061709319733436),(1115,51682885673027),(1116,139103590695108),(1117,8338612915742701846552),(1118,135255098581158),(1119,14430126230),(1120,572017632124526614),(1121,123709354033357),(1122,1153061709319864508),(1123,6510272579),(1124,69825297080375),(1125,1148557008301686972),(1126,1112492474403037332),(1127,120960574922900),(1128,140752589652128),(1129,30240126828564),(1130,6715303975492518330420),(1131,1153060608197492924),(1132,9371635122109512581172),(1133,262470492037476332793191841836),(1134,391843405828882440),(1135,846777897163399315),(1136,959370087072440467),(1137,968383332164452484),(1138,1153060609606778941),(1139,120960709206164),(1140,1026940575633997924),(1141,8301863588420474052743),(1142,1564849),(1143,824251651548455047),(1144,5192923331759248162819077478981656),(1145,77380587498732848208527522),(1146,1564720),(1147,1139527817807241364),(1148,833250047327371304),(1149,9408979014205906002082),(1150,13758939272),(1151,1153060607593390268),(1152,1153060606586618013),(1153,1067478470241157318),(1154,117111746961555),(1155,1819524075560099884),(1156,6789226070776529207428),(1157,130855172759721),(1158,9334881264245931221140),(1159,1148522920622260386),(1160,725163659088871452),(1161,101166412488857),(1162,47834460618772),(1163,423386199231766547),(1164,69825498669118),(1165,1153060608801546448),(1166,950360688727212182),(1167,9445872500154973159629),(1168,9408663735840623763606),(1169,46733808001044),(1170,101166882300039),(1171,1139548159779184797),(1172,828757450534715528),(1173,1153060606787821737),(1174,69824827285535),(1175,689133764974657566),(1176,7932928714643804045462),(1177,9371635123209427206198),(1178,9076816019291618558130),(1179,117111746961556),(1180,13154000905),(1181,79168125870110),(1182,116553870204983),(1183,125909249728676),(1184,9076816018191502762162),(1185,1148557009039925461),(1186,14295867528),(1187,45633759518740),(1188,69825498677335),(1189,33551602609416438540681262),(1190,314470321581096006262918234175),(1191,117112082825309),(1192,8389001245),(1193,8523218975),(1194,83571407052824),(1195,9445881522749001547998),(1196,32039670540121858879045636),(1197,17114636454),(1198,1139514621721690274),(1199,32989040255012),(1200,1135007169977704471),(1201,572010484829143110),(1202,8523276336),(1203,34088551882790),(1204,9408947487359716966578),(1205,1126024165750956215),(1206,15973605542),(1207,16912310364),(1208,9334881264245931221125),(1209,69827377856604),(1210,69822679785510),(1211,824255500174696583),(1212,139653278924926),(1213,68723168157716),(1214,9445804942310728138925),(1215,140753461969069),(1216,9445868003702574022860),(1217,833265998501306502),(1218,1148555905367113890),(1219,423386198426705945),(1220,47830836387848),(1221,810733700538114069),(1222,14026547292),(1223,563000536660877337),(1224,810717758425391156),(1225,810717758425366580),(1226,572010484829167686),(1227,22541666271249),(1228,9371594577062777790486),(1229,9076816018191838306482),(1230,5132034003920271943335211191410732),(1231,563017029335531597),(1232,1450046),(1233,1153052361860325581),(1234,81919790981188),(1235,846777897297813668),(1236,423386197419933718),(1237,102266125492391),(1238,105011884277870),(1239,382836208453320729),(1240,628911624662493794067850821662),(1241,54407860551667615931891737),(1242,563003285439946777),(1243,563009333223923732),(1244,563000536661000252),(1245,9335065910730000933012),(1246,9194119188),(1247,436895897662758937),(1248,828761849185280148),(1249,382835108740366361),(1250,69825297047590),(1251,114362498449417),(1252,436895898602283028),(1253,69825297104947),(1254,4685909891720340291639),(1255,138546787115063),(1256,1134975281656963095),(1257,53332622876701),(1258,609126650398519927660924878935),(1259,7859209291242790887558),(1260,1148557005482795170),(1261,30239321432071),(1262,117656267702335),(1263,98964569841716),(1264,30239120154649),(1265,66498779337645340180627590),(1266,6715317457704702353462),(1267,100061396803607),(1268,30240126844950),(1269,117111948681352),(1270,391851654179504150),(1271,1031448573777313925),(1272,47833453846550),(1273,68727664902197),(1274,29138735923205),(1275,68725651243059),(1276,563000534983155732),(1277,1134975282328625239),(1278,9076653869361651695667),(1279,1031445275242373253),(1280,1134975281656963080),(1281,9371909852130196578344),(1282,46732935602205),(1283,30240126844959),(1284,68723033915428),(1285,69827176357919),(1286,1108007568553975958),(1287,1108009767241474203),(1288,828755250907390100),(1289,4026867729),(1290,67626274054214),(1291,76169374120719644240347284),(1292,69827377741879),(1293,572025878663061559),(1294,8389042224),(1295,15369781453),(1296,123151745278007),(1297,118211795779732),(1298,140753461944496),(1299,9076761955752708694168),(1300,6715317487940734992405),(1301,562997787881611284),(1302,9445872477612233072813),(1303,562996688168656921),(1304,17047216301),(1305,117657945956485),(1306,77076031591943567811330210),(1307,69826371084375),(1308,47832447107091),(1309,118210789040275),(1310,9335079424828760301736),(1311,1153045214564843613),(1312,215421516141055859897210675204),(1313,6789217068524942598277),(1314,1153045214430601376),(1315,1153045214095073440),(1316,1108009764288061511),(1317,1144052858179518559),(1318,828750302635278469),(1319,9334881263145278742681),(1320,855785096552530095),(1321,135255097729095),(1322,118211594346631),(1323,1153060609606852796),(1324,135255097942151),(1325,959382182505652377),(1326,1022420481855627428),(1327,1022418282630906004),(1328,1071980970558144678),(1329,140753462108336),(1330,140203706302630),(1331,1148541614467629206),(1332,15369691302),(1333,828762948696719495),(1334,13959757959),(1335,8449437547608159789189),(1336,633902378470018916152197423266),(1337,1148541614467727510),(1338,855785096552554646),(1339,69827377684511),(1340,15101116552),(1341,1139534415078768788),(1342,562996688168853533),(1343,135255904002246),(1344,959382179284066437),(1345,69827377872958),(1346,15100608647),(1347,77380661402821425928437922),(1348,47832447107103),(1349,1148541615004549255),(1350,9445872513899875238061),(1351,1148548762702717136),(1352,77075810226508334890238102),(1353,8523317279),(1354,7859069664260307075112),(1355,69822545387549),(1356,140754603049136),(1357,122407650373614628820762655),(1358,139650191056927),(1359,47832447229983),(1360,6752237998240103989380),(1361,139652338819167),(1362,572017631654305817),(1363,98966516506685),(1364,572017629976780822),(1365,1153045214564942031),(1366,351319804805693444),(1367,7859263343234412232836),(1368,2576128491667288936085707345477676),(1369,17114226854),(1370,68723167977501),(1371,6752319063033396625460),(1372,391851654649405465),(1373,1022438075987951764),(1374,140203101970601),(1375,14831853662),(1376,262473817100029646078455365636),(1377,846777897163571333),(1378,382843355748802580),(1379,9445881522749001416894),(1380,14647012062339038109700),(1381,64079746868077093224218708),(1382,15944596389893),(1383,53332488708127),(1384,47832917008403),(1385,34088551653395),(1386,53332421550148),(1387,572017632325591071),(1388,69825498669141),(1389,2576128491365168170659189658861612),(1390,53332421550111),(1391,46731324760083),(1392,262473513614020486333089488900),(1393,1153060607593251003),(1394,959366236432547907),(1395,15973671078),(1396,990909030104211613),(1397,1139527817807437981),(1398,9445881522749269713084),(1399,140202162667727),(1400,139102516822221),(1401,990909030104211589),(1402,1819512527466668073),(1403,69822679752751),(1404,69827377725493),(1405,1144034165945630846),(1406,76774722469722402436710526),(1407,125907236200617),(1408,68725986992208),(1409,16912310332),(1410,120960574963733),(1411,8389484636),(1412,15973761239),(1413,68725651243067),(1414,69827176046639),(1415,140204712960220),(1416,69825296998447),(1417,2150175606767665305973204179238965),(1418,14899929301),(1419,1148557009711120606),(1420,9298127387684947132540),(1421,30239858483222),(1422,68725651152941),(1423,8389361723),(1424,168797668150216573936684183442075429158916),(1425,140754602819760),(1426,9683496604854182252543147880195918343189731262468),(1427,68725987065941),(1428,8523849787),(1429,15089819494550180372486),(1430,77380587498732848476881044),(1431,8523702366),(1432,8523595835),(1433,15973785815),(1434,17114611927),(1435,1548350),(1436,69827176439887),(1437,139103321694361),(1438,990910129817165981),(1439,108312969494662),(1440,8389091359),(1441,8523218991),(1442,140204712886460),(1443,19948973304261589440970756),(1444,436899747094741069),(1445,9297992271997732044824),(1446,14430150806),(1447,140202162446505),(1448,8117535783463230546077),(1449,5131922579947303091869184766943368),(1450,118210788319255),(1451,572024229395554366),(1452,3154370577),(1453,69826370846779),(1454,1139532216054038556),(1455,981901280825409620),(1456,1144037465621504206),(1457,8043748802220791185540),(1458,963887429252317270),(1459,269902968788186869195566759980),(1460,224307821789230),(1461,15168102575),(1462,140204712566957),(1463,125358687567913),(1464,981902380337037398),(1465,9408947493957323702462),(1466,50583642480708),(1467,59242051071008549900591124),(1468,572004985123282969),(1469,633901773748994311089766547613),(1470,14430109832),(1471,4161183773),(1472,33551602609418087808122896),(1473,135253219205289),(1474,262463237744553761983627837444),(1475,122408425186410819356295234),(1476,119688342092277903713206338),(1477,16510476454),(1478,891803994208059454),(1479,68725986926609),(1480,68725987065885),(1481,103366442524835),(1482,999917328065151126),(1483,9297978721614351212598),(1484,959366236432547868),(1485,8389115933),(1486,2150158271677774314969489413120046),(1487,118211795656837),(1488,14899929238),(1489,114362498031751),(1490,1026937276561686660),(1491,9076816006644751466630),(1492,13960265861),(1493,1026937277233332422),(1494,959382182505652371),(1495,5192923331759285186911614091829302),(1496,122060220588167),(1497,999917325649100932),(1498,69827377872990),(1499,118211795386461),(1500,1153061709319676109),(1501,64382089111547529435299997),(1502,8412548563055132721192),(1503,490947890895298642),(1504,77380587570808033895530653),(1505,30239925461017),(1506,269901155104287026273338302525),(1507,1071957878666215574),(1508,792726454291169289),(1509,828755251309903921),(1510,140203571937456),(1511,4026900497),(1512,130300517253180),(1513,140202431144134),(1514,454914145603756037),(1515,8523317303),(1516,828761847977156741),(1517,77380661434355418943291554),(1518,1139548160517742812),(1519,122601385640006),(1520,1139534415078654100),(1521,1153060609606852828),(1522,1153047412648550576),(1523,9076798001593969991833),(1524,7785255666367503343748),(1525,53332488675359),(1526,423386199433338911),(1527,828750302635262087),(1528,7305793412048569442324),(1529,130857253134505),(1530,990912328840544404),(1531,125909249466541),(1532,53332153073695),(1533,15839568036),(1534,15839568068),(1535,15369535597),(1536,1108003720128938134),(1537,1153052362329686097),(1538,14430109892),(1539,114362364010649),(1540,125908847075538),(1541,130855843766437),(1542,69823015346224),(1543,8389361709),(1544,140752589668512),(1545,2028404386586195586886435954900998),(1546,391858252256043033),(1547,101166815191176),(1548,68726725247029),(1549,572017631654699070),(1550,1126035162142490802),(1551,32989040254996),(1552,123708212846745),(1553,828755250437603476),(1554,120960574963845),(1555,139102651064525),(1556,572025877857533981),(1557,828762948696875158),(1558,7268863942938726662278),(1559,391842306719981593),(1560,7859141737249454194841),(1561,3691380767),(1562,15369609380),(1563,5839020087),(1564,572010484829167645),(1565,1008926177124515936),(1566,140752589668572),(1567,1564732),(1568,120960574529669),(1569,1139527817807241369),(1570,855785096552530086),(1571,69827176546359),(1572,1144037465621381325),(1573,1139548160517439581),(1574,4161085457),(1575,47834460635158),(1576,1108007568553951255),(1577,140203706302662),(1578,16510632143),(1579,69827377668125),(1580,140754468847821),(1581,68726725238869),(1582,990910129817165977),(1583,17114611919),(1584,1819512527600934953),(1585,122060220588179),(1586,7933032305682778628231),(1587,1108007568553951367),(1588,1139528917520195737),(1589,12684025887),(1590,140754602811568),(1591,139103590695076),(1592,1108003719927357575),(1593,69822679785494),(1594,17114382502),(1595,69827377856572),(1596,8707894651362471149736),(1597,549493036112338997),(1598,71335072983966311997833381),(1599,118211258417287),(1600,125907370434729),(1601,139103590686896),(1602,563003285440069692),(1603,981897982155882520),(1604,959366236768223379),(1605,423386197889835033),(1606,77380587633858430155210914),(1607,563000534513369133),(1608,391858251249369095),(1609,179225831727110),(1610,76473782494089824541753412),(1611,454892702778335252),(1612,995408230879887496),(1613,959382183109771397),(1614,17114636503),(1615,824258248953766021),(1616,828759099802173573),(1617,563017029469773901),(1618,10133643284),(1619,69824827088921),(1620,1071965575448985769),(1621,22541666254865),(1622,16980418724),(1623,139103590326441),(1624,950360688592978068),(1625,119687567288493311217205314),(1626,1139536614974202029),(1627,125908511531156),(1628,201218077605937),(1629,14026547294),(1630,572025879535558743),(1631,77078245444448234050519202),(1632,1031445275242807444),(1633,135255098204295),(1634,9076653871010986516646),(1635,120960574496901),(1636,391847256133115929),(1637,135255903977607),(1638,74356870835014338048475289),(1639,828750302635253896),(1640,7859141725702904152197),(1641,1153061709118554302),(1642,15973269575),(1643,3210048751038498021398),(1644,7859159753297432559769),(1645,64382642428287602228510852),(1646,50583374045252),(1647,454896551270432809),(1648,2150098843603716468584700197396484),(1649,4685909891719534927897),(1650,30238247649299),(1651,68723436593188),(1652,32947139744644019507281964),(1653,382838957232390169),(1654,123315119551120691188826178),(1655,1062975419496824969),(1656,91813382119446),(1657,2251609936497483573855380341899308),(1658,17613974810171790883760327713186004996),(1659,53332152868895),(1660,14610298722576773791788),(1661,1148557006488395829),(1662,391835709247488007),(1663,14905212434527920979986),(1664,572025877991931983),(1665,107756904456212),(1666,5132014184789647428451656534777941),(1667,47831507476487),(1668,68725584339004),(1669,756652568838610967),(1670,68727664844845),(1671,17614319707706769028926463323194712084),(1672,9335160512714481811552),(1673,9408979009256492367902),(1674,3689691127350883926025),(1675,123615284790505620648378372),(1676,4612176961917619044372),(1677,828762948696850582),(1678,8389484597),(1679,810731501514899477),(1680,810695765172363287),(1681,163425616602537183589726994436),(1682,454911396824915997),(1683,55528894341140),(1684,139103322210464),(1685,15101116612),(1686,9297848144166145523836),(1687,77077323039681759478480920),(1688,1139511323186667673),(1689,626468994619173821207710130247),(1690,1108009766436135047),(1691,7181320242),(1692,29140078370836),(1693,69825297096763),(1694,17114636486),(1695,16912310325),(1696,1013409433303359641),(1697,9408695262138332397718),(1698,119688268305299409180672066),(1699,5152358511344790015927454362427477),(1700,1783483730783207455),(1701,68726725247027),(1702,1107989974287311011),(1703,140754603163838),(1704,8264965587876461969504),(1705,1157564204535513140),(1706,2662693),(1707,1319609671501783044),(1708,76167972019532010070442038),(1709,68917036616069392666124373),(1710,53332488593477),(1711,9408979012007553597464),(1712,76473007717332334281031812),(1713,10939777124),(1714,9408852910117267865652),(1715,1819512527802261548),(1716,981897982156128310),(1717,1135026966690889852),(1718,1144038015041675390),(1719,391858251249393671),(1720,123615875171906914477318165),(1721,981897982156111924),(1722,125909249400996),(1723,101167217795220),(1724,981897982156013608),(1725,67623992074276),(1726,9445881522198037528780),(1727,2028404387190916764624879892971526),(1728,1819512527668027438),(1729,756690507694317608),(1730,16980418723),(1731,563000534983155748),(1732,123708347064473),(1733,9371756723147742289941),(1734,8412399899736201928725),(1735,725163654659670032),(1736,2150158270771006118243477641142318),(1737,135255098253478),(1738,13745371881479),(1739,47830836387860),(1740,102266461036706),(1741,6862949995027451101320),(1742,6198808653876867432469),(1743,9408979001009685995682),(1744,981897982155915292),(1745,55528894382125),(1746,828762948092739731),(1747,4026900517),(1748,1153061709319348393),(1749,5152358492604668798345743975235605),(1750,6789217066326523355284),(1751,88255274419400942389723140),(1752,1324092927747874822),(1753,1324106122894049299),(1754,314468810091798113996593373205),(1755,855785096552530089),(1756,756674564775927848),(1757,15089819494548301324294),(1758,626465670110148971608518500514),(1759,810717757753950233),(1760,14905541237436853338156),(1761,13503588686183512129596),(1762,69827176136751),(1763,5192923331761646545848966296445090),(1764,270245116042616837),(1765,9371648634557662142485),(1766,8264843990133075779605),(1767,122406949266701350246432772),(1768,1139534415548121233),(1769,26297272770836183946248196),(1770,4685909891720541560857),(1771,1139548160047980764),(1772,819708464670105654),(1773,55617266207344130883035289),(1774,1139511872942481555),(1775,684600475848990744),(1776,69827377741871),(1777,6936804533563708219540),(1778,4685909891720541650997),(1779,391843405828898823),(1780,896264160105914393),(1781,1013431426018943123),(1782,6715425560588031008820),(1783,19948751938817560292696068),(1784,98960274808884),(1785,140754603163743),(1786,9335065932723052249140),(1787,9297978738109106020437),(1788,9408911458562965430354),(1789,882780300064251986),(1790,11140980807),(1791,3136216737647807332357),(1792,135805055565988),(1793,262463237929012188374643032068),(1794,8412471972173781311543),(1795,1139536614907412644),(1796,391859900516835353),(1797,77380587633858429014261917),(1798,1108016365385162959),(1799,9445881522749001294014),(1800,1695910),(1801,454910297111830548),(1802,140751448694960),(1803,140753327751375),(1804,125909249466501),(1805,1108009766435872903),(1806,125359359328352),(1807,16979919011),(1808,828762948562657433),(1809,9408857393373782548642),(1810,125354526449688),(1811,98967321616436),(1812,125356406538292),(1813,423386199433338905),(1814,3726634162789846261780),(1815,6641377364520427208759),(1816,140752589291695),(1817,9445552717640239939638),(1818,633901773896437646095639388254),(1819,626453277218428267470848688264),(1820,17181565104),(1821,131406270922878),(1822,9445872497402972487837),(1823,77380587615844031444476066),(1824,9408979013653196628053),(1825,8707894651362471190696),(1826,77380661434325181836656802),(1827,1153051260939264175),(1828,1139540462795194525),(1829,7449665575),(1830,1026890542216937559),(1831,9335183040055715659938),(1832,756652568838610964),(1833,633902378470018915601703256221),(1834,756658070088245288),(1835,53332622827537),(1836,262463237855265752722788368388),(1837,84121833685008),(1838,77380587633842486095659101),(1839,1153060607592718397),(1840,140203101970607),(1841,270245118056177705),(1842,5608382203394840256536),(1843,1130507972356915350),(1844,114362498097287),(1846,9076815967606182305854),(1847,42208120880369470724961188899596869785),(1848,140204712960175),(1849,6715425576530815139861),(1850,26297272874425574660186133),(1851,76471347307691621823561876),(1852,15301156894),(1853,15302197278),(1854,125355601100824),(1855,4624944046013744658765692258631700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745630,get4 s2745630 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745630 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c735c5931015 0x3a0e1b689cc9d03 0x334102839d1cfd 0xadc486897105fe) (w 0x38a4698861d1bba 0x464741880f1d02 0x258c5978493072e 0x117c70e8d5b0a2a)) (q (w 0x1e5a407c0e91c3e 0x164c486c75d194e 0x39ea698ce4112f2 0x25e4698874d194e) (w 0x34943b64d319c82 0x34c459d8d050b26 0x39044bc880f1c52 0x16e451685f09a0b))) (q (q (w 0x28f415b83fb049e 0x19f40748e1f1a0a 0x39044bc880f08aa 0xfec7028e8087f7) (w 0x351a1fdce4112f2 0x15ac2d88e431532 0x393c64a480f87f6 0x15ec1d28cb512ba)) (q (w 0x15ac5b5861d0b62 0x351c33b880e945b 0x9942ff8c94901f 0x2fec22f8c79101e) (w 0x16c42b5857b074a 0x17fc6c9480f87f6 0x2574262828917c6 0x15ec1d2876108f6)))) (q (q (q (w 0x215a144c5b10ad6 0x8821cdce1f0736 0x1e041ab8c950b7a 0x11ec14484d30cee) (w 0x15ec1d2880f0736 0x387c22f84770ad6 0x3442144c3fb0b62 0x32544ce85ff0c62)) (q (w 0x13145fd825104ca 0x15ac2bd83a508f6 0xa2422f83fb0b62 0x1b641ab8d328737) (w 0x2cbc24980550ee2 0x3a0c0738ad5099e 0x11ec262851512c6 0x3442073c00708be))) (q (q (w 0x1dec1ab8e49119a 0x39c404836d0322 0x2454066847b01d2 0x28b4144857b074a) (w 0x16c42b5839b18f2 0x39e22f8e1f07f6 0x3a62b58c7d17f5 0x65c64141918b62)) (q (w 0x1d840c8895d08aa 0xfec2d880e70cfa 0x3792073ce1f08be 0x39b4248419782e2) (w 0x39d2144c3730a52 0x4ac258839b8a4a 0x108c58943fb9c56 0x1e7c5518bf90922))))) (q (q (q (q (w 0x123c43288310ffe 0x36a448744b188be 0x215a3b0c6770082 0x25f471144b18962) (w 0x37e4078480f9b32 0x12c431786770b8e 0x108455648cd88be 0x11ec2a080b30066)) (q (w 0x323426284b308fa 0x12441e080551706 0x104078850b0926 0x181c0e484b10cee) (w 0x117c24788cd0c02 0xf0462744b181ce 0x38c59d87648a83 0x1d92466c7ff1b16))) (q (q (w 0x24546cb83a51842 0x2336073879f119a 0x13d46fa89671ad1 0x7bc0e281fd191a) (w 0x12441e08c751706 0x68c1b0850b0a6a 0x18bc02080f10c2a 0x117c258867d119a)) (q (w 0xc2473748cd81ce 0x1d840e481be92fb 0x2676184821e8ec3 0x313c24885a319d9) (w 0xe9420583a91a06 0x117c071891508fa 0xd843314a2d82e2 0x162c30785c30606)))) (q (q (q (w 0x124c1e081190b1a 0x28f628a861d12c6 0x15a42bb4a99909e 0xfd42f983a708f6) (w 0x198c60d865f058e 0x2bdc13d8c0d146e 0x2b440758b2b168e 0xdb44ba8e2d1ade)) (q (w 0x117c0cb88511012 0x3a0c3fb43a7800e 0x3a0c4054b138fda 0x117c58983a7109e) (w 0xc2408c8c2a874f 0xa243ad84930c1e 0x21443ca8a2d0a52 0x2cae30e845f032e))) (q (q (w 0x7f422f8a3d0fed 0x39c4668209074e 0x306c5958a989837 0x82422f83a703fa) (w 0x28b21d3c8cd01ce 0x28b254cce09101a 0x2dea516cca70f32 0x1d1424884f90782)) (q (w 0x1d1c3a58a970a52 0x25f433e80e708be 0x39c23b848f145a 0x1d3a516c61d0cb2) (w 0x28b43c4897d194e 0x19640738477091e 0x1d42516c3a7119a 0x142c51f4b2b9cca)))))) (q (q (q (q (q (w 0xf041d2849108f6 0x2a645958d891842 0x28b46f6845f08aa 0xe9c33e88cd01ce) (w 0x202c4be875c945b 0x28b43cb88a5194e 0x39c23b848f074e 0x20221d3c8cd0cb2)) (q (w 0x16540cb870f1ae2 0xa243ca419782e2 0x65c30e81fd147a 0x65e104845f122a) (w 0x229618488291211 0x1e24653874f1626 0x15b422f84b1032e 0x39c5fd81e31b0a))) (q (q (w 0x16c42b5857b074a 0x13e45e04197874e 0x12c633e8d850b62 0x13d43da84551c2d) (w 0x19f4258889509ca 0x15ac5fd857b032e 0x65e1d385b101ce 0xe9e2628beb0ecd)) (q (w 0x17c2258c0911251 0xcc41c8828d131a 0x24ca466c4c5112b 0x562494c2e3193e) (w 0x46449487651b56 0xc1417187c50ec2 0x305c0818dac92fb 0xc2c0488781145b)))) (q (q (q (w 0x221c23e876509a6 0x28fe22f88571026 0x124426283c11b8d 0x104073845f08fa) (w 0x19dc078850b0c2a 0x7242c44a998c5e 0x185454c8b13838a 0x65c4be8a3f0b8e)) (q (w 0x218c5564a3f81ce 0x4ac60a815d0a26 0x117c06980e11c56 0x24460b8e769533) (w 0x1d945bdc30b1657 0x1f4c42b88131532 0x334073819712fa 0x2ebc5f54c1b947e))) (q (q (w 0x65c71588090f16 0x23c46ef4baf8a16 0x2dec0cb8baf0eb6 0x3c4066819701ce) (w 0x1854589862f0cee 0x25f451f8c1b0b8e 0x11f2478c0e7032e 0x28f24bec45f1532)) (q (w 0x28fe07381fd08be 0x5643ad8c9f1aa1 0x1f1408c88f1147e 0x2e0a51fc19701ce) (w 0x3346bb8e770a82 0x1f1430e8119147e 0x15060cb80e7060a 0x3a0c1d28b770ea1))))) (q (q (q (q (w 0x28b251fc45f122a 0x117c74187710122 0x28b651f830b1872 0xf4447985e507c1) (w 0x41c07b872b124a 0x24460b895d1cee 0x221c262875b0616 0x202448a83a508fa)) (q (w 0x39c22f8a2d0f7e 0x17962a088f1032e 0x117c74182d30ea1 0x28b66bb8b2a924b) (w 0x65c07389250616 0xe6c7154925819a 0xe6c5bd875a8737 0x24943df880906da))) (q (q (w 0x39c2a085e5019a 0x343a2a0c8f1032e 0x2cbc2a78d150846 0x47c267815f12c6) (w 0x117c48a81590a9a 0x1d922f2c515116e 0x39c3b087c5194a 0x1d841828dab032e)) (q (w 0x24a4073819705c6 0x65c07387610f8a 0x11f40e48e5c916f 0xf045c188330e92) (w 0x150433e845f189e 0xd843e281190c3a 0xc140fe82b7188a 0x39da3a4c0e7032e)))) (q (q (q (w 0xf040668b831aee 0x187408c8c4f0e92 0x39c0cb83050f8a 0x2b8c1274749916e) (w 0xa6c71848b792ba 0x171c53248f1916e 0x24960e281c90fa6 0x172c6548de91c65)) (q (w 0x1eaa494c2490536 0x39c49488b7110e 0x13141aa87490a8e 0x19f40cb845f08fa) (w 0x1d2c4784a3f8a82 0x11f42628355147e 0x19f40cb80e708be 0x24041104a3f8a82))) (q (q (w 0x372c49383570c0e 0xe7c62942218cfa 0x2a2c012801b0746 0x3c46cf85350a76) (w 0x2494110862f0b8e 0xdb41cd42218cfa 0x1daa1cdc4f91452 0x1dae06681c31376)) (q (w 0xe6c1aa8929116d 0x88433e854708be 0x28fc3b5874901ce 0x38e21cdc1970a82) (w 0x139427a8c871342 0x115449588f10cfa 0x1dac1cd875106da 0x65c0738a3f0442))))))) (q (q (q (q (q (q (w 0x8863a485410cfa 0xc2c489830b02a5 0x11dc24787490442 0x54e2a0819701ce) (w 0x84012801b0745 0x181c52b8dbd0443 0x381c63784e509ea 0x19f40a981e11b0a)) (q (w 0x39e07381970a82 0x388a0a9c6070ca5 0x31140cbc60f057a 0xf121cdc1fd121e) (w 0x324c2a745418dc2 0xe3441e81588e93 0x20f621186f08ed7 0x21d432e8b391299))) (q (q (w 0x24a61b98786924f 0x349c16781d50fe1 0x324c2568490929b 0x124a256c6e10dca) (w 0x18c432749bb8252 0x15ac1d988b8947f 0x16c407484809533 0x3f423688f695c7)) (q (w 0x2cae021848c9627 0x1e7a5bbc3bd13de 0x13ec30e8e3b12ae 0x1534285879109d2) (w 0x2dee07384c51292 0xb3a5d7c0e70f21 0x100a60dc3910422 0x187471f8c550b6e)))) (q (q (q (w 0x194c318865702a6 0x1e0e28a87829873 0x2dec60d83311871 0x1e225bdcd9702be) (w 0x2dee5bd8c799b2e 0xdc427f88b51025 0x2bd46c08771071e 0x1a341988333067a)) (q (w 0x5640398c1b023e 0x20344028cfd02be 0x39c5bd80070fda 0x18bc546889a916b) (w 0x22d645a8e509137 0x2eba546c46512c5 0x19dc3cf4b7b9b2e 0x3604147838f120e))) (q (q (w 0x1e6469c868d1836 0x1cc08f878d0f12 0x22d467e815f02b2 0xd844fe48b59b2e) (w 0x1e1a4fec38d0596 0xc0a45acd97116a 0x7443ae4c7d8552 0xcc413282cf17f6)) (q (w 0x2b6a64ac5b90caa 0x2464331828f084e 0x32543ba8361071e 0x15342a78407098a) (w 0x2c3b285150f06 0x226a213cd390ebe 0x3c4487850b157e 0x1d1256dc62f0082))))) (q (q (q (q (w 0x1d2c56d4387870e 0x1d342138adb8cee 0x21d42168584884f 0x124c24b88c108ca) (w 0x161628a8b31080e 0x2c2c28adb0ec9 0x34e421381190ebe 0x1d443a6874f0626)) (q (w 0xcf460d4427916a 0x22d627884ff0ef6 0xbf41b08215071d 0xcc430e86530c16) (w 0x39c3c888b51836 0x57c09281190626 0x215a17ec1250f0e 0x1e7a305c67d0cee))) (q (q (w 0xe3a45ac8b51a26 0x1a34199890715ea 0x214440e8d391836 0x39c3c888b50cfa) (w 0x22d41988c1a916b 0x4a408f812500e6 0x109c3c382fd02be 0x1e2c0928789024a)) (q (w 0x2ab217ec159024a 0x19f461c48b58856 0x1d3c08c89fd0662 0x1d5c27887510c3a) (w 0xbf4213875b01ce 0x2b8c3ae49fd8626 0x1d5c27882cf03a2 0x1d3c213875b01ce)))) (q (q (q (w 0x1d1a60dc2fd0e9a 0xcc446587650c5a 0x1d5c27889fd1836 0xbf4213875b01ce) (w 0x328413481ec85fb 0x8fc1bd44278456 0xdee140824e847f 0xb2c59c83711b21)) (q (w 0x17ec2fa846510ea 0x145451e8b31080e 0x13a427d8da093fb 0x30e47088c1b89fe) (w 0x1dec4a48780992b 0x325264fc4c509fe 0x2afa64ac1fd067a 0x1fdc3ff8e3f0a2a))) (q (q (w 0x1daa650c61d0f4e 0x32543b5c2cb0552 0x1d840fe861d1942 0xa345e44b7b96f6) (w 0xb3c0e5839102be 0xcc463c81fd1793 0x2d743294b7b96f6 0x28f41cc89fc96bb)) (q (w 0x7f43cf8515165e 0x27f66cb87951b2e 0x27f23b5c33d0ed5 0x119449349fd8cee) (w 0x14542038a3d0bea 0x1fec3f787f70ffe 0x249e0fe867713fa 0x27be2b581e313dd)))))) (q (q (q (q (q (w 0x249e17e892716f5 0x170c2c5888513a9 0x17d443a865d06c2 0x275630e8515147a) (w 0x27f627884f90eed 0x399c2c4828b0705 0x187432981530c66 0xcc433e89fd03fa)) (q (w 0x39c0ac81191792 0xe0e30e81fd0ed6 0x28f61d1839f1065 0x1d9c3c2826b1ca5) (w 0x232c31786790c9e 0x365c3b589fd0706 0x31e40fe861d01ce 0x1b0a1c1c92705fa))) (q (q (w 0x2f7233cc3350682 0x249e2db8af10c12 0x1e2a5bdc291071d 0xe321c1c3831b2e) (w 0x19f471f833112aa 0x13c43a8861d0e96 0x25561c180e70eae 0x25545e4c7610ec9)) (q (w 0x25561c1875105fa 0xb2a5eec1fd13a9 0x2f745e44c79855a 0xbf44aa875b0ea2) (w 0x183c62242fd8706 0xf042e183610b22 0x124c24b88c110ea 0x335455c43838c3a)))) (q (q (q (w 0x33c40958aa90b86 0x221c17e45918256 0x119c69b86ba92ab 0xc540fa8b470d6e) (w 0x9dc016886304b2 0x332417588dd183e 0xb8c00382ab11a6 0x392c46042778256)) (q (w 0xb3a18acce31352 0xc5246ec33b1b4e 0x1d1a18ac5150256 0xbf4554c2ab1056) (w 0x273217ec9550e9e 0xe1a4aac51510ea 0x382a1c3c331067a 0x38f43b849cd89fe))) (q (q (w 0x2f260e281fd03f2 0x151264acca70ecd 0x30f470888f708d6 0x123c32c8ca189e2) (w 0x3342788bc9192a 0x1e52654c2fd01b6 0x32a66548cb5994e 0x33562788ae31cf5)) (q (w 0x100c01080250739 0x38f21dcc3bd0772 0x329c66a43bd8402 0x1e42654cca9196a) (w 0x39c6548cd5994e 0x16c414d84269953 0x13fc5e08e3d1792 0x2f743d58771061e))))) (q (q (q (q (w 0x109e65482fd01b6 0xa4c57a8dcf0b09 0x2cc461c83310722 0x1dc43b68773193e) (w 0x145459785470cb2 0x27540e283bc8b0b 0x179c2d88e80877b 0x38f42a785cb087e)) (q (w 0x161427f83bd0f56 0x37c06d84270a2a 0x335465482fd01a2 0xe6424843bd81ce) (w 0x329c3c54397872e 0xef433e8cb48733 0x109e0288aac877b 0x55c24b88c1085a))) (q (q (w 0x55e28a80d101be 0x1be46498a8d09c1 0x57409485a30dc6 0x2f741cc458582ae) (w 0x19542d88e7a8733 0x329c0ae81190f06 0x325427f835102ae 0x36c4ea81c50402)) (q (w 0x153c2c2894882af 0x39c31e8157000e 0xe6428a80df01b6 0xef41cc831319aa) (w 0x55e6df82fd01ce 0x55c1ccc36d0b21 0x7440e6800482af 0xef63168794800b)))) (q (q (q (w 0x2bd22c2c62d0f21 0x1dce1c8838d06ce 0xb8c00382ab0009 0x226c72289cc800b) (w 0x1e523c1c62f09fe 0x3682460c2ab1786 0x3c40d185b70a6a 0x1dec31786151286)) (q (w 0x20224e6c60b0f02 0x1efc42b87831182 0x38f41018ca09183 0x80e27f87d30f96) (w 0x14d401084030f95 0x250c07881a30b6e 0x2304101862f0c2a 0x36c066848f139a))) (q (q (w 0x80e0ab860b05fa 0x2014460c3591201 0x142c29a8c8b16be 0x10407881a306c2) (w 0x1ddc41b862f0c2a 0x182c10187b71082 0xbf406d815701ce 0x27364318b468407)) (q (w 0x124c24a8513084d 0x1442118b20951b 0x2fac0ae854f080e 0x1e7c09288790a42) (w 0x123c43288311546 0x1e0c1d38c8c955b 0x1d841bf8313144e 0x2ab431786770082)))))))) (q (q (q (q (q (q (q (w 0x55c31e848f0c3a 0x80c17e80df01b6 0x1e0e59b8652874f 0xd84664877109fe) (w 0x2ab431786770082 0x36c0ab863d074e 0x80e10182fd01be 0x57418c804b1649)) (q (w 0x1484128838d071e 0x243c09281a70356 0x142c64588050f22 0x19dc02080f106c2) (w 0x20ec3db88410c5e 0x55c0738203102a 0xbf406880df01b6 0x80e4158790834f))) (q (q (w 0x1fcc17e80cd0dd5 0x55c3ff80e70f4e 0x18bc3c14319834e 0x1041b083a78cee) (w 0x55e0ab81a70ffe 0x1fdc0ab84c517d5 0x55e0d387890632 0x69e28f84650925)) (q (w 0x2c340869b01dd 0xc6401882c88633 0x18840598135070e 0xdcc505862d1396) (w 0x1d3c0738757152e 0x1d6c3a3867d0a52 0x4d60ab876505fa 0x313433189191701)))) (q (q (q (w 0x1d1c1b98bf9080e 0x1d7c0058bdd0e9a 0x255217ec51502ae 0xbf43a8838786da) (w 0x4d60ab8765026a 0x198c0f78dfd12c5 0xdb428a863b10ea 0x14d42db8c8685fb)) (q (w 0x1d5c4a18d5f0a76 0x18b609a80e702ae 0x18b43ad8adb0269 0x2aa43a8413582ae) (w 0x4d60ab874f026a 0x36920abca490921 0xef2316c3090282 0x55c33143bd8232))) (q (q (w 0x424395415790ea 0x2a5c3b8468181f2 0x10d40104783925a 0x353471f44118822) (w 0xe3c1c883610662 0x13c41848e21051a 0x234221ac61d0cfa 0x1e1a4a1c67d09e2)) (q (w 0x282a513c76d152e 0xcf432989110c42 0x24ec1c84a498662 0x25e45138a491526) (w 0x2b8c4a181b3035e 0x19f42788135086a 0x38fc1918e20886b 0x19f427881fd0612))))) (q (q (q (q (w 0x1e0c3c543238c3a 0x1e0e4098943035e 0x1e7c49dc33d17ad 0x1e0c155882b0ece) (w 0x4d44a181af086a 0xc245268908886b 0x1e412280988f07 0x11ac395818d0836)) (q (w 0x6840ce848d02de 0x4146218b13006e 0xde198833d0ef6 0x195416786091609) (w 0x16c45fd80e90396 0x17aa01bc0371c3a 0x15ac2d88e431c1a 0x13ec61d85c91c3a))) (q (q (w 0x1efc3c1803709d2 0xde09a83bd0c3a 0x10b403cc6c516d1 0x198c43a84911622) (w 0x24441b9852912a6 0x3a619e83330676 0x3a40c6ca930f29 0xde4288135006e)) (q (w 0xdc40488990f29 0x1f5201bc43510ae 0x254c3f682970646 0x6cc39a87a7125a) (w 0x1fdc09a89430f12 0x161201bc0370ffe 0x390c64140e98232 0x164c45788390ad6)))) (q (q (q (w 0x18f407487830fba 0x210441b87b7026a 0x1e42074c0e7006e 0x3a440283bd925a) (w 0x3a607380371082 0x6bc3c88a970eed 0x21043f9813501d2 0xde0738037106e)) (q (w 0x25a074c0f9090d 0x61e2d883b3030e 0x106e274846b0909 0x3c2216c63117c5) (w 0x142c64544358a6a 0x113439e458586c2 0x113614682970bda 0x13c453d86110ed1))) (q (q (w 0x1e0e22483e48ed3 0x30ea44cc3c90122 0x336a524c4e909f6 0x1e7a526c6eb1516) (w 0x331c1d68a4d153e 0x13c461e8d891842 0x1d945dc8d2e9517 0x2a2e2788c3d1516)) (q (w 0xd6c23583250659 0x2ee4465889b1ae6 0x1d3c3ff8943035e 0x2b1a196ca8b09e2) (w 0x18644878c870a6a 0x1d943a88bb91136 0xc8c409489b89e2 0x308466383ad149a)))))) (q (q (q (q (q (w 0xcb444d8c3d1b12 0xd54478432389e2 0xe7a44dc4f1065b 0x121c07c816711d6) (w 0x331c2a281ed08d6 0xd440da41679b12 0x362414d82a511e6 0x10ec21b87d314c6)) (q (w 0x13c44688c3d037a 0x23ae05d81149197 0x1f02478c4030741 0xd5445b47c18a76) (w 0x23ce2858496916f 0x337c198833d16b9 0x20ac3cb862f0f0e 0x19e46304a4d8556))) (q (q (w 0x135e26b85508cf3 0xda4531c28f071d 0x331c15346798cf2 0x145c1bf8e34854f) (w 0x18bc3d187870082 0x1e1a1bfc7eb0fae 0xdfa545ccf70b26 0x397a1bfca8b0b26)) (q (w 0x289c5498a0b09fe 0x2f3a513c5930f0e 0x28c37888db0682 0x131445b826d1517) (w 0x1b442a7854d080e 0x1e8c3ea87b90eda 0x14545988b2f0326 0xdfe1bf8a270b26)))) (q (q (q (w 0xcf41c683610081 0xd64526880a8f73 0x1ee43be84ff0ca6 0x1ee6317837f0f86) (w 0x202c513ccf70f2d 0x22dc2e78a4d97b6 0x293254bcb6d0f86 0x2a5c27488e90b9a)) (q (w 0x2ee43dc87f916da 0x1bc23dcc37f0f86 0xcf43688391052e 0x1bd43148e4c8f87) (w 0x153c20380a30f86 0x2164073863d0a9a 0x1f0e28a87e31042 0x153c20386d11515))) (q (q (w 0x2432368c5151662 0x1fe41c3880b054e 0x217c28a8abf0f86 0x38741bf87b9054f) (w 0x1ee61b88a6286ff 0x122a3e1c28d0159 0x17b216bc58105ae 0xecc16b45819976)) (q (w 0xb5c0c888d685af 0x16c45f188d70c12 0x13142d8889491d3 0x23143cf489591d2) (w 0x13145f585b1112a 0x23a4262894911d2 0x941d1857a912b 0x16c41dc80210036))))) (q (q (q (q (w 0x225644a837e8773 0x6443df8e7112b9 0x22541bf85b1118a 0xa7614e824e91d3) (w 0x24361bf82c30321 0x182448682d70fed 0x22541bf85b117c6 0x243622485e685af)) (q (w 0x174422689530f29 0xb5c524819112ba 0x1f843df837f0b62 0x64644a88e910ae) (w 0x235c52485c91219 0xdfc2d888950322 0xb5e5f587868323 0x1e9a1bfc08d07cd))) (q (q (w 0xdac3c3444d9726 0x225667b87868ba3 0x235e1988a930f0d 0x1b441b88b11071d) (w 0x123c33b87eb1406 0x151c0c887e50fb2 0x18a450587868da3 0x15342a780a30dea)) (q (w 0x1f64073863d080e 0x19dc50187eb0fca 0x1b4424785470322 0x1bd603985a28da3) (w 0x27d2474c0731599 0x28c2a7490d80e6 0x280e59788648147 0x28a368c5930da1)))) (q (q (q (w 0x19dc15340a38a2a 0x64636885470322 0xa9e32e827d0b89 0x1b62368c5f510ea) (w 0x21d6248849300aa 0x2ff2505c1050919 0x2a640c84a4d8766 0x2a2e67b879e8323)) (q (w 0x1a3a54bc3630d75 0x2c82554c0df01a2 0x101c24b84230996 0x135a265c54f0a9a) (w 0x1dc2658cb30886 0x33c34386850d2a 0x33dc3a340778056 0x135e37086b88997))) (q (q (w 0xecc1f04695878a 0x1dc23380f28d73 0x124c24b802b00a2 0xe5e1cb815d02b2) (w 0x246451b83710b89 0x2c3c4668a5686e3 0x171633b862f0b62 0xe3c1468cbb0bdd)) (q (w 0x10407883610a16 0x1b8631786770b8e 0xaac67b82fd0f3d 0x1c9c23580e885fb) (w 0xeb41e883c91ad2 0x13141f383e5198e 0x2442a7854d087e 0x64417e88130a2a))))))) (q (q (q (q (q (q (w 0x1ffa074c1350dc2 0x1b8407487ed070e 0xbac4e6815c81d3 0x225c06f80d106d2) (w 0xbf609582ab04ee 0x1b86185810b1459 0x3a40c88cf70e8e 0x23343708750919b)) (q (w 0x3c2370c0e90322 0x19dc2c2c0410b0a 0x1a5460a48cd8c5e 0x1dc07984671b66) (w 0xe5c01588630a26 0x2194095815902ba 0x39c31e88cd062a 0x1de16181910412))) (q (q (w 0x1e2c28b8125072d 0x64410480e70c7a 0x1b8403b880d0586 0x21d203bc00701d2) (w 0x12b438e86d106e2 0xe5c2a784070252 0x3a605185151292 0x36142bd88a50269)) (q (w 0x16c42b589ef195e 0xe5e06d876a86e3 0x331c50884ff036d 0x199c0478a3d0212) (w 0x4d4184862d1226 0x64403b81fd0a8e 0x244c0a28a3c811f 0x177c2ed44ad8c5a)))) (q (q (q (w 0x8c471b8b531c9e 0x19402c8a310b16 0x1f143b0861d147a 0x7f418282b7188a) (w 0x2e0c1ed84888bb7 0x11b407f8e371cee 0x11d4182861d0bb6 0x1d2c07487d28bb7)) (q (w 0x12b42ed87b10f92 0xb0c18284750f8a 0x824073863d011e 0xdc40c880770ec2) (w 0x24fa03bc0770322 0x57a047c1c30392 0x13c449340e99b92 0xdc654487948323))) (q (q (w 0x12b61f3805d07b9 0xc8a2efc8d90ec9 0x226a191c67d1196 0x6a191c3230cfa) (w 0x245a34ac44908a2 0xa3460646d188ce 0x1a04455872a8dc3 0x1d8661987948d03)) (q (w 0x30ec2ee85d9147d 0x7fc47e83e50b16 0x2924663868107a2 0x177670e88990122) (w 0x215c305862f0b09 0x4d42ed88090732 0x1efc70e85dd0eb6 0x2494191407780ee))))) (q (q (q (q (w 0xc8e0aa80770cb2 0x59c329824d06b5 0x10dc2a2892b0c62 0x30f459d84551b12) (w 0x59e278867d1286 0xd6e30686031985 0x2dac62a840312b9 0x18342358311165a)) (q (w 0x29ec3b485090c06 0x19f427883550322 0x93412488b686ab 0xcb633e832c8493) (w 0x7f4182861d048d 0x1ca41858d76848f 0x11b41ad83b50f96 0xcb21adca7b17c2))) (q (q (w 0x13c41ad810b0e96 0x13c43c2832c86b7 0x5941cf8a78886f 0x23443d987cb01f2) (w 0x13c46638e1f0cfa 0x123c191816682cb 0x59e03b813502ca 0x9fc2c583d113ad)) (q (w 0x22dc2e583550bde 0x387c0b2867d08aa 0x329c21b416589e2 0xd6c278832d124a) (w 0x1de03b816702ca 0x8b20b2c0b30631 0x93c52c88850506 0xaec15c839d1356)))) (q (q (q (w 0x2a6403b41678c0a 0xa6434586c680ef 0x1aec19982c88507 0x7d45a386b703aa) (w 0x2b4417481391b46 0x211a09cc2ab12ce 0x1f944068865169e 0x7d60a488be83ab)) (q (w 0x2c0a18cc5390939 0xc1411543238662 0x2e54334858a865b 0xd6e5e9869486ab) (w 0x211c4328c9d10b1 0x10dc2c981d4886f 0x10de268864683ab 0x8400d80250e09))) (q (q (w 0x16164f987fa8a13 0x167432f83730f31 0x172453f45db8b32 0x7562ed81d48bbb) (w 0x198a2edcba90739 0x251c23e460b86e6 0x1da62da81e88d03 0x27ca125c1f10495)) (q (w 0x19c103476b8b4e 0x30f23ccc5890b0e 0x21ac40947b189ca 0x39c3fa47c98f3e) (w 0x39c38d47cb8fe6 0x7c3dd886380ee 0x127244cc0230032 0x14dc555489b878e)))))) (q (q (q (q (q (w 0x226e29b889a914b 0x2ec46318ba90741 0x187c22383c71136 0x2d8c69548cb8a6e) (w 0x84012801b073a 0x1eb630f87ac919b 0x23465b880e716bd 0x1ec246cc60d0939)) (q (w 0x185c18c47b18a66 0x128c25c85428633 0x12cc5b144b9893e 0xe722a1c7a5141a) (w 0x124248bc14d0296 0x562493cbb51bfa 0x2ac2015c15d0056 0x1afa495c343066e))) (q (q (w 0x2b024a1cc0f163e 0x2f540ac815f009a 0x26ae72d8176928f 0x273669e806712b5) (w 0xd7a4f7c3471cc5 0x101c41e4a11864a 0x145c290887917f2 0x13401789588a43)) (q (w 0x5640af848308fa 0x256614886f0907b 0x28b64dc8b1f0f35 0x2e12518cb1b071d) (w 0xac0ae82b1009e 0x2b4c51882e905da 0x1814308849c947f 0x1c6c5a8802694f7)))) (q (q (q (w 0x29fe26284d109b2 0x2a665e6867f0be1 0x2aae40380e71009 0x8043ba828b178d) (w 0xcfc54947758482 0x54605d8150955b 0x72c2fb876b0b05 0x1dae19f82cf0596)) (q (w 0x8bc47780851479 0x28f6316830903fa 0x2ac60738077106d 0x2afe0e281c90b19) (w 0x2b063dd861b079a 0x2b1e29f853d1ae5 0x1bbc1ee8c710bb5 0x1f2a2edc3cd0c36))) (q (q (w 0x29823e5c7f500ee 0x14b2530c1c9038a 0xdb4393452d9166 0x249448983091506) (w 0x6401185930f46 0xdcc3c248b3803e 0x22cc5418d629227 0x2b344898d62959b)) (q (w 0x218c56048b39166 0x170c45989138f9e 0x22ce00f80190046 0x1e12530c3cd14c1) (w 0x1eec43187cf10de 0x64011801f14c2 0x8c2c4861d0e4e 0x7240e2801f0032))))) (q (q (q (q (w 0x2986262864890c7 0x22cc4318a650e45 0x6401181c9038a 0x218e3a581c9803e) (w 0xaac06b80eb0025 0x22ce231847c8027 0x2d6a532c4ef1489 0x13cc2464acd86ea)) (q (w 0xb74088835e95b7 0x70c0e38243089a 0x2cf2121c7a7049a 0x147c4dd424d89e6) (w 0x34426f868d08ca 0x1bdc06f80e301b6 0x34c070868c86bf 0x26ee2998c66889b))) (q (q (w 0x18d431b880f18a5 0x19ec07885c70c0e 0x2b8e2fa8494901f 0x1c92582c1090911) (w 0x1c92589c0f7020e 0x1c92592c141028a 0x1a12596c07d010a 0x3324079468581a2)) (q (w 0x2cbe171800715a2 0x39c59dc4d110d1 0x17761e985dc969f 0x2caa5a8cbeb0f3d) (w 0xecc4004b2b808e 0xaac5044b53812e 0x2bea5aec81316b7 0x36c4694b6989d6)))) (q (q (q (w 0x2cac2628d869703 0x1640a74b938396 0x226c1ef80bb0c3e 0x2d8c57d8d6d094a) (w 0x11a43e988c309c6 0x2fc45aa8158829f 0x1c8c52a881296ab 0x1d942ef816911a6)) (q (w 0x10c06684690396 0x21a25e0c841196e 0x150c3c084fb0692 0x295439180bb01fa) (w 0xb3c46988130c3e 0x150e06684690fa6 0x3fc39183cf16a9 0x53c42b85430ffe))) (q (q (w 0xecc0e58bc102aa 0x32dc02180cd001a 0x52c57e414f9082 0x2bf670d8ba68a87) (w 0x2d5627e84eb0035 0x25e244dc61b1135 0xc2c6114bc1829e 0x2f262598b149787)) (q (w 0x10ec1f2821d0b15 0x2d8c3da8b150866 0x1f4c1d684871792 0x1cda3dac04708d2) (w 0x9145c0881303fa 0x7b43b287810482 0x3e407e80bf0ffe 0x128c1eb872313ae))))))))) (q (q (q (q (q (q (q (q (w 0x11a40e587d30c36 0x53c5e087b5008e 0x72c469414f9082 0xf942f0858a8e6f) (w 0x1cdc3ff82d50462 0x1c8c032806300b2 0x53c48b80bb1026 0x1f4c02387b5019a)) (q (w 0x2aea0a7cbc11082 0x1c8c45e84b30176 0xec02c821d15f6 0xf741f1844908a2) (w 0x186c5a683cd162a 0x53e4208bc1029e 0x178612e82570721 0xb3a39bc56b105d))) (q (q (w 0x2eb23dac0db0692 0xce412548bd88da 0x257c4f780d101be 0x1ffc15582eb11a6) (w 0x21a40e5883110ca 0x275e3f5812b00ee 0x11641e8807b07c1 0x1b621f0c99900f7)) (q (w 0xcc453049998856 0x11b407f88e11982 0x2ff41f085a70e46 0x21a44bc81e70766) (w 0x554188812b00ee 0x213410489d705c6 0x26621f0c841029e 0x12bc57184931922)))) (q (q (q (w 0x1924322840b0bea 0x17cc2bb44af8ae2 0x379c6d845f38c8a 0xd8c17586bb0d6e) (w 0x266609582e906d2 0xd0c2d584af0be5 0x28c2257c12b1332 0xd0c37288db1ace)) (q (w 0x19142bb85a10816 0x217c41888651a96 0x72c5ad87ff03c2 0x17e42fb83e10fd6) (w 0x17ec24a842b0562 0x1dc434812b1122 0x102e0a7884d1082 0x29e442b898d1531))) (q (q (w 0x44411382db044a 0xcc432083450f02 0x8962d387ff10d2 0x1b14113c3691461) (w 0x16ac11286470ad2 0x12541e0842b0816 0x17dc2fd82b11122 0x20c443284af0552)) (q (w 0x1ffc0f0885f0256 0x210403b886916b6 0x1fac0e5814f109a 0x365c3cf422587c2) (w 0x30fc12343e1819a 0xf840bf83310817 0xa621f0c84d0ffe 0x1a3436481291b2a))))) (q (q (q (q (w 0xe3413886c30d76 0xb3c06f84af8722 0xf8419f82af055a 0x72c41888650fd6) (w 0x164c426807710d2 0x210403b88690b56 0x894409814f109a 0xf84526885e87c3)) (q (w 0x2bea1f0c8410b4e 0x15a662a85b317ea 0x18742b58a4d0766 0x1e04088817f12f2) (w 0x131419883450ffe 0xf846a5864513e6 0x210403b88690bee 0x894409814f109a))) (q (q (w 0x15ac2bc856887c3 0x2da22b4ca4d0c3a 0x18742b58c550b66 0x5fc4bc8a4d0ad2) (w 0xcc41a287810222 0x28243ff82251026 0x1dc43481cb07c2 0xe44420814f109a)) (q (w 0x1534212844482ff 0x6c42af44458aa2 0x116442b850b09e6 0x1cc07985210da2) (w 0x1e7c4c48d9700de 0x21943f582970e86 0x72c1f08a091062 0x2134420807710d2)))) (q (q (q (w 0x1ce0c7817f029e 0x1e7c4c4806b182d 0x1f4c03983051776 0xf8450487ff056e) (w 0x210403b88690396 0x894409814f109a 0x14861b0824680e7 0x1fac03780d915e9)) (q (w 0x26245a08d970816 0x21a41a2883110ca 0x102e5088c8880df 0x1cc3c0806f0f3d) (w 0xf8450487ff02fe 0x21a40e582251026 0x21040a7884d00ee 0x1ce1548db680df))) (q (q (w 0x3364499840b0e45 0x1ffc15b81d903be 0xc2425f80731412 0x1bc3b281cb1026) (w 0xd141c68361031e 0x2134420807710d2 0xb8c3e44073829e 0x1dc434817f868a)) (q (w 0x1cc420814f109a 0x89603f872280e7 0x25e40b488771036 0x144c20486f08553) (w 0x18943248b910aa2 0x13641c88647052e 0x20c443282a910ae 0x1dc43483450fd6)))))) (q (q (q (q (q (w 0x2134037876500e6 0x1532039c841029e 0x5a411242a99546 0x89601d809112f2) (w 0x131427982a910ad 0x24cc18489088553 0xf863e98cf71026 0x35044148b5d0ffd)) (q (w 0x1e7c1f088570dba 0x1dc43487d31416 0x21340e582a9020a 0xa4467a82ce8553) (w 0xe4415682af052a 0x77c3ff833f1412 0x72c43282a90052 0x1dc037876510d2))) (q (q (w 0x1e04420814f109a 0xcfc5c9429580e6 0x1dc43481df0ffe 0xaa6420814f109a) (w 0x204c499830902d9 0x1ffc1858176855b 0xab403b886916b6 0xa543a181ad0552)) (q (w 0x894082884d0396 0x1bc3b280730f02 0x2bf214ac841029e 0x22c403286030c1a) (w 0x1234414830d0dfe 0x1f4c279817702de 0x2a2c40942a9820a 0x1a6442b884d060e)))) (q (q (q (w 0xf865458932855b 0x215c1f082ad02d9 0xd72156c105109a 0x684192826505a2) (w 0xf840b682ad0336 0x66e082884d10ae 0x215c0cd84c516a1 0x4f20cdc84d0552)) (q (w 0x101c5ac83430992 0x284c5a08beb17f2 0x215c3cf8aa30e86 0x20c443281af035a) (w 0x2fd4445413d909a 0x5c3cf8beb098a 0x2caa01fc03f008e 0x66c01f885709e6))) (q (q (w 0x89414a87eb027a 0x21a40398781020a 0x213403b806f0eca 0x31a01fc841029e) (w 0x15cc42f406f8a66 0x24541d282cf0ed6 0x34aa039c33f01c6 0xed4582413d879a)) (q (w 0x66e2758486829f 0x121a112c10515b5 0xe7a14ac46d01fe 0x2aba05fc043017e) (w 0x2fbc0bb8487007a 0x8960d784f3044a 0x2c8a154c59310b9 0x142c59342ad8cf6))))) (q (q (q (q (w 0x1344376855086bb 0x102e0a184a287c3 0x12fe5b183c70035 0x12cc21984131ae5) (w 0x15ce53b87888ad3 0x153a080c10102dd 0x5408a45779322 0x37d45228d728af3)) (q (w 0x35ca2d0c7b1148e 0x92a2f9c44b08a6 0x19c4c145f98562 0x1242033c5870b12) (w 0x2f9235dcbb514a6 0xeb46b946ed88a2 0x11a444d813d05ce 0x177630d85dc8dff))) (q (q (w 0xf723a1c5b317f9 0x3458a83cd0ad2 0x5743a7400d8766 0x4645be806b0122) (w 0x142c65d8469117e 0x360068e29162a 0x3600686ff0fed 0x7a426280430915)) (q (w 0x1ff42d385b512e6 0x15b44568bfd0afe 0x11a424e448b8ad6 0x15a630f8be6893b) (w 0x11543fb84c51319 0x127630d849c8dff 0x2ff23e4c88910fd 0x48c44745b58b6a)))) (q (q (q (w 0x4f43e547d386f2 0x15de2bb87fe90ff 0x2b1c07848898cee 0x274c28c89469117) (w 0xa3436f87f709a6 0xcc43fc87fb0722 0x1dbc00687f31316 0x38a430d8b8306a2)) (q (w 0x223e3d387cb079a 0x19dc2e38c591115 0x152a445c7cb0c5e 0x1fdc21f84d31322) (w 0x1d3c6c4809107ca 0x1e9c1a8876f111e 0x186c5c1800d0fe6 0x1ffc3e583cd1c52))) (q (q (w 0x175c329488f9116 0x222c2bb48ad8caa 0x24264e287ec8aef 0x251e2c6883303de) (w 0x24260f781fd1211 0x242430388ad0b15 0x264c2628549128e 0xf3430d8e290aee)) (q (w 0x222c3ff87cb111e 0x21fc3e68baa8a93 0x15243fb8d5308aa 0x1f2c1e6800d111e) (w 0x11242168d728a93 0x16c437685f10dfe 0x10fc444442d8a92 0x10b42a48c830fee))))))) (q (q (q (q (q (q (w 0x182e28e860a8aef 0x1ffc64187f70f12 0x17ac2e1842d0cee 0x10b62a485b10aee) (w 0x1ec22bbc56b1c85 0x1bb63e587f71aa6 0x6d22e2c5c50ffd 0x13d43d384bf1b12)) (q (w 0x1bb42df8dd70b42 0xa6c15287f71aa6 0x16c42bb8d990c66 0x10b43e587a70a92) (w 0x1e244a985c48aef 0x1524216828d0aee 0x15260198394885b 0x153a2bbc47b08fa))) (q (q (w 0x2b743c445bf8a3a 0x1bb659f83e28b8b 0x1f4a3e6c08717d1 0xfdc62447d38a3a) (w 0x21fe30b8b1687ef 0x1982444c5cd0a7e 0x1bfc2b042a7854e 0xf5c37e45618ac6)) (q (w 0xafc0a582fe8dfb 0xf2c35c488b8c3e 0x14342bb46b98102 0x424540457788be) (w 0x22b630d84a0911f 0x130a2bcc01d0af1 0x28fa05ec485017a 0xdbc3cd44c384aa)))) (q (q (q (w 0x1e6e5a0838f0722 0x2d32484c6771771 0x1a124a3c3b5122e 0xf34376468581be) (w 0x50438d46ed8dde 0x9841bd4983828a 0xdee11482618642 0x27d406f802d11a5)) (q (w 0x1d6406d87789317 0x34ec13e871e931b 0x147c51b886d054e 0x484701427d8c46) (w 0x48434342a78236 0xd94345411b8236 0x13cc3e8436586de 0x1dc40a47d18362))) (q (q (w 0xf4469a4991905a 0x11cc49a49998c3a 0x25062398940926b 0xadc16d82f30d21) (w 0x1a8c145830285e7 0x92145c61d0402 0x20bc351c439143e 0xb6a4e2c4730ad6)) (q (w 0xbc615b832105e2 0x15f420c8c550049 0x29d416883218afe 0x18242b5861d0192) (w 0x11cc062847108da 0xbc44e28588818b 0x15ac30e80c1018a 0x20bc35185888183))))) (q (q (q (q (w 0xadc06086130c72 0xc82062c61d0ad6 0xbcc05d8a7505aa 0xc9c31c8329018a) (w 0x18740608613141e 0x1dda060c2b70ad6 0x2fdc12740c5868a 0x304011856b0402)) (q (w 0x93c16a8d748193 0xadc05d828b05fe 0x15ac06480c10046 0x9ac16f428b8c3a) (w 0x1e52135c1e50afa 0x364c12742d194ee 0x304064828b04d6 0xadc2b5861d0046))) (q (q (w 0x3262b589988183 0x3242d8839d0af5 0x3042b58d851c32 0xb56653879c8517) (w 0x38641cf42f190d2 0x16242c381c5040a 0xbce060856b0c3a 0x26641ce43218b8e)) (q (w 0x794135857f008a 0x11606082b70ad6 0x188c32e85290f1d 0x32439287230e42) (w 0xa2c17985c30182 0x3262b58e190642 0x79630e83d71a69 0xe741dd85c90035)))) (q (q (q (w 0x1cac53f897284d7 0x38ec2d88721119a 0x79c2d383f907fa 0x266c135857f0af6) (w 0x2afc1008045049e 0xadc30e858d0b0e 0x15ac06481e50182 0x29aa022c0c9079a)) (q (w 0x2a4418040c1828a 0x1d62064c2b71382 0x1f7a135c75701ce 0x1632145c7dd01ce) (w 0x1a6420f42f380ca 0x121427585788643 0x249a193c46b0912 0x252a194c45f03fa))) (q (q (w 0x197c13a842f0956 0x18f4581838b0cc2 0x228431189f3081e 0x13bc6bc43bb867e) (w 0xaf435443d789c6 0x30ac17c82310833 0x107e51e83090122 0xf8a2dac3b30b69)) (q (w 0x107a309c39f073a 0x102446d441f83fa 0xe441c6864904e2 0x27b232ecc0f163e) (w 0x36c2027c051009e 0x388a26bc3c509ae 0x249231bc6070c6e 0x15c59746998cb2)))))) (q (q (q (q (q (w 0x2ae444382ed0056 0xa044c246a38256 0xbaa140c2ad01e2 0x1c7a354c2e91b62) (w 0x191238fccb915ee 0x20be1a1838b04ae 0x221e1b683450715 0x18740308287040d)) (q (w 0x1862c3858b087a 0x2c924e2c4f11491 0x70c05f49d78292 0x26ee23789ba817f) (w 0x1f22205c4710815 0x15c26b47c98a7e 0x1e62cc807880af 0x176a201c4031199))) (q (q (w 0x35dc06441c5838a 0x8e611c89588193 0x2e720b3c1c702cd 0x2c1c4a141c78472) (w 0x4e00580128473 0x5aa26bcb070cb9 0x11541564047808e 0x166c717880c8bb7)) (q (w 0x38c3fe459b8b3a 0x214c3b5465d8ec6 0x2092466c0e310a7 0x11e460c8d870b4e) (w 0xb7a23cc33f074a 0x39c48a80cd0646 0x20441cc88688647 0xf0c69e847b1a8a)))) (q (q (q (w 0x117c0738c4f0782 0x3846dd85a3000e 0x8242ca87030e1e 0xc8c02280070ada) (w 0x15ac70c8bf702ce 0x24540f08aff074a 0x19a191caff074a 0x1d942e382ad0c2a)) (q (w 0x60c16e40678616 0xcc463b4183874a 0x1d8c48a80cd05be 0xc8c0c1830b00ce) (w 0x2fec1d281670b4e 0x2bfc0228bf71c32 0x15ac22a80e703c2 0x59e6b8891480cf))) (q (q (w 0x12442928d4512c1 0xe94627859b08f6 0x39c6c48c210782 0x188c63d418388be) (w 0x60c3b187510e9e 0xc8e005845f01ce 0x12a41e1c5250d99 0x188c64383291946)) (q (w 0x32043b1875f0792 0x1c0c0738323147a 0x8242ca870b0276 0x218c00580670ada) (w 0x317c6974825986a 0x250e4318765101e 0x204a4acc535101d 0x944ac87ff02ce))))) (q (q (q (q (w 0x28f430983c9074a 0x362461088770f66 0x30d441289430122 0x8242ca870f0ad6) (w 0x218c00580670ada 0x1ffc5ae886882cf 0x60e073862d0306 0xc8c1948ca30785)) (q (w 0x1d8c3b2875f0c46 0x184a387c00b01ce 0xc8a412c0910f66 0x20943b287291332) (w 0x147c194482590c6 0x1d8c3b2870f0646 0x2c07388250306 0xab410c895a8307))) (q (q (w 0x72c0f181830647 0x1c0c2b5845502ce 0x8242ca870b0276 0x204a0b3c0670ada) (w 0x27a20c1c7ff1c12 0x39c46688110256 0x328c28f83c28653 0x1fec3f686231c56)) (q (w 0xf0e00380e70ffa 0x7bc0fe81830652 0x15b410485950e16 0x1154191816700ce) (w 0x351429289268653 0x26bc408880d0d12 0x39c00383c301c6 0x17dc4d6470f88be)))) (q (q (q (w 0x46409486d70606 0x38c22f8c4f02e2 0xaf40588c4f1a42 0x93c1e0839f0b86) (w 0x320430e8bf31332 0x1c2c2b5870f16d6 0x15b410485950e06 0x1ffc03988688daf)) (q (w 0xc8c19486d70e07 0x70c0e581dd03c6 0x59c033845501ce 0x39c55e87028387) (w 0x142c4c38d6883c7 0x203c62f89590782 0x24940f181831a7a 0x30d40b380670ad6))) (q (q (w 0x233440841838386 0x60c03383c301ce 0x8242ca870b02ce 0xf0c07182770ada) (w 0x165438580670306 0x19e0b3856d0412 0xd8408c8c7d0bf9 0x117c3118a83189e)) (q (w 0xf044e88c4e8387 0x170c0e180e71902 0x7f430e8bf30782 0x59c0c180671902) (w 0x8242ca870b0276 0xc8461a40678ada 0xa243ce413b8b66 0x39c2b5861d08be)))))))) (q (q (q (q (q (q (w 0x11f4583854882cf 0x1a7c1ca418388f6 0x214c3ea874f0ff6 0x151c4888d1f122a) (w 0x165c2c241c38ada 0x70e0e1855e83c7 0x14a40c184c509ba 0x1aec285851f0a4a)) (q (w 0x18740b386231946 0x15b422a845f008a 0x70a0b3c0670ad6 0x115443a850b0a52) (w 0x166c3118ca300ce 0x137426684c502ce 0x316a0e1c45f08f6 0x117c680887517fe))) (q (q (w 0x38043b48bfc8643 0x1b1412a82168647 0x162418b826d03de 0x169c2eb8c770f32) (w 0x302c2e18dc08653 0xca42c181e904a2 0x30f42ca85fd0646 0x3c0148035005e)) (q (w 0x1b941ca84c50e12 0x60c36083f50dd2 0xe94190850b0a3e 0x15ac2b684550386) (w 0x188c651800700ce 0x117c68081670b36 0x70e0b380e71bee 0x1d0a190c3c900c1)))) (q (q (q (w 0x39c6fb4323875e 0xe643a3432982ce 0xe5448a43c390de 0x370a001c003016a) (w 0xc35e831d062e 0x1b9400787190bfa 0x203437486cf0d9a 0x340425480070786)) (q (w 0xc5e22f86231946 0x157a18eca0310e9 0x14a418b83959222 0x131426e831d0a16) (w 0x11542a384a90306 0x34043118ca30cb2 0x151c1ca431788be 0xc862e48320872b))) (q (q (w 0x321c1b6850907f5 0x14a41ca83211ad2 0xc7426284dd0a16 0x1c32c84550306) (w 0x117c68086231946 0x316c12e827c8643 0xc5c19083f31a12 0xb0c19183291a02)) (q (w 0x15b422f81670386 0x2dd20b3c0670ad6 0x13346848c5b178a 0x34f20e1c45f07d6) (w 0x94010801b073e 0x2fb43cf425d95f6 0x184409827d8a16 0x38ec12e83c918be))))) (q (q (q (q (w 0x2494033856b08aa 0x9fc3cc406182ce 0x18218bc5eb0b12 0x362c23e40618646) (w 0xc842e38a8e8643 0x16cc09d84c509ee 0x187462a825d075e 0x115422f8061008a)) (q (w 0x59c49280670ad6 0x19ec31a843480c3 0x1c8c15f80ca80cf 0x1d9406688771266) (w 0x39c434807310a6 0x1ffc2b5899905c6 0x1140b3806100ce 0x32c53e87808197))) (q (q (w 0x21a422f80450ffe 0x39c0b3806100ce 0x21a40bf87808197 0x184033881301ce) (w 0x157a09dc1670196 0x139c22a81af04fa 0x9761a18a3e82ff 0x36ea13ec86b153a)) (q (w 0x1c0423e85f71922 0x26c429784db133e 0x38ac627842b04fa 0x2194418845f0a8e) (w 0x204c09580e710d2 0x204c09d817f0eca 0x18425480670196 0x34040c1406182ce)))) (q (q (q (w 0x16641fd40cb9946 0x1d1a09dc36d188e 0x13741ca416794ee 0xc864878a8682ff) (w 0x1e72194c90f1989 0x313a1cac811125a 0x31b464343c38256 0x186419043f38eca)) (q (w 0xfee34c890e8643 0x24540ad83a5138d 0xfd20adcc4f0782 0x4ac2d18d231a6e) (w 0x8f44f98129023e 0x168c1fa85970b3a 0x70c2b88b74847b 0x5fa0e1c4cd18b6))) (q (q (w 0xc2c7398a4b026e 0x1b74611841f101e 0x46428580cd098a 0x313c248891508f6) (w 0x362461083c1074a 0x115422f80e7091e 0x27cc2d5890682ff 0x188c07684358776)) (q (w 0x1d9434e80090002 0x203c6a286e50db2 0x313c438850b0856 0x1b9c0e1875f0016) (w 0x39c3b180610eba 0x10d2000c86302fe 0x32e41c740ed8c46 0x1f143a8836d188e)))))) (q (q (q (q (w 0x1b9438c80ed0e9e 0x117c3118d010d9a 0x1b9c0e1875f0016 0x39c3b180610eba) (w 0x408c886302fe 0x18dc47a8cd28003 0x19ec156897f051a 0x10d643184550b8e)) (q (w 0x24ac4838b0d071d 0x24542b88c770686 0x21d437286230002 0x1b9c0e1800b0ebe) (w 0x1d9468080610eba 0x117c0738763086a 0x25ca000c86302fe 0x137400044a9977e))) (q (q (w 0x1d7421a87650952 0x39c431817f0ec6 0x60a000c06108be 0x14a473d417f8952) (w 0x188c6808ca3063a 0x18422f84358386 0x164c3f444a98cb2 0x2f7c2ae450990ba)) (q (w 0x179c481841d0782 0x25e42e3867b1302 0x11dc00085090952 0x18422a845f01ce) (w 0x27cc19b82b48003 0x33fa15ac62318ee 0x16b412b825b19d6 0x17f400182b50c82)))) (q (q (q (w 0x1b04372800f0e22 0x5fc42c813b1a8a 0x70c68086231946 0x2dc0ad400388be) (w 0x1422007ccff016a 0x18422f80e7086a 0x20cc3c540b58cb2 0x38411e8c4f0782)) (q (w 0x17f42b3856f122a 0x14a422f86e71a02 0x2a0a05bc6230732 0x3b4483800f1972) (w 0x70c36686e50e32 0x3434373845f1a02 0x1484541400f8c46 0x3c2cc880d03c6))) (q (q (w 0xc743118399016e 0x19640e186e71a02 0xc74294878d08be 0x117c0e18d010dce) (w 0x2d432c800108aa 0x3e00080e705aa 0x3c42e88210005 0xe000806101ce)) (q (w 0x181c4c2827f0b11 0x38ac405400f8c2a 0x3c4669850b121e 0x19ec156897f001e) (w 0x18422a885f0b8e 0x2d600189250002 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123700897292312),(1,123703581663317),(2,17614035657403322253988199937570127876),(3,1491011),(5,548888),(6,118211795648564),(7,9408970011952104702114),(8,27381235811),(9,1744497694461101755688331256176646),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,702641815212294172),(21,1677901829),(27,1144053405653401687),(31,139649050722388),(32,17114833086),(34,15369429173),(35,123706132201605),(39,391843405627465735),(43,351319807825870887),(48,125909181587541),(51,17114603739),(55,1108009218089869462),(57,76771438688033315282657305),(59,16980287575),(60,499942443484299308),(61,13154525319),(71,15369674915),(73,8449455562006065258644),(74,7674638256169058181253),(75,125908377288852),(77,1031448024155627655),(78,968373436022988947),(79,13825794191),(81,69825498636367),(85,828762948092854408),(87,69825297080351),(90,123701769723989),(94,41542878107970445532528149560772698246),(95,896314743211597958),(96,828762948696744071),(98,954848891298807869),(99,1108007568822427798),(100,9076626847213997441172),(101,2576175541549510750351607013744722),(108,14942159953224739758086),(115,16979255381),(116,270245116378251269),(120,140754603163870),(121,207993875794555023565875363844),(125,55012803184930330922893340),(128,5903665252851260653701),(139,954862087519248519),(141,14647012049144898576388),(154,139100301754455),(156,2150185508171584537843269493964840),(158,15101255876),(159,212945636025492529259076435972),(167,117112082473093),(168,963853893275656326),(169,1153060608063275196),(171,74357276582288374402572350),(178,25388475337674377253666820),(179,684616970737999896),(180,125908376821907),(181,15101100168),(184,5704802357),(193,309515236361441714717917298764),(194,828755251310133381),(195,139103590588564),(197,815235655193903188),(198,123153825923132),(200,139103322153165),(201,69825498636355),(202,9445804952206936891567),(203,9408663734741514920098),(205,986405430476644500),(209,1148557009711014095),(211,69825095983126),(220,824258248953725061),(221,1139534415213011092),(222,140202833838287),(223,140202900644009),(224,1153060607593250989),(225,68725584355413),(226,968389382565585049),(227,262470492148165809932799000625),(228,1335449),(234,7181353014),(235,10773348923201055662084),(242,124259243843719),(244,810742502202318980),(245,1026915284316102788),(246,1026919682631049348),(250,118211594346649),(257,954810955395948594),(259,819750800968704134),(261,2287666511357753499685),(262,125908511531215),(271,77075810226505036154028182),(272,124809201172684),(274,68009936495049693761577108),(275,3691372566),(284,217711691661358),(285,7932928714643804070023),(287,311992928758686608703401328670),(289,1135024216435089460),(291,104465887043753),(292,1153060607593242805),(293,2150098843603716459575852614696964),(294,1013428127954018461),(295,102266259734690),(302,309517048790814330843264393238),(304,105016045478050),(309,1139528367697231896),(313,15369674916),(315,3209981195944710053908),(316,13893140616),(318,5152182687284667036071267299172374),(320,633902377437149880006842089634),(321,32038674262801896899411984),(324,9076815967605712633887),(325,1139528367697362984),(330,120960574726291),(334,837766849014022289),(339,262463237929012188375112933380),(340,138553766936617),(342,140202833739952),(360,1008876143908749399),(361,4685909891720541315093),(362,1134976933407940633),(363,756658069886918696),(364,9335083926778918805640),(370,114362498228377),(371,15101288663),(375,959381083127947397),(376,1144052852139417625),(377,1108009764288389255),(380,855785096552431766),(382,3210030736640995295257),(384,76775866172376166591283348),(394,572010484828921881),(395,74357719619452550824509608),(396,1148541614467727558),(398,76770257938786610712264780),(400,9445881505702342918306),(401,1876173),(403,8080633278769633886343),(404,631423775873361286408464285858),(405,571987392802840601),(406,6752323579278615953572),(421,307041168527758110209454997532),(422,851279847053607069),(424,1139514621251829917),(425,68725651431484),(426,9408807860376226283670),(428,9408978992213727133853),(429,1148536116506837125),(430,122603935899733),(431,67294743390343628106073905321132367893),(434,1751958533391613983),(440,1008859098928046118),(443,14647097636780345909273),(445,472950223541155074972583215240),(447,114362363879569),(448,17047216310),(449,55617339958271283173187606),(450,6198795139782940852264),(451,69825498636343),(457,80273342496835),(458,1135007170179334231),(459,9076622334259930308633),(460,69824827285529),(461,9408668240540165546146),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(467,140204712886334),(469,1459221259950268420),(472,114362967720069),(476,9335083945472764264652),(477,572025876582481973),(478,954832945830068279),(479,1026937276964839556),(481,391859901523484697),(482,179225630400518),(490,999917328669024391),(491,8302030245798761267240),(496,68725986992205),(500,117112082899092),(502,936857587298803845),(504,125908376780947),(505,77379296154583495754104856),(506,15053020595190753755202),(507,139653010940109),(508,923326993851793540),(509,140200551833772),(510,932334193106534532),(511,1148556458747240655),(512,986377388634980484),(513,1013429777355882700),(515,6510329933),(517,1108003719121936531),(520,1076480171736342663),(524,860288146155643045),(525,139102919499972),(527,824251651414237334),(531,351319804805718020),(534,16980017204),(539,563017030140862524),(546,1513262807285071888),(550,14942245541958624911366),(551,123709689569413),(570,959367338091946117),(572,8449171782446271078421),(576,1139536614907412668),(581,567040921041113960359650123828),(588,1153060608197230779),(590,122060220833990),(591,122060220711062),(594,123709488226454),(598,13960249479),(599,17614035677211874224287235609704153092),(600,828757450534715545),(604,76775866352537745550262422),(605,636377351596137203326682284207),(606,9076626847212990808211),(607,981902929958592674),(608,13154451591),(609,262463237892195274617109291030),(613,684600475513184280),(619,37782326469235226186367036),(624,105181121517887267174752284),(642,1135030266232471708),(644,138553767297148),(662,2150173131189928875084353894891550),(664,2555846082063747991168796903096350),(672,222656339697670),(673,9371914363979785339006),(684,125908847075476),(685,77681785940469776760602760),(688,9445746397713320378420),(692,999917328870596761),(697,810717760304373812),(699,2150183035314890562401150941380684),(700,810733705035423879),(704,9445804952204788637790),(709,15973531814),(711,1031423831812808851),(712,572004985593061401),(719,8389001261),(720,77380587521265689953566772),(721,15089828501747556081668),(722,1842030525804879918),(726,1639370194458083372),(727,68723168157727),(730,15369674925),(734,139103590695117),(735,69825498578975),(736,1135037413527748780),(738,810701265348239412),(744,92363205042216),(749,17114603696),(750,15369691343),(751,9371617095063800545304),(752,892973),(754,4685909891720541315092),(761,1013429776953016372),(764,2150098842696874520912291057254404),(773,69826371133471),(777,729663413110751364),(787,8389492795),(790,100616656593043),(795,1148555905232871586),(797,69822679760934),(808,140204712583330),(814,9297969744653746610197),(818,828750302903738501),(819,1026921882191208583),(823,9408979010355669147810),(824,1153061708313116862),(825,8412530502476195242009),(828,1819512527265275933),(832,414377898989232148),(833,571987391796207641),(834,14499438108649850052614),(835,1787965337157812228),(836,414377898519330836),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,7748447747163028619411),(841,19948751844240868136501252),(842,14631444613),(843,8389115957),(844,2089123),(847,46731995848709),(848,3318037),(849,3210111805282712780825),(850,25691666153878105062809606),(851,17614238560735380151424580822768017425),(852,10846933240811196956678),(854,69825498677279),(855,3318043),(856,14315123785353289572356),(857,3252517),(860,8449568166842706763911),(861,74357276406646889423495250),(863,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(872,51682885181459),(873,140202632470696),(874,815244452427931781),(876,3911115110478942625798),(877,3318085),(879,1139534415011561648),(880,97315302375479),(882,14942340130748496445506),(883,68726255427661),(884,14610298737421724516418),(885,9408979012006949699732),(886,968364639862718598),(887,14429659283),(888,32039854998555396720312336),(889,3318097),(890,123615875086324775648419849),(891,3318109),(893,2555846082366163931526489954598942),(894,118211594076295),(895,121510062096436),(898,80273342496875),(899,756685010740740136),(902,1026900988382969956),(905,36876259338859306325262380),(906,4021840609817492029444),(909,954843394345042004),(911,314470321581041952070864085036),(912,1134987379439861884),(913,1143994578694602878),(914,963850593599782998),(915,819735405523927094),(916,684627416702812184),(917,1008886589873487968),(921,139103322087600),(923,125907370434726),(932,1468226811145543686),(937,140204511576254),(938,810728206269186100),(944,123151745212464),(949,1031432075196407828),(953,1819524075560075305),(954,101167352111254),(961,13893157000),(967,80273342496798),(973,309517049676330112222436392991),(976,1026937276561793160),(978,1108003719121903763),(980,454893802491289620),(982,968389381894627481),(983,123314344747336099095494722),(984,1153060607929049303),(985,15100747911),(986,562979092895604761),(988,8523210793),(990,454892702778163205),(992,140204712927439),(993,7674566190327676338225),(994,100617462030486),(995,1153060607526084765),(996,9445881514500583710918),(997,139102583685172),(998,950348592085876873),(1000,1153045213960446097),(1001,572010482681241625),(1005,138548934582325),(1011,2150170653798360943369593620054020),(1016,2150098844208105591415719610859524),(1024,8449559153044570308740),(1025,2150098844208105591415721020260358),(1035,125908377272456),(1037,125909182619784),(1039,68915560935102387431063700),(1041,125909181988997),(1043,47833453633555),(1044,7268841412844082880644),(1045,47832447205407),(1047,68727664525357),(1054,32039928803546090067664916),(1060,68726724976693),(1069,1548336),(1073,1335320),(1075,32038674249289998237229062),(1077,4026982431),(1078,69827377741886),(1080,51682885672982),(1081,563009333223923780),(1083,125909182128261),(1084,436896997308620825),(1085,382838957635182617),(1086,382838957366747161),(1087,1148557009174118615),(1088,46732801155094),(1089,7564052382712138514580),(1090,15973376166),(1091,572025875844169757),(1092,140204712845519),(1093,968375087236694163),(1094,67624126308374),(1095,959382179619610757),(1096,51682885394454),(1097,33539064520742),(1098,756658069551112232),(1099,34088551882774),(1100,16980295843),(1101,123709488251087),(1102,563003285574426644),(1103,1148539965200285846),(1104,69827377725500),(1105,69827377725469),(1106,1153045214430683343),(1107,117112082702469),(1108,270245118056046617),(1109,120960574455955),(1110,122060220809366),(1111,1067469668241670228),(1112,990909030104211609),(1113,50583239294995),(1114,427880998470991876),(1115,9445872497403442348194),(1116,139103590695108),(1117,8338612915742701846552),(1118,117111143178387),(1119,14430126230),(1120,77380661434337277001351325),(1121,123709354033357),(1122,1153061709319864508),(1123,6510272579),(1124,69825297080375),(1125,1013428127551381666),(1127,120960574922900),(1128,9335034403677772824780),(1129,30240126828564),(1130,6715303975492518330420),(1131,103915124154408),(1132,1108010317802823878),(1133,262470492037476332793191841836),(1134,3557138452),(1135,846777897163399315),(1136,959370087072440467),(1137,968383332164452484),(1138,1153060609606778941),(1139,120960709206164),(1140,22541934731269),(1141,6641530511650326749316),(1142,1564849),(1143,824251651548455047),(1144,65894242622850078675615876),(1145,122601385541654),(1146,1564720),(1147,1139527817807241364),(1148,833250047327371304),(1149,9408979014205906002082),(1150,13758939272),(1151,1153060607593390268),(1152,1153060606586618013),(1154,117111746961555),(1155,1819524075560099884),(1156,140204712829133),(1157,130855172759721),(1158,29139809804293),(1159,1148522920622260386),(1161,734167012603887740),(1162,47834460618772),(1163,7932987261437885997188),(1164,69825498669118),(1165,1153060608801546448),(1166,950360688727212182),(1167,9445872500154973159629),(1168,9408663735840623763606),(1169,46733808001044),(1170,1335422),(1172,92367500075048),(1174,69824827285535),(1175,689133764974657566),(1176,7932928714643804045462),(1178,9076816019291618295955),(1179,117111746961556),(1180,13154000905),(1181,69822679785501),(1182,116553870204983),(1183,125909249728676),(1184,9076816018189959184531),(1186,14295867528),(1187,968391031094960290),(1188,69825498677335),(1189,33551602609416438540681262),(1190,262473816140686350512724017158),(1191,117112082825309),(1192,8389001245),(1193,8523218975),(1194,572010484828979255),(1195,9445881522749001547998),(1197,17114636454),(1198,1139514621721690274),(1199,32989040255012),(1201,572010484829143110),(1202,8523276336),(1203,34088551882790),(1204,9408947487359716966578),(1205,1126024165750956215),(1206,15973605542),(1207,16912310364),(1208,9334881264245931221125),(1209,69827377856604),(1210,69822679785510),(1211,824255500174696583),(1212,139653278924926),(1213,68723168157716),(1214,3579082729299831611417),(1215,140753461969069),(1216,9445868003702574022860),(1217,7822243730107432730708),(1218,1148555905367113890),(1220,47830836387848),(1221,30240126738437),(1222,7895909108658213396501),(1223,563000536660877337),(1224,68175560081475),(1225,810717758425366580),(1226,572010484829167686),(1227,22541666271249),(1228,15168102535),(1229,9076816018191838306482),(1230,77075773283475643096572054),(1231,563017029335531597),(1232,1450046),(1233,1153052361860325581),(1234,81919790981188),(1235,846777897297813668),(1236,423386197419933718),(1237,6789122479188066156560),(1241,54407860551667615931891737),(1242,563003285439946777),(1243,563009333223923732),(1244,563000536661000252),(1245,1108009218089869447),(1246,9194119188),(1247,436895897662758937),(1248,828761849185280148),(1249,382835108740366361),(1250,1139532216055480416),(1252,436895898602283028),(1253,69825297104947),(1254,17114636423),(1255,138546787115063),(1256,1134975281656963095),(1257,53332622876701),(1258,824249999797526615),(1259,824242854582845526),(1260,1148557005482795170),(1261,30239321432071),(1262,117656267702335),(1263,98964569841716),(1264,30239120154649),(1265,66498779337645340180627590),(1266,6715317457704702353462),(1267,100061396803607),(1268,30240126844950),(1269,117111948681352),(1271,562979093835259945),(1272,47833453846550),(1273,68727664902197),(1275,68725651243059),(1276,563000534983155732),(1277,1134975282328625239),(1278,1139534415614607388),(1279,1031445275242373253),(1280,1134975281656963080),(1282,46732935602205),(1283,30240126844959),(1284,68723033915428),(1286,1108007568553975958),(1289,4026867729),(1290,67626274054214),(1291,76169374120719644240347284),(1292,69827377741879),(1293,572025878663061559),(1294,8389042224),(1295,15369781453),(1296,123151745278007),(1297,118211795779732),(1298,140753461944496),(1299,1026875697132134455),(1300,6715317487940734992405),(1301,562997787881611284),(1302,20771337597365468786936038550950920238),(1303,562996688168656921),(1305,117657945956485),(1306,77076031591943567811330210),(1308,47832447107091),(1309,118210789040275),(1312,215421516141055859897210675204),(1313,6789217068524942598277),(1319,9334881263145278742681),(1320,855785096552530095),(1322,118211594346631),(1323,1153060609606852796),(1324,135255097942151),(1325,959382182505652377),(1326,1022420481855627428),(1327,1022418282630906004),(1329,4161134633),(1330,1153045213960839328),(1331,1148541614467629206),(1332,15369691302),(1333,828762948696719495),(1334,13959757959),(1335,8449437547608159789189),(1336,633902378470018916152197423266),(1337,1148541614467727510),(1339,69827377684511),(1340,15101116552),(1341,122060220711091),(1345,69827377872958),(1346,15100608647),(1348,47832447107103),(1350,29319661228430848228925444),(1353,8523317279),(1354,7859069664260307075112),(1355,14499618258134516482092),(1357,122407650373614628820762655),(1359,47832447229983),(1360,6752237998240103989380),(1361,139652338819167),(1362,572017631654305817),(1363,98966516506685),(1364,15089733919008555704326),(1365,1139528367697477686),(1366,69827377405983),(1368,139103254085719),(1369,17114226854),(1370,68723167977501),(1371,6752319063033396625460),(1372,391851654649405465),(1373,1022438075987951764),(1376,1335382),(1377,846777897163571333),(1378,382843355748802580),(1380,14647012062339038109700),(1381,64079746868077093224218708),(1382,69826370822199),(1383,53332488708127),(1384,47832917008403),(1385,34088551653395),(1386,53332421550148),(1387,572017632325591071),(1388,69825498669141),(1390,53332421550111),(1391,46731324760083),(1392,262473513614020486333089488900),(1393,67625804152854),(1394,959366236432547907),(1395,15973671078),(1396,990909030104211613),(1397,1139527817807437981),(1398,9445881522749269713084),(1399,140202162667727),(1400,139102516822221),(1401,990909030104211589),(1402,1819512527466668073),(1403,69822679752751),(1404,69827377725493),(1406,9076816006644751466647),(1408,68725986992208),(1412,15973761239),(1413,68725651243067),(1414,69827176046639),(1415,140204712960220),(1416,69825296998447),(1417,7896021699202881994838),(1418,14899929301),(1420,9298127387684947132540),(1421,30239858483222),(1422,68725651152941),(1423,8389361723),(1424,168797668150216573936684183442075429158916),(1427,68725987065941),(1428,8523849787),(1429,120960574595205),(1430,7895967656007152246870),(1432,8523595835),(1433,15973785815),(1434,17114611927),(1435,1548350),(1436,69827176439887),(1437,9372080965826292457557),(1438,990910129817165981),(1439,108312969494662),(1440,8389091359),(1441,8523218991),(1442,140204712886460),(1443,19948973304261589440970756),(1444,436899747094741069),(1445,9297992271997732044824),(1446,14430150806),(1447,9371513496330056687701),(1448,1143983581094969431),(1449,8449568151446926557316),(1450,995412629462950021),(1451,572024229395554366),(1452,3154370577),(1453,68723168157732),(1455,981901280825409620),(1456,1144037465621504206),(1458,963887429252317270),(1459,269902968788186869195566759980),(1461,15168102575),(1462,140204712566957),(1463,125358687567913),(1464,981902380337037398),(1465,9408947493957323702462),(1467,1031448574247477381),(1468,572004985123282969),(1469,4161134609),(1470,14430109832),(1471,4161183773),(1474,262463237744553761983627837444),(1475,122408425186410819356295234),(1476,119688342092277903713206338),(1477,16510476454),(1478,891803994208059454),(1479,68725986926609),(1480,68725987065885),(1482,999917328065151126),(1483,9297978721614351212598),(1484,959366236432547868),(1485,8389115933),(1487,118211795656837),(1488,14899929238),(1489,114362498031751),(1490,1026937276561686660),(1491,9076816006644751466630),(1492,13960265861),(1493,1026937277233332422),(1495,139102448705566),(1496,122060220588167),(1497,999917325649100932),(1499,118211795386461),(1501,64382089111547529435299997),(1502,8412548563055132721192),(1505,815244451555491988),(1507,1071957878666215574),(1509,828755251309903921),(1510,140203571937456),(1512,130300517253180),(1513,140202431144134),(1515,8523317303),(1516,828761847977156741),(1518,824251649064968279),(1519,122601385640006),(1525,53332488675359),(1531,125909249466541),(1532,53332153073695),(1533,15839568036),(1534,15839568068),(1536,1108003720128938134),(1537,1153052362329686097),(1538,14430109892),(1539,114362364010649),(1540,125908847075538),(1541,130855843766437),(1542,69823015346224),(1543,8389361709),(1544,140752589668512),(1545,2028404386586195586886435954900998),(1546,391858252256043033),(1547,101166815191176),(1548,68726725247029),(1549,1139532216055480348),(1550,1126035162142490802),(1551,32989040254996),(1553,828755250437603476),(1554,120960574963845),(1555,139102651064525),(1556,572025877857533981),(1558,7268863942938726662278),(1559,391842306719981593),(1560,7859141737249454194841),(1561,3691380767),(1562,15369609380),(1563,5839020087),(1565,1008926177124515936),(1566,140752589668572),(1568,120960574529669),(1569,1139527817807241369),(1570,855785096552530086),(1571,69827176546359),(1573,1139548160517439581),(1574,4161085457),(1575,47834460635158),(1576,1108007568553951255),(1577,140203706302662),(1578,16510632143),(1579,69827377668125),(1580,140754468847821),(1581,68726725238869),(1582,990910129817165977),(1583,17114611919),(1585,122060220588179),(1586,7933032305682778628231),(1588,1139528917520195737),(1589,12684025887),(1591,139103590695076),(1593,69822679785494),(1594,17114382502),(1595,69827377856572),(1596,32989308690452),(1599,118211258417287),(1600,125907370434729),(1601,139103590686896),(1602,563003285440069692),(1603,981897982155882520),(1607,563000534513369133),(1608,391858251249369095),(1611,454892702778335252),(1612,995408230879887496),(1613,959382183109771397),(1614,17114636503),(1617,563017029469773901),(1618,10133643284),(1619,69824827088921),(1621,22541666254865),(1622,16980418724),(1624,950360688592978068),(1625,119687567288493311217205314),(1627,125908511531156),(1628,201218077605937),(1630,572025879535558743),(1631,77078245444448234050519202),(1635,120960574496901),(1636,391847256133115929),(1637,135255903977607),(1638,74356870835014338048475289),(1639,828750302635253896),(1640,7859141725702904152197),(1641,1153061709118554302),(1643,3210048751038498021398),(1644,7859159753297432559769),(1646,50583374045252),(1647,454896551270432809),(1648,2150098843603716468584700197396484),(1650,30238247649299),(1651,68723436593188),(1652,32947139744644019507281964),(1655,1062975419496824969),(1656,91813382119446),(1657,2251609936497483573855380341899308),(1659,53332152868895),(1660,14610298722576773791788),(1661,1148557006488395829),(1662,391835709247488007),(1664,572025877991931983),(1667,47831507476487),(1668,68725584339004),(1669,756652568838610967),(1670,68727664844845),(1675,123615284790505620648378372),(1676,4612176961917619044372),(1677,828762948696850582),(1678,8389484597),(1680,810695765172363287),(1684,139103322210464),(1685,15101116612),(1686,9297848144166145523836),(1692,29140078370836),(1694,17114636486),(1695,16912310325),(1697,9408695262138332397718),(1700,1783483730783207455),(1701,68726725247027),(1703,140754603163838),(1706,2662693),(1707,1319609671501783044),(1708,76167972019532010070442038),(1710,53332488593477),(1712,76473007717332334281031812),(1713,10939777124),(1714,9408852910117267865652),(1715,1819512527802261548),(1717,1135026966690889852),(1719,391858251249393671),(1721,981897982156111924),(1724,981897982156013608),(1725,67623992074276),(1726,9445881522198037528780),(1727,2028404387190916764624879892971526),(1728,1819512527668027438),(1729,756690507694317608),(1731,563000534983155748),(1732,123708347064473),(1734,8412399899736201928725),(1735,725163654659670032),(1737,135255098253478),(1739,47830836387860),(1741,6862949995027451101320),(1742,6198808653876867432469),(1745,55528894382125),(1751,88255274419400942389723140),(1754,314468810091798113996593373205),(1755,855785096552530089),(1756,756674564775927848),(1757,15089819494548301324294),(1759,810717757753950233),(1762,69827176136751),(1766,8264843990133075779605),(1768,1139534415548121233),(1769,26297272770836183946248196),(1770,4685909891720541560857),(1771,1139548160047980764),(1772,819708464670105654),(1773,55617266207344130883035289),(1774,1139511872942481555),(1776,69827377741871),(1777,6936804533563708219540),(1781,1013431426018943123),(1783,19948751938817560292696068),(1784,98960274808884),(1785,140754603163743),(1789,882780300064251986),(1791,3136216737647807332357),(1799,9445881522749001294014),(1800,1695910),(1801,454910297111830548),(1802,140751448694960),(1804,125909249466501),(1810,125354526449688),(1811,98967321616436),(1812,125356406538292),(1813,423386199433338905),(1821,131406270922878),(1827,1153051260939264175),(1828,1139540462795194525),(1834,756658070088245288),(1835,53332622827537),(1836,262463237855265752722788368388),(1840,140203101970607),(1844,114362498097287),(1845,125356539822121),(1852,15301156894),(1853,15302197278),(1854,125355601100824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2745630 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c48789e710e1 0xab400780f119a6 0x422a85c70cf6 0x1b6205bc003124a) (w 0x313c43880510a4e 0x1f143cf81191312 0x21a403987ff10ca 0x25e4000838101ce)) (q (w 0x21a437381c300c2 0x2d40738003016e 0x305413e86fa80a3 0x151c409812b1c56) (w 0x20c4432800108be 0xc43486e70386 0x1ffa05ac0b501ce 0x14405a824700e6))) (q (q (w 0x39c05b897910d2 0x146001800100c2 0x1cc3ff81d90659 0x21a405a82a103fa) (w 0x403080e712f2 0x25fa001c0510006 0x14400185c70cf6 0x112c21e400388aa)) (q (w 0x31dc12d895e80a3 0xebc2014061868e 0x1ce09e85dd05ce 0xe7c1d087ad0e4d) (w 0x18942558646816b 0x3b60738838816f 0x49c6dd413b908a 0x22a20adc15f02ba)))) (q (q (q (w 0xedc2bf417f8692 0x50c0a3872a83c7 0x91e07e88aa847b 0x161c0f083d9062d) (w 0x2ff45fd856b0c36 0x6c60d88dd084fb 0xcc454942b589f2 0x1f72196c901062f)) (q (w 0x1e721c0c7e900ee 0x21c080432b8656 0xf7420b8baa8203 0x10f62798c40886b) (w 0x20441b58cf10da9 0xb8419883888953 0x79c284438986d6 0x12a43f482970712))) (q (q (w 0xc42581491022 0x1e740d987410232 0x37ea0d9c10702ee 0xbc26786871966) (w 0x11f408f812900d6 0x24541d2815902be 0x215422f882d10c2 0x131c590411f8006)) (q (w 0x21c42a680550846 0x218424884070a9e 0xc42a845f105a 0x2a340ae438981c2) (w 0xfd2254c45f0b46 0x143425487af1692 0x38406983890a26 0x117c4168861023e))))) (q (q (q (q (w 0x215208fc00310aa 0xc721c4c00317ba 0x11f426384cf0146 0x21c414480550d4a) (w 0x15ac02287fd132a 0x117c30e83890a12 0xc42a88690a2a 0x182c3ce40a385c6)) (q (w 0x28c1c388108513 0x28e001885510d2 0x23bc4bb825f043d 0xb8c3e787211ab2) (w 0x215467b879c843f 0x47c5a583898006 0x2b4402b8c4e8953 0x87a098c1311472))) (q (q (w 0x87e25881db0c5a 0x87c4ce811910e1 0xe24408879d0a2e 0x1d8c00188550f9e) (w 0x47e25480a3023e 0x34f41e089fb0921 0x117c051811f0a12 0x34b2051c00310aa)) (q (w 0x5046ac411f810e 0x378a10fc8110372 0x87c0488c1718d6 0xc2c611879d0616) (w 0x13e026804e843f 0x1c840f480ff07e1 0x1ec2da82730106 0xecc1f385090766)))) (q (q (q (w 0x21a203dc4590a12 0x170c2b58b350512 0x212c03988551666 0x142403d883f0146) (w 0x11ac021809680f7 0x11241e88d6b0e42 0x5a408f83e707c6 0x47e19183b304e6)) (q (w 0x1ec3a080751401 0x28c41f811f0ec6 0x307208fc5090fd2 0x35ac15e863908d6) (w 0x18745b58c55049e 0xc8c2da856b0f9e 0xf342b58b4d15fa 0x2b5c3ce42898c36))) (q (q (w 0x21a459985c31022 0x1cc42a856b166a 0xe26284811f1096 0xebe1d7845107b9) (w 0x7d43b1865d1955 0x1141d78d6b08de 0x1774144883f0712 0x1d0408f884b079a)) (q (w 0x1ee3f4850900f6 0x47e0a381430e41 0xa2623584e31161 0xe26277810b119d) (w 0x87e085821f00f5 0x42c447803b1961 0x134c1d28482875f 0x24453c885507c6)))))) (q (q (q (q (q (w 0xf3c081877f019a 0x212c08380f70e42 0x12a610f883f0146 0x376c054c0a9036d) (w 0x8cc1e681f905ca 0x47c0d981df0daa 0x2442548bc302ee 0x20fc051884b0f9e)) (q (w 0x24c208fc30b043e 0x11c453941b3856e 0x47c03d421f8286 0x47e435879280f7) (w 0x124428983e10aed 0x1fcc22f87fb0b26 0x1bd40af42e58fea 0x343f944a982b2))) (q (q (w 0x12c667b87888957 0x1d5404881691c51 0x131e3f9808700fe 0x1582284c5151bc1) (w 0x143633d8a651aca 0xc3f984c713d5 0x14d429d87f51ae6 0x131e3fb85390aae)) (q (w 0x19c42f9897f0501 0x19ec3d385c700ce 0x148633d8c3c8503 0x1e22292c3d11745) (w 0x27c41744527925a 0x14be6f887ec8a53 0x260214ec2a30539 0x2241f342a38872)))) (q (q (q (w 0x146c46d4439876e 0x1d5422883b08a93 0x11c43e683cf097e 0x1e9c250849f018e) (w 0x200401d893e8763 0x13444c944a18c1a 0x15be2688cdc8acf 0x316a293c5270fe9)) (q (w 0x161638b83f50b5a 0x31da0c2c1db0309 0x2a9c1c645958bc2 0x168e6df87fe8b37) (w 0x1ff22d5c3cd1215 0xdcc54185d7885a 0x16ac2f3c5c30f12 0x16ae3ff85a30fea))) (q (q (w 0x1fe459985e70ffd 0x1f542c985a30fea 0x1cc3fb45a38b56 0x1ff42b987fe8b57) (w 0x38a42d587f5085a 0x159c3f945ab8412 0x1d522b3c5ab0ffe 0x159c3fe45ab81ea)) (q (w 0x15cc3fe4567885a 0x342b9c7f50f96 0x159e3ff85670bcf 0x1d3c3ff81490ae5) (w 0x159c3ea841f0b46 0x107e3d385a30e9e 0x7f420f8ab31a35 0x2ac1318cee8acf))))) (q (q (q (q (w 0x32041cd81dd0456 0x1ac5e540ab83fa 0x36dc1b0815d071e 0x2adc3aa874f057e) (w 0x2ac333839b030a 0x107c3d385670232 0x1bfc5e640ab83fa 0x2a9c2574185833e)) (q (w 0x9a41338265030a 0x8243f787fb045a 0x2d040ae806b04a2 0x1fd421687fd0056) (w 0x1b60368686833f 0xa7c1c787351a92 0x574015819f051a 0x52c05d80c30f12))) (q (q (w 0x107c3f787fb0232 0xb8c47c874f03fa 0x2c412880ab0412 0x2840258692833f) (w 0x3340c28179034a 0x564134826704ca 0xa34116859b0056 0x34840ae838f00d6)) (q (w 0x1ff410487ef0fea 0xd52025c361085a 0x350c3c4804b079a 0x107c05882bf033e) (w 0x2ac47c874f03fa 0x31d2025c20905c6 0x2860fe841f07a2 0x1d540ed80891b35)))) (q (q (q (w 0x1e9c122804b0142 0x125c3fa404b83fa 0x242c285849b0782 0x350c08c8637197e) (w 0x12c48781fd032e 0x107c2e3841f0f4e 0x11745ef86748097 0x12c71340a18c12)) (q (w 0x19ec4d18d728157 0x25aa058c5c700ce 0x15ac2da824f130a 0x188465141799cc2) (w 0x142c28986750aee 0x1fcc22f84d10922 0xf043fb80a102f2 0x317c2e38d3d0162))) (q (q (w 0x107c30e87fb0f4e 0x15ac3e587fd0fea 0x1fda050c0ab0ff2 0x107c369853906ba) (w 0x10b43fe87f30096 0x286050800d0157 0x19c33d85f312fd 0x4bc0be40b18b8e)) (q (w 0x1bc421481ab0352 0x101c36184c90d5e 0x2d042a68bf91722 0x145c1c78297051e) (w 0x1f2c3fe80b10fee 0x1fec3f9800d0fea 0x2c63ea82510fde 0x2d041f08549164d))))))) (q (q (q (q (q (q (w 0x1bfc2f6412f95ba 0x1ff433b85b90cae 0xa3c19885c7025e 0x1fec1c7838d051a) (w 0x2c43ea82510fde 0x2841b083fb0f12 0x2aa097c41f0096 0x1fdc00187f508ee)) (q (w 0xfec3c480b1025e 0x107c02580a106c2 0x28626b85508097 0x26f2055c4d9068a) (w 0x102432140b1819a 0xb92097c4d50a96 0x286c3ff8d3d0782 0x1f2c0518e2909a2))) (q (q (w 0x1f543f687f30fea 0x327471441798096 0x6161b4868a82fb 0x264c0bc817d0ffd) (w 0x1fdc2eb87f309a2 0x190c2fa818282f3 0xf040f78c7482fb 0x145c24b89a9032f)) (q (w 0x1e2402587ed026e 0x1fdc00687f50ffe 0x117435d419f82f2 0x67c24585150c06) (w 0x341d9856b0fea 0x5e421687fd1c52 0x286c3fa41798fee 0x1fdc21687fd001a)))) (q (q (q (w 0x17a20cfc04b0fda 0x25cc2d3867f1342 0x13444ef8a830b86 0x10b43fe819f0fe6) (w 0x1fb20cfc7f70cb2 0x6963fb804b0962 0x12ac2168b270ff9 0x6a60d287f50fee)) (q (w 0x236c0918b1b0f35 0x12ac3fa41ab8a62 0x17140d541db834a 0xf846078b01084a) (w 0x1fbc3fd84d1163e 0x1d3c0d481a5033e 0x12c3fb87ed03b6 0x89c51641ab8bae))) (q (q (w 0xec41d2811915aa 0x5e43f787fb180e 0x142c0cf87ff0c2e 0x1544212843f07c2) (w 0x1fcc21687fd09a2 0x6ac006804b0fda 0x6a43fb81a50fea 0x15820cfc50d02f3)) (q (w 0x1fcc00187f50a72 0x67e0bc867b033e 0x151c0cf84c70501 0x2a9c614419f82f2) (w 0x1ffc00687f30bae 0x5e40d7876f033e 0x1ff45538a92834b 0x6bc3c481a50f96))))) (q (q (q (q (w 0x6960cf87ff02f2 0x1ffc0258bd70fd9 0x16820d4caa7033e 0x6ae0bc87cb0cfa) (w 0x13dc27384a51ae5 0x6ac3fe81a902f2 0xbb413d807883b7 0x2a0c32383370686)) (q (w 0x35cc21081db0232 0x5e426284f709ce 0x188c02587ed06da 0x1ffc0d587fd0352) (w 0x4042d541db833e 0x157c24d83cf02de 0x76c22a8d890122 0x6ac3fe81a902f2))) (q (q (w 0x1ffc02587ed0a4e 0x38a2080c1a5033e 0x1fcc00187f500e6 0x1ffc08085e702f2) (w 0x23645844101833e 0x14ba0cfc61b079a 0x48c12e41a58096 0x1c7c4b241a990d6)) (q (w 0x13344a541ab885e 0x6ac11b8b1f09b6 0x2a0c417886d085e 0x16443fa800d0fe6) (w 0xdb421687fd0c46 0x12c3f687ef0ff6 0x17ba006c1010e9e 0x171c2f981a51342)))) (q (q (q (w 0x343ff867b00ce 0x274c3bc400d82f2 0x19f448d404b9086 0x153c12a8cf28203) (w 0x2c4448c80af080e 0xdcc1c78a930c16 0x69613085ec82f3 0x14ec2e6844b0ce2)) (q (w 0x295c27284f516e2 0x18bc3dd8dd70b62 0x16dc0d286568357 0x3c45b885570aaa) (w 0x10403385c70f82 0xb2a0d2c62f0f76 0x13d45b841db867a 0x14ec5b841dd89ca))) (q (q (w 0x131435642378a6a 0x98e2b58bf684bb 0x33e2133c67d123d 0x1a840778ad106d2) (w 0xc40eb86b50d66 0x3b603b80ec84d3 0xf8a105c20b12bd 0x51c37e4281928e)) (q (w 0xb9615985f8853f 0xd5615b83071861 0xd7642580a3107d 0x2c2a10bc2c7042d) (w 0x103438a42c78672 0x361c32485750737 0x17d4075847b191e 0xaac268843713f2)))))) (q (q (q (q (q (w 0x185c29e80c68763 0x102627788ce818f 0x1f9a206c3cb07b9 0x11840178405024e) (w 0x5642a8815f08c6 0x3744e489bf13a6 0x10942a840dd89a6 0x10a66168a22883f)) (q (w 0x5fc1a484d913ed 0x153c211842682ff 0xac0ae851710f2 0xfd46598e56884f) (w 0x10de20e85c0885b 0x1d62230c3cd1751 0x1592000c7570002 0x1a22231c5630966))) (q (q (w 0xc420448b81c6 0xc3bb449b909a 0xc5af44ab8ef2 0xe7c1ee44b196e2) (w 0x131e0a6814b122e 0x84012839d07b9 0x232c263806f097e 0x1bc25f450d8c3e)) (q (w 0x149e30f814b1476 0x5344dd84a50041 0x96c167452f8c3e 0xb4e169889c8a93) (w 0x11a452a8b99090d 0x1ee03d87628aab 0x155e26884d90eed 0x21122b0cab11085)))) (q (q (q (w 0x26d43a840ed81da 0x159e199887a8ac7 0x15ce3dc8d810ee5 0x22722bbc9410049) (w 0x17dc4f9459181c6 0x168653b87908b37 0xb2a2d1c3430d89 0x29dc3cb45ab8b36)) (q (w 0x1ddc07387788b6b 0x13fe27f88e68b83 0x26ca2e2c6730019 0x139c00d45d78586) (w 0x29dc3c545e789ee 0x309425986948bd3 0x43456545f39752 0x15435245f98eee))) (q (q (w 0x131e26388be80ab 0x1826073889d0145 0xb7a305c0b70155 0xf92310c2bb01fe) (w 0x18b61f1858b0822 0x4a09cc26f0271 0x31cc4ba82cd00a6 0x1e4a009c2ab06da)) (q (w 0x7bc5ca463781ce 0x18e663989750232 0x1c17482e505d9 0x4b412542e585c6) (w 0x190619f820a8497 0x66a214c4290019 0xdb4320419b88d6 0x195e52c8a6c8c83))))) (q (q (q (q (w 0x2ea202dc05b0b15 0x29641f1444f889e 0x6c478466787a2 0x19ce6c187e88ce3) (w 0x18e02c80630c59 0x2bcc0898b2b1961 0x19d61a287788c5b 0x572344c4c51141)) (q (w 0x1a7c5c2469d8246 0x2ca43dc8ad313b6 0x1a861b682e3000e 0x219a338c0210ce1) (w 0xb042bb46a58666 0x210c4da88348583 0x1abe45a84928aef 0x91a322c3490c89))) (q (q (w 0xd8c0c246b389e6 0x39c51580a2830b 0x13a405e84868d6b 0x16a437440bd8c62) (w 0x39464886871826 0x19242fa862501aa 0xd246478647183e 0x108c50a40d58556)) (q (w 0x3961a480d50c8e 0x146c378806d0dd1 0x2c9c5808add15be 0x48c0ae83e10056) (w 0x108e082893680db 0x328c32185710305 0x17dc6e9418388be 0x182409880330306)))) (q (q (q (w 0x109a098c4d10ade 0x109e3688183824a 0x13f42758aef1af1 0x2b0c006457188d2) (w 0x134c6ae883c8b53 0x1f943b68d9d137e 0x118426345f58e9a 0x1af628e8b268d77)) (q (w 0x113a360c3c718c9 0x14740bc46cd85ce 0x16562ca890682f3 0x109a26bc0b709ad) (w 0xf4447e44278a2e 0xeb42468a9500fe 0x326c3d287068d9f 0x32621f4c46907d2))) (q (q (w 0xeb41f4848500b2 0x2bbc30b8d791802 0x3202ccbd308d2 0xdac0d4424d849a) (w 0x446088800c8353 0x19b2133c45304cd 0x28ba0cac5cf032a 0x40c006435386a6)) (q (w 0xfa619f89f88207 0x153215dc2bb0019 0x365c3ef45cf8992 0x19ec2ae85390f0e) (w 0x218403b883a8dab 0x1b6606d88dc8daf 0xe444f982531af5 0x2d322f0c33b0bc2)))))))) (q (q (q (q (q (q (q (w 0x76400646dd828e 0xb7616e800c83b3 0x3216dc2db0019 0xb7c006410b8216) (w 0xb86170800c85bf 0x3208ac2c30229 0x3dc006410d821a 0x3fe07f800c81ef)) (q (w 0x32083c1070019 0xc2c00641138226 0x77e0ef800c8617 0x32182c3050019) (w 0xadc0064307860e 0xae615c800c856f 0x321a7c34f0019 0x79c00641e183c2))) (q (q (w 0xc4e161831283cf 0xc32187c2c3061d 0xb0c0f4430d8586 0x7b616181ec83d3) (w 0x321abc3570019 0x269c00646e99162 0x1bee4b8800c8deb 0x321a6c34d0019)) (q (w 0x270400646fd94b6 0x1c0650b800c8dff 0x32381c95d0019 0x29c400643018602) (w 0x1c2e521800c8e13 0x32387ca5d0019 0x2bac006471194be 0x6e60dc800c8e33)))) (q (q (q (w 0x32337c66f0019 0x229c006471f96da 0x1d0e5dd800c8e6b 0x323a7cb990019) (w 0x2f640064755977a 0x1dbe59e800c8ed3 0x32049c0930019 0x2b94006409d813a)) (q (w 0x1e26537800c8ee7 0x320c5c18b0019 0x1a440064799903e 0x1e6e16188008d23) (w 0x323d3cb9f0019 0x163c00647ad98ba 0x1f2e4f1800c8b1f 0x45a3e3c7c70019))) (q (q (w 0x11d400641178586 0x1f56490800c88eb 0x323e2c7c50019 0x3ec00647e7949e) (w 0x1fb646f800c81f7 0x358216cc2d90019 0x377400647ef8586 0x1fd670c800c8fe7)) (q (w 0x323fbc9d90019 0xb0c01b47f991f6 0x926124800c806f 0x4d23fdc8b70019) (w 0xb0c47541358586 0x1ffe66c800c8ffb 0x3214ac2950019 0x23840064801917a))))) (q (q (q (q (w 0x1976161865c901f 0xc9a064c0c90019 0xb0c2bc43278586 0x116022800c8af3) (w 0x32144c2890019 0x6cc006427d84fa 0x128616184a08367 0x3240fccb10019)) (q (w 0xd5400643af875e 0x1ee03d800c86ab 0x32412cb130019 0x188400645558aaa) (w 0x17e62fc800c8c43 0x32161c2c316a5 0x98c00643898712 0x18b6316800c84c7))) (q (q (w 0x1ef2006cae90019 0x270a3dec3a91246 0xb4419c47f0bf6 0x15ac0f1402d805e) (w 0x21b4217852c805f 0x234a0f1c6230cbe 0xb3a296c0eb039e 0x2eba32fc0eb1bfe)) (q (w 0x136406a485380ee 0x144c072854a81ab 0x1364323859d01aa 0x3561a482e3000e) (w 0x622072c6370f21 0xcdc2d14189896e 0x152e29c8520896f 0x226a2d1c2e70805)))) (q (q (q (w 0x11a446185a308d2 0x139427a84be8b47 0x21be1cc88348c6f 0x185c31a853d0cd5) (w 0x20ec0d487908c6b 0x39c0514875902a 0x223e02285c48147 0xbaa44dc60505b9)) (q (w 0x1e20f9c1f30266 0x103c2d6489d8a56 0x229e59c88da8b5b 0xfae1f5871518b5) (w 0x1ac238ac69507cd 0x3ac1c6895f030a 0xcfc23c8c848d63 0xb6a454c4d107d2))) (q (q (w 0x25a455c3570206 0xf8a458c10b103e 0x1c92032c17300ca 0x25c3e6806503ce) (w 0x1eec45883b302d2 0x5e442140658216 0x211c3fc8c83109a 0x1c923ddc8190f76)) (q (w 0x2540b680ad00be 0x19d408181ad0fda 0x116404687bb1096 0x19414682970e76) (w 0xaec16d40658662 0x2b60818176812b 0x1141c7836b100d 0x40c33a884a82db)))))) (q (q (q (q (q (w 0x24c2c78b2d05b2 0x1940b640938662 0x47c3c980930fbe 0x194022880680cb) (w 0x21240e885ac80cb 0x25a049c23519ce 0x144c305411f820a 0x1f84339876d0a9a)) (q (w 0x1f3440b416d8fbe 0x141a11ac169011e 0x13644fc42d98826 0x10c4338458f8692) (w 0xecc2bd83e3082a 0x23c3e6846b0c1a 0xe7a11ac23502d2 0x10561f383dd00fe))) (q (q (w 0x10c61d9807f0981 0xf8c28380910fdd 0x10c41cf84010746 0x53c20a841308aa) (w 0x8d437e811f1812 0x47e1d9808f02d2 0x1d6a0a7c3b90a0d 0x1ac08f855102be)) (q (w 0x25c0668455087e 0x1154224814f08d6 0xecc1f183dd0826 0x163c3b84169898a) (w 0x307430e88d31022 0x12d404b80cd017e 0xc8c0e5850708d6 0x151c0b4807704e6)))) (q (q (q (w 0x154449c815e817f 0x306c3b5877e846b 0x32dc066820d0766 0x1056066858e8773) (w 0xecc613841b029d 0x8d43b1420d841a 0x3341dc8415041a 0x131408f83b3196e)) (q (w 0x8d43ac43b98a8e 0xecc05f83b9131a 0x158205fc4c5023e 0x72c3da43b989e2) (w 0x1dec3ad8273082b 0x2fc1dc811f10aa 0x10c6066815e84e7 0x23c1cf80b107e1))) (q (q (w 0x2c60b482731036 0x22401c84a1012d 0xd244fc44a18766 0xfc43b18745019a) (w 0x206c250839f0162 0x47c04783b904e6 0x2c605f8169098a 0x15ec31185a70c89)) (q (w 0x283444f860110ae 0x5a62d184690766 0x12cc28384151869 0x32dc25087fd02d2) (w 0x1d6c3bd820d10aa 0x2fc05885a3023e 0x32dc05d816884e7 0x215c311864482d3))))) (q (q (q (q (w 0x169c2ec85e30c6a 0x5a420080430b06 0x9cc1f382d90966 0x168c10688550ef6) (w 0x23c05f80b1196e 0x206c28340b18766 0xb0c3068081143e 0x15e41938097030e)) (q (w 0x47c1d980b1002a 0x11b45bb81148163 0x2c4242848d0c1a 0x82058c11f0766) (w 0xe8450f808104f2 0x91c306846b0f36 0xecc047848513fe 0x112435c40bf8162))) (q (q (w 0x11b4338879b0742 0x10320b4c3b3011e 0x1caa0c3c0210892 0x33407e8729046a) (w 0x131408f8169012e 0x13f4275818709e6 0x5a61d980b1017e 0x13ac0b484a10e29)) (q (w 0x2c61d980b1017e 0x19c40c387f507f9 0x24dc04b819b0c1a 0x2c4400808f0222) (w 0x11540a740978766 0xff41d083dd090a 0x2004047839f07f2 0x25e04b83b30162)))) (q (q (q (w 0x2fe0c384510959 0x53e3fa860d0e69 0x53c1d980bf012d 0x16c26040978162) (w 0x15ac2bd85d907a2 0x53c04b8401095a 0xecc04780b11002 0x11b4235867080b7)) (q (w 0x25e3008b72811f 0x1e2a05fcbd10b05 0x2a8c436414f884e 0x5a61b0890f007e) (w 0x1c0a0c3c90f0cd9 0x2aa2106c64b1c8e 0x1fa211ac4a91a0e 0x13640b6c7d902da))) (q (q (w 0x9ce2a3818f0fd2 0xe3213cc0a30701 0x2d043c342c38b2a 0xc9e6dc827885b3) (w 0x9e46dc81bd0fd5 0x13cc1a4c5a30fbe 0xffc45087ea8703 0x9e403b805b0ce6)) (q (w 0x13141c085a30fbe 0xc9c3ef43498692 0x1b3c3a643278b46 0x35e420480cd0daa) (w 0x1fac22a85210a6a 0xc9e1a483d7064e 0x144c36881830f0d 0x345a0c1c3270fc2))))))) (q (q (q (q (q (q (w 0xfd468584970056 0x1b442a684070992 0x1f8413c87d90fca 0x1f8472a8183064e) (w 0x5e43c34183864e 0x1db452887428693 0x1bfc0b4807704e6 0xd5447c810b056e)) (q (w 0x1f840c1874d0fae 0x1e8c2478279064e 0xc9c3f0889508ee 0x236c220829882d3) (w 0xd9413886c70307 0xe3420385cf1682 0x9ce5fc85e1143a 0x1f943c38517067e))) (q (q (w 0xc9c3f082790fb2 0x2c543ef416982d2 0x101c0c1427982d2 0x9e428585cf0a9e) (w 0x178416c868b0d8e 0xcfc34b839104e2 0xc9c3f087d90fca 0x95c59488a68307)) (q (w 0x37141c884d50992 0x188c19f88a113e6 0x9e628785ce84af 0x1dba057c51d015d) (w 0x1e1c0bc87eb0ae2 0x5a43ef87d90fca 0x60e19387e10306 0x154405584251721)))) (q (q (q (w 0x2ae26c86470c4a 0x1f640c1876d0ce6 0x60e31e83270fc2 0xb663ec87e50691) (w 0xf3c25f853d0179 0x1fa457887a300b2 0x5a43ef84690306 0x1f643f2817880b3)) (q (w 0x1643f583270fc2 0xccc63c40598f0e 0x1fa4494886c817b 0x1f8446b848082d3) (w 0x1fa20b4c16905b2 0x5a43f58b0f164e 0x1e1a0c1c0590fba 0x152c3f543278352))) (q (q (w 0x5a60c187e102d2 0x1f840b480030fbd 0x5a602c87dd0306 0x2e9a0c1c25312bd) (w 0x7630d801d1476 0x195a1a4c6951751 0xd2438386670822 0x2ccc30d856b003a)) (q (w 0x25a43f5401d879a 0x1e1c57e82f50a3a 0x15ac285846f094e 0x1f841e68a690c36) (w 0x760b4801d00e6 0x122a17ac4250b09 0x20ca1a4c0e31a32 0x15ec2be83a50396))))) (q (q (q (q (w 0x174444b435581c6 0x14ac1fa43658232 0x19f461e43818a46 0x17d4269841e8767) (w 0xee602c87dd0eda 0x5a40018e550fc1 0x1643ee801d0fbe 0x5a60f382de803b)) (q (w 0xf5e4b38053112d 0xfa41558c8f0d61 0x101441e43e7867e 0x16f428143f18906) (w 0x5242b480c70c1a 0x16400e85050516 0x1db419e8680880b 0x1fe402c87dd1b3a))) (q (q (w 0x1e8c4e9850b080a 0x1f7416c87eb098a 0x1642a3801d0a0a 0x28143fc44058eda) (w 0x1db428284050fae 0x1fac2a3801d0f46 0x101602c87dd05b2 0x29ec1ea81690e0d)) (q (w 0x185c25f8d790816 0xa2c276850106ae 0x40c00e80590f46 0x14445b3817c82d3) (w 0x1fa41f08c0f0f0e 0x1f94285842502d2 0x74262856d0fb2 0x1f7420282d90fd6)))) (q (q (q (w 0x74262854d00b2 0x30cc0528dee82d3 0x3843c3869d13c2 0x153421283f101a6) (w 0x1f643f281690e9a 0x1f743eb801d098a 0x74262855100b2 0x1f7c45480a281a7)) (q (w 0x5a606980590fba 0x31c24f8501097d 0x1f941f383650fd2 0x74262856d0f46) (w 0x1f5c20282d90fd6 0x5a406980590fba 0x74262854d0a16 0x109419f84d6818f))) (q (q (w 0x14044448d7881a7 0x1f6406987e909da 0x7426285510a9a 0x34e16c87eb080a) (w 0x1120b4c9a505bd 0x1f7a063c0c701a6 0x7426280c705ae 0x16400187dc818f)) (q (w 0x5f606387e101a7 0x19cc2f384f70a19 0x115418888a11196 0x1f8400e84c50f46) (w 0x18f40be87df018e 0x35e465284a48517 0x13e427a84e51b3a 0x1643ee828b0fd2)))))) (q (q (q (q (q (w 0x1f840be87df003a 0x26da145c74d018e 0x160c2f385a71b3a 0x1c1c1db81e71196) (w 0x1fa41888bb118c6 0xa2c3f585390ff2 0x131402c87dd0f46 0x1f840be87df003a)) (q (w 0x19cc1a941e7818e 0x18f402c87dd0eda 0x13dc2738d788517 0xb6606387e1003a) (w 0x46422e86370945 0xa2c0ac847d0fd2 0x7426287a31b3a 0x1f7c02c87dd0e9a))) (q (q (w 0xc4606387e102fa 0x1e2429785270e0d 0x1f8400e87a309ee 0xadc0be87df018e) (w 0x1f7c0f3861f0622 0x12946bc41e782fa 0x1fa408c84f509ca 0x13146ce828b02b2)) (q (w 0x1643ee874d003a 0x31c3f0817d0fbe 0x1f643f283268517 0x1f5c14584f90fd2) (w 0x31c3f0801d03ce 0x175c3f441e78e9a 0x131402c87dd09f2 0x1d3406387e1003a)))) (q (q (q (w 0x720f3c28b03ce 0x21dc383428b8d12 0x26c14587eb043e 0x1f7c06387e103ce) (w 0x87e33987e902fa 0x50c38383b707d9 0x35e40a1c447094a 0x1e8c27a84e50c6e)) (q (w 0x1f840f3809b003a 0x87c0be87df018e 0xb6425f8142843f 0x26c10f84f709ce) (w 0x1f840be87df03ce 0x763d1801d018e 0x183411084510389 0x2f4c63a8b350a7e))) (q (q (w 0x2e9204dc3cd0da6 0x7402c840b070a 0x32142ba8d86818f 0x50e268833f1832) (w 0x16dc480819506a1 0x1faa0becd7908a2 0x1f643f281790136 0x18bc0be409b8f0e)) (q (w 0x185c3d188890cee 0x2c9c28586d282fb 0x1643ee81790fd6 0x1b4a0f3c7e50fb2) (w 0x79c3f4817d0a7a 0x1f943c381790fd6 0xcb46bc417d8fb2 0x14e429b87870fd6))))) (q (q (q (q (w 0x13e41d9867d0a66 0xe020f3c17d0fc2 0x1b9c1c68661096e 0x188c4a98a8304ea) (w 0x1f8c3ec87e506e6 0x1fa402c87dd003a 0x763c387eb03ce 0x35e425f85cd0f91)) (q (w 0x19ec2ae84f709ce 0x1f8422a801d0a72 0x1ef200ec7a302fa 0x34c3ef417d81d6) (w 0x144c09840d3803a 0x28c3048a4110e2 0x1f8426882d68263 0x743ef80a301a6))) (q (q (w 0x5b200ec0590fba 0x1374073848f0006 0x1db402c87dd0146 0x1ac5be40d3803a) (w 0x1d346ce816d82be 0x1f7c00e80590fba 0x31a0f3c45501a6 0x1f7c30d83cd08c2)) (q (w 0x31e22a81e701a6 0x1f7c4e9809b0771 0x1db402c87dd01a6 0x7606387e1003a) (w 0x219a02cc4f511fd 0xda454b409b87ae 0x2cc35488970d6e 0x15ca004c2ab0012)))) (q (q (q (w 0x1ca2063c90d0d1a 0xbea069c23b0296 0x343448341e786f6 0x1d940b38762843f) (w 0x59c03b826a82cf 0x11d40694167891e 0x11473e83050f8a 0xe451140d3856e)) (q (w 0x183422a86ba8443 0xb8c3a585931176 0x5e43ad80030eb2 0x9ae3a3875f0016) (w 0x20c00e8c4d0e59 0x2ec439488230872 0x1984285845518c6 0x1d7431180030eb2))) (q (q (w 0x1d6c35e87468107 0x20e1b0826b0106 0xeec0b380d30eb1 0xd8400580830eae) (w 0xcc438740838cb2 0xe3418281bf03b2 0xd8434b80451cfa 0x20c3b2874b121e)) (q (w 0x34e1b683ba8107 0x259a0b3cb971009 0x279440241bf939e 0x2104073884c84d7) (w 0xb5e45488408517 0x20244028003100d 0xc461e6831885b3 0x148209dc5930275))))))))) (q (q (q (q (q (q (q (q (w 0xc662788909046e 0x2dc2193c36d166d 0x194c2ff863118aa 0x13c40c8832702a6) (w 0x201c18c884d0cfa 0x6ac18b884c82a7 0x254a0c8c7930cfa 0x1e4c2f88317851a)) (q (w 0x64424081dd0896 0x19f40d585b1109a 0x19f418b8e148323 0x2a4c3c941ab8896) (w 0x7740d28d288633 0x1e4a0d2c7c10cfa 0x6ae0d2884d0356 0x23940d283191099))) (q (q (w 0x7742ae85450c62 0x6ac0d284550cfa 0x12dc5868b42834b 0x9e437283f50586) (w 0xf7a0d5c623171e 0x8cc00e41dd8d2a 0x9e630782da8467 0xb6a0f0c1e10039)) (q (w 0x2b0430942c38c22 0x25607b8094865b 0x5cc02e82c30945 0x15bc051405d828e) (w 0x1f603e801c8587 0x202a1a9c2b70181 0x4141124365823e 0x8be117801c844b)))) (q (q (q (w 0xcb624786ef0659 0xdee1b4836319c1 0x16241e081ef19ad 0xbb21c0c12b0b0e) (w 0x25c1b08ab9032e 0x18542e3812b0702 0x4e609c89668703 0x28921c2c1ef06e1)) (q (w 0x2b9a1d9c66d11da 0xa4c36243b98b96 0x16941c6839106ce 0x10bc03c43678f72) (w 0xf562fb89cb188e 0xe3436c82710fe1 0x57c0ac8391009a 0x2dc21efc0db067a))) (q (q (w 0x5921f3c4b3083a 0x225c1eb81658062 0x1c0c0fb81e687db 0xadc0dc85a90072) (w 0x1ce201cc1df060a 0x39ea0dcc73b0006 0x1143cb41e7808a 0x1e3c0a587c4880b)) (q (w 0x79c182823b0072 0x1e1442987930c3e 0xf9a01cc2b70f3a 0x19dc33788c51c1e) (w 0x226430c83fb168a 0x40622a810083cf 0x16211dc3770d7d 0x18bc57640598cfa))))) (q (q (q (q (w 0x201c03b8aaa86ef 0x10360bc878e87cf 0x104641b81790f21 0x10564b985a70af9) (w 0x123c20ecac10739 0x1c9453b8784883f 0xe7221cc39d083e 0x1dc3e7445d8d32)) (q (w 0x1c9422e87230872 0x1c6a21cc39d083e 0x107c39284390006 0x117605b85ce883f) (w 0x1eaa230c8630739 0x164c00e831517ba 0x1c3420e8461124a 0xc5620f872b073a))) (q (q (w 0x10e438d84d10829 0x31bc390841f0e56 0x10561d18b3f062a 0x105418a856d1ac5) (w 0x3340ed4315873a 0x2d451180270556 0x1c84489831518d2 0x2d403b8724816b)) (q (w 0xe8418a86fd0e42 0x1dc39040b59226 0x3344de861283b7 0x244c05a87291446) (w 0x2d60ed8725062a 0x76e1c987050819 0x2d446883a31669 0x244c1fe83f90802)))) (q (q (q (w 0x100c395439d8e42 0x1c8405a88d103b6 0xfe41fe839d0e46 0x264205ac9130802) (w 0x28c36b41db8146 0x10360118912873b 0x8da20ac74f0bf1 0xc1c1a942378a72)) (q (w 0x10762c880a286a7 0x61a20fcb270145 0x165c67441878c32 0x11862d186de8873) (w 0x252a0e1c1c30145 0xcfc2d544758b32 0x120e28a8db48903 0x832242c6231b89))) (q (q (w 0x73c002420d8c9a 0x73e16980a2800b 0x72016c0e10059 0x76400e42a18542) (w 0xa96152801c83b3 0x7210cc2190039 0x22c00e429b8536 0x246048801c8117)) (q (w 0x72042c0850039 0x77c00e40818102 0xb4e184801c83bf 0x72182c3050039) (w 0x7e400e41f783ee 0x7fe0ff801c83f3 0x720fec1fd0039 0x88c00e40898112)))))) (q (q (q (q (q (w 0x86e10d801c8447 0x7210ec21d0039 0xc2c00e41fb83f6 0x8ae115801c8613) (w 0x72114c2290039 0x8b400e42318462 0x81e1048206803b 0x7a20f5c20903d5)) (q (w 0x82418941e98412 0x826104830c845b 0x48c4a984c31525 0x130c1c6430b86da) (w 0x1324567430d871e 0x1af469e87228627 0x16c695871b1876 0xe7c05a83150f1e))) (q (q (w 0x122e1fe840107f2 0xf8a24bc1fd0b19 0x10c451144a18122 0x2d418a8b010e36) (w 0xf8c1ee806b087e 0x34ac61d84a10e52 0x10041fc839f062a 0x166c50443f987fa)) (q (w 0xc541cf84a087fb 0x16c38641c98392 0xa1410344018b26 0xadc18387fe850b) (w 0x7262c981c88943 0x218c0e4848b0e19 0x187424b41c982aa 0x128e1bc8896892f)))) (q (q (q (w 0x1c342478ac10915 0x2b041fc448b8b26 0xe7c2c343f9891e 0x1c8c1d185c7124a) (w 0xfe624583f8894f 0x123406d84c507d1 0xc5405a8115004e 0x1e3a013c1c90e52)) (q (w 0x13cc24680cd1b2e 0x7243948315004e 0x8e2013c3f90e4a 0x1a343438af50126) (w 0x243438b880301a2 0x24e19f82351a0e 0x8e414c84d50859 0x1a14343868f0d92))) (q (q (w 0x11744a680df01a2 0x45634b8271067e 0x8d63918615094d 0x2d4382839304ae) (w 0x1caa013c0270e56 0x7243948003083a 0x9c38d83f90e4a 0x8e65868282804f)) (q (w 0xbb4158827b07a9 0x2dc050428385d2 0x1534050c551084a 0x1cac0e78234816f) (w 0x1c940e487290006 0xe6439241cf87f2 0xac60e4872907f2 0xc1424b8243073d))))) (q (q (q (q (w 0x100411a82b10e4e 0x9c05a863d0746 0xa0a05ac1cf0e36 0x188c1b68c471a1a) (w 0xa0e0fe801c8487 0xac642a81790f39 0xf4404080151749 0x212c552879c862b)) (q (w 0x162c2e1805f169a 0x17e1e88c7510d2 0x5343ce8ca71095 0xe4c02f80688727) (w 0x21a404082d30ec6 0x17e0fe83d118ea 0x30453583930ec5 0x1a402f831480d3))) (q (q (w 0x163463a860f10d2 0x164c30e81fd07a2 0xf3c1ae405f90ba 0x81402f805b0e6e) (w 0xc1432e815e80bf 0xd72034c3f91116 0xbc2060c05b14d2 0x1ec1828c4507f6)) (q (w 0x7b605a81ed057e 0xe5c42a843d0efd 0x6da102c61d13aa 0x5ac0bb8b55054a) (w 0xed41698cc70462 0x2d5455d8588862b 0xf7c434877f0b8e 0x1874430882d040a)))) (q (q (q (w 0x1d8c1da80291c22 0xec0ef8043062a 0x253c2a8403b9c22 0x302c42a843f07b2) (w 0xbc42e38c750bb6 0x10e150846d1096 0xb4c1c9c0910461 0x7b415080430ec6)) (q (w 0x21742c9803b016a 0x122201dc84b0182 0x11b463a83db0862 0x2243b180b505e2) (w 0x164c00e806b0122 0xec42580c110ba 0x30c42d832e8087 0xbc41fd89850606))) (q (q (w 0xaf4146884b0c3a 0x1f3c150829b049e 0xb4c048822e83db 0xfec519830285e3) (w 0x1f3c12782bd0c3a 0xaf41028868857b 0x1c84044822f060a 0xa84178876303da)) (q (w 0x212c01d80430536 0xee060885d0b26 0x2d341f180891631 0x1f3c01d83cd128e) (w 0xee060885d0b26 0xac4021c45516f9 0x171c4348861105a 0x1a20f6c35d15ce))))))) (q (q (q (q (q (q (w 0x1d8c0f6806b0112 0xf342c6860d03ea 0x187401d883f06ba 0xee060885d0b26) (w 0x1a630f82d31999 0x36c19e80e907bd 0x7f402f803a8183 0xa8414d824e8077)) (q (w 0x3a62688c1880bf 0xf920f6c1fd0461 0x19dc46042058122 0x8fc54d86c28563) (w 0x5d40a280b4857b 0x1dc3ab4303999e 0x183c0ab432f8ec6 0x46417c82ff06c2))) (q (q (w 0x55e30e81fd0706 0xe0e1f38a771021 0xe5e08780fd0169 0xe7e27184ef190d) (w 0x4640a484a31011 0x34415782cc8747 0x12cc05d848c859b 0x2040448c3b0e56)) (q (w 0xf741f184510892 0x1e9c400872a8177 0xf663df894687ab 0x5160a281410169) (w 0x213a1edc3610ea5 0x162a1eec5931a7a 0xa021e8c3d103fe 0xf641ea4281879a)))) (q (q (q (w 0xe8e1d1879487ab 0x5240fa81fd1239 0x12fc3c143d985a6 0x39621efc7bf1876) (w 0x334418143f9825a 0x41c0ef82e08607 0x11a452a83d48803 0xf601e822087ab)) (q (w 0x8c2110c3070601 0xbe617c82ff0832 0x12f2180c2a10465 0x1f404280b50282) (w 0x158416888548833 0x9e42c6442d891e 0x7c41e083090c2a 0x4dc544852903de))) (q (q (w 0x10b442b83690f2a 0xc1c15b82da8863 0x1174218880888bb 0x20dc35a877a8863) (w 0x1176066810b0206 0xbc417d826507f5 0x10b442b861903fa 0xadc183845d0862)) (q (w 0x12263ca836f14c6 0x122440483690719 0x10c622e84310662 0xe2c56881391afd) (w 0xda4155820b07ae 0x1cf404581ec8273 0x22e169828d0522 0xa461c5836f0f29))))) (q (q (q (q (w 0xa42045c33f0116 0x4e4404808b051e 0x214440e8431067e 0x22e247856110aa) (w 0x124a09cc33918f1 0x8c2148c4950856 0x186416981fd0832 0x7219cc42d10ae)) (q (w 0xc245ad81cb0122 0x123c2b088550726 0x20241c283391012 0x7f440443398672) (w 0x1864194436f870a 0xca43b088088653 0xdbc146842d10ae 0xce415087bf00be))) (q (q (w 0xca450e83088653 0x158442a8339051a 0x47c4274329891e 0xce641b83290b26) (w 0xb160e682c50e25 0x8041288985197d 0x2d6c67388090872 0x8063df863f058a)) (q (w 0x84c00282bd0715 0x8041fe8627039a 0xf0426d84910a16 0x171c4ad8d3d1372) (w 0x35c2c9884f08f2 0x207419f833908be 0x22c216885710a2 0x123c2b088550652)))) (q (q (q (w 0x7bc1b88808800b 0x164c427895b008a 0x736194842d10ae 0x103c21c4005800a) (w 0x12044fc813903a2 0x73419f82cf1a72 0x21540458329000a 0x1cda002c48f0ac2)) (q (w 0xbe4117408b83fa 0xbec130822a839b 0xaf62b588b88403 0x193c38184130329) (w 0x65631785b706ee 0xb1600c801f0819 0x8aa17cc5c707a1 0x7e46c9432983b2))) (q (q (w 0x13d427284028673 0x7060e0832086df 0x67e29b85c9033d 0x3e156897f001d) (w 0x6c05a43218b8e 0x17b200dc0250042 0x27a2010c4530b76 0x14d400d402583de)) (q (w 0xdc65328c110a76 0x9e03e8085004d 0x5340d9407d857e 0x210a0a6c30503f6) (w 0x48c1864377800a 0x48e171800706d6 0x1c240f343858f2a 0xe4e0ca801a83cf)))))) (q (q (q (q (q (w 0xb1433b830503cd 0x2da0f3c71f0c7a 0x2de40a8557018a 0x1e72062ccf70f21) (w 0xc2403242c58246 0x50c454880a87a3 0x1a4c5ac86be8807 0x46e56f81210236)) (q (w 0x133c01a8d571b5d 0x70201ac47d08fe 0xd6400d853d09da 0x48633b88890562) (w 0x15d41d58d5503ad 0xb3c56284db04b6 0xcfc4c784810cbe 0x10e424041c181c6))) (q (q (w 0x134405041d78272 0x1d6a050c0a3083e 0x15841bb88550382 0x2d6c2f082688383) (w 0x764180425b92f6 0xe94307816884d3 0x169c0b4c5830afa 0x2b60d780ac8563)) (q (w 0x8c00c801f039d 0x26e41d280be839f 0x18240198130817f 0x2b2161c1c30586) (w 0x8a2056c0910612 0x20fa114c2f704c2 0xcc41584261816e 0x73e0e787b68563)))) (q (q (q (w 0xe341eb82550d49 0x281c1b58c3304de 0xbde1bb875a84df 0x28d201ace130069) (w 0xbc4118825f07f6 0xc060fe809105a6 0x113c23880630741 0xb9c1e6831114ce)) (q (w 0x18d41d9801a80c7 0xc4631788890cee 0xc440df43599022 0x7f40f7861506b2) (w 0xcb20dfc5c715ce 0xbe404881c506b6 0x18341e685c715ce 0x158c40441c5966a))) (q (q (w 0xec443e875a86b3 0x7f40df833f06b2 0x6fe0e285c715ce 0xdf4013805f03d9) (w 0xb4c5e38c450282 0x9e2e381fd110a 0x170400d84ed074d 0x201c67d8a050792)) (q (w 0x10462c83610ca2 0x73c051835d0cee 0x50c6c643598b8e 0x22a41f484030602) (w 0xcfc0e083b109a2 0x6fe0df81cf06b2 0x61c11b82a10041 0x7f42c486070cd6))))) (q (q (q (q (w 0x8633d85c70c2a 0xc8414688f50cd9 0x171c30a84550bb6 0x61e0e781bf0cf6) (w 0x8d412785d51995 0x100413c82b903b2 0x40c45587f30fce 0xc2430a865906ae)) (q (w 0x169c1d288728207 0x15ac0f0857d0afe 0x65431a801a837f 0x20420e0c8890cee) (w 0x80437a43598076 0x222c0a6823503be 0xd6e15b830503fa 0xb6e16d85a901f5))) (q (q (w 0x86c16f810d01f5 0x2e6c3b8834d05b6 0x2c9c285875306c2 0x2cd40fc86070c1e) (w 0xd6c40482f915ce 0x19642e381c106b2 0x3ee0c38615039e 0x43604080890469)) (q (w 0x56c6b380a5071d 0x1c22083f50dca 0xb12052c44305c6 0x171c0e0807b10c2) (w 0x71c2a842db8c2a 0x2c9c56e8c330a36 0xe3c4c283da86b7 0x17ac14682a10536)))) (q (q (q (w 0x10942988c5b0b4e 0x15341f0843f0a16 0x1c32c8b0100da 0x13444b785c705c6) (w 0x1c1ad874680db 0x1d7437384d105c6 0x25bc58f806d038a 0x171c0e0848f037e)) (q (w 0x73c16d84d10c2a 0x9e2150c0fb030e 0x31d462981f9069a 0x7e411842798b8e) (w 0x27843ca42db8536 0x2b9c0e281ef0eb6 0x3ee07d85c70542 0x8bc170808102a1))) (q (q (w 0x311448781d90402 0xc140fe830105fe 0x2820a8c615056e 0xfca050c2c3068a) (w 0xa3409181030f8e 0x394285838f0096 0x65407883e706c2 0x18bc33b81e70082)) (q (w 0x1964051835d108e 0x3ec0c38615039e 0x93c16082348097 0xc8c017833918be) (w 0x19642b5826303c2 0x3762017c2f90c2a 0x73c0a8880709a2 0x40e02580fb030e)))))))) (q (q (q (q (q (q (q (w 0x1e4c1c78add038d 0x142c212875306c2 0x2114373854d0aa2 0x18f44b782e3000e) (w 0x2820cac4d1163e 0x652050c2e3000e 0x24413482db130a 0x28403687590612)) (q (w 0x61c0e78103037e 0x12c268863d01f6 0x38ac28583808097 0x210c17b81511012) (w 0x61c0e780fb0096 0x19ec0d183928097 0xbe0e7802e80db 0x114c190867b0765))) (q (q (w 0x1b401783ff0036 0x73c2e380670cf6 0x12e02581870c2a 0x3bc1f681850d35) (w 0x74c004c0090062 0x171c0fe8ae68143 0x55449e83ec81df 0x63c41f897b16b6)) (q (w 0x18542e3831104c2 0x12c41b80ef100a 0x8ac564802481f7 0xda41b1828d0d7e) (w 0xc3c34b83910bc2 0x72c01880fb0eae 0x20fc19f8b5b12f6 0x185407788050622)))) (q (q (q (w 0x171c02588151076 0x25c09488f2804b 0xe342f08361022a 0xf0441f8a1d067e) (w 0x16243ab81351072 0x7f4013895b18ea 0x205441d8615039e 0x9441a85c7106e)) (q (w 0x80c41a40978096 0x25c40282ab004a 0xecc25840258096 0x162409a83ff0c0e) (w 0x20140fe802712b6 0x19c2e38615153e 0x1e4433d8063106a 0x9602581cf004a))) (q (q (w 0x9e41a6821b05bd 0x2cd420a81f90c1e 0x63c17c8ae7079a 0x20fc0318837016e) (w 0x185401285c70382 0xca2013c04b039e 0x31141be890f00be 0x25e15b830503fa)) (q (w 0x201401380c51069 0x20dc0e78025012e 0x37cc44840b78096 0xdac22982e90642) (w 0xffc3c884b1026e 0x19c33d802f00da 0x9c41a8615016e 0x73c0128097100a))))) (q (q (q (q (w 0x35c45940258096 0xbe1628762804f 0x9c34382c70d7d 0xfe4105402782e2) (w 0x281c1b581f1112e 0x16f2025c2ab03e6 0xae44cd406d8ad6 0x2de1d5847e812f)) (q (w 0x217206bc04106b9 0x3be01285930082 0xd840778c9d01ad 0x40e64e884e81f7) (w 0x202a08aca1d01f5 0xe6c0744137993a 0x18340fa40e9991e 0x164c022875d166a))) (q (q (w 0x164c09b888f004a 0x54608a848f004a 0x201c2c980451089 0x10120c2c4d117d6) (w 0x5440c2878b0b26 0x3ee08a802501f6 0x5462c98045109d 0x9408a80fb1012)) (q (w 0xd8464e80ee81f7 0x153417a855081df 0xb8c00386c507c2 0x13444b7836906c6) (w 0x13442c98c0f0c7a 0x3ec01280ef022b 0x3bc1b080d681df 0x3be07d8025022a)))) (q (q (q (w 0x2ce15980b305d5 0x3be0778a2101f5 0xf0442183c305ed 0x164c42783dd193a) (w 0x97c0f440fb804a 0x171c0078d4e822b 0x18a007c4550cf6 0x73c0074063839e)) (q (w 0x3be1c7836101de 0x6164ad89cd0509 0x73c64e865110b9 0x21120c3c0250b26) (w 0xf842224185830a 0x134458f86c30de6 0x1a342268ce4832b 0x6520d1c2e3000e))) (q (q (w 0x134458e8297051e 0x6c2db8580832b 0x222443f86350a16 0x6fe2e3828d0cee) (w 0x942c98187026d 0x201c328835c826f 0x217209bc1cf026e 0x35a0c3cc9d037e)) (q (w 0x4dc1718187030a 0x9407785930146 0x13444b7819481af 0x9407780d70c7a) (w 0x28c1a483fc81af 0x202442182f702a2 0x84c06b80fb0206 0x35e07780250b26)))))) (q (q (q (q (q (w 0x116c156406380c6 0x9414b80630372 0x18e06b80ef051a 0x24a06bc2930b3d) (w 0xa746014093851e 0x16e43c8873917f2 0xdf4334890f189a 0x3be33b81cf06c2)) (q (w 0x20d45bf81210eed 0x1044ab836101de 0x18540e786770fee 0x1f0c50e40418b8e) (w 0x256c04681ad013e 0x11641308d3d0792 0x20fc19f8a130e72 0x164c41c80450082))) (q (q (w 0x24a04fc063004a 0x1d5c049c3910bc2 0x10441f833f013e 0x20d440a883b008a) (w 0x942c98839193a 0x314402404180c6 0x20e464e88350082 0x10603180250b26)) (q (w 0x19ec03389a30035 0x10441b409f8b8e 0x20e469e83c9013e 0x9603180250b26) (w 0x42c325805d0851 0xe1440440418f5a 0x18e274801a80bb 0x72055c3450155)))) (q (q (q (w 0x7c05a40c583c2 0x1dc200cc0230032 0x17200fc0070182 0x244bd402390a2) (w 0x27a2004cb5b0156 0x2c54012405d9592 0x2c055874481df 0x40e08481c881f7)) (q (w 0x3012084c0911289 0x6c01283ad08a2 0x3be077853f0a7a 0x8e2090c05b1c49) (w 0x75209bcb290356 0x6162ce8599188e 0x61e2d8856b06a9 0x10e20cacaf7071d))) (q (q (w 0x1df20dcc9ef19be 0x6a082c75d020a 0x6fe2d883231c92 0x99c3d888a50035) (w 0x2cec42041c18cfa 0x13f4275801a838b 0x726153838c838f 0x1be252806f0035)) (q (w 0xd420e7c019049d 0x6438141d38032 0x79e00c8aa083b3 0x20a20f8c0190dd5) (w 0x643a141f38032 0x80600c84be83eb 0x1f2a101c0191765 0x643fd420b8032))))) (q (q (q (q (w 0x86e00c88ca8427 0xa72115c019128d 0x64263422f8032 0x8e600c8636846b) (w 0x832112c0190449 0x64471420d8032 0x97e00c8650849f 0xa02114c0190451)) (q (w 0x6402f42618032 0x99e00c832080bf 0x3a010c0190041 0x2cfc0b5400f8032) (w 0x6605a80890466 0x1ec4399820108c1 0x8e421a42018cfa 0x9e61e686cc8473))) (q (q (w 0xa0622483c70409 0x4b6099812d0d0d 0x121a099c0e30f21 0x171c0fe85890c1a) (w 0xb4c0ab42858c32 0xbfc03e81cc82af 0x1f6169861d03fa 0x3a207cc0f90205)) (q (w 0x3ac19f89b90286 0xdfa074c4d107d2 0x25b2075c459076a 0x99c07841038ba6) (w 0x2172078c53b0896 0x2d20a1c763023e 0x1e5a040c0890102 0x12144014267823e)))) (q (q (q (w 0xa7602d875c851f 0x1c35f886700b9 0x2bdc04d405d85c6 0xdb44ba818512ca) (w 0x2b2435542a196f2 0xc7c287889702f6 0x1c31588c906ea 0x257c01887d305c6)) (q (w 0xaac16580d101b6 0x5ee0bc87468063 0x1de2153c75f0016 0x2192156c77f00ee) (w 0x16742cc81d5188e 0xb0e0b888148567 0xb1643d8ae1059d 0x33407181bb1081))) (q (q (w 0x126c03b88688377 0x5e43c542e9891e 0x204a180c00705eb 0x1e4a188c80701de) (w 0x3bc425431f82f2 0x7f44ea432190d2 0x166465e88508653 0xd160c9881c8673)) (q (w 0xd263c980ef0f3d 0xd3642180ef10ad 0x21920e0c4f10381 0x20c21a8c84701de) (w 0x6ea1aac81901de 0xf9c40841bb81de 0xd1c2a485aa86b7 0x7960f280b4868f))))))) (q (q (q (q (q (w 0x60e19d81831819 0x2102031c4fb00c5 0xdd6426878109fe 0x26e1b6809b12e9) (w 0x21121bec1230691 0x2eda1c0c85f01de 0x26a1c2c54d019a 0x172c0e94393832a)) (q (w 0xe6e33e805918b2 0x5c404082611029 0x1c40c83cd1476 0xb3405c803482e3) (w 0x134016813f055e 0xd61c28158805b 0xc615083330061 0x2c5408c850b0069))) (q (q (w 0xb40af4035969a 0xd43c880e31102 0xb60b881790062 0x18e40f7850b1719) (w 0x2ea018c36d12ea 0x168c58a88090456 0x6a05dc3cd169a 0x86e173821b0736)) (q (w 0xa8641b8777100a 0x213c405821b0ef9 0xb3405c8e128437 0x57c026811b027e) (w 0x5f42b380e302b2 0xa840c3821b0237 0xc41ac80bb02e2 0x5c401683cd0182)))) (q (q (q (w 0x1a4a016c0ef0566 0x1740af836916f6 0x38c2b38127023a 0xd442088811316) (w 0x176077835102e2 0x2d3458a85f30a85 0x46c42040bb879a 0x125c1c0860d0176)) (q (w 0x5c402e83110116 0xb407783cd06a2 0x6ec22a816c80bb 0xb4190805d10ae) (w 0x5c418f402d81de 0x2a1202ec02d108e 0x1acc045c0b50102 0xdb41c940bb887a))) (q (q (w 0x211208ec567108e 0x20d408e81910236 0x5c406087790176 0x212c02e8843108e) (w 0x211c1be405d805a 0x46e12f884c8177 0x17408d80bb0621 0xbf2016c02d1096)) (q (w 0xe5c142405d83b6 0x7f470882f9038e 0xab402e835b0177 0xd7416a88690182) (w 0x123c1ce81db026a 0x96460f402d805a 0xc41ba411d91a6 0x47406680e301b6))))) (q (q (w 0xb41e680ef091e 0x5b66528b4c827f 0x288c47b822b0ee1 0x11a40b680cd01b6) (w 0x2a4c09988dc82db 0x4fc016816d0676 0x984044854282fb 0x38c46e4089969a)) (w 0x5f418880891082 0xb4077848f027e 0x27f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013427578130858008),(1,15100207189),(2,123155570753623),(3,1491011),(4,20771337609743055089980549117793075224),(5,548888),(6,990909030104014900),(7,17114603710),(8,27381235811),(9,314462765019802524001237188632),(12,8301863592267556634664),(13,14631420108),(14,792724804889280552),(15,6715317462649887170585),(16,1148541612319227944),(17,123157516910617),(18,2089172),(19,2535563671553217339956758638018564),(21,1677901829),(22,5608368673901508886553),(23,1134990677303443511),(24,968382780059082805),(26,118211794968601),(27,1144053400016183349),(28,100613635866654),(29,138550747037736),(30,118211795296389),(31,139649050722388),(32,636377653827542561888771711028),(33,15101255816),(34,15369429044),(35,123706132201605),(37,32038969437732522105757700),(39,47832446869511),(40,8781663611061588770958),(42,25692293347692855668432917),(43,351319807825870887),(44,139103322087612),(45,1876181),(46,4575184373687676895257),(47,12483698728),(48,572025875844210733),(49,139103053717710),(50,8449572657244570042420),(51,17114603739),(52,7932924208294592192552),(54,16980418765),(55,1108009217821343894),(57,15369773271),(59,16980287575),(60,499942443484299308),(61,138546787024920),(62,824242854515089448),(64,9799016488),(65,860288144343277592),(66,84121834528808),(68,9371914380474607190056),(69,123704857100328),(71,117112150016204),(72,10268778536),(73,309517049565595595787685142553),(74,846777895284269108),(75,9076816018191838306356),(77,314468808652776417167466135592),(78,968358592548855860),(79,140203102314702),(80,17614319675510655420186885696451182613),(81,8322211925),(82,2150175605558665681355235460849681),(84,1008921227375681692),(85,68725986836509),(86,1013396238089224232),(87,69825498406943),(88,15369674805),(89,30239120072723),(90,9798992004),(91,97926681120450758465191940),(93,1148535015250042920),(94,3959857172),(95,8449347444823514849340),(96,477417847941996569),(98,8449401510561984184360),(99,314468808947915308549084954630),(100,9076626847211917049908),(101,2576175541549510750351607013744722),(105,572025876582424629),(106,37782510923150869070675997),(107,8388976681),(108,14942159953224739758086),(110,32040113270980228684161049),(114,139102583947294),(115,16979255381),(116,563003285439946802),(117,117108257202309),(118,139103523487844),(119,2089175),(120,140754602959055),(121,207993875794555023565875363844),(123,84122639949876),(124,117108257235078),(125,702645113142911000),(127,117107988783156),(128,139104194699489),(129,17114456230),(130,8412674646252512837656),(131,84122639835188),(132,117111746928680),(133,117108257234996),(134,80273543774248),(136,117108525670452),(137,117107988668468),(138,797227852612673577),(139,954848892909838389),(141,1139528365750861910),(142,30240126902292),(143,15369674905),(144,117108189241368),(145,58277807513625),(150,14647012062339440762884),(151,563017030140936269),(152,16118715081183692553837738860078137348),(153,954792260074151957),(154,139098422173749),(155,21104030036375405640023172594637570088),(156,68723436593172),(157,1139536064413335593),(158,15101255876),(159,76472490875192307045695513),(161,1135024212408041496),(162,100615582834820),(166,968374534258720808),(167,819708464334290969),(168,1008906928287809577),(169,9335065928875231330390),(171,6752197451545980887080),(173,15089819494550314622984),(178,25388807397082652425232390),(179,9298113876332685008950),(180,71335072812815776356147252),(181,15101100168),(182,9335020892318530445337),(184,47283496722472),(188,572015433302425631),(189,5608382213841006116888),(191,563003283292266521),(193,69822679785517),(194,8523702358),(196,121508518396059),(197,689132665597231156),(198,123153825923132),(200,1139536614907363414),(201,69825498636355),(202,69823149563951),(203,17113341991),(205,120410818715796),(207,15101255887),(209,14942245535911310835716),(210,139103322161238),(211,69825095983126),(212,4612163436275464134681),(213,38388006936217795735076881),(216,1139534415548096657),(217,7932928714642998607924),(220,2535571094356827459098052686889001),(222,140202833838287),(223,1139536613632082077),(224,1139534415682789589),(225,6107619413),(226,9372081013107238641757),(227,121510330744989),(228,262463237818331723932855623684),(230,74355727132368820700774440),(231,12483674284),(233,139100905914525),(234,7181353014),(235,37782621554074615445553172),(236,139100905914420),(238,981893583572369541),(239,90718635196456),(240,125905154768936),(241,21104029996758301810123584488713207838),(242,1017931725567836292),(243,824242854582878340),(244,774709854475821097),(245,1026915284114505769),(246,828762948562386984),(248,1148557008301629588),(249,887309742174822532),(250,7859141735599918260276),(251,100617059360808),(252,11745419304),(253,100616522227752),(254,12282290216),(255,11208286248),(256,139103322169520),(257,122060220317828),(258,114362498097192),(259,819750800901324841),(260,101717039816745),(261,8117526774614909304884),(262,9335047911177784369204),(265,1153060607593136180),(267,18438074320190232779202568),(268,97317987590184),(270,91820295004200),(271,122106193817089299616407615),(272,76775866167856072209104948),(273,101716033871912),(274,1013427026496037017),(275,3691372566),(276,472950223541218124266982146088),(277,118211795787959),(278,101715026550825),(279,12483698833),(280,828759099600601128),(281,828759099466383400),(282,968389382565716100),(283,1148541615004549206),(284,76472970819354333479076048),(285,2150145887743171632728848044646425),(286,8265109703064537825376),(287,311992928758686608703401328670),(289,572025878931234838),(291,120960574529683),(292,1153060607593242676),(293,17613609726801645236845384620470099972),(294,1013428127953821748),(295,118210855846020),(299,4686036002956273795125),(301,20771337617171602684140328392344174616),(302,121504558489631),(303,17114833079),(305,15369347124),(307,117108256833566),(308,828757448319205416),(309,7822239228153448603702),(311,477411800628133919),(313,20771337609746078179342380231326760991),(315,3209981195944710053908),(316,15101255813),(318,8781713154506317283380),(320,118211392774184),(321,824255499839012904),(322,9408830386620163325992),(324,1013430326977044532),(325,1144053407936053374),(327,21104029996749233759523193965762478086),(328,47834259382294),(330,120960574447668),(333,11879702568),(334,117108189724696),(335,118211594100871),(337,77380550641284494938177735),(338,11879456808),(339,83571407331352),(340,138553766936617),(344,69217054195936639607873588),(345,17046528086),(346,139103321694353),(347,12282388532),(348,12550823988),(349,12013690932),(350,16980418756),(352,9076816011044274528403),(353,14227628085),(354,144296340648578605091952771336820838531076),(355,68725651234869),(358,29139474259987),(360,1008876143908749399),(361,101717107744808),(363,76775239109147110192980021),(364,963886880704430134),(365,101166814920744),(366,828760198978109492),(367,846774597487591476),(368,846777896022474804),(370,32038821863774984626946052),(371,15101288663),(372,1144038008866963543),(375,959381083127947397),(376,824250002281013288),(377,1108009764288389255),(378,6715186858263579213878),(379,123159664394264),(380,17113866280),(384,819724958284128310),(385,7859141738347757772936),(386,101717106917416),(387,101717107744820),(388,101715093651496),(389,4685950412570302341145),(390,3911007015290383048726),(391,101717040627765),(392,100064014549046),(393,68725987041311),(394,4320663332188472632507895253082152),(395,11879309343),(396,117656267702332),(398,76770257938786610712264780),(399,7895778478980990681154),(400,138546921832534),(401,1876173),(403,12684615735),(404,824228557307437096),(405,9297731038475702411289),(406,968358041652084868),(407,684615318920396824),(412,1008876143908839511),(418,123153825849411),(419,68723033874452),(420,8456421406),(421,307041168527758110209454997532),(422,123153758814294),(423,139100906020916),(424,8456593494),(425,100615582703668),(426,8456421443),(427,139100905775156),(428,138546787041320),(429,117659959001142),(430,138552828133500),(431,67294743390343628106073905321132367893),(434,959366786456518710),(435,1842042073696870441),(439,1139534415615680718),(440,1153061707440627872),(443,123159664861280),(445,262463237929061735117839589380),(446,567511832936767513),(447,114362363879569),(448,125352782102614),(449,7896026188504696799263),(451,69825498636343),(452,1013427027905290292),(458,1135007170179334231),(460,69824827285529),(462,8322375767),(463,8302030245798761136152),(465,67707778687504693529935925),(471,7859141721853539688500),(476,14429839526),(477,572025876582481973),(478,954832945830068279),(479,1026937276964839556),(482,179225630400518),(488,8449572640197643239464),(490,8265109736052033847348),(491,34088551882759),(492,118209782161448),(495,8265123247951837200480),(496,68725986992205),(499,139102583701558),(500,68725651185684),(501,37782621621646203585658884),(504,32039928803547739469324308),(507,139653010940109),(511,1148556458747240655),(512,6936804518167793008680),(515,6510329933),(516,123709353992340),(517,1108003719121936531),(520,8265096177968984260674),(525,139102919499972),(526,436896998315434009),(529,117111746961561),(531,53332152672281),(532,64987621964039613358063668),(534,123153825923159),(538,1026942225304125638),(539,1135037413527888044),(542,123709353599109),(550,14942245541958624911366),(560,1139534415212888240),(561,1153045214363517088),(570,4095582551216038101038),(576,68726724927508),(577,38387305919405101037068309),(578,69827377463343),(588,1153060608197230779),(589,1144038014773264510),(590,122060220833990),(591,122060220711062),(592,959370087005102132),(597,1013427578130890780),(599,17614035677211874224287235609704153092),(600,8302016735550037934284),(604,76775866352537745550262422),(605,636377351596137203326682284207),(609,262463237892195274617109291030),(613,684600475513184280),(624,105181121517887267174752284),(644,572025878663061551),(656,140202833854684),(658,13959831687),(662,382836208453361669),(664,2555846082063747991168796903096350),(672,222656339697670),(673,9371914363979785339006),(682,8117535783462357073948),(684,125908847075476),(685,77681785940469776760602760),(691,46733204037657),(697,1819524075560017961),(699,67707742059714627722715161),(720,954832948380229716),(721,15101255893),(724,846777896961876020),(727,68723168157727),(730,1026890542418264151),(735,69825498578975),(738,8412152194057900466201),(749,17114603696),(750,15369691343),(751,9371617095063800545304),(752,8389042221),(754,4685909891720541315092),(756,819724959559114806),(772,53332153114644),(784,959370085729984564),(787,8389492795),(790,990909028358987828),(797,69822679760934),(800,572025875844210729),(815,46733271146501),(818,828750302903738501),(826,963856090553565245),(828,1819512527265275933),(833,571987391796207641),(835,1787965337157812228),(836,121504558719036),(839,1842008532686258180),(840,7748326147773932134452),(843,8389115957),(847,46731995848709),(848,314474552821442126820361445401),(849,3210111805282712780825),(851,17614238560735380151424580822768017425),(854,69825498677279),(855,26297162162413942295543812),(857,123709353599123),(862,572025878663045151),(863,1783483730447679532),(864,968387732492722311),(866,1842030525603495980),(872,51682885181459),(877,3318085),(878,118211795427463),(880,97315302375479),(883,68726255427661),(884,990909030103982132),(886,968364639862718598),(887,14429659283),(888,32039854998555396720312336),(891,3318109),(893,9334881264244320411700),(895,828760199582089268),(896,76169374120717993496444980),(901,6789203547829985910836),(904,1022418281489924148),(908,1139527817807241268),(921,139103322087600),(922,117112082309172),(932,1468226811145543686),(938,8412548518521824772136),(944,123151745212464),(948,828750302635139124),(953,959348643239321652),(954,101167352111254),(972,68915560921577844452261940),(976,1026937276561793160),(978,1108003719121903763),(979,118211795263540),(980,454893802491289620),(982,990910129816936500),(983,123314344747336099095494722),(984,1153060607929049303),(985,15100747911),(986,562979092895604761),(988,8523210793),(1000,1153045213960446097),(1001,572010482681241625),(1002,9408663727593414115380),(1005,138548934582325),(1017,1139511871331786804),(1018,125909249073204),(1023,7859159753297231028276),(1031,959370087072161844),(1039,950360687451996212),(1042,7895895596213285339188),(1043,47833453633555),(1045,47832447205407),(1047,68727664525357),(1054,32039928803546090067664916),(1065,16979255326),(1077,4026982431),(1078,69827377741886),(1079,7896161296493316595737),(1080,51682885672982),(1082,954831846116876313),(1083,125909182128261),(1084,436896997308620825),(1086,382838957366747161),(1089,7564052382712138514580),(1091,572025875844169757),(1093,968375087236694163),(1094,67624126308374),(1097,33539064520742),(1099,34088551882774),(1101,1112490274037334068),(1102,38387490377822693342150687),(1104,69827377725500),(1105,69827377725469),(1106,1153045214430683343),(1108,1031393040654835765),(1110,122060220809366),(1111,1067469668241670228),(1119,14430126230),(1123,6510272579),(1124,69825297080375),(1128,9335034403677772824780),(1129,30240126828564),(1130,6715303975492518330420),(1133,262470492037476332793191841836),(1140,22541934731269),(1150,13758939272),(1154,117111746961555),(1158,29139809804293),(1175,689133764974657566),(1178,9076816019291618295955),(1181,69822679785501),(1188,69825498677335),(1192,8389001245),(1193,8523218975),(1194,572010484828979255),(1199,32989040255012),(1201,572010484829143110),(1202,8523276336),(1203,34088551882790),(1209,69827377856604),(1213,68723168157716),(1214,3579082729299831611417),(1216,9445868003702574022860),(1217,7822243730107432730708),(1220,47830836387848),(1221,30240126738437),(1226,572010484829167686),(1227,22541666271249),(1228,15168102535),(1231,563017029335531597),(1232,1450046),(1237,6789122479188066156560),(1242,563003285439946777),(1244,563000536661000252),(1250,1139532216055480416),(1256,1134975281656963095),(1257,53332622876701),(1259,824242854582845526),(1261,30239321432071),(1262,117656267702335),(1267,100061396803607),(1273,68727664902197),(1278,1139534415614607388),(1289,4026867729),(1292,69827377741879),(1294,8389042224),(1299,1026875697132134455),(1300,6715317487940734992405),(1308,47832447107091),(1309,118210789040275),(1312,215421516141055859897210675204),(1339,69827377684511),(1340,15101116552),(1345,69827377872958),(1346,15100608647),(1353,8523317279),(1361,139652338819167),(1365,1139528367697477686),(1366,69827377405983),(1370,68723167977501),(1378,382843355748802580),(1382,69826370822199),(1385,34088551653395),(1386,53332421550148),(1388,69825498669141),(1393,67625804152854),(1402,1819512527466668073),(1403,69822679752751),(1404,69827377725493),(1408,68725986992208),(1414,69827176046639),(1416,69825296998447),(1418,14899929301),(1420,9298127387684947132540),(1427,68725987065941),(1432,8523595835),(1433,15973785815),(1435,1548350),(1436,69827176439887),(1439,108312969494662),(1440,8389091359),(1443,19948973304261589440970756),(1446,14430150806),(1447,9371513496330056687701),(1448,1143983581094969431),(1450,995412629462950021),(1451,572024229395554366),(1453,68723168157732),(1456,1144037465621504206),(1458,963887429252317270),(1463,125358687567913),(1468,572004985123282969),(1475,122408425186410819356295234),(1476,119688342092277903713206338),(1477,16510476454),(1479,68725986926609),(1480,68725987065885),(1485,8389115933),(1488,14899929238),(1490,1026937276561686660),(1492,13960265861),(1515,8523317303),(1532,53332153073695),(1534,15839568068),(1542,69823015346224),(1543,8389361709),(1546,391858252256043033),(1551,32989040254996),(1556,572025877857533981),(1559,391842306719981593),(1561,3691380767),(1563,5839020087),(1566,140752589668572),(1569,1139527817807241369),(1570,855785096552530086),(1573,1139548160517439581),(1576,1108007568553951255),(1578,16510632143),(1579,69827377668125),(1581,68726725238869),(1585,122060220588179),(1588,1139528917520195737),(1591,139103590695076),(1594,17114382502),(1595,69827377856572),(1599,118211258417287),(1601,139103590686896),(1603,981897982155882520),(1608,391858251249369095),(1611,454892702778335252),(1619,69824827088921),(1621,22541666254865),(1622,16980418724),(1628,201218077605937),(1630,572025879535558743),(1635,120960574496901),(1636,391847256133115929),(1659,53332152868895),(1662,391835709247488007),(1664,572025877991931983),(1667,47831507476487),(1668,68725584339004),(1677,828762948696850582),(1678,8389484597),(1692,29140078370836),(1695,16912310325),(1701,68726725247027),(1715,1819512527802261548),(1719,391858251249393671),(1726,9445881522198037528780),(1735,725163654659670032),(1739,47830836387860),(1745,55528894382125),(1766,8264843990133075779605),(1770,4685909891720541560857),(1772,819708464670105654),(1781,1013431426018943123),(1800,1695910),(1810,125354526449688),(1821,131406270922878),(1844,114362498097287),(1845,125356539822121),(1852,15301156894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2745630 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f6247832b0641 0x2d9209fc13f06b2 0x368c4af81878396 0x47407188350676) (w 0xaac09f8135005a 0x4d419d8318823b 0x4d408e88070236 0x212a016c13f005a)) (q (w 0xec1ad405d80ba 0xb609f802d00ba 0xdf2018c3cd0061 0x123c018803b86a2) (w 0x14e029821680bb 0x101c2a680b709c1 0x17f4314865b0a9e 0x325c1088011071e))) (q (q (w 0x31c15782cd0172 0x3040ac815f009a 0x1bdc36d8367121a 0x17740df40118ae6) (w 0x5e40998010809b 0x5b4161848f03aa 0x6c2008c05d005a 0x1ddc41b873913fa)) (q (w 0x11840538564816f 0x67c33e8a7906de 0xf343bd872f08ae 0x2e63dc823a814f) (w 0x2e43ca82b50e61 0x32ac05e80b7014e 0xb0c24781d50182 0x14c06340a782da)))) (q (q (q (w 0x1d414b8a1302ba 0x29c07180d1016e 0x5b416180c10022 0x17424781d5005a) (w 0xf420d81dc8023 0x3bc5a6822b0a86 0x164c1c0403d879a 0x1dd40e9804d00a7)) (q (w 0x56408c80c10f02 0x2104071835503aa 0x123c0778311007a 0x1740168011045a) (w 0xcec14983908023 0xbba008c011005a 0x265c2df8741087e 0x46458c88550f3a))) (q (q (w 0xc841e68b4d0b46 0xf60be8811091e 0x159c69c80b90f39 0xc8401e883f01c6) (w 0x123c008882d10c2 0x61c4694011805a 0x211c18f403d8f52 0x149202ec819009b)) (q (w 0x2d4655873b08ae 0x1de421e84f9048e 0x1d640c88470182 0x12403a80d1018d) (w 0x13e421e8247016a 0x206442380c10ef2 0x34e405c87928093 0x12441a80e30ace))))) (q (q (q (q (w 0x2064016805d1086 0x1260088135108e 0xf406f804b0691 0x213401288471032) (w 0x97c403403d826a 0x12409a884d007a 0xaa201ec011005a 0xf41ae802d00b6)) (q (w 0xe740ea40118022 0xf640c831e805b 0x211a024c17901c9 0x94145404b873a) (w 0x215c2d1884080bb 0x64c0b8407581de 0x29e0088d1d04ae 0x2de3c080ef0ef1))) (q (q (w 0x1a5c4c5837b02b9 0xa34129823300d6 0x2d6c18783910396 0x31e008833f05c6) (w 0x22607780891081 0x2242bb80bb1099 0x2dc4da80c70622 0x5fc2a3817106a2)) (q (w 0x2102044c0a70022 0x34425740c7804a 0x9dc61b898b06c6 0x178468e8697067e) (w 0x1e7c142878a8237 0x4e416380cd098a 0x9c4213811b047e 0x1a5c68e83910bc2)))) (q (q (q (w 0x22420e80c7067e 0x95a044c011014e 0x29e68e8aad0f1a 0x151c0c9833904ad) (w 0x4762d187908237 0x4ce40385a31009 0x69c24881290789 0x4a61f7851f08ca)) (q (w 0x1e5c1dd835f043d 0x29dc3118d1d0f1a 0xcfc4508c77081e 0xcfc45084c50ab2) (w 0x29dc3c88139819a 0x4a426f413f8006 0xd1c36286e30df2 0x3474001813f017a))) (q (q (w 0x228463b840f090a 0x1ac14140bd867e 0x7c14681cb02be 0x63c06d89510f6a) (w 0x34745bc82d1017a 0xa342ed8830803f 0x28742f084af017b 0x37c68e833f1682)) (q (w 0xa143cf40d181a2 0x37e3b3878b09e6 0x1e7c6648361001d 0x33406d80d101be) (w 0x22a007c003018e 0x37c3b3810f01fa 0x254405e80c08117 0x3c13b8d970116)))))) (q (q (q (q (q (w 0x3e68e8003018e 0x943bd80bb0045 0x3c40e88570182 0x440448d1d003e) (w 0x7e08e8792801f 0x213420482370a41 0x2dc03a80c709e6 0x224008801f155a)) (q (w 0x36c07180cd001e 0x7e556801e80eb 0x1d41a68aad0f29 0x1d600780890022) (w 0xb3c2ba84850589 0xd1c0ea8481158a 0x7c19f887d0cbe 0x6340088075001e))) (q (q (w 0x7e008833f0112 0x213460f80210621 0x722010c33f0b46 0xcfc0ac83470cbe) (w 0x94420879f0117 0xd441aa834d0042 0x2240078075003e 0x16c422400f8022)) (q (w 0x7e00785a30b26 0xb3c24281d103ad 0x38c1f484db068e 0x2ab43c84021867e) (w 0x7c008800f0042 0x2a4c0538794803f 0x7e00f8011067e 0x75a010c33f051d)))) (q (q (q (w 0x12142078139068e 0x164c19f88a113e6 0x8203ac5470c46 0x15ca010ccfd068e) (w 0x103c010808986be 0x188c19f88a113e6 0xc41d82c30a8e 0x103c044407580ea)) (q (w 0x188c19f88a113e6 0x3c03a801e8113 0xce401040758022 0x8408d80888043) (w 0x7c03a83450672 0xd2400fc00f0022 0x14e02d80528043 0x14c012808b1081))) (q (q (w 0x31a03ac35506a2 0x8403a80e300a6 0x8600f800f0022 0x1e5a029c67b0fa1) (w 0x14c39f407580b6 0x265c02d885f0efa 0xc0638125185e 0xc063859300ea)) (q (w 0x14e00f8021001e 0x16c19f88210125 0x8400780110b26 0x215a007c0111a3a) (w 0x3c0128841083a 0x3e00f802100a6 0x1d94008caad0e8d 0x3c3ac800f01de))))) (q (q (q (q (w 0x1d1c1b9838a803f 0x8600780ef0eca 0x74c45280590035 0x14e33e87b109f2) (w 0x14c3a2833d0041 0x1d8c100828d0536 0x2c0bc4021801e 0x1d6c07787650ebe)) (q (w 0x7c3a3800f0042 0x2be200fc00f0eb2 0xed405a402189a2 0x14e040816b150a) (w 0x7c09a80110ec5 0x24140da4011801e 0xffc00d8371054a 0x19c33d85db00a6))) (q (q (w 0x2ec07d407580b6 0x9403a875b0ec6 0x22600f800f026a 0x1d7c0058da30011) (w 0x2243a882ab001e 0x11dc14e80750eb6 0x1d8c0088765004a 0x26007801f026a)) (q (w 0x1d72008c0a3065d 0x3c004859300e6 0x2262c98008803f 0x7e007801f0eb5) (w 0x7c00081210011 0x1d92000c00f0eb6 0x3c00080ef054e 0xc72004c00f0eb2)))) (q (q (q (w 0x14543118d01133e 0x1d5c3b281c308be 0x44044829d004a 0x6000800f0012) (w 0x275c0b08b8b0629 0xb4c0488303039a 0x275a004c1fd0c3a 0xbc40e68377008e)) (q (w 0x18740fe809107b2 0x2132007c00105a6 0x6c033801f81a6 0xddc4038a790792) (w 0x24400781550016 0x331a023c0010212 0x10c140832d16c2 0x24407786dd162a))) (q (q (w 0x212a045c0010113 0x22c1bb8153008e 0x201a023c001001e 0x40aa800b003e) (w 0x34c404401f804a 0x2c00f8043069a 0x11c000809102aa 0x694425400f801e)) (q (w 0xe8c45f401f86ee 0x23f41a683df08de 0x3c00f83cd0086 0x34a007c0010122) (w 0x11e00081550016 0xf92045c0910085 0x672049c3c9088e 0x1b82053c0f50302))))))) (q (q (q (q (q (q (w 0x16602c87330662 0x55400589dd0775 0x7cc03e40bb8002 0x5ac00b85e90002) (w 0xd64000809100a6 0x3c000800500ee 0x1e4418b81ec802f 0xb4c03e8983010a)) (q (w 0xc247801705b2 0x5e0078001000a 0x1dc17180470729 0xd7205ec017001e) (w 0x3c2478047006e 0x5e00b80bd0cb2 0x403e814100a5 0x11540848980808f))) (q (q (w 0x11c409867b0b8e 0x1e7a023c0c70002 0x6c03382e90b5e 0x24453c81090792) (w 0x11c0008003018e 0xc00b80c700ee 0x5e0078001000a 0x27a023c001023e)) (q (w 0xbca033c67b01e2 0x21dc4c1409f83fe 0x1f616c800100fa 0xdb401b83bb06b9) (w 0x9442081550016 0xc00b804700fa 0x3c2478001000a 0x40048806801f)))) (q (q (q (w 0x1e2a004c0010112 0x9ca00bc1790652 0xd6c19f878b0a2e 0x34fc24781550016) (w 0x40048077001e 0xe445aa87da806f 0xfc1468cc70206 0x734178823103ce)) (q (w 0xdc16981fd0c3a 0x244004807708ee 0x1dc69f80170002 0x40aa800b0012) (w 0x35412d4009801e 0x25ec050800102aa 0x40aa8b5b01aa 0x33dc69f879d001e))) (q (q (w 0x2423b800f00ee 0xde1378348802f 0x5e004801706a2 0x55416481650595) (w 0x11a445640478002 0x9ec331850b1546 0x61402383330136 0x24ec0c1863b07ae)) (q (w 0x11dc00788970232 0x241b686590556 0x5c1b68955002e 0x11d2004c009001e) (w 0x3a4420401784f6 0x2c06982ab004a 0x72023c00102aa 0x20d400981cb1342))))) (q (q (q (q (w 0xdb431d895503de 0xd74025828b04de 0x40aa8091008e 0xaac0048025001e) (w 0x944328036808f 0xde0048047091e 0xc601b8031008d 0x40ab80211009)) (q (w 0x3c28a80090062 0xb601680488043 0x21044268b4f16a1 0xde004800f004a) (w 0xdc004802106b9 0xdc004835d0176 0x8431e802c8043 0x40aa800b006e))) (q (q (w 0x26004800f0062 0x1af4304805510e1 0x26541ae80218a2a 0xc42016caab100a) (w 0x123c0ea83d90602 0x400780310012 0x3e01089948013 0x122010c0030b41)) (q (w 0x1d82018c1550016 0x78a00ec01d051a 0x201bc4db099a 0x186c25c404780fe) (w 0xf3c24f83e50866 0x11c000814701de 0x15636e80008093 0x15408b81af0091)))) (q (q (q (w 0x51c023817502e6 0x5e43cb40558002 0xedc1c08859109e 0x55400583cd07c6) (w 0x242c9848f0002 0x21c37780b480fb 0xcb2043c00100ff 0x82402a808700fa)) (q (w 0xcb203ec0010012 0x1f403fc07f04f2 0x2410480550002 0xf9421984b880ab) (w 0x12404383cd1742 0x11c63f404981de 0x52430f806f00fe 0x52430f80490002))) (q (q (w 0xefa023c0550002 0xfdc21d86c11666 0x51c36e82030972 0x561e6861b002a) (w 0x217a024c7b300fd 0x72c6564055823e 0xa2c00081550026 0xd740238835004a)) (q (w 0x7c0004013808e 0x47c076406f808e 0x174423803080fb 0x2018c00106ee) (w 0x242c9804700fa 0x408f884480fb 0x1fe0048593008e 0x26aa043c2ab1056)))))) (q (q (q (q (q (w 0x82450981051b1e 0x50c005833f0156 0x21c058815500fa 0x242c9800106ca) (w 0xed40f9816e810f 0x23422c837f035a 0x284c3be81050e7e 0x2c4043833f0156)) (q (w 0x164c03e81430016 0x21e00081550012 0x15204dc67b1af9 0x99c204809b14ee) (w 0x2c43d9845501f2 0x50c03f808706ee 0x11c000815500fa 0x92a02ac0090b26))) (q (q (w 0x7a44b3889704a2 0x14b41bc80af076e 0x20d400982bd195a 0x12c00081550016) (w 0x11c02a835d00ba 0xd7402e83870012 0x320a009c04700aa 0xddc43b8cad022a)) (q (w 0x41ae835b0026 0x4e02a8009008e 0x154025c8a91069 0x1904016407d808e) (w 0x1f402380550012 0x15401282d70026 0x190424d402d8026 0x4c016837705b2)))) (q (q (q (w 0x9400480470002 0x1344013401380aa 0x1846b783770a12 0x117c001852d06ba) (w 0x3b4422885f1016 0x4009883910b2 0x15401280090b26 0x151c0184013808e)) (q (w 0x1952013c04700aa 0x99415f8631126a 0xedc0f48b3f11a2 0x22bc15e8cad18aa) (w 0xd7403685930146 0x15ac4cc861d00aa 0xb600480470026 0xd74016802700dd))) (q (q (w 0x12c013c055008e 0x6e2016c04700aa 0x17ec19f89f31662 0x170c2c383c112c6) (w 0x32f42b5861d025e 0x210431185150a12 0x9400480270026 0x9c454802d00aa)) (q (w 0x2c1b983ba805b 0x9c012849b02aa 0x154000802d06ee 0x840238793008e) (w 0x9c01683770936 0x11c02a80250002 0xc00783768043 0x3b4422885f06ba))))) (q (q (q (q (w 0x4c17180211072 0x11c2c98055004a 0x2d2000c0010012 0x186c14f83d30816) (w 0x3e0a482208013 0x2f5a009c001012d 0x4ac4b2836d0986 0x1c6430882de8043)) (q (w 0x9e000811106ae 0xb6000834f0931 0x1d62018c75f02f5 0xb72023c00107a2) (w 0xe3a025c2bb01fe 0xdb44178b57026e 0x15631182e3000e 0x3a025c0010095))) (q (q (w 0x3e000861f0216 0x18600085a307a9 0x3600084f30019 0x5a2036c6ad0f15) (w 0x2cdc037c0011896 0x1f62d88c6f0c0e 0x1fe05f82b112e5 0x1d7c012817b0ec9)) (q (w 0x1fe000807e810f 0x1fd404bc0150169 0x26e000856b0dde 0xbd418840a18a8e) (w 0x9405040b1901a 0xc7c42640a180b6 0x16c0508847004a 0x1c02d8087000e)))) (q (q (q (w 0x188c0e180ca810f 0xd6c1f3816708be 0x16c2b68387100a 0x15046b340a1891e) (w 0xd0c648888d0522 0x19246a58a4115c6 0x18242d380330c86 0x2ac23d83a517fa)) (q (w 0x21945a7807b08be 0x28402e88411026 0x16c012848f000e 0x2102019c001010e) (w 0x562043c025064e 0x13142a6850b18a2 0x21c16f8655019a 0x1804303860f0c1a))) (q (q (w 0x21d441f88af18de 0x78402d856d106a 0x56c3d740878002 0x31421f806b0aa2) (w 0x2ce42e181ef0bde 0xd2c18d8acd1126 0x95406e80550cfe 0xe3403e828d15ee)) (q (w 0x151c1b68965030a 0x16c04381e1004a 0x181c03740558002 0x7842d88c6f06ae) (w 0xfac56a406f8002 0x109441e853101c2 0x2c0459383e1181e 0x2dc0378869038a)))))))) (q (q (q (q (q (q (q (w 0x154432812301ba 0x16c012856d010e 0x9ac037816680ab 0xfc203ec05b100a) (w 0x204428c806f1452 0x1f403f854d0aa2 0x154402880d0622 0xcc0aa805b000e)) (q (w 0x8202ac00103c2 0x8601288411076 0x39c4be8dd50389 0x1792010c0250042) (w 0x201440688130906 0x8601280070042 0x2104037c7d30f21 0x1f6019805b004a))) (q (q (w 0xc6c5668b391971 0x6144b2838d15ea 0xdf2043c71d06da 0x68c04380a190ca) (w 0x9403e89db0d3e 0xcc02d802100aa 0xcc01080070162 0x1c414c402180b6)) (q (w 0x1ebc34386cb02b6 0x232459c8b89170e 0x1344267834b0636 0xa62019c00104aa) (w 0xfc4052844d0d96 0xcc2a685510a32 0x37457b8255024e 0x2b64186838d15a6)))) (q (q (q (w 0xce1b6818512ca 0xb40e785cb0201 0x4131807b0cfa 0x12c419880a680ab) (w 0x7bc1078e11181a 0x154c2f74071835e 0x81c143827f00a2 0x112c3d983c91c22)) (q (w 0x168441a40518b92 0x20dc063805500e6 0xb7202ac02100b6 0x416f407d8002) (w 0x29600082e0810f 0x3da053c0010221 0x407f40b18002 0x2f600081068177))) (q (q (w 0xaea05fc0010225 0x415b40c18002 0x32e00082b8818b 0xd5a066c001069d) (w 0x437440d18002 0x35600088d481a7 0x1bfa06dc0010df5 0x438040dd8002)) (q (w 0x38600081d881bf 0x1c42071c0010e15 0x41a540e78002 0x3c6000873481d3) (w 0x1712079c00101e5 0x40fa40f58002 0x3e6000875481ef 0x16a207dc0010ed1))))) (q (q (q (q (w 0x404e40fd8002 0x3fe0008772813b 0x1a42080c0010f31 0x43d341038002) (w 0x41e00087ac820b 0x1f52087c0010415 0x43f941118002 0x45600085de8227)) (q (w 0x84a08bc0010491 0x4126411b8002 0x47e00087fe823b 0x203a090c0010529) (w 0x406441278002 0x11600080448193 0x6ca094c00104f9 0x440f41358002))) (q (q (w 0x4e600083ae826f 0x1ea09fc0010851 0x4412407b8002 0x50e00085548283) (w 0xe220a3c0010c41 0x413141498002 0x57e000828882b7 0xc1a0b0c0010315)) (q (w 0x408541658002 0x5a6000862c8217 0x832032c00100c9 0x444d416b8002) (w 0x5c600081e082db 0xe20bac0010611 0x404a40398002 0x4c60008130812b)))) (q (q (q (w 0x77a0bec00106a5 0x4182417f8002 0x61e00084a08307 0x2b20c5c0010801) (w 0x413440ad8002 0x536000814c831b 0x1020a8c00102a1 0x9b40e740018002)) (q (w 0x9404d40418026 0x8402d875b05ee 0x4a42e581ce8137 0x644016819382b6) (w 0x1ec05185b10cfa 0x676039809a805b 0x6c25584e700e1 0x7bc1078e11110e))) (q (q (w 0x1ecc05a80250936 0x5bc08c82ec80e3 0x6820b7c1af06da 0x6042588051166e) (w 0x2340b180990206 0x126c1b6860302de 0x1ecc05a8141004a 0x12ec2af4051835e)) (q (w 0x37ac0e7847308c6 0x14462a82c10036 0x19431e805b035e 0x1154191815b0ad6) (w 0x1ecc43b80b50182 0x12ac33a8c2880a3 0x21dc038805100cb 0x9424d802d0646)))))) (q (q (q (q (q (w 0xc0ce804700b6 0x236a023c09b00aa 0x189c00d84db0082 0x16cc217897318b6) (w 0x4a44178a190b4e 0x1c1b68a830b86 0x1774311815b0ad6 0x1d943ac80418c36)) (q (w 0x11c3af80670006 0xb604d8055005a 0x6a023c12d05c9 0x18cc0098655082e) (w 0x186c5fe8193019a 0x215442185b10bba 0x16c01088370146 0x214402040138ad6))) (q (q (w 0x9442b8013106e 0x210a009c02100b6 0x9442b80130732 0x4e010805b005a) (w 0x1664185803700fd 0x1c02d88751506 0x4a01bc36d0042 0xe640c8404180e6)) (q (w 0x14602d80250936 0xc01b86a102e1 0x188c417859910de 0xdb4028835d1506) (w 0x4c02d80250936 0x78a009c041005a 0x1a0a016ca830b32 0x2a0c016842f002e)))) (q (q (q (w 0x202200bc6230cc2 0xb6010801300e6 0xdcc4178b410171 0xb416c40378c46) (w 0x4e010801300b6 0x215a010c0cb039d 0xd32016c0250006 0x4a002c75b000a)) (q (w 0x274c0744013808a 0xd72020c51d015e 0x7ac0a3404580ba 0x2740c48245064a) (w 0x41a028c013020e 0x1ab473c405584ba 0x41c0ba84c50026 0x5da02dc0070062))) (q (q (w 0xa040e340678332 0x228c3b34071820e 0x15608384c500aa 0x2409f813900cd) (w 0x42c23481c7053e 0x15603d8055020e 0x10cc2f6822f036d 0x1274066864d02ee)) (q (w 0xf4c000813f0272 0x186c14f80090b92 0x41c02a8c4300c6 0x16c01884690216) (w 0x315400d4001800e 0x1c000804c8063 0x71c1e9849c8003 0x21b455a850b0ef6))))) (q (q (q (q (w 0x22026c10706da 0xdb442880470052 0xcd457b86bf0502 0x1dec4358c330682) (w 0x13403d8c69138a 0x1e544288469020e 0x440488430eb6 0x20ec2084001800e)) (q (w 0x1e4a000c0070002 0x2012004c8070fa6 0x4004803500de 0x5ea000c0010046) (w 0x2d2004c659001e 0x50a007c12701fa 0xe405588a1098a 0x534007833102f2))) (q (q (w 0x31400480f50306 0x2600982e303aa 0x53426280ff090d 0x2c3c680f50d5a) (w 0x2600984690012 0x243c8881502f1 0x1f2004c2e303aa 0x2007c0bf02fe)) (q (w 0xb8c0ea803d0012 0x52c06440098002 0x53400780b50176 0xa630f80c50306) (w 0x2441b80611085 0xc7c42140018002 0x2541278ba48013 0x4c04881750316)))) (q (q (q (w 0x1e8459b80a4806b 0x541e681750dda 0x1d1c3cb85930122 0x11dc32c836d0026) (w 0x1c000818502f2 0x1c0c281790f16 0x2f412787a0802b 0x4c04881730162)) (q (w 0x5fc0f7801c807b 0xf408c823d05da 0x11dc2c981750122 0x20241b6875b109e) (w 0x5600080150026 0x5e407a80330f15 0x8c0098185000e 0x8ca00ac001002a))) (q (q (w 0x954020401d8152 0xe44a98a931622 0x6ac3784033964e 0x1e3401c8b0107c2) (w 0x2b64019851d0a32 0x5400082e303aa 0x5441ec875a8067 0x21b458880e8807b)) (q (w 0x2d2020c2551662 0x236a023c11301b6 0x188c19b86e7161a 0x14ac291804710aa) (w 0x254c54982550082 0x213c0c7879506e6 0x4c0a68183103a 0x4640fe81348083))))))) (q (q (q (q (q (q (w 0x60c0208dcd02b2 0x5440aa82e303aa 0x400a8033007a 0x206442380088003) (w 0x5fc05240018002 0x2609380b5017e 0x2d200ac1f90771 0x34c090808f0796)) (q (w 0xce0848cc7040a 0x47a01ec2a30035 0x63407081cf0196 0x2020c09105b6) (w 0x8407b4047870e 0x260a010c2db031a 0x58417f807d02fe 0x3140be81fd0c3a))) (q (q (w 0xd6c03b8175009b 0x1ec051848f0022 0x8202ac0470002 0x311202dc1750122) (w 0x1dc406281fd01be 0x2e4431e810b00b6 0x1b2030c1750a2a 0x55a033c63d02ce)) (q (w 0x18603080670a2a 0x3140c1808305f5 0x1843a881fd0c3a 0x156023800100aa) (w 0x123c1ad8ca70071 0x7ec070800880c3 0x182004c18303ee 0x11e0008055008e)))) (q (q (q (w 0x153c0d584c90de1 0xd1419c8b391292 0x188c0008515025e 0x7aa023c04700ab) (w 0x5ac10380870482 0xf2422480619cd2 0x121c07880631c22 0x19e00986030c0a)) (q (w 0x183423583ad0061 0x182018c0d3091a 0x3154224860f1752 0xc40318e110792) (w 0xaa2018c01300ce 0x11c00080770026 0x123c09d835c80c3 0x4c0008061008e))) (q (q (w 0x19940cc8168808f 0x11e02a804680c3 0x217202ac0dd03d5 0x10b2031c01301da) (w 0x30f2000c001008e 0x70433e84550472 0xdbc08b40478026 0x804023805f0a6e)) (q (w 0x1e5c18b820080bf 0x217400988450002 0x123c03140678026 0x1243ae406780ce) (w 0x12600988450002 0x216441081a90f2d 0x1b6009804900ce 0x62037c36d0329))))) (q (q (q (q (w 0x21b4146850b18c6 0x534000837312a6 0x211440580f90f2e 0xdc3cb40198026) (w 0x42d188390032 0x4c42288591042 0x66024806700da 0x4c00c85b500cd)) (q (w 0xde2d181528033 0x4743ac81750449 0x2ad42d187788093 0x1e4a024c0010092) (w 0x1ec02480010b46 0x164c00082e3006e 0x7c3ac40378032 0x275c0858100803f))) (q (q (w 0xa40c1800f0eb2 0x11dc0008133018a 0x6401b85930026 0x12602c801a806f) (w 0xf3400a84350235 0xdc000867d08aa 0x642c9801300f6 0x560008547003e)) (q (w 0x19200fc08b0001 0x7c41a8001015a 0x642c98015006e 0x1d141988882803f) (w 0x22fc0618c57071a 0x1d1c23887a506e6 0x186c1e68081190e 0x10c0cf813d05ce)))) (q (q (q (w 0x1d5c3ac80150002 0x642c98037003e 0x19641598122802b 0xbe023802e803f) (w 0x14dc29980490f39 0x41598155005e 0x7e00a801f0cb2 0xfbc684833700f1)) (q (w 0x1b9c037882f002e 0x5400085471506 0xb8c003836d0032 0x168c43a40178c46) (w 0x54000801f002e 0x2d40fe888a803f 0x3140c1814d01fa 0xde0fb80e0805f))) (q (q (w 0x164c1ac867d00bd 0x10e00f80190002 0x8d451d860d03c9 0x11e22a8279079a) (w 0x2d04417889d10d9 0xdcc4a98a8304ea 0x11c3c540498c46 0x7c02180010092)) (q (w 0x54c09180e4803f 0x211c00a80011096 0x1a22021c2e3003e 0x14c35981210cea) (w 0x42c98017106a 0x5e00f80430032 0x7b2021c3c90035 0x5741c7806b051a)))))) (q (q (q (q (q (w 0xbec1b082ff0232 0x3140c1861d03fa 0x6400a8593008f 0x5600f8017100e) (w 0x38441e4822314f1 0x1d5c0298121073e 0x54000800302ea 0x123c1c1878a802f)) (q (w 0x8140a48042803f 0x10e000815f08aa 0x1260008003077a 0x124021804d05b1) (w 0x4001848f0a8e 0x384410c85ea8087 0x3741cf84370b92 0x30405d81210096))) (q (q (w 0x1d5c31e845500a6 0x10c00980030022 0x600a8001002e 0x279c00c8243003d) (w 0x214c3ce4003802a 0x11c00a8ca70006 0x600c85930002 0xe009805500f9)) (q (w 0xca008c03d0409 0x115408580910ab6 0x11540af81490022 0x5fc11440118026) (w 0x1d640778764802b 0x660008175002f 0x3c200bc001002d 0x5cc497817f026e)))) (q (q (q (w 0x1200fc10b0122 0x275c08840338022 0xa4004800f109a 0x260008183018a) (w 0x114017803700d1 0x1ec06280170012 0x1dc02e40098002 0x403d8009091e)) (q (w 0x3e00080a08013 0x4432837d0031 0x213404480c68053 0x72017c001002e) (w 0xd40bf80fb01a2 0x2441e683e5174a 0xbc23b80130116 0x5c4098029109a))) (q (q (w 0x2ad405b401d8002 0xbe00080710692 0x62c1d283311371 0x145d283e309a2) (w 0x31c0458091079a 0x21a401780010026 0xa44268017003a 0x204c00780011026)) (q (w 0x27c05a400f8002 0x5d404880f102e6 0x12c0b6813701ce 0x5d4063803f022a) (w 0x4c200bc0010eca 0x2ac0e1847b0752 0x28c22f802d169e 0x4c000885f08ee))))) (q (q (q (q (w 0x21a40d4879e803b 0x74063801700ee 0x1c4098865001e 0x1043ac400f8002) (w 0x3c00c802501de 0x16c5cd80b6802f 0x4425801f06d6 0x201c3ac8019002e)) (q (w 0x5e00780ef004a 0x31d470881c7021d 0x760ba84ca8033 0x7400fc0750009) (w 0x4012807702ea 0x12c10e8018803b 0x8417c810d08da 0x132c00f40198002))) (q (q (w 0x4012807700b6 0xcc67b87668043 0x1dc00e80210e8a 0x7a00ec001004a) (w 0x1dc03d801d0156 0x4200fc001004a 0x12008c17500ee 0x7400f80110156)) (q (w 0x4012807700f6 0x5d400c80248023 0x13646ec40198ea2 0x57c049801a803b) (w 0x1dc400e80050292 0x443a880910032 0x5c03b807b000e 0x46000800f004a)))) (q (q (q (w 0x201c00880010075 0x15a00bc00f01de 0x119c4138a390522 0xac351804f01e6) (w 0x1c095815902ba 0x305200cc02508ee 0x2d1c17585fb0d5e 0x89c01580cf009e)) (q (w 0x4ac00c815902ba 0x53c4044019800e 0x9403b815500ea 0x4400780170032) (w 0x21400a818a801f 0x346c6228083028a 0x60c062800903fa 0x25a004c00f008e))) (q (q (w 0x9c426810500a2 0x3e000800900ee 0x24000859310bd 0x38ec4c040118026) (w 0x108c0cd801b0892 0x1ec33f80ab0f02 0x210401f8115001e 0x4c005876510ae)) (q (w 0x42c018400f8002 0x3bc03b80090eb2 0x31a007c00f00f6 0x289c1c040158002) (w 0x2200bc0010026 0x1400b80198b26 0xc4c35340178002 0x284c19b8b8f17f2))))))))) (q (q (q (q (w 0x203406b878b0012 0x7600480010622 0x2fe418984070de1 0x108400e878b0a2e) (w 0x1dc40cd84230036 0xc443a880d50156 0x2c0028017101a 0x160008015001e)) (q (w 0x38c03080eb036d 0x42c0b281870006 0x2400a8005018a 0xe00980091c4a) (w 0x52400d81f107fd 0x44001810b02be 0x4c0048e250026 0x65c0594003802a))) (q (q (w 0x341c01580f3104e 0x2407a812b02b2 0x218433c40058026 0x1468380d90156) (w 0x2407a812b02b2 0x1d2443c40058026 0x2e0048d070a2e 0x3d403b80070009)) (q (w 0x4c00480030022 0x8c00980091cd6 0x1b4407940058006 0x49428b8d970056) (w 0x39e4003c0091a0e 0x2400180f5031e 0xc07a88c70026 0x3d2007c0130012)))) (q (q (q (w 0x4c004800313a2 0x1b8c0058038802b 0x540ac80cf0d1e 0x1dc683877f11d2) (w 0x14001800f01ea 0x1d9a005c0130012 0x3d4055800f000e 0x2c00980090006)) (q (w 0x1c2c98820800f 0x140a880130012 0x6f404740058012 0x29c279800d0812) (w 0x4c5b78008800f 0x242c980628017 0x4c00c877c801b 0x3c10a8950801f))) (q (w 0xe00480031312 0x1d9c4a8828d0bb5 0x168c005800d0006 0x31c0088005000e) (w 0x42000c4770002 0x1004a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h60 h64 h79 h100 h108 h115 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2745630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4051,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u115 Z980 115),(R u101 Z1898 101),(R u121 Z2936 121)⟩,⟨(R u100 Z177 100),(R u85 Z1157 85),(R (R Z2142 u58 58) u170 170),Z3317⟩,⟨Z496,Z1392,Z2375,Z3757⟩,⟨Z651,(R (R Z1602 u79 79) u96 96),(R Z2592 u122 122),Z3960⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4087,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,Z1958,Z3105⟩,⟨Z359,(R u120 Z1221 120),(R Z2219 u108 108),Z3418⟩,⟨Z517,(R u85 Z1475 85),Z2395,Z3854⟩,⟨Z723,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),Z2020,Z3178⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),(R u101 Z2322 101),Z3522⟩,⟨Z541,(R u32 Z1514 32),(R Z2430 u79 79),Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2804,Z4001⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4158,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z474,(R Z1340 u122 122),Z2354,Z3649⟩,⟨Z592,Z1553,(R Z2484 u108 108),Z3935⟩,⟨Z924,(R (R u100 Z1867 100) u116 116),(R u120 Z2895 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R u1 Z9 1),(R u1 Z9 1)⟩,Z989,(R u37 Z1908 37),(R u121 Z2940 121)⟩,⟨(R u100 Z183 100),(R u85 Z1168 85),(R (R Z2167 u108 108) u122 122),Z3322⟩,⟨Z500,Z1428,Z2381,Z3793⟩,⟨(R (R Z668 u69 69) u79 79),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R u115 Z2642 115) u116 116),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z35,Z4093,Z35,Z35⟩,Z1036,(R u37 Z1962 37),(R u57 Z3117 57)⟩,⟨Z399,Z1235,Z2276,Z3430⟩,⟨Z521,(R u85 Z1488 85),Z2401,Z3871⟩,⟨(R (R Z748 u16 16) u143 143),Z1732,Z2770,Z3985⟩⟩,⟨⟨⟨Z88,Z4128,Z88,Z88⟩,(R u85 Z1066 85),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3546⟩,⟨Z548,Z1519,Z2437,Z3920⟩,⟨(R u85 (R u65 Z875 65) 85),(R u115 (R u100 Z1797 100) 115),(R u120 (R u115 Z2838 115) 120),Z4007⟩⟩,⟨⟨⟨Z139,Z4167,Z139,Z139⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z3257⟩,⟨Z478,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2361,Z3665⟩,⟨Z605,(R u32 Z1558 32),(R Z2511 u51 51),Z3941⟩,⟨Z930,(R u37 Z1874 37),(R u120 (R Z2907 u116 116) 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4063,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨(R u100 Z187 100),(R u32 Z1190 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328⟩,⟨Z504,(R (R Z1445 u96 96) u124 124),Z2386,Z3810⟩,⟨Z690,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u115 Z2646 115),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4101,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1040 u116 116),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨Z406,(R u57 Z1248 57),(R u37 Z2287 37),Z3488⟩,⟨Z528,Z1500,Z2408,(R Z3897 u79 79)⟩,⟨Z818,(R u100 Z1751 100),(R u120 Z2790 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u120 (R u100 Z2049 100) 120),(R Z3206 u122 122)⟩,⟨Z462,Z1325,Z2341,Z3602⟩,⟨(R Z560 u79 79),Z1536,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3924⟩,⟨Z898,(R u115 (R u100 Z1801 100) 115),(R u120 Z2842 120),Z4015⟩⟩,⟨⟨Z152,(R u21 Z1131 21),(R u121 Z2106 121),Z3261⟩,⟨Z483,Z1372,Z2367,Z3689⟩,⟨(R Z614 u108 108),(R u32 Z1562 32),(R u52 Z2553 52),Z3945⟩,⟨Z941,(R u37 Z1882 37),(R u120 (R Z2911 u116 116) 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u101 Z1937 101),(R u121 Z3038 121)⟩,⟨(R Z296 u69 69),(R Z1205 u56 56),(R (R Z2196 u59 59) u171 171),Z3384⟩,⟨Z512,(R u21 Z1455 21),Z2390,Z3820⟩,⟨Z713,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1052 21),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨(R u1 Z421 1),(R u121 Z1268 121),(R u101 Z2313 101),Z3505⟩,⟨Z532,Z1507,Z2414,Z3907⟩,⟨Z830,Z1755,(R u120 Z2794 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u120 (R u100 Z2056 100) 120),Z3211⟩,⟨Z470,(R Z1336 u122 122),Z2345,Z3635⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1546,Z2471,Z3930⟩,⟨Z920,(R u100 Z1845 100),(R u120 Z2888 120),Z4020⟩⟩,⟨⟨Z172,(R u21 Z1141 21),Z2135,Z3293⟩,⟨Z489,Z1388,Z2371,Z3749⟩,⟨Z618,Z1572,Z2586,Z3951⟩,⟨(R u115 Z969 115),(R u101 Z1890 101),(R u57 Z2927 57),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u115 Z981 115),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121)⟩,⟨(R u100 Z180 100),(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318⟩,⟨Z497,Z1393,Z2377,Z3767⟩,⟨Z654,(R (R Z1603 u79 79) u96 96),(R (R Z2593 u116 116) u122 122),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u37 Z1959 37),(R u57 Z3106 57)⟩,⟨Z363,(R u120 Z1224 120),(R Z2220 u108 108),Z3420⟩,⟨Z518,(R u85 Z1478 85),Z2398,Z3866⟩,⟨Z743,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),Z2026,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1288,Z2325,Z3524⟩,⟨Z542,(R u32 Z1515 32),(R Z2432 u79 79),Z3917⟩,⟨(R u85 (R u65 Z862 65) 85),Z1783,Z2806,Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4159,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z475,Z1341,Z2356,Z3651⟩,⟨Z599,(R u32 Z1554 32),(R Z2486 u108 108),Z3938⟩,⟨Z925,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2899 120),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4057,(R u1 Z10 1),(R u1 Z10 1)⟩,Z990,(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨Z184,(R u85 Z1170 85),(R Z2168 u122 122),Z3323⟩,⟨Z501,Z1434,Z2382,Z3794⟩,⟨(R Z669 u69 69),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R u115 Z2643 115) u116 116),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u116 116),(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨Z402,(R u57 Z1239 57),(R u37 Z2278 37),Z3445⟩,⟨Z522,(R u85 Z1490 85),Z2402,Z3872⟩,⟨(R (R Z749 u16 16) u143 143),(R Z1735 u36 36),Z2771,Z3986⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4131,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1068 85),(R u120 Z2045 120),Z3200⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2333,Z3550⟩,⟨Z554,Z1525,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3921⟩,⟨Z883,(R u100 Z1798 100),(R u120 (R u115 Z2839 115) 120),Z4008⟩⟩,⟨⟨Z141,(R u85 Z1111 85),(R u121 Z2096 121),Z3258⟩,⟨Z479,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2362,Z3666⟩,⟨Z608,(R u32 Z1559 32),(R u121 (R u115 Z2516 115) 121),Z3942⟩,⟨Z932,(R u37 Z1875 37),(R u120 (R Z2908 u116 116) 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4064,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u52 Z1002 52),(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z270 u5 5),(R u32 Z1193 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351⟩,⟨Z505,(R (R Z1446 u96 96) u124 124),Z2387,Z3813⟩,⟨(R (R Z693 u16 16) u142 142),Z1659,(R u60 (R u52 Z2662 52) 60),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1041 u116 116),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨(R u1 Z408 1),(R u57 Z1251 57),(R u101 Z2304 101),Z3491⟩,⟨Z529,(R u32 Z1501 32),Z2409,Z3898⟩,⟨Z821,(R u100 Z1752 100),(R u120 Z2791 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4136,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u120 Z2051 120),(R Z3207 u122 122)⟩,⟨Z463,Z1326,Z2342,Z3610⟩,⟨(R Z564 u79 79),Z1543,Z2464,Z3926⟩,⟨Z901,(R u115 Z1808 115),(R u115 Z2849 115),Z4016⟩⟩,⟨⟨Z155,(R u21 Z1132 21),(R u121 Z2109 121),Z3262⟩,⟨Z484,Z1375,Z2368,Z3694⟩,⟨(R Z615 u108 108),(R u32 Z1563 32),(R u52 Z2557 52),Z3947⟩,⟨Z944,(R u37 Z1885 37),(R u57 Z2923 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1017,(R u101 Z1938 101),(R u121 (R u115 Z3039 115) 121)⟩,⟨Z300,(R u120 Z1215 120),Z2214,Z3412⟩,⟨Z513,(R u21 Z1456 21),Z2391,Z3823⟩,⟨Z719,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1053 21),(R u101 Z1998 101),Z3155⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),(R u101 Z2316 101),Z3517⟩,⟨Z533,(R u32 Z1511 32),Z2416,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R u120 Z2795 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u120 Z2057 120),Z3227⟩,⟨Z471,(R Z1337 u122 122),Z2346,Z3639⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1547 u96 96),Z2477,Z3931⟩,⟨Z921,(R u100 Z1848 100),(R u120 Z2889 120),Z4021⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3298 120)⟩,⟨Z491,Z1389,Z2372,Z3752⟩,⟨(R Z640 u5 5),Z1579,(R (R Z2588 u116 116) u122 122),Z3952⟩,⟨Z970,(R u101 Z1891 101),(R u57 Z2928 57),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u115 Z982 115),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨Z181,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),Z3319⟩,⟨Z498,Z1422,Z2378,Z3769⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1604 u79 79) u96 96),(R u115 Z2640 115),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4091,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1026,(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨Z372,(R u120 Z1227 120),(R Z2221 u108 108),Z3424⟩,⟨Z519,(R u85 Z1481 85),Z2399,Z3867⟩,⟨(R (R Z745 u16 16) u143 143),Z1712,(R u101 (R u85 Z2746 85) 101),Z3983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4125,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R (R Z2034 u36 36) u56 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),Z1296,Z2329,Z3525⟩,⟨Z546,(R u32 Z1516 32),(R Z2434 u79 79),Z3918⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1788 u36 36) u51 51),(R (R Z2829 u51 51) u56 56),Z4005⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),Z3240⟩,⟨Z476,Z1353,Z2358,Z3661⟩,⟨Z602,(R u32 Z1556 32),(R Z2487 u108 108),Z3939⟩,⟨Z927,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2905 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4059,(R u1 Z11 1),(R u1 Z11 1)⟩,Z995,(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨(R u100 Z185 100),Z1182,(R (R Z2169 u108 108) u122 122),Z3325⟩,⟨Z502,(R (R Z1442 u96 96) u124 124),Z2383,Z3795⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R u115 Z2644 115) u116 116),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1038 u116 116),(R u37 Z1970 37),Z3129⟩,⟨Z404,(R u57 Z1242 57),(R u37 Z2281 37),Z3446⟩,⟨Z524,(R u85 Z1493 85),Z2404,Z3895⟩,⟨Z814,(R u100 Z1749 100),(R Z2776 u56 56),Z3989⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1069 85),(R u120 Z2047 120),Z3204⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3559⟩,⟨Z558,Z1532,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3922⟩,⟨Z894,(R u115 (R u100 Z1799 100) 115),(R u120 Z2840 120),Z4013⟩⟩,⟨⟨Z146,Z1129,(R u121 Z2100 121),Z3259⟩,⟨Z480,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2365,Z3668⟩,⟨Z612,(R u32 Z1560 32),Z2541,Z3943⟩,⟨Z934,(R u37 Z1878 37),(R u120 Z2909 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4081,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u52 Z1008 52),(R u101 Z1934 101),(R u121 (R u115 Z3036 115) 121)⟩,⟨Z284,(R u32 Z1196 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3352⟩,⟨Z506,(R u21 Z1449 21),Z2388,Z3816⟩,⟨Z699,(R u37 (R u1 Z1666 1) 37),(R (R u52 (R (R Z2670 u36 36) u51 51) 52) u56 56),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨(R u1 Z414 1),Z1256,(R u101 Z2310 101),Z3495⟩,⟨Z530,(R u32 Z1503 32),Z2411,Z3901⟩,⟨(R (R Z824 u79 79) u96 96),(R u100 Z1753 100),(R u120 Z2792 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u120 (R u100 Z2054 100) 120),(R Z3209 u122 122)⟩,⟨Z465,Z1328,Z2343,Z3613⟩,⟨Z565,Z1544,Z2465,Z3927⟩,⟨Z903,Z1809,(R u115 Z2850 115),Z4017⟩⟩,⟨⟨Z158,(R u21 Z1133 21),Z2112,Z3263⟩,⟨Z486,Z1381,Z2369,Z3746⟩,⟨(R Z616 u108 108),Z1566,Z2560,Z3948⟩,⟨(R Z959 u51 51),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,(R u101 Z1939 101),(R u121 (R u115 Z3040 115) 121)⟩,⟨(R Z323 u5 5),(R u120 Z1218 120),(R Z2217 u108 108),Z3415⟩,⟨Z515,(R u21 Z1458 21),Z2392,Z3824⟩,⟨Z720,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1057 21),Z2009,Z3158⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),(R u101 Z2317 101),Z3519⟩,⟨Z534,(R u32 Z1512 32),Z2420,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,Z2796,Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z472,(R Z1338 u122 122),Z2348,Z3644⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z1548 u96 96),(R Z2482 u108 108),Z3932⟩,⟨Z922,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2893 120),Z4023⟩⟩,⟨⟨Z175,(R u21 Z1144 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3304 120)⟩,⟨Z492,Z1390,Z2373,Z3755⟩,⟨(R Z643 u5 5),Z1592,(R (R Z2589 u116 116) u122 122),Z3953⟩,⟨(R u115 Z971 115),(R u101 Z1894 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4055,(R u1 Z7 1),(R u1 Z7 1)⟩,Z983,(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨(R u100 Z182 100),(R u85 Z1167 85),(R (R Z2166 u108 108) u122 122),Z3321⟩,⟨Z499,Z1423,Z2379,Z3774⟩,⟨(R (R Z666 u69 69) u79 79),(R u32 Z1608 32),(R (R u115 Z2641 115) u116 116),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4092,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1029,(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨Z396,(R Z1229 u96 96),Z2222,Z3427⟩,⟨Z520,(R u85 Z1482 85),Z2400,Z3868⟩,⟨(R (R Z747 u16 16) u143 143),Z1729,Z2753,Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u100 Z2042 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1305,Z2330,Z3545⟩,⟨Z547,Z1518,Z2435,(R Z3919 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1796 100),(R u120 (R u115 Z2837 115) 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),Z3247⟩,⟨Z477,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2359,Z3663⟩,⟨Z603,(R u32 Z1557 32),Z2488,(R Z3940 u79 79)⟩,⟨Z929,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 (R Z2906 u116 116) 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u52 Z996 52),(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨(R u100 Z186 100),(R u32 Z1187 32),Z2170,Z3327⟩,⟨Z503,(R (R Z1443 u96 96) u124 124),Z2385,Z3800⟩,⟨Z671,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R u115 Z2645 115) u116 116),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u116 116),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨Z405,(R u57 Z1245 57),(R u37 Z2284 37),Z3447⟩,⟨Z525,Z1496,Z2406,Z3896⟩,⟨Z816,(R u100 Z1750 100),(R Z2777 u56 56),Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R Z3205 u122 122)⟩,⟨Z460,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3560⟩,⟨(R Z559 u79 79),Z1533,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3923⟩,⟨Z897,(R u100 Z1800 100),(R u120 Z2841 120),Z4014⟩⟩,⟨⟨Z149,(R u21 Z1130 21),(R u121 Z2102 121),Z3260⟩,⟨Z481,Z1369,Z2366,Z3670⟩,⟨(R Z613 u108 108),(R u32 Z1561 32),(R u52 Z2544 52),Z3944⟩,⟨Z936,(R u37 Z1879 37),(R u120 (R Z2910 u116 116) 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1936 101),(R u121 Z3037 121)⟩,⟨Z291,(R u32 Z1199 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3378⟩,⟨Z510,(R u21 Z1452 21),Z2389,Z3817⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1050 21),(R u101 Z1995 101),(R u121 Z3144 121)⟩,⟨(R u1 Z420 1),(R u121 Z1265 121),(R u101 Z2311 101),Z3500⟩,⟨Z531,(R u32 Z1504 32),Z2413,Z3904⟩,⟨(R (R Z827 u79 79) u96 96),(R u100 Z1754 100),(R u120 Z2793 120),Z3996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u100 Z2055 100),(R Z3210 u122 122)⟩,⟨Z469,Z1331,Z2344,Z3632⟩,⟨Z567,Z1545,Z2470,Z3929⟩,⟨Z906,(R u115 Z1811 115),(R u120 Z2887 120),Z4018⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1140 21),Z2117,(R u120 Z3292 120)⟩,⟨Z488,Z1384,Z2370,Z3747⟩,⟨(R Z617 u108 108),Z1569,(R (R Z2566 u58 58) u178 178),Z3950⟩,⟨Z967,(R u101 Z1889 101),(R u57 Z2925 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1020,Z1957,(R u121 Z3041 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1220,(R Z2218 u108 108),Z3417⟩,⟨Z516,(R Z1470 u157 157),Z2394,Z3825⟩,⟨Z722,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,Z3166⟩,⟨(R u65 Z440 65),(R u121 Z1277 121),(R u101 Z2320 101),Z3521⟩,⟨Z538,(R u32 Z1513 32),Z2425,Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,Z2797,Z4000⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z473,(R Z1339 u122 122),Z2351,Z3645⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R Z1550 u96 96),(R Z2483 u108 108),Z3934⟩,⟨Z923,(R (R u100 Z1866 100) u108 108),(R u120 Z2894 120),Z4024⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3313 u96 96) u124 124)⟩,⟨Z495,Z1391,Z2374,Z3756⟩,⟨Z650,Z1597,(R (R Z2591 u116 116) u122 122),Z3959⟩,⟨(R u115 Z972 115),(R u101 Z1896 101),(R u121 Z2935 121),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
