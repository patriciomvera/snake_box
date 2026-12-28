import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1969571 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13946297033705294348346) (lf 155653) (lf 155653)) (node (lf 35736342732817) (lf 126455917625396) (lf 35736342732817) (lf 35736342732817)) (lf 35738221977645) (lf 123709622395033)) (node (node (lf 110511187370119) (lf 3211553) (lf 110511187370119) (lf 110511187370119)) (node (lf 56628540203047) (lf 16912449620) (lf 56628540203047) (lf 56628540203047)) (lf 106115557105825) (lf 1859683)) (node (node (lf 46730922074131) (lf 3195245) (lf 46730922074131) (lf 46730922074131)) (lf 3984766962290204639244) (lf 468414498119122952) (lf 132506789159081)) (node (node (lf 119307817394313) (lf 123155772080156) (lf 119307817394313) (lf 119307817394313)) (lf 3959857203) (lf 1712335) (lf 132507192074417))) (node (node (node (lf 2483200005) (lf 139104127525053) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954585) (lf 16107044918) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 68725718605909)) (node (node (lf 95118293082253) (lf 3326251) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 15772450916) (lf 26940786647049) (lf 26940786647049)) (lf 1859779) (lf 134706081079493)) (node (node (lf 83418980840616371454885892) (lf 3178881) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 8560262138234951729288) (lf 68727060930661)) (node (node (lf 87421711769747) (lf 117658348077086) (lf 87421711769747) (lf 87421711769747)) (lf 522446697188851732) (lf 53331750363153) (lf 1007667))) (node (node (node (lf 2617319431) (lf 925761) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 688195) (lf 417827) (lf 417827)) (lf 35738356244511) (lf 123709890863261)) (node (node (lf 927837191354318991) (lf 3326271) (lf 927837191354318991) (lf 927837191354318991)) (lf 128105521225897) (lf 1026930679425286276) (lf 9076870068535266394310)) (node (node (lf 47830433718279) (lf 131951059927056) (lf 47830433718279) (lf 47830433718279)) (lf 16040452239) (lf 1925325) (lf 139104127393965)) (node (node (lf 88521223397525) (lf 14362001443) (lf 88521223397525) (lf 88521223397525)) (lf 531458844581576726) (lf 8855378520966094717072) (lf 1859763))) (node (node (node (lf 22541666164743) (lf 3178765) (lf 22541666164743) (lf 22541666164743)) (node (lf 125906229469349) (lf 16913031292) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299262110) (lf 1794207)) (node (node (lf 7674638256168252833928) (lf 3293515) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433773) (lf 127008023060679) (lf 7047258185)) (node (node (lf 118208171532435) (lf 126454038577176) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783057) (lf 15906513101) (lf 16040911055)) (node (node (lf 279240771163570190) (lf 123156577386536) (lf 279240771163570190) (lf 279240771163570190)) (lf 4228341787) (lf 4280059003001081724948) (lf 16443547829)))) (node (node (node (node (lf 1106053) (lf 2056411) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 138550545711156) (lf 53330676293657) (lf 53330676293657)) (lf 33538661785629) (lf 123159866572952)) (node (node (lf 110511187370117) (lf 3309861) (lf 110511187370117) (lf 110511187370117)) (node (lf 88859811120685952352403462) (lf 14362173526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869299194305118368) (lf 1053968771944571074)) (node (node (lf 15944596496389) (lf 3162479) (lf 15944596496389) (lf 15944596496389)) (lf 12684992677) (lf 119310502125765) (lf 1080992019110232232)) (node (node (lf 7969822190145161576596) (lf 15771861020) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 92484965266054652776169490) (lf 13893165199) (lf 1085498367919587504))) (node (node (node (lf 9463472261) (lf 1139548160517701820) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 109964048269376) (lf 106113677893785) (lf 106113677893785)) (lf 106115557073053) (lf 53332555767837)) (node (node (lf 918828892453732493) (lf 3326257) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 468400752277356552) (lf 131956831289446) (lf 468400752277356552) (lf 468400752277356552)) (lf 55531042054213) (lf 9003056068993060733092)) (node (node (lf 86321931657349) (lf 86871082516496) (lf 86321931657349) (lf 86321931657349)) (lf 7449600047) (lf 630851) (lf 68726792429645)) (node (node (lf 981886983952629915) (lf 10604077086) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996881045) (lf 123709085573321) (lf 4501537042519412064306))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 55528357437477) (lf 15033172035) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148511) (lf 1008927827197264028)) (node (node (lf 26940249612297) (lf 3227973) (lf 26940249612297) (lf 26940249612297)) (lf 8560081976655523119240) (lf 56630151028807) (lf 9076870067985174806694)) (node (node (lf 47832446984211) (lf 10200834072) (lf 47832446984211) (lf 47832446984211)) (lf 26941189333009) (lf 1925339) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 876579) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 6107603027) (lf 1024117))) (node (node (node (lf 22541666164741) (lf 3326223) (lf 22541666164741) (lf 22541666164741)) (node (lf 125906229436549) (lf 125357748158536) (lf 125906229436549) (lf 125906229436549)) (lf 4362592305) (lf 1695903)) (node (node (lf 1812127763) (lf 3293521) (lf 1812127763) (lf 1812127763)) (lf 1925295) (lf 118211393151111) (lf 7584161833)) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 13758931085) (lf 8855513644349823500462)) (node (node (lf 18144022470681) (lf 15771959336) (lf 18144022470681) (lf 18144022470681)) (lf 4501284810151336230938) (lf 47834259308566) (lf 974935)))) (node (node (node (node (lf 1597575) (lf 8389615709) (lf 1597575) (lf 1597575)) (node (lf 87046201075363972919820304) (lf 13422362678) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 95509714830349899919622172) (lf 8255135771)) (node (node (lf 110512261177481) (lf 3227943) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338427527) (lf 125359358771296) (lf 127005338427527) (lf 127005338427527)) (lf 1597507) (lf 55531981545509)) (node (node (lf 46730922074117) (lf 3342703) (lf 46730922074117) (lf 46730922074117)) (lf 15906349229) (lf 119310502125705) (lf 909419)) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 1712209) (lf 1085497268139327664))) (node (node (node (lf 11074117765) (lf 2023615) (lf 11074117765) (lf 11074117765)) (node (lf 106113677861009) (lf 125357211287616) (lf 106113677861009) (lf 106113677861009)) (lf 139100905971885) (lf 51132995575837)) (node (node (lf 9961593105863934074886) (lf 3195197) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318121824393) (lf 16912449643) (lf 97318121824393) (lf 97318121824393)) (lf 55531042021381) (lf 57731273252903)) (node (node (lf 702645114753925252) (lf 9664118800) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819243183) (lf 745551) (lf 139104396091621)) (node (node (lf 51129237069845) (lf 11274616867) (lf 51129237069845) (lf 51129237069845)) (lf 9002839869819446395028) (lf 132505178579145) (lf 2007251))) (node (node (node (lf 13355786375) (lf 3260675) (lf 13355786375) (lf 13355786375)) (node (lf 55528894341157) (lf 15435874371) (lf 55528894341157) (lf 55528894341157)) (lf 11732412989545260630046) (lf 15101288607)) (node (node (lf 2951695242168969052172) (lf 3162439) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 385069) (lf 56630687948871) (lf 57731273498697)) (node (node (lf 47832446984199) (lf 105563317338136) (lf 47832446984199) (lf 47832446984199)) (lf 26941055115281) (lf 6241787981) (lf 13503521126143666798638)) (node (node (lf 18144022454295) (lf 98967321215016) (lf 18144022454295) (lf 18144022454295)) (lf 105565532881064) (lf 14698602707) (lf 8389566565))) (node (node (node (lf 40133852274697) (lf 3211543) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682362613892) (lf 138551887888456) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4362477601) (lf 6510321697)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 18143619751945) (lf 98966515908636) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607913) (lf 8707854109071898083468) (lf 7584210993)) (node (node (lf 18144022437905) (lf 105565196386356) (lf 18144022437905) (lf 18144022437905)) (lf 12819325083) (lf 14564384967) (lf 7986667575)))) (node (node (node (node (lf 1409359877) (lf 8389369917) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910173) (lf 15301640246) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 1794203)) (node (node (lf 9887797121270329483268) (lf 3195179) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (lf 811075) (lf 4280131071041755430948)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 128107668906121) (lf 1958123)) (node (node (lf 10404368998033204142098) (lf 10603749406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661720085) (lf 53331750395977) (lf 974931))) (node (node (node (lf 13221798021) (lf 1024097) (lf 13221798021) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 131954281152576) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 139103322218715)) (node (node (lf 96217938927759) (lf 3326269) (lf 96217938927759) (lf 96217938927759)) (lf 128104984289445) (lf 112713432342661) (lf 4353927054535982596166)) (node (node (lf 47830433718291) (lf 9664364560) (lf 47830433718291) (lf 47830433718291)) (lf 11745419407) (lf 12175328519692063703106) (lf 139104396091565)) (node (node (lf 51129237020685) (lf 548899) (lf 51129237020685) (lf 51129237020685)) (lf 30239992635415) (lf 123709085524113) (lf 2023603))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 1925315) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953575599) (lf 15101190303)) (node (node (lf 6493974569610265067656) (lf 3162443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 483375) (lf 98531217821732469624815622) (lf 7047274537)) (node (node (lf 118207768879251) (lf 10201235480) (lf 118207768879251) (lf 118207768879251)) (lf 62125695639569) (lf 5167947789) (lf 132507192058031)) (node (node (lf 34636696838159) (lf 13087604776) (lf 34636696838159) (lf 34636696838159)) (lf 4228358203) (lf 51132995510293) (lf 7852564533))) (node (node (node (lf 79791760605864921497911300) (lf 3162395) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 15435874388) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 15101206689)) (node (node (lf 12013723795) (lf 3228003) (lf 12013723795) (lf 12013723795)) (lf 3020201997) (lf 57729259987013) (lf 128108608430249)) (node (node (lf 17593863929864) (lf 13087506460) (lf 17593863929864) (lf 17593863929864)) (lf 8855301943827497320616) (lf 7449731143) (lf 132507192107241)) (node (node (lf 53328528793617) (lf 12080283700) (lf 53328528793617) (lf 53328528793617)) (lf 35738222026781) (lf 14430036119) (lf 2056315))))) (node (node (node (node (node (lf 286725) (lf 2072827) (lf 286725) (lf 286725)) (node (lf 53328528777233) (lf 12080472116) (lf 53328528777233) (lf 53328528777233)) (lf 35738221977629) (lf 123159866687688)) (node (node (lf 110512261111943) (lf 3244321) (lf 110512261111943) (lf 110512261111943)) (node (lf 56628540137479) (lf 123159664394326) (lf 56628540137479) (lf 56628540137479)) (lf 106115288670369) (lf 6913040483)) (node (node (lf 29139004465171) (lf 3244397) (lf 29139004465171) (lf 29139004465171)) (lf 11879686309) (lf 468418346611163144) (lf 1080992019110461640)) (node (node (lf 119309428007049) (lf 125354795368476) (lf 119309428007049) (lf 119309428007049)) (lf 3557187603) (lf 16040730831) (lf 132507191877809))) (node (node (node (lf 4630683653) (lf 1139548161054703836) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910161) (lf 16912449590) (lf 106113677910161) (lf 106113677910161)) (lf 106115557138605) (lf 51133398294557)) (node (node (lf 112710479126669) (lf 3178801) (lf 112710479126669) (lf 112710479126669)) (node (lf 468400752277372964) (lf 131956697071716) (lf 468400752277372964) (lf 468400752277372964)) (lf 1613893) (lf 9003074085041039229124)) (node (node (lf 86321931657363) (lf 3211649) (lf 86321931657363) (lf 86321931657363)) (lf 3154436111) (lf 8560262142083443769480) (lf 62129722662989)) (node (node (lf 102815008792731) (lf 123155906297886) (lf 102815008792731) (lf 102815008792731)) (lf 522450545680875540) (lf 62127843385361) (lf 811091))) (node (node (node (lf 4764803079) (lf 794689) (lf 4764803079) (lf 4764803079)) (node (lf 811043) (lf 1597524) (lf 811043) (lf 811043)) (lf 35738356211759) (lf 139103322218653)) (node (node (lf 927837191354310790) (lf 3350935) (lf 927837191354310790) (lf 927837191354310790)) (lf 128105521160329) (lf 1026932878448541828) (lf 9076870068535266394278)) (node (node (lf 47832447000599) (lf 138548129792016) (lf 47832447000599) (lf 47832447000599)) (lf 8781505959783715618958) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 103914654638235) (lf 15033172003) (lf 103914654638235) (lf 103914654638235)) (lf 531454995955236886) (lf 8855446076609906966672) (lf 1728691))) (node (node (node (lf 40133852209159) (lf 3244301) (lf 40133852209159) (lf 40133852209159)) (node (lf 125905424130181) (lf 13422461000) (lf 125905424130181) (lf 125905424130181)) (lf 1581121) (lf 1761487)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (lf 1532077) (lf 118210990497927) (lf 7047258153)) (node (node (lf 118208171532423) (lf 10201423896) (lf 118208171532423) (lf 118208171532423)) (lf 132504104607919) (lf 14027432077) (lf 16040911023)) (node (node (lf 12819095695) (lf 125355600674856) (lf 12819095695) (lf 12819095695)) (lf 8254906427) (lf 522468140014665748) (lf 138554908639412)))) (node (node (node (node (lf 1204357) (lf 2056379) (lf 1204357) (lf 1204357)) (node (lf 53330676293649) (lf 12885426230) (lf 53330676293649) (lf 53330676293649)) (lf 68723570810925) (lf 1794139)) (node (node (lf 110512261111941) (lf 3326245) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218610196615) (lf 15772336214) (lf 96218610196615) (lf 96218610196615)) (lf 869299194305052832) (lf 1876069)) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 11611185293) (lf 119311039013063) (lf 1080992018976014504)) (node (node (lf 7969822186296669536392) (lf 131951865233436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550840499) (lf 1958095) (lf 8892402629997261095088))) (node (node (node (lf 10000343173) (lf 9335178535360133824700) (lf 10000343173) (lf 10000343173)) (node (lf 123705863938201) (lf 12885590080) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 68725987057741)) (node (node (lf 1171471) (lf 3277107) (lf 1171471) (lf 1171471)) (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 46734143692805) (lf 9003074083391570215076)) (node (node (lf 99516339658901) (lf 9663963152) (lf 99516339658901) (lf 99516339658901)) (lf 7449468943) (lf 745549) (lf 68726792429613)) (node (node (lf 981886983952621714) (lf 15771877406) (lf 981886983952621714) (lf 981886983952621714)) (lf 6936804533563976614036) (lf 132505178595529) (lf 2023669))) (node (node (node (lf 9597689991) (lf 3195139) (lf 9597689991) (lf 9597689991)) (node (lf 29139809902597) (lf 15033983072) (lf 29139809902597) (lf 29139809902597)) (lf 34638307647519) (lf 1135028616763637916)) (node (node (lf 44533509529617) (lf 3260741) (lf 44533509529617) (lf 44533509529617)) (lf 8560118005452542083208) (lf 56630687899719) (lf 1908841)) (node (node (lf 30238650327047) (lf 92369177608216) (lf 30238650327047) (lf 30238650327047)) (lf 62125695688745) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 8117414155484147122316) (lf 1925155) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288703129) (lf 5704933395) (lf 958565))) (node (node (node (lf 40133852209157) (lf 3178773) (lf 40133852209157) (lf 40133852209157)) (node (lf 810742502202318980) (lf 126457259802696) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738221944865) (lf 1008926177661403294)) (node (node (lf 3422740499) (lf 3342673) (lf 3422740499) (lf 3422740499)) (lf 1925307) (lf 127007486173319) (lf 62129453998121)) (node (node (lf 18143619768341) (lf 86871887822876) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766673) (lf 15906611405) (lf 1974385)) (node (node (lf 18144022470673) (lf 131952670539816) (lf 18144022470673) (lf 18144022470673)) (lf 12819341499) (lf 64877025181718) (lf 974903)))) (node (node (node (node (lf 1597587) (lf 8389615677) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919787536) (lf 688182) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 95509714816837451367415836) (lf 549489738181656602)) (node (node (lf 110512261243017) (lf 3309863) (lf 110512261243017) (lf 110512261243017)) (node (lf 95668787273862) (lf 126458870415456) (lf 95668787273862) (lf 95668787273862)) (lf 565315) (lf 57731139018789)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 15906218125) (lf 128106595147913) (lf 876643)) (node (node (lf 17044376608787) (lf 98966650126366) (lf 17044376608787) (lf 17044376608787)) (lf 33538661834789) (lf 53331750412361) (lf 958563))) (node (node (node (lf 13221601413) (lf 1958079) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 126456722931776) (lf 123705863905425) (lf 123705863905425)) (lf 139100905971869) (lf 68725718556701)) (node (node (lf 9961593105864873598982) (lf 3244349) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 128104984289447) (lf 16913358972) (lf 128104984289447) (lf 128104984289447)) (lf 97926090784102505085681668) (lf 61029808365639)) (node (node (lf 810733704834072708) (lf 105562780467216) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879702671) (lf 876623) (lf 132507057823949)) (node (node (lf 51131384569883) (lf 12080021539) (lf 51131384569883) (lf 51131384569883)) (lf 9002857884217955877012) (lf 132506252353741) (lf 2007219))) (node (node (node (lf 10134610055) (lf 3293443) (lf 10134610055) (lf 10134610055)) (node (lf 55528894275589) (lf 15436636262) (lf 55528894275589) (lf 55528894275589)) (lf 106115691405471) (lf 15101255887)) (node (node (lf 2951695242168969052168) (lf 3211591) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 483373) (lf 56630687883271) (lf 57731273498665)) (node (node (lf 84022336846697872777953286) (lf 10201096216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62125695672361) (lf 7315529805) (lf 13503516619794991923246)) (node (node (lf 34636831121431) (lf 11274731560) (lf 34636831121431) (lf 34636831121431)) (lf 101716906541208) (lf 14430134419) (lf 8389566549))) (node (node (node (lf 40134926016521) (lf 3227927) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026919682631049348) (lf 14362001492) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 292768064666468384) (lf 53332488618016)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (lf 4094042157) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 17593863946260) (lf 10469425180) (lf 17593863946260) (lf 17593863946260)) (lf 132503030800529) (lf 1695823) (lf 7584194609)) (node (node (lf 35736342749209) (lf 12080144436) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150620029082) (lf 14564384919) (lf 2023655)))) (node (node (node (node (lf 2483101701) (lf 68726792364093) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954589) (lf 15435874358) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472891) (lf 1810525)) (node (node (lf 9887797121271134789636) (lf 3244331) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 26940786663461) (lf 138553498501216) (lf 26940786663461) (lf 26940786663461)) (lf 1614019) (lf 4280113054993776934948)) (node (node (lf 46732801122309) (lf 3277179) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 8560262142083443769540) (lf 1925347)) (node (node (lf 10404369013426501156891) (lf 13087522846) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 270245118056103956) (lf 62127843418185) (lf 974899))) (node (node (node (lf 7231862348606289805445) (lf 1024065) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8264866511433774596240) (lf 138551351017536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 123709890977949)) (node (node (lf 96217938911367) (lf 3162431) (lf 96217938911367) (lf 96217938911367)) (lf 101716168319113) (lf 125907571875973) (lf 4353927054535982596134)) (node (node (lf 30238650343447) (lf 117657408552976) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 1695949) (lf 132507057627309)) (node (node (lf 51131384569877) (lf 1597475) (lf 51131384569877) (lf 51131384569877)) (lf 34638307581975) (lf 132505178546321) (lf 2056419))) (node (node (node (lf 13356032135) (lf 3178761) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 16107044931) (lf 99517413531813) (lf 99517413531813)) (lf 12953575583) (lf 1843359)) (node (node (lf 7674638247921714299016) (lf 3195211) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 483363) (lf 98531217821735768159698950) (lf 7584161893)) (node (node (lf 87421443301511) (lf 117657945423896) (lf 87421443301511) (lf 87421443301511)) (lf 91882494649641645491191824) (lf 7315628109) (lf 16175194319)) (node (node (lf 144132232251097102) (lf 109962437656616) (lf 144132232251097102) (lf 144132232251097102)) (lf 4094124083) (lf 522468140014780484) (lf 7852433461))) (node (node (node (lf 79791760605869319544422404) (lf 3244315) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239321546759) (lf 876628) (lf 30239321546759) (lf 30239321546759)) (lf 106115691323553) (lf 123709890961569)) (node (node (lf 7748434236364146507923) (lf 3309923) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7315234853) (lf 40136939708425) (lf 132506789388489)) (node (node (lf 88520954929289) (lf 109961632350236) (lf 88520954929289) (lf 88520954929289)) (lf 8855234388183685070992) (lf 5302181903) (lf 132507192107217)) (node (node (lf 53330676293663) (lf 117659824472116) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504349) (lf 9076770979996205891734) (lf 8389615707))))) (node (node (node (node (node (lf 286727) (lf 16980599003) (lf 286727) (lf 286727)) (node (lf 35736342700049) (lf 15772057652) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311925) (lf 123159866687640)) (node (node (lf 110510650499205) (lf 3178789) (lf 110510650499205) (lf 110510650499205)) (node (lf 88858040197222780681601030) (lf 125358687682646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7121298999747529801888) (lf 106993846205060452603936802)) (node (node (lf 46731190509587) (lf 3309933) (lf 46731190509587) (lf 46731190509587)) (lf 12685025453) (lf 468418346611146760) (lf 1080992019110461608)) (node (node (lf 6789122479188201341064) (lf 126454307012636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959873587) (lf 1695943) (lf 132507057856689))) (node (node (node (lf 4630814725) (lf 1139548161054703804) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954577) (lf 12885450816) (lf 123705863954577) (lf 123705863954577)) (lf 106115557138589) (lf 53332555767885)) (node (node (lf 112710479093893) (lf 3211569) (lf 112710479093893) (lf 112710479093893)) (node (lf 468396903785332744) (lf 138553766936676) (lf 468396903785332744) (lf 468396903785332744)) (lf 46734412161093) (lf 9003074085041039229092)) (node (node (lf 99516071190675) (lf 3342721) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 8560262142083443753096) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 125354929586206) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 101553901283135817486237712) (lf 811059))) (node (node (node (lf 2617434119) (lf 1729450434148171840) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 14362001475) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 139103053652125)) (node (node (lf 1187857) (lf 3178821) (lf 1187857) (lf 1187857)) (lf 6789194545579406164104) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 30238650327059) (lf 85772107743256) (lf 30238650327059) (lf 30238650327059)) (lf 1450033) (lf 1925327) (lf 9298240007368015970476)) (node (node (lf 6936696433977169445004) (lf 15301640227) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 531458844581478422) (lf 1728595) (lf 9224480056518695862450))) (node (node (node (lf 40134925950983) (lf 3211535) (lf 40134925950983) (lf 40134925950983)) (node (lf 99517413499013) (lf 117661166649416) (lf 99517413499013) (lf 99517413499013)) (lf 35738356260913) (lf 14430101663)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (lf 1925293) (lf 127007083520135) (lf 57731139051561)) (node (node (lf 711652314142883974) (lf 15771828248) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030849681) (lf 14832738501) (lf 131407143362735)) (node (node (lf 7010483411371519295630) (lf 126455112319016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 3959840795) (lf 1761367) (lf 2023543)))) (node (node (node (node (lf 1597573) (lf 16846119099) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 548918) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810909) (lf 8255152219)) (node (node (lf 92919001391241) (lf 3162407) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 131955757547606) (lf 127005338443943) (lf 127005338443943)) (lf 869299194036617376) (lf 59930162520133)) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 114912455614601) (lf 1925227)) (node (node (lf 7969822190145161576584) (lf 138548935098396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170899) (lf 1695887) (lf 1085498367919390896))) (node (node (node (lf 11074084997) (lf 1139544861982818492) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893777) (lf 117660629778496) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472861) (lf 68725987057693)) (node (node (lf 25840603766799) (lf 3309875) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716168335525) (lf 16107044971) (lf 101716168335525) (lf 101716168335525)) (lf 55530236715013) (lf 9003074085041038983332)) (node (node (lf 99516071190661) (lf 92368640737296) (lf 99516071190661) (lf 99516071190661)) (lf 4058562945784431820814) (lf 876621) (lf 110016824881924623630434348)) (node (node (lf 1286173) (lf 131951999451166) (lf 1286173) (lf 1286173)) (lf 9002857885867424759972) (lf 132506252353743) (lf 2056437))) (node (node (node (lf 10134560903) (lf 3227907) (lf 10134560903) (lf 10134560903)) (node (lf 55528894308389) (lf 15301640259) (lf 55528894308389) (lf 55528894308389)) (lf 11732417495893935570990) (lf 15101288663)) (node (node (lf 2951623176328392572936) (lf 3293509) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 8560118009301034123400) (lf 47833655336967) (lf 62129454243941)) (node (node (lf 47830836371463) (lf 98966247473176) (lf 47830836371463) (lf 47830836371463)) (lf 35737416622097) (lf 1679437) (lf 13503521126143666995278)) (node (node (lf 8117414157133615890572) (lf 16107044899) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 101716973658265) (lf 6107619411) (lf 958549))) (node (node (node (lf 40134925950981) (lf 3227925) (lf 40134925950981) (lf 40134925950981)) (node (lf 1026919682631073957) (lf 15772221512) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4362575921) (lf 1843297)) (node (node (lf 5570224147) (lf 3178845) (lf 5570224147) (lf 5570224147)) (lf 128655344124076) (lf 127008023044231) (lf 7047028777)) (node (node (lf 13745439023113) (lf 10469269532) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607917) (lf 14832738445) (lf 7584211053)) (node (node (lf 35736342749213) (lf 138549740404776) (lf 35736342749213) (lf 35736342749213)) (lf 12685107379) (lf 531472590289027094) (lf 7986798679)))) (node (node (node (node (lf 106662426886276) (lf 68727731888189) (lf 106662426886276) (lf 106662426886276)) (node (lf 87046201075363972785569808) (lf 14362001462) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 95509714830349899516968988) (lf 1810651)) (node (node (lf 1155085) (lf 3326247) (lf 1155085) (lf 1155085)) (node (lf 126455515512999) (lf 15033262176) (lf 126455515512999) (lf 126455515512999)) (lf 581699) (lf 59930162274341)) (node (node (lf 29139004465157) (lf 3162491) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488437388) (lf 119311039013061) (lf 1007723)) (node (node (lf 32437673631771) (lf 10603642910) (lf 32437673631771) (lf 32437673631771)) (lf 33538661834773) (lf 62127843434569) (lf 958547))) (node (node (node (lf 11074183301) (lf 137455464202430) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454617) (lf 12885778496) (lf 123708011454617) (lf 123708011454617)) (lf 139100905906333) (lf 105181121531399715726917660)) (node (node (lf 87420906365063) (lf 3277117) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716168335497) (lf 138554572243056) (lf 101716168335497) (lf 101716168335497)) (lf 97926681079912863791333380) (lf 56631493189671)) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 745539) (lf 132507057823917)) (node (node (lf 51129505521685) (lf 442403) (lf 51129505521685) (lf 51129505521685)) (lf 9002857885867424645268) (lf 132505178579089) (lf 2056439))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 88253503491431971867082756) (lf 1925187) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575611) (lf 1843415)) (node (node (lf 2951695242168969035784) (lf 3227975) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 876589) (lf 98530627489893313900199942) (lf 7584161895)) (node (node (lf 84023517438318590189256710) (lf 13087473688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416572945) (lf 6241755205) (lf 16175194343)) (node (node (lf 17044242358287) (lf 105564391079976) (lf 17044242358287) (lf 17044242358287)) (lf 105565532782744) (lf 14698569875) (lf 8389566517))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 15033172052) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 15101305049)) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (lf 7315267629) (lf 1646665) (lf 132506789404873)) (node (node (lf 13745371906056) (lf 105563585773596) (lf 13745371906056) (lf 13745371906056)) (lf 132504104607889) (lf 5436465223) (lf 62129722499121)) (node (node (lf 53328528793625) (lf 13087703092) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 119311441649815) (lf 2023639)))) (node (node (node (node (lf 4630585349) (lf 4612235521360850026556) (lf 4630585349) (lf 4630585349)) (node (lf 88521357598865) (lf 876598) (lf 88521357598865) (lf 88521357598865)) (lf 103916399665309) (lf 53332555817045)) (node (node (lf 86321394720901) (lf 3260715) (lf 86321394720901) (lf 86321394720901)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 1630403) (lf 4280131071041755185188)) (node (node (lf 83417800140907063963435012) (lf 3309947) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719375) (lf 7969930299079227113608) (lf 2056427)) (node (node (lf 10404369013426366930962) (lf 109961766567966) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 522450545680990244) (lf 53331750395921) (lf 1007715))) (node (node (node (lf 1105927) (lf 8389533793) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 13422362691) (lf 303139) (lf 303139)) (lf 1564735) (lf 139103053766813)) (node (node (lf 927828394321764486) (lf 3244351) (lf 927828394321764486) (lf 927828394321764486)) (lf 128105521160357) (lf 125907840311429) (lf 4353900032388126785574)) (node (node (lf 47830836387863) (lf 123154966773776) (lf 47830836387863) (lf 47830836387863)) (lf 12819226767) (lf 1679555) (lf 139104127590605)) (node (node (lf 3394471143134332141580) (lf 13422362659) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 279253416822489110) (lf 132506252353681) (lf 2056403))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 16107724912) (lf 125905692598437) (lf 125905692598437)) (lf 12819325087) (lf 1794263)) (node (node (lf 7674638256168252850316) (lf 3244363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 876603) (lf 127007486189767) (lf 62129454227529)) (node (node (lf 118208171548823) (lf 123155503644696) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 14027432133) (lf 16175194287)) (node (node (lf 279240771163602966) (lf 11274977320) (lf 279240771163602966) (lf 279240771163602966)) (lf 8254890043) (lf 522468140014780436) (lf 16980549861))) (node (node (node (lf 110510650499207) (lf 3277083) (lf 110510650499207) (lf 110510650499207)) (node (lf 56628540153895) (lf 1925204) (lf 56628540153895) (lf 56628540153895)) (lf 106115557171377) (lf 123709890896033)) (node (node (lf 1220629) (lf 3342691) (lf 1220629) (lf 1220629)) (lf 4094009357) (lf 44535120453641) (lf 132506789388457)) (node (node (lf 88520954912905) (lf 10469670940) (lf 88520954912905) (lf 88520954912905)) (lf 1466419) (lf 495439944778039310) (lf 132507192107185)) (node (node (lf 35736342732825) (lf 123157382692916) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 123709622509721) (lf 8389615675))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16980598971) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528744465) (lf 131953475846196) (lf 53328528744465) (lf 53328528744465)) (lf 35738221912093) (lf 119311374549144)) (node (node (lf 92919001325701) (lf 3227941) (lf 92919001325701) (lf 92919001325701)) (node (lf 88859811084653856798556166) (lf 126458199326806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194305118384) (lf 15504023779)) (node (node (lf 46732801122323) (lf 3342701) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 114912455614661) (lf 1049465172316979368)) (node (node (lf 7969714099905612644488) (lf 10469859356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 16040714439) (lf 1085498367919587536))) (node (node (node (lf 2508919334607006007301) (lf 1139548161054572732) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 123708011454623) (lf 13087801408) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 68725987057749)) (node (node (lf 918828891648401540) (lf 3244337) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 468400752277372936) (lf 15772467302) (lf 468400752277372936) (lf 468400752277372936)) (lf 55530505183301) (lf 8707908163813707907236)) (node (node (lf 99516339626131) (lf 85771570872336) (lf 99516339626131) (lf 99516339626131)) (lf 4228243471) (lf 647245) (lf 68727060930605)) (node (node (lf 981871590655615122) (lf 126454441230366) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973625493) (lf 101553901350691461298487312) (lf 679987))) (node (node (node (lf 4764917767) (lf 3162371) (lf 4764917767) (lf 4764917767)) (node (lf 29140078370853) (lf 14362894422) (lf 29140078370853) (lf 29140078370853)) (lf 35738356146207) (lf 1135030266232520908)) (node (node (lf 44531361898505) (lf 3195205) (lf 44531361898505) (lf 44531361898505)) (lf 8560118009301034123428) (lf 47834058006599) (lf 9076870068535266164902)) (node (node (lf 47830836371475) (lf 86871619387416) (lf 47830836371475) (lf 47830836371475)) (lf 35737416622121) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 8117288054694580748428) (lf 15435874339) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4353710854812276670486) (lf 5839167571) (lf 2007157))) (node (node (node (lf 13745036271621) (lf 3244303) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (lf 4362592317) (lf 1761439)) (node (node (lf 5570207763) (lf 3211601) (lf 5570207763) (lf 5570207763)) (lf 1532079) (lf 127008023109831) (lf 7584161865)) (node (node (lf 963857191810515078) (lf 131951596797976) (lf 963857191810515078) (lf 963857191810515078)) (lf 106114751766697) (lf 15906480325) (lf 16040714415)) (node (node (lf 1318945) (lf 11275165736) (lf 1318945) (lf 1318945)) (lf 8254873627) (lf 64877025181766) (lf 974951)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820312) (lf 1597494) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 68723570745373) (lf 6241869851)) (node (node (lf 110511187435657) (lf 3211559) (lf 110511187435657) (lf 110511187435657)) (node (lf 127004935774343) (lf 138552827412566) (lf 127004935774343) (lf 127004935774343)) (lf 869298094524989600) (lf 59930162520101)) (node (node (lf 29138736029701) (lf 3285391) (lf 29138736029701) (lf 29138736029701)) (lf 12684992653) (lf 128107668906183) (lf 893035)) (node (node (lf 7969822190145161560200) (lf 10603487262) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 16040714383) (lf 1085498367650955440))) (node (node (node (lf 13221568645) (lf 2023663) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454621) (lf 123158187999296) (lf 123708011454621) (lf 123708011454621)) (lf 103915996946589) (lf 68725718556749)) (node (node (lf 9961448981879765196806) (lf 3178813) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 92919941079177) (lf 16108052592) (lf 92919941079177) (lf 92919941079177)) (lf 55531042086981) (lf 1892455)) (node (node (lf 99516339626117) (lf 98965710602256) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 647235) (lf 110016824868412175078228012)) (node (node (lf 33537051025429) (lf 138549069316126) (lf 33537051025429) (lf 33537051025429)) (lf 9002857885867424759956) (lf 123709085556937) (lf 2007267))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 55528088969221) (lf 15302418532) (lf 55528088969221) (lf 55528088969221)) (lf 11732417495893935505438) (lf 1843419)) (node (node (lf 2951695233922430500872) (lf 3342661) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8560118009301034107016) (lf 56629748359175) (lf 7047274597)) (node (node (lf 47832447049751) (lf 10200989720) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 5436448837) (lf 13503521126143666995246)) (node (node (lf 1302559) (lf 16912449571) (lf 1302559) (lf 1302559)) (lf 106115288604825) (lf 5839151123) (lf 958517))) (node (node (node (lf 22541666230281) (lf 3277077) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026915284316102788) (lf 131954818023496) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4362575905) (lf 53332555735073)) (node (node (lf 3025491222364862709779) (lf 3195229) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1417261) (lf 7896134315035445444742) (lf 132506789404901)) (node (node (lf 18143619768329) (lf 92369446043676) (lf 18143619768329) (lf 18143619768329)) (lf 106114751733905) (lf 15906480269) (lf 7584211025)) (node (node (lf 53328528793629) (lf 12080037940) (lf 53328528793629) (lf 53328528793629)) (lf 12685107355) (lf 64877025083414) (lf 7986798647)))) (node (node (node (node (lf 1089541) (lf 8389501021) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 15033172022) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187765) (lf 1794259)) (node (node (lf 24740957921293) (lf 3162411) (lf 24740957921293) (lf 24740957921293)) (node (lf 126455515504774) (lf 15772418144) (lf 126455515504774) (lf 126455515504774)) (lf 680003) (lf 4280131071041755430980)) (node (node (lf 46731190509573) (lf 3187075) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 114912455598217) (lf 1941739)) (node (node (lf 50029859676187) (lf 105563719991326) (lf 50029859676187) (lf 50029859676187)) (lf 29140480991253) (lf 53331750412305) (lf 958515))) (node (node (node (lf 13221666949) (lf 1024113) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454609) (lf 15772155968) (lf 123708011454609) (lf 123708011454609)) (lf 7084401006900703232156) (lf 105181121517887267174711324)) (node (node (lf 96216999387271) (lf 3309885) (lf 96216999387271) (lf 96216999387271)) (lf 97318121808009) (lf 125907840344261) (lf 61029808136231)) (node (node (lf 30238247673875) (lf 109960827043856) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 876635) (lf 139104396091597)) (node (node (lf 51131384602653) (lf 12885426211) (lf 51131384602653) (lf 51131384602653)) (lf 34638307680279) (lf 132506252353737) (lf 2023651))) (node (node (node (lf 11208417415) (lf 3326211) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 1597547) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691307167) (lf 1843407)) (node (node (lf 114910844559497) (lf 3342663) (lf 114910844559497) (lf 114910844559497)) (lf 385059) (lf 98531217785703672605851654) (lf 7047274569)) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 7315497029) (lf 132507192058063)) (node (node (lf 34636696870935) (lf 11274838056) (lf 34636696870935) (lf 34636696870935)) (lf 1531963) (lf 51132995624981) (lf 7852564565))) (node (node (node (lf 79791760533807327459983364) (lf 3293463) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 15301640276) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421857) (lf 15101304993)) (node (node (lf 10403111059) (lf 3162467) (lf 10403111059) (lf 10403111059)) (lf 4094009381) (lf 44535120453701) (lf 132506789404841)) (node (node (lf 17593863946248) (lf 10469531676) (lf 17593863946248) (lf 17593863946248)) (lf 7084346957107568115856) (lf 7449747535) (lf 4169459615997977296944)) (node (node (lf 35736342749201) (lf 109963242962996) (lf 35736342749201) (lf 35736342749201)) (lf 35738222026805) (lf 14430134471) (lf 16577781975)))) (node (node (node (node (lf 4630618117) (lf 139104664527069) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910169) (lf 1925174) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 68725987057755)) (node (node (lf 112709673787525) (lf 3309867) (lf 112709673787525) (lf 112709673787525)) (node (lf 26940786663433) (lf 15301697636) (lf 26940786663433) (lf 26940786663433)) (lf 1728707) (lf 130307497681093)) (node (node (lf 83418980732527781374738436) (lf 3342715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 10404369013426501148690) (lf 10603888670) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 522450545680990228) (lf 62128917192777) (lf 1007699))) (node (node (node (lf 1543577607) (lf 925793) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (lf 35738356244535) (lf 139103322218701)) (node (node (lf 927837190414786694) (lf 3277119) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716705222793) (lf 918844288368394372) (lf 4353927054535982366758)) (node (node (lf 30238247673863) (lf 15771762704) (lf 30238247673863) (lf 30238247673863)) (lf 16040583343) (lf 1794253) (lf 139104127590573)) (node (node (lf 3394471143134332092428) (lf 688163) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 531458844581576742) (lf 8265082710607389065360) (lf 2056371))) (node (node (node (lf 1122313) (lf 3326217) (lf 1122313) (lf 1122313)) (node (lf 99517145063557) (lf 16912449603) (lf 99517145063557) (lf 99517145063557)) (lf 12819226783) (lf 14698602655)) (node (node (lf 7674638256168252850312) (lf 3260747) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 10994736881380318609442) (lf 113812943986823) (lf 62129454227497)) (node (node (lf 118207768879239) (lf 125354526933016) (lf 118207768879239) (lf 118207768879239)) (lf 132503030849705) (lf 14832771277) (lf 132507191861423)) (node (node (lf 279240771163602958) (lf 117659019165736) (lf 279240771163602958) (lf 279240771163602958)) (lf 4228341811) (lf 522464291522641940) (lf 16980549813))) (node (node (node (lf 92919001325703) (lf 3326235) (lf 92919001325703) (lf 92919001325703)) (node (lf 56627600613383) (lf 16107044948) (lf 56627600613383) (lf 56627600613383)) (lf 106115557171361) (lf 1013430876934635680)) (node (node (lf 29138736029715) (lf 3178861) (lf 29138736029715) (lf 29138736029715)) (lf 7315365933) (lf 468418346611163204) (lf 128108474212521)) (node (node (lf 119307817394325) (lf 117658213859356) (lf 119307817394325) (lf 119307817394325)) (lf 3691421747) (lf 14027448519) (lf 132507192074449)) (node (node (lf 53328528777241) (lf 125356405981236) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 119311441666201) (lf 8255135803))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179a400c7151001 0x13442f34ab78996 0x286c36a8a209573 0xeac3d983b49577) (w 0x2af62e385ea8757 0x2afe22a845905d9 0x17a62f787990bd1 0x17be41687ad1051)) (q (w 0xdfc3ed8113073d 0x10941e583ae9053 0x1af43d283c2905b 0x2b0e26585e89583) (w 0x1ab2562c11302e5 0x1b0a353c6a70f5e 0x5ca356c7b90f82 0xfbc0d54ac78286))) (q (q (w 0x17aa564c1c7039a 0xf02565c79b0f4e 0x2b3e0a78acd86fe 0x1772568c8031045) (w 0x53c2f64ad38b8e 0x2b5e2e387f115ab 0x27fa56cc10b073d 0x2b6e5038a090e62)) (q (w 0x29fc540873114ed 0x2b7e3da882295bb 0x2a6c51d8227135d 0x2b8e110818c95c3) (w 0x2b961e683cb13a9 0x114e229845705d9 0x1ae222bc21f0319 0x200c4134ae78d06)))) (q (q (q (w 0x2bae2e385e695d3 0x268a576c91911b5 0x792577c235043e 0x109c5744af188b6) (w 0x2bd63ef8ae895e7 0x18045314af7884e 0x17fc5414af994ea 0x18045324afb94ce)) (q (w 0x17257dcafb0bfa 0x1e8c34d4afd89c6 0x28a437f8a3095ff 0x1cc43514b0193aa) (w 0x282c1e789d29607 0x67a583c94f160b 0x67a308c61107ce 0x13842fd4b0985b2))) (q (q (w 0x2bc610f8af09617 0x25422f1c7cd0bc5 0x2c36572894b0792 0x2c3e5148601145d) (w 0x2c464ce86011345 0xbb2589c8031049 0x2c5612d82611542 0x178258bc6cf1521)) (q (w 0x8a44b545e18f9a 0x21c643881529633 0xeba58dc21703c9 0xd9c1764b1d8f72) (w 0x25d41e7896e963f 0x2c8e53e8abe9643 0xc9e1938323077d 0x19fa592c371091d))))) (q (q (q (q (w 0x18044c04b278b6e 0xdfc1d04b2992f6 0xe8c3cb839a9657 0xe8e39885ee8737) (w 0x20923cbc85510ed 0xefa42ac7b30f7e 0xf3c4e8487784ea 0x27e2596cae513e2)) (q (w 0x23d44704b2f8fbe 0x2cc616f8539113e 0x10ac38c875d05d9 0x2cce41287890836) (w 0x5259ac371090d 0x1d743c44b3789c6 0x209a59dc7311673 0x123259ec7df084e))) (q (q (w 0x228259fc21f08b6 0x17ea450c2df10b2 0x2afc2434b418f62 0x1a6a5a1c42704b6) (w 0x1f7c4134b458f4a 0x201c1764b478866 0x21ce48988729693 0x274a5a5c7cf1655)) (q (w 0x148a5a6c9ef079a 0xbb25a7c5210aba 0x1ec44134b518606 0x1cdc2f74b538bf6) (w 0x171c2ef4b558c8a 0x259c36d895e96af 0x2d6e4018b4696b3 0x27c25aec7db0bbd)))) (q (q (q (w 0x2cda5afc9fd046a 0x8d45164b37893a 0xdc41674b619506 0x8ac1148a2e96c7) (w 0x8ac10b89a296cb 0x2da638f85ee96cf 0x1e1a5b5c7cd16ad 0x3cc0f24b6d8e62)) (q (w 0x79610f818481e7 0xb7a5b7c7a70bbd 0xa3c166489f913e 0x190c5a34b718df2) (w 0x2dd62b3878696e7 0x161430a85650a95 0x1ecc4114b778cfe 0xd9c12d82ce96f3))) (q (q (w 0x1ce41b4879096f7 0x8a4095818e96fb 0x266e4cd801496ff 0x1c04167830d0f11) (w 0x1c041b882cc9703 0x8a4216848e9707 0x2e1e0478186970b 0x1f125c4c129031d)) (q (w 0x1e9c1cf480d901a 0x14e4576890a9717 0x2e36489884c95db 0x1d125c7c0071136) (w 0x2e4635186a9061a 0x1d14183830d059d 0x107c21882ec9727 0x1c5c688dc972b)))))) (q (q (q (q (q (w 0xdfc1ce4b8d8a72 0x2e6648988dc972f 0x1a925cdc73d0d45 0xdfc1df4b9d8e7a) (w 0x108421a82ec973f 0x215e42c8856886b 0x1a5a42cc38d01f5 0x1a8a5d0c5db0f46)) (q (w 0xa8a5d1c5db0946 0x2e9e36f8ba5849a 0x18a45d4c1190bb9 0x1b9434d4bab8fb6) (w 0x12a45144bad849a 0x1fc42f34baf9462 0x2ece1fa848a9763 0x1e1a5d8c5c71761))) (q (q (w 0x2b3a5dac78f060e 0x2ed43a34acf8fe2 0x202c1764bb58f0e 0x2ee60a185e8976f) (w 0x123c246842908a5 0x12a42ed4bbb8432 0x2efe0868970977b 0x2136427884d000d)) (q (w 0x213e19b832f090d 0x2f064c184a912f5 0x2f0e1d087a70bb9 0x1e243c785610e8d) (w 0x2f1637285008e8f 0x2f122e8c5d11019 0x12a44ff480d80ea 0x12a45084bc593ee)))) (q (q (q (w 0xa341764bc79432 0x2cae0898b2a9793 0xb7a5e5c36f01c1 0x128c3544b8f971e) (w 0x167c27f4bcd848a 0x226e44d82de979f 0x14e25e8c7a5077d 0x105c17648dd91ba)) (q (w 0x10bc20e82ec97a7 0x10be1ab8ba6883b 0xe825eac309075d 0x2efa5ebc7db0226) (w 0xdf41d94bbf8226 0x2f6e216896a97b3 0x25d25eec73f0d49 0x2e325efc20903fe))) (q (q (w 0x211c0034be18c3a 0x18a42ee48479092 0x17b25f1c98d1093 0x2f9e3f88be58286) (w 0x2f5a5dbc71d176d 0x176a5f4c23d0482 0x4fc0bb4beb8946 0x2fbe07e817297db)) (q (w 0x2fc63f884450789 0xef25f9c8031069 0x26521dec3c50f36 0xdfc1e143c5827a) (w 0x2fd63d383c28f37 0x21e25fbc10f02f1 0x4d40c24879922e 0x2fee3f885ec97f3))))) (q (q (q (q (w 0xe7a5fec5c71755 0x1f542068bff8232 0x167e2cf85029803 0x1772601c445173d) (w 0x24c0c74c0581fa 0xf1e3f883c6980f 0x1a625e9c42317a5 0x302e1d08c098f4a)) (q (w 0x30363c785610f11 0x1bae03a86eb054d 0x1234244836117a5 0x122439f8abe981f) (w 0x30464018427104a 0x1224247836b157d 0x1efc18183ac9827 0x177260ac307104a))) (q (q (w 0x65c5984c178c66 0x1d8c1764c19832a 0xcd4182837a9837 0x177a60ec48d0912) (w 0x307e3eb84a915fe 0x308624783030755 0x308e03a806f126d 0x30962138ab317a5)) (q (w 0x309e20c842905d9 0x231a614c7d70bbd 0x9bc1d648c79232 0x123a615c2e30716) (w 0x1e8c35e4c2d845e 0x30c6027818c985f 0x19fa619c3630919 0x207261ac63f0b5e)))) (q (q (q (w 0x1cae20787d10e56 0x1b225c4c0891711 0xac0c44c37898a 0x4ac1d54c39831a) (w 0x168e2d185049877 0x2f4c229832f0919 0xdac2294c3d8846 0xd0a1b5c489091e)) (q (w 0x30f422983610172 0xd861b5842317a6 0x3f441387bf075d 0x30f62ed85df0c36) (w 0xeaa61fcc2f0bd9 0x722620c02b005a 0x1b645354c438346 0x1f345404c458dda))) (q (q (w 0x15c1494c478f92 0x18cc5694c49866e 0x1cc44124c4b8f9a 0x313e4128ab2989b) (w 0xeaa628c4cb0bd9 0xcc45a84c5381fa 0xebc1da838b16a3 0x1fa455e43b5891e)) (q (w 0x315e2118abe98ab 0x20d262cc02f0d51 0x316e3f986c90f76 0x31763d787c10759) (w 0xec262fc7f30d89 0x20d2630c7af0f82 0x158433f4c63866a 0x1bec2db878e98cb))))))) (q (q (q (q (q (q (w 0x215e42b800698cf 0x1222634c0730a09 0x2a8a635c3f5087a 0x26b2636c6e90dc6) (w 0x37a637ca21029e 0x9a41d84c71816a 0x1a0c35d4c738fc2 0x2f565ea83b098eb)) (q (w 0x31de005800902cd 0x31e61ab83551281 0x1af263dc4cb1465 0x1fb42658c7d8d06) (w 0x32065db883498ff 0x320e49c835914fd 0x32162db86f50a45 0x89c643c4530919))) (q (q (w 0x3c00481309913 0x10ac20d82ec9917 0x1f6c08c8c16991b 0xb84173843a991f) (w 0x324634386c08877 0x2322642c4e51909 0x2e6625a85391732 0x324e41d88411569)) (q (w 0x325637686e914dd 0x325e4d7814f1445 0x3266211836d091d 0x326e41187bb0d55) (w 0xed43df87171049 0xed62138489075e 0x32764d3814f1435 0x327e53884a91549)))) (q (q (q (w 0xc6018830b04dd 0x1da2185c49d09e5 0x127427844f38e32 0x1a26250868889e3) (w 0x130a277c49d09dd 0x126c25f44c38936 0x130624d84c0897f 0x1d123a1c7170e85)) (q (w 0x4ac41647458e2e 0x1cbe387872e8ed3 0xa12396c70f0e59 0x8fc1444285847e) (w 0xa1e11f82868513 0x12d21c4c2410711 0x125426a44b58926 0x136624a84d889ab))) (q (q (w 0x135a26dc49509b5 0x8f412a44d7892a 0x1d46388875084ab 0x1d4a259c4930965) (w 0x1c443a647538e22 0x1d3e388874e8e9b 0x95a342c7130d09 0x8f412c4257847a)) (q (w 0x20b61e58b7e84b3 0x2dea5b8c08316e1 0x1f6c5954b7b8792 0x2dfe3ee8b9c9657) (w 0x31fa5cec7dd17b9 0x1fb455b4bdd8da2 0x2ae63f68ab8956f 0x2fc25d6c7d91759))))) (q (q (q (q (w 0x1f7464d4bf1829e 0x326e3e98c1698ff 0x2e0260ac4311829 0x126c5bb4b8186d2) (w 0x2e4e38b8b9296ef 0xdaa650c1431415 0x88c1b0436b8446 0x30463ee8c1086c3)) (q (w 0x314261ec7df1879 0x214c0034c518fda 0x212e425800690a7 0xb7a003c851000d) (w 0x226416f4851912e 0xb7e44e82de912f 0xe2244cc8ab0711 0x236429c4389915a))) (q (q (w 0x22ae46d8538913b 0x14e2456c8df0a71 0x238c29c48d991c2 0x236e47c86848a73) (w 0x1a1246fc8fd0d09 0x23dc34248e191f6 0x238e48d88008d0b 0x200247bc91f1001)) (q (w 0x245440048f9923a 0x22ee48b88ba9003 0x2342446c9171119 0x245c48448d1922e) (w 0x214648b885091f7 0x1a1244ec9171139 0x245c4004685922e 0x22c648c88b09003)))) (q (q (q (w 0x2402477c91911dd 0x246442548fd9232 0x225e48c88969097 0x21b2455c9191155) (w 0x244c443486d9226 0x22464898890910f 0x2352464c9131191 0x244c46d48d59226)) (q (w 0x232e48788ca91b7 0xb7a003c90f000d 0x243c45642df921e 0x233647a88cc915b) (w 0x214a474c8f511d1 0x23d446c485391ea 0x230646188c091b3 0x222a434c8c310d1))) (q (q (w 0x230c43f488b9186 0x2256461889490ff 0x22e242fc8c310bd 0x230c45448b99186) (w 0x230e52c80149153 0x522a1c5430029 0x126c00a449f893e 0x23d64dd80148937)) (q (w 0x52480ca570029 0x127400a44918922 0x12862508014893b 0x5229ec53d0029) (w 0x276400a45478a8e 0x243e52780149213 0x52489ca3f0029 0x289c00a49159486)))))) (q (q (q (q (q (w 0x24665308014922f 0x5248dca5d0029 0x283c00a491d948e 0x26ee5298014923f) (w 0x524aac9550029 0x27d400a49d99496 0x24d649a801493eb 0x152a00ac9790029)) (q (w 0x342a540138026 0x46008854a801b 0x23822a5c24311bd 0x90c34248df8486) (w 0x236e12188da8d0b 0x2d0a470c7df1829 0x93460549798792 0x289e2228ace941f))) (q (q (w 0xe7251fc24d0d39 0x3212521c24d168a 0x1b8c5344a478102 0xe045c74a4b8dda) (w 0xb41374a4f8706 0x290a529c3b117aa 0x12ec2924a438fb2 0xf0252bc6fb0b6e)) (q (w 0x10da52cc445029e 0x208c3c8880706d2 0x1bf43ee87310bde 0xe2c39a843894bb) (w 0x31841d583b10d4a 0x298637e82610fc2 0x2d0e32786570021 0xec25a2c37f073d)))) (q (q (q (w 0x148a5eac261071a 0x29da605c5b70e02 0x280260ac7cd0f96 0x1e22642c9f70996) (w 0x329637b8ca38eaa 0x17a42e784cd1099 0xdfc52c4ca78bd6 0x27fa654ca071442)) (q (w 0x2882655ca070db6 0x2672656ca190db6 0x29a2657c9a50dc2 0x2842658c6db0dce) (w 0x298a659ca190dc2 0x2ad265aca770dc2 0x29fa65bcaa50db6 0x2aa265cca770db6))) (q (q (w 0x27fa65dc6cf0db6 0x27fa65ec7cb0f9e 0x29c265fc9f70dc2 0x2eda660caa50dc2) (w 0x20d43618735051a 0x1a1c3f98755194a 0x1f641ce4cc38dfa 0x11642464cc5849a)) (q (w 0x332601a83ac998f 0xbb4615cc2b0716 0x123c24488e10662 0xc40e64ccb876a) (w 0x2e32667c3ab199b 0xf02668c5cb0b92 0x4340bc4c099812 0xeac122869a99a7))))) (q (q (q (q (w 0x178c2ed80fd0f46 0xc343a14cd58fae 0x209c1d68cd78ad6 0x33663da87b9104a) (w 0x2d2266dcb6f073d 0x2d262f78827060e 0x337613c827f171d 0x332e21387df1995)) (q (w 0xebc01a830d04dd 0x17bc41387bf075a 0xe2c61583ae806b 0xaa402f80e09857) (w 0x337e14c82450062 0x662670c1371099 0x1ef42fd40e981d2 0x426084817899c7))) (q (q (w 0x130a672c27d18e9 0xeec1534ce78aca 0xe145c74ce982ee 0x8fc11e82a299d7) (w 0x174c0b080fa99db 0x58609381a1071a 0x25ca677c61d0a71 0x1b22678c931045a)) (q (w 0x4fc42b4cf389c2 0x5e40bb81110202 0x4dc080817299eb 0x1a4030885699ef) (w 0xf0267accf719ea 0x33ee09b8cf9870e 0x176a67ec0fd0bbd 0xa241514cff8c3a)))) (q (q (q (w 0x340e38f8b129a03 0x1a5a682c61b16d1 0x124c24c8a4d1a06 0x342622d89949a0f) (w 0x1ea2685c13b02e5 0x201c4134d0d8d1a 0x21be003886e9a1f 0x12ca688c13b02ed)) (q (w 0x1f2c34b8699049e 0x345613e86bc9a27 0x245a68bc56b104d 0x346600680110026) (w 0xf0c68dc16f0549 0x347611f8241047a 0x1d468fc4a90a09 0x348e13d83c29a43))) (q (q (w 0x21604e808501c1 0x1772692c07d18e1 0x116c2454d278c36 0x34ae0ff89729a53) (w 0x1a408884b1004d 0x1a644e24027849e 0x3382696c23d0486 0x34be1e18ce1827e)) (q (w 0xedc1c3812102e9 0x21b4152824f1a5e 0x34be03a817690db 0x34c611682191251) (w 0x1a5a699c13b0781 0x4044264d358e42 0x2d448c4d378222 0x113c16f88be9a73)))))))) (q (q (q (q (q (q (q (w 0x1f9c57348bf87b2 0x34ee26284e11556 0x176a69ec43d0915 0x340a69fc4970926) (w 0x349448c4d038fbe 0x34960b085bb010a 0xa926a0c3d50755 0x350e0308177008a)) (q (w 0x26344d78d251285 0x79c0ff81f5040e 0x351610c8d289a4b 0xd6c39688fd1149) (w 0x352617a85531a8f 0x352e44e88ff0e59 0x353638782f50aa6 0x12cc18c80690549))) (q (q (w 0x241445488cd06b6 0x1a542ab872d120e 0x1c3c6a54d4f85ea 0x1ce4229848a9a97) (w 0x354e1048a2a9aa3 0x228a6aac2f51a95 0x1a726abc35b10a2 0x22744724d598046)) (q (w 0x22ac24c8d1291cb 0x356e2d288e7118e 0x1a743d2829b077d 0xbd43964d5d8d2e) (w 0x12cc42b88ce9abf 0x340a6b0c4930046 0x1c4c6894d03884e 0x231c47e8d5f1ab6)))) (q (q (q (w 0xf0a6adc5a511ce 0x5e26b1c177053e 0x1a434e8d658046 0x4dc09f884b049e) (w 0x34b468987a51ac6 0x14d446388fd1abe 0x1f2c2d28d5b11ce 0x124c40645358fd6)) (q (w 0x9145ec48c7892a 0x1a626adc7a911fb 0xcec5ca4d678e26 0x34a44ca4d698e32) (w 0xc641de4d6b884a 0x35ac5154d6d8636 0x7d410481e71a56 0x35c618d83be9adf))) (q (q (w 0x35ce11f823d0549 0x35d639484af1741 0x1e326bbc2231a51 0x21bc0904d798eaa) (w 0x267c6a2897c8243 0x35ee333899690df 0x8240f38d2b1ad6 0x11c35e4d2b83ea)) (q (w 0xc7c18c8c749afb 0x212c09f8d629aff 0xd6c6ab88a5070a 0x1f7c21383b29b03) (w 0x1a408881789b07 0x361e34186989b0b 0x12bc6684d898f96 0x362e69f85dd0bc6))))) (q (q (q (q (w 0x344a6c6cc250755 0x241c26d8d5f0a06 0x93c42b88cf11ae 0x1d46a74d138542) (w 0x344c34c869b054a 0xef41df813f0f4a 0x1fac18d831919f6 0x1a46b24d138f96)) (q (w 0x5dc07288569a9f 0x3596150824f02f2 0x363e21384251319 0x1a5a6bec0451af9) (w 0x124c24c8a5f1a06 0x364e33389949b23 0x2fd26cacd8f10dd 0x2fd60ba85dd053e))) (q (q (w 0xbd4178844f1811 0x22f4453835b05a6 0x34dc5fa4c099ada 0x7fc6ca8a2a9a6f) (w 0x113c45d88a29b2b 0xf0c178838506b6 0x5c413d83bd054a 0x35b46048bf51a6e)) (q (w 0x35c41ad41719a7e 0x357c34c82f10536 0x12bc42688a71206 0x178c3d387a30962) (w 0x5ac09f81370bba 0x34746ca8d3f02e2 0x1a620b8c345040e 0x35b415087a51a92)))) (q (q (q (w 0x1a62451c1771ac6 0xa843d1854f1abe 0x2fd60bc85dd0bc6 0x269c55f875517e5) (w 0x26bc68ec9ad1356 0xbc46c487f50cce 0x35ec6a4835b05de 0x365e33389ae9a6f)) (q (w 0xdf412283b30fbe 0xc6c18c83bf054a 0x4346bd8d8f1a6e 0x22945fa80fd02da) (w 0x34fc67a884b120e 0x228c09b813f1b0a 0x12ca5fac7cb0fd6 0x154c6af4d378a9e))) (q (q (w 0x240c4678d370d3a 0x14d269bc84d10ae 0xa8469b852f0a52 0x34de3e5807500d2) (w 0xefa6ccc8391501 0x229c1ad831b17b2 0xbc414d824f109a 0x199c68e4bd9848a)) (q (w 0x1c4c6c082ef0fea 0x352434e86991a9e 0x2f64152831904fa 0x35ec6cb87df084e) (w 0x20e44518137027e 0x1fac0bc80fd1086 0x231c29a4bd98f96 0x34dc5ec852f0a52)))))) (q (q (q (q (q (w 0x228c09b813f17ea 0x210c41c87eb02e2 0x352469645298f96 0x20e4421852905ae) (w 0x1d543c745298f96 0x26b44d386f50a5f 0x1d446728667133a 0xd1469f8cf51222)) (q (w 0x1a0c34b45359ae6 0x2f661f08612918f 0x1c4c42685391136 0x93c6b2879d0f46) (w 0x340c34e8d5d0d2e 0x35846bd8d971b22 0x35cc09f81370a6a 0x165c2ce817702f2))) (q (q (w 0x1bc1a883490b42 0x5c433985910a52 0x210c3e58d930fd6 0x1d415241719072) (w 0x14d61278d588a53 0x16763ef8b950765 0x28943ef84271a0d 0x109c5894bf594be)) (q (w 0x4c48f4cf58fbe 0x15ac331800d0022 0x109c5748b130c2a 0x288c5058a1f0fbe) (w 0x228e03788a29a07 0x1fac09d81770ce6 0x20e40b881f51a06 0x5c63e5883f1086)))) (q (q (q (w 0x341e2aa855b0d39 0x212a68ec2f51a8d 0x140a69bc13f026e 0x17ba6a3c4b309b6) (w 0x1efc4134d499aa2 0x1f7c2138d4f8766 0x1a5c2138b689aa3 0x35562ad8d549ab3)) (q (w 0x1c3c6af88a1120d 0x2ac457b8a349acb 0x36462ec8d609b03 0x1fac1c2886d07d1) (w 0x1874307860d1ade 0x229c45888ab082a 0xe446ab835b114a 0x7fc30d8d81068a))) (q (q (w 0xa6c15082f1040e 0x4fc5f08d1290db 0xc6c6b68d7f19f6 0x81c30d8d8110da) (w 0xd143378d2b0fd6 0x34dc1e1486d849e 0x355c1ad8385114a 0x136469086369163)) (q (w 0x7fc43685310afa 0x235c6bf831d063e 0xc6c67d885711e6 0xa6c4588d6d027e) (w 0x360410387eb05e2 0xd143378d2b0c36 0x156c6ae4637849e 0x22c418d86370aaa))))) (q (q (q (q (w 0x1f2c178829b049e 0x1fac103861b1b02 0x12ca31bc3451a56 0x136c29a85d90a06) (w 0x9ec46488d502ea 0x12ce1e18c09053e 0x233c46b861d1a8d 0x136e426885711ba)) (q (w 0x136c00f80271b29 0x12cc0b78137027e 0x7d430d8d81068a 0x1a74683866f040e) (w 0x35546c486990f4a 0x365430e87eb0f96 0x5d2013c34503ea 0x15f20b7c3c3053e))) (q (q (w 0x235c057874f09b2 0x213442b8867121a 0x1e940b78137027e 0x1a646c484b10bb2) (w 0x341c3f58d1d0d3a 0x346c6b640af8f96 0x348401380af0632 0x19bc69586371b2a)) (q (w 0x5c41a281f5040e 0x156c34b4027907e 0x5be3ef8d4e815f 0x35ec14fcd511b2d) (w 0x5dc0bc813b01fa 0x186c12282a11a06 0x1d46c8869a8967 0x5dc0b987a5070e)))) (q (q (q (w 0x13666838d431ac6 0x4ec30d8af71b2d 0x136409d8d7b09b2 0x12cc68187eb0f96) (w 0x26da013c171004e 0x2892259c9cf15ee 0x12cc0138a5f15ee 0x1b02013c1710c36)) (q (w 0x1d5437a817189c2 0x1f9c3418d7c89b3 0x15f63f38c7c89b7 0x140a013c843004d) (w 0x1c3c6b3463780ea 0x21b6333899e8e9f 0x126a458c0e50241 0x206c34e48c98072))) (q (q (w 0x2f8603a8178921b 0x9a604c5a10a09 0x1ce413740279072 0x2fb60308bec98fb) (w 0xa92689c43315d1 0x3b42ee4d1b8042 0x4448740ed8202 0x197468ec00d0026)) (q (w 0x1ce455f8bf30b16 0x109c3fa8b130e6e 0x2a8441c8aa50fbe 0x2a8c4218a311a57) (w 0xaa2013c83f004e 0x31d269bc24f00d2 0x1bd428f4d438fce 0x250c5558d3b0b76))))))) (q (q (q (q (q (q (w 0x22c269dcab514e2 0xa9c0bb8179008a 0x1f7c5404d4799da 0x1fd43aa86c69a9f) (w 0x147c2b484c29aab 0x1bd427081cd010a 0x29e411685bb06ea 0x9f453f8a631272)) (q (w 0x3f409083870786 0x10945f6839102e6 0x24542b980109abb 0x69404e80a311ba) (w 0x73453e8a7b1272 0x58410c84250392 0x16ec1ba8c70813b 0x29fc5318939122a))) (q (q (w 0x8640b0809d025e 0x4ec09b899f109a 0x33b44be8bed1aba 0x1d4515806f00be) (w 0x1fac69b8a411a8e 0x187c316861b0722 0x2ba4538409d8c56 0x12646ac8a5e834b)) (q (w 0x2bcc540461f8926 0x2745158d4f0c57 0x186c013883f1426 0x2d6c51d409d9086) (w 0x186c6a3c97518e3 0x357631486271ab3 0x37c245833d05d9 0x16ec1ba88070e72)))) (q (q (q (w 0x24c46788b470bde 0x288451189731422 0x1d40378d8f143e 0x5bc5114cf180be) (w 0x9141544d639b1e 0x33c40bc80fd1ac6 0x9c41f8d5d0c36 0x27431486271086)) (q (w 0xbb405b89189abb 0x2de559838b071a 0x246409d80b5135d 0xecc07e812702e6) (w 0x37c07080a1016e 0x16ec1ba808519be 0x2ad44c68943045a 0x2ba4037805f1b1e))) (q (q (w 0x1d405bcd8f034a 0x6960b08d38824f 0x76c0f083e10339 0x2ac0d289af0276) (w 0x16ec1ba808501be 0x26345388943045a 0x1bc09387df156a 0x1c43e805f00ea)) (q (w 0x2fb46c28ced19ee 0x1c4c1f4889a810b 0x105439686970f3a 0x92413b83b90332) (w 0xaa4153813b0bb2 0x214674817702f2 0x213443e88b51206 0x33b46ac861f000e))))) (q (q (q (q (w 0x35745f68d8519ee 0x189c31286290c3a 0x20fc1c88843013a 0x21630d87cb004e) (w 0x29fc49c837510dd 0x81c6a9897d084a 0x21441f81ff03ea 0x2ae6668d40813b)) (q (w 0x2bf406f832f1691 0x2d40b1807d0b76 0x10cc055812f122e 0x28ec51481610fbe) (w 0x28e451b89971266 0x8240f3816917be 0x352203ec20703ea 0x29b449b899d06ea))) (q (q (w 0x3492055ca7114de 0x81c55a894306ea 0x363c0558ae9016b 0x79c0fa820703fe) (w 0x363c05580b50fbe 0x189c690807d0157 0x7d4103866f013a 0x186c04281e703fe)) (q (w 0x28aa042c83f0532 0x2640de409d9086 0x49e51b8d18816b 0x18aa097c8391a9d) (w 0x4be097809d1072 0x5862a785531741 0x35ec0b1cd0b1415 0x20e46388975021a)))) (q (q (q (w 0x28ea0ccc12f1086 0x33c20d2c8431072 0x2bcc69d40b7816e 0x15dc2ba84a30d72) (w 0x362c2f187990f46 0x2dc339810d0bba 0x118c6c084b30f96 0x1bc030805f1b0a)) (q (w 0xaa4122829e816f 0x5e407e8d030276 0x2de23180b702ee 0x38424580a1157d) (w 0x2acc6c7898d045a 0x118c09d8d028143 0x16ec1ba80a083b7 0x17c037810d1286))) (q (q (w 0x76c050c17702e6 0x1f7c5388ab51b2e 0x9c41f8839016e 0x2de0cc812f010a) (w 0x176c387804519a1 0x2e840bb82a71a7e 0x1f2c28281610b26 0xaa411e81790222)) (q (w 0x4bc05b80750952 0x2a02022c085004e 0x20e46a78d8f15d2 0x2de02281ff1aa6) (w 0x1f614c883900f9 0x5842c980491719 0x348428085c90b96 0x12a403a82a70bb6)))))) (q (q (q (q (q (w 0x1d4154824f025f 0x28944db8a3500fa 0x2aa03ec2090f96 0x7d40ff81e71072) (w 0x4ba03ec07d040e 0x12a45d08d3f0e1e 0xaa411e824f0157 0x11405b807d00ea)) (q (w 0x2143e58027107e 0x1c3c3898696808b 0x2de09d83c280fb 0x3552097c2a311fa) (w 0x246c4dd849d0dea 0x3400880131226 0x2c4c33187170ad6 0x4bc13a827d0c2a))) (q (q (w 0x3f4540842702c3 0x340c3f5813b02e6 0x353c421886d013a 0x185432441999072) (w 0x209414fc56b03c3 0x365c21383b30f7e 0x3f44588245035a 0x33b469b82a917ea)) (q (w 0x340c5f6817702f2 0x353c3e583910cda 0x76c0bb43e180ea 0x66403a809d07c2) (w 0x9c41f88431072 0x1ce45894199808a 0x2c4a0edc7df0862 0x49c5ca83e18ad6)))) (q (q (q (w 0x2fcc30a86630eba 0x12ce3fa87df146e 0x10cc1e0837d075d 0x342c07e810d12ea) (w 0x282c1ea87eb0276 0x1f7c6bd84b3087a 0x5a442181a51472 0x664022883f0532)) (q (w 0x12ce2318d0287ab 0x3400880131335 0x198c33387170ad6 0x109c3ef8b130c2a) (w 0x28455a45539b2e 0x1f7c0b040a194e2 0x3f40868d8f0142 0x2ac2a9813b02e6))) (q (q (w 0x12cc3f58d8519da 0x20fc0cc83d51072 0x11404287cb004e 0x7d41048d7a804f) (w 0x20e42a94085804e 0x21401381f5008a 0x1164218a30804f 0x34ac5514085804e)) (q (w 0x2ae006890e8143 0x20fc01380a10109 0x9c3718044804f 0x19740088292808b) (w 0x30343a385ab05c2 0x35543aa8af70f1e 0x2afc41a408589c2 0x214360836d0f76))))) (q (q (q (q (w 0xa6427087f70eaa 0x303432340859542 0x2afc30a836d03b6 0x1d5436087bb106a) (w 0x1b2c3368045010a 0x13843fb8aa118da 0x292c37186d9153a 0xd3c44f4027804e)) (q (w 0x2d6c4bf4045868e 0x2163138629151e 0x28b2050c7eb19c9 0x29ca0b0c0271086) (w 0x2472042c61b010a 0x2a2c009800d0022 0x4ec45181768333 0x19cc0cc86691342))) (q (q (w 0x1b8c50a87eb0c2a 0x15ac04284630f96 0x2bdc3ef84271626 0x3f40974085951e) (w 0x285413e813b02e6 0x20d43f287f3150e 0x664334875b1342 0x2afc2b580850c2a)) (q (w 0x2bdc40181db1626 0x20e454787df084e 0x2a143718a8b151a 0x216013883f02c2) (w 0x24ec21283751a89 0x81c4bf8a2d1342 0x2140ff820903ea 0x9e41f8027151a)))) (q (q (q (w 0x176a042c1af0c25 0x1e7440e412f8b92 0xbd417882f30d32 0x2afc64041618fa2) (w 0x14021eac36d06c6 0x9f415244b3895a 0x33942bc86bc8aa7 0x9f43f786830da6)) (q (w 0x1bd43aa8c0c8c3f 0x19be3aa83d50c57 0x148a387c00f0185 0x20923ccc6f509c2) (w 0x4c489486d900e 0x1b1a437c00d0022 0x1ce4412487d8eb2 0x2322451c2ed172a))) (q (q (w 0x172467f48b18022 0x2fd6219816e91fb 0x2ae55080110155 0xd84607833f17a5) (w 0xbb219fc22306d6 0x2afa1b0c36d06c6 0x1efc1d841db83b6 0x31c61b0848686d7)) (q (w 0x3452640c375091d 0x4448d4ccd8fde 0x148266fcaaf0026 0xa4a5a7cb4f0986) (w 0x339636286c10676 0x146a344c71b0d11 0xeba674c523005e 0x1d6c5da4cc99992))))))))) (q (q (q (q (q (q (q (q (w 0x33de3ae883499e3 0x33fe3ae845f1069 0x2682681c38d0765 0x30ac6384d158276) (w 0x332463e83ac98e3 0x31f63da87b9104a 0xf0a604c0711811 0x290268cc23f0482)) (q (w 0x11141e04d259a7e 0xa041df4d2b8276 0xf0a69bc7ef0886 0x214c6708d398506) (w 0x1ae269dc89f1136 0x25f22bbc5770aea 0x952316c6270c5a 0x97c167425585f6))) (q (q (w 0x13663fa84d89a83 0x352609d84450779 0x353e25881110bc5 0x13ba69dc7ef1a75) (w 0x16602c85850bf2 0x354e003887502a5 0xc2a6aac12b075d 0x4b40c74d598b0a)) (q (w 0x108c6104d5d8112 0x1f7c1da4c21957e 0x358e33b8826876b 0xf526b3c7311045) (w 0x14026b7c7f30eaa 0x36562658d938952 0x27aa6cdc7330f21 0x2c4a6cec9e30db6)))) (q (q (q (w 0x1d7464684870efa 0x20424f4d9f97e6 0x326455f84889b43 0x36960a78c549b47) (w 0x369e4ed86d713c9 0x63a63ecc7d19b1 0x1aa2026c189009a 0x231425a4cd998c2)) (q (w 0x4d462a4da9908e 0x1f3407e8ad29b57 0x30be6178ab69b5b 0x36be39a82670d49) (w 0x2ef26d8c6e713d5 0x1a1c3524bbd8fae 0x36d63f68abc9b67 0x367a6dbc58b09e5))) (q (q (w 0x44c2ee4d9f83b6 0x36ee17d8d4a9b73 0x329c09c814110ad 0x34d26dec8dd0a72) (w 0x16dc3c84d358fa2 0x370625485e29b7f 0x1b3634186cd0d31 0xf0467d828119d5)) (q (w 0x9041df4ceb877a 0x12545f24dc3847e 0x177a5f2c7e9092e 0x124c24b87cd0226) (w 0x2c961e48b249b8b 0x123c24483f116a1 0x1bc0f88d109b8f 0xdfc3f583c09b93))))) (q (q (q (q (w 0x334e0ff8cd29b97 0x373631387d31a7d 0xeac1d7838d1191 0x373e08581729193) (w 0x4346e8c6290bc5 0x37566e68a409ba7 0x124c24a86e7179d 0x1f2c3708696979f)) (q (w 0x124c38f8731149a 0x1b3c34b4dd78932 0x376e3e68a409bb3 0x2b5624b849515a9) (w 0x1b026eecdd51491 0x1fcc3b08ddf89ba 0x378e371869a9bc3 0x37961e682610755))) (q (q (w 0x29226f3c8431449 0x37ae5128de99086 0x69c00680a51591 0x5c2052ca550922) (w 0x1bb44eb41718fee 0x125402f80870a02 0x12542f34ac98926 0x19545228ded892e)) (q (w 0x37ae50687eb1bd6 0x29146f6c7eb1bd9 0x29043e68d3e9bdf 0xaac3614df18c36) (w 0x37d632a8a449be7 0x37de009800d0921 0x37e608c8403073d 0x34fa6fdc7cd06fe)))) (q (q (q (w 0x2f526feca410c36 0x2b2451e4dff8fc2 0x69a700c0891593 0x61a701c229043e) (w 0x38062488e031c02 0x378a702c6ed0a01 0x1f3c24c8493049a 0x13843438ce49bc7)) (q (w 0x179c5224e078fee 0x382e21685ee9c13 0x297c52d89771bae 0x29246e68bcf0c52) (w 0x34945208def0bfa 0x28f42ff8e08979f 0x1fac24b8495179e 0x375e1b88b84979f))) (q (q (w 0x62a704c371167d 0x2240c74e0d8126 0x3492707c4911c06 0x2924708c9770c52) (w 0x384e52082350452 0x3dc2488e0f1591 0x1b22564c189031e 0x1fdc05284e70ec2)) (q (w 0x2912052c0f702ba 0x294434380a50bda 0x4d41e1827504fa 0x2963f58497092a) (w 0x266408c81a112ed 0x125c56a85df1c02 0x2c2a0aec7eb0926 0x10b441347618fee)))))) (q (q (q (q (q (w 0x2eac52f89770fba 0x125c32a8a491b9a 0x2940ae8a450ff2 0xdfc6f187a9149a) (w 0xf2c1e789f313ae 0x1fac24c84971592 0x37c47098a41179e 0x33f46f58a0d0c32)) (q (w 0x29624984971482 0x2920aecdc70755 0xf241d540a59bb6 0x2f94522499984c2) (w 0x254c6ea8a490caa 0x2b2652f8a0d014a 0x5ca56ac3ef0351 0x10ac4124b0b821a))) (q (q (w 0xf025f2c7dd1006 0x1cfc5f24cfd887a 0x371e4018b7297cb 0x254c2498dd31481) (w 0x37ae3218ae89bb7 0x344c4bb4e018866 0x177c692810d0c36 0x125c6e289f30fbe)) (q (w 0x254c52087cd0926 0x2bd2052cac9014a 0x25dc2198d250c36 0x2b2624987cd1ba6) (w 0x4a40e68029030d 0x34964018cfe8053 0x34ca5c3c21d170d 0x2340c24dd386fe)))) (q (q (q (w 0x1f541cf421d843a 0xf3c1664e0f86fe 0x375452f4e1580fe 0x385e1bf87a89bab) (w 0x2d4a70cc4530909 0x25dc0c3842d00a2 0x186c31480fd179e 0x200c69f85df1c26)) (q (w 0x124c24b8dcd14be 0x29043e687f502be 0x37bc50680a51bce 0x376c4bb40a5941a) (w 0x37f45a34b53814a 0x29043e68dc513e6 0x2944a9880316a6 0x1f746b340a59baa))) (q (q (w 0x28366f68a0c96a7 0x1394343828f18bd 0x319663285ee979f 0x29246b3ca0d1be9) (w 0xf2c09940a5814a 0x14726eac18d030e 0x2b426edc5af096e 0x5e2568c7dd0e62)) (q (w 0x174c07d4de780de 0x37b60ac8125071a 0x1936329864d0021 0x21b2329c0111bed) (w 0x2954329486d8e62 0x37be198878c8ca7 0x193252bc08914ad 0x193604084e31bb6))))) (q (q (q (q (w 0x1d126edc0fd030d 0x1a1c3544df58626 0x31363ee8c4c9bef 0x37f63fb84e10d8d) (w 0x294a709c4050739 0x10cc6264e1b8126 0x2b2452f4e1d9006 0x27cc6b38a491b9a)) (q (w 0x16ac3c74ac99b8a 0x2b265648a409b8b 0x296a6e6cd671bb9 0x1d7c3c44ddd907e) (w 0x388614c87069c3f 0x388e114812b0391 0x37626e6cdcd14bd 0x194a6ecc4990926))) (q (q (w 0x17fc3cc85ab0cba 0x296c51e87370126 0x275c52886db0dc2 0x124c6f18dd90d2e) (w 0x373456489530932 0x1c7c3e58a0d148a 0x200c3fa8cf68ca7 0x2894646842b157e)) (q (w 0x292452a88430bde 0x29146e68df11ace 0x37743298799941a 0x37a2329cd671492) (w 0x388c51249d79ace 0x254c052843313ae 0x27cc6e68df11592 0x1f2c5208e110ca6)))) (q (q (q (w 0x2966b38a49149a 0x20fc52d87310f31 0x2946e68d671492 0x194e13a82a6814b) (w 0x6323ccc5b70a49 0xdc0c549538102 0x4941d849d7805e 0x632506c7e104c2)) (q (w 0x386c0c54a3d8126 0x33a42b384c2949b 0x16b46784a518a36 0xd8c6464ac98a76) (w 0x33c63988c4d0f12 0x24526b3cacb0785 0x29f4008800d0026 0x10fc0728b8e9b9b))) (q (q (w 0x37761df8d370786 0x378e130838b0759 0x1e2258fc35d163d 0x17bc21a875906be) (w 0xa341af82cc9bd3 0x38462e385ec9be3 0x14942c380510615 0x1fcc3604e1b8a36)) (q (w 0x1b1e3f986c69c4b 0xe41354e278eaa 0x38ae21989749c53 0xea4167832f0595) (w 0x7ec4944e2d972a 0x89c69441fb8416 0x41c08d88568417 0x4400989549c5f))))))) (q (q (q (q (q (q (w 0x42718c965001a 0x2aa22d4c5a90b5e 0xf02719c6d70dce 0xbb271ac7f11596) (w 0x209c411831107d6 0x38e60898a7e9c6f 0x337e557800d19bd 0xe7a6e7c1e91b9d)) (q (w 0x23c3014a4f949e 0x354a71dc1850312 0xe6c1bf8383004a 0x95a6a9c5d9073e) (w 0x214c44381511a46 0x17b2691c89f1136 0x38f60a883c30092 0x23d271fc57509ad))) (q (q (w 0x9047094e41871a 0x236447c4e43847a 0x390e3ea8e429c8b 0x1fc0438bd511e9) (w 0x392626285e89c8f 0x8fc3f684cb0d79 0x12a44df4e4b8486 0x3936121823d0d36)) (q (w 0x14a2727c5ff1379 0x33b2294c23d047e 0x1c846964e5186ae 0x8f4254869a9ca7) (w 0x20e44e14e558486 0x23d272cc2351caf 0x273a72dc125025a 0x4346254e5d9076)))) (q (q (q (w 0x39863e689be9cbf 0x37a731c6551385 0x398a732c5bd0466 0x1cdc5894e679072) (w 0x39463748e509cd3 0x2712735c7f719c9 0x1b8c4de89c71c0e 0x1b2c4d886ed0db2)) (q (w 0x9843988db29c0f 0x1b8436b89c5138e 0x2712736c6cb0fbe 0x392c4e34e6f9c9a) (w 0x1b2c73786f31ce3 0xec2737c6551382 0x39847374e738f86 0x17c22b898e9cc3))) (q (q (w 0x35cc09a814f136e 0x8fc4d883c31ca2 0x19544e087f10482 0x2b8c4c74457936a) (w 0xf0c737c135029e 0x115c73089bd0126 0x1fc4120823f139a 0x1b2c4da86551382)) (q (w 0x1bdc73889bc88af 0x35ca730c6cb0e02 0x26c468c8e6f00be 0x1b2c22b8e611ce3) (w 0x26d432a89c10fe2 0x27043f88e7088af 0x622730c9b50caa 0x263c03f82211cb6))))) (q (q (q (q (w 0x26d409a814f1cde 0x26d43f88d189cdf 0x19544e08e611cde 0x18fc3a188249cc3) (w 0x2e5472d88c89cdf 0x37c452385251ce3 0x271c4e685b70126 0x1b8436786db137a)) (q (w 0x398422b87df1396 0x31740498e2c9ceb 0x39b435289bd18c2 0x9843ef89cb0e62) (w 0xa341478e709c5b 0x24c34382cb0d52 0x1b9c36a89bd138e 0x27141308e2d139a))) (q (q (w 0x115c3ef89cb1cea 0x2e544644e2d9cc2 0x1e1c72d86a30eb2 0x16dc3438a470e62) (w 0x26f44e389c5139a 0x1bb436c86e30dd2 0x115c7308e2d1362 0x23d222bc7df1396)) (q (w 0x232600680110026 0x19fc2c6856d0c2a 0x8cc2de8e6501c2 0x17c1a283551256) (w 0x39446b98ced139a 0x21b41764e2d9396 0x1e1c1d282670eb2 0x16dc34387310d4a)))) (q (q (q (w 0x27344de89c7138a 0x1ba437686d90dc6 0x26c44db8e2d0d96 0x272c22b83cd0796) (w 0x196c4c743a58fbe 0x26d43f58d19029e 0xe961d285fd1382 0x19541e181431381)) (q (w 0x25243f58241047e 0x2e721d2c9b5074a 0x87c244445784ce 0x2dc333898e9c5b) (w 0x1fac4e08241047e 0xf0a730c949136a 0x1fac4a48e610286 0x3986120823f136a))) (q (q (w 0x1d54732c7f317e5 0x244442f80769cdb 0xa94676875106aa 0x392c35d86bd09a2) (w 0x273473689c70db2 0x263c33389c11ca2 0x26dc6e1843d088a 0x5a41e683cb1362)) (q (w 0x14001823f1cc2 0x1fac16b8243047a 0x210c4e14003936a 0xdc46384e4b874a) (w 0x272c2138487189a 0x26da001c0030fbe 0x200c21e80031c96 0xe4da87eb1b86)))))) (q (q (q (q (q (w 0x2732638c43d1b85 0xe944e18003107e 0xe963e68ad28007 0x2524725c1431a31) (w 0x1ab2728c9b50796 0x1b644e346ad866a 0x39d62b384be9ce3 0x272c32f86651191)) (q (w 0x199611a848c8cbf 0x9043e985c70f51 0x39e64df8e778486 0x397210ec3cd0439) (w 0x312c4b64e5d8006 0x39ee07e812b137e 0x24aa73ec003139e 0x17c03981850462))) (q (q (w 0x8fc1e18d73026a 0x26dc1e587eb0482 0x273a73fc9b51cba 0x391a733c0031cce) (w 0x378c1764e819cb6 0xa3439a8e8397a6 0xf2413082c70d4a 0x26c41b887e10d0e)) (q (w 0x1b8437689cd138a 0x26dc4e586cb0dce 0xa347414e859cba 0x272c1b88735058e) (w 0x1a9472e89b70792 0x1bcc34387e104c2 0xeb46208e409d07 0xb3c147828d17a6)))) (q (q (q (w 0x26dc1e489cb058e 0xa3443e4e419cba 0x271436d8e5290fb 0x394e00189cf0f92) (w 0x392e4da87eb1c95 0x61407e8c4b137d 0x263c6b9821f00be 0x1fac68c8135029e)) (q (w 0xf2c00189cf136a 0x39744db8e4b1292 0x25b473389c11362 0x1b8c72589490ed2) (w 0x270472e89b71362 0x27143e087af1cce 0x87c6434e878d0e 0x272c68c814f131e))) (q (q (w 0x96c1e489b50fd6 0x39744db83711c82 0x252474387af0dee 0x321e73389c11c96) (w 0x612720c7550e8d 0x252410f80931cb6 0x4d40a78143131e 0x90411f8b710786)) (q (w 0x399c4e089b50fd6 0x39744db83710792 0x26f47428e4c9d0f 0x1f2474189c51d0e) (w 0x39fa726c003139e 0x3a1472589491cf6 0x399c4e08003139e 0x3a0e3f98ce49cf7))))) (q (q (q (q (w 0x6240c285110102 0x252410f83cb1cfa 0x4d40a78143131e 0x1fac120823f0786) (w 0x270472e89b7136a 0x26f437a8c871cce 0x321e72689b11cf6 0x1444049808119c9)) (q (w 0xf2c73e8189030a 0x263c4a487f3043e 0xf0c09a814f0286 0x1fac120823f0de2) (w 0x270472e89b7136a 0x273472986871cce 0x159c5c94511990e 0x39f435286a91c8e))) (q (q (w 0x26c44a486f304c2 0x26f473d8e4b1ca2 0x394c3f086870a22 0x26d43f58c87139a) (w 0x270472e89b70006 0x87c70c45119cce 0x1f8420b8de2990f 0x20dc4e74ce58792)) (q (w 0x1fc7404e198006 0x39744db83c90fc2 0x23d40f380f29c8f 0x17c07e802b02f2) (w 0x318462c88f481e7 0xb3c02787e117aa 0x38644e686fd058e 0xf244e58ce5163e)))) (q (q (q (w 0x2f561308e5d136e 0x346409d80f3131d 0x23d407889b50fd6 0xcdc19c8bd50056) (w 0x13c72382971292 0x273437e82cf058e 0x9846728b1f1c32 0x39744db89cb0792)) (q (w 0x88c495402b8a22 0x35cc1a2806f090a 0x346409d898f19da 0x26d472e89b70fd6) (w 0x3ce28889c70db2 0x36406f85630cbd 0x1bc49582230172 0x33b46b9834500be))) (q (q (w 0x3cc09d8bd3131e 0x26dc3f589cb1a32 0x26d472589c11cba 0x26c428889c70db2) (w 0x7944c740d98056 0x26dc4da814f1cfa 0x393a079c1351cba 0x35cc02f818b1cfe)) (q (w 0x79628889c70db2 0x26f42ff864d1cad 0x25b431985e309f6 0x3f472d812b137e) (w 0x17c07989c103ca 0x346409a8d730d7a 0x1fac12189cb047e 0x1b644da8003139e)))))))) (q (q (q (q (q (q (q (w 0x14444e3802b1362 0x252463880d881e7 0x3664da87eb01e6 0x135446b88c1089d) (w 0x370c35d86bd0af2 0x14120823f016e 0x1fac16d82d70486 0x3641e589491c96)) (q (w 0x1b644da8e5d136e 0x14444e3802b1362 0x3641e589490a52 0x26dc01589b10db2) (w 0x1628889c71cba 0x32645e98abf1865 0x2bb43a8402b9b46 0x27244dc82d70ff6))) (q (q (w 0x1f2469687210e52 0x1aec2bc8003139e 0x26d43f582430d7a 0x271c00289c50d9e) (w 0x270473c823f0a22 0xc4e787eb1cce 0x390c4d94003936a 0x1d6c6e240058006)) (q (w 0x3ce67689b081b3 0x90473b88130739 0xc4d987d5047a 0x2fa44a441e5937e) (w 0xc5f489b285af 0x1a8c30d8bea85b7 0x1f7439886871046 0x1b644e289cd138e)))) (q (q (q (w 0x1f6c36586e30dd2 0x26d219bc0031366 0x8a419cc48b18e2 0x11b408c89b712da) (w 0xe741d0834507ea 0x273c11e833719da 0x9043d487f903ca 0xc4d987db0486)) (q (w 0x79616d89490b8e 0x26dc4da8467173d 0xc4d9823f079e 0x26dc11484888487) (w 0xcde1fa843d08ce 0x90c19b8dc31369 0xe741d0811912da 0x26cc3ed823d0482))) (q (q (w 0x180459342438006 0x79412189b0866f 0x39520f2c2db1292 0xc4d987db0dc2) (w 0xb6e1fa8b688487 0x90411e81190741 0x119e00189b30fb6 0x14462b783130e85)) (q (w 0x180a294c601180d 0x19360c481850126 0x130c3ee87311055 0x186c0e680330ad2) (w 0xe82019c4a30bb6 0x26cc2b4c23d0482 0x190c41347298006 0xe7408c83f512da))))) (q (q (q (q (w 0x1f6c11e82410742 0x38b2460c0031366 0x1d7464648f5879e 0x200c6788c4d1257) (w 0x26e64e5883f139a 0x19fa4e3c093030d 0x7944df49c98b02 0x131429041e58fd2)) (q (w 0x8fc3f58c0295db 0x197c4c780031366 0x2d544da81e51382 0xe741fa8841139a) (w 0x1f3c1d0811912da 0x26cc4df823d0482 0x381c6b9465f8006 0xf3c02f80511362))) (q (q (w 0x27042fd8189030e 0x1fac68c498f83ca 0x8a44c78135136a 0x4644b6865f136e) (w 0x8f412083a101fa 0x1eac00189b30f9e 0x232232fc9bf0f62 0xfd468248c99396)) (q (w 0x200c46089be931f 0x2734460c83f1386 0x2d2a5eac65f164f 0x1fac5cf4be981fa) (w 0x2c4c1fa839c97d7 0x198c32e88c90e6e 0x7944e0823d0482 0x197c00189b30f9e)))) (q (q (q (w 0x90c4e24bd597aa 0x270c42189b71372 0x17fc4de89bf0bfa 0x26e60f289c117aa) (w 0x122a4e1c039097d 0xd1423289b70452 0x26fa232c43d07ea 0x1f3c3948bd58226)) (q (w 0x300e00189b30e53 0x1e424dcc9b91cc1 0x15a2603c7370b66 0x15a600189b30f9e) (w 0x23023b0c5ff0ec1 0x119407948c18cbe 0x25b44e28dc30de6 0x26fc4de81190486))) (q (q (w 0x1fac1ce88c10bfe 0x270411e8241136a 0xc4d987cf03ca 0x26e44e685690d96) (w 0x3cc5ea894881e7 0x3ce00189b30ad2 0x1f7438185ff0cbd 0x26e40f289c1164e)) (q (w 0x3ce601894901e6 0x2522121c63f18c9 0x10b45aa45698e52 0x25b423389be8cbf) (w 0x197433188c90cbe 0x7944e08843136e 0x270473189cf01e6 0x1600280f383ca)))))) (q (q (q (q (q (w 0xce20f2c4651b85 0xce600289b706e2 0x35bc4d88e7119d9 0xfd42458339068a) (w 0x1fac6e1839d087a 0x1f3c11e89cb0482 0x144db80031366 0x26dc0798e59136a)) (q (w 0xc4d98569000a 0x370c635839c8673 0x8f412089b50fd6 0x119600189b30f9e) (w 0x1192233c7eb1369 0x79415144658452 0xf3c4d889b50dd2 0x8fc1ce846708ca))) (q (q (w 0x30044b687cf047a 0xc4d98339139a 0x3cc00289b70482 0x26fc00189b305ae) (w 0x1624c88de8007 0x152a079c49911b5 0x126434241e58932 0x8fe2b78df4847b)) (q (w 0x15f2120c601148d 0x1b3c6a142d78d9e 0x119636784da8673 0x21b2233c3751aed) (w 0x180452b44998fba 0x152e37b8df089b7 0x37622b4c4251c45 0x1f846f1457d8f96)))) (q (q (q (w 0x1ca61e68a0c8d0b 0x2962436c6f710f9 0x1f6451f487d8fe2 0x23263678d889183) (w 0x2b2246dc7751a99 0x1f6c66d48df8a8a 0x25b63728d209293 0x2e82337c7f30cdd)) (q (w 0x1f4c6ba49b18fae 0x26d63d58c7c9367 0x34d201ac7df0069 0x1fa470849b78db6) (w 0x26f63f88e3c9373 0x228a4dfc7d9141d 0x1fc46b348a38fbe 0x271637b8de89383))) (q (q (w 0x282394c38d0e51 0x1f3c5a240a18da6 0x19be2a0866e9397 0x367a4d9c62f1365) (w 0xdc5a749cd8fbe 0x1b8c54e49cf8a42 0x33bc2ed4a0d8db2 0x164c0328cd11c5e)) (q (w 0x46c27f85010b32 0x189429c45018006 0x1f6434d45938c3a 0x22c22ccc683049a) (w 0x31146d348b18026 0x28fe3678598941f 0x290c5de898f1181 0x14440e6498f8dc2))))) (q (q (q (q (w 0x1f3c1cf4a478bde 0x3946be8b8e94af 0xe841ce831b07b2 0xdfc5cf83c30546) (w 0x2966001827d0fde 0x296415182f30739 0xe8252cc27d06fe 0x2941bf8a590032)) (q (w 0x28438887d914b3 0x1a0c13e86d3054a 0x2c9e0f287a89593 0x36a25a2c2530741) (w 0x349c4114b8f8006 0x2c10d81aa9743 0xc413781cb039a 0x201431e8b468357))) (q (q (w 0x2f562b385ee8397 0x2ef42ef8e2f0b25 0xefa601c0030fb6 0x1aea619c3d907b6) (w 0x2f4618f831b17a2 0x2782622c4cb0d71 0x316650b8a930142 0x5d2622c6831889)) (q (w 0x2a8468e4c658286 0x1ce421885ee98d7 0x18e431f8c6a8863 0x1cdc3278c6a98e3) (w 0x200c32b8c711046 0x10b43218a4698e3 0x28c45b28aa51522 0x1dac4208837107e)))) (q (q (q (w 0x1e4c3d283a098fb 0x32661e68d548f27 0x179c09c84d11719 0x1a5a5c6c0031b6a) (w 0x1e8c3ca84a70e46 0x14e431085da894f 0xc42b8b8f0e47 0x5241c383c299b7)) (q (w 0x33be192875299db 0xc423886b0239 0x33c61e6864c823b 0x169a682c2f104b1) (w 0x62268cc35306a2 0x270268ec159024a 0xcec1624d218286 0x2a8c3708a6e9a5b))) (q (q (w 0x1fac50a4cb19962 0x20e46274d358fd2 0x20fc55a4c4f8e2e 0x80c4b54d439072) (w 0x7e44934d4d9252 0x306a6a6cd4d03de 0x306e3f986c90e32 0x4400680131269)) (q (w 0x193c0cc4935927e 0x2bec11a8c351aab 0x26fa6b3ca651506 0x235c26b4d738226) (w 0x30660018c189aeb 0x211a66ec00319b9 0xc00348478006 0x212e001884a800f))))))) (q (q (q (q (q (q (w 0x215a668c00319a1 0xc42648578006 0x214e0018852909b 0x228244fc003113d) (w 0xc44d48a18006 0x214600188509137 0xb7a44bc003112d 0xc65342df8006)) (q (w 0x35de0018d8a994f 0x112598c0031661 0xc6ab40458006 0x36260018d909aaf) (w 0x3582090c0030241 0xc6b24d618006 0x22fe00188be9acb 0x34ea670c00319c1))) (q (q (w 0xc6754d3b8006 0x362e0018dbc99d7 0x354a6c8c0031bb9 0xc5274d538006) (w 0x367e0018e2e949f 0x19aa001c0031a45 0x224c1434d238c2a 0x1b3c50d4da390a6)) (q (w 0x214c44f4da79432 0x214c44982849b53 0x77a6dec0e51afa 0x9344ef4dc38162) (w 0x16844a14dc5950a 0x155c3964dd994e2 0x1f6434185990d32 0x211c42d4ddd849a)))) (q (q (q (w 0x222203cc07910b7 0xa126f1c25710a6 0x3912142c89b1122 0x37a63d48d770c1a) (w 0x2762471c8e30f51 0x2a5c009800d0022 0x1cdc2d887869be3 0x381e42b85389beb)) (q (w 0x38c2616cc271859 0x15ac5f986150b16 0x109c3ef8b1315ee 0x386641f89669c23) (w 0x1aea711c22d0915 0x2562716c3c30f4a 0x251c717c14f18aa 0x256c30a8e310cd2))) (q (q (w 0x15ac70887f5129e 0x109c3ef8b1315ee 0x251c717894e9c23 0x38c2708ce1108b6) (w 0x256a717c6150cc6 0x2bdc2b58e2f1c22 0x384621387df1626 0x116c4a78acf128d)) (q (w 0x15945ea4e2f887a 0x17bc402864897ab 0x9341d04e3d904a 0x24ae4958bf29c87) (w 0x3916166802d058d 0x25f25bcc7bf16f1 0x392e0898e478216 0x393618983110399))))) (q (q (q (q (w 0x3572727cbc90d8d 0x367c0f24e518796 0x21c2729c4cb099a 0x4f40b948719096) (w 0x2a6272bc1f31cab 0x396642188270c86 0x2a272dc0e50239 0x1f6c6fc43138626)) (q (w 0x210441b8a3a9bf3 0x39862528e069cbb 0x312c2ed8117020a 0x133426385c70f92) (w 0x30de13a8c369cc7 0x399e3f881430781 0x4642f14e7186fe 0x39e632189891cef))) (q (q (w 0x12a438b85ef0c36 0x39f641b8aae9cf7 0xaa4039893f06ea 0x2acc12686e1068a) (w 0x2aca73fc4751cf6 0x19fc30d88371cf2 0xdbc1b885c1155e 0x13d42548e7f13d2)) (q (w 0x39e623d85450a82 0x1be40b88ad31515 0x2b4e3e7871b0e32 0x27a473fc24d1785) (w 0x1b22569c7cf15a6 0xdc44f44e818526 0x1b6c3718e85955e 0x3dc05381c49d0f)))) (q (q (q (w 0x63c0c488c3011e 0x25944c48b89009a 0xb9407e81130232 0x9d41e340f78a82) (w 0x1b0c545814f06fe 0x20c432a89ab143e 0x16dc1bd86f908b6 0x2b4c30d867f0b72)) (q (w 0x1c6c174871905ca 0x39e453680f7087a 0xf1e23c847b08ea 0x1f3c2dc8d270cfd) (w 0x11e423d847501ee 0x1c642db87869063 0x1eac3614b898e2e 0x128c35386a30556))) (q (q (w 0x20c45c4837b0bbe 0x3dc0b88a8b0b8e 0xba438c82e50de2 0x11ec23c871b0e2e) (w 0xf1c55087cf08ea 0x1c743ee88249063 0x6244b24d278e2e 0x315407e8113026a)) (q (w 0x19540cc4e79874a 0x39e633f861b1cf2 0x15242a285410b82 0x1c6432986c28b83) (w 0x270c35246538e36 0x194c3d589c38d46 0xdc44f486ed00e6 0xd1449a85c10dde)))))) (q (q (q (q (q (w 0x1c5c2a485450a82 0x29b423d84790e36 0xf1e1e38aa11062 0x1c6c38b85411385) (w 0x312402c86c88b83 0x16638d8719031a 0x1baa329c2750d91 0x1c6c38c8637186e)) (q (w 0x18dc02c89648c6f 0x63202cc9e914da 0x39c41e08965026a 0x1fdc50f8a8b06fe) (w 0x164406b80590fca 0x325473c843d068a 0xdbc1ba89e9155e 0x15142a08831078e))) (q (q (w 0x16623d84790a92 0x31aa06bc83f155d 0x1cc3c386ef1a3e 0xdd449a85bf0b42) (w 0x1c5c38c89e901ae 0x15242a085451be2 0xdc406b43c794da 0x15042a28df1078e)) (q (w 0x1b9c74243c78a92 0x29b41e386378dda 0x189c2f78ab2878f 0x2a2a375c7170c36) (w 0x2a843788171074a 0xf1c07b86eb15a6 0x150438c80591be2 0x11e438d85490a8a)))) (q (q (q (w 0x26aa02cc47508f6 0x20c656786eb88b6 0x26224e1c43d143e 0x16453e4c37881a) (w 0xaac28486a680b3 0x1c5c38c86c30d82 0x14243634d1f8e36 0x1eac35286a30556)) (q (w 0x1c6c38b87191a3e 0x1a8c3d586c09a3f 0x2abc3c385150a16 0x29b468f89e90dd2) (w 0x1b2c7438aa10c6e 0x142e38d87170e32 0x91412686a71541 0x1b0413a85090546))) (q (q (w 0x1c6c38b87190d86 0x6144b245098fe6 0x2b4c0898c4901fa 0x186c3d58a7d0d92) (w 0x20dc55985ef104a 0x143c28c8c6b155e 0x27a428486f10dea 0x15142a087190e3a)) (q (w 0x142638d87170a92 0x5c428cc9c31515 0x1c641a285090df2 0x11d423d84790e36) (w 0x39f2284c0590a16 0x19d41e3463786e2 0x18dc55985ef14fa 0x142402c84750e2e))))) (q (q (q (q (w 0x31ac73d83c68ceb 0x15142a08d2714fa 0x142453684750a92 0x1f3c390869c9387) (w 0x1cc1544ad38952 0x2abc1ba89351893 0x15041a2824d15a6 0x2a2a569c5490a8a)) (q (w 0x13142f88a1f1762 0x347e38d87190d92 0xdc1bf8bf90781 0x287c30384bf005e) (w 0x1eac3f287f70d56 0xa9c12282751a3e 0x1c6c38b85410552 0x2fa40c247e5887a))) (q (q (w 0xf045cf8135053a 0x1fa450f805f06fe 0x1d44b285fd1516 0xf1c5698aa10fca) (w 0x11ec23c843d068a 0x142453680590a16 0x270c559867513d2 0xf1e37786c280b3)) (q (w 0x37ca02cc05914f9 0x142638d87190572 0x1c64361805b0d81 0x2f9c718450b8e36) (w 0x29b437a8e7c8ceb 0x31ac55985df0952 0xeac3f087df01fa 0xa8c3d38245075a)))) (w 0x9d415989e9077e 0x15242a28541068a 0x1fac36587cd140a 0x7e5943e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10779756650938334606390874889960962898313741484036),(2,222108194734179),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,8412530502476195242009),(20,544758906216522944908151144581),(21,8892384591956030169248),(24,125355601207437),(25,344407298587406523326911545828852416290898),(26,76472970796818191319736488),(34,14905446628855839596585),(38,7969822190145161560199),(44,8671010152273103167541),(60,178283314408939000453610389508),(62,522476387627212868),(66,36875632109028402547367957),(78,12885696596),(80,495452590638030889),(82,67),(85,8412697195593711370340),(87,35062686146509022329151556),(90,44531004028663239178086170507977293828),(91,4353679326865300643865),(107,16108052577),(108,1085495067438293168),(116,10404368998033204142103),(118,4280059002997256151059),(121,218259904036963),(123,4766901107710573074063489365352469),(132,144131132672245765),(142,163423802254450952530827460612),(144,207993875794555023565875363844),(147,981897982156210240),(151,522468140417458244),(174,579414275993158908073238290580),(176,4612154448320146055213),(177,7083837972274886156308),(183,9335043396581295685780),(184,8781695141208057897161),(204,981902380337037398),(210,16913006689),(213,310374907631947240924395466014091417723028),(229,139102919237789),(237,9335137997463043432629),(240,123160135041180),(242,224307217989731),(253,711647912471830561),(261,1013416031648350367),(270,54710129053215347442876561),(286,213861857525859),(287,138554573168781),(288,8892371098750474723463),(289,9335065929974206136480),(298,10773389459995748507652),(299,10773348923201055662084),(300,10773348927599370608644),(322,262460819745340580137078677510),(323,10847144907794660253702),(324,10847144912193109417990),(335,130307162087580),(363,56631627399206),(365,139102985756733),(367,1806001728584532012),(389,1035945575865442438),(393,1067465272343003277),(403,531454995955310607),(411,8892344074403931488409),(412,60480052568102),(415,8633945522391370424465),(432,1085496166010273969),(437,9261364504478491115668),(452,14905230450026009223186),(461,32988905898004),(465,1139543212245614780),(466,50583374045204),(469,846777897163456660),(474,9334921797192333394068),(478,34088551759894),(482,711616573504430103),(483,74357830308926942525276326),(490,9076883582632884445361),(496,1139544860976062652),(526,1053946228801650845),(535,4169419059958408093734),(536,1139543211641315501),(538,1139539361270186141),(541,1135011022027219100),(553,1053948428495978655),(555,9335097462319832539309),(562,56631627014151),(563,1085473625686139025),(584,80273342496835),(588,1139543212245352635),(589,108311694327940),(590,109411205955716),(591,116008275722372),(592,124804368744580),(595,4169432590550513066057),(601,3837377671030823256069),(602,11953940561512800755716),(607,112163609419908),(608,125357748953220),(609,125358017388676),(618,12027664488512367419398),(619,12027736546106405347334),(620,1085494518957662409),(621,8892362091551219982469),(631,963883583378350214),(632,1035941177416278150),(633,1080995317645164718),(640,1293587518520282169524912848000835800816492565),(644,9076856557183004123301),(645,1108014716520554631),(648,131957302001805),(652,1058463573129814069),(660,68009493773195773224362132),(663,1085495069048963248),(666,35062833733974056664997893),(668,15053020595190753755202),(670,112709740839044),(673,113809252466820),(675,120406322233476),(677,8892371076208741654664),(681,3837386668332527419400),(692,8117436686676624883865),(699,4353900032388126875727),(702,59380540940355),(713,123314344747336099095494722),(716,3837386693623106936873),(718,76473191982101192137539732),(719,4169432588350818664456),(721,4169432575156343152648),(724,8634089656273023344775),(736,1099007517265797320),(744,74357940935341591244529842),(752,414377900465750036),(753,50583239688212),(756,5839044630),(759,139104060407996),(776,1270082716897075218),(783,463926292258414633),(789,1085494517548261552),(790,85770296369245),(795,1058452027183800445),(806,554661821920362761248994148500),(809,9076870067985174806567),(815,1139543210634780829),(818,8301904132363334844569),(823,1085494517548261569),(826,539804124335092130309632213047),(834,8449455565305607004329),(836,15436906723),(851,1062977070777794724),(854,8560329680133324923046),(867,1071984270166769830),(870,4280153591239049781284),(885,129205569839134),(903,927837191354343567),(913,67793163373465294761640995516557328450),(916,1031423831812808851),(917,4612235513113438691357),(918,13429788193594314162220),(919,13429788191944442740780),(929,1080994217999302828),(930,1135039063399170220),(931,623994626362167588914137006252),(934,1648379043718676558),(935,522476387627212836),(936,1648379043718479918),(937,1648378493358686254),(944,8523364151435908554902),(948,9002880402216092672153),(969,54429382639636),(971,3318039),(972,72846340934460285912645768),(973,531454996156563478),(1010,319904143356761530845833165673801508700212),(1024,1751968433023172666),(1030,3726571104149598183449),(1044,382838957366747161),(1046,7969862734086948462728),(1048,71031513205807277645684789),(1059,1751936540138848260),(1060,4280081520999218257940),(1061,1769950938648330244),(1062,1787965337157812228),(1063,869298094524981415),(1064,1751958533056086060),(1065,1823994134176776196),(1066,139104060145843),(1067,1842008532686258180),(1068,7748447747163028619411),(1069,1193490186344906756),(1071,3350793),(1076,3350799),(1078,9076883578782177681577),(1079,8634058124478226432072),(1080,163424406791147737239764647940),(1081,3252503),(1083,752166013118111794),(1084,3186971),(1086,391848905400533023),(1087,3350811),(1091,3252517),(1093,3350821),(1094,3186983),(1096,3252519),(1098,3350823),(1099,1769972931565568044),(1100,14757656497436332810258),(1101,1783483730447679532),(1102,14352044320389790793794),(1103,1819512527466643500),(1104,1842030525603495980),(1105,76473782548158315616444590),(1108,3350833),(1109,14499618272979467206722),(1110,14794766178158820032578),(1112,8634058124478226407589),(1116,3350845),(1117,3187007),(1119,32038895686789422668677150),(1120,3984965149812410720297),(1121,129202415255684),(1123,4280131071041889673284),(1124,59380540940324),(1125,3285317),(1126,3318085),(1128,3187015),(1130,3252551),(1132,14942340130748496445506),(1133,37480722203630075017445425),(1134,14610298737421724516418),(1135,9298244508218461790415),(1136,1139511872942645421),(1137,8113270886258002708545983775981618),(1138,12433582936723997425730),(1140,3318097),(1143,3219805),(1146,7121298999746523029657),(1147,1837536825943212090),(1148,1819522427433730106),(1149,3187055),(1150,522470889196527684),(1152,80273342496875),(1156,756685010740740136),(1158,309520072507491574996653285412),(1159,1026900988382969956),(1161,900800198816596040),(1162,80273342496852),(1163,864771401797632064),(1164,1134987379439861884),(1165,1080944183911415920),(1166,963850593599782998),(1167,80273342496822),(1173,76473634974205726409867453),(1178,981897982155816976),(1188,382843355748802580),(1193,65289410679057909309161607),(1194,684627416702812184),(1206,3726625152843020312601),(1212,76473192036146037067686053),(1223,626428188391663516322424594473),(1228,8449478083853298245780),(1229,711649014467035166),(1240,3984965149814021595204),(1241,563007134804648013),(1242,76473671809121789301661864),(1243,563012082607079492),(1244,47834460635158),(1245,1035908187637710950),(1246,391858251249369095),(1247,3984965149811403989012),(1248,47832447107094),(1250,626470506366951372618804306077),(1251,65289410611503914898604180),(1252,1013430876934627488),(1253,32989040254996),(1254,76473634974205726409818293),(1255,70126110225834137407889544),(1259,7969880750134456926341),(1260,1008886589873487968),(1274,810728206269186100),(1286,126459138875433),(1287,126457260343401),(1299,391848905400557599),(1310,65289410679062857581273238),(1311,463926291520200745),(1313,3837377668281373466665),(1315,626470203840285489743847989396),(1317,125357748199465),(1318,40546078795680418987359757708767182996),(1319,19275956037725488262696618093675855876),(1320,71637415128356456089854150),(1321,604183654732200676539210301577),(1323,32988906012692),(1324,19275956131821928861193880229355225097),(1326,5132046386041928847735396098187420),(1328,5111763976437244051550882002862228),(1371,56630687973449),(1372,56630687973455),(1373,131956831232054),(1374,64877025206294),(1375,128655814025388),(1376,35667149065308140458000406),(1377,56630687899670),(1378,382835107532316694),(1379,391843406298685460),(1380,3800484172986658922532),(1381,5838888982),(1382,531458844581601302),(1383,391847256133115935),(1384,139104396026076),(1386,981888633220071579),(1387,391859901523484703),(1388,4279914870218672021529),(1389,8744567407048492089396),(1390,1067421288924741716),(1391,1139546511787262172),(1392,9297884160865784561694),(1393,68010047175512486482985096),(1394,833265447134036008),(1395,4353927054535982620742),(1396,139104597278908),(1397,64877025206342),(1398,8560262138234817019975),(1399,869283249036984350),(1400,7121159369465303056526),(1401,1139544860908855477),(1402,139102986404021),(1403,139102986444981),(1404,977365238222061640),(1405,977365238222078024),(1406,64987179143083960426365063),(1407,4280113054992770301988),(1408,8597047484457519939624),(1409,76473561187228334476247236),(1410,833250047998476328),(1411,833201119059836952),(1412,10404369007379187195922),(1413,382823562458898454),(1414,833265441161150488),(1415,8006751703237483102272),(1416,8006598580850152505374),(1417,139104597409980),(1418,6863004042621361627236),(1419,1026943867390058592),(1420,7121168378863580069916),(1421,57429843203460139597349006),(1422,9113790554088039424148),(1423,1053948428160475305),(1424,6825997952931338715164),(1425,106115691282516),(1426,8892199941622327484576),(1427,1010195948648322625541547638834),(1428,8006589573650897764380),(1429,382836208453320729),(1430,833250047998459944),(1431,139104663273524),(1432,262470492037476332793191841836),(1433,626473226745224938660776386736),(1434,8892199942722308997289),(1435,968384434159108228),(1436,1085497268139065519),(1437,9335137996365947601071),(1438,1139548159443738805),(1439,869295894964723865),(1440,9076901584935490994326),(1441,128657961615495),(1442,4280099517803394138117),(1443,1139548159443640477),(1444,76473561155696537263022254),(1445,30240126828564),(1446,833250047327371304),(1447,70126110225834137407783044),(1448,1053947328648847525),(1449,1139548160853319900),(1450,1139543210634739869),(1451,522465391235596308),(1452,1080989265095893016),(1453,139102986346653),(1454,382851052867067924),(1455,6641553030194527731764),(1456,7895931627206777421888),(1457,72846340790327503502999688),(1458,725165861937872960),(1459,725165861937872926),(1460,139102986403949),(1461,47834460618772),(1462,9335137999664684245200),(1463,522464290582978580),(1464,8523301086745796616327),(1465,1139548159779184797),(1466,8892402627796627202245),(1467,70730462455180858096132256),(1468,139104060407987),(1469,8560158544446727987336),(1470,9335137996364538290345),(1471,9335097462319832735908),(1472,72846562187285185305059464),(1473,72845197092194933510815880),(1474,9334921797191997825177),(1475,65289410566464070132859025),(1476,1085496718383653065),(1477,522463190534496276),(1478,1315888263552517321281495897825792200317911044),(1479,247610980104290664207699984388),(1480,5111771407403575510474127448834244),(1481,623994324093810174514053849224),(1482,1139539361270243502),(1483,522450545815232548),(1484,2150183033198643116711202311913476),(1485,76473561146694288360972484),(1486,9335097462319832473764),(1487,531458844581601318),(1488,626473226745202354682075955220),(1489,4949492321115697447244426442874962),(1490,3837377660034230853670),(1491,4169419053361002782758),(1492,4280059003001081602077),(1493,436895898602479645),(1494,3726683695789549985833),(1495,8412616123095850721344),(1496,47834460635191),(1497,869299193499615293),(1498,623994626362167588914137268428),(1499,16845750444),(1500,47833453879321),(1501,8633945522391034880157),(1502,454914145604223049),(1503,810733700538114069),(1504,8412616103304641421340),(1505,4280059002999135305748),(1506,8412616116498780954676),(1507,1026930671908069430),(1508,8634116660276118233255),(1509,62871263824369476659413128),(1510,9003056068993059692581),(1511,8560329707622726180999),(1512,35667149065299893718212646),(1513,1053948428361834670),(1514,139101979844796),(1515,382835108740366361),(1516,4501419935184131186747),(1517,9334921799939567894556),(1518,463926292795432998),(1519,864776896871931929),(1520,328785314934104084),(1521,623968932482111630255734800404),(1522,139103590424749),(1523,391858252256043033),(1525,34088551882790),(1526,247720521641435143),(1527,81915763957782),(1528,391848905400434719),(1529,139104731644094),(1530,9335043392731864080532),(1531,238708374114467845),(1533,391858252256043030),(1534,436896998315434013),(1535,4280027464057848479773),(1536,562996686222671901),(1537,144296507045528899218114112860379381407750),(1538,671100122327326802),(1539,9335137996365679403184),(1540,3837359656632179695633),(1541,72846082639502610793832584),(1542,1085498367650930864),(1543,70729281746453355025399953),(1544,76473192198282221259759776),(1545,8633945524590595014801),(1546,1867893),(1547,4612208482718910226452),(1548,2150128559605231334346751075393563),(1549,8523413684433733386406),(1550,594283459296003503592200994960),(1551,3837377677628094578708),(1552,70729281750956954652770452),(1553,900799093062967305),(1554,869298644079460476),(1555,1053948428361777309),(1556,454910297112084500),(1557,73752887558569537844977832),(1558,70730462351584870983385245),(1559,35667149065317487515058214),(1560,65288783413198209519108231),(1561,531458295094239270),(1562,9335065929974206242976),(1563,1058431682728140853),(1564,7969822190145161576581),(1565,6936804533563037032601),(1566,626454486181141341105216438340),(1567,35667149065317487313469462),(1568,846777897163235461),(1569,66497856896837421320347796),(1570,35667370430758769629257801),(1571,2064501),(1572,3837251556495415607313),(1573,562997787881611284),(1574,1139548160853319868),(1575,1126034063033335905),(1576,463918595878494230),(1577,846777897163456533),(1578,5839167510),(1579,1053948428496117941),(1580,8486511172589284270176),(1581,1071983718196297894),(1582,1022420481855627428),(1583,1044962122311188646),(1584,1022418282630906004),(1585,1126035159524974767),(1586,391843405828882440),(1587,8892402626148500578480),(1588,3837283095438514528273),(1589,1026940575633997924),(1590,131956697014313),(1591,1080950779504418839),(1592,9335151512112565330020),(1593,8449437547608159715461),(1594,4353927054535982620710),(1595,117658348609669),(1596,1080943079768596521),(1597,8486367012868504215616),(1598,8412422446875625267300),(1599,9335115476717939490980),(1600,8892199941622528737425),(1601,1080943081043664937),(1602,8486403092793753395252),(1603,579414275993158905325264560281),(1604,70730462351584870983368863),(1605,85772108734599),(1606,1139539361538744494),(1607,562996688168853533),(1608,9076870068535266418886),(1609,16913399873),(1610,131954817966121),(1611,1134993975838171159),(1612,73751411787513494880100505),(1613,562996688168656916),(1614,1035914782559625239),(1615,9298185943824139460677),(1616,864738961506115607),(1617,1085497268139516080),(1618,1085497268071956649),(1619,119990241420206645228781572),(1620,72542190536230620440829983),(1621,1080989266974941236),(1622,131956697014326),(1623,1026930676807311390),(1624,131956697792617),(1625,125357748199478),(1626,125357748199508),(1627,1135039062794535017),(1628,131956697014356),(1629,131956831232101),(1630,15302295669),(1631,1026930678283706420),(1632,1135032463845720169),(1633,8892371100948759969961),(1634,454896551270432809),(1635,869295894964854944),(1636,9002857885867424759941),(1637,626468390451434468412533047456),(1638,3837386691973973729321),(1639,4624934140076169162931527503552660),(1640,262468981064678267941168398340),(1641,436895895045480456),(1642,465521072037195040879723323460),(1643,1080994217999442085),(1644,604184865318294815096062640276),(1645,11419275129165534473241578837830406115883382521860),(1646,2150190453584585897409895756611588),(1647,1080983771162443888),(1648,14647012062339038109700),(1649,9261373529272213880982),(1650,1031430430090764457),(1651,125359158239364),(1652,8560262142083443769477),(1653,160630891546878720891716058061186111946756),(1654,531472588476825619),(1655,1648378493358686247),(1656,554661821809682296806736838804),(1657,74357719596934553157574822),(1658,139104060186805),(1659,1126035162947633327),(1660,531458844581347347),(1661,531458844581371923),(1662,860252403705200662),(1663,1126035162947510431),(1664,5963285945831363328468749115490310),(1665,9002857884217016221843),(1666,10773348927599706152964),(1667,4280113054993441464356),(1668,106115690315806),(1669,247715573772001300),(1670,302093037177446991626880196658),(1671,1139544860908814523),(1672,247715573772001288),(1673,1139544860908757149),(1674,7895918079571503816727),(1675,9335178535360200810684),(1676,831924723608170158329017245737),(1677,3837107435808439205893),(1678,65289927187903518518485139),(1680,47832447107097),(1681,1008927826928844958),(1682,1139545961829621919),(1683,139103993372860),(1684,869298093987987615),(1685,4353724365611158724633),(1686,72240106916522971331068040),(1687,328785314934104086),(1688,869283249304879120),(1689,4353710854812276613145),(1690,1753207),(1691,463906499438460975),(1692,4353895502396998729735),(1693,144296838723706290810476723457673614475268),(1694,869298093987987519),(1695,63777849122883),(1696,70124486754715918167769221),(1697,16913399905),(1698,869298093987979421),(1699,8117432183074782183452),(1700,292764214899236889),(1701,307042983687519092713074475052),(1702,711654512695975969),(1703,454914145603756037),(1704,9335043399330074755220),(1705,157906472250942118679331564756369712275462),(1706,1013427577728630870),(1707,277330607695589446404865884176),(1708,126458200121478),(1709,40545267412624449615776260734151442469),(1710,65289410679069454651039877),(1711,13429788193594314162225),(1712,25390246441303524251942918),(1713,9335178535359395365025),(1714,307042983687456031321362907180),(1715,626462345010679638975304089672),(1716,1139542110049312935),(1717,58337349310482046421221406),(1718,30239858483222),(1719,1085496168560468145),(1720,4353679326866038972454),(1721,32644834507272614469509145),(1722,15053002574194771812358),(1723,2353021987840693798823959604543492),(1724,1085497268072218800),(1725,118210385412126),(1726,4353900032388126400519),(1727,4353900032388327940143),(1728,990891432146198592),(1729,9334921795542864658580),(1730,382828510462550021),(1731,4280131071041889673252),(1732,28110329535436439895031814),(1733,19608263096101000288375549421137633284),(1734,58337460013472183867310204),(1735,869298644079050780),(1736,1315888263552030488972578404796024352996900868),(1737,3837377677628094857224),(1738,31435871794170939535073288),(1739,138552894521374),(1740,16912228436),(1741,8892375604549595537584),(1742,1080989266169634856),(1743,15089819494550180372486),(1744,7785431306752970793092),(1745,252559716987521837668862312452),(1746,47834460512287),(1747,126459138875446),(1748,262463237744553761983627837444),(1749,10134151253),(1750,81919790997589),(1751,73753367372096930460377261),(1752,1080956276592681000),(1753,9003074085041173471396),(1754,56630687997974),(1755,131957436235950),(1756,4280059003001081602073),(1757,307042983687519092713074475045),(1758,1315885541293744161047765250776621665101193220),(1759,8892393620598513279152),(1760,454914145604149268),(1761,5476443730372126982402407848345606),(1762,8412679160296561352741),(1763,139103321890973),(1764,247720521574326289),(1765,34088551882774),(1766,119860593524820),(1767,238707824627228694),(1768,436895897662758932),(1769,4353710854812477939737),(1770,4381478367606713826228097866858628),(1771,76473450290564717798989977),(1772,9298059812248247607377),(1773,7969714099905612546069),(1774,7383104138712711144528213442920489),(1775,74357719601440902302261449),(1776,1044962122311262409),(1777,247607956756593339174915981316),(1778,8449455562006065258644),(1779,184665178586120209),(1780,6227608346210064836291588935745451496490587640208394081583108),(1781,1139544861244358813),(1782,968373436022988947),(1783,8892402629995650343087),(1784,1008926177124515936),(1786,9335137999664684048585),(1787,9003056070092773687460),(1788,382841706011574301),(1789,382841706145816605),(1790,8781695141207319584934),(1791,8449437547607555735699),(1792,1139544861244301469),(1793,8043649699386536173714),(1794,328801260268757000),(1795,262470492037476332790507159556),(1796,8892199939422498840729),(1797,1139540462862344349),(1798,65289410679062857111486612),(1799,562982942461566996),(1800,1139516820744765464),(1801,4612208471721847963684),(1802,70124818773587398310961287),(1803,36876591452319023630835765),(1804,131951596675096),(1805,591805464962424588981524570308),(1806,1139543212245295261),(1807,8892393620597305114799),(1808,1049465172316979241),(1809,7121298999746992775313),(1810,1071984270166999238),(1811,1085495069048881318),(1812,887308094182588581),(1813,9334917296341484306460),(1814,35667370430758766541848598),(1815,7121303483549437304856),(1816,981897982155882520),(1817,131956831232073),(1818,47832917008406),(1819,76473782561669116780339374),(1820,1080925486777049109),(1821,554661821920322225003855773841),(1822,76473561164705936614850716),(1823,12027736547755672788998),(1824,623994626214584628575450038444),(1825,4280099517803394310164),(1826,8560118009301034123397),(1827,702607724915138581),(1828,13355376662),(1829,85765463941141),(1830,8744747577974843482260),(1831,589330189420618157237992784041),(1832,65289410719601851297374341),(1833,2028486098790218399601680219283477),(1834,391830761847857172),(1835,391848903789715476),(1836,626473226745220408667836121153),(1837,163423802254450953630540414980),(1838,16913006705),(1839,562997787881611289),(1840,17614096571487847391846150224063021060),(1841,20771337597365468860754538394114605085),(1842,139104194715838),(1843,391847256133091353),(1844,1139544862318239932),(1845,70126220951342272520454278),(1846,139104396042430),(1847,5132068673496845767988289310523564),(1848,391847256133115929),(1849,9002961468658854166676),(1850,130305551278212),(1851,414377899526103069),(1855,35062575425505033915277332),(1856,609138438938087850119192182918),(1857,8560329705973257404550),(1858,1058452027183333416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969571,get4 s1969571 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969571 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13142768aeb1515 0x287c3f587e50d92 0x10f438d87190a16 0x17c4277450b94fa) (w 0x2a5a3f2c5450a1e 0x151427788390caa 0x25924e1c7df1566 0x26e409a8143031a)) (q (w 0x270c28984e11516 0x3d44614513898a 0x1c7466483af0f8a 0xacc14940f58e36) (w 0xba438c85130d92 0x20b433a45138e36 0x3f42e38c4b1312 0xac40b883ab1516))) (q (q (w 0xa4c26289c30556 0x1c6428986c30d82 0x11ec23c871b05d2 0x1f7c5598a7d08ea) (w 0x15042a48059140a 0x1f9436442b18a8a 0x144e38d87190d86 0xac428986370525)) (q (w 0x3d43ef8ab305d2 0x281423c84750a16 0x135a07aca1f00b2 0x3d2158c8dd11aa) (w 0x312c4c440f58fe6 0x13b443b86c88a17 0x287c3f5871b0e32 0x144c6d28a8a8a27)))) (q (q (q (w 0x29f421e845b1356 0x3d43dc8a1f06fa 0x14242fa8e808a27 0x4b41d58185031e) (w 0x310438d82e90e32 0x10f469986ea8beb 0x15042fa8e310fd6 0xdf43dc85490a8a)) (q (w 0x144c4618475143e 0x16450280f5071a 0x13ba2fac47908f6 0xa4c36186c90a1e) (w 0x4b41d5818f0a12 0x17d45458e6712ca 0x287c28988c31882 0x3d43dc837d071a))) (q (q (w 0xba438c8059140a 0x11e421e871b0a8a 0x29f202cc47508f6 0x17cc0cc40f598aa) (w 0x6140c7813501ea 0x15142a08c41025a 0x1f7c41245098a92 0x37c2287c7170e3a)) (q (w 0x15142a085fd1072 0x11d42878ab30a92 0x4ac2858a7c8a27 0x36944d5450b81fa) (w 0x2a2c50f845b0be7 0x9ba289ca7d0a26 0x142c1d5818f056e 0x143c559850905ca))))) (q (q (q (q (w 0x11e423d84750a26 0xebc07c88c28beb 0x1f84285804d0312 0x143c55985090bea) (w 0x11e423d84750a26 0x3e613e82a6809b 0x1fc50f89e9141e 0x57c0c6805f0102)) (q (w 0x1340cc8d1d1186 0x15041a285090a26 0x11ec23c85490a8a 0x13602c8aa708ea) (w 0x14261bf827d077d 0x10f450f85138fce 0x4d45668a1e8beb 0x17d44f4807f031a))) (q (q (w 0x1f9c23d8479087a 0x1345028059154e 0x177407b8a6c8c6f 0x3de3e785c7177a) (w 0x6342fd809309e1 0x31ac07b819902b2 0x186c3d587b114fa 0x1c742f788251a4e)) (q (w 0x1c5c2a485450a82 0x48c61b839e81ef 0xf0409a818901fa 0x1f9c1bf80f71566) (w 0x10f450f8aa70f9e 0x16423a847b08f2 0x18dc461804d140a 0x634078818e81ef)))) (q (q (q (w 0x27a42848a1e81e3 0x2a9c21e87e701ee 0x3de0268a0500b2 0x11ec61c813519f9) (w 0x28141bf80f708f2 0x2a9c50f87ef009a 0x17d455340f780b2 0x26ac56b8a1e8beb)) (q (w 0x17f454584cb08b6 0x3a1231bc83f152e 0x146233ac6d50db2 0x17d44f445198bfe) (w 0x281402c8aaf06e2 0x18dc53645f5809a 0x3dc2fa851914fa 0x164553804d140a))) (q (q (w 0x186c73f8c6a809b 0x15142a085ef1a4e 0xef207bc7170a92 0x2fba28cc27d0276) (w 0xae449a83ab03e2 0x146450289e906de 0x11d423c843d1ba6 0x4ec02c8aa70fce)) (q (w 0x38c422d89ab143e 0x15042a28549009a 0x287c0f88d0a8573 0xdbc49a845b1356) (w 0x281408980f713d2 0x209428787c714fa 0x38c423a87170e3a 0x15042a28549009a)))))) (q (q (q (q (q (w 0x2c54393869888eb 0x19c1658ceb048a 0x2abc0f8817700be 0xa0c1b78371126a) (w 0x28143d289e904ea 0x374c6998519077a 0x116c4d58a1f0276 0x295438682eb05d2)) (q (w 0x1347188479087a 0x1f9c2a085450a92 0x1f2415c8059154e 0x2a9c33a84751566) (w 0x20e4559404d80b2 0x1c5c38e86491046 0x15242a085451be2 0x1642128c4e80b3))) (q (q (w 0x38a42e08b891be2 0x1c7417286a30d4a 0x15242a2871b0e2e 0x7c40bb40598a82) (w 0xa9c13e8a1e80cf 0x16437d8a6d00e6 0xdd449a89e9068a 0x19d42a085490a8a)) (q (w 0x1c6438e883480b3 0x11d625185e28573 0x13402c87ab0571 0x3f471d896480b3) (w 0x88c1d281350286 0x19ac5458a1f18aa 0x1c7431388350fea 0x19b42a485450e32)))) (q (q (q (w 0x1924411422394fa 0x2acc69387dd085a 0x150438e866d0446 0x287a111c7170a92) (w 0x1fd432d8a8b0be6 0xae638c871d106a 0x88e53e8223152e 0x349c23cc8371565)) (q (w 0xdec026822308fa 0x16455782e905ca 0x142c61240599542 0x28141e583ad0762) (w 0xd141518245049a 0x9f4690896505d2 0x1ee43fa8a8b143e 0x27a436988350f56))) (q (q (w 0x16438e8719009a 0x88e13e8d2080b3 0x29f4502811301ed 0x42c4c4437b8a1e) (w 0x46453e450b94ae 0xfd421689891396 0x2fcc3d58825143e 0x1c7438c804d0e2e)) (q (w 0x1641b88aaf08f2 0x2acc612850e88f3 0x281441b850f85d2 0x1641b88aaf08f2) (w 0x11e611b867e80b3 0x28122e0c7f31069 0x215c6ba45f3804e 0x1c6438e85c08beb))))) (q (q (q (q (w 0x13602c8aa7009a 0x1661e187a717cd 0x1a8a31bc17114d9 0x29f233ac6a51c52) (w 0x5242f546eb8b8e 0x1f1e02b8c308e4f 0xb9437a86f906f1 0x1e1a3f2c04d05d2)) (q (w 0xde438b87190b7a 0x13417482e506ee 0x1bae37585e690ef 0x210c54b49c38fd2) (w 0x13451b887715a7 0x28dc32a8ad290ef 0x210c51b4ad7809a 0x29f25f4c04d162b))) (q (q (w 0x18c446e4bef8952 0x1c34426811d0c46 0x9d460d411d94aa 0xbac1728ced17f3) (w 0x10145594c318e36 0x30c408e8a43131e 0x2bac2ef85db098e 0x12a43f587cb0b8e)) (q (w 0x19603a806d00ca 0x19408ecad71515 0x28dc3f28a6d0d96 0x21dc3778aa1143e) (w 0xba402682e506f2 0x2fe4153406593d2 0xd1438d82eb00ca 0xb9443b89e90d96)))) (q (q (q (w 0x1fac575811c80cb 0x29f403284c5143e 0x4764208aae80cb 0x13b454584c51385) (w 0x101456b84ee880b 0xb9460d44058a8a 0x38923f2c71b05d6 0x1c6c38c87e50566)) (q (w 0x2ec453e406580ca 0x287c2708a8b098a 0x176a032c065080a 0xe642f142b38c36) (w 0x111433389aa880b 0xbdc17f86988fcb 0x2a2c26586ea90ef 0x2abc5c48a6d0caa))) (q (q (w 0x1f9c4218841152e 0x194553804d146e 0x135442b88d69387 0x2e26254859895af) (w 0x30ba5d8c24b0551 0x216c03b4bf98996 0x134c0a88c3e90b7 0x287c13e8bf8985f)) (q (w 0x1c7441a87f51516 0x48c4614c318e32 0x30e6443889a986f 0x13451b86fd0239) (w 0x11144d5411d9386 0x1baa61fc65b143e 0x195454584cb0fda 0x1bec5368065154e))))))) (q (q (q (q (q (q (w 0xba4172811d06f2 0x2fa454b89c3009a 0x2a9c1118a1e823b 0x1bae32a8a8b00ca) (w 0x31542ee81351bb5 0x186c53e8cc98b8e 0x8cc300808f066e 0x195454586eb12ca)) (q (w 0xddc1bc87070f96 0x19417482e513d2 0x2baa1bbcaa1009a 0x2abc3808a6d0996) (w 0x28dc1bb8a7d1082 0x2a2c3f689c3009a 0x2a9c5f48a970caa 0xeb2026c11d00ca))) (q (q (w 0xa8a032c7ab0f72 0x1bec550411d99ba 0x2284488437794da 0x9141ce43798ea2) (w 0x270e122839a8dd7 0x13c25f4c1131291 0x8c0904ceb80aa 0x25b4282827b03d2)) (q (w 0x374c1de817702ea 0x26ac3f5813b19f6 0x10f422d8075143e 0x17044f48aa114da) (w 0x1c7465286ef0dea 0x16443c486cb14aa 0x13438b87190f1a 0xfd4216850a8243)))) (q (q (q (w 0x29f40898dc08a17 0xdfc28585ef0c36 0x2acc2878a05143e 0x2a5a285ca6d0e2e) (w 0x1c42814d1f9072 0x16f4545893f0996 0x29b42c88d1f0caa 0x1c0437e8aa10a16)) (q (w 0x1e243658121154e 0x13438b87190f1a 0x140c2658a8a8a17 0x24fc2df80710caa) (w 0x29b42c885450a82 0x9340a185f29a3f 0x1bc10382a502ee 0x1bec2dd8aa1127e))) (q (q (w 0x14644d545f38d96 0x29b4618843d08b6 0x1e24365878d0be6 0x1f9c38b8719009a) (w 0x287c28589e904fa 0x347a285c121154e 0x142c54b85b70b7a 0x1e343658121154e)) (q (w 0x13438b87190f12 0x142e07f8d3a8243 0x1a5a2f9c13702e5 0xe7212ac69b04aa) (w 0x48451b4d1f8702 0x2522090caaf12ca 0x4ba693c1130952 0xaa26bac4a90c42))))) (q (q (q (q (w 0x169a6edc249069e 0x4040ba48e591ca 0x12c434d4df38272 0x134c16b4e3b849e) (w 0x16f449f427f84fe 0x8261048205152e 0x11ca733c83b0241 0x1f341bd8e7987ea)) (q (w 0x24fc1aa8c3f14fa 0x27a47338ab30b7a 0x1c643c681210412 0x2594557804d0e2e) (w 0x1412104c12115a6 0x16f449f807117de 0x29b45508ad30b22 0x1e3436587010dfa))) (q (q (w 0x2abc09082090f12 0x259402687170e32 0x226c13d884c8243 0xdee0a18abc8413) (w 0x2af409e865b1355 0x4e40a08856927f 0x259449f8a7c95a7 0x1954545493f8fd2)) (q (w 0x24fe54b893f12cb 0x26da5f7c14318a9 0x2a9a4dbc6830952 0x1c6436586d502e2) (w 0x20fc49f4c3f8e36 0x1fd441a41218242 0x399e38c871d127f 0x50c021804100b1)))) (q (q (q (w 0x39ee3218e0a80b3 0xba415c865b08c1 0x39f654b8a7d05d6 0x2cfc4d5814f01e9) (w 0x13473e83cb143e 0x10f441840f58242 0x39f450f82b91063 0x3d45028a9714fa)) (q (w 0xae62de878c81eb 0x3d654b80f512c9 0x1aea4b2c12b19e1 0x4d46784a978f3a) (w 0x306a678cc550256 0xb9413a83bb1c92 0x3d2172c71b05d6 0xb9455342eb962a))) (q (q (w 0x270456583c104fa 0x143a172c7e9029e 0x143e17580f51072 0x35c07a4acb940a) (w 0x30c4126837681af 0x1e241fa8aa7073a 0x20c410f8d290b82 0x13438b87190e3a)) (q (w 0x26ac1bf87e90242 0x2b2c3e789e905ca 0x3d206bc0d7143e 0x1eac41242e59086) (w 0x35e06b82ea86ef 0x19aa418c6030319 0x1342a48545167e 0xf3c07a866d0242)))))) (q (q (q (q (q (w 0x179409082e5146e 0xa0c61740d781ae 0xc8419486ba9357 0x2e7c14d839c9597) (w 0x2a2c21e8e66962b 0x17fc7064c2f81ae 0x29b42cf8aae9863 0x2a8426284e10dde)) (q (w 0xa743fb86c90d86 0xe7413a8aa7049a 0x1fac1bf8b9f0a12 0x2a2c07a871b0e32) (w 0x30bc50f87cf01ae 0x167e2878a0513d2 0x9d4706c2450589 0x16fc0468b9f073a))) (q (q (w 0x1e243f5837f0e02 0x20fc5578a1f0f1a 0x28143e7859f079e 0x1c641758c2f0a1e) (w 0x13438b85450a82 0x167e07a866d0242 0x9f455387f719e5 0x30be38d871904ea)) (q (w 0x93425487931759 0x287c3f28dca8f27 0x131428047e5826a 0x2a9c53686c90952) (w 0x14245508275185e 0x1eac3ee80f7173e 0x399c6278ab3087a 0x1c7450f87eb1072)))) (q (q (q (w 0x295438d870d0e32 0xfd406b8a8b01ea 0x143c50287cf0b3e 0x1a0c52c82a481af) (w 0x35c53e40f7849a 0x19242f740d793d2 0x20e42478ab30452 0x13438b85490a82)) (q (w 0x167c1fa80f50cda 0xbac09080d7079e 0xbae2548afe81af 0x14060908129186d) (w 0x152621e8275173d 0x2aba2cfc11b1099 0x1c64374870d8f12 0x35c365804d0e2e))) (q (q (w 0x19b44b281208e3b 0x9145a5496581ea 0x1fc1678a1f14ab 0x1b2c02680fd0a02) (w 0x193409083cf01ae 0x19b41148965140a 0x1c744f483cf01ea 0x14061728a370242)) (q (w 0x171c4c48bab1409 0x2a2c280850f01ea 0x1b9c3c58aae8a03 0x2340498a6d0b7e) (w 0x1bb431b8aa68a1f 0x1b2c38d87190db2 0x30fc386463781ae 0x1b2c02687170e32))))) (q (q (q (q (w 0x1b9c386496581ae 0x1c64280896514da 0x35c365804d0e2e 0x1c3638e89e88a03) (w 0xa5c5fd84c51c49 0x1c641668057143e 0x1b2c026871b05d2 0x171c280813501ae)) (q (w 0x4841728a37079e 0x1c64386850f0e1a 0x13438b85450a82 0x1b2c07a866d0242) (w 0xf346a040f581ae 0x21c06b86cb009a 0x14040af81591186 0x3d4545863713d2))) (q (q (w 0x1f9454542e58242 0xb94502850101ea 0x2a843708a6c85cb 0xb3c14b826302e2) (w 0xb9451b83cf1c8a 0x5644f488c3010e 0x3d4545863702be 0x1c6c17487190a02)) (q (w 0x35c3658121009a 0x124153404d94fa 0x396a06bc4d70086 0x31542f380f5808e) (w 0x48605285c70fd2 0xb9600c824f0551 0x37aa174c3f515d1 0x2e3c2ed45018fbe)))) (q (q (q (w 0x215c26985ec8a1f 0x371c55544d395a6 0x184a2a0ca93130a 0x1ea46c483e587ca) (w 0x2e3439687ff0d2e 0x44426989070d06 0x176a2a2c5c70202 0x337231bc4af015e)) (q (w 0x5b46ed82a70a8a 0x151608081111b6a 0x1c5416e88990f51 0x262c6e38c9285bb) (w 0x15e43a8470d9532 0x232414d8c7505ae 0x35fc48389111abe 0x1c7c21985ee8e2f))) (q (q (w 0x15f44bb8a5f0c36 0x1c5a2bec7cd1a7e 0x4342be87e909a6 0x1a0c31b81010222) (w 0x2fd238cc7cd0b8e 0x12d4391471b8c86 0x196c4d7471d919e 0x25cc62c8b5b0e47)) (q (w 0x1ea41c482d90ea2 0x244431a85310c1a 0x1fa4269885311e6 0x134e341861b0722) (w 0x1fa426981391579 0x17742aa84931cae 0x1f342e385df0962 0x1f9630687a889a7)))))))) (q (q (q (q (q (q (q (w 0x1c443a7829d18e9 0x134e13f84d29133 0x230e00382dd1719 0x7f431181730272) (w 0x1a0c13f883b09a6 0x155424983910fd2 0x171c2ef84b10bba 0x196c4d344d38f9a)) (q (w 0x262632d899092cb 0x171c46149e99cae 0x134e3b584d29187 0x13144a085b90a3d) (w 0x4e46f985ed00de 0x188c3864a058b8e 0xe443f487cd1186 0x37cc02f8a04943f))) (q (q (w 0x28163f48a99143e 0x22b645688f10c69 0x134c38288411409 0x128c345868304fe) (w 0x12c42ee85550926 0x134e3e685c70bbe 0x2592382c4c50bcd 0x134e2698a931cae)) (q (w 0x148428f85b70c09 0x1794502c70512cb 0x177c25181690fd2 0x287e37a87cd0b8e) (w 0x35c51bc5310c69 0x7f446b88f315d6 0x17c0ba817915a6 0x155424987e9143e)))) (q (q (q (w 0x171c3e685dd0bbe 0x12c4254883b0d5e 0x35e3e685c70bbe 0x26b250fc8410e19) (w 0x210454c8a598cb6 0x35e72b80d714db 0x11c40bc805f1409 0x1bd40b487e90bca)) (q (w 0x1f342e385df0946 0x395c26980d714da 0x7f45ad897a81af 0x1f342ee861b02f2) (w 0x89433f44d38b8e 0x327c2698c230b7a 0x177430d868b1076 0x26740b485e50c0e))) (q (q (w 0x177c2548a671cae 0x395c53687cd0b8e 0x27a406bc84301ae 0x27b206bc0d713c2) (w 0x210c06b42259076 0x14dc3b5854481af 0x43441d857d1186 0x35c088827f0202)) (q (w 0x1f341c886830c6e 0x365213fc5c70fd2 0x20ec38c44d380ea 0x134c06b876b04fe) (w 0x9fe06b810d143e 0xb64190841308e5 0x5b46ed82a70512 0x22cc4478abd02d6))))) (q (q (q (q (w 0x404086884d1096 0x2af40a0883b0222 0x15161c880a50fd2 0x285c391871b12e5) (w 0x5b409e82a5048a 0x15f608680fd18aa 0x15f238cc71305b9 0x444425888f0512)) (q (w 0x2af22bec3470202 0x15143f4857d0282 0x35c13f80a51076 0x35d426b427f9086) (w 0x215c2a2c8d70a72 0x27846e382248afb 0x9fc06b810d12de 0x1c4470340d79086))) (q (q (w 0x89613e80a119da 0x25ca06bcbef01ad 0x1884511827f96b6 0x171c2ee861b0c46) (w 0x109c71549e98f9a 0x18346ad869a940b 0xe2253ec0fd0bb2 0x28821f2c7a107ca)) (q (w 0x16442458a510f0a 0x19cc10c8b13107e 0x342450b89951422 0x25cc28086051416) (w 0x1f343ef8a0514fa 0x179c262868b0bca 0x1ea2280c5c70fd2 0x18843c2c7fb07ca)))) (q (q (q (w 0x4340b585011446 0x18dc42988c313d2 0x1f3434184d31c76 0xe440b485c70fd2) (w 0x4f40a0813901ae 0x186c13f44d398aa 0x140632d899684ff 0x1f7c57988c3945e)) (q (w 0xf7e1ef838893d3 0x35c13f862913d1 0x1f342ee861b027a 0x285a4f4c5c718aa) (w 0x288c31389950cb6 0x171c3e685dd13d2 0xa224f4cc55027a 0x29f615282a90632))) (q (q (w 0x9fc5de8e3f0ce5 0x1efc4b98b73142e 0x35c3ef8a050766 0x5ac08680fd0bce) (w 0x1fa42e38ad311ae 0x212c4478a7d048a 0x27a40b681390222 0x9fe62a814109a6)) (q (w 0x24c423388371441 0x25cc5058425132a 0x26c2ba857b019a 0x9fc51189b30afa) (w 0x218438c8a7d0492 0x212c4238007111e 0x434088816b02da 0x50409e84d313d2)))))) (q (q (q (q (q (w 0x1f3462a85e70272 0x35c1c885c70fd2 0x25cc6e38a1681af 0x215c030817484ff) (w 0x2fbc06b44d395a6 0xd206bc9d3014a 0xdec06b457d884e 0xb4c1c440d78fd2)) (q (w 0x183453e87a904b2 0x131c6c5888f1112 0x212c42981e500ea 0x4e40a18ad3171e) (w 0x15542f384950282 0x2a2e13a86c493d3 0x2882550cca118a9 0x2a9e50c89731c3a))) (q (q (w 0x50c003871913d1 0x179c24a81410272 0x361423882a893d3 0x2e3c557c01d004a) (w 0x2ace2aa84950996 0x2a845598aaf13d1 0xe443e685dd0bbe 0x4e42e387e90bce)) (q (w 0xa22557cc550282 0x341412c82a705a2 0x11442394ab394fa 0x96416982d105ee) (w 0x20ec51144519a0a 0x282c4208aa715d7 0x50c06b8aaf021a 0x186c57b4aaf98aa)))) (q (q (q (w 0x171c3e685dd15e7 0x27a42658b8e95ff 0x179c24a81410272 0x35ac4b949e98aaa) (w 0x79c1a28a231896 0x740128d850552 0x17742ef8aff13d2 0x4f40a183910f9a)) (q (w 0x2bfe2e387e918aa 0x2e3c2a7867304fd 0x132c3e68af30bb6 0x223c42988891566) (w 0x179c1c884951096 0x2882579c5c70fd2 0x24c44ca877708ce 0x341415380d50d6e))) (q (q (w 0x34c424540d58722 0xc641a280b3019a 0x109406a82a50552 0x155c2ac89731a12) (w 0x336c31785db0a9e 0x132c2688af31446 0x223c44487191566 0x212c429800710ca)) (q (w 0x434088816b02da 0x4f424a8aaf15fe 0x179c0a181390282 0x171c3f487cd18aa) (w 0xfa206ac0d70722 0x8bc4d140d781d2 0x23e43d4416b8432 0x223c4448ab282db))))) (q (q (q (q (w 0xa9235bc84b10a6 0x222413e80f91a0a 0x2592432c8530bea 0x9f45f849318df6) (w 0x2bce57b8a22955f 0x2bfe1528d05054d 0x2eb600e84fb171d 0x1fa455e814313a5)) (q (w 0x27b206ac0d517eb 0x21dc2084bfb9072 0x27c4126839b0702 0xe6c2008ddc9847) (w 0x33742174c2f849a 0xe6c1c08c2f0802 0x1ea461189ef049a 0x14dc30685f50d06))) (q (q (w 0x22dc3f486350a62 0xe6a217c49510a6 0x308e6b9824d1036 0x10bc611883b13e1) (w 0x15540a081430952 0x23cc3e685dd0bbe 0x179c24a84d3120e 0x315409c85c70fd2)) (q (w 0x1cc463f4c2f835a 0x2a845368a191446 0x914251861b027a 0x223c5c784cb14fa) (w 0x50409c8bad1096 0x50c2aa85e7092a 0x171c62a85df0bba 0x28d2550c7cd0fd2)))) (q (q (q (w 0x2a843108d8b1076 0x4e46178b8f098e 0x179c24a8c550282 0x17742ef85550fd2) (w 0x14e2550c5c70f9a 0x226624a85f51132 0x30be4c9865b13f9 0x93461bc4030735)) (q (w 0x50c21788c3185e 0x5042ee8555027a 0x1254269890711e6 0x315409c87e90bce) (w 0x1f342e385df0952 0x312c6118970885f 0x171c3e685dd085e 0x196c4c0442f9542))) (q (q (w 0x28d46c544d392d6 0x131c24a862303fa 0x5e426985c70bce 0x2a842178bad171e) (w 0x315409e81410272 0x15543f485e7092a 0x171c3e685dd0bbe 0x104416f88b4885f)) (q (w 0x11ac1cd8c2e85bf 0x946c282a91416 0x1f342ef842f003a 0x315409e81430b8e) (w 0x11ae0898c2e885f 0x35462a813d085e 0x22d600989f4885f 0x2a8662a813d185d))))))) (q (q (q (q (q (q (w 0x30fe1fa85ef1445 0x35cc126839b0e3e 0x186c62a81431542 0x2a862e387cd0bba) (w 0xd241538323019d 0x18343d48381113e 0x18d404d82110a6e 0x84632d89a8819f)) (q (w 0x188c4d4cd8b152a 0x1453e8247019e 0x5e426584f7098e 0x2a844f48bad171e) (w 0x214c231813d0286 0x223c4408ad311e6 0x4e442388611096 0x5043f485e7092a))) (q (q (w 0x17742ef855518aa 0x30ba067c5c70f9a 0x131c4d448619846 0x33c3108861171e) (w 0x1f342ee85df0aaa 0x315409e81410272 0x171c3f485e7092a 0x218632d8992819f)) (q (w 0x315409e846b019d 0x11ae29b8634819f 0xfd468483d30909 0xaa41a28c2f0736) (w 0x36142ef81e7004a 0x10bc067811100d2 0x1f3462a8143027a 0x33e0b480d50b8e)))) (q (q (q (w 0x10be00680111169 0x121662a814313dd 0x1f744d4c42d15d1 0x21dc421841093d3) (w 0x2f5c1cd88b70702 0x35cc12688530d1a 0x31540a081390962 0x2eac3f485e7092a)) (q (w 0x44c2ee86270bbe 0x5e2550c5c70f9a 0x18945508bad0ce2 0x121408985dd0bbe) (w 0x179c09c8141092a 0x171c3f487cd18aa 0x2a8641c8a08890b 0x33e06a8485019d))) (q (q (w 0x35620082510735 0x27aa242c6f512c9 0x33c5fa4965907e 0xba6174839a819f) (w 0x2040188d03122d 0x28140148187039a 0x2c3c115812b0fbe 0x28bc51489751476)) (q (w 0xc60a48a0a8053 0x25744a28dc712d1 0x4ac38d4ad3929a 0x91438dc97b14e2) (w 0x1cb40f388c9066e 0x1c5c16983db08e6 0x215c48283df0712 0x1a0c3d480eb10a6))))) (q (q (q (q (w 0x1f7c68984d287b7 0x17d40a3872307bf 0x294420870d07b6 0x179c02385550c36) (w 0x2a6a1edcad30fd2 0xf6c391c98116b6 0xcdc38d43db8c36 0x11cc38681e70e46)) (q (w 0x92444f84130e96 0xe1402282a3048a 0x28413e87a9076e 0x214c2fa88b70d06) (w 0x29401483db0292 0x179c023861b026a 0xa6569868b0fd2 0x16a41edc00d1169))) (q (q (w 0x8ac4e4867f186a 0x2f1450489710c02 0x1884569802913fa 0x14c4305860d0c46) (w 0x315406785c70f9a 0x12a4258868b0c36 0x196c4a34029809a 0x251a386c1470827)) (q (w 0x2fcc22f894f1b4a 0x13444b087f30ec6 0x2e5438688570a72 0x11c05287df15d2) (w 0x1342e387e90bce 0x1c3441d89688e1b 0x33c4a6895112ba 0x12c42aa861b18aa)))) (q (q (q (w 0x1f342ee85df0052 0x196c4ce471b8b8e 0x79c14d84728e47 0x1cb419b8c751192) (w 0x1c8c4208a6d0ea2 0xb641fc83e3142e 0x230c3d48de905a6 0x51c26b86350d06)) (q (w 0x23fc485814901d6 0x22ac42b88d511da 0x1fa429c88dd113a 0x17742aa861b014a) (w 0x177c25484b1008e 0x146a45ac7cd0b8e 0x180445bc6f50b6e 0x2f1c5108a1b11ab))) (q (q (w 0x2d6e251884114db 0x2fd64018b7312e5 0x179c2628b5b1415 0x2d6e34585c70fd2) (w 0x88428d86f5134d 0x308e30083370b6e 0x308c627c65b18dd 0x14044208ca18e46)) (q (w 0x325a66dc4a90946 0x369466d4cf38cb6 0x1344262861b16b6 0x177c014871b116a) (w 0x179c62a87cd0bba 0x2e525adc5c70fd2 0x21044138a9919fe 0x336e02687df1006)))))) (q (q (q (q (q (w 0x1fcc50b8da51346 0x2d6c5178a9b1526 0x179c62a88b509a2 0x177c014861b0fd2) (w 0x1c6c2e387cd0bba 0x22dc4208a06916b 0x2d6e26284d11402 0x14e442b8147185d)) (q (w 0x2f144f8860116b6 0x128c05288b513fa 0x1fa42f380470aaa 0xa4258868b18aa) (w 0x171c3e685dd0bbe 0x20443d448b58e36 0x134429c885701d6 0x282a5adc0470d06))) (q (q (w 0x203c72e4d039076 0x28a46118a389a27 0x13446898ca09847 0x36940a488570a72) (w 0x128c30d80a51a06 0x179c02384c50aaa 0x12c462a85c70fd2 0x294a698c0290952)) (q (w 0x16c428f851b0306 0x36944d186611be2 0x1b043d787c1142e 0x344c54c86f50eaa) (w 0xac454985730fe6 0x299c4c0812b16b6 0x22d46258d3113fa 0x128c05280290e36)))) (q (q (q (w 0x11c26285dd0aaa 0x1a2c62a87e90bce 0x171c2ef84a90962 0x38444b440298f9a) (w 0x20448c471b929a 0x6240c68125116b 0x15f464f86011ca2 0x2a6a0c6c3cb046a)) (q (w 0x4d40c6857d95ee 0xf6a0c6c68b18aa 0x30d44e48b430c9e 0x2f145048b5f0c02) (w 0x33c38d818d13fa 0x63602684630d16 0x253c1edcda50825 0x10946674a5392ba))) (q (q (w 0x333e1e58b5b8256 0x3694689c65b12d5 0x34c611a8ccf12e6 0x34c44c08b6516b5) (w 0x247a5adc4630796 0x264c0068013029e 0x16bc32d8b430c9e 0x2d7c30086570cfe)) (q (w 0x294c5ad89fd178a 0xa4231818d1896 0x177430d8c55019e 0x1f342e385df0d16) (w 0x8942fa4029809a 0x1ea4075800705ba 0x1c5429985370e26 0x29425884a90052))))) (q (q (q (q (w 0x1f342ee85df0aaa 0x171c3f485e7008e 0x1acc3d4402998aa 0x22144488ab285bb) (w 0x1e42359c89d11ba 0x2aca698c7310df6 0x222c44a88570292 0x193c7184d3f8a72)) (q (w 0xc60188b8e9a83 0x356e3d483b915fd 0x215c42981e51112 0x171c3068a0b0292) (w 0x131c27d84cb1a7e 0xc602385550062 0x79444288951565 0x10cc4b94d3f847a))) (q (q (w 0x13445cc862315d2 0x35ae3ef85550c36 0x200422882d91a01 0x1ea45fa83550402) (w 0x2acc002853100ee 0x3ac2e38d6b09ae 0x51c5118c2f119a 0x2940238b8f0292)) (q (w 0x2314468888d1176 0x12d4467885f1116 0x2e3c0a48a170aaa 0x11460238555014a) (w 0x34fc3d4860d0d65 0x356a359c6b701d6 0x20060f288890c1a 0x52442b88530a72)))) (q (q (q (w 0x131c27d84cb0d66 0x2942e3803108a2 0x282a018c0470aaa 0x11465178501029e) (w 0x281a42fcaa71445 0x22ee50489ff15a2 0x77a42fc62310bd 0x2c40f68c190882)) (q (w 0x21cc434863502a6 0x237429c8b3111da 0x77a058c0a5113a 0x54c0f68441032a) (w 0x23bc44b87970c6a 0x134453e888f1126 0x11c42f80b10af6 0xd3c1aa82a50632))) (q (q (w 0x3282058c2a906ae 0x1bc4713415386ae 0x299c5498a990f2f 0x9f40a9885f9522) (w 0xd5c45d80b11b4a 0xaa4152827508a2 0x4255801d004a 0x186c62a87cd0062)) (q (w 0x179c26285550946 0xa92018c5c70fd2 0x132c13e8b8f004a 0x397461140b1975a) (w 0x381a0a9ca2f098a 0x2e1a228c4ab098e 0x20ec0a948698c02 0x36940a480b108a2))))))))) (q (q (q (q (q (q (q (q (w 0xc440786211a06 0x1554251861b014a 0x11c3e685dd0bbe 0x31542e387e90bce) (w 0xc6067802914a6 0x114442b88531001 0x2c45d685c70956 0x54e2aa80470292)) (q (w 0x186c400caf313dd 0x224e213848e90e7 0x8d44498b3f135d 0x23be2be88d18796) (w 0xaa41a28aa7985e 0x54c5d68b8f004a 0x1f344398da50292 0x11c2aa861b014a))) (q (q (w 0x31542e387e90bce 0x15a4212815c90e7 0xf2c4b98b650256 0x5764f7804d08c6) (w 0x8d42478c570919 0x317a2b4c04d0796 0x2a4c559c6f10d0e 0x13145ad856914ce)) (q (w 0x15a62e387e90bce 0xd1413a8b5b985e 0x2e3c01282a9054a 0x36940a481530162) (w 0x186c05287cd02ba 0x1fa42f380470aaa 0x5725c3cc550b8e 0x312c5c38bad0292)))) (q (q (q (w 0x294529803110e6 0x177c2aa861b019e 0x179c02387cd0bba 0xa462a85c70fd2) (w 0x2b4441d8ab08063 0x177430d8841155a 0x2d42439c5c70f9a 0x224c1d68489100e)) (q (w 0x326c5588427167a 0x8d41e58769130e 0x1f841be8873146a 0x2a545018a9f0f52) (w 0xc438a871312c6 0x177430d80cf0052 0x1342e387e90f9a 0x134413c8b308053))) (q (q (w 0x21ce1ee87a88063 0x189c30d88431a8d 0x210c4f84b518c52 0x1aca5a8cb51170f) (w 0x12ac26384fb02a6 0x11c2aa85c7156e 0x29bc5598aa882a7 0x1e5c55546b39546)) (q (w 0x8a4667479794e2 0x363c1e58035131a 0x35143be8bf2806b 0x27bc6d2899308b6) (w 0x382c21688270f56 0x28244b88a071006 0x1a2c38d883f006a 0x18a4313861b019e))))) (q (q (q (q (w 0x8c4493403596a2 0x19c424780cd0452 0x15d42bd82a9068a 0x2e3c1588025003e) (w 0x2bcc0a480b1175a 0x186c0528d8f0796 0x1fa42f380470aaa 0x189c30e8c550b8e)) (q (w 0x27a44b8401f8c52 0x1c6c00f8a0913fe 0x1f345a8803502a6 0x179c62a80cf014a) (w 0x189c30d85c70fd2 0x2eb4152401f8c52 0xecc1dc82450e9e 0x10cc1be80eb143a))) (q (q (w 0x261c3d487df0256 0x1c4c4b18a031562 0x189c314801f0e2a 0x179c2aa80470052) (w 0x1f3462a85dd0bbe 0x33c05285c70fd2 0x188c3188e06803f 0x6468d4029822e)) (q (w 0x6401082a8806b 0x3366d285008163 0x14120a9ca2f1416 0x2844158c4c711ca) (w 0x25cc510822b066e 0x18bc3108a1d142e 0xd5c13f894f1446 0x48400c80b106aa)))) (q (q (q (w 0x179c2ec861b014a 0x1da1d9c5c70fd2 0xa2402282a701a2 0x13440ef84470882) (w 0xa42ba857b098e 0x1c42e888f0e32 0x6c4438884b10a6 0xecc08b81b50372)) (q (w 0x11c07280a50f9a 0x31542e387e90bce 0xece209895c80ef 0x104e4d7865b1535) (w 0x249e38a87130f51 0x29ba559c3370e45 0x2acc4a08c6f10d2 0x389a579c1350456))) (q (q (w 0x2a645338b518dea 0xac45798a9317eb 0x104c3178621124e 0x9f41ef83b309a6) (w 0xd541ab82750772 0x6401080b1054a 0x3f405287cd0242 0x131462a85d90c36)) (q (w 0x36942e387e90bce 0x1c344ae42b180ee 0x8cc49443b392c6 0x1f454f43df8442) (w 0x2b4455984c70052 0x313c1ef85d90c36 0x11c072835506ae 0x92426881e489a7)))))) (q (q (q (q (q (w 0xa8c3d480291136 0xedc1dd88f9124e 0x171c239843f0886 0x18cc31181bb036a) (w 0x45c429884d10ae 0x2a4a0ddc04701ca 0xa42688cdb0fe6 0xecc2698a951346)) (q (w 0x18c43118da50c36 0x6ec02380e5022e 0x29462a85c70bce 0x18cc20987cd0fd2) (w 0x54c03b8da50562 0x306a03bc01f019e 0x393451881a30d0e 0x1c7c10b85350392))) (q (q (w 0x9f441589971466 0x200c3ef8a051b4a 0x254451d8a0b12ea 0x179c26280fd0f9a) (w 0xece13a85c70fd2 0x3322269c60114e1 0x176c02f84fb161e 0x171c3f485e70f9a)) (q (w 0xf2c11a83b49057 0x226a47cc94f142e 0x8d444943498692 0x2044ec49298796) (w 0x6240c282650c06 0x24a44d1821f190e 0xf2c1d7838d0756 0x281602687df084e)))) (q (q (q (w 0x2bce12382f30735 0x1a7452182ff0821 0x8c25486b69833 0x196431c842e8d6f) (w 0x2f140c68601186a 0x36944c9880f0d16 0x118c4a68b5f13de 0x10be02680cf13fa)) (q (w 0x1a9c34386fb1909 0x1bec28d46598d56 0x1cb228dc6010b6e 0x26fc1cd8c2385fe) (w 0x18045e34c4b849a 0x29f262bc235030e 0x216a643c4fb0996 0xbf41548ca181a2))) (q (q (w 0x104217ec0a505e6 0x224453e4ccf8c46 0xc6152889b0062 0x224655c8ab71731) (w 0x336e5e38ad11441 0x34064c5843515d1 0xd2c15383250eed 0x1d543438e249a37)) (q (w 0x2a945558d3f8dde 0x211466d8d5b9926 0x1cbc1c0889f1a36 0x1430686210f52) (w 0x13d4265845109ee 0x9341238bad171e 0x186c2e387e90f9a 0x241c42984c50aaa))))) (q (q (q (q (w 0x77a6b5c857124a 0xc8c19081b70366 0x1dcc5d3889f0822 0x26fc62588771082) (w 0x1e941c08819171e 0x35ac1d0839b190e 0x214c48388b3111e 0x21c442b884d1096)) (q (w 0x17742ef8555014a 0x1fa42f380470f9a 0x26920d9cc550b8e 0x2e9e54881b78cb6) (w 0x2e9c6b5c7dd15d1 0x9341fa88190826 0xe0c0a383a1073e 0x22bc66744138c36))) (q (q (w 0xc6423688510062 0xaa41c0881915e6 0x741d0839b054a 0x155405281b30496) (w 0x1fa42f38413008e 0x31542e385dd0bbe 0x12d20d9ca1d0f9a 0x23c444e88cb098e)) (q (w 0x104e2aa863511da 0x131c26588d90009 0x2314268823c915f 0x1ea445784b51732) (w 0x8f62aa8413102a 0x131c45788d902d9 0x33c0d9801e82db 0x216c0fb84728367)))) (q (q (q (w 0x11444d82a7088e 0x104e0528853109a 0x1ad4209844107d1 0x183c3d48e53000a) (w 0x41c42985c70c1a 0x91c126811b014a 0x2882462c399072e 0x356c4208a1916a6)) (q (w 0x132c72987a90ff2 0x13142e387e90f9a 0x337420948cb9076 0xcdc5514413814a) (w 0x2366548895f14d2 0x2a642dc86010cfd 0x16e64a08a6f12ce 0x29c2476cb5311b1))) (q (q (w 0x23b454d8969066e 0x11cc0f381f70b72 0x1ea435d87f90536 0x260c11588d891db) (w 0x16e246cca9112be 0x31e44b38a990466 0x2b4446c48f186aa 0x2e66115833691b3)) (q (w 0x2a6c4b4898d14e2 0x74423988f111b2 0x1d44476879d07d2 0x17d420982d90882) (w 0x231431a85271196 0x93412383970732 0x4642e387e90f9a 0x23cc083811b10e2))))))) (q (q (q (q (q (q (w 0x2940238d9f1222 0x2316420883b0c36 0x28643ee8ad11a01 0x389a465c04d1082) (w 0x31e65558ba78dde 0xc5c4658aa51926 0x11415182750512 0x23da465c83b0702)) (q (w 0xe743d483f70c1a 0x1f342658e531196 0x131408c85c70fd2 0x212c44788531b3e) (w 0x20ec30d81070236 0x333e4208a209197 0x20ec66788d91445 0x29408c88cb1082))) (q (q (w 0x308c52148cb8c36 0x23144658d070d3a 0x11c6cf89070f9a 0x210441d85d9014a) (w 0x2314296846a918b 0x367c47981191076 0x1dda235c0a5008e 0xb6428287530542)) (q (w 0x18d447b855b0aa2 0x1ea4408860d108a 0x171c26384cb1ca6 0x249448888f30232) (w 0x12150c3970bb2 0x204438e87a909a2 0x260a408c5c70c5e 0x282a462c95f18fa)))) (q (q (q (w 0x2fca465c973085a 0x232c4134c239b6e 0x288c3ee8c7d9006 0x2044667c845118a) (w 0x1fa43e683970542 0x41c429811901fa 0x2946cf89250236 0xd2c44d4d018c36)) (q (w 0x156c3974d5b86a6 0x33bc16887771ae7 0x21146ad82a30512 0x18bc31088dc99df) (w 0xe04439839c9b0b 0x29f427e8d8519de 0x171c26384cb1ca6 0x24944888907109a))) (q (q (w 0x46c425888f1b3e 0xd441a444fd820e 0x286c5d38a208693 0x28641a482a304ea) (w 0x1c742688a7d10b6 0xe04667862f106e 0x213426281190b8e 0x212c4478d9f124a)) (q (w 0x13f430d81070236 0x1f343f480a51a02 0x35ac511462f81fa 0x20441fa8845118a) (w 0x340427e862f073a 0x46407e87e90f9a 0x249408d810710a6 0x13f630d80a51b3e))))) (q (q (q (q (w 0x290c38f881b187d 0x287427e824d0d3a 0x1f3430d85d908d6 0x190c4c1446b808e) (w 0x10d44c244fd9522 0x1cc462686ab0d0e 0x3962317c04d0fba 0x1f74317898b086a)) (q (w 0x21042518cdb09fa 0x226c18b8aeb009a 0x23743d487f90ffe 0x131c2658e53094a) (w 0x171c3f487cd09ea 0xe5c12382450232 0xfa40e884728e3b 0x23b446c879d11e2))) (q (q (w 0x190c4bd41d18882 0x1bec35348d994ce 0x190c4c548ed8e62 0x13f446c88ed1532) (w 0x29c20e8c24503a2 0x25a45528c930a36 0xb643a881d11536 0x2e3c29385f50826)) (q (w 0x91c1cb83990e3a 0x21c426281190fd2 0x244408d8107109a 0x128c05280471b3e) (w 0x1f342e3846b0bb6 0x104a0e8c8411076 0xe041ca80450602 0x472209c0a510a6)))) (q (q (q (w 0xe74236840107ee 0x155c2ac85f50826 0x7446438b8f0a4e 0x11c425888f10e2) (w 0x176c05281070236 0x4763e685c708d6 0x2ac4556864315a1 0x47454a8987153e)) (q (w 0x476420883b0232 0x11cc44c81d70c25 0x216c14481f709a2 0x1cb415482a305a2) (w 0xe041ca8699008a 0x214c43887a10f4a 0x11c425888f120e 0x746126874f014a))) (q (q (w 0x216c71f832301a1 0xa8c6ee809b1136 0x11bc20083f70552 0x1d3c0e8839d08da) (w 0x47412684a9095e 0x235c08c883b1082 0x21344318d9f120e 0x29408d8107008e)) (q (w 0x1fa42f3846b0bb6 0x26e3e685c718aa 0x21143978d1b1135 0x23743d487fb0ffe) (w 0x13ec27b8e53094a 0xe5c12385c7098e 0x257c62b8a30823b 0x146c50b41d19522)))))) (q (q (q (q (q (w 0x179c26285e51262 0x171c2ed84a30fd2 0x2844510805f0f9a 0xc7c153805f03a2) (w 0x1e7444d8cdd0d76 0x4d4422881d0ffa 0x17d42ab8a1d109a 0x1f342ed8b8f0a4e)) (q (w 0x179c0528c55008e 0x1dda0e8c5c70fd2 0xc7e6ad889b0e96 0x31f450b864312e5) (w 0x23141caca230fba 0xe6408e81d1106e 0x41c42680fd048e 0x367c49289070236))) (q (q (w 0x11ac2ed80a5008e 0x171c62a87e90bce 0x46404d8a1d0f9a 0x7441fe8cdc8827) (w 0x2e3c29385f5143a 0x315402387cd0bb6 0x171c3f485e7014a 0x102c180446f908a)) (q (w 0x15642ab82a308de 0x212c4478c87171e 0x31543f485e7008e 0x1f342e385db014a) (w 0xd2442d4301908a 0x74423783fd054a 0x223c6438a1d109a 0x1f342ed80a51096)))) (q (q (q (w 0x1fa42f38c55008e 0x74618088450b8e 0x67422682151b85 0x74416982d106a2) (w 0x219c45e88710602 0x149c426888310f6 0x223c6438b8f0a56 0x1fa42f380471096)) (q (w 0x1f342e385db18aa 0x20dc1ca41d1814a 0x3f42098a1903a2 0x46c0238d9f124a) (w 0x179c23580a5020e 0x26c2e38c550fd2 0x315c50541d18232 0x254210ac94f142e))) (q (q (w 0x17c10a43019056 0x856126868b0552 0x1f3423585db03a2 0x179c04d80fd026a) (w 0x33c62a85c70fd2 0x216c15243518366 0x213444d83490632 0xff468f4395814a)) (q (w 0xd440b083950827 0x2494083811b108a 0x287405280471b3e 0x744254824d0136) (w 0x1fa42f3846b0bb6 0x171c06781b318aa 0x8542ed43518f9a 0x315409a87cd0b8e))))) (q (q (q (q (w 0x85606781b301fa 0x1b34237c85b14f9 0xd4410a877306b2 0x26c0e8824d0952) (w 0x212c447846b0bb6 0x41c62a85e7008e 0x171c3f487cd0236 0x26e0d980cf014a)) (q (w 0x74630d80771175 0x75e23981d70379 0x964682840705f2 0xfe466e421583da) (w 0x3440ec8473080e 0x29415482a310b6 0x6540de41d983da 0x17d40ec846d008a))) (q (q (w 0x2e3c293854f0ab2 0x222438c8215190e 0x214c00381ed111e 0x8c72d88711096) (w 0x2943e681d10bb6 0x20ec231809b019e 0x11c0d980e51082 0x31542e387e90bce)) (q (w 0x280421e8e6c83b3 0x281c2bd84d103be 0x1dc0d880291412 0x179c02380e5014a) (w 0x85662a85c70fd2 0xd4622084471135 0x2b4191885b054d 0xfe40d7889b03be)))) (q (q (q (w 0x21341a881ed08e6 0x65405a40ad814a 0x2b4236804506aa 0x8542ed8bbd095e) (w 0x1c0f688630e32 0x396c438884d10a6 0x2943e680210492 0x20ec231809b019e)) (q (w 0x11c0d980e51082 0x31542e387e90bce 0x1dc4f740b583b2 0x75a03bc4630136) (w 0x2b442d8407012e 0x7b407280a50552 0xd5438b846e815b 0x215c425888f015a))) (q (q (w 0x8c2578e5b10e2 0x1d3c03b85db177a 0x179c02381d9016a 0x20ec4208c5501ca) (w 0x2942e387e90f9a 0x1de04d81b3019e 0x6c4014857b03bd 0x146c50c40ad836a)) (q (w 0x253c50b8a111442 0x211440e87fb1cc6 0x29442b8925098a 0x1f342e385db0946) (w 0x132c27d86b6816b 0x23dc16e8776832b 0x149c295854f0bea 0x2d441b8195171e)))))))) (q (q (q (q (w 0xe2422680ad0bb6 0xb4c16882f705f6 0x222438c82591a0a 0x21344298007117a) (w 0x8472d887110ae 0x11c07280a50f9a 0x31542e387e90bce 0x6c64008a0a815b)) (q (w 0x54c30d815d14a5 0x75e47c89ee82bb 0x5740ecc6331446 0x282a0aec0fd02a6) (w 0x75e07e8a2303ae 0x6f420783ff1135 0x9e40f580d103aa 0x213415482a310b6))) (q (q (w 0xffc40e41d5814a 0x103c05a41ed8ffa 0x20dc052884d1136 0xe5205ac7cd03da) (w 0x7540f680b505a2 0x155c2ac85f503ae 0x2e3c38c85270a9e 0x65472d8871000e)) (q (w 0x2b40ae85db0046 0x11c07280a50f9a 0x31542e387e90bce 0x2940ec8e5a815b) (w 0x1fa42f3804701fa 0x2d60a98c550b8e 0x2d429a88170361 0x2d605687cd0c36)))) (q (q (q (w 0x3f406788f9085d 0x1f342ed8a0b0366 0x26c05685c7016a 0x57606781b300ee) (w 0x28a45198b0f116d 0x6c651789511472 0x281c5e288d51401 0x285a0eac4a313fa)) (q (w 0x75e4a784a314da 0x134434187850a71 0x574511883703ae 0x215c42980070e32) (w 0x2d42ed8023095e 0x131402380ad0d16 0x1f3462a80e50bce 0x33c05285c70fd2))) (q (q (w 0x1de03b809b0366 0x77a04dc527146d 0x77a056c3210646 0x2b4151831d0636) (w 0x2d665082a6815b 0x29466e83950545 0x17d440d809a82bb 0x176446085991486)) (w 0x367c479811b0232 0x367 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10779756650938334606390874889960962898313741484036),(2,222108194734179),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,50778721738441657239805972),(19,8412530502476195242009),(20,2150165700526935801809428260470790),(21,8892384591956030169248),(24,649855939588238367722630427534622787267645688717579976710),(25,344407298587406523326911545828852416290898),(26,468396903785209861),(34,14905446628855839596585),(38,235),(44,4353823444801282973703),(50,1112492474403037348),(51,139625333820366856),(59,50778721778975155612467241),(60,178283314408939000453610389508),(62,522476387627212868),(66,36875632109028402547367957),(77,12839492374438441771036),(78,12885696596),(80,495452590638030889),(82,67),(85,8412697195593711370340),(86,31433805488590665319440410),(87,35062686146509022329151556),(88,468400752277233669),(90,77829347495699242771270036842640642038270530188001284),(91,4353679326865300643865),(102,8301899572132213948471),(103,756661917842055193),(106,454899300049461268),(107,46857761528237877659098425386554589207),(108,1085495067438293168),(116,10404368998033204142103),(118,4280059002997256151059),(120,7969822190145161552008),(121,218259904036963),(122,175807434773135138068101242884),(123,2353021988747794063949504964796454),(124,3837386668332997222408),(132,144131132672245765),(142,89568546328601536769491036117595795390632279470053160454041305861293628235797),(144,26297272757313290570473476),(147,981897982156210240),(151,522468140417458244),(169,864743910852436032),(174,1182081070102033059738792870109124513931247620),(176,4612154448320146055213),(177,7083837972274886156308),(181,869283249305419806),(182,92798595819027197735463494554842470414254095250964530),(183,9335043396581295685780),(184,8781695141208057897161),(198,299480553923576012922224849093245048234036),(202,9500730840775140449233160685246802386970277462022),(204,981902380337037398),(210,16913006689),(213,310374907631947240924395466014091417723028),(216,4016402432051002484603970919071768),(217,9500886960967277662067069720304552266715359232006),(219,125359425880094),(221,723424706294741643866246568520873051636829461358372380693),(229,139102919237789),(232,2141100229414816514298436218050136039726940201),(234,37887014242676285096369693758555988020),(237,9335137997463043432629),(240,123160135041180),(242,224307217989731),(246,4612208495363965280285),(253,711647912471830561),(260,17613609726801645310645872814238875652),(261,1013416031648350367),(264,15100370974),(270,54710129053215347442876561),(273,463918594066292761),(274,1315884179831807271071589527514254725945016324),(286,5926295195463740730509714334062016273215951430443208492154884),(287,138554573168781),(288,8892371098750474723463),(289,9335065929974206136480),(298,5922750837791199965689772211765252),(299,10773348923201055662084),(300,10773348927599370608644),(319,1139510217969942556),(322,262460819745340580137078677510),(323,10847144907794660253702),(324,10847144912193109417990),(335,130307162087580),(336,167847391141956983462860739490097071865722101198737365064671862805),(344,2018359013884282933649172255340398156743639061),(345,995359295028215876),(348,8892402629996791070865),(363,56631627399206),(365,139102985756733),(367,307041168638452088749129302044),(370,3837377657284981858309),(372,9335151500555947638804),(373,35062686146501874832449572),(382,9500652770470268142757704431429170540243304103940),(384,3894618813731306306606403837689865),(389,1035945575865442438),(393,1067465272343003277),(399,65799077971065637204744964652176605225),(403,531454995955310607),(411,8892344074403931488409),(412,60480052568102),(415,8633945522391370424465),(420,14610298719827592028177),(424,14610298723676822274079),(432,1085496166010273969),(437,9261364504478491115668),(443,1139548161256030396),(444,33854018603818425759678508),(445,531472590490230809),(458,1182081064950990600054872032084091945642672132),(461,32988905898004),(465,1139543212245614780),(466,50583374045204),(469,846777897163456660),(473,164641084466987113344224408870590099723768804732477445),(474,9334921797192333394068),(478,34088551759894),(482,711616573504430103),(483,74357830308926942525276326),(490,9076883582632884445361),(493,8301719428147119054872),(495,1013398437112299536),(496,1139544860976062652),(498,1000283360394115144864397418514),(514,3394583752918373408805),(521,563013729055580196),(526,1053946228801650845),(535,344397826600637744066667455825796590510132),(536,1139543211641315501),(538,1139539361270186141),(541,1135011022027219100),(552,144294679154210597108698960016868626284550),(553,1053948428495978655),(555,9335097462319832539309),(562,56631627014151),(563,1085473625686139025),(567,26856252363552834808873769752495846066431578914820),(570,108308070047764),(572,8302025743848535761041),(578,596756922297747833273812451464),(584,80273342496835),(588,1139543212245352635),(589,108311694327940),(590,109411205955716),(591,116008275722372),(592,124804368744580),(595,4169432590550513066057),(601,3837377671030823256069),(602,11953940561512800755716),(607,112163609419908),(608,125357748953220),(609,125358017388676),(617,9298172442373052661832),(618,12027664488512367419398),(619,12027736546106405347334),(620,1085494518957662409),(621,8892362091551219982469),(631,963883583378350214),(632,1035941177416278150),(633,1080995317645164718),(640,123707943551006),(644,4353895506245625225257),(645,1182079702824601934320332160512943456423944196),(647,157907635467454916623832840581034119577604),(648,131957302001805),(649,463904850171043881),(652,3800308532600386084889),(660,68009493773195773224362132),(663,1085495069048963248),(666,35062833733974056664997893),(668,15053020595190753755202),(670,112709740839044),(672,8486317493615514615836),(673,113809252466820),(674,4549522180959663716974581976554782967875518470),(675,120406322233476),(676,860279345967980597),(677,8892371076208741654664),(681,3837386668332527419400),(692,20097799781605253404956396095048847541486846803996),(699,4353900032388126875727),(702,8265132243054920433760),(713,123314344747336099095494722),(718,76473191982101192137539732),(719,119989023840511190087385094),(721,4169432575156343152648),(724,8634089656273023344775),(732,594277715680523896082900647952),(736,137454927274174),(744,74357940935341591244529842),(752,414377900465750036),(753,50583239688212),(756,5839044630),(759,139104060407996),(761,247715573369307155),(762,252563344724350999821138575364),(776,1270082716897075218),(783,463926292258414633),(789,1085494517548261552),(790,85770296369245),(791,5132068672589745430764466371084316),(795,35062686146509021792321613),(806,554661821920362761248994148500),(809,9076870067985174806567),(812,40546342516531330953945128891612454964),(815,1139543210634780829),(818,8301904132363334844569),(823,1085494517548261569),(826,604186074354943536044875022504),(834,8449455565305607004329),(836,15436906723),(851,1062977070777794724),(854,8560329680133324923046),(857,72542854835190057105391688),(867,1071984270166769830),(885,743157714217508914),(898,109409326522450),(902,23112503773608296846218401002449464067667806838788),(903,927837191354343567),(907,67793143096009265356912377650185904169),(908,990387699020109406824298872850),(909,869278299288141848),(913,123708480487454),(915,531472590288904211),(916,1031423831812808851),(917,4612235513113438691357),(918,13429788193594314162220),(919,13429788191944442740780),(929,1080994217999302828),(930,1135039063399170220),(931,623994626362167588914137006252),(934,1648379043718676558),(935,522476387627212836),(936,1648379043718479918),(937,1648378493358686254),(944,8523364151435908554902),(948,9002880402216092672153),(969,3726625148993387438100),(971,623994626029964029709916094536),(972,72846340934460285912645768),(973,531454996156563478),(995,7969822193993922060423),(1010,35667591764660558150385714),(1030,3726571104149598183449),(1032,2501335042803106682970671850072061340418643208800081166340),(1044,382838957366747161),(1046,7969862734086948462728),(1048,554661822510726125602110357640),(1059,1751936540138848260),(1060,4280081520999218257940),(1061,1769950938648330244),(1062,1787965337157812228),(1063,869298094524981415),(1064,1751958533056086060),(1065,1823994134176776196),(1066,139104060145843),(1067,1842008532686258180),(1068,7748447747163028619411),(1069,178283313818643190094904737796),(1071,554656985552744779010596929608),(1072,123707138146334),(1074,9500875786090858470990399611101419866932400668676),(1076,68009493660596985775947921),(1078,9076883578782177681577),(1079,8634058124478226432072),(1080,163424406791147737239764647940),(1081,35667591764654508822978610),(1083,4280113054993776877613),(1084,3186971),(1086,391848905400533023),(1087,3350811),(1091,3252517),(1093,3350821),(1094,3186983),(1096,17614360279954523336149300032832028676),(1097,9334921797192333525152),(1098,3350823),(1099,1769972931565568044),(1101,1783483730447679532),(1102,14352044320389790793794),(1103,1819512527466643500),(1104,1842030525603495980),(1105,76473782548158315616444590),(1108,3350833),(1109,14499618272979467206722),(1110,2515281263158786803703400460992540),(1111,2150183035919168982243682177048642),(1112,8634058124478226407589),(1114,76169742915970285777748092),(1116,3350845),(1117,8117378108542367334452),(1119,32038895686789422668677150),(1120,3984965149812410720297),(1121,105559559241758),(1122,8412381892485524455448),(1123,4280131071041889673284),(1124,59380540940324),(1125,1139514613868970012),(1126,3318085),(1128,68009198611783642810122270),(1133,37480722203630075017445425),(1134,14610298737421724516418),(1135,9298244508218461790415),(1136,1139511872942645421),(1137,8113270886258002708545983775981618),(1138,2271892347914856037619194541916176),(1140,3318097),(1142,9335137994714801275044),(1143,544751954634877799151530934302),(1146,7121298999746523029657),(1147,1837536825943212090),(1149,3187055),(1150,522470889196527684),(1152,80273342496875),(1156,756685010740740136),(1158,309520072507491574996653285412),(1159,1026900988382969956),(1161,900800198816596040),(1162,80273342496852),(1163,864771401797632064),(1164,1134987379439861884),(1165,1080944183911415920),(1166,963850593599782998),(1167,80273342496822),(1171,531488534885449778),(1172,9335065917328211706009),(1173,76473634974205726409867453),(1178,981897982155816976),(1183,137454927143102),(1188,382843355748802580),(1193,65289410679057909309161607),(1194,684627416702812184),(1202,131952670416936),(1206,3726625152843020312601),(1212,76473192036146037067686053),(1220,123706332741662),(1223,626428188391663516322424594473),(1228,8449478083853298245780),(1229,711649014467035166),(1236,1139544860908855453),(1237,4353900032387388465159),(1240,3984965149814021595204),(1241,563007134804648013),(1242,76473671809121789301661864),(1243,4612194981816908292169),(1244,47834460635158),(1245,1035908187637710950),(1246,391858251249369095),(1247,3984965149811403989012),(1248,47832447107094),(1249,90713736257556),(1250,626470506366951372618804306077),(1251,65289410611503914898604180),(1252,1013430876934627488),(1253,32989040254996),(1254,76473634974205726409818293),(1255,70126110225834137407889544),(1259,7969880750134456926341),(1260,1008886589873487968),(1268,1139536614571647133),(1274,810728206269186100),(1282,42041176280252711489491018236413345822),(1286,126459138875433),(1287,126457260343401),(1295,1080963422814216220),(1299,391848905400557599),(1310,65289410679062857581273238),(1311,463926291520200745),(1313,3837377668281373466665),(1315,626470203840285489743847989396),(1317,125357748199465),(1318,40546078795680418987359757708767182996),(1319,19275956037725488262696618093675855876),(1320,71637415128356456089854150),(1321,684599925757616152),(1322,90713400713236),(1323,32988906012692),(1324,131956495745054),(1326,5132046386041928847735396098187420),(1328,5111763976437244051550882002862228),(1342,727940178934492589958258294790),(1349,9076843046387410583591),(1355,4538430527368699109414),(1360,138550545489972),(1363,544751954450306759678207885342),(1367,3800421128089568092191),(1369,72846082657494466294251550),(1371,56630687973449),(1372,56630687973455),(1373,131956831232054),(1374,64877025206294),(1375,128655814025388),(1376,35667149065308140458000406),(1377,56630687899670),(1378,382835107532316694),(1379,391843406298685460),(1380,3800484172986658922532),(1381,4353900032388126728239),(1382,531458844581601302),(1383,391847256133115935),(1384,139104396026076),(1385,5608368697541545656344),(1386,981888633220071579),(1387,212949263467218831024366600196),(1388,4279914870218672021529),(1389,8744567407048492089396),(1390,1067421288924741716),(1391,1139546511787262172),(1392,9297884160865784561694),(1393,68010047175512486482985096),(1394,833265447134036008),(1395,4353927054535982620742),(1396,139104597278908),(1398,8560262138234817019975),(1399,869283249036984350),(1400,7121159369465303056526),(1401,238717721305751572),(1402,139102986404021),(1403,139102986444981),(1404,977365238222061640),(1405,977365238222078024),(1406,64987179143083960426365063),(1407,722988418703555085364703068164),(1408,8597047484457519939624),(1409,76473561187228334476247236),(1410,833250047998476328),(1411,833201119059836952),(1412,10404369007379187195922),(1413,382823562458898454),(1414,833265441161150488),(1415,8006751703237483102272),(1416,8006598580850152505374),(1417,139104597409980),(1418,2393611554060575379292269522067497),(1419,1026943867390058592),(1420,7121168378863580069916),(1421,57429843203460139597349006),(1422,9113790554088039424148),(1423,1053948428160475305),(1424,6825997952931338715164),(1425,106115691282516),(1426,8892199941622327484576),(1427,1010195948648322625541547638834),(1428,8006589573650897764380),(1429,382836208453320729),(1430,833250047998459944),(1431,139104663273524),(1432,262470492037476332793191841836),(1433,626473226745224938660776386736),(1434,8892199942722308997289),(1435,968384434159108228),(1436,1085497268139065519),(1437,9335137996365947601071),(1438,1139548159443738805),(1439,869295894964723865),(1440,9076901584935490994326),(1441,128657961615495),(1442,4280099517803394138117),(1443,1139548159443640477),(1444,76473561155696537263022254),(1445,30240126828564),(1446,833250047327371304),(1447,70126110225834137407783044),(1448,1085494517279801510),(1449,1139548160853319900),(1450,1139543210634739869),(1451,522465391235596308),(1452,1080989265095893016),(1453,164641175755147483528763972383195867560720791666671644),(1454,382851052867067924),(1455,6641553030194527731764),(1456,7895931627206777421888),(1457,72846340790327503502999688),(1458,725165861937872960),(1459,725165861937872926),(1460,139102986403949),(1461,47834460618772),(1462,9335137999664684245200),(1463,522464290582978580),(1464,8523301086745796616327),(1465,1139548159779184797),(1466,8892402627796627202245),(1467,70730462455180858096132256),(1468,139104060407987),(1469,8560158544446727987336),(1470,9335137996364538290345),(1471,9335097462319832735908),(1472,72846562187285185305059464),(1473,72845197092194933510815880),(1474,9334921797191997825177),(1475,105565196656692),(1476,31435871794169839217975337),(1477,522463190534496276),(1478,1315888263552517321281495897825792200317911044),(1479,247610980104290664207699984388),(1480,5111771407403575510474127448834244),(1481,623994324093810174514053849224),(1482,1139539361270243502),(1483,522450545815232548),(1484,8892344074403931463833),(1485,76473561146694288360972484),(1486,9335097462319832473764),(1487,531458844581601318),(1488,626473226745202354682075955220),(1489,4949492321115697447244426442874962),(1490,3837377660034230853670),(1492,4280059003001081602077),(1493,436895898602479645),(1494,247610980067397176060280905734),(1495,8412616123095850721344),(1496,3837161484502867968005),(1497,869299193499615293),(1498,623994626362167588914137268428),(1499,16845750444),(1500,47833453879321),(1501,8633945522391034880157),(1502,454914145604223049),(1503,810733700538114069),(1504,8412616103304641421340),(1505,4280059002999135305748),(1506,8412616116498780954676),(1507,1026930671908069430),(1508,8634116660276118233255),(1509,62871263824369476659413128),(1510,9003056068993059692581),(1511,8560329707622726180999),(1512,35667149065299893718212646),(1513,1053948428361834670),(1514,139101979844796),(1515,382835108740366361),(1516,4501419935184131186747),(1517,9334921799939567894556),(1518,463926292795432998),(1519,864776896871931929),(1520,328785314934104084),(1521,623968932482111630255734800404),(1522,139103590424749),(1523,391858252256043033),(1524,382843355748802585),(1525,34088551882790),(1526,247720521641435143),(1527,47834460512281),(1528,391848905400434719),(1529,139104731644094),(1530,69823731115893849919848520),(1531,238708374114467845),(1532,4353900032387388612646),(1533,138549740183592),(1534,436896998315434013),(1535,4280027464057848479773),(1536,562996686222671901),(1537,144296507045528899218114112860379381407750),(1538,671100122327326802),(1539,9335137996365679403184),(1540,3837359656632179695633),(1541,72846082639502610793832584),(1542,1085498367650930864),(1543,70729281746453355025399953),(1544,76473192198282221259759776),(1545,8633945524590595014801),(1546,1867893),(1547,4612208482718910226452),(1548,3523686540697746801405023287737763741789618204),(1549,8523413684433733386406),(1550,594283459296003503592200994960),(1551,3837377677628094578708),(1552,70729281750956954652770452),(1553,9335160518762198188206),(1554,869298644079460476),(1555,1053948428361777309),(1556,454910297112084500),(1557,73752887558569537844977832),(1558,70730462351584870983385245),(1559,98962489376798),(1560,64987179224159199817810068),(1561,531458295094239270),(1562,9335065929974206242976),(1563,292763115253374996),(1564,1319612968828518444),(1565,6936804533563037032601),(1566,626454486181141341105216438340),(1568,846777897163235461),(1569,66497856896837421320347796),(1570,35667370430758769629257801),(1571,2064501),(1572,3837251556495415607313),(1573,7383104138712711135507270292807700),(1574,1139548160853319868),(1575,1080987613143949335),(1576,463918595878494230),(1577,846777897163456533),(1578,5839167510),(1580,8486511172589284270176),(1581,1071983718196297894),(1582,1022420481855627428),(1583,1044962122311188646),(1584,1022418282630906004),(1585,1126035159524974767),(1586,391843405828882440),(1587,8892402626148500578480),(1588,3837283095438514528273),(1589,1026940575633997924),(1590,131956697014313),(1591,1080950779504418839),(1592,9335151512112565330020),(1593,8449437547608159715461),(1594,4353927054535982620710),(1595,117658348609669),(1596,76171218997798343470448742),(1597,8486367012868504215616),(1599,9335115476717939490980),(1600,8892199941622528737425),(1601,1080943081043664937),(1602,8486403092793753395252),(1604,70730462351584870983368863),(1605,85772108734599),(1606,1139539361538744494),(1607,562996688168853533),(1608,9076870068535266418886),(1609,16913399873),(1610,131954817966121),(1611,1134993975838171159),(1612,73751411787513494880100505),(1613,562996688168656916),(1614,1035914782559625239),(1615,9298185943824139460677),(1617,1085497268139516080),(1618,1085497268071956649),(1619,119990241420206645228781572),(1620,72542190536230620440829983),(1621,1080989266974941236),(1622,131956697014326),(1623,1026930676807311390),(1624,131956697792617),(1625,125357748199478),(1626,125357748199508),(1627,1135039062794535017),(1628,131956697014356),(1629,131956831232101),(1630,15302295669),(1631,1026930678283706420),(1632,1135032463845720169),(1633,8892371100948759969961),(1634,454896551270432809),(1635,869295894964854944),(1636,534838459649385103805704233045),(1637,626468390451434468412533047456),(1638,3837386691973973729321),(1640,262468981064678267941168398340),(1641,436895895045480456),(1642,465521072037195040879723323460),(1643,1080994217999442085),(1644,604184865318294815096062640276),(1646,2150190453584585897409895756611588),(1647,1080983771162443888),(1648,14647012062339038109700),(1649,9261373529272213880982),(1650,1031430430090764457),(1651,125359158239364),(1652,8560262142083443769477),(1653,1035941177416278159),(1654,531472588476825619),(1656,4543789644264917375442987407564885),(1657,1135030809477701655),(1658,139104060186805),(1659,1126035162947633327),(1660,531458844581347347),(1661,531458844581371923),(1662,860252403705200662),(1663,1126035162947510431),(1665,12885925942),(1666,10773348927599706152964),(1667,4280113054993441464356),(1668,106115690315806),(1669,247715573772001300),(1670,302093037177446991626880196658),(1671,1139544860908814523),(1672,247715573772001288),(1673,123705527353372),(1674,7895918079571503816727),(1675,9335178535360200810684),(1676,831924723608170158329017245737),(1678,65289927187903518518485139),(1680,47832447107097),(1681,1008927826928844958),(1682,1139545961829621919),(1683,3726625148993857298457),(1684,869298093987987615),(1685,4353724365611158724633),(1686,72240106916522971331068040),(1687,328785314934104086),(1688,9335137994715271078064),(1689,4353710854812276613145),(1690,1753207),(1691,463906499438460975),(1692,4353895502396998729735),(1693,144296838723706290810476723457673614475268),(1694,869298093987987519),(1695,132506655170758),(1696,1013423179547475992),(1697,16913399905),(1698,869298093987979421),(1699,8117432183074782183452),(1700,292764214899236889),(1701,307042983687519092713074475052),(1702,711654512695975969),(1703,454914145603756037),(1704,9335043399330074755220),(1705,157906472250942118679331564756369712275462),(1706,1013427577728630870),(1707,277330607695589446404865884176),(1708,126458200121478),(1709,14610330271413866733609),(1710,65289410679069454651039877),(1711,13429788193594314162225),(1712,25390246441303524251942918),(1713,9335178535359395365025),(1714,307042983687456031321362907180),(1715,626462345010679638975304089672),(1716,1139542110049312935),(1717,139103590645948),(1718,30239858483222),(1719,1085496168560468145),(1720,4353679326866038972454),(1721,13429788191944442880044),(1722,4612208491515607687241),(1723,2353021987840693798823959604543492),(1724,1085497268072218800),(1725,118210385412126),(1726,4353900032388126400519),(1727,4353900032388327940143),(1728,990891432146198592),(1729,9334921795542864658580),(1730,119688268305299409180672066),(1731,4280131071041889673252),(1734,58337460013472183867310204),(1735,869298644079050780),(1736,1315888263552030488972578404796024352996900868),(1737,3837377677628094857224),(1739,138552894521374),(1740,16912228436),(1741,8892375604549595537584),(1742,1080989266169634856),(1743,15089819494550180372486),(1744,7785431306752970793092),(1745,252559716987521837668862312452),(1746,47834460512287),(1747,126459138875446),(1748,262463237744553761983627837444),(1749,10134151253),(1750,81919790997589),(1751,73753367372096930460377261),(1752,1080956276592681000),(1753,9003074085041173471396),(1756,4280059003001081602073),(1757,307042983687519092713074475045),(1758,1315885541293744161047765250776621665101193220),(1759,8892393620598513279152),(1760,454914145604149268),(1762,8412679160296561352741),(1763,139103321890973),(1764,247720521574326289),(1765,34088551882774),(1766,119860593524820),(1767,238707824627228694),(1768,436895897662758932),(1769,4353710854812477939737),(1770,4381478367606713826228097866858628),(1771,76473450290564717798989977),(1772,9298059812248247607377),(1773,3837377666631099293704),(1774,7383104138712711144528213442920489),(1775,74357719601440902302261449),(1776,1044962122311262409),(1777,247607956756593339174915981316),(1778,8449455562006065258644),(1779,184665178586120209),(1781,1139544861244358813),(1782,968373436022988947),(1783,8892402629995650343087),(1784,1008926177124515936),(1786,9335137999664684048585),(1787,9003056070092773687460),(1788,382841706011574301),(1789,382841706145816605),(1790,8781695141207319584934),(1791,8449437547607555735699),(1792,1139544861244301469),(1793,8043649699386536173714),(1794,328801260268757000),(1796,8892199939422498840729),(1797,1139540462862344349),(1798,6789194545579405934629),(1799,562982942461566996),(1800,1139516820744765464),(1801,4612208471721847963684),(1802,70124818773587398310961287),(1803,36876591452319023630835765),(1804,131951596675096),(1805,591805464962424588981524570308),(1806,1139543212245295261),(1807,8892393620597305114799),(1808,1049465172316979241),(1809,7121298999746992775313),(1810,1071984270166999238),(1811,1085495069048881318),(1812,887308094182588581),(1814,35667370430758766541848598),(1815,7121303483549437304856),(1816,981897982155882520),(1817,131956831232073),(1818,47832917008406),(1819,76473782561669116780339374),(1820,1080925486777049109),(1821,35062686146509021791985669),(1822,76473561164705936614850716),(1823,12027736547755672788998),(1824,623994626214584628575450038444),(1825,4280099517803394310164),(1826,8560118009301034123397),(1827,702607724915138581),(1829,85765463941141),(1830,8744747577974843482260),(1831,589330189420618157237992784041),(1832,65289410719601851297374341),(1833,2028486098790218399601680219283477),(1834,391830761847857172),(1838,16913006705),(1839,562997787881611289),(1840,17614096571487847391846150224063021060),(1841,20771337597365468860754538394114605085),(1842,139104194715838),(1844,1139544862318239932),(1845,70126220951342272520454278),(1846,139104396042430),(1847,5132068673496845767988289310523564),(1848,391847256133115929),(1849,9002961468658854166676),(1850,130305551278212),(1851,414377899526103069),(1852,851216067862069280),(1853,1139540463197888669),(1857,8560329705973257404550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969571 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77a05ac0a50169 0x216c194832b03d6 0x17d466e82a718ea 0x213444d8531032e) (w 0x1ffc3d441d7814a 0x14e444a828883b3 0x281a0f5c4c70996 0x143f24215866e)) (q (w 0x177c126855508a2 0xdfc4938b4b0bba 0x132c3e687e90b8e 0x2e7c14e850484f3) (w 0x23dc31a843f0aa2 0x93472987a90c1a 0x1764479837f0b8e 0xa8c13b889a85bb))) (q (q (w 0x11b420083f7063b 0xcb2191c37f073a 0x1142218277064e 0x129422887ff0006) (w 0xb7472985db0f52 0x131c265874d04f2 0x1f343f485c7124e 0x37e442b891110a6)) (q (w 0xb76123824d06fe 0x17742ef8555171d 0xcae13e8d90864f 0x17d4293809b0a1d) (w 0xb74193832b0713 0x37e4191824d048e 0xdfc493883b1082 0x21343e687e90b8e)))) (q (q (q (w 0xa8216ec85711e6 0xf7447b42a1849a 0x1fcc54543238c1a 0x30643858aab1866) (w 0x1a04729868b131e 0xa841ce83230f52 0x17646c288450ed6 0xdfc49384c5014a)) (q (w 0x24943e687e90b8e 0x132c26384f51166 0xf7444d42a18232 0xe743d4827705e6) (w 0x47400282a50552 0xa842ed8bbd09f6 0xdfc49384cb04f2 0x21343e687e90b8e))) (q (q (w 0x215c492890710a6 0xc9a08ec0a505ba 0x9e63e68b4b049a 0x8d40c3865b1621) (w 0x25a46468d6a8543 0x10b424442f3809a 0x25a44a283d3045e 0x27a44c042a18542)) (q (w 0x3e402f82a11536 0x1fa4284843d0722 0xf4c5dd89468543 0x26ba1ffc04d128a) (w 0x8d4245865b17b6 0x87c216848a881f 0x103c4d18a9b1302 0xa841a2844187fe))))) (q (q (q (q (w 0x17d4284843d1186 0x2044422809b118a 0xdfc49383910c36 0x23cc42987cd0fd2) (w 0x3f416e8857124a 0x29408e82790232 0xa8612685c7019e 0x111e3ee88210d55)) (q (w 0x2d41a284411185 0x211418f82d90166 0x215c49287e9124e 0x2134441820f10ce) (w 0xa18fc43d014a 0x1e743fe86bb0652 0x9f4284831f103a 0x153c2ab85590bea))) (q (q (w 0xa842ed8b8f0a4e 0x4d412682470732 0xdfc4938391029e 0x46416e87cd0fd2) (w 0x5240a8811d04f2 0xe2e380cf014a 0xa866198d5b0545 0x2114150827d0711)) (q (w 0x215c49288f3109a 0x1ea40ae80048543 0xa8440983fd0816 0x294429837f124e) (w 0x26bc523896a82bb 0x25aa150c48b08b6 0xc7e22d89af0c86 0xa8418f845b1345)))) (q (q (q (w 0xd141ff8aef0916 0xf743d4868d0eee 0x211446184110ed6 0xc72150c68b07ea) (w 0xbf415083fd072a 0x17d471f85790af6 0x5740d98ac90bb6 0x4641078003073a)) (q (w 0xb7408e827901fa 0x235c49288831166 0x33c0528857109a 0xe440a8814f0292) (w 0x1fa42e3837f124e 0x92c5a540038f9a 0xe001811d8236 0x196c4d78ad11359))) (q (q (w 0x2b44548415d836e 0x5760ae8a9b1532 0x1a1c5ca8d25134d 0x1cc432c84470f6e) (w 0x31e402687dd189a 0x6dc62781b3898a 0x2a640d98a90836f 0x1ea43fc815d036e)) (q (w 0xa9c3bb82750772 0x176c25184fb09ee 0xb5417d87530052 0x91412c8d0505a2) (w 0x53c2e387e90f9a 0x131c44488571222 0x5440a48853000a 0x249c014415d8996)))))) (q (q (q (q (q (w 0xa8c27d83b90bb6 0x18443d441b78552 0xa9404c83b9037a 0x7442ed84fb094a) (w 0x2104236835508e2 0x21ec431814f08c6 0x132c4298005109a 0x484263815d036e)) (q (w 0x5442f38003003e 0x29403b8c550292 0x1f343f485c7019e 0x280c4688a34841f) (w 0x14e213cc963152a 0xe1425287a90ffe 0x9e4014889b0bb6 0x53c10788450696))) (q (q (w 0x1442b8925109a 0x6dc1a284cb10a6 0x7c09084c702ba 0x5240a885e70006) (w 0x33c052807718aa 0x83e3e687e90b8e 0x83c1a783531089 0x4843e6815d036e)) (q (w 0x215c4928003003e 0x52406780a502a2 0x1dc2f384c718aa 0x398a0aec5c70fd2) (w 0xee449387a90ff6 0x18cc2ed84fb15fe 0x4843e6800502ba 0x214c4448003003e)))) (q (q (q (w 0x54406780a50292 0x1dc2f384cb18aa 0xa20aec5c70fd2 0x5742548bbd00fa) (w 0x52405287cd098e 0x7c067812102a2 0x171c3f485e70006 0x21120aec07718aa)) (q (w 0x1cbc2ed87770376 0x38fc2938579171e 0x964151827d0bea 0x249448388d70b8e) (w 0x524429888910ae 0x8040de420f82a2 0x14ac432819f10b6 0x6ec2ed8b8f0a4e))) (q (q (w 0x53c2e387e90f9a 0x5440a4884d10f6 0x1804642419f814a 0x61466483cb13fa) (w 0x2d40f383010e36 0x17c2ed8b8f0a9e 0x2cc01486af04fa 0x4d43e685f510ca)) (q (w 0x171c3f485e7029e 0x2134433812101fa 0x29462a81510292 0x15d42bc87768167) (w 0xbe40cf88450166 0x215c49282f705f6 0xb44169814902a2 0x179c090820f05aa))))) (q (q (q (q (w 0x1fa40528c550b8e 0x23dc3d440b38f9a 0xee42fa80050a62 0xb4c05982a304fa) (w 0x1fa42f387cd041e 0x214c42b81210b8e 0x31540a880a50292 0xd541ac88448167)) (q (w 0x118c42081d0816b 0x171c3f485e70006 0x1c6a0cfc07718aa 0x186c0cf8153154e) (w 0x21942938b8f0bb6 0x2cc1a280b510b6 0xc00f814f0f9a 0x24942e387e90bce))) (q (q (w 0x33c052814910ae 0x57403b8c5502a2 0x20743a88a968167 0xa8c12c82f705a2) (w 0x7b413e885b0692 0x14b42ab85f510ca 0x18cc2ed8b8f0a4e 0x4843e680b3106e)) (q (w 0x1fa42f38003003e 0x215c488884d0b8e 0x2940a488531112 0x1dc62a8151019e) (w 0x6bc23940b382ba 0x8043d083b70c26 0xe140ec419f8656 0x67c422874b1136)))) (q (q (q (w 0x216c12480290a72 0x3e415187110c6e 0x17d413e80a10d06 0x215c492884d0f9a) (w 0xcb444d419f814a 0x6be1c283b70772 0x2acc4a6870d12d1 0x14cc29885270b72)) (q (w 0x2e41b2834283b3 0x228c4cd845f0eba 0x4c49a801103aa 0x18e431f8e31001a) (w 0x21a44a140b9809a 0x4d464b8a7112d2 0x18fc05c8cde841f 0x15cc26281d90c72))) (q (q (w 0x171c3f485e709a2 0x9e6345820f04b3 0x9e4150cbf518b1 0x11cc13a81e70402) (w 0xf8c1ee83d7077e 0x13140a787f911ee 0x524052815110ae 0x1fa42f385790a62)) (q (w 0xfe423942798b8e 0x9dc1dd82011136 0x1a4415482a310b6 0x3f40d782790f52) (w 0x15ec2bc8533109a 0x5440ae80b3033e 0x6ec2ed88410292 0x179c001801f0242))))))) (q (q (q (q (q (q (w 0x1fa406780a518aa 0x6ee3e685c700ee 0x216c1dd820108e5 0x9242038ddb0546) (w 0x5440a480a50376 0xc00f80cf0242 0x31542e387e90bce 0x6ee059815d00ee)) (q (w 0x8061078b3d10c1 0x1fe4100857d13f9 0x176c3d4861b02a6 0x216c15486950d1e) (w 0x2942e387e90f9a 0x342100c0fd18aa 0x2822068c1b9036a 0x1c6c0c283cb085e))) (q (q (w 0x3f409a80cf0602 0x1fa42f38003003e 0x171c03b85db18aa 0x230a0dac05f0f9a) (w 0x179c001814f031a 0x1dc62a85c70fd2 0x18fc28e886e831b 0x13433e867b0c72)) (q (w 0x25745778a2e8373 0x6d4570818d0372 0x128c34a82a900be 0x6bc10080d10bb6) (w 0x6ec42287770e4a 0x14cc2ba85790af6 0x53c3e6819f0ae6 0xc00f8121098a)))) (q (q (q (w 0x21342e387e90bce 0x2940a88857124a 0x1dc62a8149019e 0x282068c0b302ba) (w 0x215c48885f50ea2 0xf7c386894c833f 0x14cc298852703b2 0x2e41ef8966836b)) (q (w 0x83c40181b504b2 0x13442b9868b098a 0xa842e387e90bce 0xefc13a829b0d3a) (w 0x357c02283d7070a 0x67c29385330af2 0x1f344208469068e 0x7c07e84c5029e))) (q (q (w 0x171c3f485e70006 0x2cc0ae890710a6 0x215c49280d1016a 0x52406780a502a2) (w 0x1ea2022c07718aa 0x6d61df80b987c6 0x6e61c2829b0d22 0x49c7188a05085d)) (q (w 0x179410786390c7e 0x3f40a78135019e 0x1fa42f38003003e 0x6ee03b8c550b8e) (w 0x28bc4fe8a051535 0x6ec0c641d992ba 0xc00f80fd03b2 0x53c2e387e90bce))))) (q (q (q (q (w 0x33c03b8c55026a 0x3544430418d8bca 0x1a7430d8153048a 0x764107818d0bb6) (w 0x1dcc05085f50ae6 0x2d402288450ee2 0x17943e680d1068a 0x7c07e814f026a)) (q (w 0x171c3f485e70006 0x2940a88857124a 0x1dc62a8149019e 0x2072022c0b302ba) (w 0xa8c3fd8695010a 0x179c2fa827d044a 0x7b444d40858fd2 0xa9c124869504ee))) (q (q (w 0xf2c0c240b58552 0x259a068caef03aa 0x3444ab8961090a 0x13440d880b500be) (w 0x4d42f280850a66 0x1fa42f384c5029e 0x5440a4884d01fa 0x26cc34580a518aa)) (q (w 0x48431985db0946 0x67a042c7cd0b8e 0x251a05ac5f51afe 0xf2c24740d18416) (w 0x25720c6caef03aa 0x6f2068c18d01a2 0x84c04c835b1612 0x7b43fe8d0c8133)))) (q (q (q (w 0xfd404c8349070a 0x14cc26881b101a2 0xd140b080b50a62 0x26cc2ed84a3010a) (w 0x11441d88370c66 0x1f340ae80b30d16 0x7c09084c5029e 0x171c3f485e70006)) (q (w 0x229c441887b10c6 0x31540a88149109a 0x11606780a500ee 0x742042cd811405) (w 0x176c058846306ae 0xc00f80450046 0x1dc62a87e90bce 0x218204cc7cd0b8e))) (q (q (w 0x2640a981d911de 0x4d406785e515a6 0xd1408b80fd029e 0x8c2ed861b0162) (w 0x179c001801f008a 0x171c03b8c550fd2 0x346445040998f9a 0x22ac3d488e70ffa)) (q (w 0x361431080f30a72 0x131c28285510132 0x8c2ed80b1014a 0xee4493827d04ee) (w 0x1140108019054a 0x31542f38003003e 0x1f343f485c700ee 0xac4430885e8133)))))) (q (q (q (q (q (w 0x1fa42f384c506ae 0x2d6c52940b38b8e 0x33c04c80b302a6 0x2c41a28117029e) (w 0x64152827d04ea 0x8c2ed861b0042 0x179c001801f008a 0x171c03b8c550fd2)) (q (w 0xd5420a40998f9a 0x22e447483e90b4e 0x236c48389050c1e 0x1dd417a872d1aca) (w 0x2cc443f80d68167 0x2cc6ba85451036 0x171c2ed84c70a0a 0xac461740b385ea))) (q (q (w 0x264c22d840e816b 0x2d446181d911de 0x315409a85e515a6 0x34630d834501fa) (w 0x15a44fe821513ed 0x2d40a98a5315de 0x1e7405980d10e42 0x26471d85351a0e)) (q (w 0x9f41dc861b124e 0xd1413a82770776 0x2c408b82a50bb6 0x11400c80230042) (w 0x5442f38003003e 0x1f3403b8c55029e 0x33c05285c70fd2 0xe0c16c816c8007)))) (q (q (q (w 0x12942e3845103d6 0x1142022c0a5143a 0x1141bf8149124e 0x129402380a50b8e) (w 0x28c45688a38808b 0x18bc51040779476 0x9dc04cca191446 0x1fe43ff889b062e)) (q (w 0xe5c41f884d0f52 0x18742ee80e51ca6 0x91412380450a6e 0x12ac27d82a70552) (w 0x2eac05287cd0946 0x31543f485e7008e 0x2ac2022c5c7156e 0x261c51a8a9f13d2))) (q (q (w 0x186c6cf85930163 0x210c02285db0bbe 0x11c5d580a50f9a 0x1fa42f384c718aa) (w 0x21cc1cf40458b8e 0x22bc228838302da 0xdfc50e40b38b8e 0x2cc2ef40b5924e)) (q (w 0x187431285931b3e 0x262059c4c70b8e 0x1ea41ad87f9062e 0x914123839703f2) (w 0x22944478a7d10e2 0x26605280e51096 0x1ea410687ff0691 0x20fc04c837f029e))))) (q (q (q (q (w 0x212c42686731102 0x13ec27b84a508a2 0x39408d8e530946 0x2d405985dd0bb6) (w 0x2943e680451086 0x1fa42f380471756 0x20e42e38ab718aa 0x2e3c5d68bb0808b)) (q (w 0x1ea444880048133 0x22e420883dd124e 0xe8446788cd048e 0x41c184b5073e) (w 0xc6450e803081a3 0x2bcc1d082a50702 0x2eb404c824b023a 0x176442180d1171e))) (q (q (w 0x11c5d580a50f9a 0x31542e387e90bce 0xc6312861d008a 0x67415180ad0511) (w 0x77a04cc381072e 0x1ea447b83e707c6 0xb6447140998132 0xa9c1548289072e)) (q (w 0x21c404c81f910b6 0x223c426887b000e 0x26605280e51096 0x2b65348b511539) (w 0x1acc0568b530f2d 0x2e7c6b982750eee 0x1fe447b83e305a6 0x1404c837f0f52)))) (q (q (q (w 0x2ae42ba85790af6 0x241c429861b098a 0x1fa42f3804701ca 0xd242374099814a) (w 0x223c4268381072e 0x77a056c0a51096 0x23dc1f383e30ce2 0x1443880ad0f52)) (q (w 0x2b605280e510a6 0x23dc19183e31629 0x14056837f0f52 0x164c55c857b0132) (w 0x367c42988430162 0xc42ef80e50236 0x2943e6861b0c3a 0x1fa42f380471756))) (q (q (w 0x160228c550b8e 0xc651488ed1471 0x23b4626842d12f5 0x28640188a210133) (w 0xe5c3d487f9192e 0xa9c15486b5048a 0x21c40e781f910b6 0x2eac05287e90f9a)) (q (w 0x46c07280470b8e 0x2aa056c83f1086 0x7241c7863d0cd2 0x122c1b081a307e6) (w 0x26945188803085a 0x2ae0268aa31306 0x209c31e866919bd 0x264637898b085a)))))))) (q (q (q (q (q (q (q (w 0x2ac01887dd1006 0x4c00889188063 0x147c2d58661001a 0x29c455a8aa50df6) (w 0x10f41228031192e 0x9f4284805f0546 0x2eac056814f01f2 0x153425180fd098a)) (q (w 0x20fc42185270bea 0x2e3c2a7867303ce 0x1fa42f380470236 0x31542ee80e5008a) (w 0x1f342e385db014a 0x1340678003000a 0x28844658c4c8133 0x73c64b8a191006))) (q (q (w 0x2942e38bab10e2 0xbb2056c83f1086 0x1aa43d587ad19fe 0x2a9424586fb0852) (w 0x325c5388ab5131a 0x1a041228031034a 0x32435d83d7054a 0x83421e8751089e)) (q (w 0x53c13e850917a2 0x79c04c8345015a 0x17d43398843107e 0x220c293854d0a9e) (w 0x21345c78911117a 0x39408d8d9f0946 0x142ee85db01fa 0x11c5d580a50f9a)))) (q (q (q (w 0x31542e387e90bce 0x1340678003008a 0xa002c0031072 0x8a44c640319086) (w 0x1c6c1e5848f187a 0x1f3445d83b31b1e 0xaa41a282a50b8e 0x20fc09080190042)) (q (w 0x1400f85d9019e 0x18a4313861b0062 0x153c33940318006 0x6544388b8f03de) (w 0x11c01180e5014a 0x22ec59e8076808b 0x28c40d98a388133 0x27fc0d98a06815b))) (q (q (w 0x2b438d81890796 0x28e46bc8a32815b 0xb41e5826a8163 0x2c438d81870312) (w 0x2b412281b7068a 0x4d407e80a50b8e 0x131c0a7804701ca 0x264324856b0abe)) (q (w 0xf2c0c44099835a 0x2640d28a0912d2 0x1ffc305889b05de 0x249c3d484510ff2) (w 0x9d413b83b903ce 0x180c0f28aff0ce6 0x2adc27d84f7094a 0x3f433685e509ea))))) (q (q (q (q (w 0x215c25181351086 0x3944298889109a 0x4840228047014a 0x176c3f485e70046) (w 0xc462a87cd0b8e 0x33c0018005003e 0x19cc101885a8133 0x2e3c293854f10ca)) (q (w 0x20e404c40ad814a 0x48402280ad107e 0x176c2f38023008e 0x1fa43e68c5501ca) (w 0x7c00180cf0b8e 0x3d2002c031000a 0x31542ed85e70046 0x2942e387e90f9a))) (q (q (w 0x312c42084108063 0x215c42689071166 0x12c417f83830702 0xe841cd86250c4e) (w 0x2942ee85df137e 0x1163e6824d1756 0x290c17f883f0e59 0x241c31285d91182)) (q (w 0x11c02280a51b3e 0x171c3f485e718aa 0xaa438b8a7c8133 0x2afc3ad8834815b) (w 0x209405387ab001a 0x232c11481c50cbe 0x200c4a789731442 0x77c0c88a23009a)))) (q (q (q (w 0xb4c168844d1416 0x3774305871f05de 0x38fc06385391192 0x3140fc86730aea) (w 0x1d3c43880ad10b6 0x22f448388d7049a 0x11c425888f109a 0x33fc14940ad814a)) (q (w 0x1fcc37a8e270102 0x265c5198803030a 0x28ec51c8baf07a2 0x2405340b192a2) (w 0x68c58d81c5017e 0x197c1b6836305da 0x269c4c2845b1a8a 0x337a053c04d16a2))) (q (q (w 0x262c523863d0c8a 0x32622d8e6c818f 0xd22068ca6b133a 0x258206bc2a31866) (w 0x31c06880a716a2 0x327c5a88aaa814f 0x35c13a80a7156a 0x79c10680c50162)) (q (w 0x38fc1fa85730ce6 0x53c564839d0bea 0xe4434580ad06fe 0x3f42628bab026a) (w 0x21344418d9f11ae 0x46c0838843014a 0x179c62a8047008a 0x2ef4126874f0fd2)))))) (q (q (q (q (q (w 0xc04c85db095e 0x143e685c7019e 0xc41c8003107e 0xfa44218414808b) (w 0xa240a783bb01d2 0x241c43c888d1172 0x11c6af8d6511fe 0x1a0c41f82f50632)) (q (w 0x14d415287a50f3a 0x6401082e51c76 0x187431286290242 0x1400180cf0f9a) (w 0x179c62a8045003e 0x6f204cc5c70fd2 0x1ffc0eb809710ee 0x1c5c1f281970f52))) (q (q (w 0x38fc29c85a50d06 0x1c640f786730aea 0x235c003885310e2 0x294023885711d6) (w 0x27c42ce8a3a812f 0x3244c940a7809a 0x360c056ca01140e 0x325c6128d288163)) (q (w 0xc5c05380b11412 0xe140d7889b068a 0x28ca058c14f06fa 0x31e51c8baf16a2) (w 0x109c064c3cb0755 0x2d4453840ad815a 0x2b60568ab51556 0xa9c13a80c70e36)))) (q (q (q (w 0x2c43d488f70372 0x1f3412282490d22 0x53c34585c70fd2 0x2afc1e5848c8163) (w 0x1c6c02680ad04da 0x9d41ad80c705de 0xaa415283450632 0x79c101885b0162)) (q (w 0x14cc2bc857b0ce6 0x1a2c26b8e3f0a62 0x215c46b84c501fa 0x294023884d114e) (w 0x48404b814f1086 0x2ef42ed84b1095e 0x7c07285e70132 0x33c0018005008a))) (q (q (w 0x31543e687e90b8e 0x446468e68815b 0x2fcc2c680bf0f56 0x281c4c9845b15e2) (w 0x3632058c04d1412 0x64405880c78796 0x1e8405386130e36 0xefc12280c506fa)) (q (w 0xca4151831710b6 0x67c07c860b0e92 0x1c5c11280a104fa 0x25c0a780ad1572) (w 0x210c5de813501fa 0x215c09084af0006 0x1f3404c85db0962 0x1fa42f38047000a))))) (q (q (q (q (w 0x39406780a50b8e 0x20fc022801f18aa 0xe00188390006 0xe8c1fa89c318fd) (w 0x133422840058e62 0x190c5cc401f894a 0x25e110896a808b 0xf1a04cc7550b81)) (q (w 0x29e3f986870eaa 0x1e1a056c27d0d7d 0x1eec35140b18b0e 0xa60828028818b) (w 0x1a8a068cb531531 0x52467c40d78dde 0x28040538a0681d3 0x308424440f393fe))) (q (q (w 0x3d602683cb046a 0x35a082c73f04d5 0x13455f40d78d0e 0x54e02682ec8243) (w 0x114a0aec04d16ed 0x1344bc4161809a 0x636026874682db 0x10720cac04d0869)) (q (w 0x1345c84197809a 0x67e0268bd2833b 0x30420d7c04d184d 0x1345da41b1809a) (w 0x6de0268c888367 0x2e520dcc04d1919 0x13460741bb809a 0x36026800c837b)))) (q (q (q (w 0x304a0e2c04d1995 0x1345a441d1809a 0x46026801083ab 0x2d0a009c04d0025) (w 0x1341ea41d7809a 0x77e02688a283b3 0xcfa0f2c04d1399 0x1341b041eb809a)) (q (w 0xae026802a83db 0x35ba0edc04d03b5 0x13471b4201809a 0x82e0268b1e8407) (w 0x16a2106c04d1389 0x134458420f809a 0x8560268e408427 0x393a112c04d1859))) (q (q (w 0x1345e44259809a 0x136026892a84db 0x6d2001c2990005 0x2bdc6a341b5870a) (w 0x3944384279901e 0x55c48c4289814a 0x9141a282a282af 0x257411389468537)) (q (w 0x8d44c042a195de 0x189c1d242b18452 0xb4e00689f485a3 0x227a16ac7e10ed1) (w 0xa42ef42d98886 0x34009891e8053 0xb9632d899485bb 0x2462176c8411531))))))) (q (q (q (q (q (q (w 0x444dd42f98026 0x252a17ec00d0026 0x82a067c003019e 0x12342448301882e) (w 0x25444a382a108b6 0x64c07742a1961a 0x10941178b248327 0xc7626285ec8633)) (q (w 0x116c59f830111e9 0xdfc4de4301935a 0x264c7048a06863f 0xcb618f8d9e8657) (w 0x123c19fc4230241 0x4842444347891a 0xd1c1ae8367033e 0x24c3808798868f))) (q (q (w 0xd2e39a81208693 0xb4e009801105a5 0x122424783670241 0xd4e08c82b0869f) (w 0xb1c652807f052d 0x48412e8735059e 0xdc41e789ff0dfa 0xe2c105435788b2)) (q (w 0x109c1d583af02da 0x106c105416d8fbe 0xd8610f8b3f069e 0xc041b2c1db1669) (w 0x4c4844301884e 0x82c2464389801a 0x10ac20d83958242 0x109c1b24399869e)))) (q (q (q (w 0xf3c5af839886cb 0xede11a83988767 0x2c621dccae50769 0xf3c1cc83bb843e) (w 0x33944038e6e878f 0xd74470820b03aa 0x1f7c2138893164a 0xf463d58b1c83ab)) (q (w 0xf564f78113129d 0x3362196c5c70659 0x1bcc6fb43dd8dfe 0x3400882f887bf) (w 0xf8e30089c685f3 0xf964ae811313f9 0xf9e30080931815 0xfa637e87310d4d))) (q (q (w 0xd221fcc73d1c61 0x1a0c34d43498c02 0x259c0898a0687ff 0x251408c894c880f) (w 0x25c4c0440f977e 0x171c5f3409796ce 0xf241178346882b 0x29c41e68528883b)) (q (w 0x28ba217c9ed1536 0x9841ef44359076 0x128c5d784418fc2 0x111e09a89b88887) (w 0x113604986010315 0xd3c20c84290729 0x106625585de872b 0x113e091812913b1))))) (q (q (q (q (w 0x114e1af836902a5 0x373a22fc7010592 0x85c4cb4469827a 0xf1c4ba43bb8776) (w 0xf3c1cc446b931a 0x11be113899488db 0x4f4238c1e902e5 0x25cc1ca8a0a890b)) (q (w 0x19b44b98b6513a6 0x8ac4ba44a5960a 0x28f451444cd846a 0xe6451144d7961e) (w 0xe5227eca0b09ef 0x25ec5148509879e 0x36b40b68a0a8a1f 0x1c6c4a8451b9446))) (q (q (w 0x20e428d80ce8a57 0xf24505451b93de 0x146c067852d93de 0x9e4511451b9086) (w 0x27bc31486270c36 0x36e228dc8430a36 0x14c62e3894f0f9a 0x282c4ca821912e5)) (q (w 0x253c62a84fd027a 0x14c43148627019e 0x35144b945338a36 0x282c23f8483132a) (w 0x291a23fcb07027a 0xdc416082bf139e 0x10b4574848b0fba 0x34244b98a231422)))) (q (q (q (w 0x12c45c68a328583 0x28a42e38b010df2 0x5e410389328907 0x120c290805f0122) (w 0x131423f82c11452 0x177c2f384a3003e 0x4f40a08139014a 0x14cc5838c550226)) (q (w 0x187431386290c4a 0x1f342e385310c36 0x181406780030fd2 0x24628d866d0bca) (w 0x1fa43e684a90165 0x24642180908273 0x38620a0c8390a55 0x25a4216848b06e2))) (q (q (w 0x251c10c80cf1072 0x25442e38bab128a 0x50462a814f1c5e 0x2444218bef12a2) (w 0x50600189d28123 0x282c511816d13dd 0x5040018b0701fa 0x25ca10cc1691072)) (q (w 0x1772160ca0b0452 0x8663e685c70432 0x282c160c2c109ed 0x50410c86270c52) (w 0x8660b48003160e 0x171c5d588390581 0x2fcc2c5866a8583 0x120e31e812688ff)))))) (q (q (q (q (q (w 0x2c1c0a082c11415 0x1482160c1690006 0xb0410c44b18e02 0x163400880be8433) (w 0x68c46e8af10c16 0x2ac1b181ed095e 0x197c233848b189a 0x2eac55c896f085a)) (q (w 0xee473689d113ca 0x20fc4f689eb1006 0x3f4011884d1072 0x1f342e385dd0bb6) (w 0x264410f845b014a 0x1df44b240ab93aa 0x122c57487ab17e6 0x27b44b7842d1c16))) (q (q (w 0x2ac30d86270c52 0x5444c8845b043e 0x315409a814f0292 0x24410c800313aa) (w 0x350c7048c968157 0xcaa05fc839079e 0x2fc18083c71756 0x171c41f8c55029e)) (q (w 0xc8c3d440bf879e 0x300a0d1c8570d22 0x2ce05984c70272 0x24410c80bf0155) (w 0x1e4419a81ba8273 0x1cdc2d88df5104a 0x19a409342c18fbe 0x53c4cb83018cc2)))) (q (q (q (w 0x24409c821918aa 0x114c3ae878c8647 0x20942af841f0376 0x1f7c40187371046) (w 0x20fc51c83230773 0xc8e09c80ab034a 0x3f44ba83bb0c99 0xc8c4f885dd1756)) (q (w 0x19b43e685c70bca 0x4e462a814f026a 0xc8e04882190156 0x1c0428f85b10601) (w 0xaec1f443c78126 0xf1c3018baf030e 0x128c4ba84c50776 0x176c5d585e701fa))) (q (q (w 0x265c1918b2d0bba 0x28e462a8135029e 0x171c2f2883f034a 0x19b400187e90f9a) (w 0x4e405580910432 0x1f342e380b28577 0x68a059c6270fd2 0x177c1d0839f168a)) (q (w 0x28cc3ae82588347 0x2ae45be8421032a 0xf1c2c985150066 0x68c07e832d030e) (w 0x20fc03b8a390e02 0x13140598a290126 0x5242f389970776 0xdfc62a8135029e))))) (q (q (q (q (w 0x200c13c89f1063e 0x189c3148a3b12ea 0x2ac09c82bb0c36 0x1fa43e685c70432) (w 0x172019c091014a 0x52048c28b0176 0x5600680130022 0x2ae5a885491cd9)) (q (w 0x11ba019c8430065 0x282c4f78347027a 0x14b462a8a17129e 0xa82059c0cf0066) (w 0x2cc5f7894d1b4a 0x2ce0198003019e 0x27bc05dc235068d 0x2cb40a08a171416))) (q (q (w 0x53c4c440cf8006 0x4e600189e118aa 0x31ea10ccaef068d 0x171c2ed85e70886) (w 0x135c27a87e90f9a 0x86451789970442 0x86662a8135029e 0x18cc1588cf11301)) (q (w 0x179457b80bb1536 0x33451740bb8c36 0xc59682190176 0xcc05980cf0272) (w 0x20dc6d2832a8177 0x2ec4f883b31412 0x2cc59680cf0272 0xb92059c0330006)))) (q (q (q (w 0x285c62a894f027a 0x9841ee40bb8066 0x14f4041851e819b 0x71c3a281a10ac2) (w 0x1bfc353823f1c9a 0x2fbc1ed895c819f 0x318205dc0330176 0x1d547128e27055e)) (q (w 0x132c32d89a70dee 0x11342628c4f0e46 0x2b8a09cc135030a 0x19a46f841a18c02) (w 0x2a641dc81c78cc2 0x285c0a788411346 0xc4f08a9b18aa 0xa8637986a884f3))) (q (q (w 0x98450d82af98c2 0x28445e387df0996 0x73c15dc4a3192e 0x176c2f380470512) (w 0x1f342e38031022e 0x5a422683a50fd2 0x301409a8003169a 0x31543e685c70282)) (q (w 0x26745de89a48063 0x31841508aaa822f 0x29c43f082610996 0x3272144c4a3193e) (w 0x45c2658261055e 0x1f7c32d85c7133a 0x26241e6844d0512 0x176c2f380fd0946))))))))) (q (q (q (q (q (q (q (q (w 0x4d4018814f0bba 0x1f342e3827918aa 0x2ec41d80030fd2 0x2182018c0330166) (w 0x27bc62a8117829e 0xc6019803113fa 0xa862db87010f1d 0x179c26382bb0051)) (q (w 0x284432d8995029a 0x171c2268a2304fe 0x50405287e90f9a 0xc413c8c55026a) (w 0x2d3401980b31076 0x1720a6c0030176 0xa2c16283330e0a 0xea40dd891f00fe))) (q (q (w 0x4b451187df15d2 0x315409a814d024a 0x1fa42e38b4d0282 0x20ec018861b0006) (w 0x4e20a6c0b30176 0x10bc4a1805f0b46 0x113410e8289030a 0xc09a8989079a)) (q (w 0x2b8a09ccc970442 0x188c03f845109a6 0x177c4c689190aaa 0x3f40958125025a) (w 0x1f342e38c970272 0x4d44c483cd014a 0x114401441398006 0x26743188623098e)))) (q (q (q (w 0x171c226865b12d6 0x2dcc1e680a50f9a 0x1fc048421d9006 0x4d448d8c6f0376) (w 0x2674311801e8123 0x2941a4865b12d6 0x9fe251880316e6 0x177c13f88410121)) (q (w 0x87407e8125025a 0x262409c87df15d2 0x5240a885e7098a 0x53462a8135029e) (w 0x1fa43e685c704f2 0x2cc05d883b0006 0xc6018861b0066 0x171c263801f0051))) (q (q (w 0x27ba014c6230f9a 0x27f462a81170062 0xc9a018c0330062 0x2fbc50b4091804a) (w 0x170a059c03312ba 0x45e290851d0e02 0x8f209cc3830325 0x205431087a90d22)) (q (w 0x17742ef85e7004a 0x5365a5839f191e 0xe643268a9b01fa 0x285c1bf814f15de) (w 0x28bc1e78dab18aa 0x1fa43e685c70bca 0x54600189e11492 0x17741d081a30121))))) (q (q (q (q (w 0xcc50b40918bbe 0x1fc27a88308327 0x193407e844f0122 0x1fa43e685c70bca) (w 0x1ffc44f421d9492 0x1a0c69b85390f52 0x9441ce423d89a2 0x2ac17642798802)) (q (w 0x12bc13c823d1526 0x13143f487cd0b8e 0x46c4298d9f06fe 0x19846f840ab9492) (w 0x21044d18a990b56 0x2e3c37f854d0a3e 0x292425180ab1522 0x2a6c262800313c2))) (q (q (w 0x8f2055c4f50236 0x171c13c86830c6e 0x8f61bf87e90f9a 0x2104068c80301a1) (w 0x26c2fa823d1522 0x24c05585db0c36 0x27843e685c709ea 0xdfc6fc8a9b0006)) (q (w 0x367c479811b10a6 0x389c176409b9492 0x132c16182b51526 0x26c3018a67030e) (w 0xc4f085e501fa 0xdfc6fc8097098a 0x183442b8b268137 0x24400f80250996)))) (q (q (q (w 0x17742ef8b4b0346 0x260404b821d0136 0xdfc0a781491bf2 0x179c023883b0326) (w 0x2cc0a88c55026a 0x1f342e38a4913c2 0xc401980030fd2 0x26e5f783da8123)) (q (w 0x464055c0030949 0x2ce04880bb0062 0x1ea20a8c4cd0a1d 0x2ef400f8e530ff6) (w 0x5442638d850bb6 0x53c2f3898907c6 0xc7c62a884d026a 0x1f342e380b306fe))) (q (q (w 0x3f405280030fd2 0x464266811b020e 0x2ce04880bb0062 0x11ac26685090a01) (w 0x129462a814f1312 0xc400181190166 0x2aa059c0bb0122 0x24401885c7191e)) (q (w 0xdfc0a640ab8176 0x1fa43e685c70156 0x2cc05280310066 0x13f411a8a0a8157) (w 0x5360018b0513a6 0x9417b81a31bc5 0x2d2c1cf85dd0bbe 0xdfc18f8c550292)))))) (q (q (q (q (q (w 0x171c05980ab029a 0xc400187e90f9a 0x2ae05d80a50122 0x652059c22b12e5) (w 0x1a1c57486c5051a 0x1fcc32187dd0de6 0x38943d78202829b 0x39b437b875510da)) (q (w 0x286c3f988411442 0x284440186430996 0x4642628a2312e6 0xc4e980b307c6) (w 0x46407e883b026a 0x291c1f88e6c8167 0x5460ca81530392 0xa1c44f843f173d))) (q (q (w 0x17bc39c8a468327 0x64c18b819502a2 0x269c0a689a504f2 0x132c321837f0cb6) (w 0x13143e68cf30e46 0x46c425888f10a6 0xf8c08380a5008e 0x4d4001883b1312)) (q (w 0x2cc0a7809701fa 0x2442e387e90bce 0xc408c80ab18aa 0x53c68980bb0066) (w 0x1fa42f381190166 0x2ec0558c550b8e 0x34a019c0310122 0x15d42bd889f069a)))) (q (q (q (w 0x217446e80d500f6 0x212c429884d064e 0xa41c0839b004a 0x51c6fc84030c46) (w 0x2944c4896f125a 0x177c2ee8555008e 0x2f02014c7cd0b8e 0x21044c580050692)) (q (w 0x128c2ee861b131a 0x8ac3e685c70bbe 0x25041a48936800b 0xd442398841069a) (w 0x213419380d5113e 0x354c00f802510a6 0x188c1c183810736 0xa40028df90806))) (q (q (w 0xc0f3822b0466 0x20ec0238169014a 0x171c2ef84a30bba 0x441c440058f9a) (w 0x1ee00882dc8053 0x180432b8c350c9e 0x286a059ca231422 0x288c4b98bc7029a)) (q (w 0x131405984f50996 0x2ca069c5c70bbe 0x37e43118383003e 0x294002814101a6) (w 0x31543f485e71076 0x177c2ee80910176 0xc405585c70066 0x10046f140058f9a))))) (q (q (q (q (w 0x2d2c1cf81a3004a 0x177c002837f0292 0x11c41d80330bba 0x2940558c550bce) (w 0x1fa43e685c70062 0x310c0a940058006 0x82c167401f832a 0xc61308ce50dfe)) (q (w 0x6da019c36702c1 0x246215841b0416 0x2ae145807f0589 0x3982059c6fd0f11) (w 0x44442b40bb8956 0x24c0d040d38202 0x51e34186368283 0x3120a6c2611bed))) (q (q (w 0x2d4c37e87310fba 0x29bc6eb897a818b 0x120a8ca2914e2 0x50c5854161943a) (w 0x79c11a898712c6 0x2a5455683470632 0x20ec41c8837146a 0x14501800313ce)) (q (w 0x53c108419382c2 0x28d44218c55152a 0xf340c98ab102da 0x280c0b08bef12c6) (w 0x686002800313ce 0x2ab454a83b903ad 0x64c55888411086 0x240400189e7079a)))) (q (q (q (w 0x280c0d0812d024a 0x140b08bef12c6 0x186c05f82188343 0x64c0d08a35010a) (w 0x5845f78963079a 0xc00289e71406 0x1f343f48005016a 0x8fc01d40038b8e)) (q (w 0x2572042c6a7000b 0x147205ac981021a 0x9745ce40bf8972 0x64e3ac86c282c3) (w 0x1e320d0c5bd0cfd 0x6ec410835f0ebe 0x1cc437e86a48347 0x8462198c3a836f))) (q (q (w 0x54a10cc73f02a5 0x8d40ea421d973a 0x1be427289ce847b 0xd241dc84c2847f) (w 0xa2631f874284ff 0x6ec3428c5d0439 0x1bfc16582cf065e 0x246210ec2610126)) (q (w 0x1a92157c08700fe 0x65c1d542b59cea 0x4345ab42bb8256 0x1a9401b8e7485bb) (w 0x1ee41d880378d52 0x96c0a942e58f6e 0xbb61d783ab0716 0x1d2c191c2810d75))))))) (q (q (q (q (q (q (w 0x3346ff849a8657 0x18ec3208012819b 0x68e2d681a2865b 0x319a199cc7713ad) (w 0x1a9a1a6c75d06be 0xda1a8c733096e 0x1a5a1c1c99918ba 0x9840324389902e)) (q (w 0xe963ae818c80cb 0x421d9c1af0852 0x18fc16943bb89be 0x56c0ab43c78c72) (w 0x98c25d86a682af 0x12ec002815b8dfe 0xcbc14b400584c6 0x177a1edc2cf0596))) (q (q (w 0x5741a443dd8d22 0x1e421f8c5b707ce 0x7cc562442f8b62 0xe5611783948887) (w 0x123a226c1af069d 0x1132227c229035e 0xd74246444d8452 0x1136114844d08b2)) (q (w 0xe8419380250bbd 0x1bfc5e743278fb6 0x66c43c888488a3 0x10041fb82570c3a) (w 0x1774000814901de 0x1f6c193839f0742 0x62e38bab06fe 0xe7c1d0840104ad)))) (q (q (q (w 0x66e21f82d881df 0xb66321819515d1 0x1f745a987bb036d 0x6542298e1e87ef) (w 0x16cc10944218842 0x297406288050b5a 0x2eca062cb5307ee 0xbdc16f443f887a)) (q (w 0x11ae2cd88ac88cf 0x11be1f282d9081d 0x1222241c6450905 0x89c048848f0066) (w 0x2462d08c688067 0x1296341824d0d31 0x762257cbe50241 0x162c41a44c38f02))) (q (q (w 0x124c05d44cd9006 0x134630a807a8177 0xb6e1cd82db137d 0x2c4c24483070241) (w 0xc1e2168229170a 0x482269c7db1c2d 0x39b458984d78e72 0x13de3ab878e89bf)) (q (w 0x38a425f842b17a9 0x1bbc35186a50072 0x13f634387dd0e62 0xed6114812b0769) (w 0x1aa2280c32f0d8d 0x4163ee86a3020a 0x1d5473684d70f11 0x2f5425f45098402))))) (q (q (q (q (w 0x2c4a28ac2690a1f 0xbcc0dc861507f2 0x48473284cd0ec6 0x1b6c4af87dd17ca) (w 0x25843f9850912ce 0xbce00186cb101e 0x12dc10985ab0f21 0x1a94351880503da)) (q (w 0x27843718a908427 0x146e6368d9c87f3 0x262a296cc9513b5 0xb32298c96f0dd2) (w 0x1eec10945338416 0x1cc43ee8c4d0932 0x14de36585088427 0x4c006849b0209))) (q (q (w 0x12bc26686150022 0x1fcc5748b130ad6 0x14dc28d87dd0d0e 0x1d8c73241058d96) (w 0x146c25781b90a8b 0x262a082c1050a6e 0x260a2a4c5c71756 0x171c2a486db1756)) (q (w 0x2a6436d8a908a93 0xe6411a85490a9f 0x11fa2a4c3cf089a 0x1fcc2578ae90c2a) (w 0xedc54c447f8fba 0x8d423f4551879e 0x11fe1e783610732 0x1b2c28485e50a92)))) (q (q (q (w 0x15a63b186c28a93 0xb1c13986870fe6 0x6e4105826d1c8a 0xf3c2a4842b0836) (w 0x9ce1c886cb020a 0x106c0dc81ed1671 0x1ba45548731189a 0x152640186cb141a)) (q (w 0x261411a8bab1525 0x27941e7844d0732 0x171c17982730a92 0x1b8c4e842738006) (w 0x1ba44b342f393fe 0x1ba44e8457b9296 0x87c691457d940e 0x2bdc0d884cd046a))) (q (q (w 0x14dc28d84af0fe6 0x27920d8c1050796 0x6c60d885498a92 0x2c4a2c3c47f1955) (w 0x8f41da8af7053e 0x179428485870fbe 0x2a721dac3cf0d96 0x280410e83651976)) (q (w 0xb322c3c3cf14d6 0x82c13689f70126 0xed4215841b084e 0x14ac0d883cf0b0e) (w 0x1b2c40785e504e6 0x109c28a41b18006 0x1cc427e86a50d46 0x27ac4f187dd0d0e)))))) (q (q (q (q (q (w 0x1a8a139c6cb141e 0x6dc39882630a1e 0x259a1dac7dd0d0e 0x179429b8cb108fe) (w 0x157c2c185be88ff 0x1e443c482350462 0xf3c39883a3091e 0x38cc4b08a9d06e2)) (q (w 0x1b8413986cb08fe 0x11fe27a86ed0dce 0x15fc4af8e1509dd 0x1e3c3c482590e62) (w 0x9b41b881b90eb2 0x154227ec41b0856 0x259c4c58a071756 0x10b42e385e509fa))) (q (q (w 0x2cec0dc44fd884e 0x13f47198a9d06e2 0x1b9c370827308fe 0x1b2c0d884f50dda) (w 0x1ba455441b18006 0x98c1ef447f93ca 0x9b429944fd8976 0x792287c3cf0126)) (q (w 0xcd42794515936a 0x259c109895e89e7 0x84c4f1452b92ae 0x1e4229bc9db13d6) (w 0x1cc41d18e3d0abe 0x46452a45838fba 0x24c1ab8a19059e 0x160c534898303b6)))) (q (q (q (w 0x2e142478487046a 0x2ba21abc3cf06e2 0x1f743368b13053e 0xd5c5518551089a) (w 0x1b2c2958537079e 0x1b6436a86cf0006 0x25121abc1b10006 0xcec3c4452b9642)) (q (w 0x6e439885378a66 0x5444c1820b0126 0x106c407896f1316 0x1cc45484151885a) (w 0x14cc19d82a10f12 0xdfc5ff45518126 0x10b41fa8b070a56 0xc36c87cd06ae))) (q (q (w 0x82c59d452b8362 0x252c4b3895f0372 0x2cec4f145838836 0x15441db8a668b0f) (w 0x1b2c0f6858717fa 0x154600186cf0db2 0x27ac1b08c6f18a9 0x1b6420d81b90aa2)) (q (w 0x160c0a880030daa 0x1b6436583570a56 0x6c400186cf0daa 0x6e4105853682a3) (w 0x2cb45038adb0126 0x5444fb894d13a2 0xd5c213841b101e 0x1b3c36a86d90d96))))) (q (q (q (q (w 0x2e8a0a8c1b10006 0xe8c626861b0f76 0xa1abc7dd0e62 0x5460d881510dae) (w 0x15120d8c6f50a11 0xe8e0dc842b0242 0x34c2109c6fb0425 0x84c50c452b8b6e)) (q (w 0x50c29bca111442 0xc37486e318aa 0x109c08285488a8b 0xc14c86d90a8a) (w 0x340088912820b 0x142450045458026 0x28440d88a1a8a93 0x1fa4367837b0aa3))) (q (q (w 0x79c69e45838006 0x160c1bd85368b0f 0xf241b245378fd2 0x14dc1bd8a208b07) (w 0x15ac268437b8fd2 0x12bc5748b13099a 0x2aec65687f30fba 0xdec3b58bef09a3)) (q (w 0x1a4c5b5437b8006 0x134c50145379696 0xdee1bd815089a7 0x32aa2ccc82913fd) (w 0x1b3c34586cb0a92 0x20a42a88cac8a93 0xc34586cf0a92 0x1b541a68a068a93)))) (q (q (q (w 0xe8c4248a0113fa 0x20a44e889f712e2 0x1f3400185c70b32 0x10b45df81b90a92) (w 0x2aea2a8c3f5084e 0x82c50c8b3b0746 0x6e42a4855113a6 0xfd408280030d96)) (q (w 0x5441bd84270836 0x2a8c36a8a9c820b 0x1e243ac81b886f7 0x2b6c1b883b5876a) (w 0x203c65f8a071402 0x1cc41da441b8d96 0xed61b88a191436 0xe0a2a4c49903d9))) (q (q (w 0x5421c1c3c904c2 0x1b2c1da455197de 0x9cc36b855109a2 0x13d437386ed0dc2) (w 0x2882268c003020a 0x13441fa8829076a 0x1b5c36581510836 0x1b9c37686e104e6)) (q (w 0x546001810509ea 0xf241c183651545 0x9cc0a887df084e 0x1bb437386e10d96) (w 0x41608284f50006 0x1e244028757024d 0xc241818bd5189a 0x1a1c35286750d46)))))))) (q (q (q (q (q (w 0x28e451987dd0e62 0x1b8c37486d91462 0xa0a8c6cb0532 0x83452e42738a6e) (w 0x98c25f855d0aca 0x1f7434381b70d46 0x28e45188a330e62 0x13d437386e10dae)) (q (w 0x8360a889d50d96 0xc044cb8da51415 0x1b2c3aa8df504c7 0x414001820d1452) (w 0xc2621084828603 0x186c1848ba912e9 0x28c403b8731189a 0x171c1808a330d9e))) (q (q (w 0x27c436587cd101e 0xc401815113aa 0x15a203bc76b020a 0xc063f9815304da) (w 0x49c184c4b71735 0xc041c787c50baa 0x13f448b81611bc2 0x1f7422887f30d0e)) (q (w 0x1b6c36a8a311466 0x28a440180771472 0x1b2c0a889d5041a 0x13da03bc1050006) (w 0x1cdc3c841518b56 0x114c0a881270b62 0x98a0a8c805100e 0x28a451981510582)))) (q (q (q (w 0x1b8c37086cf13aa 0x1dc08280030d96 0x1d642d5878682a3 0x12644028153024e) (w 0x1402106c731189a 0x1d643c387890a0e 0x1a8c25b820d0376 0x28a4519868708ae)) (q (w 0x1f7c36586ed0db2 0x145c22f420d8e62 0x28a43c487911ad2 0x6ec20f86d706be) (w 0x1eec3438c4d1466 0x275413083e90d4a 0x5445188731041a 0x1f7c08280030d96))) (q (q (w 0x1d94361415180ee 0x201c093815304da 0x209a106c7b5100a 0x53425187cd0566) (w 0x2dfc5ce820d0fbe 0xc020a6c68704c2 0x1a1c5ce814d083e 0x27545188a3304c2)) (q (w 0x28e437486db0daa 0x1b2c2e3807702a2 0x8fa03bc1050006 0x1d5c6ef41058106) (w 0x5461978788829b 0x542106c6d31b0d 0x33fc0ca41518676 0x1cc43ee88031626))))) (q (q (w 0x19d418186a4847f 0x1ec2c0878684c7 0x654322863d0eba 0x36ca159c73112e6) (w 0x201c10c43658dde 0x1cf432288228433 0x209c10c85ee871f 0xfac21b4219832a)) (w 0x54c3a085ee876b 0x190c10c441b832a 0x10de123839c8843 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9135466937892660170434113898396848673746847956998),(1,6980034645),(2,623994323798522638502382862469),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(15,626464157218722868461999202452),(19,8412530502476195242009),(20,981897982156013608),(21,1085473625417883808),(24,69218419633351046792028296),(25,9335065917328412975263),(26,468396903785209861),(27,73753035317191153793925269),(34,9335137992515777699993),(38,9335160519309470974141),(44,4353823444801282973703),(50,9113723000093628866729),(51,139625333820366856),(59,139094060081216),(60,178283314408939000453610389508),(61,119860593524790),(62,522476387627212868),(66,5111761501465224958596606862622853),(72,3837359656632179826705),(75,725163659088871452),(76,137455128600766),(77,1013393484881240119),(78,12885696596),(80,495452590638030889),(82,67),(83,132506655170726),(85,55617081744409742328144007),(86,35667370430758767548620841),(87,35062686146509022329151556),(88,8892393620597372477639),(89,8892402629997059506345),(90,8264843990133075779605),(91,4353679326865300643865),(92,35667591764654508957196338),(93,262470492295739760873408970758),(95,65289669028073076425818245),(98,5132046386042113369219328722149532),(99,58337349301477045922070652),(100,7121289988698641997972),(102,4949474980584311940307725476479108),(103,188590712333277188777601859203676860898758555084161156),(104,9335083948771768139872),(105,15089819494548301324294),(106,454899300049461268),(107,9003096605238333579460),(108,1085495067438293168),(116,531472588946726931),(118,4280059002997256151059),(119,5922750836580945777829956307550212),(120,7969822190145161552008),(121,6641575525653079162932),(122,8301904131263621701780),(123,2353021988747794063949504964796454),(124,3837386668332997222408),(130,69823878770930478168055943),(132,144131132672245765),(139,37222765392544992020978127761417830536),(142,382836208453361669),(144,12953575596),(147,981897982156210240),(151,522468140417458244),(156,24784934796599244137594899),(160,68009493773195773157253270),(163,35062686155517870314504269),(166,74357830281905344559571145),(168,1085497268139057319),(169,12483674284),(171,9297875169613139968124),(173,1062975419631083653),(174,8302007725051375820960),(176,9335097462319832473769),(177,7083837972274886156308),(181,869283249305419806),(182,9334921797192333467796),(183,9335043396581295685780),(184,8781695141208057897161),(198,76171219038349435975631020),(201,74357830281905344559308966),(202,139100905914525),(203,103915996954781),(204,981902380337037398),(205,14905446628856175190060),(206,623995533130310267332200071364),(207,106115557138606),(208,8892344074404938121361),(209,626470505961064443005818544297),(210,16913006689),(213,310374907631947240924395466014091417723028),(215,106115557081245),(216,1139543212379676865),(217,76171219038349435975893196),(218,35667591764654508688728102),(219,76473561187226685007012004),(220,139101174472878),(221,139100905971886),(222,7121298997548305088657),(226,76472970675218802156044448),(227,123158993821792),(229,139102919237789),(232,869298094524858513),(234,76472859994754359898742944),(235,15101165703),(236,1108018015457779889),(237,1139543209829458101),(239,9335178533707510620334),(240,123160135041180),(242,9335160519309470924981),(245,869295895300268177),(246,132504104681649),(253,711647912471830561),(256,132506654875825),(257,9335178535359059845294),(260,17613609726801645310645872814238875652),(261,106115355779241),(262,4280131070491999150116),(263,1013429776953188487),(264,9334881263145278742681),(265,9335137994714801250492),(266,76171219011327288455594156),(268,9335151505514958274717),(270,76473007604735746594119833),(273,463918594066292761),(274,8301904129064263073949),(286,76472859994754359898742937),(287,9335160519311886639261),(288,8892371098750474723463),(289,9335065929974206136480),(298,5922750837791199965689772211765252),(299,10773348923201055662084),(300,71939646596761015184359593),(305,604186074354943536044875063464),(310,1040433780048076967),(313,3726634162789846261780),(316,4280099524400665477165),(319,5132046385739881828741230456152196),(322,262460819745340580137078677510),(323,10847144907794660253702),(324,76473413595259146998620332),(333,797227850733527078),(335,130307162087580),(336,8892402623947866505385),(343,9297920205609078169724),(344,869283249036984348),(345,626470506219354896531351584796),(346,604184865318429931882050519172),(348,8892402629996791070865),(349,6789217066326187810969),(352,76473782548157217380049077),(360,563003285574426644),(361,981897982156111924),(362,8449478080004806123673),(363,56631627399206),(364,1139544861244244125),(365,626464154635858883737326747668),(366,4280036485002005028889),(367,307041168638452088749129302044),(370,611616132442295032659236528292),(372,9335151500555947638804),(373,35062686146501874832449572),(374,73751411801025943365296276),(377,1026919682362122292),(380,1135026966690889852),(382,1035947774888738918),(384,8560329705972452130985),(387,9335151485721332916377),(388,76473561146694288360972489),(389,1035945575865442438),(393,1067465272343003277),(396,8892344059559182409885),(398,896281202871910422),(399,391858251249393671),(401,35667370430758769427669039),(403,16617074155171688346047988177509171206),(405,35667481111223211684978735),(406,1013431426018943123),(409,65289890352963815388422277),(411,8892344074403931488409),(412,60480052568102),(415,106115691421877),(419,869295895300350112),(420,8892344063958235553945),(421,1085497817693692095),(422,8892362091551220162729),(423,869298094524932256),(424,8892375604549394178212),(425,58336611337101117405700117),(427,626470506219354878384511033426),(432,9334921797191528079513),(434,9003096605238333579428),(437,9261364504478491115668),(443,1139548161256030396),(444,33854018603818425759678508),(445,1080990369707794532),(449,604184865318312834442844348585),(452,37783211976012155486707780),(455,9335178535359663939741),(458,1013416031379857565),(460,1139516820946231456),(461,32988905898004),(465,139103724642493),(466,76171219011325635698483372),(469,846777897163456660),(473,623994626140779616988764176541),(474,7084410015749225414812),(475,9335065917328412975257),(476,1139543210634682537),(477,981896882443313287),(478,34088551759894),(482,711616573504430103),(483,9335065932723052249140),(488,1112492474403037332),(490,810731501515096085),(493,70126183868677649702387846),(494,35062575457030233252995092),(495,9003051565391419875492),(496,1139544860976062652),(497,68009493705636830541693076),(498,8264952076524132671509),(499,8892344063958369771673),(500,9335137994714465509540),(504,72846082639502608847601817),(507,9335137994716076122276),(508,1026943871617933408),(511,4280113056093489889316),(514,3394583752918373408805),(515,8855247886883912065045),(519,810733705034899477),(521,563013729055580196),(522,391859901523484697),(524,4280027476153818316805),(525,9335043405927480148125),(526,1013416031178530973),(528,9335151505515293819037),(535,8892393620597171101872),(536,1139543211641315501),(538,123158188236896),(539,4279914870218672152617),(541,1135011022027219100),(543,869291495843684413),(544,1040457421158785193),(545,3136239255645541572630),(547,83018967064646),(550,869295894494945433),(551,7121271971552024567961),(553,132503634845865),(562,56631627014151),(563,307041168638452088749129244700),(564,391842306719981593),(565,168798831488399070400004514319924462108700),(566,1139516819939524761),(567,626471410995010487918541840405),(568,139627533044989972),(570,108308070047764),(572,8302025743848535761041),(575,1080990365681262694),(577,9335047910077265846336),(578,391830211957825556),(584,80273342496835),(589,108311694327940),(590,109411205955716),(591,116008275722372),(592,124804368744580),(594,35062833733975160203419689),(595,4169432590550513066057),(599,139103590424767),(600,72845750530553640209686664),(601,3837377671030823256069),(602,11953940561512800755716),(607,112163609419908),(608,125357748953220),(609,1108018015122235569),(614,139104731390142),(617,445695290734148685590870769719),(618,12027664488512367419398),(619,1139543212782264511),(620,1085494518957662409),(621,8892362091551219982469),(623,9335151512112766394556),(631,963883583378350214),(632,1035941177416278150),(633,1080995317645164721),(644,1139543212447031489),(645,1182079702824601934320332160512943456423944196),(647,574474001110959607013480669337),(648,131957302001805),(649,463904850171043881),(650,626470506071618796212813471912),(652,3800308532600386084889),(653,131956697530473),(660,68009493773195773224362132),(661,9335137994716411928752),(662,1080973873006846024),(663,1085495069048963248),(664,1080956280015495196),(665,70124818818631641123307656),(666,35062833733974056664997893),(668,15053020595190753755202),(670,112709740839044),(672,8486317493615514615836),(673,113809252466820),(674,981897982156275784),(675,120406322233476),(676,9335137994714264338609),(677,8892371076208741654664),(679,1080989269927731296),(681,3837386668332527419400),(699,4353900032388126875727),(701,1080956279747059736),(702,1080962877890568244),(705,1139543209829376169),(707,869298093987192865),(713,123314344747336099095494722),(719,119989023840511190087385094),(736,137454927274174),(744,74357940935341591244529842),(752,414377900465750036),(753,50583239688212),(756,5839044630),(759,139104060407996),(761,247715573369307155),(762,252563344724350999821138575364),(783,463926292258414633),(789,1085494517548261552),(790,85770296369245),(806,554661821920362761248994148500),(809,9076870067985174806567),(815,1139543210634780829),(818,8301904132363334844569),(823,1085494517548261569),(826,604186074354943536044875022504),(834,8449455565305607004329),(836,15436906723),(854,8560329680133324923046),(867,1071984270166769830),(885,743157714217508914),(898,109409326522450),(903,927837191354343567),(909,869278299288141848),(913,123708480487454),(915,531472590288904211),(916,1031423831812808851),(917,4612235513113438691357),(918,13429788193594314162220),(929,1080994217999302828),(935,522476387627212836),(936,1648379043718479918),(944,8523364151435908554902),(969,3726625148993387438100),(972,72846340934460285912645768),(973,531454996156563478),(995,7969822193993922060423),(1010,35667591764660558150385714),(1030,3726571104149598183449),(1044,382838957366747161),(1046,7969862734086948462728),(1059,1751936540138848260),(1060,4280081520999218257940),(1061,1769950938648330244),(1062,1787965337157812228),(1063,869298094524981415),(1064,1751958533056086060),(1065,1823994134176776196),(1066,139104060145843),(1067,1842008532686258180),(1068,7748447747163028619411),(1078,9076883578782177681577),(1083,4280113054993776877613),(1086,391848905400533023),(1091,3252517),(1093,3350821),(1099,1769972931565568044),(1101,1783483730447679532),(1102,14352044320389790793794),(1103,1819512527466643500),(1108,3350833),(1114,76169742915970285777748092),(1116,3350845),(1117,8117378108542367334452),(1119,32038895686789422668677150),(1120,3984965149812410720297),(1123,4280131071041889673284),(1124,59380540940324),(1125,1139514613868970012),(1126,3318085),(1134,14610298737421724516418),(1135,9298244508218461790415),(1138,2271892347914856037619194541916176),(1149,3187055),(1150,522470889196527684),(1152,80273342496875),(1156,756685010740740136),(1158,309520072507491574996653285412),(1159,1026900988382969956),(1161,900800198816596040),(1162,80273342496852),(1163,864771401797632064),(1164,1134987379439861884),(1165,1080944183911415920),(1166,963850593599782998),(1167,80273342496822),(1171,531488534885449778),(1172,9335065917328211706009),(1183,137454927143102),(1188,382843355748802580),(1193,65289410679057909309161607),(1194,684627416702812184),(1206,3726625152843020312601),(1223,626428188391663516322424594473),(1229,711649014467035166),(1236,1139544860908855453),(1237,4353900032387388465159),(1240,3984965149814021595204),(1241,563007134804648013),(1242,76473671809121789301661864),(1243,4612194981816908292169),(1244,47834460635158),(1245,1035908187637710950),(1246,391858251249369095),(1248,47832447107094),(1252,1013430876934627488),(1253,32989040254996),(1255,70126110225834137407889544),(1260,1008886589873487968),(1274,810728206269186100),(1286,126459138875433),(1287,126457260343401),(1295,1080963422814216220),(1299,391848905400557599),(1311,463926291520200745),(1313,3837377668281373466665),(1315,626470203840285489743847989396),(1317,125357748199465),(1318,40546078795680418987359757708767182996),(1319,19275956037725488262696618093675855876),(1320,71637415128356456089854150),(1322,90713400713236),(1323,32988906012692),(1324,131956495745054),(1328,5111763976437244051550882002862228),(1360,138550545489972),(1367,3800421128089568092191),(1371,56630687973449),(1373,131956831232054),(1374,64877025206294),(1376,35667149065308140458000406),(1377,56630687899670),(1379,391843406298685460),(1380,3800484172986658922532),(1381,4353900032388126728239),(1382,531458844581601302),(1383,391847256133115935),(1384,139104396026076),(1386,981888633220071579),(1387,212949263467218831024366600196),(1388,4279914870218672021529),(1390,1067421288924741716),(1391,1139546511787262172),(1395,4353927054535982620742),(1396,139104597278908),(1398,8560262138234817019975),(1402,139102986404021),(1403,139102986444981),(1404,977365238222061640),(1405,977365238222078024),(1406,64987179143083960426365063),(1407,722988418703555085364703068164),(1409,76473561187228334476247236),(1413,382823562458898454),(1417,139104597409980),(1419,1026943867390058592),(1425,106115691282516),(1428,8006589573650897764380),(1429,382836208453320729),(1431,139104663273524),(1433,626473226745224938660776386736),(1434,8892199942722308997289),(1435,968384434159108228),(1438,1139548159443738805),(1439,869295894964723865),(1440,9076901584935490994326),(1442,4280099517803394138117),(1443,1139548159443640477),(1445,30240126828564),(1447,70126110225834137407783044),(1449,1139548160853319900),(1450,1139543210634739869),(1452,1080989265095893016),(1454,382851052867067924),(1456,7895931627206777421888),(1457,72846340790327503502999688),(1458,725165861937872960),(1460,139102986403949),(1461,47834460618772),(1462,9335137999664684245200),(1463,522464290582978580),(1464,8523301086745796616327),(1465,1139548159779184797),(1466,8892402627796627202245),(1468,139104060407987),(1469,8560158544446727987336),(1470,9335137996364538290345),(1472,72846562187285185305059464),(1473,72845197092194933510815880),(1474,9334921797191997825177),(1475,105565196656692),(1476,31435871794169839217975337),(1477,522463190534496276),(1479,247610980104290664207699984388),(1481,623994324093810174514053849224),(1483,522450545815232548),(1487,531458844581601318),(1488,626473226745202354682075955220),(1490,3837377660034230853670),(1493,436895898602479645),(1494,247610980067397176060280905734),(1495,8412616123095850721344),(1497,869299193499615293),(1499,16845750444),(1500,47833453879321),(1502,454914145604223049),(1503,810733700538114069),(1505,4280059002999135305748),(1506,8412616116498780954676),(1509,62871263824369476659413128),(1510,9003056068993059692581),(1512,35667149065299893718212646),(1514,139101979844796),(1515,382835108740366361),(1516,4501419935184131186747),(1518,463926292795432998),(1519,864776896871931929),(1520,328785314934104084),(1521,623968932482111630255734800404),(1522,139103590424749),(1524,382843355748802585),(1525,34088551882790),(1526,247720521641435143),(1527,47834460512281),(1528,391848905400434719),(1529,139104731644094),(1531,238708374114467845),(1532,4353900032387388612646),(1533,138549740183592),(1534,436896998315434013),(1535,4280027464057848479773),(1536,562996686222671901),(1538,671100122327326802),(1539,9335137996365679403184),(1540,3837359656632179695633),(1541,72846082639502610793832584),(1542,1085498367650930864),(1546,1867893),(1547,4612208482718910226452),(1549,8523413684433733386406),(1550,594283459296003503592200994960),(1551,3837377677628094578708),(1553,9335160518762198188206),(1554,869298644079460476),(1556,454910297112084500),(1557,73752887558569537844977832),(1560,64987179224159199817810068),(1562,9335065929974206242976),(1563,292763115253374996),(1564,1319612968828518444),(1568,846777897163235461),(1570,35667370430758769629257801),(1571,2064501),(1572,3837251556495415607313),(1574,1139548160853319868),(1576,463918595878494230),(1577,846777897163456533),(1578,5839167510),(1581,1071983718196297894),(1582,1022420481855627428),(1583,1044962122311188646),(1584,1022418282630906004),(1585,1126035159524974767),(1586,391843405828882440),(1587,8892402626148500578480),(1589,1026940575633997924),(1592,9335151512112565330020),(1593,8449437547608159715461),(1600,8892199941622528737425),(1601,1080943081043664937),(1602,8486403092793753395252),(1605,85772108734599),(1607,562996688168853533),(1608,9076870068535266418886),(1609,16913399873),(1610,131954817966121),(1612,73751411787513494880100505),(1613,562996688168656916),(1615,9298185943824139460677),(1617,1085497268139516080),(1618,1085497268071956649),(1619,119990241420206645228781572),(1620,72542190536230620440829983),(1621,1080989266974941236),(1622,131956697014326),(1623,1026930676807311390),(1624,131956697792617),(1625,125357748199478),(1626,125357748199508),(1627,1135039062794535017),(1628,131956697014356),(1629,131956831232101),(1630,15302295669),(1632,1135032463845720169),(1633,8892371100948759969961),(1634,454896551270432809),(1635,869295894964854944),(1638,3837386691973973729321),(1640,262468981064678267941168398340),(1641,436895895045480456),(1642,465521072037195040879723323460),(1643,1080994217999442085),(1646,2150190453584585897409895756611588),(1647,1080983771162443888),(1648,14647012062339038109700),(1649,9261373529272213880982),(1650,1031430430090764457),(1651,125359158239364),(1652,8560262142083443769477),(1653,1035941177416278159),(1654,531472588476825619),(1658,139104060186805),(1659,1126035162947633327),(1661,531458844581371923),(1662,860252403705200662),(1665,12885925942),(1669,247715573772001300),(1671,1139544860908814523),(1672,247715573772001288),(1674,7895918079571503816727),(1675,9335178535360200810684),(1678,65289927187903518518485139),(1680,47832447107097),(1681,1008927826928844958),(1682,1139545961829621919),(1683,3726625148993857298457),(1685,4353724365611158724633),(1686,72240106916522971331068040),(1687,328785314934104086),(1689,4353710854812276613145),(1690,1753207),(1692,4353895502396998729735),(1693,144296838723706290810476723457673614475268),(1695,132506655170758),(1696,1013423179547475992),(1697,16913399905),(1698,869298093987979421),(1700,292764214899236889),(1701,307042983687519092713074475052),(1702,711654512695975969),(1703,454914145603756037),(1706,1013427577728630870),(1707,277330607695589446404865884176),(1708,126458200121478),(1710,65289410679069454651039877),(1712,25390246441303524251942918),(1713,9335178535359395365025),(1714,307042983687456031321362907180),(1715,626462345010679638975304089672),(1718,30239858483222),(1720,4353679326866038972454),(1722,4612208491515607687241),(1723,2353021987840693798823959604543492),(1725,118210385412126),(1726,4353900032388126400519),(1727,4353900032388327940143),(1735,869298644079050780),(1737,3837377677628094857224),(1739,138552894521374),(1740,16912228436),(1741,8892375604549595537584),(1743,15089819494550180372486),(1744,7785431306752970793092),(1745,252559716987521837668862312452),(1746,47834460512287),(1747,126459138875446),(1748,262463237744553761983627837444),(1751,73753367372096930460377261),(1752,1080956276592681000),(1757,307042983687519092713074475045),(1758,1315885541293744161047765250776621665101193220),(1759,8892393620598513279152),(1760,454914145604149268),(1762,8412679160296561352741),(1763,139103321890973),(1764,247720521574326289),(1765,34088551882774),(1766,119860593524820),(1767,238707824627228694),(1768,436895897662758932),(1769,4353710854812477939737),(1770,4381478367606713826228097866858628),(1772,9298059812248247607377),(1776,1044962122311262409),(1777,247607956756593339174915981316),(1778,8449455562006065258644),(1779,184665178586120209),(1781,1139544861244358813),(1782,968373436022988947),(1783,8892402629995650343087),(1784,1008926177124515936),(1786,9335137999664684048585),(1788,382841706011574301),(1789,382841706145816605),(1790,8781695141207319584934),(1791,8449437547607555735699),(1792,1139544861244301469),(1793,8043649699386536173714),(1794,328801260268757000),(1797,1139540462862344349),(1798,6789194545579405934629),(1799,562982942461566996),(1800,1139516820744765464),(1801,4612208471721847963684),(1805,591805464962424588981524570308),(1806,1139543212245295261),(1808,1049465172316979241),(1809,7121298999746992775313),(1810,1071984270166999238),(1811,1085495069048881318),(1814,35667370430758766541848598),(1816,981897982155882520),(1817,131956831232073),(1818,47832917008406),(1820,1080925486777049109),(1821,35062686146509021791985669),(1825,4280099517803394310164),(1827,702607724915138581),(1829,85765463941141),(1832,65289410719601851297374341),(1834,391830761847857172),(1838,16913006705),(1839,562997787881611289),(1845,70126220951342272520454278),(1846,139104396042430),(1848,391847256133115929),(1849,9002961468658854166676),(1851,414377899526103069),(1852,851216067862069280),(1853,1139540463197888669),(1857,8560329705973257404550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1969571 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd42189c56f0625 0x1b7425343518df6 0x115e3f88cec88a3 0x3a222fc843143d) (w 0xf240b640e98fe2 0x6de3ee81b682db 0xe3a0a6c6f50299 0x125c668438f8fba)) (q (w 0x126617a8d64892f 0x3112253c7d91689 0x124c5c744d18fda 0x3e636c80f88927) (w 0x17d227bc6e51711 0x12545d644fd892a 0x2b63f780ac892b 0x35d2280c7d71c75))) (q (q (w 0x1f6413c45078fae 0xc61e4803084f3 0x7521a3c3c9068d 0x40c09c41d58792) (w 0x8f61e7823c8273 0xcaa10ec3cd0439 0xf3c226432b8fde 0x160458004889b)) (q (w 0xfc21b0c3cf06c1 0x1be428743f18c02 0x71e32d81c68a1f 0x108210cc7dd0431) (w 0x1f6c5e144218fba 0x15463f68bf88a6f 0xb922b4c7f11355 0x1f8406642e58f56)))) (q (q (q (w 0x110e09d8442819b 0x2f421c1c7e10705 0x1f5c34d45998502 0x16763698ba48b37) (w 0x129202cc7f100b1 0x1f5c6bb44a58da6 0x168e1268ac88b43 0x33a2d2c7db1741)) (q (w 0x1b4426840cf800a 0x1256021849489a3 0x12922ccc7ef0b31 0x10b41d944a58fb2) (w 0x169e254898e8767 0x30a22d4c7f11579 0x10f428945b98952 0x175670d87868b87))) (q (q (w 0xf9a2b2c5651045 0x2c0a2ecc5c70e0a 0x1d640dd45f58df6 0x12fc2d98bd50f0e) (w 0x1a1c1b286a304d2 0xd9639887df0dde 0x2c4a25fc9070e59 0xccc1a4460b9a2e)) (q (w 0xe2c180427f84fe 0x84464c825b0f82 0x83a108c7df0866 0x2c4185460d8c9e) (w 0x1bfc60585b70e62 0xf3410e827e8163 0x1bec16081e084ff 0xc2e4018e1d16a6))))) (q (q (q (q (w 0x5bc403830d0355 0x27da0b7c1cb0bde 0x26120d5c97b0232 0xc3650081cb8232) (w 0x10cc321816f168d 0x8d41e581c482df 0x183e0dd82ec838b 0x276a308c2e70601)) (q (w 0x1b3c4f246139496 0x2a4a30eca0d13c6 0x27aa310c9e10db2 0x2a62311c6d50db2) (w 0x278a312c9e10dd2 0x18be52586130dc2 0x18d64d686e91321 0x14b664a8db10a59))) (q (q (w 0x18de37086ed13c5 0x16dc0dd875d0f0d 0x1cc4401830b189a 0x2dac5e6839a8cb3) (w 0xc36581190806 0x19ee3828e248cc3 0x2882346c84300ed 0x2fc2347c9d30dd2)) (q (w 0x26e426286c504ea 0x1a460a780030d96 0x1a34312865b0c6a 0x31ac37180288c4b) (w 0x1a341fc86570c9e 0x187436587551bea 0x184e00186370c26 0xc36582631945)))) (q (q (q (w 0x184c34387310fba 0x2d4c3da819284c7 0x176c0dd861b02a2 0x1a1c35184a306ae) (w 0x171c13187310fba 0x184c00186cb0f9a 0x544421862082a3 0xa20a8c0770006)) (q (w 0x18fc3ad82fd0db2 0x16dc56887870c72 0x64e39886cb141e 0x64c131865906c9) (w 0x54430980030d96 0x1fcc312868e82a3 0x188c23f868700ee 0x54600181510a36))) (q (q (w 0x1b2c2e387550cf5 0x32920c9c7e90006 0x117422981530e72 0x1edc0a88e6d1a4a) (w 0x15cc27e42638326 0x19ac07284f90046 0x186c30a85dd0bb6 0x1314023886d0406)) (q (w 0x98c73685eb0bce 0x64c3db87bb0f5e 0x54400185c70bca 0x8e3e687e90d5e) (w 0x18fc1e38b9f00f5 0x21b413a87af0406 0x179c2628e271c4a 0x1fcc32b843d0c9e)))))) (q (q (q (q (q (w 0x8c4018e6d0eaa 0xc36587e90b8e 0x36944cd419382a2 0x1ec0eb800d0026) (w 0x2802101c64f0cb6 0x2a4a131c9ff0d9e 0xd964218357962e 0x114e0c980770006)) (q (w 0xc34089804512c1 0x1b3c50d8a6b04e6 0x114a022c0030dc2 0x289c50c430d8cb6) (w 0x98c1868045134a 0x114c03b80030326 0x88611083f0808b 0x171c2ed861b15a1))) (q (q (w 0x112186c7cd04c7 0xaca131c7cd04c6 0x2b4458983f5172e 0x98c25183e9048a) (w 0xc36587cd17fa 0x11439887dd02a2 0xace37581b684c7 0x1edc11f8df91301)) (q (w 0x2c4c1bf83f50566 0x1f743e68263142e 0x1dc0a880450e62 0x285c6d289a2847f) (w 0x27f211fc23f04c6 0x8fe03b823f1086 0x18fc131c65705f9 0x1692159cad10c72)))) (q (q (q (w 0x114e39887dd1006 0xf9c04983bb0161 0x46420781ab1652 0x18e431f864308a6) (w 0x179415986d715a2 0x1140a880030b8e 0x2c611f866d0326 0x1084062875b078d)) (q (w 0x16dc295878706be 0x2c450086d713ee 0x1143988193047e 0x1dc23180030d96) (w 0x1f7c307404582a2 0x257c36789608163 0xc0118364818b 0x1b3c4c1402380ee))) (q (q (w 0xfa4251830c8327 0x544011804504c2 0x6ec68781528047 0x1b3c53541ab8fbe) (w 0x1b5c54e423f8dc2 0x389211fc23f14d2 0x4c00684a1093a 0xee4327865703ae)) (q (w 0x54400186cb0eaa 0x1502159c023008a 0x7f456341938326 0x203c4018b730326) (w 0x1dc011866d008a 0xc15980c51b4e 0x203c6e38192861b 0x314186810d0cda))))) (q (q (q (q (w 0x8c02280030566 0x176437085448327 0x18e431f865718e2 0x1f7c0a880030fd2) (w 0xace0c98023008a 0x1e3c03f85ad09dd 0x1d642a582590542 0x10c40d582e706be)) (q (w 0xc36585e50566 0x5440c983cd0046 0x88413f42b3808a 0xacc11f42218c02) (w 0xc2f281930442 0x64e011804502a2 0x44009800d0941 0x1eec62681a30443))) (q (q (w 0xfdc0db86390c7e 0x114011819304c2 0x2fbc656402382a2 0x116011800316b2) (w 0x209a0c9ccbb06f5 0x20d1c7bb0f5e 0x171c43e8273063e 0x52418e400186fe)) (q (w 0xc7c25183270a42 0x1fa42e38b6b04e6 0xdfc27a80030d96 0x32ac000854f0c02) (w 0x32c404984f50532 0x32b402280a502a2 0x603b80030046 0x5264c186db1315)))) (q (q (q (w 0x171c10885dd0c52 0x8c0c986cb0f9a 0x5440228001079a 0x1b6c4d641b78006) (w 0x4d40a78141134a 0x128c57641419962 0xc3658b6b1372 0x6dc2a786010282)) (q (w 0x24c6568001079a 0x8c0018cb1008a 0x210c2a7400182a2 0x8c0018077036f) (w 0x25c09a83e28423 0x25e336887d0b52 0x464656837f0422 0x32c40a880771956))) (q (q (w 0x3f402280030046 0x6dc00142118002 0x6dc0a089b8836f 0xcd412c84c5195a) (w 0xb84173828d059a 0x3f410883cd0162 0x64c02280930002 0xc36580771962)) (q (w 0x2a62000c02302a2 0x2802022c8411086 0x112058ca070daa 0xba20a0c0770046) (w 0x128c30d83df048a 0x1f742e38b6b0bba 0x6de3e6800102a2 0x190c1158611003d))))))) (q (q (q (q (q (q (w 0x32a44c58407135a 0x5843f481410046 0x198400186cb02a2 0x1dc00086870fba) (w 0x11ba00fc1b701fa 0xb9c16c42118c22 0x1c8a12cc9730602 0x9641bf8691012e)) (q (w 0x7c37387f30422 0x1f7433081b701fa 0x58403b81410cda 0x1b2c00081510d0e) (w 0x3784101401f8006 0x281c37389f70612 0xc3658687003e 0x50400087dd0046))) (q (q (w 0x12d4466819a803f 0x94200855501d2 0x2d2c4e585dd064e 0xdfc493831f16d6) (w 0x3a63f485c70f9a 0x25e535809712c1 0x44c04b86d514b1 0x37e443e80e901fa)) (q (w 0x38cc0588abb06fe 0x8c0a88003003e 0x2940a080010d16 0x24c537401f80ee) (w 0x1b54535409792ce 0xf344b340b194de 0xc0416e841f0d0a 0x1a1c22081610946)))) (q (q (q (w 0x54400186cb0f9a 0x210400f845f0002 0x2aea074c02300ee 0x259c08681fd158e) (w 0x3a47198a6f043a 0x400f884108be 0xc03b81510046 0x7e12682da8003)) (q (w 0x3541cd8253149d 0xe8c57440238fb2 0x18e431f8dcc80ef 0x506198815281d3) (w 0x227a0a8c64312f9 0x23720b0c3fb0812 0x17ac65385cd08a2 0x7600e869a8337))) (q (q (w 0x223c2e78927112d 0xbdc1ec82871b46 0x272c190801b00b2 0x1f3c73883c318ca) (w 0x2943f8837f1696 0x1f6472140598286 0x80e26680e8836f 0x1b040a686f1148d)) (q (w 0x27242c2858b0c0e 0x73430c856f1b9a 0x8bc73d81a30392 0x5364be842d02a2) (w 0x1c9a0d1c1430789 0x163c02e41c98b9e 0x214a0e6c4eb0d92 0x40e0b08103022a))))) (q (q (q (q (w 0x331208ac37f1989 0x102445f416187ea 0x8761d184de8423 0xf0a12cc5810f19) (w 0x9fe1bf827384fa 0x9142c680ab0179 0x6e41ce875d0686 0x9d421e848707ea)) (q (w 0x53c1bf89c1159e 0xf3c1cc823106e2 0x2c4c26b8486817b 0xace38f84a4850f) (w 0x2e0a16cc58509dd 0x121a16dc3cf0126 0x7a16ec371079e 0x53c2f4401f81fa))) (q (q (w 0xc060a1827e85d3 0xe741cf80211b79 0x1e9c3ca87a3029e 0x132c2a88ab70bd2) (w 0xdc41e48486861b 0xd7e256884a863b 0xd961e4825b0759 0xdee21581210099)) (q (w 0xe6617082e308c1 0x9f425287730b39 0xeee13e8bdc8737 0x1b9412784ad0d35) (w 0x39c42c38172878b 0x42c4e543c78286 0xcac1c28da887bf 0x93c1e184570ad2)))) (q (q (q (w 0x9f434187e91192 0x109c1e4806487c7 0xf8e0a183e280cb 0xeb2058ce330161) (w 0xf2459e82610f7e 0xeec50943e9884e 0x277410e8a7907ef 0x2b3c4cf44018002)) (q (w 0x10f422d8a13080f 0x2cbc1fb8a791cda 0xfde00089dd0802 0xa1c4cf83f50619) (w 0xa6452083cf06c2 0x29e42c189f906e2 0x2562143c001043a 0xc94143830d9772))) (q (q (w 0x1b843f484d117ba 0x87453c84cb07ee 0x210c515883f14fe 0xa1e0008a130002) (w 0x2fcc22d82e9133d 0x132c00084d10e92 0x29e437b85088803 0x1eac5098401083f)) (q (w 0x28ac53f83f7050e 0x29d40008843107e 0xa1e0008a7714c6 0x10f44cf814f1c69) (w 0xfde53c8e6d0cb6 0x108600089dd0776 0x1cdc228c64f1b99 0x195c07488031046)))))) (q (q (q (q (q (w 0x298c2108a1288bb 0x1086000828714ee 0x93434c87a30bd5 0x2bdc2f789f90e3e) (w 0x267c0a7865701d2 0xeec53c83a30cb6 0x284c37087e90002 0x108453f88411456)) (q (w 0x29dc531828713ba 0x13fa1ddc001182a 0x1d442bb81c906be 0x13445ee8569064a) (w 0x23ec20f84cb0d06 0x118c42289231242 0x1fa40008a41101e 0x31421afc76b0dc2))) (q (q (w 0x267c0a7887d0f4e 0x28ac1fb80010cb6 0x284c336800106be 0xa24589435f8002) (w 0xb2c23e836715d2 0x232402f82450592 0x1dbc3b682750a06 0x10043d584d117ba)) (q (w 0x29fc4208a2b0dc2 0x132c0008a7706be 0x3f4242899e8513 0x5b44be803312b2) (w 0x420e83c9047a 0x1abc38182888067 0x29dc53183bb06be 0x1a6211ec001050e)))) (q (q (q (w 0x131c3d1819b04a6 0x53c38f82e90bd6 0x196c074899f0bde 0x8f453c83a30cae) (w 0x29ec520803313f2 0x210451586e10fd2 0x30541dd835f14fe 0x45318a77050e)) (q (w 0x1da0cdc0011426 0x6aa11ec65701d2 0x9f42a841ab8862 0x29fc10e8a791426) (w 0x210c41f86ed1456 0x4531819b0fba 0xa1e0008a7513ba 0xdc440186fd1665))) (q (q (w 0x20fc5158a7f15ba 0x1f74345880f1086 0x453a82870513 0x195c07442878336) (w 0x267a1ddcad106bf 0x10060a783f78cb6 0x8f453c8a131586 0xa1c0cd87dd14c6)) (q (w 0xeec53f441f8002 0x420f8a2b1082 0xeda0cdc2870336 0x1941014287879e) (w 0x19625787dd07d2 0x145207bc27d01ed 0x88c4ac4203884e 0x3dc4fc82030796))))) (q (q (q (q (w 0x29dc3718c1514f6 0x66c0d88a7913ba 0x29fc0d8ca130002 0x80e0008a75107e) (w 0x84c33a87b70099 0x2f9425786fb0616 0x203c41f8a7f15ba 0x80c3ee868b14ea)) (q (w 0x29d404e80010336 0x2f44cf42038002 0x284c2c189f906c2 0x295a05ec0010406) (w 0xc2e1fa842d1c8e 0xb2408b8039169d 0x5dc32f822d00be 0x122c08581e712fa))) (q (q (w 0x10f413a830b078e 0x2ee473883c3098a 0x2f44ac86050286 0x27e450980d906fe) (w 0x29fc2c1870106e2 0x17943f4883f182a 0x41018a750336 0x80c0008a750512)) (q (w 0x2760008a75013a 0x6e205ec0010361 0x45e109852b06c6 0x2f604e819b017a) (w 0x2be411a8c3508a1 0x5320d8c66d09ea 0x6c44ac8469003e 0x195c32d80e9133e)))) (q (q (q (w 0x17941cd8a790fe6 0x277436f809d0336 0x53600080bd14fe 0x1c7c3a182ef07c5) (w 0x2c4c31f895914f2 0x109c57b81c5047a 0x29040a689f9165e 0x29dc36f809d14f6)) (q (w 0x44ee80bd14fe 0x6c205ec0011426 0xd7c57b414d8cae 0x5344ac830113f2) (w 0x27740cd823d14f2 0x2f43ee8001013a 0x2f60008a130fe2 0x28ac32d8a27133d))) (q (q (w 0x27400080bd029b 0x195c16084508363 0xfda0e2c8030dea 0x27e40e28a79155e) (w 0x66c4208a7f0362 0x2f4515809d13ba 0x2f60008a130002 0x1bec3c3875b01d1)) (q (w 0x29fc56e8ad10b6e 0x3a6345880f1082 0xdc460380d908a1 0x27405e814d0e02) (w 0x450980010336 0x534597845c829b 0x34ea0a6c001013a 0x94412984490392)))))))) (q (q (q (q (q (q (q (w 0x1c7c32d88c9133e 0x1fa453d8a410bde 0xa1c4ac8e7106fe 0x6c6000809d017a) (w 0x11a40e2c2111395 0xc2c0d881510216 0x29ec1bf8e710656 0x28ac14389590d06)) (q (w 0x404e80bd1082 0x2f20a8c0011426 0xba2019c09d0066 0x2dc13a86c5098a) (w 0x1ebc509899f06fe 0x1be43f9823d0cb6 0xcc4fc815114f2 0x2104515828712b2))) (q (q (w 0x66c0a68a7f1972 0x453b80bd013a 0x8d41f840338fd2 0x42c6e781c4829b) (w 0xf0c1908deb12fa 0xdfc0a18e710616 0x1944fc87dd14f6 0x3a4515828712b2)) (q (w 0x27405e819b0066 0x450987e90002 0x9343a780f68067 0x1a6034810880cb) (w 0x765fb82530039 0x27651086e71421 0x2f64b086d512cd 0x3a64e086b10bd1)))) (q (q (q (w 0x42651986cf1461 0x5462d585b10019 0x5ca0cdc4a90b35 0x1b6435c41b183ea) (w 0x80e3ab8c90838b 0x7b2108cb8b0bb9 0x82211ec48707e6 0x33841e1420984ee)) (q (w 0xdfc07f810f0412 0x1b0402d82928513 0x1b941c442c18d86 0xba63e984a9177a) (w 0xc2e3d587b70339 0xcae51688411519 0xd7e08c84031291 0x1ce41b0c42b0bdd))) (q (q (w 0x27e400089fa8713 0xeee0008914876f 0x26821e3c4a9118d 0x2a121f1c1e90cb6) (w 0x37321f4c9df0dc6 0x2b7a1f8c1990002 0x4644e543f78f56 0x10863da8ce2883f)) (q (w 0x10841fb8b411045 0xf7e20683de8857 0x660bb801902e5 0x78e0f1858d0181) (w 0x5cc0bc803f0b41 0x16c053403f9a9e 0x102c21b44319a7e 0x10402186bc886f))))) (q (q (q (q (w 0x2a02020c46502ee 0x29d2228c83d0066 0x1f24709445d8002 0xf240cf82ec88bf) (w 0x198c32e82d288c3 0x234c0da889688cb 0xa8a0dac4d5092e 0x836124820d05ea)) (q (w 0x242c1e18385112d 0x1f340da87511afa 0x2b5a0dac0030fd6 0xef41df804301d6) (w 0x1fac2cc8acb01f2 0xc48a404384fa 0x15dc26484fe85eb 0x11be3e6884888d3))) (q (q (w 0x167a23ec8031899 0x133c35f4485820e 0x1772256c7ef0506 0x7d469744b58b96) (w 0x133e37382f4898f 0x379a268c1130f25 0x44c02c44d7840a 0x186c5b4869680b3)) (q (w 0x26ea26fc5e30f46 0x128436586d50d8a 0x67463544eb893a 0x6763b586cb0db6) (w 0x1b6c0ce87e118d5 0x195441f8df089f3 0x13f629e85470a86 0x13f40cc86e905e9)))) (q (q (q (w 0x13fe2a3853d0a86 0x193432382ad019d 0x266c07e8601042e 0x50c0a783271c62) (w 0x541e18457026a 0x247c1bf8c01137a 0xc3f484eb04ea 0x12443b58c6b0616)) (q (w 0x24242a2849d0936 0x66448a85c709fe 0x151c27e83f11232 0x67200ac5430a7a) (w 0x126c25080030fc6 0x13f41f889150332 0x1a2c2a1853d0a8e 0xa00ac391002a))) (q (q (w 0x13f40cc80150d96 0x245429e85430a8e 0x247c02c8954802b 0x1b2c36a85210126) (w 0x66424e849b0006 0x150c2a3854509fa 0x245427f89090a7a 0x13e417a4015802a)) (q (w 0x66424d84a10776 0x14f42a1854709fa 0x664267801513ea 0x151c2a1853d09fa) (w 0xb8422c8438802b 0x16f423c405987d6 0x2bec2548a72819f 0x4645b7419d8cda)))))) (q (q (q (q (q (w 0x3fc42542179bf2 0x2b2c6bf8472855b 0xbac2ed42f58d06 0x1ab417642eb8fae) (w 0x139c10142ed875e 0x9ce3f882728407 0x1e32185c3cd1861 0xff410444738aba)) (q (w 0x117e1bf845e87fb 0xb1a235c59508d5 0x2e4a23cc3c906e2 0x12ec0ad85250b5e) (w 0x30043d38c8e82b7 0x1d42ac8492899f 0x6fc2f180ed00c2 0x4340b9806902f2))) (q (q (w 0x1a639d842e80c3 0xb4a076c1590bf5 0x10be30a85810abe 0x27d2275cc1d1069) (w 0x334a27cc15f02b2 0x8b464044fd80ea 0x140e2628ae689ff 0x10f422d85191325)) (q (w 0x14ae03980f88a2b 0x2534497840f1bcd 0x79c11a8237045e 0x1d6c02580c28a83) (w 0xc3c3c680dd01c2 0x123409084590622 0xdd41188b3f091e 0x20d427984868097)))) (q (q (q (w 0xc3e0d7848a81bb 0xc461148cc7089d 0x20d2279ccfd0915 0xa4c16984591012) (w 0x10c46f0862b0eaa 0x1a1c07987f30402 0x1bb436c89f71402 0xc36586e305e6)) (q (w 0x1192079c2990ed6 0x712179c2010c56 0x29444ff84c50d06 0x30343c887490e66) (w 0xbcc50089ef0fd6 0x7162d880f313f6 0x6d22a8c65513f9 0x1af42aac61f0086))) (q (q (w 0x1a0c10685010142 0x15340e286fb13fe 0x1f343b58a0313e6 0x9f42ff84f50fd6) (w 0xbcc50086d913de 0x27ea0e2c0f313f6 0x27fa2acc0f308ca 0x1d24122833906a2)) (q (w 0x7141a281d90546 0x280413e86d90ab2 0x3cc4fd87f505e6 0x14ac49741c593de) (w 0xd1410083751402 0x199c3ae870e8a57 0x15bc27c878d1baa 0x38406f80a3013e))))) (q (q (q (q (w 0x1cc49782310b6a 0x14ec07989fb00be 0x11243338992813f 0x2bfa051c385077e) (w 0x221c04884a90956 0xbc4051889b1aae 0x9f407c82a50b32 0x1bb43f584631406)) (q (w 0x26c43138a088147 0x16443c6871f0e6e 0x1bbc4ff8bc50a0a 0x28c5008755181a) (w 0x27c07989fb0ed6 0x27e4fb86ed0a56 0x24425488391175 0x1dac2af85b5125e))) (q (q (w 0x164c5ec40a38dda 0x16641788851113a 0x3e415288851116 0x27cc25584fb15fe) (w 0x132413e86ed1406 0xd4072884c81bf 0x37c47e85df11ba 0x1e743d184c9077e)) (q (w 0x38b435f84ad0f4a 0x1d54500827d0d76 0x27fc399878d0e92 0x1bb43f58a0313e6) (w 0x1c1a06fc54d0f9a 0x15bc3c687910eaa 0x8c4025818301c2 0x1a2c2548091125e)))) (q (q (q (w 0x154404f80a301be 0x14ac07989fb0532 0x27bc0e289f70dda 0x12e07989fb08ca) (w 0x19ca04fcaa113f9 0x150404f40a38aee 0x1454243848d009a 0x27ec3fa89ef07a6)) (q (w 0xa64025894d01e6 0x3e44f7404d9402 0xd141ba892f00de 0x12c4a68a01009a) (w 0x25c432f8aa0809b 0x195423289fd09fa 0xbcc4fb804b129a 0x12e07989fb009a))) (q (q (w 0x1522026c5b11b35 0x80a04fc3630372 0x1ccc06b40df8fee 0x34fc21884ee81af) (w 0x3966be8d3881c3 0x1332079c1b90425 0x15920c1c7f5095e 0x1ec42fb851d0ace)) (q (w 0x80e0448da0838b 0x388a179c655076d 0x1bbc06f44ad86ea 0x17bc1bd8b8681bf) (w 0xedc3fa84650e6e 0x1e3227cc2f313fa 0x274416e83711066 0x210c4f8804b06f6))))))) (q (q (q (q (q (q (w 0xedc3fa84650e6e 0x27f427c89f9085e 0xedc550404b85e6 0xede306867e85e7) (w 0xae2179c5e505e5 0xbdc34e42b986ea 0x8de11b8bca885f 0x13e61e7821f0c99)) (q (w 0x27dc4bd812b12ad 0xab608782ac89f7 0x5061f583050281 0x27ec4ad810b12fd) (w 0xa9c1a2878e8217 0x1d5427782750afe 0x1bbc69f8431014e 0xfae3f08dae860b))) (q (q (w 0x3812277c0151235 0x12f4355451580ea 0x306a295c7e104d2 0x324c51c45419016) (w 0x44ef45499cba 0x7dc4d1455193ba 0x12a44d841f7927a 0x13bc37a85208ab3)) (q (w 0xd82290c49d0936 0xa340cb43618e82 0xb946f28a610d86 0x1a1c3f08261006e) (w 0x78a01bc6f7079a 0x188c23f4197867a 0xb963ee830883c7 0x722184c42306c9)))) (q (q (q (w 0x1bec02641c98fe2 0x6762fe819c809b 0x106a076c5d301d9 0x1fc4180433d8c8a) (w 0xd963708d928603 0x10da1e3c7d7078d 0x1eec2a0441b8faa 0x51e3eb8146886f)) (q (w 0x83223fc7ef04fd 0x12a4175420d8da6 0x15063f78e2c85d7 0x192072c7ef01c9) (w 0x1b4c07b40658da6 0x106608d841881ef 0x19a0adc08b02b5 0x1ef40e2406780e2))) (q (q (w 0x763ec801c838b 0x2aaa020c6cf0081 0x2a922aeca710dae 0x255a2b2caab0d9e) (w 0x258405e86d718ce 0x108c0cf826d0676 0x286a05ecce50416 0x4ca2b4ca110dae)) (q (w 0x323c0a44133872a 0x56c0948cb71956 0xf3c078818f0266 0x1b2c2e380010126) (w 0x4ce11a86010006 0x56e4f686e91569 0x19fa2b7c4c5088d 0xcb42b781870a1a))))) (q (q (q (q (w 0x137427284ef0246 0x14c40f182350c02 0x40ad85c7191e 0xcb609980030afa) (w 0x1a1c365800f1d05 0x143600181e30a36 0x148c107863b076d 0xcb428684ef0102)) (q (w 0x14c411a86010d96 0x40ad85c7191e 0x83e09980030afa 0x4a40c3865b02cd) (w 0x83c00580090112 0x15f40ad8c8f0a62 0x171c00085e50266 0x2e11a86010006))) (q (q (w 0x13bc09284470311 0x78c30084c509ca 0x1f1c62f41338006 0x1a1c099850d09de) (w 0xc365851b03c6 0x41427741338c02 0x14a401880f10326 0xf2c72881330126)) (q (w 0xc30082350016 0x2c1ca81308017 0xf443d786c481e3 0x14cc20b80f105da) (w 0x64c272828f16e2 0x1b2c27780830062 0x305a078c3c90006 0x32dc20e8149021a)))) (q (q (q (w 0x4066810596b2 0x2c00185c70f9a 0x336078800f0792 0x171c3e680010209) (w 0x1b5455541058006 0xa346328aba8263 0x54c02f82c7017a 0xc418483ad0416)) (q (w 0x4143f0826119ca 0x3c41c680cd01fa 0xf2400580030d96 0x22c0188104817b) (w 0x287205ec00b017a 0x33638a871309a6 0x206451089cb140d 0xf6461c40f1906e))) (q (q (w 0x941e182570642 0xdfc59582f70782 0x282451181431052 0x3342ef85dd01e2) (w 0x171c3e680010fd2 0x3c44b48cb70d16 0x171c2ee80010006 0x2fbc51140cd8f9a)) (q (w 0x416000896901e3 0x2f414c800b0199 0x25a40898a08819b 0x33404d83d48267) (w 0x1a3a04dc0bd0016 0x2c2bd800317de 0x42a4809b0006 0x26e0988ab48017)))))) (q (q (q (q (q (w 0x984672826d08f1 0x350205ec68707d6 0x193c00940cd9bc2 0x136c120852109ba) (w 0x334300809307ce 0x1b2c005868706a2 0xaac05340cd8006 0x1b2c06681318a5e)) (q (w 0x336001800b0b6e 0x16dc00186cb0261 0x2ee403d41318016 0x34fc6f0864f098a) (w 0x33434380030d96 0x336005813106a2 0x34fa06bc4b701ad 0x4c008800d093a))) (q (q (w 0x2c00186cb1bc2 0xcbc16041318d0e 0x1eac3aa878b0d86 0x1b2c098873301ae) (w 0x1a1c00585b70006 0x1772066c64f019a 0x12dc0eb40d79032 0x17941f383491ab2)) (q (w 0x2aac36c89ed020a 0x33400580030002 0x253422f8950820b 0x147c2628d03082a) (w 0xc3658371056e 0xd441308245096e 0x52606c8e308263 0xb4c414811301ad)))) (q (q (q (w 0x1ec093815319ca 0x171c3e6834d01b2 0x1e4439a804d0c9e 0x2c2db80030d96) (w 0x1340a481051076 0x193c00580030d96 0x20ec32b812680f7 0x41409883710c9e)) (q (w 0x1ee03d800b0b6e 0x348206bc6570051 0x171c3f485ed0d62 0x3344f281430006) (w 0x1ee03d89d31296 0x1b644b08bef1435 0x1ee066800300f6 0x4c639a83691b7d))) (q (q (w 0x52625b87330ba9 0x5341f38585024d 0x1b6441d814901ae 0x16dc00186cb0bca) (w 0x41432780cd0016 0x98a06bc07b0c02 0x1ec30080d70292 0x1b2c2f280cd0c9e)) (q (w 0x1ee00585b70006 0xc365800111bd 0x122a066c00b00f6 0xc7206bc22f0766) (w 0x26142678a01033e 0x1cec3ae812101ae 0x1e4415080010aca 0x1b2c03d861d06e2))))) (q (q (q (q (w 0x35e00585b70006 0x33406b864f05f9 0x472f8564819b 0x1ec30e814d018a) (w 0xf0206bc0030016 0x50c1bf8829087e 0x8bc18c8da713fe 0x33436780d71306)) (q (w 0x1fa40a68371018a 0x1ec001861d0016 0x31441d8108818b 0xc000807b0aca) (w 0x2a9437189ec818b 0x27543718a30819b 0x33441d852f0402 0x2dd40d940d78d96))) (q (q (w 0x1b2c06b83490eaa 0x80429740d78b6e 0x25a441d8951020b 0xc365800101ae) (w 0x31403d800b0b6e 0x196c0d18c548017 0x53c074407b8016 0x1ec00186d7133a)) (q (w 0x3146d289a6818b 0x31603d80030ad2 0x3846578da51965 0x179432d8657018a) (w 0x2ad2062c00300f6 0x26b206bca710dce 0x196c6d2899d0dce 0xc03d80c5013a)))) (q (q (q (w 0x27600684ee80f7 0x1f8422082610569 0x1df416740c58d0e 0x31401b86a5005e) (w 0x1a1c3f0844104c2 0x34a017c3cd017a 0xde0bc8177027e 0x18c42b80d30be5)) (q (w 0x28b201bc03700d6 0xa8a031ca2b00f6 0x103456c406b9ae2 0x4b406440e98faa) (w 0x27ac2898aa88293 0x44c2dc414d9442 0x61e64f850482cf 0x1f9c36c827d1581))) (q (q (w 0x39c05c8cfa8313 0x22144288847070a 0x231c01082fb04aa 0xb1a05cc68307fe) (w 0xf241308ce50416 0x6ce103894281cf 0x75e03d8655151d 0x12320f1c27d0b39)) (q (w 0xb3a103c371079e 0x4ac1578a0914aa 0x2632107c0fd0246 0x171c107824188de) (w 0xc365807b1536 0x288c07e80f112d2 0xc9c13a8456841f 0x24c122831f0596))))))))) (q (q (q (q (q (q (q (q (w 0x35c36d86e71696 0x1b2c2e38a5f156a 0xdfc07889690006 0x95e1b881a484ab) (w 0x95603d8a9b04aa 0x954504812b0481 0x2a6c2e38a23041e 0x3f4078896900f6)) (q (w 0x4b40928918841f 0x22140e488468483 0xc7c349802501de 0x28245a58b6b06fe) (w 0xf3c51183cd1476 0x171c52f80fd041e 0x3c44b480030f9a 0x69454d40ef8532))) (q (q (w 0x25a41e7820f80f6 0x10ec427425581e2 0xdc402b82970622 0x159404982db0062) (w 0x330a02bc55d0136 0x26e1b88ca50696 0x55c131cda5135d 0x3bc04d80d7000a)) (q (w 0x95410780571446 0x1600180f112d2 0x1d540498b810429 0x1465b8cc106e2) (w 0x25a400186cb00ae 0x16107825501e2 0x288c00284f904c5 0x1ec2f280ef041e)))) (q (q (q (w 0x34fa002c0f112d2 0x33436c8aab0e0a 0xc00289ed02b6 0x2f8a002c5c70fd2) (w 0x22d202bc0fd0256 0x29340c5838d0112 0x3be0898e54819b 0x1f3c5cb81031695)) (q (w 0x2a3c0028a8081e3 0x57c0ac89188207 0x56e0158d4282af 0x35c660802f0ab9) (w 0x195454d402f8d96 0x83e55a883f01af 0x24c13089cf0e02 0x17fc092891909c6))) (q (q (w 0x4b45408005151e 0xb3c3c18170842b 0x5c638083db19d2 0x1c040b884e107b5) (w 0x97c54d8c611a86 0xc2c0af815703ae 0x1454785ff079a 0x2a3a0b8c0931502)) (q (w 0x83e5408005041e 0x1c0454d8257059d 0x24c1e6820f1816 0x17fc092891909c6) (w 0x2a040028a8f025a 0xdaa0b8c171042a 0x24fc547420f8f5a 0xd1a10aca81000a))))) (q (q (q (q (w 0x195454d81a508ee 0x2a040028a8f042a 0x95e3d88e7284ab 0x69461284811a59) (w 0xabc0c781d71536 0xf341d5820f04aa 0x18640d442559502 0x34741f781c304c7)) (q (w 0x199c12a815910b2 0xeac5408005151e 0x6920e1c3cd04ae 0x9561e6815b82b6) (w 0xabc6ec8729030d 0x29c4017805f011a 0x852046ca8102e2 0x350c61284770eba))) (q (q (w 0x17f454d8255034a 0x2a3c1d5820f0386 0x61e54083cd000a 0x48432e8ad50639) (w 0x6946a1821f0452 0x174c0ab885904b6 0x2a3c0c3825f1232 0x6120e1ca81000a)) (q (w 0x55c1e681c3011a 0x97c5408005151e 0x1454780d7030e 0xbac552408d9502) (w 0x31a06bc24504c2 0x263431480d70156 0x6946a1822906e2 0x62c0c285fd1536)))) (q (q (q (w 0xbc046815f00fe 0xf345408005151e 0x178a046c17114e2 0x35c16786fd193e) (w 0x18a46a181a506e2 0x4ac4c680fd079a 0xbc0468125055e 0xbe540817114e2)) (q (w 0x2a6c046c1d71501 0x2ea017c02f018f 0x178c2ee85c90b96 0x57c2ff89528177) (w 0x56c1e581a481af 0xb5a046c08d1536 0x31a0adcaab04fa 0xd1407c40c7834a))) (q (q (w 0x19bc0668aab009a 0x19cc17c8d431bb2 0x62c02f865d0cc6 0x18a411883cb03ce) (w 0x145478229131a 0x2a6c01789ed1446 0x2a0404680c7046a 0x5c66ec8672819b)) (q (w 0x15c2e285fb09c6 0x18a411881e70482 0x2a3c3fa8229131a 0x8d454d87cd000a) (w 0x15e540808d018e 0x350c6ec866f02b5 0x2a9433982f9098a 0x1f8432e86630bf6)))))) (q (q (q (q (q (w 0x288c02b80cd0f62 0x8c401781e713da 0x2a6c114898d0c52 0x1fd404680c7046a) (w 0xbe5408005151e 0xbe42c880bf1bb1 0x17e432e86630ce6 0x2a3c017815702f6)) (q (w 0x18a411881e7000a 0x2a6c5408229131a 0xbe04680c7046a 0x2a3c01785ff02e1) (w 0x18a411881e7000a 0x2a6c5408229131a 0xbe04680c7046a 0x9d413e80a71555))) (q (q (w 0x13d40b4860680af 0x32c41b835a811b 0xa9c15282f11ada 0x3384454803704f6) (w 0x15d446e8539109a 0x26cc283896d101a 0x2a0c0b78a8f142a 0xa645448a45004e)) (q (w 0x1d425486e50d16 0x27ec080811101fa 0xde086897f0226 0x135c0bb804701a5) (w 0x15d429c88e5040a 0x14544d9850712da 0x20dc03a84a90dca 0x27ec0138a89148a)))) (q (q (q (w 0x66205fc68b09a2 0x11aa063c9c90486 0x16e42f1896d0b92 0x25fc32181a1151a) (w 0x135c0f381fd1276 0x2a24522808d02f2 0x9c54180750952 0x2a3c34584d113f6)) (q (w 0x38044bf40cb817e 0x2a3c3ef80cb021a 0x27ec0138a83017e 0xdc05fc68b09a2) (w 0x2dcc40280c6806f 0xdc0468be103ce 0x13444fd84330c86 0x2fc51640cb951e))) (q (q (w 0x194430d80c6819b 0x79c0f489a10bc6 0x1d4254842702f2 0x9c54180cb12fe) (w 0xdc04684d113f6 0x31e066868b151e 0x8bc4b685910cfd 0x178c30d863312fe)) (q (w 0x9c54180c70952 0x23426889fb0d16 0xde01b80bf145a 0x93c34086530549) (w 0x12ca046c6e5078a 0x131404640bf80da 0x27ea036c0bf00da 0x17a2046c07b0caa))))) (q (q (q (q (w 0x27ec4c98c85027a 0x27f205fc6550cb6 0x12c50340c785e6 0x27f441c883f1412) (w 0x5cc32f840e8197 0x264c09d81f508ca 0x20fc5048a070cce 0x27e44a689ef1072)) (q (w 0x32c06389fb13fa 0x14ba063c9fd170e 0x27e2065c3710dee 0xa5a046c0c7011a) (w 0x97416382cf009e 0x33aa027c3690dfa 0x30ac0f640c78b12 0x24a40ea80cd813e))) (q (q (w 0x8d41e587df084e 0x109c3ef80cc81a7 0x76c24340cd86e2 0x3361e58427019a) (w 0xaa035c27700d5 0x195c1f841018796 0x34cc4d041118c9e 0x35520abc43d08b6)) (q (w 0x7c449d415b8cae 0xf4c15f823702e6 0x17bc244848b0a22 0x2bdc03b83a30fba) (w 0x256c32d89a10276 0xdbc49d416f942a 0x277c1fa81f10916 0x2a1c23f8a5702e6)))) (q (q (q (w 0x44c4d0813b02de 0x256c046865b06fe 0xd846b38af70242 0x44429d863f0b5e) (w 0x2a0c50a84f514e6 0xfd441480be82df 0xfc431f824315ee 0x285453986070c9e)) (q (w 0x66205fc65712b6 0x18e431f81718cae 0x25fc1fa841e830f 0x70e4d48ae90343) (w 0x2341cd8a850fba 0x277c50a818715ee 0x5bc35780bf050e 0x2a0c41b8a8f0656))) (q (q (w 0x75e5398a8d107e 0x1c7c54284a91181 0x1dc2f7808d0fba 0x193c1f8863f15ee) (w 0xe8c539865713be 0x90c1f841fd950e 0x7f423686070c9e 0x75c54383a30cae)) (q (w 0x2a3c0b78a650dce 0xcac41f88371506 0x7f4532416f951a 0x142436586f50dee) (w 0x2b4454241d7950e 0x23453984f7030e 0x2fc14380d313be 0x2fe0eb86af14ca))))))) (q (q (q (q (q (q (w 0xb5c05080430ea1 0x277c13e85010c3e 0x2eca069c683148a 0xdfc0898a570242) (w 0xdc4046895b16fa 0x34c0ea846d0e02 0x16dc08b8a73150a 0x28543b580bf09ea)) (q (w 0xd3407940bf83ae 0x1b5c54289df14ca 0x75c05f86cf0db2 0x118c422892111f6) (w 0x203c336816f0ed6 0x34e3ad8198817f 0x16dc31c863f0f0e 0x2a145328b530e62))) (q (q (w 0x200c36586cf0dae 0x18e431f80d281e7 0x200c5a986fb16da 0x18fc08840d38b6e) (w 0xbd408980228223 0x1043ef83f5011a 0x1cdc0f988230bde 0x193c32d83f11342)) (q (w 0x44419b865712b6 0x29cc0698a850d06 0x1f9c4018a451512 0x1f94097402381e6) (w 0x9441cb8d4b0b92 0x66c025894908d2 0x1f7c1fa84a9078e 0x208c2f78a730c0e)))) (q (q (q (w 0x15342d987370cfe 0x203c3b58a450332 0x2a143418a651006 0x1f2c01186570c9e) (w 0x61c07987e7150a 0x1060a0878c8047 0x12e401818716a5 0x10639b80410bdd)) (q (w 0x195c0cc85b30c7e 0x2a1c736864f0eaa 0x2fc516804b0046 0x404046402382de) (w 0x12a430388c1017f 0x277c38f8a6514e6 0x19bc065878d0c5e 0x19fc54287550402))) (q (q (w 0x112428540d38b66 0x374c4e5837f1596 0x122c50a825107ea 0x2a241a38371011a) (w 0x1b3c34187e7148a 0xca422483788223 0x285405085190c3e 0x256c08889df0492)) (q (w 0x232434b819d004a 0x2a2438f873b0242 0x2a1436786830ed6 0x256c6e4893a804b) (w 0x2343a481010572 0x277c50a80650142 0x34c5438025150a 0x16cc33f865b1342))))) (q (q (q (q (w 0x2a3c3e4883b145a 0x25fa088c16f0046 0x122c4ad81af07be 0x28543ae8833040e) (w 0xd1c1b8808d0f1a 0x34c54380250222 0x16cc33f865b1342 0x20ec51687c902de)) (q (w 0x960ad8023151e 0x34e08c840d1395 0x446320863b02e1 0x285453980d312fe) (w 0x45e5478347011a 0x4444bf81190a6d 0x45c6e28a730c36 0x2a3c41d8a2d004a))) (q (q (w 0x1554666412f8046 0x2914544827d0142 0x193c337864a82e3 0x1e8c3958171150e) (w 0x25fc08685dd0f3e 0x186c6a787c90ed6 0xdc5328a8f1366 0x28544ad811114e6)) (q (w 0xfa4097808d0202 0x2a14012811713be 0x2a3c41d8a2d02de 0xa6c02640258046) (w 0x9f46aa803786a2 0x41454386d90cae 0x25fa088c5b70df6 0x48424584cf035e)))) (q (q (q (w 0xdc41a68131011a 0x1bec08889df068e 0xfd40ab848a8223 0x234089837f14ae) (w 0x45e3f5834706e2 0x10f422d85191341 0x18cc1f18060825f 0xf4c1fa842512fe)) (q (w 0xd14097848d0916 0x1d41828a8701f2 0x299408b89df0dda 0x1a2c3e481690222) (w 0x226c08e884c80c3 0x112422581450296 0xf0c20d865b1342 0x2914544827d0a26))) (q (q (w 0x404046837f0fd6 0x10c463382d881f3 0x2a1c3aa82011a7e 0x3e6030895b01f2) (w 0xf3c22c804f0241 0x3e44ef809b040e 0x29cc50a806112b6 0x2a3c41d8a2d004a)) (q (w 0x232011c16f0046 0x34cc4ad4025833e 0x268469a843d08da 0x76c046837f08b6) (w 0x1bd4532404f942a 0x144c54382eb0a12 0x13c4ef83e91b8a 0x1ce42f7861b14e6)))))) (q (q (q (q (q (w 0x6e450a808d150a 0x11640ed84af0242 0x3134013404f887a 0x186066842712b6) (w 0x272c4bf811914e5 0x2a1462683f5085a 0x18404687cf00ca 0x1867368a871006)) (q (w 0x26e02789df142a 0xfd4216810b14ad 0x23450a848b06fe 0x26c236858306e2) (w 0x20e45168a8f009e 0x5bc0118a831086 0x25fc0f38b0a8047 0x89c4d0813b045e))) (q (q (w 0x2854011823512b6 0x70c046404f94e6 0x181470d409b95ee 0x299425182dd0e02) (w 0x3dc4ef83c7118e 0x3365398a890d5e 0x1dec0668e6d150d 0x1c7c39c8121106a)) (q (w 0x26c3d5837b0bde 0x32f4542808d1006 0x26e5398af715a2 0x1b2c3678509150d) (w 0x2b445428a150136 0x964691409b809e 0x1d54100845b103e 0x3702066ce6d043a)))) (q (q (q (w 0x25fc53280f98232 0x256c13a844d05b6 0x1fac21e8157173e 0x11340d0410186fe) (w 0x165c339410b85ba 0xfc6e0813700f2 0x44c0b98179003a 0x277c080810b12b6)) (q (w 0x2341bf80e500ca 0x79c5228a8919ea 0x29cc3e6861b0046 0x33454386830d9e) (w 0x760278a830136 0x256c08980a3007d 0x277c2c182dd011a 0x1ce4410812100c2))) (q (q (w 0x2a243678683003a 0x2a1c30d802303ce 0x1fac541809b019a 0x2ca00ec04f14e6) (w 0x1840dc89df0eba 0x1cc404f84af189a 0x2a0c401801d150a 0x29ca00eca15009e)) (q (w 0x4ec01181e71616 0x256c4bf89a1142a 0x2a0c5b0822f044e 0x8c00e8a8d107e) (w 0x1bd4082401d88c6 0x434539403f8b6e 0x256c541822f12fe 0x74547883916c2))))) (q (q (q (q (w 0x232027c02308c6 0x79c0b9406199ca 0x89c4d0804f0276 0x20e45b0895b1506) (w 0x74547802308c6 0x19dc020404f942a 0x1d5432b81990cf2 0x30da020ce6d0c9e)) (q (w 0x25fc08c804b1b8a 0xfdc5f9875d032a 0x23453985ef0282 0xcac39b88230fbe) (w 0x210c541863f1006 0x13c516883b151e 0x12c2818a8480cb 0x10454380f30fce))) (q (q (w 0x2a0c41d8a8f0046 0x13c1958a2d1086 0x2994254821680f3 0xdcc11c807907ce) (w 0x1d740ca897f00ca 0x2fcc32d808d0e92 0xfdc53981410fbe 0x18fc39b85ef1046)) (q (w 0x12c54287cb1006 0x2a0c41d8a8f0046 0x13c1958a2d1086 0x28b44218a8302b6) (w 0x200c6b14065809e 0x28b40f38e790fbe 0x196c4d084450046 0x20ec54788431506)))) (q (q (q (w 0x156203cc04f145a 0xa843c68a650e3e 0x18e433e81990eb6 0x3cc0258a850c36) (w 0x2a3c0118041150e 0x28b44218a831076 0x26e032804f0656 0x1c7c15083c714c9)) (q (w 0x26c0d588230eba 0x3cc0258a851006 0x2a0c0118041150e 0xee43ef80651086) (w 0xcac516883b151e 0x12e0468a73009e 0x24ec1198d4912b5 0x12c4ef835504fa))) (q (q (w 0x8c0208a8700f2 0x2a0c046865b1342 0x28b441d8a8f1086 0x10650a804f0656) (w 0xdfc0278df91459 0x110c4d0404b8082 0x25fc115821b12b6 0x28b44218a830096)) (q (w 0x29cc0208023009e 0x109c0464023942a 0x12e0198d988083 0x1e62027c6291501) (w 0x16dc0ae8d5900a2 0x1e60008a7e80cb 0x6c204dc56b19bd 0x38e44d6809f8276)))))))) (q (q (q (q (q (q (w 0x350c0198a8d0cce 0x2a3403d8a7e8167 0x2cc54c80cd8caa 0x3ce3318cde8167) (w 0x25c1b38e0d01e1 0x262c1408283079e 0xcf414b8b9f029a 0x10f4090845508b2)) (q (w 0x3cc3f58a5b155a 0x138c05989670cba 0x2a3453784e11552 0x2b9a080cd4300f2) (w 0x4165548aa30326 0x2c4c4c583f517fd 0x4143ee873d071e 0x13840808bf30e92))) (q (q (w 0xdfc3e787eb098a 0x3cc53f88030fea 0x350c03c8a8d0cba 0x1584215410194de) (w 0x3b410181c50abe 0x197407981010bf6 0x2cc3fa89670bfe 0x350c03c8a8d14de)) (q (w 0xfd420f898a8203 0x157c2b085ef1c16 0x3cc25c8a7f0a3a 0x1e454685ff0cba) (w 0x56427785f90112 0x1e4546810102be 0x2cc4b38a6f1a86 0x2c32a8a8c81e7)))) (q (q (q (w 0x2cc0798a7f1532 0x35c27740b394de 0x32079cd5d1a3a 0x350c54c41018cba) (w 0x1e65468079019a 0x17fc07941058cce 0x1f7c6a140f38796 0x60c30a8cde8217)) (q (w 0x33d44f5856b004e 0xd1c3ef842715d2 0x26a088c5e51a86 0x2ba458981830c2a) (w 0x3cc08889668137 0x2a64059808d14de 0xfca079c079019a 0x4460a98121176e))) (q (q (w 0x45e09281591861 0x350c59e829f19e9 0x17fc271815f0842 0x11dc19d893e823b) (w 0x32410782c5033e 0x474277812d04be 0xf2454c8229022e 0x3f40b68d42825f)) (q (w 0x4bc4b3813b02e6 0x2340f389ad1532 0x17c6888096825f 0x3340598a6f025e) (w 0x79c08289ad00f2 0x42c1d6409781e6 0x474277412f8716 0x2a641148117023b))))) (q (q (q (q (w 0x70408841178792 0x45c11d810b08c2 0xdbc1c5812f04be 0x12041ae820b06ce) (w 0x23453783c9012e 0x1e40668a990166 0x26a04bc0f3020a 0x26e3f08d43084e)) (q (w 0x4164f585e5004e 0x23409681250239 0x2a62085c2291532 0xeaa04dc08d0136) (w 0x2bdc085811799ae 0x350c3ef84271626 0x42e04683cb1532 0x109c589811715ed))) (q (q (w 0x259c04d810a822f 0x1e40798097020a 0x2cc04680cd1532 0x24c018407994de) (w 0x1e603c8a208063 0x25e0468bbf1c8d 0x2e4ac800b12b5 0x26e4bf807b12f9)) (q (w 0x2ce0cc807b1b99 0x336543807b14f1 0x298c03d865514c9 0x441c800481e7) (w 0x42e0ef808c820b 0x52208ec02f12d1 0xc53a412f84ca 0x720a4ca830263)))) (q (q (q (w 0x1174541401d8066 0x55e25e800c829b 0x26ba013c0270119 0x1b1a0adca71098e) (w 0x120aec75709ce 0x19a0b6c00105a2 0x102c1fe416f8276 0x33540464171814a)) (q (w 0x74419f81bc8307 0x6661228b96830f 0x6764ed84a913b9 0x127a0cfc1431a29) (w 0x4404e41a1801a 0x4ec0ad409d8026 0x68600881a082b7 0x6ae31e86450139))) (q (q (w 0x267a0d8c56d0629 0xe4404b897d08e2 0x6f6212808c812f 0x19b467a829f15ed) (w 0x15dc07284968383 0x1a4c0ce866f13ca 0x2eac2f186730f46 0x1fac4f3853704a6)) (q (w 0x277408c837f0c52 0x278c32e80290a9a 0x27ac331837b189a 0x7bc0e0808d107e) (w 0x27b440186671322 0x4144ef87f51072 0xa2082c1ad13ba 0x27ac3318b550cba)))))) (q (q (q (q (w 0x2fec2168551107e 0xa64e9810512de 0x19544ef807b13b9 0xa601489e1020b) (w 0x122c246842507a5 0x5e60898178833b 0x37f20e0cc530119 0xf745eb41c38dea)) (q (w 0x71608987a50f46 0x2784421802913a9 0x37bc41a4029820a 0x4ac04641058eba) (w 0x7461c6808c8257 0xe0a0eac3cb0119 0xe9c16641d78de6 0x96c04641df8592))) (q (q (w 0x7f61d6808c83e7 0x232101c3b10119 0x105c0464205875e 0x82e211808c840f) (w 0x23210ac3ab0119 0x4b40464125824a 0x85e3ef808c825b 0x23210dc7e10119)) (q (w 0x97c046421d8792 0x8ce1c5808c8457 0x23211bc2610119 0x9a4046423984ce) (w 0x90e1c8826a8483 0x232124c39104e1 0x20b404642558752 0x96e5bd808c84b3)))) (q (q (w 0x23212ecc410119 0x31cc04641bb8376 0x98662e808c84bf 0x10ea132cc610119) (w 0x37fc04642678722 0x9ae57a808c84d3 0x232138caf70119 0x79404642779b1e)) (w 0x7ae0f5808c83cb 0x232141c9b50119 0x2b8056 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,6980034645),(2,138546787311701),(3,1805979735667294212),(5,1013427577392660504),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496881),(12,17593863946245),(14,16980295873),(15,76472675329111253364154409),(17,1753174),(18,106115557081140),(19,8412152194057900466201),(20,1376296),(21,1085473625417711668),(23,138550613057660),(24,8449514115399096279193),(25,2072663),(26,468396903785209861),(27,72846230163915598259888166),(31,1085494518890438849),(32,139101174472756),(33,1159778962943551258738347160251385130154008580),(34,16107962433),(37,6510272596),(38,1085493418036633776),(39,1134975282328608797),(43,76171218997757654090457127),(44,1135012122142826652),(48,1031430430090666036),(49,123709420994624),(50,4888635188179817624188368344113312),(51,328779816906178577),(52,8892375591354986004653),(53,35667148849124362691092516),(54,4990062091776756961101702737764357),(59,1139544861647274177),(60,131954348261448),(61,15100207189),(62,522476387627212868),(66,5111761501465224958596606862622853),(70,1474612),(72,3837359656632179826705),(75,5829873735017133449238),(76,137455128600766),(77,123709420699676),(78,131956026753228),(79,436879402505281556),(80,495452590638030889),(81,292185285143130410514874228768),(82,67),(83,132506655170726),(85,55617081744409742328144007),(86,4058752127206894788649),(87,35062686146509022329151556),(88,131956832010345),(89,1013429777288773836),(90,8264843990133075779605),(91,4353679326865300643865),(92,723424706477552024411931229808011762198397113951146123270),(93,287234129043011769866463117318),(94,72846340961489029965455529),(95,1085473623807041588),(98,70126220964844823924514948),(99,126457260597391),(100,7121289988698641997972),(101,1085494517749522601),(102,126458938441830),(103,8892344074404938391697),(104,9335083948771768139872),(105,562996686356914205),(106,454899300049461268),(107,7933005276386017091719),(108,1085495067438293168),(110,5071211539956281620081358929363128),(111,1085494519158989007),(112,8892371100950370828488),(114,3837386691972967055367),(115,8560320680630919962790),(116,562979093835128857),(118,9076770979995400216723),(119,3210116303932994347033),(120,262463237633904823839481896966),(121,15101132872),(122,8301904131263621701780),(123,35062759942494163139207209),(124,3726656680789191073821),(128,118211326083205),(129,16913186940),(130,9224480054870099493039),(132,1035953271506542656),(133,9335178533707510562868),(136,7121289987050045800602),(138,454896551404675113),(139,626471413208862993689460777108),(142,138550612819992),(144,12953575596),(146,84122639949876),(147,981897982156210240),(149,86321931657268),(150,84122639835188),(151,7121289988699245977733),(152,123152282419287),(153,9297969744653746610197),(156,3025504735912993669139),(160,12819341489),(163,3837386693624248025165),(164,123159664459872),(166,139103255052384),(168,1085487370991116421),(169,12483674284),(171,1031444175261311109),(173,5111662443893080203132202519879705),(174,8892375605649576943782),(176,851235858467405865),(177,7083837972274886156308),(179,3726625153942532038681),(181,869283249305419806),(182,53332153114644),(183,328793011448389649),(184,2535563662182935433296210846433284),(188,382835107532316680),(193,465521069196382937781298036788),(195,869295895300276369),(196,463909248217456662),(198,76171219038349435975631020),(201,131956832239721),(202,139100905914525),(203,12818972815),(204,743157714217525301),(205,3837377684775725768740),(206,58337681351879771441832088),(207,963857185367072791),(208,981900731069595794),(209,86867257270295),(210,16913006689),(213,1139542661952815261),(215,106115557081245),(216,71334777741484990446018724),(217,9297807599672186118169),(218,5624963662254728189537175011782602057928374680573178546536452),(219,454892702778335252),(220,139101174472878),(221,139100905914420),(222,106115556941876),(224,846777896021688341),(225,8892402627247341117606),(226,4280099543094510657561),(227,13691510880),(228,5838921747),(229,8486204891529061244949),(230,609136323133350497794323972231),(232,12013690932),(234,106115288473652),(235,69823915592356634778050729),(236,1108018015457779889),(237,1139543209829458101),(239,70124376051729629281689736),(240,123160135041180),(241,3800484172986658979881),(242,9335160519309470924852),(245,869295893823758388),(246,132504104681649),(249,95119098552372),(251,8264852992934283845665),(253,711647912471830561),(254,9002857885867223318580),(256,132506654875825),(257,9002839868169239298100),(258,9002857885867223187508),(259,106115557187636),(260,2150098843603716459575852614696964),(261,106115557072948),(262,4280108551390592573478),(263,1130504673687797908),(264,4280059002999605207060),(265,9335137994714801250492),(266,846777896022474804),(267,16980549684),(268,1139536614571491485),(269,16443547700),(270,106115288604724),(272,124809201172684),(273,463918594066292761),(274,8301904129064263073949),(277,92919806599220),(281,12550823988),(283,125905424130100),(284,125905692565556),(286,619042864544620918604867977370),(287,126459139653737),(288,125905155432500),(289,774711505958502453),(292,1026913085091250229),(298,103914923008052),(299,950360688592978068),(300,7969862720892540354612),(301,8560158540048412770356),(302,846777894210412596),(303,8449437545956878884916),(304,1022420481855488052),(305,102265185861787),(306,1022418281489924148),(307,1135011021691519029),(308,8449437541009076674612),(309,139102986403892),(310,1040433780048076967),(312,139102986444852),(313,3800421122591674408982),(315,869298640253255708),(316,454899300049502253),(319,4353895502397200211990),(321,76473671809121789301555252),(322,262460819745340580137078677510),(324,540388006933486951092680707865685717622805),(342,14499438108649850052614),(344,869283249036984348),(345,1067409743314067497),(349,6789217066326187810969),(362,8449478080004806123673),(365,8892235973167320187033),(367,307041168638452088749129302044),(370,9335097462319832735945),(372,37782658546659549269008425),(373,3837377681477190885412),(378,292185285143143903719422550048),(380,1135026966690889852),(382,1035947774888738918),(384,3800421122591875735577),(387,9335151485721332916377),(390,684594977753841719),(391,7121298993149788815517),(392,869295894964707481),(393,130302598054029),(401,35667370430758769427669039),(409,65289890352963815388422277),(412,60480052568102),(419,106115020169376),(423,869298094524932256),(424,1085493418036633764),(425,58336611337101117405700117),(427,1035953273654026336),(431,382843356084346909),(432,1139531665762689197),(434,454910296508121096),(443,1139548161256030396),(445,1139545961829769405),(452,1139543211641413805),(455,1139548160047816861),(460,105565935476894),(461,4169428086949006450729),(465,139103724642493),(466,76171219011325635698483372),(474,7084410015749225414812),(477,1139490979067232343),(478,34088551759894),(483,3984965150914137202761),(488,1112492474403037332),(495,562980193548083225),(496,1139544860976062652),(498,8264952076524132671509),(504,1139530566855147724),(508,1026943871617933408),(511,4280113056093489889316),(512,1013357750551765015),(514,3394583752918373408805),(515,5829562986643449110581),(521,563013729055580196),(524,4280027476153818587141),(525,562979093835259945),(527,382838957366747165),(528,1130522268155822230),(535,35062833733974058477264941),(536,132506655170695),(538,123158188236896),(539,1130530513351966886),(550,106114214764697),(551,7121271971552024567961),(552,62128917241940),(553,76473450452639872719429652),(558,139103254085719),(563,307041168638452088749129244700),(564,35667149065323535231688772),(568,139627533044989972),(569,8892402629995449065648),(570,108308070047764),(574,139104396026044),(575,463901001746030614),(577,9335047910077265846336),(578,14647097636781151133702),(584,80273342496835),(585,30225949719762040749342724),(586,3689691127350883926025),(587,32039670540121858879045636),(588,37480832969660160073408558),(589,108311694327940),(590,109411205955716),(591,116008275722372),(592,124804368744580),(594,486445391383273513),(595,454892702778163205),(598,8892199942722308776081),(600,72845750530553640209686664),(602,522468140014272531),(607,15053101672080754704428),(608,125357748953220),(609,1108018015122235569),(614,139104731390142),(618,12027664488512367419398),(620,1085494518957662409),(623,5131915130241330066743891478478868),(629,5071211539954916488957361105666192),(631,131951194325124),(632,1035941177416278150),(633,477901681171653228443292024854),(637,7379368705414207340568),(638,3579051196402905620505),(639,8892199941622528712849),(640,3837377684775725506565),(647,69822882543159460287029401),(649,463904850171043881),(660,68009493773195773224362132),(661,8707894651364148945029),(662,131954818482281),(663,1085495069048963248),(666,35062833733974056664997893),(667,414377898519330836),(668,15053020595190753755202),(670,112709740839044),(672,4058752127205888016406),(673,113809252466820),(674,981897982156275784),(675,120406322233476),(677,8892371076208741654664),(679,1080989269927731296),(681,3837386668332527419400),(686,1135033563357347945),(690,1135033565236396137),(705,1139543209829376169),(720,262473817100029646078455365636),(721,463926290647785513),(723,76468284715779237832204329),(732,454910297112125460),(736,137454927274174),(737,860244157368016937),(744,74357940935341591244529842),(752,414377900465750036),(753,50583239688212),(759,139104060407996),(762,76473561187226685007274180),(773,1139548161054449852),(783,463926292258414633),(784,1035951070872674400),(790,85770296369245),(815,1139543210634780829),(818,8301904132363334844569),(823,1085494517548261569),(836,15436906723),(909,869278299288141848),(918,13429788193594314162220),(936,1648379043718479918),(944,8523364151435908554902),(969,3726625148993387438100),(973,531454996156563478),(1044,382838957366747161),(1061,1769950938648330244),(1062,1787965337157812228),(1064,1751958533056086060),(1065,1823994134176776196),(1066,139104060145843),(1067,1842008532686258180),(1083,4280113054993776877613),(1101,1783483730447679532),(1103,1819512527466643500),(1116,3350845),(1123,4280131071041889673284),(1124,59380540940324),(1125,1139514613868970012),(1150,522470889196527684),(1152,80273342496875),(1158,309520072507491574996653285412),(1159,1026900988382969956),(1161,900800198816596040),(1162,80273342496852),(1163,864771401797632064),(1164,1134987379439861884),(1166,963850593599782998),(1167,80273342496822),(1188,382843355748802580),(1194,684627416702812184),(1229,711649014467035166),(1240,3984965149814021595204),(1243,4612194981816908292169),(1245,1035908187637710950),(1248,47832447107094),(1253,32989040254996),(1260,1008886589873487968),(1286,126459138875433),(1287,126457260343401),(1311,463926291520200745),(1313,3837377668281373466665),(1315,626470203840285489743847989396),(1323,32988906012692),(1382,531458844581601302),(1384,139104396026076),(1395,4353927054535982620742),(1405,977365238222078024),(1406,64987179143083960426365063),(1417,139104597409980),(1425,106115691282516),(1429,382836208453320729),(1434,8892199942722308997289),(1435,968384434159108228),(1438,1139548159443738805),(1439,869295894964723865),(1445,30240126828564),(1450,1139543210634739869),(1454,382851052867067924),(1457,72846340790327503502999688),(1458,725165861937872960),(1468,139104060407987),(1474,9334921797191997825177),(1483,522450545815232548),(1487,531458844581601318),(1493,436895898602479645),(1495,8412616123095850721344),(1499,16845750444),(1519,864776896871931929),(1524,382843355748802585),(1525,34088551882790),(1526,247720521641435143),(1529,139104731644094),(1538,671100122327326802),(1540,3837359656632179695633),(1542,1085498367650930864),(1546,1867893),(1551,3837377677628094578708),(1553,9335160518762198188206),(1563,292763115253374996),(1571,2064501),(1572,3837251556495415607313),(1574,1139548160853319868),(1581,1071983718196297894),(1585,1126035159524974767),(1601,1080943081043664937),(1605,85772108734599),(1607,562996688168853533),(1613,562996688168656916),(1615,9298185943824139460677),(1618,1085497268071956649),(1624,131956697792617),(1626,125357748199508),(1632,1135032463845720169),(1638,3837386691973973729321),(1646,2150190453584585897409895756611588),(1651,125359158239364),(1658,139104060186805),(1659,1126035162947633327),(1669,247715573772001300),(1678,65289927187903518518485139),(1680,47832447107097),(1683,3726625148993857298457),(1685,4353724365611158724633),(1693,144296838723706290810476723457673614475268),(1695,132506655170758),(1697,16913399905),(1698,869298093987979421),(1701,307042983687519092713074475052),(1702,711654512695975969),(1712,25390246441303524251942918),(1725,118210385412126),(1739,138552894521374),(1740,16912228436),(1743,15089819494550180372486),(1757,307042983687519092713074475045),(1760,454914145604149268),(1765,34088551882774),(1766,119860593524820),(1767,238707824627228694),(1768,436895897662758932),(1769,4353710854812477939737),(1772,9298059812248247607377),(1776,1044962122311262409),(1777,247607956756593339174915981316),(1782,968373436022988947),(1784,1008926177124515936),(1786,9335137999664684048585),(1788,382841706011574301),(1789,382841706145816605),(1793,8043649699386536173714),(1799,562982942461566996),(1800,1139516820744765464),(1805,591805464962424588981524570308),(1808,1049465172316979241),(1816,981897982155882520),(1818,47832917008406),(1829,85765463941141),(1832,65289410719601851297374341),(1845,70126220951342272520454278),(1846,139104396042430),(1851,414377899526103069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1969571 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2320edc1db0119 0x37b40464287967a 0xa6e68e808c851b 0x23214fce510119) (w 0x3d404642a19c22 0xaae1c883e481eb 0x232157c2d50119 0xf4404642b5868e)) (q (w 0xafe2c1808c8573 0xed215dc2bb0119 0x32404642c18722 0x4ce1c881328193) (w 0x23205ec0bd0119 0x31404642cb8a56 0x39e073808c818b 0x232017c02f0119))) (q (q (w 0x95c046420f841e 0x47608e808c84af 0x232097c12f0119 0xc404642d199ea) (w 0x45e08b808c8063 0x2320c3c1870119 0x77c04641d783ae 0x77e1ac82a8811b)) (q (w 0x554224844b113d 0x1e003885310ea 0x5563618c0d0441 0x88640582330f89) (w 0xd0a169c2650d51 0xb9c21c80590902 0xb5603c8a3880b3 0xb5e1df87a51999)))) (q (q (q (w 0x2fcc3fa8d2114e5 0x29e413e80a10e92 0x84c53b81db1cda 0xa0c0f242d98082) (w 0x277416c895903aa 0x84e0208213057e 0x2a2141c83714fd 0x8c410583130596)) (q (w 0x32401d82650452 0x90414f80890976 0x8c405f426583aa 0xc6c1eb8498853f) (w 0x78c0a98513094a 0x29e43ae82d114ee 0xdec5f98737189a 0x29fc54088031cda))) (q (q (w 0x29d46e688390a9a 0x2c8c32a865d0cc6 0x400241e38fea 0x1eac3dc8202800b) (w 0xefc07280068407 0xafe3d385cb0786 0xb2e13e87ef05ad 0xbaa0c3c1d5030d)) (q (w 0x1f6c10842d18dca 0x9ec0a583c28423 0x1f4448682ea85af 0x1bec35142d98952) (w 0x14f216ec4b70e66 0x241a091c1290246 0x4a639684111172 0x66a173c363090d))))) (q (q (q (q (w 0x5043c4419b848a 0xca45cf42ed97e6 0x13aa178c7eb064a 0x59a179c20f0406) (w 0x67c50a4167892e 0x123c5ef419f8346 0x48459a41a383ce 0x6ce0d9896885ef)) (q (w 0x20ec06c81d9145d 0xb746f842fb8eb6 0x4216ec7bb1012 0x12414243058cd2) (w 0xa1608c82108093 0x4646fc87a708a5 0xc2e17f842e8613 0x240a189c40505d5))) (q (q (w 0xd9218cc72d090a 0x7218dc5050aea 0xf3c014431d8caa 0x1f40578166863f) (w 0x12a40e282530626 0x874115821480fb 0x2cac234807c815f 0x1a0c07284a91a4e)) (q (w 0x128c2f0407d86fe 0x71636883c682cf 0x1bcc030826d01cd 0x39e1e78b6280c3) (w 0x13e316804f1319 0x2852136ce771315 0xc9650b8a1300f6 0x2e5a042c1570109)))) (q (q (q (w 0x20dc54c41578fb2 0x20d4195c75d064f 0x1040128477005e 0xe410a820f0406) (w 0xe609681d5031e 0x45e10b81e5022d 0x299a196c1510a39 0x17e432e832d05d6)) (q (w 0x2a441fc88371532 0x299a197c2450456 0x17e4549851d136e 0x20d43ae87631532) (w 0x11dc05485630fea 0x83c01d820b004a 0xbc319832f042a 0x2a4401c87f5022e))) (q (q (w 0xac4118825914ea 0x4b40ea818b031e 0xb1438480848073 0xcec3b1875d0cba) (w 0xa201dc8350ece 0x11dc01d4085859e 0x85402080250902 0x97c12087b90f7e)) (q (w 0x7540c7803904ca 0x5ec2fd4039825a 0x1d8c19a84f1091a 0x9409088350ece) (w 0x95c10782030416 0xe4016825d0112 0xc9a016c12d03aa 0xbac5484039817e)))))) (q (q (q (q (q (w 0x83c12f803b848a 0x2a643ae88350f7e 0x75401486ed106e 0x48401287f5025a) (w 0x6f44c086330416 0xcec41a40a9805e 0x21c1ae82c5041e 0x9409080a90456)) (q (w 0x1fd409681d50416 0x4840ea8488810f 0x18cc17540a9825e 0x2a441fc80a90562) (w 0x32405782450482 0x21e096802f010e 0x10408b82410191 0x4b40ea87f5010e))) (q (q (w 0x8c53a802d15f6 0x243a016c0230caa 0x1b844dd8029017a 0x13bc36586d70dda) (w 0xa6c05f84ee810f 0x2a62fe81d5046a 0x2be10b80410409 0x2bc01cc039005d)) (q (w 0x7544ec812503a2 0x2f6011802d0152 0xc9a097c20704c5 0x3240ea826f05ee) (w 0xb8c32e81a882f7 0x4bc102821b02f6 0x118c05e8b65043e 0x744057802f051a)))) (q (q (q (w 0x8c05489d9024a 0x9c2016c1d5005a 0xc9a054c04107c2 0x59c040851d0b62) (w 0x2a401785c514ea 0x7540c580fd0f62 0x3c33181a10102 0x57c3fa85fb0cba)) (q (w 0xcec1a0805c817b 0x4be0128477106a 0x2a401786330179 0x197400786630342) (w 0x57c3fa85fb0f62 0x4ba05ec2b114ea 0x75412b81fd02fa 0xa2097c7c30f62))) (q (q (w 0x1fc0588a9903be 0x62c3b1875d00be 0x9423b8255106a 0x914118893d03aa) (w 0x59c602820482cf 0xbc31980bd025e 0x1f0c2e281a10152 0x10842fd86630f62)) (q (w 0x1fd415887cd03aa 0x29d4007815f0cba 0xd746248028817b 0x9141a283030222) (w 0x7543d687bf03fa 0x8f411981ec825f 0x754243812f01ba 0x162097ca930dae))))) (q (q (q (q (w 0x82c012802f0656 0x1662318b650082 0xb2a054c2170151 0x7cc16241678dae) (w 0x48423d81670052 0x2a4c02c812f087a 0x14402d805514ce 0x131427184e909da)) (q (w 0x197450b8e03017a 0xb400781d50fea 0x146118893d0046 0x11dc10a81f30241) (w 0x1cc2a9405583aa 0x24f402a80598052 0x11dc10a82450462 0x65c02e405583aa))) (q (q (w 0xa9202dc4ed02be 0x9d4147802900e6 0x154549805b017b 0x8541228231127a) (w 0x2a4202ac1d508ee 0x1b84549802903ae 0x285a02dc6d70dda 0xb423b805b00aa)) (q (w 0x5fc57d80230bfe 0xffa02ac0510302 0x91436b87cd0952 0x162097c1d5042a) (w 0x9140978a91046e 0x16636b81d5042a 0x1d74122820f1069 0xa9c1ac8a99054a)))) (q (q (q (w 0x4be36b807304fa 0xa405582370075 0xbc31987f5025e 0x16402080250902) (w 0xac40ea8a930dae 0xee50b8231127a 0xa4402e834118b5 0x1f041024059804a)) (q (w 0xd04060412f8f5e 0x2f402e81cd0d92 0x16410a8245025e 0x8c449e821f03aa) (w 0xa42a5802480b3 0x1b9c376805b1532 0xec3fb84ed00b2 0x2bec0bf818100aa))) (q (q (w 0x57c0ea80510bfe 0xee011802d14ea 0x75424480410071 0x1460ea834e8073) (w 0x177c15286310929 0x3f412280bb0b72 0x2a4202ac20503fa 0x85c10d802f05d2)) (q (w 0x1563e68a9500aa 0xabc15d819b1521 0x1e943d380551302 0xef41df80eb06fa) (w 0xa413e81670992 0x35c533803d00a2 0x1463f5843d03aa 0x17c1548345089d))))))) (q (q (q (q (q (q (w 0x4ac15d8185048a 0x123a02ac15f03aa 0x61402f82a9068a 0x48202cc15f03aa) (w 0x3f460f8a910472 0x35c533824500b2 0x20cc364405983aa 0x7f41be83bf04ea)) (q (w 0x13b43fb843d0436 0xa7418d405d84c2 0x93c31883bf092e 0x16e460f81830f4e) (w 0x3f402e8a910952 0x1544c080590192 0x1fac21e8a95007a 0x299c02d80511526))) (q (q (w 0x29d401c81d501ae 0x1441a7802880a3 0x8dc014405183aa 0x144198848e80ab) (w 0xec50b81d50072 0x482016c023005a 0xec01c802d0416 0x20e4016c0230caa)) (q (w 0x2a418381e08073 0xe4017821704e2 0xb6016866d03aa 0x81201cc839005d) (w 0x2a6201dc7ad0f7e 0xbda028c8371072 0x29d400183f903e6 0xb40ea80391532)))) (q (q (q (w 0x32407a883700b3 0x81410d80af005e 0x318c243405b83aa 0x16202ec12102a6) (w 0x1dac0f2805d0472 0x3d40ea803b0572 0x2be02d82330192 0x29d205dc6e90261)) (q (w 0xae402e40bd9072 0x16c11981d50076 0x45c028802e8077 0x75415c803b0472) (w 0xee05780c901ea 0xbca028c235017d 0x320c15482451646 0x16e014807b0dd2))) (q (q (w 0x23c02f820b005a 0x118c27a82d5031e 0x8d4294803b00a2 0x61a028c60103aa) (w 0x16c53f405d846a 0x24e45318073017e 0x8d401d820b03aa 0x1ec016802900a2)) (q (w 0x8d415a805d005a 0x16e043891280a3 0x17636583a51961 0xb4c19980ab00b5) (w 0x17410d823704d2 0x17940ea80030d96 0xec1058041005a 0xad410f8481004a))))) (q (q (q (q (w 0x179402886030076 0x16042df405b805a 0x7b43ae8c0d0f1e 0x94365852d053e) (w 0x81c016805b0006 0xa02dc0510076 0xb4018850f0326 0xa02ec2070416)) (q (w 0x174014808f8dd2 0xb427a846305aa 0x170441c862080bb 0x63433580311012) (w 0x10401780250eba 0x36459f802d0bca 0x82c09081d50d96 0x16c02e800303da))) (q (q (w 0x14401d8207005a 0x10405e802e80b7 0xee02d80510076 0xa0a020c27d0a81) (w 0x1ec18e802f017e 0x782028c235005a 0x20dc01782710152 0xbe01d80510256)) (q (w 0xa401686d90005 0x284c109803880b7 0xbc16a805b14ea 0xbe27a805108c6) (w 0x144016804b14e9 0xe400080588073 0xb5438080e704aa 0x14401d802d08c6)))) (q (q (q (w 0xbc018809309ea 0xb436a80028003 0x114453a402f8002 0x1440168001005e) (w 0x1fc11b80e68003 0x1b2c058823f141e 0x4b401689130006 0x4357803b024a)) (q (w 0xe400186d70072 0xa3c54e4001805a 0xdc4073808d046e 0xbe03f80010076) (w 0xbc05880c51961 0x1b8437680870052 0xec092812d09ea 0x326c4c1402f8d96))) (q (q (w 0xec09580fd00c2 0x1fc12d80050b8e 0x12e016808f0052 0x12c05880311539) (w 0x1e404786db0052 0xec092812d09de 0xbc01686cb0002 0x441c8a928063)) (q (w 0x6016807b000a 0xfe2025c28f05b5 0x1394025816d1a7e 0xb403d803b01fa) (w 0x13ea000c0310002 0x3f40b480011936 0xbc00285c70076 0x5b44ec4001805a)))))) (q (q (q (q (q (w 0x4b407e807b0002 0xc016803b024a 0x12c2000c039005a 0xe277849b093a) (w 0x384100857f0f1d 0xbe3778d3f0eaa 0x37c3778c0d1be1 0xac40a284f28063)) (q (w 0x35144ae811f1346 0x226c4c0886b0512 0x104c16c840d10a2 0x6dc1268a49152a) (w 0xe608a83f506fe 0xe2401dc55f0f19 0x198c0908df10e82 0x197410087f517e6))) (q (q (w 0x106c01c404b8eaa 0xdfc3f5806d00d6 0xe612686ed0f9e 0x1584028c6631be1) (w 0x19741008ca50196 0x24f40b7895c80b3 0x1e3401c85b5005a 0x7a40ce898080b7)) (q (w 0x1d409d817703ce 0x285c01c802d12ba 0x2a6c2f280290fe6 0x8040188a910096) (w 0x198c6f8866f14ce 0x268c3aa865d00b2 0x16c50b402d8cce 0x268c01681210e76)))) (q (q (q (w 0x37c43378a670cce 0xa40188a910cc6 0x12c02c865d1536 0x8043f987550bca) (w 0x53c21e8e34805b 0xb4541845b1346 0x378416e4031942e 0x1eb401686ef005e)) (q (w 0x1fcc01888350f76 0x16046f8402f8eaa 0x20241008c0d0a5e 0x1d543f98031106a) (w 0xbc1fc81308063 0xc437b802d1506 0xc62af8786805f 0x21da01cc2ab14e9))) (q (q (w 0x119c16f83a10f4a 0x175c1898a428097 0x1662d384a90f26 0x37c202dc0290dc6) (w 0x19742668c230e6e 0x6e43d987b91626 0xdb418a405d945e 0x1ae090848a80c3)) (q (w 0x1b649d807b1271 0x182a03ac1fb03ed 0x17fc00140799006 0x1bd473540038126) (w 0x17fc02d891280ff 0x21e48783bb123a 0x17ec21083f506ed 0x1e6c38f813502ae))))) (q (q (q (q (w 0x1fc17e827d094a 0x247c3f5805b0a8a 0x247425084ef010e 0x150c24f849d0776) (w 0x243c126853d0a8e 0x6d202dc9150052 0x187c15f8043028e 0x83428080a1199a)) (q (w 0x12444808015122a 0x1fbc13e84f50bca 0x1f2c0b480290db2 0x1fc17e890f0d06) (w 0x150c27784a1093a 0x17d200ac53d0a8e 0x44c6b040438fba 0x2d2c09b813f0aae))) (q (q (w 0x934252847f147e 0x210c4ec407f804e 0xc00a891e810f 0x150c29e854707e2) (w 0x128424d89190086 0x1c04014400389de 0x266c04f891e802b 0x19544ec81130cce)) (q (w 0xfc42a2800312aa 0x24642a1853d0a8e 0x5942fd4003922a 0x127c24e87f50cce) (w 0x14f448c854707e2 0x13d40b486090a86 0xe22001c66d0006 0xf3c22682f70c92)))) (q (q (q (w 0x1fd41bd847d00b6 0xc7188843122e 0x151c1f884ef0cda 0xe2a1853d1232) (w 0x14f42a3865507e1 0xc4ec80438a86 0x415040039232 0x236000871a80b7)) (q (w 0x1e6a047c3530001 0x116417340a18fd6 0x2be22c8cf68157 0x129a058c21b05a5) (w 0xbfc09440bd8236 0x3163ed8418817f 0xa2003c0a5000d 0x7cc01440c986ce))) (q (q (w 0x35e1b780288197 0xa206fc3710051 0x1bdc01440e78dfa 0x3d637c802881d7) (w 0xa208bc21d0051 0xadc014411f86e6 0x24e0498028824b 0xa2041c0830051)) (q (w 0xaf401441298586 0x4b614580288257 0xa2097c28f0051 0xb1c014408b8116) (w 0x4fe1668028826f 0xa52014c2c90051 0xa6414941478532 0x59614c824282af)))))))) (q (q (q (q (q (q (q (w 0x2e20b3c2990491 0x10c48c40b98fde 0x404389168087 0x245a021c0430006) (w 0x266c1be80af1a56 0x88433387c50216 0x13bc25087f51006 0xfc424f8003042e)) (q (w 0x246429e85430a8e 0x247c3f5804312aa 0xc7c18840039072 0x2ca043c0df0087) (w 0x150c00189d90caa 0x12d2001c53d0a8e 0xce455240b38f9a 0x5d400d83a082db))) (q (q (w 0x45c243401b821e 0x24c00a852282eb 0x2a640178a2e82f7 0x291a0bec8371076) (w 0x122c0d583350432 0x5fe2168bf3099a 0x2a6a0c0c55f0bdd 0x60e2f2814d086a)) (q (w 0x2a6a0c2cc8f1301 0x61e2f2814d02fa 0x60c01780bb1531 0x2a4c36c81308177) (w 0x34c4c040bb8176 0x171c0c240d394ea 0x2a6406f8a750622 0x17940a68a9b0daa)))) (q (q (q (w 0xc7c0c38a930002 0x2a6c21a81310176 0x2a4a05dc5e5029a 0xb654c8a2f005a) (w 0x1cdc3c382ed0301 0x1fcc3aa865d1be2 0x18546f841318cc6 0x28bc53382e500ee)) (q (w 0x11437386870fba 0x198c0988a990a9e 0x1b2c0be8a9b029a 0x1d740ca81e080ef) (w 0x11f43fa873105da 0x14942f8851e8307 0x1341a88125030b 0x3440c185b1096e))) (q (q (w 0x19746f840d19532 0x28bc06f804d024b 0x34454d883b05f6 0x1b641ab86cb0fea) (w 0x1b5c53386d51532 0x282068c0771526 0x214014811704ea 0x50e05d895d0286)) (q (w 0x50c02a82ab16b9 0x2ec2e384a30a2e 0xfb40f3806a8287 0x8844d187c501de) (w 0x54c0e38617105e 0x1cd434f8a751012 0x1d741ab8df10d42 0x2a6c4ae817d01b2))))) (q (q (q (q (w 0x159c365845d0176 0x5f4068802282fb 0x1b2c3c8878f145e 0x2a6c068814c82fb) (w 0x37c0be81839076 0x2a4a0bec183145e 0x62e36c818780ee 0x2a0c70d80bb0c09)) (q (w 0x5f43c7807701a2 0x28bc365818b01be 0x45c058417d8306 0x5cc07780fd00aa) (w 0x25744d1813d03e2 0x2a0c53a80bb038e 0x1b2c03b80d106ae 0x24f42d88183145e))) (q (q (w 0x2c60c5817d0b76 0x2a0c53a81430649 0x37c03b80d106ae 0x1b2c0be80b10316) (w 0x61a03bc183145e 0x1de03b8a670dae 0x1dc54c86d5030d 0x1f7403c812480ef)) (q (w 0x532058c3a30cc6 0x5fc4c040bb8cba 0x3c407e8039011e 0x3d416b824d036e) (w 0x10f422582750d8a 0x2a5452483c10142 0x2a4433389a30fea 0x1fac0a684e10162)))) (q (q (q (w 0x1d844ae403986fe 0x268c01c81350276 0x1ec43d780a90cce 0x198c05d8df100f2) (w 0x29d450b83a3029a 0x28bc54c88371536 0x6ac5234039808a 0x3f408c808f1302)) (q (w 0x34426f85b881a3 0x198c53a8a910952 0x35a077c0b10746 0x122c0bf81ab003e) (w 0x24f421e8981045a 0x4ec0b78acd1b9e 0x268c3fa80ef12ba 0x1f2c1d186630cce))) (q (q (w 0x1fac0a680b11522 0x2d4238401f942e 0x4ec0d58a751302 0x7c000805b050e) (w 0x198c01c8a67142e 0x199c4d1880300ee 0x2a6c0a68045145e 0x14200fca99106e)) (q (w 0x53201cc14d0152 0x2a6441b8a9b0cc6 0x1d0406481b080a3 0x91406e812106c2) (w 0x3441cd8b4b063e 0x1e43ee8a751522 0x2a4c01c87f51006 0x1446f88045145e)))))) (q (q (q (q (q (w 0x2a6c0a6801f0cba 0x29d202dca99106e 0x10b41cf89810232 0x1f3c1bf805b07ea) (w 0x2a6c0a6865d0072 0x1145178a99106e 0x12c414405b942e 0xe3c53a8a910226)) (q (w 0x373c224844b1302 0x257450b813b1ba6 0x1f3c0288df100b6 0x2a4c32e87e70072) (w 0x200c33389a3003e 0x20dc5178a9b029a 0x1dc54a8a99008a 0xab40258a56803f))) (q (q (w 0x373c07284490896 0x1a0c09d837f159a 0x1742022c7eb0f96 0x76c085803900ba) (w 0x2a443448045042e 0x2bc1bd8923189a 0x1fd401688451346 0x292401788030cce)) (q (w 0x7c3b58077152a 0x285c0a6880f08c6 0x37c18f8b848073 0x172c09c8980808b) (w 0x168c4258045028a 0x285c1bf80bd01ca 0x268c5488a750d06 0x2114333847d1246)))) (q (q (q (w 0x1dac03b8a49005a 0x5344078463003e 0xb601c895d0002 0xb401cc7f506f5) (w 0x1a016c01f029a 0x9fc022c51305ae 0x12344d1831f0836 0x6bc1b184590cce)) (q (w 0x46404781071302 0x272c1ce802114ea 0x1f9c3e48a9506fe 0xfd42f2802f1526) (w 0x8650b800102d2 0x7a468580b514e9 0x6f433389811346 0x2a6c010895d142e))) (q (q (w 0x34ec1288a908097 0x303423f844901ce 0x268c6f8813b1ba6 0x1d7433388090cc6) (w 0x6bc18b8363015e 0x2e5c07f810f1302 0x12c707837f07be 0xfd4010895d142e)) (q (w 0x2a6c3e48a951492 0x1fd40178a930fce 0x102c0cc80288043 0x3fc02f8d3b002a) (w 0x342c0bb844914ce 0x24f40f3816b00ce 0x9d419084ad0916 0x28400d843d01be))))) (q (q (q (q (w 0x2a545248acd08fe 0x3a44c087e70f92 0x199c4d1401b86fe 0x2a4c00d80298276) (w 0xd45a5401b805e 0x144c20d80070496 0x5140a5837f04fa 0x2a5433389a3010e)) (q (w 0x25742f2802f1526 0xc7c243403581a6 0x372c13f843d01be 0x1f9c00d895d006a) (w 0x342a00dc02f1526 0x79c4d180cb0382 0x5d4015845b0242 0x44ae80df022e))) (q (q (w 0x645f6884a806b 0x1d44245890b03ce 0xca41c3843d03b2 0xf0c1de87490af2) (w 0x1f9c3b581890082 0xd4014801984fa 0x292400d800112ba 0x285c3fa802f1526)) (q (w 0x7c0a48a9b0042 0x41200dc02d00ee 0x1e441181bb0abe 0x8610b88030e6e) (w 0x1fd43318029824a 0x2a42016ca9b029a 0x46461b824d0612 0x454548402f94ea)))) (q (q (q (w 0x2d541c783f5142e 0x2ec6f8802f1302 0x198c4018a2f005a 0x4c2016ca9b029a) (w 0x714533402f81d6 0x121448185b10e5a 0xfd40ca89cb020a 0x153439b8b5514ea)) (q (w 0x39413c865d1be2 0x29244c08a1706fe 0x1fd433188030ed6 0xbc5498683145e) (w 0xd654d814d005a 0x122025cdfb14e9 0x2b9c333807505ea 0x1e443a4811f0672))) (q (q (w 0x1f9c39b85b11bea 0x3545338125002a 0x37e408c84a90702 0xd4201804b06be) (w 0x29d43318a951522 0x534016802f1526 0x652017ca2f1536 0x39c17689810eba)) (q (w 0xbc398847d0612 0x29d401687f5145e 0x1fd40148a9b029a 0x20ec54d814d0cc6) (w 0x1dc00f801b145e 0x7e32e81268037 0xe433187f50042 0x186c1428a2a8053))))))) (q (q (q (q (q (q (w 0x2b44241897507ea 0x11f401480390cc6 0x13c40498524805b 0x2ebc2f1402f81da) (w 0xbe01785ff006b 0x3534017816312a1 0x1e4408f8667132e 0x25d408c86af0fea)) (q (w 0x3704514402f9456 0x28ac08c802f002a 0x49c39b80210abe 0xb451887f50cba) (w 0x198c24189750c36 0x49c39b80308093 0x28cc3aa80eb0cba 0xb43318ce70092))) (q (q (w 0xbb42f740498006 0x3ac32e81270e6e 0x12e33187f50eaa 0x4640018475005d) (w 0xbe51589750c52 0x18a401785b10069 0x1d740ca89750232 0x1cdc519866305da)) (q (w 0xbe51587f50042 0x46431481ef037d 0x6542b88975012a 0x28ac39b875d0efe) (w 0x4646e8403587ea 0x367c234853880a3 0x7744a4814b11fa 0x48c46580fb0322)))) (q (q (q (w 0x24cc0fc805112ea 0x10f40a0878d0b6a 0x5644cb803517e6 0x2ebc5f489510cce) (w 0xbc00a8a290982 0x28ac2f78b7907ea 0x1fd42a687370042 0x28d451280030ba6)) (q (w 0x1a0c3f386cf0f96 0x7c518804b1466 0x7e01686630092 0x93408c86290a6d) (w 0xfd408a88ca805f 0x28ac017897516aa 0x7c32e81270042 0xb433187f51462))) (q (q (w 0x25cc05f8114803f 0x39b41eb89851192 0x934030812102a6 0x352a01ac98302ce) (w 0x26c447e825108d2 0x1f9c254868305d6 0x1b2c00a898512f6 0x37c3c687910eaa)) (q (w 0x2bc4c18977006a 0x2a432f854d1006 0x15b42af861b182a 0x121a01ac7370bde) (w 0x8ec03540499066 0x4ac094806101b6 0x1e343c88049063e 0x114020405b81be))))) (q (q (q (q (w 0x286412583931a16 0x1f9c10884090a6e 0x2a7c4d281ef153a 0x38c01a8119005e) (w 0x28345f987490c36 0x59c03081211cda 0x1cdc2f7856d0152 0x78c50940358006)) (q (w 0x16c0b38061006a 0x2a42f7855f0ada 0xe401687370cbe 0x1fd440180af0186) (w 0x7e331801f0cce 0xc00f865d0025 0x22c0c2401f8cc6 0x392c6854035802a))) (q (q (w 0x269c4b0865f03ea 0x15b402d40459466 0xe432f85ef0abe 0x44c685405b8e6e) (w 0x265c515895103ea 0x269405b895e80bb 0x30c02d85a304fa 0x200c022805d015e)) (q (w 0x1fac01686630fea 0x1974333800d06fe 0x144c51940458cc6 0x10f4419878d0986) (w 0x197c017898480bb 0x2b45198a79153a 0x131402e8bf30e92 0xd41968525141a)))) (q (q (q (w 0x2242ff81510972 0x197400687370fea 0x72c3c940358cc6 0x29e45358a9d0cbe) (w 0x514003405d9466 0x1041518047048e 0x1e443a48345015a 0x1e289827d0f0e)) (q (w 0x28c400380390301 0x1742d18a9f134a 0x11e11f87371c42 0x200c05780c300b5) (w 0x36ea02dc6630fea 0x1a0c0e283ff08d2 0x28a45d788fd1466 0x11c02d8a311456))) (q (q (w 0x342a68035047e 0x1140b4865d0cce 0x5c01686630fd6 0x20e40198023003e) (w 0x1f3c00d8843107e 0xbc4b94017814a 0x199c32f805b1426 0x5c5058a190202)) (q (w 0x8c00f802d0cc6 0x210c41f88390066 0xfd410840178036 0x5c0108100806b) (w 0x8c00f86630fea 0x210c41f88390066 0x3ac01840178036 0x25d4160802f0bde)))))) (q (q (q (q (q (w 0x58402540318e6e 0xdfc018864516aa 0x28c451583991416 0x843aa86671cda) (w 0xec2f740318fea 0x1cdc01880390402 0x1d5432e800d0063 0x198c41f801f002e)) (q (w 0x20e40198023005a 0x4200bc01b1086 0x198c3aa865d0062 0x1e440958048803f) (w 0x1841b681670f1a 0x69c2af856d0222 0x8432f85ef10aa 0x199c016853f0e6e))) (q (q (w 0xe43fa8803015e 0x94c05185a08043 0x7bc34187e70a6e 0xe632e80108063) (w 0x2400786630042 0x210c0198023002e 0x2ebc46340218036 0x4142a685b10e5a)) (q (w 0x240c32e81950022 0x107c128848512ea 0xfd45058b971396 0xf43fa88030bde) (w 0x28cc08487cb144a 0xee3318a31003e 0x198c01d87370071 0x11639b81e08077)))) (q (q (q (w 0x213444d82f10645 0x94410880b307f6 0x1f9c1bf8b4b017a 0x35ea023c1190d06) (w 0x120c4ba81190062 0x28d401e803b0c36 0x28c400f8a330212 0x11200fc663005a)) (q (w 0xa41358b130906 0x84515801f042e 0xcc0118663002e 0x6c41c883f1086) (w 0x7e0658120802f 0x44c010cd0b1445 0x40c33389af03ea 0x51c0408afc8053))) (q (q (w 0xd8c0608dd9005b 0x74c24584ad0ce6 0x288c13f8513087a 0xa44b4815f0452) (w 0x1f9c0818667135e 0x4cc04f40319556 0x37c511804312d2 0x40c33389af0062)) (q (w 0x25a409980208063 0xee0818667135e 0x10c51185c30915 0xc4338803b0452) (w 0xc641c8aab034a 0xa045528c9f0171 0x1042a080e7002a 0x7d4511813b1a16))))) (q (q (q (q (w 0x1d545558031023a 0x1e443c686cb0e92 0x1f3401e8ab114be 0x20e40818667135e) (w 0x4740b78a228083 0x40c33389af0062 0x3aa022c83914e2 0x1e246608c9f0122)) (q (w 0x250c02287550862 0x1042d885b514e2 0x42020c8390a76 0x40c020865d0cc6) (w 0x10600d8839002e 0x147c552807f0105 0x1dec01c85670e66 0x2cdc27a80050ef2))) (q (q (w 0x3e00781030012 0x3034552807f0029 0x3c32e80110e66 0x3e27a8103000a) (w 0x12641c8aab1446 0x232025c66f0071 0x69402580490062 0x62024c8390206)) (q (w 0x13fc51181170276 0x1140188943023a 0x1fd452f8aab0aba 0x6940818667135e) (w 0x2edc2e040199072 0x1974008873b0242 0x69402480190eaa 0x10da018c8390206)))) (q (q (q (w 0x2bc022c29109da 0x124018801905c2 0x40c3fa80410cc6 0x6c41c8017034a) (w 0xa9c13e8a228033 0xc655586d900e6 0x288a016c15f0059 0x1bc01382a700ae)) (q (w 0x29c401689690076 0x30436c81f90062 0xdd4555875b1286 0x37c1b1820103b2) (w 0x1fd40028019068a 0x6940818667135e 0x6600b801b1072 0x2aac55282b30f19))) (q (q (w 0x12c02685b1002a 0xb632e8011181a 0xc639984730d55 0xee60681651c42) (w 0x10c64f8be912d1 0xb4022803b01ce 0x1eec3318011181a 0x1d74057865d0f5a)) (q (w 0x6bc13b842906c6 0x6940d6801907ea 0x5c08187f50012 0x2004c01b1072) (w 0x39c3048aa5008e 0x14c5118c0d0842 0x198c1a18011018e 0x1d74057812d0cba))))))))) (q (q (q (q (q (q (w 0xf45588a5f08b2 0x2aac06f81030fea 0x342c6cb40198aba 0x9408b81a3021a) (w 0xb64c68103023a 0x2cc20484ab1bc5 0x11c5a582110bc6 0x157400c802d0232)) (q (w 0xf45588a5f1556 0x37c538898d009e 0x5740aa40199446 0x1d54075812f0cba) (w 0x40c3fa80df0032 0xbc013811c8033 0xafa016c005154a 0x2cc51187a30412))) (q (q (w 0x10241fd824b1756 0x23408c82110a6e 0x10c455587e709fa 0x29c400c86ed005a) (w 0x13c0028ab114be 0x149c26a4019931a 0x337424988d30d7a 0x178c059884b0f46)) (q (w 0xfec29b824b1756 0x1f9c08c82110812 0xdc182402f8db2 0x4ec13e865d135e) (w 0x4340ff81731446 0x2aac36c802f023a 0x297c016868b0862 0x13d4002803d1562)))) (q (q (q (w 0x1d240b6402d8206 0x4fc3c4805504ea 0x47408b800f010a 0x12c5558a230106) (w 0x40c00a80df01b2 0xbe0268038801f 0x2ac452f8047154a 0x5406c8103007a)) (q (w 0xe401785648073 0x288c0258aab001e 0xb406f801501b2 0x24027898d0032) (w 0x5c0d288390206 0x6c00b8d990036 0x3e32e82f88013 0x6627a81cf02b5))) (q (q (w 0xb600d80171b31 0x290c18582d70631 0x327c12687930d3a 0x303437686ef154a) (w 0x136417c8a710a9a 0x297c2e087bb0cc6 0x8041bf87eb0f9a 0xbe08187550cba)) (q (w 0x215c34e855b097d 0x46c083827b05a2 0x29c4126879317d6 0x70c5528c9f1982) (w 0x11641778157014e 0x365c017843d0242 0x2343e68a5f0eaa 0x250a017c1031446))))) (q (q (q (q (w 0x9142da82a500e6 0x1ccc0188a710f1a 0x1eec33182f9009a 0x76432e88350f5a) (w 0x31400340318fea 0x122c53884c30f06 0x6bc01b8733135e 0x263417c86670452)) (q (w 0x1aec3d18bab0cba 0xc43a4875d0eb6 0x3dc5f58aa5087a 0xbc55586d904fa) (w 0x2344b48a230fd6 0x1fd400287cd1562 0x4ec6cb40078206 0x2aac36c827d0a82))) (q (q (w 0x9a017c7490eaa 0x29c437d8d0b0266 0xbe400c81f5181a 0x76432e86631b2e) (w 0x40c3fa8005005e 0xb40038a2302d2 0x5c0d28839107e 0xbe2002c0090036)) (q (w 0x3ac32e8c0d0cc6 0x40c06f80078eaa 0x1ccc0e28aa48033 0x4da013ca710e3e) (w 0x5d414b81210196 0xb606f8117004a 0x250c0d9807102f2 0x1d7401387910b6a)))) (q (q (q (w 0x197433182f9181a 0x2aac08180df14e2 0xbe2013c1690032 0xb43ae865d181a) (w 0x37c01380d90052 0x82013c0190206 0x8b44d7898d021a 0x79c604894303d6)) (q (w 0x8653881170056 0x29c4010807d1445 0x39c00a8aa5193e 0x2aac3f380270d96) (w 0x85200cc7cd0032 0x7e08b8175003e 0x2441c80191501 0x6c00b81a5000a))) (q (q (w 0x8613380aa8033 0x121a013c7cf172d 0x46418f8121006a 0xa606f8043131a) (w 0x5406c8069001d 0x3704552400f81be 0x2d2c122813701ce 0x263408c8a23052e)) (q (w 0xc7c010800f14e2 0xa400380df0086 0x10c5408103009e 0x37c00c808d12d2) (w 0x5c0d28009000a 0x2882002c01b1072 0x199c4d681f51a16 0x210c51c8d43003a)))))) (q (q (q (q (q (w 0x44c00d8005107e 0x198c32e809c800f 0x744b380070152 0x20fc4218a391a86) (w 0x9b2003c0050036 0xd84064844f0c36 0x2618f800105c2 0x122411480511315)) (q (w 0x16418f80090242 0x3e2004c4a90002 0x24216898b0c52 0x2a8c658865d013a) (w 0xa12004c00109ea 0x208c4c583f50c36 0x27439e838f00f2 0xb5400487dd0cba))) (q (q (w 0x46a1801d1006 0x210c0028a39000e 0x74331801b107e 0x146a188431472) (w 0x1453f801b107e 0x1954002c01b107e 0x260198023000f 0x1c081883b00c5)) (q (w 0xa0a007c009000a 0x14011810300f6 0x1432a80178012 0x6e18f86648033) (w 0x3400980110005 0x36265830c8007 0x8c066832500f6 0x37c00d866d000e)))) (q (q (q (w 0x3cc002800f0032 0x1ec2034011800a 0x143368023064a 0x4e21e845b0caa) (w 0x4600780050022 0x1ec1bf840104e5 0x1c01180cd064a 0x46002866d0022)) (q (w 0xc9403d800d14c5 0x40038023019a 0x3c002866d0022 0x46117830e801b) (w 0x14bc60685ad0005 0x1d5432780eb01be 0x14d40e481708037 0x53c0138b4b1382))) (q (q (w 0x29ec4cf824d0e3e 0x1ec65a8a770f1a 0x38419281ed0b66 0x202c00180230206) (w 0x26432b865b0caa 0x6c3aa864f0cda 0x140078019001a 0x1e3200ec009188e)) (q (w 0x8600185b30e76 0x1400780130039 0x5bc067806c8027 0x298c4cf89590ad6) (w 0x7b42d9807b0f1a 0xc01183250c0e 0x195c32d86551016 0x1d54327866d0132))))) (q (q (q (q (w 0x40028019001a 0x82001c00f0026 0xc090836d0cae 0x1d54002864f001e) (w 0x5ea001c019001a 0xfc00a860100ca 0x3c00b89590b6e 0xc32a802300f6)) (q (w 0x53c050400d800a 0x196c066899f04fa 0x19b400b8325007e 0x1954011807b001e) (w 0x36002800d0006 0x1d7400788330021 0x195400b85b70f1e 0x26a008c003000a))) (q (q (w 0x37c192801107be 0x19b400b8a81002a 0x3403d800f0012 0xc00286550046) (w 0x33418083248013 0x3400b8009007e 0x1433686550046 0x25a004c003001e)) (q (w 0x8c005819f00f6 0x89c11780030caa 0x140078009046a 0x7c645802c8013) (w 0x1e3c3ae8025044a 0x16dc00a80df0036 0xc00281170032 0x3600780090002)))) (q (w 0x1ec01f822314f1 0x1c011800b064a 0x14336800d0032 0x3c00480010006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h64 h81 h91 h106 h111 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969571 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3129 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z4043,Z791,Z791⟩,Z1511,Z2267⟩,⟨⟨Z176,Z3470,Z176,Z176⟩,⟨Z954,(R Z4122 u106 106),Z954,Z954⟩,Z1646,Z2488⟩,⟨⟨Z463,Z3811,Z463,Z463⟩,(R Z1102 u150 150),(R (R Z1842 u44 44) u164 164),Z2692⟩,⟨⟨Z609,Z3952,Z609,Z609⟩,(R u57 Z1242 57),(R u111 (R u101 Z1986 101) 111),Z2892⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3204,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z810,(R Z4061 u91 91),Z810,Z810⟩,Z1536,Z2335⟩,⟨⟨Z287,Z3525,Z287,Z287⟩,⟨Z1001,Z4143,Z1001,Z1001⟩,(R u101 (R u65 Z1704 65) 101),Z2584⟩,⟨⟨Z484,Z3887,Z484,Z484⟩,(R u21 Z1140 21),Z1868,Z2764⟩,⟨⟨Z645,Z3971,Z645,Z645⟩,(R (R Z1312 u28 28) u154 154),Z2029,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u60 Z3282 60) 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4081 u106 106),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1556,Z2370⟩,⟨⟨(R Z350 u69 69),Z3612,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1033,(R Z1762 u106 106),Z2641⟩,⟨⟨Z521,Z3914,Z521,Z521⟩,(R u85 Z1171 85),(R u101 Z1892 101),Z2799⟩,⟨⟨Z698,Z3997,Z698,Z698⟩,(R (R Z1364 u28 28) u155 155),Z2060,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z149,Z3372,Z149,Z149⟩,⟨Z924,Z4100,Z924,Z924⟩,(R Z1600 u91 91),(R u127 (R u111 Z2424 111) 127)⟩,⟨⟨Z405,Z3668,Z405,Z405⟩,(R u85 Z1060 85),Z1799,(R u60 Z2661 60)⟩,⟨⟨Z551,Z3933,Z551,Z551⟩,Z1216,(R u101 Z1934 101),(R u127 Z2849 127)⟩,⟨⟨(R (R Z749 u47 47) u143 143),Z4025,(R (R Z749 u47 47) u143 143),(R (R Z749 u47 47) u143 143)⟩,(R u21 Z1461 21),(R Z2142 u170 170),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u121 Z3143 121) 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z796,Z4048,Z796,Z796⟩,Z1517,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨Z182,Z3495,Z182,Z182⟩,⟨Z962,Z4127,Z962,Z962⟩,(R Z1655 u128 128),(R Z2537 u81 81)⟩,⟨⟨Z470,Z3818,Z470,Z470⟩,(R u85 Z1107 85),Z1846,(R Z2698 u124 124)⟩,⟨⟨Z614,Z3956,Z614,Z614⟩,Z1256,(R u101 Z1997 101),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3208 u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z815,Z4067,Z815,Z815⟩,Z1540,Z2342⟩,⟨⟨(R Z297 u69 69),Z3551,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1015 u28 28) u148 148),Z4150,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,Z1726,Z2591⟩,⟨⟨Z496,Z3897,Z496,Z496⟩,(R u21 Z1144 21),(R u37 Z1874 37),Z2770⟩,⟨⟨(R Z668 u69 69),Z3975,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1331,Z2042,(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3318,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z896,Z4085,Z896,Z896⟩,Z1565,(R Z2377 u106 106)⟩,⟨⟨Z370,Z3635,Z370,Z370⟩,Z1038,Z1771,Z2646⟩,⟨⟨Z528,Z3920,Z528,Z528⟩,Z1188,(R u101 Z1901 101),Z2806⟩,⟨⟨Z720,Z4005,Z720,Z720⟩,Z1431,(R u57 Z2070 57),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨⟨Z155,Z3390,Z155,Z155⟩,⟨Z929,Z4106,Z929,Z929⟩,(R u64 Z1615 64),(R u127 (R u111 Z2428 111) 127)⟩,⟨⟨(R u1 Z417 1),Z3694,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1068 85),Z1809,(R u60 Z2665 60)⟩,⟨⟨Z565,Z3938,Z565,Z565⟩,Z1221,(R u101 Z1938 101),Z2855⟩,⟨⟨Z778,Z4029,Z778,Z778⟩,(R Z1470 u157 157),(R (R (R Z2192 u44 44) u47 47) u171 171),(R u60 (R u57 Z3002 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3161 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z801,(R Z4053 u91 91),Z801,Z801⟩,Z1524,(R u37 Z2296 37)⟩,⟨⟨Z186,Z3501,Z186,Z186⟩,⟨Z981,Z4133,Z981,Z981⟩,Z1659,Z2551⟩,⟨⟨Z474,Z3825,Z474,Z474⟩,(R u85 Z1111 85),Z1853,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1288,Z2011,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u111 Z3256 111) 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z820,Z4071,Z820,Z820⟩,Z1544,Z2347⟩,⟨⟨(R Z323 u5 5),Z3599,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1021,Z4158,Z1021,Z1021⟩,Z1732,Z2604⟩,⟨⟨(R Z507 u106 106),(R Z3902 u91 91),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1157 85),(R u37 Z1879 37),Z2790⟩,⟨⟨Z678,Z3981,Z678,Z678⟩,Z1338,Z2049,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3323,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z901,Z4089,Z901,Z901⟩,(R Z1579 u63 63),(R u111 Z2412 111)⟩,⟨⟨(R Z377 u136 136),Z3642,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1044 21),Z1782,Z2650⟩,⟨⟨Z532,Z3925,Z532,Z532⟩,Z1194,(R u37 Z1907 37),(R Z2830 u63 63)⟩,⟨⟨Z725,Z4017,Z725,Z725⟩,(R (R Z1442 u91 91) u124 124),(R u121 Z2102 121),(R u57 Z2951 57)⟩⟩,⟨⟨⟨Z159,Z3424,Z159,Z159⟩,⟨(R Z933 u81 81),Z4112,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u64 Z1626 64),(R u64 Z2451 64)⟩,⟨⟨(R u65 Z434 65),Z3746,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1077 21),Z1814,Z2676⟩,⟨⟨Z576,Z3944,Z576,Z576⟩,Z1226,Z1957,(R u64 Z2868 64)⟩,⟨⟨Z782,Z4035,Z782,Z782⟩,(R u85 Z1487 85),(R u111 Z2201 111),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u64 Z3174 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z806,(R Z4057 u91 91),Z806,Z806⟩,Z1529,(R u111 (R u101 Z2317 101) 111)⟩,⟨⟨(R Z270 u5 5),Z3519,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z989,Z4137,Z989,Z989⟩,(R u37 (R u1 Z1678 1) 37),(R Z2563 u178 178)⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,(R u21 Z1130 21),Z1864,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z640 u5 5),Z3967,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1305,Z2022,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3276 60) 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z824,Z4075,Z824,Z824⟩,Z1550,Z2358⟩,⟨⟨Z334,Z3604,Z334,Z334⟩,Z1028,Z1751,(R Z2615 u179 179)⟩,⟨⟨Z516,(R Z3907 u106 106),Z516,Z516⟩,(R u85 Z1167 85),(R u37 (R Z1888 u5 5) 37),Z2794⟩,⟨⟨Z689,Z3989,Z689,Z689⟩,Z1355,Z2055,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3328,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,Z4094,Z908,Z908⟩,(R u127 Z1588 127),(R u111 Z2417 111)⟩,⟨⟨Z400,Z3661,Z400,Z400⟩,(R u21 Z1050 21),Z1789,(R u60 Z2656 60)⟩,⟨⟨Z542,(R Z3929 u106 106),Z542,Z542⟩,Z1201,(R u37 Z1912 37),Z2839⟩,⟨⟨Z741,Z4021,Z741,Z741⟩,(R u21 Z1449 21),Z2135,(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z164,Z3441,Z164,Z164⟩,⟨Z943,(R Z4117 u106 106),Z943,Z943⟩,Z1637,(R u111 Z2470 111)⟩,⟨⟨(R u65 Z446 65),Z3769,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1082 21),Z1821,Z2683⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z3948,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1230,(R u37 Z1970 37),Z2886⟩,⟨⟨Z786,(R Z4039 u106 106),Z786,Z786⟩,Z1503,(R u111 Z2214 111),Z3105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u121 Z3132 121) 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z4044,Z792,Z792⟩,Z1512,(R (R Z2270 u106 106) u124 124)⟩,⟨⟨Z177,Z3471,Z177,Z177⟩,⟨Z956,Z4124,Z956,Z956⟩,Z1649,(R u57 Z2490 57)⟩,⟨⟨Z465,Z3813,Z465,Z465⟩,(R u85 Z1103 85),(R (R Z1843 u44 44) u164 164),(R Z2694 u124 124)⟩,⟨⟨Z611,Z3953,Z611,Z611⟩,(R u57 Z1245 57),(R u101 Z1987 101),Z2895⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3205 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R Z4063 u91 91),Z811,Z811⟩,Z1537,Z2336⟩,⟨⟨Z288,Z3545,Z288,Z288⟩,⟨(R (R Z1011 u28 28) u148 148),Z4144,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,Z1712,Z2588⟩,⟨⟨Z486,Z3888,Z486,Z486⟩,(R u21 Z1141 21),Z1869,Z2765⟩,⟨⟨Z647,Z3972,Z647,Z647⟩,(R (R Z1314 u28 28) u154 154),Z2030,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3283 60) 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4082 u106 106),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1558,Z2371⟩,⟨⟨(R Z352 u69 69),Z3613,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1035,(R Z1763 u106 106),Z2642⟩,⟨⟨Z522,Z3916,Z522,Z522⟩,Z1180,(R u101 Z1894 101),Z2802⟩,⟨⟨Z700,Z3999,Z700,Z700⟩,(R (R Z1365 u28 28) u155 155),Z2061,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z150,Z3375,Z150,Z150⟩,⟨Z925,(R Z4103 u106 106),Z925,Z925⟩,Z1606,(R u127 (R u111 Z2425 111) 127)⟩,⟨⟨Z406,Z3670,Z406,Z406⟩,(R u85 Z1062 85),Z1800,(R u60 Z2662 60)⟩,⟨⟨Z556,Z3934,Z556,Z556⟩,Z1217,(R u101 Z1935 101),(R u127 Z2850 127)⟩,⟨⟨(R u111 Z770 111),Z4026,(R u111 Z770 111),(R u111 Z770 111)⟩,(R u21 Z1462 21),(R (R Z2143 u44 44) u170 170),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u121 Z3144 121) 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,(R Z4050 u91 91),Z797,Z797⟩,Z1518,Z2276⟩,⟨⟨Z183,Z3496,Z183,Z183⟩,⟨Z968,Z4128,Z968,Z968⟩,(R Z1656 u128 128),Z2541⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,(R u85 Z1108 85),Z1849,(R Z2699 u124 124)⟩,⟨⟨Z615,Z3957,Z615,Z615⟩,(R u121 Z1268 121),(R u111 (R u101 Z1998 101) 111),Z2908⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3209,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z816,(R Z4068 u106 106),Z816,Z816⟩,Z1541,Z2343⟩,⟨⟨Z300,Z3559,Z300,Z300⟩,⟨Z1016,Z4152,Z1016,Z1016⟩,Z1727,Z2592⟩,⟨⟨Z497,Z3898,Z497,Z497⟩,(R u21 Z1145 21),(R u37 Z1875 37),Z2771⟩,⟨⟨(R Z670 u69 69),Z3976,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1335,Z2043,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3319,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z897,Z4086,Z897,Z897⟩,Z1570,(R Z2380 u106 106)⟩,⟨⟨Z373,Z3637,Z373,Z373⟩,Z1039,Z1773,Z2647⟩,⟨⟨Z529,Z3922,Z529,Z529⟩,Z1189,(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨Z722,Z4006,Z722,Z722⟩,Z1432,(R u57 Z2074 57),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨⟨Z156,Z3412,Z156,Z156⟩,⟨(R Z930 u81 81),Z4107,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1620,(R u111 Z2430 111)⟩,⟨⟨(R u1 Z420 1),Z3696,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1073 85),Z1810,Z2666⟩,⟨⟨Z566,Z3940,Z566,Z566⟩,Z1222,(R u101 Z1939 101),Z2859⟩,⟨⟨Z779,Z4030,Z779,Z779⟩,(R u85 Z1475 85),(R (R (R Z2193 u44 44) u47 47) u171 171),(R u60 (R u57 Z3003 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3162 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,(R (R Z4054 u91 91) u106 106),Z802,Z802⟩,Z1525,(R (R Z2299 u47 47) u173 173)⟩,⟨⟨Z187,Z3505,Z187,Z187⟩,⟨(R (R Z983 u81 81) u91 91),Z4134,(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2557⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,(R u85 Z1112 85),Z1854,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1293,Z2016,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u111 Z3257 111) 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z821,Z4072,Z821,Z821⟩,Z1545,Z2348⟩,⟨⟨(R Z326 u5 5),Z3601,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1022,Z4159,Z1022,Z1022⟩,Z1734,Z2606⟩,⟨⟨(R Z510 u106 106),Z3903,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1158 85),(R u37 Z1880 37),Z2791⟩,⟨⟨Z681,Z3983,Z681,Z681⟩,Z1339,Z2051,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3325,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z903,Z4090,Z903,Z903⟩,Z1582,(R u111 Z2413 111)⟩,⟨⟨(R Z378 u136 136),Z3644,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1046 21),Z1785,Z2651⟩,⟨⟨Z533,Z3926,Z533,Z533⟩,Z1195,(R u37 Z1908 37),(R Z2832 u63 63)⟩,⟨⟨Z730,(R Z4018 u91 91),Z730,Z730⟩,(R (R Z1444 u91 91) u124 124),(R u121 Z2106 121),(R u57 Z2952 57)⟩⟩,⟨⟨⟨Z160,Z3425,Z160,Z160⟩,⟨(R Z934 u81 81),(R Z4114 u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,(R (R Z1627 u28 28) u160 160),(R (R (R Z2457 u44 44) u47 47) u176 176)⟩,⟨⟨(R u65 Z437 65),Z3749,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1078 21),Z1817,Z2677⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z3945 u91 91),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1227,Z1958,(R u64 Z2874 64)⟩,⟨⟨Z783,Z4036,Z783,Z783⟩,Z1496,(R u111 Z2203 111),(R u127 (R u121 Z3036 121) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3178,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z807,(R Z4058 u91 91),Z807,Z807⟩,Z1530,Z2329⟩,⟨⟨(R Z272 u5 5),Z3521,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z990,Z4139,Z990,Z990⟩,(R u101 (R u65 Z1692 65) 101),(R Z2565 u178 178)⟩,⟨⟨Z479,Z3870,Z479,Z479⟩,(R u21 Z1131 21),Z1865,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z642 u5 5),Z3968,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1309 u28 28) u154 154),Z2023,(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z87,(R u64 (R u60 Z3277 60) 64),Z87,Z87⟩,⟨Z825,Z4077,Z825,Z825⟩,Z1551,Z2359⟩,⟨⟨Z343,Z3606,Z343,Z343⟩,Z1029,Z1754,(R Z2616 u179 179)⟩,⟨⟨Z518,Z3908,Z518,Z518⟩,(R u85 Z1168 85),(R u101 Z1889 101),Z2795⟩,⟨⟨Z690,Z3990,Z690,Z690⟩,Z1358,Z2056,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z4095,Z920,Z920⟩,(R u127 Z1589 127),(R u127 (R u111 Z2418 111) 127)⟩,⟨⟨Z402,Z3663,Z402,Z402⟩,(R u21 Z1053 21),Z1791,(R u60 Z2658 60)⟩,⟨⟨Z543,Z3930,Z543,Z543⟩,Z1206,(R u37 Z1913 37),(R u127 Z2840 127)⟩,⟨⟨(R (R Z746 u47 47) u143 143),Z4022,(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,(R u21 Z1452 21),(R (R Z2138 u44 44) u170 170),(R u57 Z2956 57)⟩⟩,⟨⟨⟨Z165,Z3445,Z165,Z165⟩,⟨Z944,(R Z4118 u106 106),Z944,Z944⟩,Z1640,Z2474⟩,⟨⟨Z455,Z3773,Z455,Z455⟩,(R u21 Z1083 21),Z1822,Z2685⟩,⟨⟨Z596,Z3949,Z596,Z596⟩,Z1231,(R u37 Z1971 37),Z2888⟩,⟨⟨Z787,Z4040,Z787,Z787⟩,Z1506,Z2220,(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3137 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z794,Z4045,Z794,Z794⟩,Z1513,(R (R Z2272 u106 106) u124 124)⟩,⟨⟨Z180,Z3488,Z180,Z180⟩,⟨Z957,Z4125,Z957,Z957⟩,Z1653,Z2511⟩,⟨⟨Z466,Z3816,Z466,Z466⟩,(R u85 Z1104 85),(R (R Z1844 u44 44) u164 164),(R Z2695 u124 124)⟩,⟨⟨Z612,Z3954,Z612,Z612⟩,(R u57 Z1248 57),(R u111 (R u101 Z1995 101) 111),Z2898⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3206 u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z812,Z4065,Z812,Z812⟩,Z1538,Z2340⟩,⟨⟨Z291,Z3546,Z291,Z291⟩,⟨(R (R Z1013 u28 28) u148 148),Z4146,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,Z1723,Z2589⟩,⟨⟨Z488,Z3892,Z488,Z488⟩,(R u21 Z1142 21),Z1870,Z2766⟩,⟨⟨Z648,Z3973,Z648,Z648⟩,Z1325,Z2034,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R Z3288 u63 63) 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,Z4083,Z883,Z883⟩,Z1559,Z2375⟩,⟨⟨Z353,Z3632,Z353,Z353⟩,Z1036,Z1765,Z2644⟩,⟨⟨Z524,Z3918,Z524,Z524⟩,Z1182,(R u101 Z1896 101),Z2803⟩,⟨⟨Z718,Z4001,Z718,Z718⟩,(R (R Z1366 u28 28) u155 155),Z2064,(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z151,Z3384,Z151,Z151⟩,⟨Z926,Z4104,Z926,Z926⟩,Z1608,(R u111 Z2426 111)⟩,⟨⟨(R u1 Z408 1),Z3689,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1064 85),Z1801,Z2663⟩,⟨⟨(R Z559 u91 91),Z3935,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1218,(R u101 Z1936 101),Z2851⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,(R u21 Z1464 21),Z2170,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3150 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,(R Z4051 u91 91),Z798,Z798⟩,Z1519,(R u37 Z2284 37)⟩,⟨⟨Z184,Z3498,Z184,Z184⟩,⟨Z969,Z4129,Z969,Z969⟩,(R Z1657 u128 128),Z2547⟩,⟨⟨Z472,Z3821,Z472,Z472⟩,(R u85 Z1109 85),Z1851,Z2700⟩,⟨⟨Z616,Z3959,Z616,Z616⟩,(R u121 Z1271 121),(R u111 (R u101 Z1999 101) 111),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3210 u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z817,Z4069,Z817,Z817⟩,Z1542,Z2345⟩,⟨⟨Z308,Z3560,Z308,Z308⟩,⟨Z1017,Z4154,Z1017,Z1017⟩,Z1728,Z2593⟩,⟨⟨Z499,Z3900,Z499,Z499⟩,(R Z1154 u151 151),(R u37 Z1876 37),Z2777⟩,⟨⟨Z671,Z3977,Z671,Z671⟩,Z1336,Z2045,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3321,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z898,Z4087,Z898,Z898⟩,(R Z1575 u63 63),(R u111 Z2409 111)⟩,⟨⟨(R Z375 u136 136),Z3639,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1040,Z1774,Z2648⟩,⟨⟨Z530,Z3923,Z530,Z530⟩,Z1190,Z1905,(R Z2827 u63 63)⟩,⟨⟨Z723,Z4009,Z723,Z723⟩,Z1434,(R u57 Z2076 57),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨⟨Z157,Z3415,Z157,Z157⟩,⟨(R Z931 u81 81),Z4109,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u64 Z1621 64),Z2435⟩,⟨⟨(R u1 Z421 1),Z3742,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1811,(R u60 Z2667 60)⟩,⟨⟨Z567,Z3941,Z567,Z567⟩,Z1223,(R u101 Z1940 101),(R u64 Z2861 64)⟩,⟨⟨Z780,Z4032,Z780,Z780⟩,(R u85 Z1478 85),(R (R Z2194 u44 44) u171 171),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3168,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z803,(R Z4055 u91 91),Z803,Z803⟩,Z1526,(R u111 (R u101 Z2304 101) 111)⟩,⟨⟨Z247,Z3506,Z247,Z247⟩,⟨(R (R Z984 u81 81) u91 91),Z4135,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2560⟩,⟨⟨Z476,Z3865,Z476,Z476⟩,Z1128,Z1855,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z621,(R Z3965 u91 91),Z621,Z621⟩,Z1294,Z2017,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u127 Z3259 127) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z822,Z4073,Z822,Z822⟩,Z1546,Z2353⟩,⟨⟨Z331,Z3602,Z331,Z331⟩,⟨Z1023,Z4163,Z1023,Z1023⟩,Z1735,Z2610⟩,⟨⟨Z512,Z3905,Z512,Z512⟩,(R u85 Z1159 85),(R u37 Z1882 37),Z2792⟩,⟨⟨Z684,(R Z3985 u91 91),Z684,Z684⟩,Z1340,Z2053,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3326,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z904,Z4092,Z904,Z904⟩,(R u127 Z1583 127),(R u127 (R u111 Z2414 111) 127)⟩,⟨⟨(R Z379 u136 136),Z3645,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u21 Z1048 21),Z1787,(R u60 Z2652 60)⟩,⟨⟨Z534,Z3927,Z534,Z534⟩,Z1199,(R u37 Z1910 37),(R u127 Z2837 127)⟩,⟨⟨Z735,Z4019,Z735,Z735⟩,(R (R Z1445 u91 91) u124 124),(R u121 Z2109 121),(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨Z936,(R Z4115 u106 106),Z936,Z936⟩,Z1634,(R u111 Z2462 111)⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1080 21),Z1818,Z2679⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z3946,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1228,(R u37 Z1959 37),Z2875⟩,⟨⟨Z784,Z4037,Z784,Z784⟩,Z1500,Z2205,(R u127 (R u121 Z3037 121) 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3183 u190 190),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,(R Z4059 u91 91),Z808,Z808⟩,Z1532,Z2330⟩,⟨⟨Z284,Z3522,Z284,Z284⟩,⟨Z992,Z4141,Z992,Z992⟩,(R u101 (R u65 Z1698 65) 101),(R Z2567 u178 178)⟩,⟨⟨Z480,Z3871,Z480,Z480⟩,(R u21 Z1132 21),Z1866,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z643 u5 5),Z3969,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1310 u28 28) u154 154),Z2026,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z88,(R u64 Z3278 64),Z88,Z88⟩,⟨(R u21 (R u1 Z836 1) 21),Z4079,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1553,Z2365⟩,⟨⟨(R Z348 u69 69),Z3609,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1030,Z1757,(R Z2618 u179 179)⟩,⟨⟨Z519,Z3909,Z519,Z519⟩,(R u85 Z1169 85),(R u101 Z1890 101),Z2796⟩,⟨⟨(R Z695 u142 142),Z3993,(R Z695 u142 142),(R Z695 u142 142)⟩,(R (R Z1362 u28 28) u155 155),Z2057,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z139,Z3352,Z139,Z139⟩,⟨Z922,Z4096,Z922,Z922⟩,(R u127 Z1595 127),(R u127 (R u111 Z2420 111) 127)⟩,⟨⟨Z403,Z3665,Z403,Z403⟩,(R u21 Z1057 21),Z1797,Z2659⟩,⟨⟨Z545,Z3931,Z545,Z545⟩,Z1213,(R u101 Z1932 101),(R u127 Z2841 127)⟩,⟨⟨(R (R Z747 u47 47) u143 143),(R Z4023 u106 106),(R (R Z747 u47 47) u143 143),(R (R Z747 u47 47) u143 143)⟩,(R u21 Z1456 21),(R (R Z2140 u44 44) u170 170),(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z174,Z3446,Z174,Z174⟩,⟨Z945,(R Z4119 u106 106),Z945,Z945⟩,Z1643,Z2476⟩,⟨⟨Z459,Z3774,Z459,Z459⟩,(R u21 Z1084 21),Z1825,Z2686⟩,⟨⟨Z602,(R Z3950 u106 106),Z602,Z602⟩,Z1235,(R (R Z1983 u47 47) u167 167),Z2889⟩,⟨⟨Z789,Z4041,Z789,Z789⟩,Z1507,Z2256,(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3138 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z795,Z4046,Z795,Z795⟩,Z1514,(R (R Z2273 u106 106) u124 124)⟩,⟨⟨Z181,Z3491,Z181,Z181⟩,⟨Z959,Z4126,Z959,Z959⟩,(R Z1654 u128 128),(R u121 Z2516 121)⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,(R u85 Z1106 85),Z1845,(R Z2697 u124 124)⟩,⟨⟨Z613,Z3955,Z613,Z613⟩,(R u57 Z1251 57),(R u101 Z1996 101),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3207 u128 128),(R Z61 u130 130),(R Z61 u130 130)⟩,⟨Z813,Z4066,Z813,Z813⟩,Z1539,Z2341⟩,⟨⟨(R Z296 u69 69),Z3547,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1014 u28 28) u148 148),Z4149,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,Z1724,Z2590⟩,⟨⟨Z491,Z3896,Z491,Z491⟩,(R u21 Z1143 21),(R u37 Z1873 37),Z2768⟩,⟨⟨(R Z666 u69 69),Z3974,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1328,Z2035,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3317,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z894,Z4084,Z894,Z894⟩,Z1561,(R Z2376 u106 106)⟩,⟨⟨Z360,Z3633,Z360,Z360⟩,Z1037,Z1770,Z2645⟩,⟨⟨Z525,Z3919,Z525,Z525⟩,Z1187,(R u101 Z1898 101),Z2804⟩,⟨⟨Z719,Z4003,Z719,Z719⟩,(R Z1367 u155 155),(R u57 Z2067 57),Z2946⟩⟩,⟨⟨⟨Z152,Z3385,Z152,Z152⟩,⟨Z927,Z4105,Z927,Z927⟩,(R u64 Z1610 64),(R u127 (R u111 Z2427 111) 127)⟩,⟨⟨(R u1 Z415 1),Z3690,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1066 85),Z1808,(R u60 Z2664 60)⟩,⟨⟨(R Z564 u91 91),Z3936,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1219,(R u101 Z1937 101),(R u127 Z2852 127)⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,(R u21 Z1467 21),(R (R (R Z2191 u44 44) u47 47) u171 171),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,(R Z4052 u91 91),Z800,Z800⟩,Z1520,(R u37 Z2285 37)⟩,⟨⟨Z185,Z3500,Z185,Z185⟩,⟨Z972,Z4131,Z972,Z972⟩,(R Z1658 u128 128),Z2548⟩,⟨⟨Z473,Z3823,Z473,Z473⟩,(R u85 Z1110 85),Z1852,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z617,Z3961,Z617,Z617⟩,(R u121 Z1280 121),(R u101 Z2000 101),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u111 Z3254 111) 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z819,Z4070,Z819,Z819⟩,Z1543,Z2346⟩,⟨⟨(R Z321 u5 5),Z3598,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1018,Z4155,Z1018,Z1018⟩,Z1729,Z2594⟩,⟨⟨Z502,Z3901,Z502,Z502⟩,(R u85 Z1156 85),(R u37 Z1878 37),Z2778⟩,⟨⟨Z677,Z3979,Z677,Z677⟩,Z1337,Z2048,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3322,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z899,Z4088,Z899,Z899⟩,(R Z1577 u63 63),(R u127 (R u111 Z2411 111) 127)⟩,⟨⟨(R Z376 u136 136),Z3641,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1041,Z1775,(R u60 Z2649 60)⟩,⟨⟨Z531,(R Z3924 u91 91),Z531,Z531⟩,Z1193,(R u37 Z1906 37),(R Z2828 u63 63)⟩,⟨⟨Z724,Z4013,Z724,Z724⟩,Z1437,(R u57 Z2080 57),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨⟨Z158,Z3417,Z158,Z158⟩,⟨(R Z932 u81 81),Z4110,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u64 Z1622 64),Z2450⟩,⟨⟨(R Z429 u137 137),Z3743,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1076,Z1813,Z2674⟩,⟨⟨Z570,Z3943,Z570,Z570⟩,Z1225,(R u101 Z1941 101),(R u64 Z2867 64)⟩,⟨⟨Z781,(R Z4034 u91 91),Z781,Z781⟩,(R u85 Z1481 85),(R (R (R Z2195 u44 44) u47 47) u171 171),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3172 64),Z35,Z35⟩,⟨Z804,(R Z4056 u91 91),Z804,Z804⟩,Z1527,(R u111 (R u101 Z2313 101) 111)⟩,⟨⟨Z261,Z3517,Z261,Z261⟩,⟨(R (R Z988 u81 81) u91 91),Z4136,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2562 u178 178)⟩,⟨⟨Z477,Z3866,Z477,Z477⟩,Z1129,Z1857,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,Z1296,Z2020,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3275 60) 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z823,Z4074,Z823,Z823⟩,Z1547,Z2354⟩,⟨⟨Z332,Z3603,Z332,Z332⟩,Z1027,Z1750,Z2613⟩,⟨⟨Z515,Z3906,Z515,Z515⟩,(R u85 Z1166 85),(R u37 Z1885 37),Z2793⟩,⟨⟨Z687,Z3987,Z687,Z687⟩,Z1353,Z2054,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z4093,Z906,Z906⟩,Z1587,(R u127 (R u111 Z2416 111) 127)⟩,⟨⟨Z398,Z3651,Z398,Z398⟩,(R u21 Z1049 21),Z1788,(R u60 Z2655 60)⟩,⟨⟨Z539,Z3928,Z539,Z539⟩,Z1200,(R u37 Z1911 37),Z2838⟩,⟨⟨Z736,Z4020,Z736,Z736⟩,Z1447,Z2124,(R u57 Z2954 57)⟩⟩,⟨⟨⟨Z163,Z3428,Z163,Z163⟩,⟨Z941,(R Z4116 u106 106),Z941,Z941⟩,Z1635,(R u111 Z2465 111)⟩,⟨⟨(R u65 Z443 65),Z3765,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1081 21),Z1819,Z2680⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z3947,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1229,(R u37 Z1961 37),(R Z2882 u184 184)⟩,⟨⟨Z785,Z4038,Z785,Z785⟩,Z1501,(R u111 Z2207 111),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3201,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z809,(R Z4060 u91 91),Z809,Z809⟩,Z1533,Z2332⟩,⟨⟨Z286,Z3524,Z286,Z286⟩,⟨Z995,Z4142,Z995,Z995⟩,(R u101 (R u65 Z1703 65) 101),Z2573⟩,⟨⟨Z481,Z3872,Z481,Z481⟩,(R u21 Z1133 21),Z1867,Z2753⟩,⟨⟨(R Z644 u5 5),(R Z3970 u106 106),(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1311 u28 28) u154 154),Z2028,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 (R u60 Z3281 60) 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4080,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1554,Z2369⟩,⟨⟨(R Z349 u69 69),Z3610,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1032,(R Z1760 u106 106),(R Z2619 u179 179)⟩,⟨⟨Z520,Z3913,Z520,Z520⟩,(R u85 Z1170 85),(R u101 Z1891 101),Z2797⟩,⟨⟨(R Z697 u142 142),(R Z3995 u106 106),(R Z697 u142 142),(R Z697 u142 142)⟩,(R (R Z1363 u28 28) u155 155),Z2059,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z141,Z3359,Z141,Z141⟩,⟨Z923,Z4099,Z923,Z923⟩,(R u127 Z1599 127),(R u111 Z2421 111)⟩,⟨⟨Z404,Z3666,Z404,Z404⟩,(R u21 (R Z1059 u5 5) 21),Z1798,Z2660⟩,⟨⟨Z547,Z3932,Z547,Z547⟩,Z1215,(R u101 Z1933 101),Z2842⟩,⟨⟨(R (R Z748 u47 47) u143 143),Z4024,(R (R Z748 u47 47) u143 143),(R (R Z748 u47 47) u143 143)⟩,(R u21 Z1458 21),(R (R Z2141 u44 44) u170 170),(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z175,Z3449,Z175,Z175⟩,⟨Z946,(R Z4120 u106 106),Z946,Z946⟩,Z1644,(R Z2487 u128 128)⟩,⟨⟨Z462,Z3810,Z462,Z462⟩,(R u21 Z1085 21),(R (R Z1839 u44 44) u164 164),Z2689⟩,⟨⟨Z604,Z3951,Z604,Z604⟩,(R u57 Z1239 57),(R u101 Z1985 101),Z2891⟩,⟨⟨Z790,Z4042,Z790,Z790⟩,Z1510,Z2258,(R u57 Z3124 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
