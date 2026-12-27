import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416622097) (lf 999917328870719638) (lf 3309933)) (node (lf 113809185431687) (lf 106115557187741) (lf 123709890896033) (lf 2080803)) (node (lf 53330676293649) (lf 8412670172895966150788) (lf 1925347) (lf 14227955796)) (node (lf 468400752277372964) (lf 8707854109071898083468) (lf 16846119099) (lf 468400752277372964))) (node (node (lf 1122437) (lf 434227) (lf 53332555817045) (lf 123154966773776)) (node (lf 1482899) (lf 139650796044462) (lf 486445941139210276) (lf 12080144436)) (node (lf 1351843) (lf 127008023109831) (lf 17114718383) (lf 15772450916)) (node (lf 876591) (lf 8781650092566125265038) (lf 17249067201) (lf 876591))) (node (node (lf 13355786375) (lf 4228177943) (lf 1008927827197329612) (lf 123155772080156)) (node (lf 188423) (lf 9445602264933595545760) (lf 8781695141208057757862) (lf 123158187999296)) (node (lf 95119098552453) (lf 1044949476249747652) (lf 1007699) (lf 95119098552453)) (node (lf 4094009381) (lf 15101206733) (lf 3211559) (lf 4094009381))) (node (node (lf 13490004103) (lf 1548349) (lf 140202833862871) (lf 13422362659)) (node (lf 2214813719) (lf 46734143692805) (lf 128108608659625) (lf 1597547)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 2056371) (lf 56627600613383)) (node (lf 3154436111) (lf 14698602707) (lf 3227975) (lf 3154436111)))) (node (node (node (lf 1106053) (lf 35737416572945) (lf 9076798001593970114710) (lf 3252619)) (node (lf 44533509529617) (lf 851282596235411612) (lf 9445746397716005126304) (lf 11274838056)) (node (lf 106113677893777) (lf 56630687899719) (lf 7315693613) (lf 125358687682646)) (node (lf 97318121824421) (lf 7449747535) (lf 8188166204) (lf 97318121824421))) (node (node (lf 1351813) (lf 417811) (lf 6510321749) (lf 15771762704)) (node (lf 1482909) (lf 35738289143856) (lf 9003056068993060733092) (lf 117659824472116)) (node (lf 1351717) (lf 8486466154191170060422) (lf 16040960177) (lf 17047535718)) (node (lf 1532077) (lf 53331750395977) (lf 3187075) (lf 1532077))) (node (node (lf 13355901063) (lf 4161060886) (lf 1008927826794610844) (lf 15771861020)) (node (lf 14429642899) (lf 1597507) (lf 1908841) (lf 15772155968)) (node (lf 125905424130181) (lf 1044949476249747592) (lf 679987) (lf 125905424130181)) (node (lf 15906250925) (lf 123709085524113) (lf 3244331) (lf 15906250925))) (node (node (lf 11342520453) (lf 4094124061) (lf 1008928926708973774) (lf 14362001443)) (node (lf 6375858209) (lf 97926681079912863791333380) (lf 15638241481) (lf 116561655005256)) (node (lf 96218610196615) (lf 7315529805) (lf 9224480056518695862450) (lf 96218610196615)) (node (lf 4058562945784431820814) (lf 50583239802948) (lf 3244363) (lf 4058562945784431820814)))) (node (node (node (lf 1335431) (lf 12953460911) (lf 4501428942933745877018) (lf 10939924496)) (node (lf 7674638256168252850312) (lf 4362592303) (lf 6913040483) (lf 117659019165736)) (node (lf 15100813457) (lf 98530627489893313900199942) (lf 15906480301) (lf 17047404630)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 140203773386943) (lf 8560118009301034123428))) (node (node (lf 1543577607) (lf 1482805) (lf 6241820749) (lf 92369446043676)) (node (lf 1745077) (lf 106115691421873) (lf 57731273252903) (lf 12080472116)) (node (lf 55528894308389) (lf 44535120453641) (lf 17248886961) (lf 55528894308389)) (node (lf 1925295) (lf 12396644407632502292496) (lf 3326211) (lf 1925295))) (node (node (lf 40134925950983) (lf 12416622761) (lf 53332690001999) (lf 12080021539)) (node (lf 1319049) (lf 811075) (lf 7047274569) (lf 14228676692)) (node (lf 8412490009117514285188) (lf 1679555) (lf 2007267) (lf 8412490009117514285188)) (node (lf 15906349229) (lf 1728595) (lf 3178813) (lf 15906349229))) (node (node (lf 13490266249) (lf 4362575917) (lf 53332690051105) (lf 15301640227)) (node (lf 4362346525) (lf 125908377215173) (lf 1049465172316979368) (lf 126457259802696)) (node (lf 1035923583015338118) (lf 14027432133) (lf 17114783975) (lf 1035923583015338118)) (node (lf 12819226791) (lf 14832804037) (lf 3211601) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 12953460905) (lf 14967070931) (lf 13087408144)) (node (lf 1237139) (lf 516143) (lf 59930162274341) (lf 11275165736)) (node (lf 303139) (lf 127007486189767) (lf 17114718439) (lf 15772418144)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 9445881521099197104318) (lf 8560118009301034107016))) (node (node (lf 4764917767) (lf 4026966052) (lf 121510733455517) (lf 13087506460)) (node (lf 1237015) (lf 141300197744817) (lf 468430992672604198) (lf 13087801408)) (node (lf 88253503491431971867082756) (lf 468418346611163144) (lf 1153052362329948336) (lf 88253503491431971867082756)) (node (lf 1417261) (lf 14027448465) (lf 3178789) (lf 1417261))) (node (node (lf 9740205138888510980100) (lf 8254906427) (lf 6376054863) (lf 548899)) (node (lf 120409073885339) (lf 1859779) (lf 57731139051561) (lf 15033983072)) (node (lf 3154452519) (lf 1794255) (lf 2023635) (lf 3154452519)) (node (lf 3288719399) (lf 6107619411) (lf 3227973) (lf 3288719399))) (node (node (lf 112710479126669) (lf 4094074909) (lf 436900847076114464) (lf 876579)) (node (lf 6510092321) (lf 125908377182341) (lf 876643) (lf 117661971955796)) (node (lf 57727112241189) (lf 15906480325) (lf 1007707) (lf 57727112241189)) (node (lf 16040583343) (lf 51682885648406) (lf 3228003) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 35737416605737) (lf 1108007568553951382) (lf 3342701)) (node (lf 95667176464518) (lf 106115557138605) (lf 1153045214564942032) (lf 2080931)) (node (lf 10805813393) (lf 1630279) (lf 2056427) (lf 15772319828)) (node (lf 468396903785332744) (lf 1695823) (lf 8255152189) (lf 468396903785332744))) (node (node (lf 11074084997) (lf 3959857203) (lf 6510321755) (lf 125353990062096)) (node (lf 1745043) (lf 1581121) (lf 9003074085041039229124) (lf 13087703092)) (node (lf 1368227) (lf 127008023044231) (lf 140203773452495) (lf 17047519332)) (node (lf 10994736881380318609442) (lf 1712209) (lf 141304358772929) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 4161159206) (lf 1008927827197329564) (lf 125354795368476)) (node (lf 5838659591) (lf 9445602264933595480224) (lf 9076843046387410583718) (lf 125357211287616)) (node (lf 125905692598437) (lf 936859236700815496) (lf 1007667) (lf 125905692598437)) (node (lf 7315234853) (lf 123709085556881) (lf 3227943) (lf 7315234853))) (node (node (lf 110512261111943) (lf 35738222026805) (lf 140202833862863) (lf 13423108168)) (node (lf 4228128795) (lf 55530236715013) (lf 15638257865) (lf 1925315)) (node (lf 6912598055) (lf 1679437) (lf 1859795) (lf 6912598055)) (node (lf 7449468967) (lf 14430134419) (lf 3342663) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 11215908654132681342992) (lf 1794139) (lf 3187075)) (node (lf 114910844559497) (lf 1564735) (lf 1153045214564843680) (lf 13087604776)) (node (lf 123705863938193) (lf 47833655336967) (lf 13429720636300764741676) (lf 126458199326806)) (node (lf 101716168335525) (lf 6375989319) (lf 8188035132) (lf 101716168335525))) (node (node (lf 1613957) (lf 12550840499) (lf 53332555767837) (lf 17046831120)) (node (lf 1745053) (lf 35738289143840) (lf 9003074083391570215076) (lf 123157382692916)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 16040927409) (lf 2080875)) (node (lf 1925293) (lf 53331750395921) (lf 3227907) (lf 1925293))) (node (node (lf 13356032135) (lf 34088216215574) (lf 1826911) (lf 17046929436)) (node (lf 14429642887) (lf 565315) (lf 7047274597) (lf 17047224384)) (node (lf 125906229502117) (lf 1044949476249731208) (lf 67076786634802) (lf 125906229502117)) (node (lf 12684992677) (lf 14027399313) (lf 3309867) (lf 12684992677))) (node (node (lf 13490004101) (lf 35738221977645) (lf 1144037465621479630) (lf 14362632278)) (node (lf 6375858203) (lf 117111747322053) (lf 15638241449) (lf 117661166649416)) (node (lf 127005338443943) (lf 6241755205) (lf 16443547861) (lf 127005338443943)) (node (lf 11879702695) (lf 6174711890) (lf 3293515) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 106114751766697) (lf 14967087323) (lf 92368640737296)) (node (lf 7674638256168252833928) (lf 532543) (lf 106993846205060452603936802) (lf 123156577386536)) (node (lf 15101075617) (lf 98531217785703672605851654) (lf 1067481769849749676) (lf 125359358771296)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 9445881521099734106334) (lf 8560081976655523119240))) (node (node (lf 2617319431) (lf 32988906012708) (lf 6241820701) (lf 98966515908636)) (node (lf 14295670941) (lf 106115691421857) (lf 61029808365639) (lf 15772057652)) (node (lf 55528088969221) (lf 44535120437257) (lf 1153052362330144976) (lf 55528088969221)) (node (lf 1532067) (lf 123709085573321) (lf 3350935) (lf 1532067))) (node (node (lf 22541129293829) (lf 12953526441) (lf 6510338135) (lf 12080930868)) (node (lf 1515657) (lf 1614019) (lf 7047274537) (lf 14362001475)) (node (lf 8412526037914533249156) (lf 1794253) (lf 2007251) (lf 8412526037914533249156)) (node (lf 15906218125) (lf 5839167571) (lf 3244349) (lf 15906218125))) (node (node (lf 7379454313395251101828) (lf 4362575901) (lf 53332689952801) (lf 15302156388)) (node (lf 6509830173) (lf 117111478853765) (lf 1925227) (lf 13422649416)) (node (lf 1384489) (lf 14832771277) (lf 17114783959) (lf 1384489)) (node (lf 11745419407) (lf 1098999269653364932) (lf 3293521) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 11879653521) (lf 16846151899) (lf 109960827043856)) (node (lf 1466515) (lf 140200686117051) (lf 486445941139456068) (lf 15771959336)) (node (lf 319523) (lf 127008023060679) (lf 16040911055) (lf 17047486560)) (node (lf 483373) (lf 13893165199) (lf 9445881518900173848766) (lf 483373))) (node (node (lf 4765048839) (lf 12685058213) (lf 123709890928845) (lf 109961632350236)) (node (lf 188435) (lf 106115557171377) (lf 495453140528185382) (lf 109964048269376)) (node (lf 88255274378863047984037892) (lf 468418346611146760) (lf 1153052362061512880) (lf 88255274378863047984037892)) (node (lf 3288703013) (lf 123709085556937) (lf 3227941) (lf 3288703013))) (node (node (lf 9731907719) (lf 12819341499) (lf 123710025195735) (lf 1597475)) (node (lf 119857237680274) (lf 1613893) (lf 7047028777) (lf 15302418532)) (node (lf 56628003282983) (lf 1925327) (lf 2023603) (lf 56628003282983)) (node (lf 4228259887) (lf 5839151123) (lf 3293509) (lf 4228259887))) (node (node (lf 112711552868493) (lf 4094009373) (lf 53332622835744) (lf 1925155)) (node (lf 35736342732817) (lf 7822338331541218279556) (lf 1007723) (lf 123159530176596)) (node (lf 57727649128487) (lf 13758931085) (lf 1007675) (lf 57727649128487)) (node (lf 1450033) (lf 47834259308566) (lf 3309923) (lf 1450033))))) (node (node (node (node (lf 286727) (lf 26941055115281) (lf 1108003719927611542) (lf 3211631)) (node (lf 113261375783055) (lf 106115557138589) (lf 1013431976714698912) (lf 98967321215016)) (node (lf 12953329821) (lf 47834058006599) (lf 1941613) (lf 17047388244)) (node (lf 468400752277372936) (lf 5436465223) (lf 7315628093) (lf 468400752277372936))) (node (node (lf 13221568645) (lf 3557187603) (lf 6241869909) (lf 126453501706256)) (node (lf 14295670931) (lf 35738356260897) (lf 9003074085041039229092) (lf 109963242962996)) (node (lf 1466531) (lf 7896134315035445444742) (lf 140203773452463) (lf 15435915366)) (node (lf 1433773) (lf 53331750412361) (lf 17248821441) (lf 1433773))) (node (node (lf 13355835527) (lf 4161159190) (lf 1008927827197264028) (lf 126454307012636)) (node (lf 712727) (lf 9445602264933327044768) (lf 9076870068535266164902) (lf 126456722931776)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 811091) (lf 99517145063557)) (node (lf 7315365933) (lf 14027432081) (lf 3162411) (lf 7315365933))) (node (node (lf 9731907717) (lf 4362575931) (lf 140202699612375) (lf 14227767331)) (node (lf 4228128791) (lf 55531042086981) (lf 15638257833) (lf 2080835)) (node (lf 6912532487) (lf 5436448837) (lf 1859763) (lf 6912532487)) (node (lf 4228243471) (lf 14698569875) (lf 3162443) (lf 4228243471)))) (node (node (node (lf 1597573) (lf 106114751783081) (lf 6376104027) (lf 3219847)) (node (lf 7674566190327676371080) (lf 4362592315) (lf 1153045214430625952) (lf 109962437656616)) (node (lf 123708011454621) (lf 56629748359175) (lf 15906676941) (lf 14362173526)) (node (lf 128104984289447) (lf 7449731143) (lf 7248511036) (lf 128104984289447))) (node (node (lf 13221798021) (lf 12148170899) (lf 6510321741) (lf 10469269532)) (node (lf 1482885) (lf 35738289045536) (lf 9003074085041038983332) (lf 125356405981236)) (node (lf 55528357437477) (lf 1646665) (lf 17248936145) (lf 2081003)) (node (lf 1433763) (lf 53331750363153) (lf 3252619) (lf 1433763))) (node (node (lf 7305658333200028598407) (lf 106115288703145) (lf 53332690034775) (lf 11274616867)) (node (lf 10805764233) (lf 581699) (lf 57731273498697) (lf 13423370312)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 2023669) (lf 125906229436549)) (node (lf 11611185293) (lf 15101206673) (lf 3326251) (lf 11611185293))) (node (node (lf 11342585993) (lf 35738221977629) (lf 1843297) (lf 15033172003)) (node (lf 6375858199) (lf 125907840344261) (lf 128108474212521) (lf 123158724870216)) (node (lf 127004935774343) (lf 7315497029) (lf 16443547829) (lf 127004935774343)) (node (lf 12819243183) (lf 5704925252) (lf 3342667) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 11879686313) (lf 14832853203) (lf 98965710602256)) (node (lf 3422740499) (lf 4362592303) (lf 15504023779) (lf 125355600674856)) (node (lf 1008911880453062800) (lf 98531217821735768159698950) (lf 1957999) (lf 126458870415456)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 9445881521099734106302) (lf 8560118005452542083208))) (node (node (lf 4764803079) (lf 4026966066) (lf 123709890978005) (lf 105563585773596)) (node (lf 14295670917) (lf 106115691389105) (lf 495453140528414790) (lf 17047126068)) (node (lf 55528894341157) (lf 468418346611163204) (lf 1153052362330144944) (lf 55528894341157)) (node (lf 1925307) (lf 14027448521) (lf 3178761) (lf 1925307))) (node (node (lf 40134925950981) (lf 4228358203) (lf 6510338127) (lf 12885426211)) (node (lf 101165808402568) (lf 1630403) (lf 7047258185) (lf 14362894422)) (node (lf 8412526040113556504708) (lf 1925325) (lf 2056439) (lf 8412526040113556504708)) (node (lf 8707709976289488437388) (lf 6107603027) (lf 3350935) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 33538661785629) (lf 53332622934096) (lf 15435874339)) (node (lf 4362346513) (lf 125907571875973) (lf 893035) (lf 15772221512)) (node (lf 26940786663461) (lf 15906513101) (lf 16577781975) (lf 26940786663461)) (node (lf 16040452263) (lf 1761367) (lf 3318163) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 12953460881) (lf 9224371956933029675162) (lf 116557896908816)) (node (lf 1728659) (lf 140200686117039) (lf 486445941139456036) (lf 17047027752)) (node (lf 417827) (lf 118210990497927) (lf 16040911023) (lf 126459138850916)) (node (lf 876589) (lf 16040845519) (lf 9408965512754617893054) (lf 876589))) (node (node (lf 10134560903) (lf 9002857885867424759972) (lf 123709890928797) (lf 116558702215196)) (node (lf 5838659603) (lf 7121298999747529801888) (lf 9076870068535266394310) (lf 116561118134336)) (node (lf 88255274414894044026257412) (lf 114912455614661) (lf 1153051262549885104) (lf 88255274414894044026257412)) (node (lf 4094042157) (lf 14027432137) (lf 3309861) (lf 4094042157))) (node (node (lf 110510650499207) (lf 12819325083) (lf 140202833862875) (lf 1335363)) (node (lf 1286173) (lf 46734412161093) (lf 15638257893) (lf 15436636262)) (node (lf 2751782919) (lf 1794243) (lf 2056419) (lf 2751782919)) (node (lf 7449485359) (lf 14430150867) (lf 3342661) (lf 7449485359))) (node (node (lf 112711552966797) (lf 95507501207548606221221916) (lf 53332488618016) (lf 1335403)) (node (lf 53328528777233) (lf 8412634141899923931268) (lf 1941739) (lf 125358553464916)) (node (lf 26940786647049) (lf 15906611405) (lf 17114816731) (lf 26940786647049)) (node (lf 35737416622121) (lf 51682885550102) (lf 3342691) (lf 35737416622121))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416605713) (lf 1108007568553853078) (lf 3342703)) (node (lf 113261375774854) (lf 106115557073053) (lf 1153045214564941984) (lf 105564391079976)) (node (lf 15100813469) (lf 56630151028807) (lf 7315693645) (lf 123159664394326)) (node (lf 468400752277356552) (lf 6376005711) (lf 8188166236) (lf 468400752277356552))) (node (node (lf 11074117765) (lf 483379) (lf 53332555767885) (lf 9664552976)) (node (lf 1286277) (lf 35738221944865) (lf 8707908163813707907236) (lf 116560312827956)) (node (lf 1859747) (lf 8486430125394151096454) (lf 16040960209) (lf 15772467302)) (node (lf 1417379) (lf 53331750412305) (lf 3162371) (lf 1417379))) (node (node (lf 11208417415) (lf 3355754518) (lf 995415378645057692) (lf 10469859356)) (node (lf 5838659591) (lf 9445602263833815416992) (lf 9076870067985174806694) (lf 12885778496)) (node (lf 125906229469349) (lf 1044945627757707400) (lf 811059) (lf 125906229469349)) (node (lf 11879686309) (lf 15101206729) (lf 3195179) (lf 11879686309))) (node (node (lf 92918464454789) (lf 4094124085) (lf 140202699579599) (lf 14228414548)) (node (lf 6375612439) (lf 55531042021381) (lf 128108608430249) (lf 2080963)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 1728691) (lf 88859811084653856798556166)) (node (lf 7449600047) (lf 1744981) (lf 3195211) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 11879702697) (lf 6376087635) (lf 85771570872336)) (node (lf 7674638247921714299016) (lf 4362592315) (lf 1859683) (lf 116559507521576)) (node (lf 12953329809) (lf 56630687948871) (lf 15906676909) (lf 15772336214)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 141304358756543) (lf 6789194545579406164104))) (node (node (lf 1105927) (lf 12550824083) (lf 6510321693) (lf 10940022812)) (node (lf 1745029) (lf 35738154827808) (lf 1892455) (lf 126455917625396)) (node (lf 29139809902597) (lf 40136939708425) (lf 17248919761) (lf 29139809902597)) (node (lf 1532079) (lf 12396576851988690042896) (lf 3293443) (lf 1532079))) (node (node (lf 1122313) (lf 12953526453) (lf 6510338139) (lf 11275624488)) (node (lf 12416458903) (lf 680003) (lf 57731273498665) (lf 14227767363)) (node (lf 6641602578041397330052) (lf 1695949) (lf 2056437) (lf 6641602578041397330052)) (node (lf 15906218149) (lf 8265082710607389065360) (lf 3178801) (lf 15906218149))) (node (node (lf 13490069641) (lf 4362575925) (lf 53332690051153) (lf 15033720928)) (node (lf 1318945) (lf 112713432342661) (lf 15638012073) (lf 125357748158536)) (node (lf 783718705347707014) (lf 7315628109) (lf 16443416757) (lf 783718705347707014)) (node (lf 11879702671) (lf 6174711876) (lf 3178833) (lf 11879702671)))) (node (node (node (lf 1597587) (lf 12953460909) (lf 16846135515) (lf 105562780467216)) (node (lf 369322658980085779) (lf 516155) (lf 1876069) (lf 126455112319016)) (node (lf 1335331) (lf 118211393167559) (lf 1648378493627121710) (lf 15033262176)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 9445881521099733975230) (lf 8560118009301034123400))) (node (node (lf 2617434119) (lf 3557179428) (lf 123709890977949) (lf 10469531676)) (node (lf 954862087519223940) (lf 106115691323553) (lf 495453140528414758) (lf 12885450816)) (node (lf 55528894275589) (lf 468414498119122952) (lf 1071986469257216176) (lf 55528894275589)) (node (lf 1053944579064430754) (lf 15101206735) (lf 3326217) (lf 1053944579064430754))) (node (node (lf 40134926016521) (lf 4094124083) (lf 6376087639) (lf 12886237248)) (node (lf 120407060603027) (lf 1728707) (lf 7047258153) (lf 15033172035)) (node (lf 1368103) (lf 1695939) (lf 2023651) (lf 1368103)) (node (lf 1433647) (lf 5704933395) (lf 3178821) (lf 1433647))) (node (node (lf 112709673787525) (lf 4094074925) (lf 53332622934048) (lf 15436374118)) (node (lf 6509830161) (lf 125908377247941) (lf 909419) (lf 17047289928)) (node (lf 22542605918217) (lf 14832738501) (lf 2056315) (lf 22542605918217)) (node (lf 12819226767) (lf 51682885648454) (lf 3162467) (lf 12819226767)))) (node (node (node (lf 4630814725) (lf 1466419) (lf 1810525) (lf 117657408552976)) (node (lf 1286291) (lf 105565935583406) (lf 468429893160960036) (lf 105565196386356)) (node (lf 811043) (lf 127007083520135) (lf 17114718415) (lf 15301697636)) (node (lf 385059) (lf 14966972559) (lf 17249067233) (lf 385059))) (node (node (lf 11208302727) (lf 4228276247) (lf 123709890863261) (lf 117658213859356)) (node (lf 5838659603) (lf 9445602264933595545776) (lf 9076870068535266394278) (lf 117660629778496)) (node (lf 99517413531813) (lf 128106595147913) (lf 1007715) (lf 99517413531813)) (node (lf 7315267629) (lf 114912724066449) (lf 3326245) (lf 7315267629))) (node (node (lf 11342520455) (lf 9224227824150620029082) (lf 123710025162959) (lf 1597603)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 128108608659657) (lf 1925187)) (node (lf 6912548903) (lf 1925339) (lf 2056403) (lf 6912548903)) (node (lf 4228243495) (lf 14698586323) (lf 3211591) (lf 4228243495))) (node (node (lf 918828891648401540) (lf 106115557187765) (lf 141302345474257) (lf 1925283)) (node (lf 53330676293661) (lf 8412670170696942895236) (lf 1958123) (lf 126458065109076)) (node (lf 216195324652584968) (lf 15906480269) (lf 17114816699) (lf 216195324652584968)) (node (lf 26941189333009) (lf 1108007568553951430) (lf 3178861) (lf 26941189333009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3c4397c2930555 0x1cce1e983f88e63 0x1cd62c3854107d1 0xa6e14d829d036d) (w 0xffa39bc5a30919 0x91a39cc57308ce 0xff239dc4b90a8e 0x1544256473d8612)) (q (w 0x157c2c944a7894e 0x150c12244ad8ab2 0x1d062a483f88e7f 0x3143a1c2210489) (w 0x1d1e1e983ea8e8b 0xfea3a4c5730805 0x101a3a5c3d3018a 0xc5c200c4010ab2))) (q (q (w 0x93c343440788be 0x124425a455984a2 0x1d3e30685e68e9b 0x121a3a8c3c70905) (w 0xc7402647538b46 0x1d562a2849e809b 0x10123abc4ed0945 0x88411b47598636)) (q (w 0x1d7617583f28eb7 0x11843afc31d0801 0x1d8e26587128ec3 0x1d9631980b10c79) (w 0x1c123b3c213036d 0x1da633387030536 0x7860f281e10485 0x12320f2c219058d)))) (q (q (q (w 0xa2c156476b878e 0x1ba405886a48edb 0x1dc60ab82428edf 0x156434f82530d09) (w 0x1ad405887048ab3 0x172c2fa85ea8ee7 0xafa3bac1a3069a 0xc7400c47778432)) (q (w 0x68c2d985cc8ef3 0x1dee02581948b9b 0x127a3bec3d307d9 0x2ac353477f8a8e) (w 0xd223b2c7650152 0x11ea3c0c34706e2 0x1a7a3c1c4030896 0x1de23c2c6ab0226))) (q (q (w 0x44c35e477985aa 0x44c35f47878df6 0x8640cc47898e0e 0x1e36248849e8f17) (w 0x1e3e08381050d81 0x1e4609081230329 0x1e323afc45b0ebd 0x15241f647938996)) (q (w 0x172e2e581a28f2b 0x1e5e12d81f10541 0x1e66273816d032d 0xd823cdc3790a65) (w 0x12341cb841306ee 0x35c20e479d8916 0x4fc0cc40d787ca 0x8640cb479f8426))))) (q (q (q (q (w 0x1baa3d1c4ef0f43 0x162a3d2c3210632 0x3523d3c42f04f2 0xbc425447a980de) (w 0x16062c085688f57 0x18123d6c2790465 0x16aa3a7c34d0e9e 0x1c2e487af8c12)) (q (w 0x1c3d785e88f63 0x88411947af869a 0x1ed630485e88f67 0x11f23dbc53f0939) (w 0x88412147b98202 0x16c62d985b08f77 0x16ce1f485450935 0x1aea3dec42b07d5))) (q (q (w 0xb0a3dfc6c305be 0x14441b047c184c2 0xb5429d85350722 0x14ec0e485328f87) (w 0x1f1629985130393 0xfa23e3c57f036d 0xe8c23e47c985be 0x1f3628285868f97)) (q (w 0x16ae2d685ab000d 0x8dc2d6c54907d5 0x14ec1ba85128f9f 0x9842c547d18a6a) (w 0x1a9416f86ac8fa7 0x1f5e137858a8fab 0x6da3ecc36d0b0d 0x1ec40d147db82d6)))) (q (q (q (w 0x1f761d6847c8f63 0x1f5c13785430469 0x1f7e07782bc8faf 0x90a2e4c5c90345) (w 0x15042c347e18a8e 0x17a41a647e387d6 0x1f9613f81b68bd3 0xfa43f3c5410b15)) (q (w 0x16a42d380068fd3 0x16a621584768b4f 0x11da3e3c5030f8d 0xa4c12447eb8896) (w 0x1fbe11082468fdb 0xfea3f8c2f90951 0x150c2c547f38a92 0x1b404847f5846a))) (q (q (w 0x1fe613c82348fef 0x11da3fdc2930f75 0x1efc1f447fd81e6 0x200610482ae8fff) (w 0x1f92401c2790c69 0x86c3fb47e58506 0x8dc2a3849c8fef 0x201e2198746900b)) (q (w 0x202629d83750a69 0x12d2405c1f3010d 0xfaa406c3fb0a8a 0x117c1ff480f8866) (w 0xf8422d83fe9023 0xb7c3aa83ec9027 0xa0414381b6902b 0x205e24884b68503)))))) (q (q (q (q (q (w 0x6a411581510479 0x206601f80d482a3 0x123240dc2110589 0xedc245481d8776) (w 0xedc22f848a903f 0xf0421f848c88bf 0x116c21b84869043 0x20961d1848c9047)) (q (w 0x12e2413c1eb0589 0x12d2414c4910612 0x134c378482b8a2a 0x11c0b7482d89b6) (w 0xc241fd482f83e2 0x20ce02084c29063 0x15c4263855d0b29 0x15442b2823c906b))) (q (q (w 0x15962ba84c68aa3 0x12fa2d8c5b1000d 0x118420048378ae2 0x13742ba84c29073) (w 0x15c19d483b892a 0x98414582c0907b 0x21062828538907f 0x12e2421c4610e91)) (q (w 0x1f1c2ca48458922 0xf1c2718348908f 0x6940d782889093 0x212e24a84bc835f) (w 0x1f1a426c31f1091 0x213e2cd85970a42 0x165a428c2730c75 0x15dc12288538516)))) (q (q (q (w 0x1ed42ec48558a86 0xb1a3dac2e9069a 0x166a42bc283042e 0x202a2ccc5990aaa) (w 0x48c417459b8086 0xcae16a832a9017 0xc92193c2d5064d 0xb4c180432585aa)) (q (w 0xbee16982fa8603 0xbfa17ec2d305f9 0x48c0b742ff85a6 0x5c6091817082df) (w 0x144a194c2d50651 0x4840a7451389fa 0x54e0908152829f 0x142a0aac12102a9))) (q (q (w 0x46c0b3450b89ea 0xba616582e882cf 0xc52188c2cd0621 0xb341894315859a) (w 0x4e608c81388627 0x124a28bc4f70a2d 0x46409d449389f2 0x4f608c813c8277)) (q (w 0x1e7a031c0630f31 0x15ac3d54799849a 0x1eae2b587f08f3f 0x1fb23f8c4cd1051) (w 0xb4c3ce47ed818a 0x1f0e0d587c28f3b 0x1ff20a8c1b302a1 0x16bc0034829885e))))) (q (q (q (q (w 0x16be2e281a2800f 0xd320d1c5c70345 0x179c1a645c58bca 0x17962f5834c8b8f) (w 0x124a1a6c5ed0699 0x17f424945e78bf2 0x17b62fd84928bd7 0x16ba249c5f70925)) (q (w 0x182c2e245af8c16 0x124e30584928b8b 0x171a0d1c60d0345 0x18242dd45c78c1a) (w 0x170e30485c28b77 0x17822ecc6090bb1 0x18242f345e18c12 0x176e2fa85da8bcf))) (q (q (w 0x1a2f9c5f50be5 0x17d42f240078bea 0x16fe2ea85be8bcb 0x622dbc5d50b6d) (w 0xd5c00c45d58dc6 0xb5e16b801886af 0x62169c2d30031 0x1b8400c45f58cb6)) (q (w 0xb2616480188bef 0x6216ac2d50031 0xd4400c42d985b2 0xd761ae801886a3) (w 0x622fcc68b0031 0x1b3400c45fb8db6 0x182636880188bfb 0x62305c6b90031)))) (q (q (q (w 0x1b5400c460d8dce 0x1a2e36e80188cb7 0x6235cc6d90031 0x186400c46a38d46) (w 0x6631c80188c33 0xd8200bc01706c1 0x341b046398cbe 0x4e0098360801b)) (q (w 0x17521b0c67f0c71 0x45c2fa45d58cfe 0x17de33e85f68beb 0xb62164c65d0591) (w 0x47c2f542d9824e 0x17b608f85ec8bd7 0x179a249c11f0925 0x193c2fc45e7823e))) (q (q (w 0x17ee33985fa8bf3 0x18222fec6630bf9 0x195c30546098cce 0x1836341860c8c17) (w 0x1a2a31cc66b0cb5 0x19bc35c46578cee 0x197e32986a28cb7 0x62308c6110c31)) (q (w 0x4c440240198c5e 0x1a2e14987448c33 0x1a8e098877f0465 0x1bba35cc0611099) (w 0xd2a366c4db09ae 0xd2a368c4e905e2 0x1b5627483c705ea 0x1b6614980c50489))))))) (q (q (q (q (q (q (w 0x1b6e28683c10a65 0x1b7622e84630025 0x17e2370c2210469 0xd22371c0a3015e) (w 0x1dd2373c3c709de 0x127c27a81bf06da 0xc24357477f893a 0x146429a48058d4a)) (q (w 0x115c2f2482f89ca 0x1354391484d88b2 0x9cc31948598dee 0xedc241485b84de) (w 0x1354356485d88c6 0x314399485f8d4a 0x218e139873090c3 0x8ca432c26d0e61))) (q (q (w 0x2e420248678262 0x21ae014823c90d3 0x161a0a8c1510456 0x1eba436c49d0a7e) (w 0x8d23d7c3d707aa 0x5843d847958f2a 0x157c202415b82b6 0x1ec60af881682c3)) (q (w 0x602437c44f08ed 0x131a438c11b0232 0xdb41f748738636 0x21de114824490eb) (w 0xfa243cc42110dd 0x57c25c44218842 0x1ce243ec49110f7 0x5c305487f862e)))) (q (q (q (w 0x24a440c00d0026 0x2e4201407580ea 0x221616f833a9107 0x1832443c15d048d) (w 0x2226396800d0026 0x19c2445c41f07d5 0x223608c811f093a 0x223e27a84fb0b11)) (q (w 0x11ea2e8c5d104f9 0x13ec2c3489188aa 0x2256113854a9127 0x162a44bc2950559) (w 0x9a613488998af6 0xfa244dc5730b39 0x171a44ec2cf0596 0x227e1d785f110f2))) (q (q (w 0x82e10585af0b9d 0xebc2e7c5c50bdd 0x15d418d83fe8bdf 0x228e27c849c9143) (w 0x922452c5470971 0x90a453c1db03b2 0x13d444948a983b6 0x46c08c81829127)) (q (w 0x22b60de858c9157 0x22be28382e50b65 0x12e244cc2651131 0x76440b48b18072) (w 0x124424e48b383ba 0xe2c1c784b4916b 0x22c601b88b0916f 0x14ea45cc28b0485))))) (q (q (q (q (w 0x124424d48bb8a32 0x22fe28c8598917b 0x138c460c31b0979 0x124445848c38a32) (w 0x231e28484a0918b 0xb4a451c4f51145 0x161425048c9805a 0x99414782aa8943)) (q (w 0x5c00985fa84cb 0x6fc45648cb801a 0x233628c859c915b 0x612467c3dd0eb1) (w 0x146426248d182ae 0x48446448d38ae6 0x235607684769193 0x16ca440c6c91101))) (q (q (w 0x167246bc36506d2 0x13e424d48d98aee 0x113c1a648db89ea 0x237e00b82d491bb) (w 0xd961b283690e69 0x23862f286010a15 0x162a471c42908ed 0x80c2e548e58af2)) (q (w 0x4c31c48e783fa 0x23a63878017001a 0x146420485630979 0x1672475c4e30636) (w 0x23ac25e880b0aba 0xc6c2ba851911a6 0x23b61ea83e891a7 0x23be2d0829b109d)))) (q (q (q (w 0x85c108829b108d 0xb8c19b48478b42 0x234e27188d291e3 0x12e2479c4ad07fd) (w 0x124426787b1071a 0x146440448f582be 0x146442388f789c6 0xf7445048f98b42)) (q (w 0x23ee00780869143 0x23f6271831b0691 0x108247fc42f08ed 0x5c444442187aa) (w 0xeac23e48898e5a 0x85c10881b69203 0x140c2c9872c9207 0x494090823c920b))) (q (q (w 0x241627f8904824b 0x241e05c83030811 0x237a484c21d0c51 0xb5246fc317063a) (w 0xbbc1a5490b814a 0x243e13882ae921b 0x1e063c08301068d 0x130c25e81f502dd)) (q (w 0x1741e5834883eb 0xd24012834080bb 0x244e0af81809223 0x1f1248ac3e305ad) (w 0xa7c2ce49178a3e 0xcd41c5847a9233 0x15dc3e9491b874a 0x225e10088968fa7)))))) (q (q (q (q (q (w 0x247614988a70559 0x247e08d811d048d 0x1b3a459c8b30559 0x4a40c94921913a) (w 0x22461d288909247 0xc4245bc8b708f5 0x176c30049258076 0x190a493c50b05d2)) (q (w 0xb9439a492990c6 0x5c40c942e58a0e 0x24b60b282469257 0x24be1c483850969) (w 0xc0c19a48b7916e 0x22ce14a88b29263 0x4e2499c46507fd 0x138c25e49358386))) (q (q (w 0x15cc46149378a32 0x24e613785889187 0x11da1ccc399064d 0xd4c221493b88a6) (w 0x1bc34644438892 0x24f622583f68893 0x211a49fc2df07dd 0xcda4a0c5710a32)) (q (w 0xfc419494385be 0x2516286853c9067 0xb024a3c06105ad 0x1faa4a4c8570536) (w 0x114c399494b81de 0x1a3426886968e67 0x169c2eb82e8929b 0x254607b8476929f)))) (q (q (q (w 0x12924a9c45308e9 0x17e24aac50f0296 0x12542524957814e 0x256e1ee840492b3) (w 0x127a4aec3dd07e5 0xbc41f9495f85be 0x258e1e3853c92c3 0x259613888ad055d)) (q (w 0xfaa4b3c3c70915 0x90a207c40d081e 0x7924b4c11b023a 0x10a444e41e5849a) (w 0x25b6110854a92d7 0x10bc4b7c4530ff9 0x25ce13c86e092e3 0x12f24bac3cd0911))) (q (q (w 0x25de2b885230632 0x25e62b885190b25 0x25ee110826f0469 0x41c4bec8630c6d) (w 0x26062ba88c092ff 0x16624c1c59f0dc9 0xb224c2c51f08c6 0xedc4c3c017001a)) (q (w 0x227620f889c9313 0x2274367843d12f9 0x36e08280da887b 0x53a44ec5750809) (w 0x15d43ac497d839e 0x26261e089888eb3 0xab24c5c0f908ed 0x1b7c4c4498d8412))))) (q (q (q (q (w 0xffc02484029313 0x263e07c82ac8093 0xbec25449918526 0x265602384049327) (w 0x2424cbc2f10945 0x147c2cc4999821e 0x15542af80489337 0x2ac13c8636933b)) (q (w 0x18de3678221046a 0x267e06a824f016d 0x26861dd82ed0685 0x25fe089897f0d6d) (w 0x1b924c4c0131311 0xf041db898908ba 0x260c36f848d090e 0x1d7c009498392fe))) (q (q (w 0x11842414407880e 0x13bc038834a8ebf 0x261e00989869347 0x26960c881f10589) (w 0xdcc1db86df1311 0x1b4c22f89869313 0x2624245844b07ee 0x169449084350876)) (q (w 0xb344bf843d0d6e 0x260c20f82cf0dbe 0x1b5603586d4887b 0x32c18e89a1080d) (w 0x15f420e440780c2 0xc6c262492188ba 0x44c245497f8aea 0x261e1f080489307)))) (q (q (q (w 0x1d624c4c26f0465 0x1e404949a187c6 0xed429d49a7878a 0x26ae22580489353) (w 0xd024d6c7cb0685 0xc5c1da84e905e2 0x1841c98342935f 0xffa4d8c0cb0802)) (q (w 0x2c436749b3864e 0x26d621e86d712d6 0x18da4dbc42907d1 0x1b5c4da86a112d6) (w 0x3e4155443d887a 0x2576178895c8c6f 0x100a4dac3bd0695 0x25f425149b987c2))) (q (q (w 0x25f62a985630952 0xaaa4ddc3c70695 0x18406a426d84da 0x26fe28784a6937b) (w 0x3521a9c35308d5 0x11842c949c180e2 0x7360e6814e9387 0xc024e2c26f0555)) (q (w 0x271e1a0891106f2 0x167c1a783b7122d 0x27263a08246922f 0x4c00680170c11) (w 0x2b430449cb8e06 0xc8c48a49cd8142 0x24562ba84010806 0x273e04f80a70c11)))))))) (q (q (q (q (q (q (q (w 0x27460a3822b0479 0xfea3b3c20d0ecd 0xfc418049d387a6 0x15c425e43f18056) (w 0x13042ba832493ab 0x15d446749d7897e 0x14642b884c4919f 0x276e016814e93b3)) (q (w 0x9124eec4290fd1 0x840c749df8e82 0x15ac4ae49e18052 0x15cc1f0893292bb) (w 0x278e07b847a9267 0x10ec3ae49e5875a 0x31c443813a8ebb 0x172c2e480070b76))) (q (q (w 0x8cc0e1858c910f 0xec1fd49e784ee 0x19924f4c0c7048e 0x3c415549eb8162) (w 0x2b42fa49ed84e6 0x9cc15545f58142 0x27c618d883a93df 0x230a4f9c42b0ff9)) (q (w 0x31412349f5892a 0x19a4062891e93ef 0x16de2db805893f3 0x25a24fdc29312d1) (w 0x125446049fd8516 0x27fe26986749183 0x10221bcc37905f5 0xb12500c59d0abe)))) (q (q (q (w 0xf4c2a54a038226 0x17d2502c11f023a 0x21a41234a078646 0x15d4503811d0236) (w 0x2a4407862c90d3 0x21a41e883dd0cca 0x281e05c840890d3 0x275a434c86913f1)) (q (w 0x27424fcc4c10722 0x9fe126856d04fe 0x13ac0cc805f0be9 0x9340a3827f0ece) (w 0x27ec32a867b022e 0x10044a5866c93a3 0xcbc330840701aa 0x1994316843307de))) (q (q (w 0x19a405885f50152 0x12e40278303018a 0x46c48f80b91156 0x1934269811f0cf6) (w 0x93c434867513a2 0x206a2fac9fb0caa 0x252442b87e50536 0x15e41ea854a8cc3)) (q (w 0xb7c18885df0b8e 0x4741fa80b10cca 0x141c33c8659000a 0xe3408c849f111a) (w 0x132c08f84b9096e 0x21a433a85f50ce2 0x1d3c28b40058236 0x19e432c819f0af2))))) (q (q (q (q (w 0x12dc1c6888d0a0e 0x19c4265811f0972 0x46c43486750bea 0x46c50289ea8237) (w 0x26a2002c0050cd2 0x132c422411b8a3e 0x67e06489a0823f 0x122a2fac02d05f5)) (q (w 0xb0a32cc111079a 0x27ec32a821913fa 0x19344ff88708ccb 0xb0c33281fb1282) (w 0x25a4119828b04c2 0x46433d8117023a 0x27ec32a80050ca2 0x1eb431641178d02))) (q (q (w 0x46408e8117020a 0x27ec32a80050ca2 0x27ec2d08654800b 0x17b2002c681000a) (w 0xb442f3411785a2 0x47616885ea8233 0xfc2168c2d10925 0x2c44e643f186ee)) (q (w 0x179e2cf885c8927 0x23122f5c4cb102d 0x15ac4b045ed8996 0x19362b988ea8c5b) (w 0x225a172c43105c9 0xd6c48b465181ea 0x19962b888f88cab 0x2692330c5a10cc1)))) (q (q (q (w 0x15c44664669841a 0x13042ab84c48cdb 0x131626787b08983 0x22ba332c3550cc9) (w 0xd9c46b46718862 0xd9621883648ceb 0x19e626984d70e39 0x253233dc1310eb5)) (q (w 0x4dc11b4681905a 0x1ec6002894e8e9f 0x91a40dc59f12e9 0x95c121484582be) (w 0x1f8425b425784aa 0x21760ee81db0fc3 0x1244434c3090969 0x223639088ca90e3))) (q (q (w 0x1a7244bc4610cb1 0x2405b48ab89ae 0x2d448540b7801e 0x15cc1f08408915f) (w 0x2fc1148246918b 0x10c43ec83e89197 0x4f60dd813c8fb3 0xeb4466c0fd08f9)) (q (w 0x8640c748d7885e 0x23e6229871091d7 0x183a485c42f0c1d 0x184248bc0f301ee) (w 0x18a4009800d002e 0x15cc2308408923f 0xf0421f84889293 0x2536138858a9297)))))) (q (q (q (q (q (w 0x253e023804b0801 0x258601e80410801 0x204e2ba831b1025 0x11da445c88b0909) (w 0x56a4b4c47b06ce 0x143bf415b800a 0x169e00285a68eff 0x16c23d7c0050f5d)) (q (w 0x142d545b1800a 0x1e00280068b57 0x17322e5c0050b95 0x142e445cd800a) (w 0x16be00285ae8b93 0x1dd20d1c0050345 0x144734775800a 0x82e002820a91cf))) (q (q (w 0x1dd2002c005110d 0x137c4604887874a 0x17bc10387749183 0x1c240988690840f) (w 0x34009865a92eb 0xd324d0c719002e 0x10a41f749a58b62 0x42608482c29353)) (q (w 0x27361238547096d 0x1dd24e8c131046d 0x642283c5790a0e 0x12324f5c1970046) (w 0x48c3ed49fb8226 0x253c4b0804c8fb7 0xc8c26149fd8196 0x1eba4ffc57502da)))) (q (q (q (w 0x11f41f58a05874a 0x2412504c2dd05c2 0x282e00688890ae6 0x262a506c2dd1349) (w 0x15c4844a0f8852 0x4c426a81fb030e 0x284610c869a9213 0x1d1c38749099212)) (q (w 0x13fc2738a139302 0x4c43e74a158a02 0x284250aca150d36 0x107c3b54a1789ae) (w 0x242437a82b9142a 0xf1c2994909856e 0x137c50cc4fd09fe 0x286e48487210572))) (q (q (w 0x1cb43a3846111d1 0x2876246848b083e 0x140427f88d1097d 0x128c2fa84a491a3) (w 0x136c02b88d10a9a 0x247c26e82190d36 0xd7c1ad835503f6 0x1bd41f3850109fa)) (q (w 0x17d648487211436 0x352468c157098d 0x88412289098172 0x17d450e828b0116) (w 0xad41af835b06aa 0x2232045c2b9056e 0x15c29984dd110a 0x87448f83cf075a))))) (q (q (q (q (w 0xae427e84ff0d36 0xd7c1aa835b1342 0x28421e7c2190dea 0xf3e37a83cf09b6) (w 0x284a2fac42907d5 0x10a450a872109be 0x13fc04589a1079e 0x14041af835b06aa)) (q (w 0x15ac26f89968117 0x1d121e7c50109fa 0x9e432448858516 0x1c0c05586e1132f) (w 0x15c0c3408b8116 0x1eec0bb875a9427 0x286e26e84be942b 0x12f250ec131030d))) (q (q (w 0x140427f84bf0096 0x288605886b2943f 0x9f42c44a238116 0xfb4096880f0932) (w 0x16ac2b685d3111a 0x8a4094801b047a 0x6142a18549044e 0x63434d82430302)) (q (w 0xd6c1aa81fb02ae 0x132435986df06be 0x2a4403864884fb 0xc8c512c70f0ba7) (w 0xbc50f827d098e 0x1acc145850109fe 0x209419a427d8e06 0x24fc20f84290e32)))) (q (q (q (w 0xd7c2b6888d05be 0xc0c37a835b06aa 0x1c3c48489d2904b 0x1324412833f0636) (w 0x2742ea433f8606 0x1404281886b0ad2 0x131c0c6816e813b 0x14040d884ff067e)) (q (w 0x21ae0548648867f 0x12f441289811449 0xad428084ff067e 0x288c38182b9056e) (w 0x1acc2b6888d142e 0xd6c1aa835f0116 0xa8c511827d013a 0x22c35982b50562))) (q (q (w 0x17a42f08312813b 0x2742ba8a2484fb 0x288c381808b0d66 0xc8c3b884c6813b) (w 0x1c3a158c50109fe 0x241422582b110c2 0x87c51187030516 0xac604e855b0572)) (q (w 0xac415cc0ad0ba9 0x22c359809d045a 0x2760af87f08117 0x8b605885d30e05) (w 0x90a158c44b10c1 0x57c0c2431382be 0x17c34d8681067f 0x32c06a804f00c2))))))) (q (q (q (q (q (q (w 0x8b447480a10baa 0xd6c1aa81fb015a 0x1c9c15b82b506be 0x88418942b58116) (w 0x156e04c80d48627 0xa2c10c83130d35 0xad4359808b0e4e 0xad607b847c8117)) (q (w 0x128a2e9c4d31421 0x140427e82f10ad6 0x7ec50986f48bc3 0xd7c1ad821d123e) (w 0x1404252812906aa 0x10ac23e477189fa 0xd6c4d0864901fa 0x2a4381835f06aa))) (q (q (w 0xe8c3b88a190bc2 0x128c252853313b6 0x140427e84ff0356 0xd6c10e891f0d36) (w 0xcfa3b8c35506be 0x1dc427486f500ae 0x87448f869b03f6 0x174c1aa835f06b6)) (q (w 0x129409489128ee3 0x13f40fd87710a62 0x14c62e9869b0a02 0x13fc28185950e59) (w 0x1dc62d0872c8ba7 0x22c298854d0ba6 0x35406585d48a63 0x14c4390455b8ab6)))) (q (q (q (w 0x174e11686b28a63 0x1fc60fd81810262 0x1fc2412c0a30ba9 0x16542b9870f02be) (w 0x13fc045869b099e 0x14c62d085310a06 0x1cb23f8c0af0ab5 0x1652298c2190a62)) (q (w 0xac17d49058ae2 0x13f41aa856d0956 0x15c50e49098a02 0x138c26e86f5111a) (w 0xd7c1ad83550992 0x12944ed84a29227 0x140427e81ab13b7 0x28462b8872c8357))) (q (q (w 0x1c9c27f8501097e 0x287c0b74a198a62 0x1c84252854d143b 0x55c0c081290262) (w 0x13f40d881fb1432 0x14c439382190d36 0x287425f4a198a02 0x285c39081ab0a9a)) (q (w 0x8c40d882191432 0x13fc28085310e4e 0x285e11089f68357 0x7ec10e8913123d) (w 0x1c9c1af835b06aa 0x6ae34d81ab0a62 0x6aa489c0bf07f1 0x168c23441ab8432))))) (q (q (q (q (w 0x1cb42b885950b3a 0xd7c1ad84ff0a06 0xae605082b89433 0xb52045c08b1431) (w 0x1acc33f80a1015a 0xc8c045467f8356 0x22e29887270cfe 0x1c8233fc1ab1441)) (q (w 0x1bd44848a1985be 0x1c3c1f783d10eb2 0x11c1168433101e 0x60409481b102de) (w 0x63434d81fb0992 0x28442638157097a 0x14c4393867f0e06 0x1924045850109fe))) (q (q (w 0x22e0d586b30152 0xff20c6c0471031 0x27c16a41ab818a 0x21ac3594531814e) (w 0x1d6613782a88cff 0xfa240cc0af1049 0x2f42d84825883e 0x71424e40bd869a)) (q (w 0x178437a486b8382 0x178626584d10e42 0x13fc28185731385 0x270e03783489213) (w 0x178a508c56b0949 0x1dd22f1c3110b62 0x27c2ea4a1d84e2 0x15e421285869443)))) (q (q (q (w 0x57c45282429447 0x9bc139867e914b 0x1b2414981fb0552 0x3d4157408b8116) (w 0x265602589948cff 0x2b42ea805b0ab5 0x19222adc10f0142 0x16c06a4a25850a)) (q (w 0x28a6214893e944f 0x24d624f89350935 0x90a515c2230465 0x10944764a2d844e) (w 0x17fa517c2df11db 0x56c25c4a318b5e 0x173e2e783b082b7 0x28ce09982e7093d))) (q (q (w 0x12121e7c3cf0e41 0x10ac32443c98792 0x17240ae85aa946b 0x28e60af89c8946f) (w 0x28ee2bd82670b11 0x11f251ec2db0ef9 0xec2d84427884e 0x59c0d185c0947f)) (q (w 0x3ee07d82aa8b83 0xcda1e7c3cf0de9 0xae219bc4dd1432 0xaaa50cc0d500be) (w 0x1a2c3644a4181ce 0x27da521c22d0d66 0x2214482872702be 0x8842d184ff0a06)))))) (q (q (q (q (q (w 0x94c44282c493ef 0x44c2d189f70d36 0x22c11686b31486 0x2422116c72d0e32) (w 0x1cb4116870f0b3e 0x404314422d8e32 0x8b41d183cb08f6 0x242629f84b68e33)) (q (w 0x27de25e8a1f0649 0x114c06287410db1 0x63c2728170943f 0x10b44804a438332) (w 0x1cce06287329203 0x291615481750f75 0x13fc272857113ed 0x8b24fbc50106b6))) (q (q (w 0x3144e44a47943e 0x13fc23485989493 0x8b4236835f06b6 0x291c36488850b42) (w 0x174e2e9872d07ea 0x291e0ef81e7096d 0x1b2414986370459 0x3f451282bc9497)) (q (w 0x93c116808b01de 0x2c42148702944b 0x28961168a2508ee 0x293638189f30c91) (w 0x1c3c512855b0c51 0x1aca2adc24f0ba6 0xa2c2ad8a258dc2 0xc0c19b455b9496)))) (q (q (q (w 0x1c9c2ba84c7097e 0x140427f815702be 0x162a19bc5d30e1e 0x90c2a18a4f8852) (w 0xc8c15c4a51845a 0x57c3938575098e 0x140427f8a5102ae 0x1c0c2e9870f0ab6)) (q (w 0x32c15c455b8162 0x156e2ad869a94a3 0x3bc08285a90c91 0x93c50c4a53845a) (w 0x2944058870314a6 0x292c2e9870f0ab6 0x15d4439455b944a 0x13fc0ab815f0e4e))) (q (q (w 0x238c11648738a02 0x1c0a471c22d01f2 0x238e35988e30162 0x1b24471826f0ab5) (w 0x2c40548a4c91c7 0xe8c1a14a19845a 0x10a44d4847505b6 0x1c3c04f85d5063a)) (q (w 0xa2c15e80d30ba6 0x294c2ad82610116 0x21cc3dd88e3045a 0x265c05385d30e1e) (w 0x34e2ad8a190d66 0x11d41f582dd1409 0x34c37a84291352 0xbc09786df09e6))))) (q (q (q (q (w 0x265c053809f0baa 0x1acc1168221046e 0x1e7a069c55b1432 0x2ac4cb4a0589d2) (w 0x28642ad86b3144b 0x34e34d80d30e06 0xeb404f8a3508e9 0x1b402f86290baa)) (q (w 0x27843ad8129031e 0x270437a822d0116 0xaf414587bb02ae 0x984129808b14a6) (w 0x34c50c86b30ab6 0x2894381462991c6 0x2864359855b0c52 0xa2c52982bc8c53))) (q (q (w 0x156c130808b048a 0x2e447180d304a6 0x286435986290442 0x1fc408289969383) (w 0x175403489c10e06 0x94c31480cb0192 0x238c50c86b301a6 0x34e2e9870f0ab6)) (q (w 0xc6c2a384b90e4d 0x21cc20082430606 0x34c22585d30e1e 0x18a616f87548ab7) (w 0x28823aac7e707d5 0x140c44d47f1814e 0x112c2e9870f09fe 0x21ce396850381a6)))) (q (q (q (w 0x13cc1f780f31411 0xbc116842b0dbe 0xa2c2ad86f50572 0x1a6c054864910e6) (w 0x1bd450a83368573 0x21cc145855b0f76 0xae615c86b30d36 0x1c0c1ee87490e59)) (q (w 0x174c38782b9066f 0x140a15cc0d30896 0x6d40d8872d053e 0xa2c0ab87ba853f) (w 0x98409482bd031e 0x17c11082350eb6 0x414129808b0fe2 0xae414f80a90d66))) (q (q (w 0xf443a482a08573 0x1c3c0da81b107d6 0x10ac069844b0ba6 0xae4324822d10e6) (w 0x112c2e9870f066e 0x168450541b181a6 0x32c06485d50896 0x1cb41af835506b6)) (q (w 0x1c3c0d8829f01a6 0x114c38c40d38ba6 0x1bd429b89810e1e 0x1a6c26984db0e4e) (w 0x22c28084fd09fe 0x6c611680d30992 0x6d61168a1f0e1d 0x10ac23e83a30a6d))))))))) (q (q (q (q (q (q (q (q (w 0x22c27e84ff01fe 0x8b611680d30992 0x1fc43ad805f1245 0x55c06984c90116) (w 0x2a435982930f76 0x6c60d8822d0c92 0x13f427f87710a69 0x8b606984c90116)) (q (w 0x1b2214fc1290eb5 0xf3a0d8c1b1045a 0x178439384d709b6 0x34c26481b10e06) (w 0x22c0318818845b 0x34c26485e10e4e 0x1a6c0da86c904a6 0x18e0d88703045a))) (q (q (w 0x1a6c03189f70e59 0x1c0c2f08727045a 0x18e06984c90362 0x128c25280a31191) (w 0x1bd426a87210ad6 0x1a6c03189ff1302 0x1c0c2f08727045a 0x140406984c90362)) (q (w 0x61a031c4ff09fa 0x1094472408b803e 0x10dc21f888081a7 0x6d601d81828363) (w 0x1622116c4530d25 0x4f40c242b98af6 0xcbc3d8413d8306 0xf1c1a0432f803a)))) (q (q (q (w 0x60a1aac4e3066f 0xc240af87b1003e 0xc144d2432f865e 0x74045435b85c2) (w 0x13ec27c854a8117 0xf3e27189d886bf 0x13ce1e384e90681 0x137428c849513a9)) (q (w 0xc242f2811689fb 0xc3c1684117860a 0x45c17487b50bae 0x45e1b585830a96) (w 0xb4621884250bd1 0x1d6a27fc2671455 0x9642a54501825e 0x150c2c342598486))) (q (q (w 0xb74185835a8a07 0xfec01a81b48ab7 0x9c0e640c38186 0x4ac13a8238804f) (w 0x25e05f8096836b 0xce20e6c5191209 0x47417484bb02ee 0x1e3c4b3411d8bba)) (q (w 0x5de31a86c10d76 0x15c424a85191435 0xe3c2d8811c8ba7 0xfec05e80bf070e) (w 0x10c42c181170a96 0xfb43ad840f046a 0x27a41af850107d6 0x12ea05ec3d30442))))) (q (q (q (q (w 0x1164168411782be 0x218421e80bc823b 0x176c2de40bd8cf6 0xdc19c813d05d2) (w 0xe2c1c383fb0062 0xdc1fd42d18002 0x16f41858051027a 0x416885e50f6a)) (q (w 0x8a41ad827c80a3 0x1fb436c83fb02be 0xb461e980c508b2 0x1c9438f85d30e55) (w 0x55c0ae815f05a2 0xfb41b5840f0fda 0x128a168c3d307d6 0x2fc43b430b89ba))) (q (q (w 0x7c00e818286b7 0x1aba1afc8cb0b62 0x152e35686b50ba6 0xa6a185c4950615) (w 0x18c0db429b80c6 0x16f6031879c836f 0x1f922eac0630fa1 0x18c14045db80c6)) (q (w 0x178603187c48503 0x4a006c0630019 0x18c00b401380c6 0x192603186dc802f) (w 0x23ba34dc063108d 0x18c48146b380c6 0x198603186608d93 0x237a36ec0631281)))) (q (q (q (w 0x18c20346df80c6 0x1bd60318766880f 0x962031c0630fb5 0x174c33b4259844e) (w 0x1c0e09186730d06 0x2252387c5d30d89 0x7ec0c047198af6 0x44c32047218252)) (q (w 0x57c3874727820a 0x11641a6835f02ae 0x10c402886c30d96 0x103c1f686c707d6) (w 0xf4c21e8861017a 0x25c075835a86bf 0xcbc13e40978452 0x21841e980510ab6))) (q (q (w 0x191a028c43d017a 0x25c02880eb8152 0xfb4062845907f6 0x10c44038861081e) (w 0x197a028c3d307d6 0x1d4c35a4097801a 0x107c02886ab0f0a 0x2f41e9873307d6)) (q (w 0x1461af88610896 0xb4205ec2910b95 0x1460288861087a 0x1dd2168c5af0ba1) (w 0x4b4463432f852e 0xe2c13e82df065e 0xd6c1fd815902be 0xf4c00180bf1196)))))) (q (q (q (q (q (w 0x10340288671087a 0x16ac08e400390c2 0x10f41e980c3023b 0xb9c3a3800310c2) (w 0x10f408e40c380a2 0xb9c3a3800310c2 0xa64197400380a2 0x5741fd82490716)) (q (w 0x30c0968003018e 0x144338843d07a6 0xfb44308747081a 0x10cc2c6400387a6) (w 0xf1c083888a8187 0x10cc37987170c8e 0x236c44982df0852 0x218422583d30006))) (q (q (w 0x4c32b400380a2 0x176a028c00d002e 0x8844f4411d8a42 0x47608e82be86bf) (w 0xb1416382830535 0x176c14d82c08717 0xe2e1c5820d0426 0xb1416382870535)) (q (w 0x26ea2adc219081f 0x25a2e8c07109de 0x1cb600b870f8026 0x1d9e2758143137d) (w 0x19a60a386690bb5 0x1dc600680170bf1 0xfea3c7c5430465 0x3143f6835b147e)))) (q (q (q (w 0x116422b834d0526 0x115e139863086b7 0x1b9a3cec78f0b15 0x14542cc46e780e2) (w 0x1f1634586b48f63 0x172a3e8c4ef12c5 0x2134155865104e2 0x1b6411387db8862)) (q (w 0x1f6e07a87da8fcb 0x1d1c21980a90c81 0x2a431847f188a6 0x1f92001c4330006) (w 0x44431a860f0526 0x10cc0778113020e 0x1df6170877c8fcb 0x18ea1c5c5a30715))) (q (q (w 0x1f6c307877d0792 0xa4c36c835b044e 0x2a4317838b0c6a 0x10c400182510fca) (w 0x107c22583d30866 0xe3f8843d0e8e 0x121a1adc5a30ab5 0x18cc083838b8b3e)) (q (w 0x112c21484330d56 0xe0018747083e 0x1b8414c8277065d 0x8540db432f8e8a) (w 0x41c31a43c9841e 0x1164197477d8226 0xcbe218843d081a 0x1ad2001c0030e8e))))) (q (q (q (q (w 0x10cc32580a9065e 0xe43080030e8e 0x14e2197c5150e99 0x15e420847478a42) (w 0x1d360ec82428823 0x183a3b6c1fb0ed9 0x1dc2088c1070222 0x1bd40cc47718026)) (q (w 0x1bd60a3827f09da 0x5a60b4805f031d 0x8ca3edc2e11419 0x170c2f447e58386) (w 0xd9e1b383348b87 0x13d42c3843301d5 0x3ae00184fb0d62 0x13e41e984fb12d9))) (q (q (w 0x12fa001c00301d6 0x114c4c540eb8a3a 0x86408e85988a3b 0x13bc3bd411d8b42) (w 0xde22f4c0710dce 0xae25484a50056 0x58c25b43798aae 0x10dc21f80168ef7)) (q (w 0x20661d189308fe3 0x211e28682ed094d 0xaa426c44b12f1 0x1fc438748738aa2) (w 0xe44195470f886e 0x129a195c3470696 0x1fc6276814905ea 0x21de2a685570951)))) (q (q (q (w 0x654445c1eb02e1 0x10943ba48958332 0x28c428548c78862 0x1b9c2de85d09197) (w 0xf0424645d1878e 0xd6e086835a91b7 0x237e09081230321 0x156a2c1c58307d5)) (q (w 0xa3405e455b820a 0x20f61d6883c817b 0x1f6a295c52b0d35 0x145429a47db8596) (w 0x1a4c26b871291c7 0x22ae455872291df 0x1e4633180710f21 0x1a12292c525097d))) (q (q (w 0x25ba481c6ad09ae 0x94c3c849238856 0xfd447c88609263 0x3400985fc90c3) (w 0x51c43948f9802e 0x18c2924873849a 0x2222292c571036e 0x10724a0c5190a36)) (q (w 0x3662a9854f01b2 0x22d220ec3b50e59 0x88c0ad48b5899e 0x25620adc547044a) (w 0x4ac119422589ba 0x258e05589ce92b3 0x2302462c4651189 0x13a442348c18aea))))))) (q (q (q (q (q (q (w 0x225e2cf8896908f 0xcfa3d7c2cf0f5d 0x93437a433f89a6 0x156e129855a8deb) (w 0x9f2165c2cb0f69 0x93408e427d859a 0xb362a68378823b 0x21721bcc56d10e5)) (q (w 0x93433447b582c6 0x133626688708cd3 0x321f6c2df07d9 0xd0a1ddc3bb0766) (w 0x7c42e943f187e2 0x192400b809690bb 0x1a3204bc46308ba 0x132c34b48718d9a))) (q (q (w 0x1a52439c6790d2a 0x21c6366887109aa 0x262e34e84d30e51 0xcf619e837105f5) (w 0x125411281cb13b5 0xf243e18524932f 0x1c8c26587288a4b 0x1ab426586ae937f)) (q (w 0x1d8e3b187149383 0x1bc23d9c2610f65 0x1c724e7c4d50996 0x273e4e786ef09a2) (w 0x49c3418519106d 0x3416c48378246 0x1e7a4ecc013002e 0x5524edc49509be)))) (q (q (q (w 0x27860c889eb039e 0x1eaa0f6c1ed036d 0xbf23d5c4950292 0x88c11a49e986e2) (w 0x91c01d83fc8447 0x5c169403b818e 0xbe417b83610026 0x4c40958004818f)) (q (w 0x5a002c43d0442 0xf641fc40d781ae 0xbe61ed891285ef 0x17021edc1310471) (w 0x2112489c03b0532 0x24c432748458442 0x94c03887a29263 0x86412982be93d7))) (q (q (w 0x265e26e899693ef 0x1a32504c0c51471 0x3141fe8a090612 0x86412682be9417) (w 0x6940d482a0941b 0x285622e89788353 0x136409982e3093d 0x127e1e0848285c7)) (q (w 0x1cda50bc15f142d 0xd8416b47378226 0x1b642a488309433 0x44c2e84a1b818a) (w 0x2886079864a8ba3 0x18ca512c7cb0a71 0x112c3fe4a2b81e6 0x28d603783429463))))) (q (q (q (q (w 0x9f2092c1250ca5 0xe61fb83f90072 0x9f609189eb0cc5 0xd2a51cc4ef0331) (w 0x28fe178807109da 0x128a525c55d098d 0x1b0a526c37506e2 0x1aea528c6c50996)) (q (w 0x1bda529c6c509a2 0x1a9252ac72909a2 0x25f252bc6af09a2 0xef40064a59815e) (w 0x90425d4a5b876a 0x12c1924241901a 0x183a52ec4bd097e 0x1c0252fc0ff0202))) (q (q (w 0x224c20f842912ba 0x1c7c09888a294c3 0x228e26984b48e3f 0x1b1a531c3dd07fd) (w 0x2002532c6b11272 0x146c42541018202 0x200648882d28a37 0x212e15f825f0d91)) (q (w 0x24e251bc159146d 0x29641f94a678a0a 0x29a61b6850a94b3 0x12fc25e804b02dd) (w 0x209e0f8882694d7 0x1c22536c2df1179 0x131a537c69109ae 0x29c62ba83ff0ac6)))) (q (q (q (w 0xc9a539c56307fd 0x1cb253ac3910026 0x15540b04a778782 0x101420c846a82c3) (w 0x14b42cb44198802 0xc844ea446b8b3a 0xc3b2452d8a46 0xe7c04245558d52)) (q (w 0x12a40128192810b 0x12c2e941938292 0x10ec1f9439f89fa 0x9dc4ac4a79818e) (w 0x29ee282858c92b3 0x2872100c2010bdd 0xffa2f7c7e91132 0x183250ec2d505ae))) (q (q (w 0x2cc00c4a7d912e 0x29fe214842f0c12 0x1afa31bc2930c6d 0x299c2534a818006) (w 0x8e411a81290a86 0x9344754a6784de 0x48c09384c29507 0x130e33585750636)) (q (w 0x2a1623384650e59 0x26544004a8791a6 0xc6c2ba819f0682 0x2a2621b83609003) (w 0x68a46fc21911bd 0xc443d785df04b2 0x22d40df818084b3 0x89c0d14311825a)))))) (q (q (q (q (q (w 0x145c4588605048e 0x178a12cc00304b2 0x9241218035012a 0x57c3da8a47067e) (w 0x48c2b2403584b2 0x10fc5444095824e 0x22d641b86768acb 0x1d92544c5710d05)) (q (w 0x2902545c26f04e6 0xfec2bb859d0516 0xc0c3f3858b07ee 0x543068571098e) (w 0x49c33b800b0022 0x10341fb43fb8246 0xdac1b343d987b2 0x239c272864e86cf))) (q (q (w 0xdae33e865d0bca 0x19bc1ed80ff0ec9 0x139429c859f0bf2 0xdac15c85050e06) (w 0x2a2c15482ab03f6 0xc0c1ec83670006 0x19dc3068571098e 0x442648123024e)) (q (w 0xff215cc00b002a 0xdac15780e901ca 0xf641b382b9051e 0xc0c1cb839107f6) (w 0x48c3068571098e 0x445458677024e 0x1324001800b002a 0x182c45a85fd0706)))) (q (q (q (w 0xa3e008800b002a 0xa3c1928a89098d 0x19dc09381230cd6 0x1b8432f428f8022) (w 0x4400580150162 0x2c304860b1516 0x182a15cc011002a 0x54008800b0526)) (q (w 0x41c2b2838a86cf 0x283c33784610717 0x621ecc0950642 0x2c00a83d913da) (w 0xd941b543d98022 0x115444c82ad08fa 0xdae21480f9089e 0xe2e4f7838b0c5d))) (q (q (w 0xf0c1b0857d1231 0x18bc3088565090a 0xe2c07780f101ea 0xf64225836b0cde) (w 0xc8415c83670c1a 0x6b41478575012a 0x2c33b860b0366 0x6b645a80150022)) (q (w 0x122c243837306c1 0x6b428c86828367 0x138c41b41ad8cee 0x6b60d68677051f) (w 0x284215cc4e30985 0xcd21b3c1270242 0x621b5c92f060e 0x2c00a860b10c6))))) (q (q (q (q (w 0xe2e32980a90022 0x134c32782510f21 0xd821ecc4c909a2 0x91a1fdc46508ce) (w 0x16ac09d81650bda 0x19f432e85c90b76 0x2c4bd860a8277 0xe2e1c580150022)) (q (w 0xfec2b989b906c1 0x15961eb83ea8987 0x15141ea8a470ee9 0x17d42d5c67d0cba) (w 0x1b8411b82550382 0x134419c42378442 0x49c0908a048bdb 0x258c3fc80188cbb))) (q (q (w 0x1e46008800b002a 0x134445ac4d31261 0x24661c580030992 0x193a3c8c2210f21) (w 0x484475493184fa 0x168430648eb8246 0x11d4074847c93df 0x2c4f7838a81d3)) (q (w 0x266a4f7c011002a 0x183442384c307f6 0x19ec14580b90ce6 0x17e40af8313048e) (w 0x48c09089ef13d6 0x246431c82210716 0x4400a800b0f22 0x147c19384089337)))) (q (q (q (w 0x15cc2cb85990abe 0x19bc1b1823693df 0x2e44f7846107f6 0xa2c2fe84d1095e) (w 0x4400a860d0b42 0x98437042378016 0x57c32789f707f7 0x18342d08237048e)) (q (w 0x18e4110838b0516 0x2c4cd87911232 0x1c6211bc011002a 0x4d409b813b0f5e) (w 0x29b44af833b06d2 0x17ec027849105be 0x237c10c84eb031e 0x2ec060816304a6))) (q (q (w 0xc4c12287bb0c9e 0x19f40918121046e 0x13443c882210716 0x54005899b0bfa) (w 0x132445a41378022 0xe44193413b8716 0x10ec1d98360846f 0x1c66243848b086a)) (q (w 0xd8440ec43b1039 0x168c38c846308ba 0x24cc05484468e33 0x122c2438373046e) (w 0x4408985a308c2 0x1f9a45ac38b0162 0x49609283eb04c2 0x10a451486730ada)))))))) (q (q (q (q (q (q (q (w 0x199c19688b50cde 0x194c1c5824f0162 0x9ec2d5824a916b 0x1f9c13481650182) (w 0xfac00c87af0a92 0x19c41f780a905ce 0x10a4092856d0bf6 0x2c433383d90cfa)) (q (w 0x4dc329838b049e 0x92e00880150016 0x168c173c46112cd 0x198c125866f0226) (w 0x18e4257860d116a 0xe2c05886671232 0x5400581370ca6 0x24bc23a41378022))) (q (q (w 0x15b42fd849108aa 0x2c43338429024a 0x4400a81370ca6 0x24c2092c13b0016) (w 0x11d41c48385022e 0x4dc1c587910852 0x49409b84550276 0x4ee22a8474824b)) (q (w 0x43c2d0821d0589 0x15c18986110516 0x17b402788eb0bf2 0xe94008800b002a) (w 0xe2c09b8125060e 0xf6648c866a8497 0x2c433384af116a 0x1a0c092824b0ca6)))) (q (q (q (w 0x24641738638824b 0x18342d187190cce 0x49433781130cc6 0x4400a800b0716) (w 0x118449981b28497 0x2c43c8865e8367 0x6cc33589190c12 0x49433781130b46)) (q (w 0xc9c00a800b0716 0x4dc1c1824b065a 0x49634184af0022 0x197426183d90ccd) (w 0x23d405c8673108e 0x4dc1c18121048e 0x88412985f902be 0xe2c092824f0cbe))) (q (q (w 0x2c00880150c1a 0x143429c41b38cc6 0x1844261821d078a 0xfdc2d080570c72) (w 0xe241c785450672 0x12e405c86730a2a 0xc1c12388f50976 0x134c110860d0366)) (q (w 0x93c2fc865f02be 0x4dc1c1812504a6 0xe2c008800b002a 0x168c230848a824b) (w 0x6ce0928656826f 0x92e25b89250969 0x6ca183c4290fc5 0xce600880150016))))) (q (q (q (q (w 0xe3e21987e7101d 0xf6621d843506c1 0x59a25ac56f07e5 0x1d4a0b3c3050b86) (w 0x14944ea43058226 0x13942ae857d0afe 0x12de2cf89790a32 0x130e2c385410f91)) (q (w 0x18e2292c433127d 0x19fa2b7c05f00d2 0x18a41f445ab8412 0xea4216847c8b87) (w 0x146e190851a8bdb 0x192a314c2211311 0xc84408467d90c6 0x10ec46d467f8aea))) (q (q (w 0x7140df82ae8e33 0x1e461338a368ea7 0x11f423b8387075d 0x16ae13985aa8f5f) (w 0x642408c45b1371 0xd52126c24d0432 0x3d44c643558636 0x236e2cf88ba916b)) (q (w 0x23ae214836508f9 0x1b7e36f83170019 0x104c1c983730e59 0x246621a872c8727) (w 0x197a150c25b0541 0x29da492c0cb0192 0x1c3c2434931876e 0x24c2387c45f1296)))) (q (q (q (w 0x116e243848d08b6 0x116c22f87191231 0x185402b833e88b7 0x26361138a369297) (w 0x45a207c105081d 0x1414471499b8606 0xa742be859491c7 0x23dc28c816f0e5a)) (q (w 0x15c436e839f12ee 0x1abc24a86b50a96 0x240c26d84d30d4a 0x194c00184c909ae) (w 0x23dc54349d582e6 0x228a47bc6530dba 0x271c35683030922 0x202429e85150a1a))) (q (q (w 0x1aa447b86af07ce 0x228e1de817313aa 0xa8c3558785026d 0x12e447a803493df) (w 0x12441888a33098a 0xd8c45184e90d5a 0x57c19686b10d42 0x1ad447b86af09a6)) (q (w 0x228e0b989d50d52 0x47c28a830311e5 0x23ce0af8573098a 0x1cb428a899b1265) (w 0x13a4287811b0a6a 0x1abc26988f30d5a 0x2a14359817311ee 0x194c4ea86a90ae6)))))) (q (q (q (q (q (w 0x23cc10b86b291e7 0x1aa42b98653150a 0x211c35648f393aa 0x60428a81290bd6) (w 0x23cc45181fb0d36 0x23dc357815f09a6 0x1ad42b981730ca6 0x1aba451c9d50d52)) (q (w 0x7ec36e821d1296 0x148447d48f38ca6 0xdfc4928539133e 0x24c048807900ee) (w 0x15c30a810f078a 0x275435483e7009e 0xa5c1214091869e 0xb8409e48f7844e))) (q (q (w 0x82c2dd883d05be 0x1ed40dd88f70b92 0x1ac40af833f0306 0x16ca09ec4db0546) (w 0xe8c29c85050852 0x137435687d50676 0x4f435785191012 0x1a9426d88f30122)) (q (w 0x1aac1e089ee8123 0x228c4ea86a90122 0x238c53640918d6a 0x5cc35784f1098a) (w 0x130a09ec4970d4a 0x1cb421483b91082 0x4f428c89790afa 0x136c16f883d0c2a)))) (q (q (q (w 0x137429a44c38d4a 0x281c12445b38a32 0x14e4145857d14ea 0x15cc2cc8593095a) (w 0x2e418188c48b77 0x147c4e684bb0e5a 0x1abc0af85bb0a2a 0x1a9426d850f0b66)) (q (w 0x15f449845b3950a 0x130c4bc86ab13de 0x1acc2d986ad027a 0x136c4798091150a) (w 0x15cc32988a30d4a 0x2464ea86a90d6a 0x251209ec91708ed 0xbac39644c3877a))) (q (q (w 0xf7433f83551026 0x26bc3ae89188b67 0x16cc4e0856b12ba 0x29e439645b387ba) (w 0x26440845bb8ad6 0x27fc3d5865f0b76 0x15d424a867f0d0a 0x1a9452b885f09b6)) (q (w 0x16ce26483dd0b66 0x26c201841b0ad1 0x15d42b583dd0132 0x15d428d4099892a) (w 0x106e286830a8137 0x26c39680c7818e 0x27fc3d5865f0132 0x295c26d84950d0a))))) (q (q (q (q (w 0x2662b584c90d4a 0x228418d83930681 0x10e446686328a37 0xf2c1de86150e5a) (w 0x25744d7841f0746 0x1abc2698685147e 0x264178895d0a36 0x1c447e40998992)) (q (w 0xf2c4f186148a37 0x2284225851b0746 0x26442f89c11206 0x2642d986aa8133) (w 0x146e54287488133 0xc9e4998987064d 0x11f22b4c3c714ad 0x233430a45b381f2))) (q (q (w 0x149c2c945bb8796 0x134c34287f10a5e 0x249418d86af1382 0x1d762b984031266) (w 0x55c12480b90a35 0x217c23585d30516 0xe4c2b9875d14ae 0xdcc2208417082a)) (q (w 0xe7c19244158d6a 0x295c42f832589fa 0x27542ad868488d7 0x18543dc869f0b42) (w 0x11ac1d186530796 0xd6435a84150d52 0x107c35584410886 0xf1c20ac6a706e6)))) (q (q (q (w 0x1a1425b86b48a37 0x194c28d86a509b6 0x105620a85690726 0x105428dc4351261) (w 0xe4427e86b48ad3 0x217c52b83730e5a 0xd6423586b48ebb 0x11ae20a80990eba)) (q (w 0x1aac20f83a30b75 0x10e4319846b0ad2 0xdcc235841d082a 0x10764a986aa882b) (w 0x15241eb8a37048d 0x105c4bc86b488d7 0x15a61c9847f1262 0x3e44bc85a10d3d))) (q (q (w 0x25e22ddc47d0d6a 0x16cc355475d8b42 0x1d7434f83a3083e 0x15a422084170d6a) (w 0x16ea220c39306e6 0x298a20bc41f082e 0x11042ba83930722 0x110420b872c8883)) (q (w 0x1aac1b983930746 0x254c35444178ad2 0x1aac20f83a3082e 0x216c39844178ad2) (w 0x185415a86aa8883 0x107c1d183cb078e 0x103c04885588ad3 0x10e435386b50b42))))))) (q (q (q (q (q (q (w 0xdcc1dc872d0ca6 0x1a7a1dcc21d0546 0x28ac1dc843981f2 0xee620f83a308fa) (w 0x11f41dc80f70c29 0x1ad21dcc41f0746 0x15a405b82371266 0xe4c387845b1262)) (q (w 0xee4355847f0902 0x12b439c40b7882e 0xe8c28d841c8727 0x1aa400186a7083e) (w 0xe4a05bc415016e 0xc2a1cac3950722 0x22c449643b98a1e 0x105e4f98632882b))) (q (q (w 0xd4a20ec06b128d 0x8740844353869e 0x26e26e809a8213 0x632033c06700e9) (w 0x1d612982a30f0a 0x63222dc2530319 0x11fe1298633020a 0x27f228dc8d70d49)) (q (w 0x10bc49d86a90fd6 0x1d422d80ef0086 0x43c30a851b08fe 0x1d603a847f08b6) (w 0x155222dc9710d51 0x1e8223fc0d5124a 0x41423f851b8992 0x17c12980090c66)))) (q (q (q (w 0x94c28d447f80ea 0x11fa28dc07500be 0x32c06a445b88b6 0x122c05b84868aab) (w 0x15a438c86488ad3 0x1aac35386b50b46 0x1554354845b0006 0x116e02f82530a36)) (q (w 0x94c46b87a30d49 0x1e1423f807500be 0x116c08786150546 0x116e2b986b280eb) (w 0xad223fc3231139 0x110431942b5875a 0x146e22787748883 0x1d922aac0af1249))) (q (q (w 0x210c35583e71052 0xf742aa87490896 0x16ce3ee86148aab 0xab22aac5550d69) (w 0x168445f41bd837a 0x7b612e81ec8b77 0x192635280a90c75 0x14ec2c9857f0791)) (q (w 0xf961f285808793 0x15fe35e82730c79 0x200a2c0c56d12a9 0x18fa359c23304de) (w 0x1fe431d470f8ff2 0x9e01383808e73 0xe061ea84250821 0x104621a843b0ee1))))) (q (q (q (q (w 0xee62b582f10771 0xb5416984e3068d 0x1e8e17589b48f43 0x16340ed83690ee9) (w 0x259444c82af0556 0x15b40a3802a8f57 0x16223dcc4e5092a 0x14242a284d510d6)) (q (w 0x8744cc47d58a82 0x13c02b83a30c22 0x21c16f8943066a 0xc0c19086630c9e) (w 0x25446184c909ca 0x19dc38188370a32 0x440058015024a 0x193a02bc29d024e))) (q (q (w 0x194c41b84e50cf6 0x49405886770e06 0xce204ac29b0ed2 0x19ac00184c9106e) (w 0x15e14d809500ae 0x25626a84d10e05 0x221a093c10b1035 0x25a423b847b0846)) (q (w 0x19de1f1865e866b 0x9c415481bf0b11 0x10c0f9816e8fe3 0x17420f9c4c10742) (w 0x44c09b45d18b4a 0x130e27484c2826f 0x250a1cac4670729 0x119c1c947f989aa)))) (q (q (q (w 0x200609188008727 0x170a188c4cf0621 0x15ac52c44cf85be 0x81c0d082008b87) (w 0x806167846a8343 0x21a103c8930f55 0x236049808d03de 0x299a0f7c3c711b5)) (q (w 0xb3e00184c9147a 0x51c13f80630499 0x1d2a031c4950b02 0x211a126c6e70606) (w 0x259a013c50d004e 0x299213fc5a50226 0xbb420d446b89ea 0xf4c21283ea8837))) (q (q (w 0x3416a84fc8e97 0x1eae44480170026 0x1eac18c82b103e5 0xf1c00184c91282) (w 0x29aa0f9c28f049a 0x200e29b84bf03d6 0x200c28c880f0c95 0x15342b68027087e)) (q (w 0x7cc176850d0836 0xf1c00184c907a6 0x2852013c24d092a 0x1daa0f9c59f0afa) (w 0x1694089827f0826 0x7cc32588630d96 0xac42424811804e 0x206e21b83c7020e)))))) (q (q (q (q (q (w 0x1b2a013c0271022 0x262c2e8881b0cfa 0x5da2e8c0270006 0x117413f4177901e) (w 0x1fb425889d29023 0x17a444a44b1818a 0x13240a3825100e2 0x18c22f4c003004e)) (q (w 0x206e4b38807020e 0x189408385ab0c89 0x16ae269865912ce 0x17a425882cf0d5d) (w 0x20440bb85ab1036 0xcb41e9800308da 0x174422e859f004e 0xc0c16d84f282ef))) (q (q (w 0x112c20f83f707d2 0x1694089827f0ed6 0x107c2f342cf87a6 0xb6c17683e90ee2) (w 0xc0c37384f31316 0x5dc01383d307ee 0x192a258c00309a6 0x120c242859f020e)) (q (w 0x112c1e3841f0866 0x12161e984b107d6 0x112c2d5859f1315 0x121412686970006) (w 0xe0c01c44b1804e 0xbb41f480510862 0xfdc18184f305b6 0xcb41e9874b0962)))) (q (q (q (w 0x9c242872502ee 0xe416786c48073 0x21ca013c027090a 0xe60018027049a) (w 0xdf4181893d0905 0x167c2f08533138e 0xf9c12688ab0a32 0xf1c00184c907a6)) (q (w 0x1782013c039004e 0x1b7446d40398f36 0x1f1c0f584be82ef 0x22320f5c5710aba) (w 0xf0447c87ab09aa 0x14640f981c9076e 0x9360d3859f0992 0xbec00480251255))) (q (q (w 0x1d9c0a1853d0782 0x1a044e782150a1e 0x167c26481a5049a 0x25604a8662849b) (w 0x1664438885d0f8d 0x25428c84b712f2 0xedc1d042cf8b3e 0x14340c4899287ef)) (q (w 0x3520c4c5330a76 0x248425484810316 0x6241e0801305f6 0x164c2a6855707ee) (w 0x11c025804304ba 0x6dc3e38009007e 0x12b41f381f102e2 0x1aca021c59f0b32))))) (q (q (q (q (w 0x295a0c4c221086e 0x62e09481470eb6 0xbec2be859310ee 0x13241db83c10026) (w 0x167c16789cf0d02 0xc013824d0562 0x12a21fbc00907ce 0x15342ab82fb0316)) (q (w 0xfdc29983c90a1a 0x273c34084c90012 0x254158859f059e 0xf9c0018027049a) (w 0x14426888f88793 0x7dc10d808280a3 0x20e1db83a10a76 0x35a0fbc2210d65))) (q (q (w 0x295c1ae81f70312 0x1a0409481470292 0xc0138051139e 0x7b4412892081af) (w 0x12a416d82fb0326 0x164c2a6855701ae 0x1b6c04180510afa 0x15c02183c90652)) (q (w 0xf4c1fa8599095a 0x1a042cf80950992 0x93415882cf139e 0x10e001802707ce) (w 0x20e31d84d10c89 0x35e1e98003101e 0x36449085630055 0x132406b825d086e)))) (q (q (q (w 0xb3c28f8051139e 0x10c29081b70562 0x9c04a83e7049a 0x41c06f40d98006) (w 0x35c0c4812700fe 0x4a40a3814914ae 0x15c12e825b01b2 0x14840db89cf0d02)) (q (w 0x10c28f8051012a 0xf9c12682b1059e 0x1a02028c003004e 0x93416789cf0316) (w 0xc01382b107ce 0x14a4004892a80ff 0x21dc25282fb004a 0x213c2a6855700fe))) (q (q (w 0x167c04a84c900a2 0xac416789cf0d02 0x9c00183e7049a 0x127a021c0430a42) (w 0x14615880430b3e 0x1441bb818b094d 0x1a044e780430a1a 0xf9c12682b1059e)) (q (w 0x10e01380030992 0x146013800310b2 0x86416288850d69 0x1694089825300c6) (w 0xf9c3dc87c480c7 0x1b2c00184db0d3a 0x144264869d00c6 0xc26d80270086)))))))))) (q (q (q (q (w 0x295401380430dee 0x9e01380430006 0x10e37f84d30d1d 0x1462bc840d0b15) (w 0x1afa031c3a9084d 0x60203fc6bd004e 0x235c30f40959152 0x35e38386eb0c7e)) (q (w 0x235c31184eb06f1 0xf444ca40d9927e 0x1c4c0a383eb1506 0x183a093c65b127e) (w 0x36609380d90fba 0x1ef42d483d11355 0x36432485fd0dda 0x28405880ad0462))) (q (q (w 0x15cc054800301ae 0x3bc054800301ae 0x35e068810f0226 0x1e642d080571419) (w 0x35e06880d70992 0x36626f82f50951 0x49e2b984610091 0x5340a3833d1005)) (q (w 0x89424a8575097a 0x5262b684dd0616 0x5360ef81e70975 0x884122883f0469) (w 0x62e1ca848a8313 0x64e24383730915 0x1cea0f6c5bd1375 0x22ea0fbc4d302be)))) (q (w 0xc6c4e1424d8b42 0xf541eb87da8563 0x26f2167c3ef07d6 0x93c33043298196) (w 0x3241f1884286f3 0xf2614988b48743 0x173a1fbc4cb1179 0x206c4250862))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,2150150837085292667578302660231172),(3,1823994134176776196),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,15100207189),(21,73753035317191154599526564),(26,5574716196964148349401947209844673821326827269179486727618564),(28,9445804950009255952581),(29,51682885386247),(33,1035944473802907732),(36,1108007568553951367),(38,64987179143083960426365063),(40,6376087612),(43,140200686117036),(46,1044945627757289607),(49,436895898267099168),(51,62870636635070971340005509),(58,869293695471509556),(63,1013427578131185728),(65,1035937875927834652),(66,122607224619151),(69,468412297619251205),(70,62871743399174749788635270),(72,9445602259429124112425),(74,3837147973154230288420),(75,9408852910117267865652),(76,968391029953470516),(77,127008962699471),(78,463926292795433001),(91,121510062096436),(94,1819512527936544812),(97,59379332644893),(99,73752998423698609201070285),(105,6107603004),(107,5172509683284497697638533290491989),(108,73752998423703006441930885),(109,981890832444645522),(116,53332488618047),(117,9076843046387410395302),(125,292768064666312721),(128,436884902009708561),(132,9445602264933595324561),(136,123705862881296),(139,495453140528185385),(140,218259904036963),(141,9445881511201511907504),(142,77077212224100530763669666),(143,56631627399206),(146,1335399),(147,1148541614467727495),(155,1148541614467711169),(156,10773132750418941878276),(157,53332488618063),(158,702640713217327196),(164,71939794170730649237487797),(166,468430990793498671),(167,810742502202318980),(168,73752887558569537844977832),(169,1026919682362613892),(170,1026919682631049348),(173,17614380569785721819540063253036343300),(176,138003139313814),(179,1182078345683406479799258878105598260983160838),(180,6789194548878142374023),(183,95668787273862),(184,126455515504774),(187,77077581330138034060402850),(196,9445602261633180540950),(197,77380661308245835431665824),(198,101166278246535),(201,1153045214564819104),(207,127008023060627),(208,17614096561584327188257083269163991089),(209,1769972931565568044),(212,17047216301),(213,6308945990),(214,12886237286),(215,103915929854108),(216,8302030241949530955840),(217,1035917534291869828),(218,29140078370845),(219,102266259734690),(222,292768064733552672),(228,1153052362061512877),(230,1153061709118496958),(240,3355828239),(242,9445602263833614033056),(245,631425288912419899384035377314),(246,633895426113624041646550417544),(247,9408884439714115428528),(249,140203236532443),(250,74357498236005667501834374),(251,56629546786838),(256,262468981064588178354757353476),(259,227808171048175156737998290976),(261,32038895664264827462058000),(273,4027015221),(274,1099008066954502308),(278,1008898681883779112),(283,1035942826683719814),(288,4058752127208035762239),(293,807170154911494033511581073480),(294,9408884439712974512304),(299,4094124070),(300,83069744660916154822715892154901013264668188465217540),(306,4362559520),(308,6174498845),(310,292768064196575261),(318,106114214813768),(319,123709957939393),(320,869298643609600157),(327,15503794339),(333,1148524020670759074),(335,1351733),(336,139650796069038),(344,8560329699926614810769),(346,53332488560657),(348,127007083225174),(356,80273342496835),(357,262473514794756239832910438404),(358,9113736533434378551460),(359,3911124121526622298118),(360,262462633392378466706752110620),(361,887298196832829572),(362,896305396087570564),(363,950348591616016516),(364,124804368744580),(369,454917443333464069),(370,6778691661),(371,9445881507353758081184),(372,11953940561512800755716),(379,51683154124822),(380,6308945939),(381,954875284611965060),(382,1026932878649892996),(383,1026937276696404100),(384,1026937276964839556),(386,1148541614937571521),(387,7248552021),(389,1099008066954502340),(392,463926289976598566),(393,56629010014249),(394,12027736550504854511622),(402,9408879935014238273736),(403,631423777459952433327421112520),(404,968384433152589959),(405,70126184003803232857030790),(407,1076417492459233350),(410,2150175606767148711559750597574688),(411,1044958822098583748),(412,1884323),(414,954878033323925636),(415,56628070391816),(422,15053020595190753755202),(424,923326993851793540),(425,139653010940109),(426,1040455223410761924),(427,932334193106534532),(429,77077322904561673680732317),(430,986377388634980484),(431,47834259169287),(432,119860593524899),(434,5704917069),(435,1062977070777933987),(437,3837386691974577856580),(444,1148524019999588512),(448,51683154108442),(453,1573027),(455,5704744989),(457,9445881514500583710918),(458,1153061706769506511),(460,1076486768202145926),(463,140203236565127),(464,140202833797267),(476,1040457422299799725),(477,1013429776953188485),(484,4362412049),(487,1148544912062988454),(492,1013431426489106595),(493,55529364168745),(498,74357940935341589365407891),(502,55531042127945),(504,8412710707491904209032),(507,59380540940356),(509,1548341),(512,122060220711062),(515,1031448024156020871),(518,262472305979648617592566333456),(519,77380661164109754017267869),(520,8302030245798761267240),(522,468430992672440327),(523,6641530481409931255860),(524,76775866352537745550262422),(525,1099005318041018569),(526,950370033166598281),(528,53332421550148),(540,864790091011620897),(542,67),(544,98966516015156),(545,123160135106716),(548,756684461185761320),(555,756690503667785768),(557,9408839394919600980130),(559,1153045214095073440),(565,105565196861547),(575,1040449725516660871),(585,12147802196),(591,1153045214564942029),(592,3837377682025805750308),(595,1062977070777794724),(598,1153061708313116883),(602,990909030104334517),(608,1071984270166769830),(609,1153047412447191216),(610,60480052568105),(614,495452590638293065),(615,3837377681477190885412),(633,1031448023216472260),(638,140203236565190),(639,3959857188),(640,3557105669),(641,7248511027),(643,2495006284217980488453061087707180),(645,1639370194458083372),(649,130307430383788),(651,201218077605934),(653,2150175607069564678944540112306220),(654,53332488675393),(658,55531042054173),(661,9408947491206262562978),(662,9408884439714182652111),(664,109412279885958),(677,810739199237718068),(680,1022420481855627428),(682,118211795648564),(684,101709120962600),(685,9445881489758484709533),(690,6174711827),(692,9445746397713320378420),(695,963863238788849750),(703,954868684588482621),(704,1044961022799421613),(705,67625670033469),(716,1153061708313116862),(717,13825794191),(723,1751936540138848260),(724,436900846605959197),(726,6174711859),(727,1751958533056086060),(728,1842008532686258180),(729,54406974981851287501832224),(731,15089760920264280948740),(733,1148544913472233662),(734,9445746390018014355616),(735,3350821),(736,262474118076930293647676858374),(737,70126147137343280272277672),(738,14352044320389790793794),(739,14499618272979467206722),(740,1783483730447679532),(741,1819512527466643500),(742,1842030525603495980),(745,140203236565158),(746,9445804950009255690412),(748,3252549),(749,869298644079460514),(753,212949263467218831024366600196),(754,14942340130748496445506),(755,140202833838287),(757,60480052568102),(758,53331481927712),(759,17614137148688570892724093505833017390),(761,3318097),(762,6510256210),(763,80273342496875),(764,756685010740740136),(765,1026900988382969956),(766,900800198816596040),(772,954843394345042004),(773,864771401797632064),(774,139647775719556),(776,657604719426961424),(780,486445941139087401),(788,4362510372),(790,1031445275242807497),(795,6510092348),(796,963850593599782998),(804,109955995041820),(806,9408879931166014644374),(808,4362461201),(810,1148545463630962895),(811,1035908187637710950),(813,1008886589873487968),(814,125908377215139),(815,810728206269186100),(816,9408708773487171616928),(818,9408879921819226218658),(820,5192871331931180512407868379775136),(822,1148555359436914878),(824,57181383336013),(826,468429892288651341),(827,7933050310181522538548),(828,126459138875433),(829,6778429481),(830,17046929473),(831,1040455223410835663),(832,126457260343401),(837,5839003701),(845,9408947493955041632418),(849,3837377668281373466665),(860,127008694149255),(868,106115355779234),(870,125357748199465),(872,1031441426616492168),(874,125909182521477),(876,5839003698),(877,9445804950009323200717),(878,1148544911525945506),(879,8043748802220925706402),(880,491573),(881,117109263745064),(890,69218419633349396719222920),(897,10939580516),(903,963856087936049202),(908,1153045213960839328),(911,1026879545892315177),(912,797227850733527078),(915,106113677393948),(918,981897982156111924),(919,4362567712),(920,4362567709),(921,6510272597),(922,59379802611780),(923,1148541614803255489),(924,900805692213338162),(925,468430990793293846),(926,463922444504735766),(927,8254898198),(928,51682885394454),(929,4161183766),(930,5838979125),(931,9445881513400602067119),(932,1148539965200285846),(934,34088216305711),(935,55528894382085),(936,1153045214564942025),(937,59927746158624),(938,6174711868),(939,73753182891143743537709225),(940,35738289086512),(941,434212),(942,1148555359436914881),(943,9445881507354093740240),(944,9408852905719019782279),(945,1035953273654026336),(946,5637570588),(948,954869236693827668),(949,1153045214430568608),(950,105015239254048),(951,109956800512052),(952,981897982156013608),(953,17046339636),(954,262470492037476332793191841836),(955,9445602264933595545769),(956,7933005284632488460420),(957,495453140528414767),(958,123705863176220),(959,17282012711237326575327518455906025508),(960,70126110207819738898301060),(961,74356870952089780981727264),(962,810736450055700532),(963,954851638131720256),(964,963858837386477632),(965,8560158546095726952584),(966,468430992873914404),(967,67623992074276),(968,2150098844510337037310529657520132),(969,56631627382820),(970,46733808074805),(971,139650796069031),(974,50581561843748),(975,8560320698775009566884),(976,69822882403525879189782660),(977,1044952225297277064),(978,1040445326731427912),(979,67076719288349),(980,905324690909872273),(982,29140413874205),(983,101553347930352102320373776),(984,1153061707239112815),(985,12684009508),(986,57181517258799),(987,554002134774620196),(989,4161183782),(991,8412616123095850721344),(992,9445602264932790042685),(993,77380034150470326601253037),(995,1148555905367113890),(996,454914145604223049),(997,114905475416096),(998,15905800284),(999,50583239565348),(1000,9445795938959898312873),(1001,16845873244),(1002,55530907836461),(1003,6174548021),(1004,67075914219597),(1007,7121298999747529801761),(1008,495453140528119846),(1009,7248511061),(1010,490925348289396781),(1011,6174695484),(1012,50583239688252),(1013,122602056810528),(1014,5839003686),(1015,3557081110),(1016,67074571878445),(1017,47833453846550),(1018,6174507061),(1019,936841641964216462),(1020,454910296508121096),(1021,4362510374),(1022,53332622934045),(1023,68916151280405058473836608),(1024,70126220901799928511668391),(1025,609138439122582330599483769000),(1026,8486403092793753395252),(1027,5839167517),(1028,1153052362061488304),(1029,105014636109975),(1030,4058752127208035762198),(1031,5704925213),(1033,1040455223679312073),(1034,468429892288585764),(1035,495453140528439334),(1036,941361730507317316),(1038,9445746392767196111008),(1039,1153045214564835488),(1040,1153045213423599773),(1041,9445746396066401747101),(1043,9445602261634188107936),(1044,6510329885),(1045,1076417492459208774),(1046,126457259827241),(1047,9445881513402145570985),(1048,463918595878494230),(1049,9076843046387410083975),(1050,77380661366797577248817318),(1051,15571148963),(1052,1148541614467629206),(1053,1040457422433992870),(1054,3837359656632179826705),(1057,1148541614467727510),(1058,56628405936150),(1059,125907840344228),(1060,1040455222471213192),(1061,5192915886892151724599710162632858),(1062,1153061709118496863),(1064,900805692213436477),(1065,9445881521099733975103),(1066,9445881518899099295766),(1067,9445602261634590810272),(1072,139644487000149),(1073,532509),(1074,4362510365),(1075,454896551270432809),(1076,4058752127208774099017),(1078,486445941139406884),(1079,53332488708128),(1080,125357748715625),(1081,126459139391593),(1082,59929558425677),(1083,1112516666678870180),(1084,53332421550112),(1085,468430992672604201),(1086,468430992873930793),(1087,1148536116574019785),(1088,981897982156210240),(1089,1108007568553951255),(1090,12818505781),(1093,126455716831366),(1095,876604),(1096,53331616145440),(1097,876636),(1099,140202833797265),(1100,6174548027),(1101,9408965508355497582782),(1103,17614238548355979832402798062946484240),(1106,468430990793490473),(1107,3288719382),(1110,6174416941),(1111,959376134184910982),(1113,3837386693622905561120),(1115,3837386691975785865248),(1116,12818202662),(1120,1071983720276877513),(1121,1148544913740849353),(1122,1148538315932745878),(1123,262471398990104467996261335084),(1124,108312969494662),(1125,32947139744644019507281964),(1127,1040449725718405270),(1128,9076870067985174806567),(1129,9408879931166014644392),(1130,436899745617936407),(1131,53331213131793),(1132,9408947493956987895931),(1133,9408884439714115485872),(1134,123314344747337198137344066),(1135,1044941228771451043),(1136,269902968788186869195566759980),(1138,6174761020),(1139,14905446628855839596585),(1140,981902380337037398),(1141,53332018831392),(1142,6107603012),(1143,1026943871617933408),(1144,3837377671030823256069),(1146,56631627472937),(1150,1040449725382860936),(1151,53332622442525),(1152,53331481591825),(1153,1026919682362122292),(1154,9445881521099197178046),(1155,9076798001593969074199),(1156,554003234286264358),(1157,702640713217318928),(1158,8560226111637156855941),(1159,35737349496864),(1160,1044949476249747589),(1161,17614339982688731633137785590465757223),(1162,8523395679379461947524),(1163,85771571437601),(1165,3837359659931050475552),(1166,35737282281494),(1167,981897982155816976),(1169,53332153114653),(1170,968372886065676340),(1171,32946918275626545650696196),(1172,125354795368513),(1175,468430992672694351),(1177,140202431144134),(1178,722988418740655753939327975428),(1179,9408947490108965724358),(1180,67077457584181),(1181,53332488675360),(1183,55531511914569),(1188,9408852905719624155286),(1190,67076383842349),(1191,122060220457095),(1192,53332622934033),(1195,756691058860015656),(1196,29140413947945),(1197,1108003720128938134),(1199,3837377684775725768740),(1200,122060220211335),(1201,10537189460),(1202,50581897322528),(1203,1153045214564786336),(1204,53332622811168),(1205,6510256195),(1206,67076786634805),(1207,53332488675357),(1208,6510272541),(1209,434205),(1210,8412679160296561352741),(1211,9408884439714182586569),(1212,1153061709118496990),(1213,532533),(1214,70126147096801536703266948),(1215,8781695141207319584934),(1216,8781695141208057897161),(1217,1153045214564843713),(1218,1153061707440578750),(1219,1108007568822427783),(1220,35737685082148),(1222,262463237486290336104581316612),(1223,53330676531248),(1224,6510092336),(1227,73753182900152591254454440),(1230,138003609215111),(1232,1008926177124515936),(1233,114362699776169),(1234,262470492037476332790507159556),(1235,7563957791726800871560),(1236,6510256196),(1238,60755828229068605277044768),(1240,7933032307332180639879),(1241,609136020754357694537387278470),(1243,53332018872388),(1244,1108007568822427798),(1245,1044958822098567304),(1247,139653413634153),(1250,35738289086496),(1252,51682885287958),(1253,981901280825409620),(1254,495453140527923222),(1255,126459139653737),(1256,55528894382121),(1257,47834460635158),(1259,589329584920792348176835461254),(1260,124809201172684),(1261,1040457422299799716),(1262,53332018757692),(1263,51682885484566),(1264,586853704731351957705168593062),(1265,53332622835729),(1266,53332622778385),(1267,50581092057133),(1268,1026935627428962436),(1269,110513871986854),(1270,4362584093),(1272,1040457422434017446),(1273,53332622876701),(1274,1148544913942175945),(1275,1153027620231151785),(1276,589329584920792349826102902918),(1277,1153045214430625985),(1280,631423777755100336306609701014),(1281,9445746381771073061040),(1284,56631157776425),(1285,900812291363815511),(1287,53332622876737),(1289,3837251556495415607313),(1291,56630687735849),(1292,65894242622850078675615876),(1293,56630687899713),(1294,74357129229031411410845828),(1295,6510272577),(1296,139648446504993),(1297,7248502869),(1298,77380034168461628520759328),(1299,828750302433910919),(1300,55531847458889),(1302,4161232934),(1303,55531444805705),(1304,122602056810525),(1305,3837377684775725506565),(1306,936859236700815505),(1307,262463237744544753136515039236),(1308,7416419876731041906824),(1309,7248240693),(1313,55617081739906142700634246),(1314,2398355985748044619813),(1316,6308945958),(1317,9261373541367915528358),(1318,9003056068993060839629),(1319,67076719550524),(1320,1035953271506542656),(1321,1035937878343753792),(1325,119860794826885),(1326,609138438975003871660595593416),(1327,702640713217089569),(1328,1031442525657587809),(1332,1639370194458026028),(1333,74357719601440902301991080),(1335,1026938374059794518),(1336,8781690632659889864870),(1337,1108010317802823878),(1341,15905554492),(1342,8302003187363263594628),(1343,6678378953904592003165),(1344,963875880353570880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243a1f8c4e907e1 0xdfc28944278406 0x25c2b441d383a6 0x1ea204bc59f0e32) (w 0x112c507437f821e 0x146426686ae8863 0x23440c144818a2a 0x13641718133091e)) (q (w 0xb8e3f982448267 0x14c2242c4550ee9 0x2432247c401063a 0xc7436f865f077a) (w 0x10044dc83e3083a 0x1e7a258c6530806 0x12de2b1897d0046 0x180c1a6850b1445))) (q (q (w 0x13362b582248977 0x4ca26cc05511e1 0x15626c80550606 0x1aaa048c5a10121) (w 0x112c2308133941e 0xc0c197803889b3 0x77448485868073 0x22cc156850b03b2)) (q (w 0x9944b28775052a 0x12c20eec5e50c02 0x81c23e432f89de 0x137e2178273040f) (w 0x10b423a83690b0d 0x1a9c04886b4885b 0x1ccc35440918d0a 0x27d435245298d4e)))) (q (q (q (w 0x134c26d89030d5e 0x241c25c45318d0a 0x15241e88545048e 0x1abc29ec15f07d6) (w 0x15cc21486a511a6 0x14c4353868509b2 0x155e34f85290d6a 0x1a9c29ec4290a79)) (q (w 0x15dc3e6830a8af3 0x29ac0f8859d0a9e 0x152c16d84dd092a 0x1a9c3e483e90d5a) (w 0x152e35a86af0a32 0x90c2d5c2910b5d 0xb7c5348a370bfe 0x206440145cf85c2))) (q (q (w 0x146426e849509fa 0xa9448d87748ba3 0x15451b82430522 0x173c2e886ad05ca) (w 0x1f9c2c3894d0a0a 0x15242a083d507ae 0x15e435785190a96 0x15cc26c85310aae)) (q (w 0x14a435086b10d6a 0x1a1435384291132 0x24635580910d3e 0x2012152c4530d51) (w 0xa940d5830309fa 0x155435486b5065a 0xa40a742a58d5a 0x7da014c3b913b6))))) (q (q (q (q (w 0x12dc1f941f7818a 0x15ac1a08347016e 0x1abc0fb830305e2 0x1a9434284e90052) (w 0x155435486ad054a 0x1abc0ab83ce8053 0xff450489c90606 0x1aa405bc0c508a6)) (q (w 0x1f5451b41f78aaa 0x27241fc82f9052e 0x154062845313be 0x120404e86af0ae2) (w 0x1aa401481f70d4a 0x24435086b10aaa 0xa635a86850d56 0x26435480b70d69))) (q (q (w 0xa434284db0d4a 0x14da014c0910d56 0x287c34f40558a1a 0x2662d0855a8123) (w 0x1ad401486530122 0x276355842f0c66 0x194c04c896f0c65 0x27435586b50052)) (q (w 0x2de07f84de813b 0x246355809d0121 0x1aa42aa81330d4d 0x26420b409d8122) (w 0xa4329809d0d3e 0x155435586a70d6a 0x18ca04ec0910d52 0x262099c0f30132)))) (q (q (q (w 0x7de35a80290ca6 0x2e4210891d0bdd 0x13bc4d184b105b6 0x15cc01486a10d62) (w 0xe8c475844b0d6a 0x1a9c214847d070e 0x1a7c04886a90aaa 0x274355863303ee)) (q (w 0x10041cd872c854b 0x24435485731372 0xee604e844b0d6a 0xe6c04086770811) (w 0x27422586b50ae6 0x20604886a9124a 0x1dd402281d7010d 0x204396840b118a))) (q (q (w 0x19c049892500f2 0x1b4081821b0fee 0xa9435283ad0c2a 0x23ac23e83a3070e) (w 0x1a7c214889912ca 0x1a84358863303ee 0x27435a80290d56 0x24435485550d4e)) (q (w 0x19e431869e808b 0x194c1dc807b08b6 0x11404e844b0d6a 0x24c3fb80910d52) (w 0x1ee014806d0436 0x14423e838709bd 0x1a842ac808184e6 0x10ac04e802902e6)))))) (q (q (q (q (q (w 0x1aa42aa86a7008a 0x19a043c6ab0122 0x19e022807b021e 0x10ac04e86a10101) (w 0x1aa42aa86a7008a 0xa203dc6ab0122 0x2443548573065e 0x20604e844b0d6a)) (q (w 0x7de10c84e50499 0x11421580670b65 0x24435485550d4e 0x1f2c04086a50d56) (w 0x155435380450856 0x11635580910d52 0x249403481411485 0x86422d81a5008a))) (q (q (w 0x21c03d869f00ea 0x1aa435a80290ca6 0x11604e844b0122 0xa435586530265) (w 0x11421c80450d6a 0x11604b80298d56 0x9c35484610ad1 0xa42cf80450d4e)) (q (w 0x1140838440808b 0x19e34f86b50052 0x5c203aca731301 0xfe0c88199007e) (w 0x1ee10a84eb0286 0xa8c3c280450d69 0xa6014846d00ce 0x11638389f30c7d)))) (q (q (q (w 0x28e406b40678896 0x1c4414d813f01a2 0x10bc10c824f0cd6 0x41431f82a30f12) (w 0x27dc0f280b10df2 0x1c44033811c8103 0x44c15980b10df2 0x19e040866b050a)) (q (w 0xa0c10c86690ba9 0x149405886f8810f 0x1bac04384eb0e12 0xb1441381f913d6) (w 0xa142ed863f00ce 0x864127866b0102 0x19c2d0871080cf 0x2060ac809480cf))) (q (q (w 0xa2043c463103d 0x1c84261409186f2 0x13745354095908e 0x25e2b88519092a) (w 0x10d404ec45d0609 0x4ce2ed802881af 0x5061e384e302ed 0x5de22e846311d1)) (q (w 0x79624a84dd0b01 0x1d20fcc15f1399 0x11fa03ac5750636 0x8a44c642838196) (w 0xa1653483ee8453 0x1fd20b8c1f102e1 0x126449342a58852 0x1d6c3f183ef003e))))) (q (q (q (q (w 0x15cc23289b88567 0x15c3e3825e865f 0x1c437a425f836e 0xee61be85128737) (w 0xfce271831b1221 0x102e24584130919 0x104e38880270e09 0x105e31f80270c79)) (q (w 0x10e647480271395 0x1bfa1b0c40b06c1 0x18f2205c70b004e 0x5a220c429085e) (w 0x150c49c43e587ca 0xf0e1e1848c8903 0x1302258c4810469 0xf1c0f644b7873a))) (q (q (w 0x14642ae890483db 0x137e02884de89b3 0xbda0e8c1d10a25 0x10bc2c642f7889a) (w 0x9141148248889b 0x6c42434229887a 0x1e420d8c6350efa 0x24e2294c43d04ee)) (q (w 0xb7c34745318f6e 0xeec488454b8d1a 0x15560068a188777 0x18fa22bc4570d0d) (w 0xf0a2abc6bf04e6 0xc0c41a43c38216 0x155600985548ab7 0xf92131c2630b81)))) (q (q (q (w 0xa4c4e2422f845e 0x9dc3f2858887cb 0x122c08384468ad3 0x120e1ac834f0906) (w 0x16aa2bcc3d3136d 0x10fc1e14581851a 0xbce179832a8787 0x1b8a195c42f1461)) (q (w 0xcac1ee85730092 0x25c4348432b8d3a 0x1524407432b8656 0xa6434b81630486) (w 0x1a340dc85cd11a6 0x11541d6845b069a 0x23ac309844b089e 0x3bc08785a908fa))) (q (q (w 0x25cc014826906f2 0x10ac32786990d12 0x1d0a2d5c9230d22 0x16ac34745b39106) (w 0xa2195c69d0656 0x16ae31880a98152 0x16aa15ac4290569 0x15f42cb828b0b66)) (q (w 0x16ae2b985a107c2 0xa8c207875b0ab1 0x1f40ea81290b42 0x116c10b8511050e) (w 0x12b443f407d8c9e 0x13c20eac5a10a3e 0xc843e185390a1e 0x147c0ea83930722))))))) (q (q (q (q (q (q (w 0x16842d5807d0ee2 0x193c22d82170c62 0x14e42bb87cc80fb 0xe9416741d58b26) (w 0x1e4049806f0d1a 0x3dc1d18613043a 0x1a64214847708ea 0x1a3a10bc0c1020a)) (q (w 0x85e3b882170156 0x1e404983a50891 0x184c1c085e5043a 0x3dc07183a30b96) (w 0x10a423b847513ce 0xa5c14c80ab0d1e 0xa411082170e86 0x1a64344810506f2))) (q (q (w 0x11943b883630c9e 0x18c403e844b08ce 0x3a4073874280f3 0xcac03c407d88fa) (w 0x282c0b340798d3a 0x24e34c86890d1a 0xa418785690ee9 0x4141e783790d2e)) (q (w 0xa5c14c842d0126 0x9142a0830302ae 0xfe417b83fd1392 0x114c06287410076) (w 0x1a4432786990d12 0x1a74195863100f2 0x123423184108077 0x117424340798916)))) (q (q (q (w 0x1e41db84110ee2 0x168c08980798e32 0x24e34e803b0d26 0x7cc4c382371265) (w 0x4dc22f83c10ee2 0x1a4423085730226 0x168c049868f004e 0x24e34e803b0d26)) (q (w 0x1a44073c0270d1d 0x168c089813700f2 0x1a4c04983c70d3a 0x138c4bf403b8076) (w 0x59e18b89b08127 0x170a10bc8130775 0x138c0f7423785e2 0x1a1c22b873083df))) (q (q (w 0x2c401442878c62 0x2ce05980288163 0xc9a18bc0270d21 0x31a193c35908ca) (w 0x93c01440c78ad6 0x24e40dd878e849f 0x6ee1358753055e 0x9ae09b85a30729)) (q (w 0xa2195c0cb119d 0x8f4014413f827e 0x2860508028847b 0xa2056c0ad0051) (w 0x94401443598ada 0x5160a2802884a3 0xa2144c2310511 0x51c014422b8456))))) (q (q (q (q (w 0x52e0a58028828f 0x54a0a7c231029d 0x8c40aa41538462 0x8ee11d802882ab) (w 0xa21bcc8570051 0x8c40d743938aa2 0x5460a88028835f 0xa2052c0a50051)) (q (w 0x198401440b5816a 0xeee2498028872b 0xa2208c8af0051 0x1bd4014411d823a) (w 0x124e11889968893 0xa2278c23113c1 0x12d4014451f94fe 0x11ae118846a896b))) (q (q (w 0xa20a4c1490051 0xe6c014406780ce 0xa60f280288737 0x1eb20f2c231046d) (w 0x4bc29442318252 0x1eec370875b0176 0xfc41a442378e86 0x44c1e385a50ed6)) (q (w 0x14a604b870a87e3 0x104a06cc49501b1 0x19c110870f06b6 0xb021adc66b04a6) (w 0x12ac0a58057049e 0x52e2d18359092a 0x1c2416f81410dd5 0x1be433582db0296)))) (q (q (q (w 0xfbc28284130226 0x57c38582610df2 0x1a4411b835b0d22 0x90a0a5c70d06b6) (w 0x1f8c37c814b0b5a 0x8dc054414b8df2 0x52c21984170e1a 0x52e1ad86910df2)) (q (w 0x1be4054838f082d 0x105a2a8c14b0957 0x1b842a845598152 0x1b84255414b8296) (w 0x8042c1896c8957 0x19ec3ad8119025e 0x93c0af82770b92 0x1a4437c870d03be))) (q (q (w 0x984160825506b6 0x44c0a5828b0956 0x93a08cc4130b46 0xb0408c82470442) (w 0x168c08984ab04c2 0x4660a5828b0826 0x104c089866b0121 0xa5c14c85ca8957)) (q (w 0x2ec08c4007800e 0x154428080068aa3 0x8fc25589590182 0xd6c348814b0232) (w 0x1d1a08cc6d30e1a 0x16720a5c2810576 0x148c2738a711016 0x158c2af840112ee)))))) (q (q (q (q (q (w 0x8fe18d857507fe 0x1002140c3dd10fd 0x1fd215dc31d0196 0x8643e8435b84f2) (w 0x20ac25644ab8b4a 0x118441c88430606 0xc743c045238b3e 0x13bc0cc81450c12)) (q (w 0x93c03880a10432 0x14e428880568aa3 0x119c29585950026 0xe8c2b985a1118a) (w 0x131423c85150e0a 0x3bc3c3844b0882 0x2a420081610f02 0x32c030831d0652))) (q (q (w 0x93c15186670012 0xeec2a8868f0dfa 0x11e6087809082c3 0x52c433850d0df9) (w 0x52e207822104c2 0x187410e84790212 0x110423d89e50746 0x168433386e908ee)) (q (w 0x1bf433d81608a57 0x1bfc021815f012a 0x5cc333852b0cca 0xf140a540438b42) (w 0x18f410e84790212 0x10c07b80f30c3a 0x1bec4e585a10cce 0x112c230846508ce)))) (q (q (q (w 0x1c14333845b0ed2 0x15f423285928087 0x11840c540958ae6 0x1f8c43a82b281ef) (w 0x3f607e89008213 0xf5c1218415000d 0x1ec408b414b8a92 0x9120b0c8a50516)) (q (w 0x91a070c0e101c6 0xc12071c15d0182 0x4de230813706e6 0x62e16f84a1099d) (w 0xbb428684e90945 0xbb61b7850a8567 0xc16137858b1272 0x4143c488d70c7d))) (q (q (w 0x113c2f2436f8d7e 0x128623e84770752 0x1c3a285c4290fad 0x14a4537452b8442) (w 0x1a42294c69109a6 0x8de145870d046e 0x8dc109856f031d 0x27c09487bb02ae)) (q (w 0x15c145852b0eb6 0x1eea11bc66b072a 0xb020f1c1e303ce 0x1c4411b85a107f6) (w 0x79e388866b072a 0x1cbc15180a90aad 0x2a4078863e846f 0x43c0f34237846e))))) (q (q (q (q (w 0x1afa160c2370d7e 0x23821cac23703ce 0x15042c5858704f6 0x21e422a83ab07d6) (w 0x18fc215804508fa 0x187c1ca80ef020a 0x1afc08c87070582 0x1c3405886f9046e)) (q (w 0xbb2022c4970da6 0x66c27f8a3b0262 0x256402980068337 0x7ec10e833f0c3e) (w 0x2ec37082610586 0x57c18987ef01c6 0x8842d086d30e1a 0x25d4282849280a7))) (q (q (w 0x15dc13082330b12 0x146448282c30a9e 0x19ac029870b0dba 0x14e34882210b42) (w 0x1c2c04b89d10e11 0x14c145829d0626 0x79c11082530d22 0x1d6a029c66b0122)) (q (w 0x25e14e809712ea 0x25c48285770f4d 0x29aa04bc5190b42 0x7440e781a50726) (w 0x199427185350baa 0x93c022836f0dd6 0x1b742b88519012e 0x18fc3c485a10cd6)))) (q (q (q (w 0x14c087861f020a 0x141451240978d7e 0xafc14582430a06 0x15340a841d1849e) (w 0x19ac0e886c90d36 0x54612780450b42 0x162c2c681d70a0d 0x14540a882610266)) (q (w 0xc44134881711ea 0x93c0228709085e 0x57c369866b0e1a 0x4bc00341338d22) (w 0x38c05d875b0256 0x4cc11083130fde 0x1c3404b870b02be 0x18fc3c480ef0da6))) (q (q (w 0x1a4435f8053020a 0x20242be88e8812f 0x84429087a5120a 0x136c38584fd053a) (w 0x13242698a6f0a52 0x1afc2d08691012e 0x4ae13c844c812f 0x168441781338a0a)) (q (w 0x1a0a8c0670432 0x1eec3f781d18176 0x13c424e8157026a 0x1baa0ebc5350a0a) (w 0x75c277821186de 0x132c248874f082a 0x1684369870d0e12 0x864129810f0c3e)))))))) (q (q (q (q (q (q (q (w 0x54438580670442 0x1afc3c481050c7e 0x13ac099853483af 0x18fc3c485a103ae) (w 0x1afc0338219020a 0x4a43d989f68267 0x13ac03d803f00ae 0x19c10c82530b42)) (q (w 0x14c082863f02a2 0x55c4f58210807f 0x148401f87090bd6 0x54438581330a2a) (w 0x43c31f861f012e 0x1afc0298789020a 0x11dc22884de807f 0x1a4434984570c62))) (q (q (w 0x197420e86d080a7 0xdcc22240678146 0xdcc1da855480f7 0x25e05183df00ce) (w 0x25e04b84e903c9 0xd1c1ba83910aa9 0xbc42b584ed0eae 0x197420e83df0ac6)) (q (w 0x2c404b80670146 0x25e077893a80cf 0xd2c1a0806105a9 0x54648b847c8267) (w 0x2ac0a8835b0c81 0xf1c31683a3083e 0x2bc27481330796 0x19c058865d0146)))) (q (q (q (w 0x15c3bb406785e2 0x29ec25341518b42 0x79614d859483af 0x18c407f868900a5) (w 0x1a1a029c6930d0e 0xec14342118076 0x1a742cf80788467 0x261203cc233020e)) (q (w 0x18dc34942378b3e 0xec343826f00f2 0x283c34340798162 0x9ee03c868f0076) (w 0x1dc2143c461093d 0x1d442b983270bce 0xa1e1438461095e 0xa6e3ba88c711c9))) (q (q (w 0x1a74143c59f050d 0x1a4c18b827b0d26 0x9ee03c868f04f6 0x7cc2cf86db0ee1) (w 0x1a4404d84dd0a32 0xb0603c868f004e 0x1a4c03c8a0f0d1d 0x1a7401d82c10d0e)) (q (w 0xffa13dc27b0d2e 0xc6c2ba844b07c2 0xbc628c869c85db 0xd062c388d90d39) (w 0x142c1a085050291 0xbc425f8a6b03e2 0x125413d844b0d0e 0x1e434784290aea))))) (q (q (q (q (w 0xb0434e42f18076 0xb0626e82f10d26 0x1b7a0dec1bd0555 0x8c1a3834b149a) (w 0xf842b185530952 0xbc632784e905ea 0xf8c17882bb05ad 0xaee13d844b0c9e)) (q (w 0x1243a480c912ad 0x1a7413d844b0ae6 0x9b405642f18576 0xa4c178863101e2) (w 0xec34380c90bf2 0xaec3a485730092 0x9b613d844b0d3a 0x113c0eec0f903b9))) (q (q (w 0x1a1c21486890d32 0xaee03c868f0076 0xaec21482dd07dd 0xb0434b827b09a2) (w 0x1e4347826d0d1a 0x1a4a136c27b08aa 0x1a5c34e826d050e 0x9c116426d8582)) (q (w 0x1a3c136869104f6 0x1e4073422d80f2 0x1a742cf80f681cf 0x1dc408380e70d22) (w 0x8b4119843f086e 0x1eec01b874281cf 0xec3eb8686806f 0x110c054822d083e)))) (q (q (q (w 0x39e03c80e7045a 0x3de227845503b9 0x1a72116c59f0d39 0x8ce05385f90742) (w 0x8cc06587610d39 0x27641de88008467 0xf3c46184670ac6 0x138c18d88d31266)) (q (w 0x283a13dc69d04db 0x1a64214867101ee 0x21cc34b86950d12 0x8cc34980e704f6) (w 0xec34380790d1e 0xa1e214847c8467 0x177c30285170495 0x194443c85c70497))) (q (q (w 0x124423e8675074e 0x1a74136869710e6 0x1e434786890d32 0xcb41fa80e70d2a) (w 0x19d4497889e8577 0x1a2434c887308fa 0x1a5c24880790d1e 0xaec13d80e70d2a)) (q (w 0xec343832d01f2 0x1a542a589a884f7 0x1e4347823301ce 0x1e4172868e8577) (w 0x21c2160c0e70d2a 0x20843b842f181ce 0x9bc3ca434188be 0x161407a872e86b7)))))) (q (q (q (q (q (w 0x6c19d83ef0762 0x171c2df85f1126a 0xdac1ad88ed069a 0x1a6424883f70f1a) (w 0x152c346868f0d12 0xaec073869500f2 0x3d6160823305e2 0x400d83150ff1)) (q (w 0x171c2df85df126a 0x15144af83d5069a 0xcec1c287f88003 0xc40198246862b) (w 0x6c09c85b90b4e 0x126c0e18001062a 0x15242a283d712be 0xfd434786890d32))) (q (q (w 0x1a5403c854b0d1a 0xbc407a82c101ce 0x1a3434783ed0466 0x8cc073869500f2) (w 0x152c1ad868e8003 0x8cc073869500f2 0x208c1a040018002 0xaec349810d0b4a)) (q (w 0xc5c000c0010d0e 0x1a1a00dc0790d1e 0x1a4c214803b0a3a 0x1a3c00086910036) (w 0x9c029400180f2 0x1a3c21983f50546 0x844000863100f2 0x115c42a858a8037)))) (q (q (q (w 0x6c34885730002 0x107c24885230172 0x234c3a8869710e6 0x1a5401d869d08c2) (w 0xce00d869101ce 0x115c029c4330fd1 0x152c00086310076 0x1e434780e70d2a)) (q (w 0x108405b40338066 0x1a342a5847d074a 0x10ac07386950d12 0x18c407f80790d1e) (w 0x9ec348403b8002 0x1e4347842b0036 0x1a4c01d80010c62 0xce11682110066))) (q (q (w 0x1a4c215827b0075 0x1e434782110066 0x6c34880010c62 0x1d1200dc2530003) (w 0x62c3514033852e 0x1d627180748077 0x128203cc2610725 0x224428d40b79122)) (q (w 0x94c3c540e7866a 0x43601f871081eb 0x66400041398546 0x15c2dd81b28317) (w 0x16941bc84610122 0x183412781130142 0x24438d41998142 0x664050865a8367))))) (q (q (q (q (w 0x203a0ccc0ad0272 0x15cc393840507a2 0x84637d80cb0e36 0x97c1068a130001) (w 0x8f409481fb038e 0x71e127854f0ac2 0x71c425822b0d91 0x1c54268824f057e)) (q (w 0x1c9c130838e838f 0x8ce26888a4845b 0x8cc000813f031d 0x71c1458057056e) (w 0x1bb438a85a1045a 0xc7419180410096 0xcbc06d82110606 0x44007824f0e36))) (q (q (w 0x1bec09c81990196 0x3e08786210162 0x8f206dc0110365 0x61c2a985670252) (w 0x13c02f800108fe 0x86400041b38196 0x8460a38000838f 0x3e0cc800f01b5)) (q (w 0x984325838f0e09 0xcfc0d9872881b7 0x6ce02f8001009e 0x6cc366883b1059) (w 0x6342d282c703f6 0x118406d80010082 0x354054805f12c2 0x93c08983290196)))) (q (q (q (w 0x4e40588199001e 0x11d4044862a801f 0x16c054844108ee 0x19431540418162) (w 0x11dc23a80890c1a 0x194214870480cb 0x10605080410162 0x112c4b080ad0c19)) (q (w 0x192a020c0a10082 0x19637b862b11ae 0x1e0c23e83dd0881 0x1ed428c86248113) (w 0x9a422585cb03aa 0x168405b88ad08ee 0xeb4313890b0c1e 0x15cc0fd80890746))) (q (q (w 0x11dc1d388dc8113 0x173421780fd08fa 0x8140ff842f04d2 0x224379861b0c76) (w 0x3bc082810f019a 0x198c0484089887a 0x163c2a98748819b 0x98415e82c7047a)) (q (w 0x4a410f85430b16 0x229c0c182430172 0x13c12781d903b6 0x18bc04840db83f6) (w 0x9a446b820a81fb 0x22b444982a301fa 0x22604480cd01b6 0x2a404480b10881))))))) (q (q (q (q (q (q (w 0xce2020c0010082 0x226068809104da 0x28430640cd8082 0x1ac03080cd01a3) (w 0x10600781390082 0x224306819f0e51 0x19ca044c06b00c2 0x18242e980911452)) (q (w 0x17f432b860d021e 0x8405080730162 0x61419f81570112 0x2582010c001009e) (w 0x110448b84770896 0x2a401080b100b6 0x8600781390082 0x143401280b105f5))) (q (q (w 0xd6424a82250952 0x9626486cd105a 0x67c18d82d903e9 0x28432b40418aea) (w 0x1ac020c0610082 0x426984c9004a 0x134c2648040804b 0x10601280230002)) (q (w 0x15d441980a10bf9 0x104366882d092a 0x132426d80250046 0x8600081390042) (w 0x26b2011c7eb0801 0xb54169844101e6 0xce405680b10032 0x32400780210152)))) (q (q (q (w 0x1e82012c1390196 0x9405680418572 0x4e401080c90196 0x9618d80228043) (w 0x9419c87790045 0x2b405880a10882 0x2a4010837f122e 0x860078139049e)) (q (w 0x1d92011c0f30c91 0x2a405884411462 0xe944704025801e 0xf54011804f927e) (w 0x13d41b481c507d6 0x11d423b843d0fc6 0x13a011c7550896 0x92027c47506d2))) (q (q (w 0x2c422080210046 0x1bc2011c00f0152 0x1024181832310f6 0xb3a012c6f70ae6) (w 0x32c012804f08aa 0xf4427a843d005e 0x7141f583d50a8a 0x238422a804e804b)) (q (w 0x9400c85fd0a4a 0xdb427a8139087a 0x162c0e283d507de 0x3c3f183eb0a82) (w 0x20b41ac830a804b 0xfbc16d80250d9a 0x28405687e30a0a 0x3c05480b10882))))) (q (q (q (q (w 0x199c0488772804b 0x235c30e810f009f 0x9405887650dd2 0x84000800f0046) (w 0x8e225813c8043 0x11240a287790f01 0x1c4277827d01ea 0x8a012c32d0142)) (q (w 0x11e404c845b0882 0x8e0588121027e 0x112c08e894f02e1 0x48c04880ef08ee) (w 0x2a40c784e50882 0x864127802301ea 0x3c01080b10272 0x182415a86108047))) (q (q (w 0x17c03680a10bfa 0x3c05880250046 0x8e05681390042 0x1104382893f0e45) (w 0x3d4275805b8dee 0x2c40118139004a 0x16a030c00f0042 0x2c40128061028e)) (q (w 0x3c01080230272 0x17c068400f8152 0x8c010800f00d2 0x860878a26801f) (w 0xa011c20d02d1 0x962fd860909ae 0x24202dc13f02a1 0x11040078121012e)))) (q (q (q (w 0xc02d88ee80c3 0x3c12780610df6 0x18622986fa80b7 0x3c0138113009d) (w 0x1ce1478338809f 0x104a044c0b10ccd 0x49405883f50122 0xa048c113001e)) (q (w 0x4007809789a6 0x3364b886fa8133 0x2c400780990eca 0x11043fe40998122) (w 0x3c3b286fb00c2 0x34604880b10152 0x344001805b137d 0x3c27780f50476))) (q (q (w 0x24425780b10152 0x49404c839b00e2 0x17c0a380f480b7 0xc26489cf0d02) (w 0x284056800f0bfa 0x1344068805b095e 0x16e00780d10006 0x2a4399880f0c81)) (q (w 0x246007802707a6 0x13a02fc05f0001 0x11e4382404f8162 0x13c37d88d70c3a) (w 0x2c404487650ede 0x1ae4066404f8122 0x1d941dd86ff009e 0x16c058800f0122)))))) (q (q (q (q (q (w 0x10fc1e089fa809f 0x6940aa802280b7 0x27943074023809e 0x13c37082790c76) (w 0x2464b987268113 0x24204cc1950001 0x2ac3a4804f00ca 0x24606580d50042)) (q (w 0x32c01080ab0111 0x13a044c0910896 0x32c06a872712e6 0x1d3c0e840898112) (w 0x55c13a87bb0fde 0x8c042804d0dc2 0x840178221087a 0x28c3bc840100ce))) (q (q (w 0x8602780cb0022 0x1c8c01089d10001 0x13c03382210e56 0x28c3bc895b0ae6) (w 0x2ac32580cb0022 0x28c3bc895b0ae6 0x8604480cb0022 0x8e1fa819f0081)) (q (w 0xc9436e83910a75 0x13742d084fd0a32 0x137440489a08083 0x15743ae404d8136) (w 0x2684042c4670a5a 0x20bc0fb84e506ea 0x168404a866f0dba 0x19ec00740898a32)))) (q (q (q (w 0x13438983f50002 0x168404a80890dba 0x13a007c66f0a32 0x3c383828b0e8a) (w 0x20d40ab8a48809b 0x1342dd844b072e 0x3c38385a10a32 0x16542be85bb08d2)) (q (w 0x168428c8571009a 0x1db4404404d801e 0x4c429840898b2a 0x187c013861c8123) (w 0x34607c865a819b 0x27621a809d0351 0xce206dc3cb1469 0xfd407ac2d30572))) (q (q (w 0xcf429384cc81fb 0x15d441d84bf0b7a 0xe2c19c85a50226 0xb4c09188c905b2) (w 0x47626e8338821f 0x27ea087c2d3021e 0x1d7a09ec43b0b4a 0x4f41c541478b3e)) (q (w 0x27a417f82fd05a6 0xb4a07ec0fd021e 0xdc434187370716 0xce2087c2d306ee) (w 0xb641b3852713f2 0xf1c17e82d30246 0xf1c17e811d021e 0xb4a09ec10f05a6))))) (q (q (q (q (w 0x12dc1ec4151823a 0x44c246848b0b7a 0xb4c09181510672 0x13a09ec13d0b4a) (w 0x144c25580010cf6 0x69c09e85fb05fa 0xb4c1c5810f05a6 0x43c0138608821f)) (q (w 0xbfa07ec0fd0c72 0xb6c2bc40f581ea 0x3d430480fd0cb6 0x139412988de81eb) (w 0x258a07ec3390716 0x9e4087c01907ce 0x3f400084d70d46 0x3d405882db0bf6))) (q (q (w 0x3f400040f585a6 0x4f6092870281fb 0x3d616980f5092e 0x5da0a8c4ef0001) (w 0x13ec235416988c2 0x31e1a780c682ef 0x8fa0c1c573064d 0x13d4465418f88ce)) (q (w 0x66627a88e0832b 0x10320d3c26f0961 0x135418a41a98852 0x1609780048367) (w 0x1a0dfc1bf11c1 0x84c0004007887a 0x7d610a800083a3 0x209fc13f0001)))) (q (q (q (w 0x138400041f789d6 0x816272800083ff 0x2106c4e70001 0x83c00042138436) (w 0x1b60368000841f 0x2038c0710001 0x514000406980d2 0x5ae0b58000828b)) (q (w 0x20b6c16d0001 0x94400041438286 0x6460c88000842b 0x5ba000c1970001) (w 0x5cc0a7416f82e6 0x54e0b98152829f 0x13c50e84310c15 0x18320b9c60d0ae6))) (q (q (w 0xfd41a88a1d02d2 0x26843f78172832f 0x15cc20281970172 0xd4416b82d50c1a) (w 0x195c0af835706ba 0x3b414c833482e7 0x2564076c0e5052e 0x57c11083130fde)) (q (w 0x5ce0b986088433 0x21ba10dc1f709ba 0x17dc10c421f8846 0x15cc30642258592) (w 0x89432d8197832e 0x137432b84e90bfa 0x86e10d80b103ee 0x8961ac82110951))))))))) (q (q (q (q (q (q (q (q (w 0x21e427e81dd0cad 0x11f430683a9074a 0x3e428f80b10c12 0x77616a82c90bee) (w 0xfd42b9816907fd 0x77432d860d045b 0x7761a882d705aa 0x7760ee804f0c15)) (q (w 0x5ca0a7c1cf029d 0x128a0b9c4af0ad6 0x5cc0a7c4a9029e 0xb6407a821b03ba) (w 0x195c27e860c82e7 0x5ce16a8173039f 0x182a0eec1c70001 0x55c14980010036))) (q (q (w 0x101405c87ef0e86 0x2794308821300da 0x8942b98a1d0896 0x8b44d082d901ea) (w 0xd7416b821b02e6 0x195c268835106ae 0x8b630682d509fa 0x1f2a119c4db02e5)) (q (w 0x268406881330a3e 0x3d40b985fd066e 0xd5c1ae835105aa 0x346027860b0436) (w 0x17f432b88c30c19 0xb6406884db09a6 0x1844225895081a3 0x268406d8a1d0852)))) (q (q (q (w 0xd4416a80f5066e 0x153410d835706ba 0x17f206dc56b0c12 0x3440a780db0466) (w 0x34610d80f505b2 0x17f406dc071068d 0x3d410d80d1045a 0x54406d40d185aa)) (q (w 0xb5407a85fd0267 0x1aec03386bc8437 0x15ac254422d8d86 0x8140c8423383ee) (w 0x4940d683390036 0x182a092c1210246 0x5c423e82610fbe 0x4a421482a50c52))) (q (q (w 0x62c00083a30cb6 0x894038834509e6 0x132c26885fb0bfa 0xb5416c80f50992) (w 0x49630484af024a 0x24da0b8c4811311 0x54c09941ad8ae2 0x86a11dc0670162)) (q (w 0x71c092415382a6 0x134c285860b0036 0x54c06886390006 0xb5411d8609065a) (w 0x25c31c415381ea 0xffa04bc0d10422 0xc31c85730862 0x25c2fd84cb047f))))) (q (q (q (q (w 0x18240a9804f0c16 0x195c16b80f50476 0x25e16c82d5035a 0x54e16a82d7047d) (w 0x132c26982250bf5 0x13c30581530992 0xb540d6865701ea 0x149c0f2415385b2)) (q (w 0x182c2a7850f0a5e 0x12a42538877068a 0x134c2fd80710a16 0x195c07a84c90996) (w 0x25c16c82d5035a 0x19ec2fd409782a6 0x18e4068821b035b 0xcb40a980970006))) (q (q (w 0x2c433d8132812f 0x25c30480670bf6 0x103a04bc2d501ea 0x54e0e381338036) (w 0x182c00c81e58b42 0x1dea11dc26f04f2 0x8ec370423f83c6 0xa2211dc0b10cf6)) (q (w 0xb1c162824784b6 0x93e05581130b4a 0x93c32d812b021d 0x5c4305801b038e) (w 0x128c09481430a0a 0x3d42b581f70466 0x8ec306410f85b2 0x43e07e810f0bf6)))) (q (q (q (w 0x4740a7412b8cf6 0x4ac2fd856b02e6 0x18e408782d901ea 0x19c4e885fa823b) (w 0x884087811d0bfa 0x17ec03385fc823b 0x474095c4d709b6 0x4bc0ad411d821e)) (q (w 0x9e411c8235036a 0x195c18480ab0032 0x15ac2fe814f09ba 0x3d42fb82c900ce) (w 0x474087812b05b2 0x1832087c10f035a 0x7c40b7411d812e 0x43e08780b08257))) (q (q (w 0x86a097c1f70449 0xe2c0878609127e 0xb6409785fb009e 0x2a400c414f81ea) (w 0x43c304814f0866 0xf2453e891e8033 0xe2c1ab835d06a2 0x9431c804f0c16)) (q (w 0x53e00c810f092e 0x28a408ec11d0bf9 0x43c304814f0cb6 0x73a0a7c04f0716) (w 0x34431c800309a6 0xb5400c814f0bf6 0x43c304804f0716 0x183438180968033)))))) (q (q (q (q (q (w 0x25e26984db0bfa 0xc31c813d01a1 0x17ec0878609012e 0x14342938360812f) (w 0x44c2d284a713ae 0xe2c4f884dd0136 0x34409081230672 0x25c32d80270c72)) (q (w 0x182416c80f50bf6 0xb7c01d4097821e 0x3d419c83550bfa 0x6409884d70c12) (w 0x25c24b80250c72 0x1184306403b821e 0x18e401d819681eb 0x43c04b8497004a))) (q (q (w 0xc60188006804b 0x9432d84290f9d 0x43c30480970262 0x28a42fd40258032) (w 0x47201dc21b01a2 0xec31c800309aa 0x43c304802501fa 0x71c09281ce812f)) (q (w 0x17ec285860b0036 0xec31c8003012e 0xb5400c810f0c12 0x10e200cc02501fa) (w 0xd5c00c865b032e 0x9407e835106ba 0xb5425e4019821e 0x183416c8519106e)))) (q (q (q (w 0x81a012c571040a 0xee23e838700a2 0x94306405188ee 0x131c0b78204804b) (w 0x25e428c855d097a 0x7d410781b6812f 0x43e00482f281a3 0x47603881510691)) (q (w 0x62010c05f0041 0x29432d41218146 0x9bc1ed40a5816a 0x48e05586fa816b) (w 0x1b7c4d084670801 0x1902092c32f0cde 0x22e444d413d90c6 0x45c43d85150a8e))) (q (q (w 0x5b4260411782be 0xdec047414f863e 0x84c000834b0b36 0x4541df834f02a2) (w 0x23e038812501aa 0xbac25a807b0685 0xa041ee89331342 0x1ec18e841080f7)) (q (w 0xf44ad407b8cde 0x15cc03d80a5063a 0xf7400d8020807b 0x7440aa40218012) (w 0x13c08780010132 0xf8c3bc407b80ce 0x62c4458098814b 0x4960fa818a821f))))) (q (q (q (q (w 0x2a437d88070c81 0x56e360897b0162 0x120b7c04d0e35 0x163ad86e104ce) (w 0x13a0b8c2670445 0x5bc38a8173942e 0x1c40a8807a832f 0x16842cc407b8036)) (q (w 0x9041fe85150896 0x88438d82450516 0x5bc38a8309009e 0x1bec03d86ed018a) (w 0x65c0b783f50006 0x1c40ee407b82ae 0x1ec26484d10dda 0x6c0b7871502ae))) (q (q (w 0xa7c0c5407b832e 0x13c26481c7035b 0x6d60cb80710036 0x19040c582210461) (w 0x1bec05581c702a2 0x1bb403881b50006 0x65e0cb801b009e 0x12e42a280c51061)) (q (w 0x65c03d84d10612 0x1b0203dc16f0e2a 0x2f4516416f816a 0x56a05ec20311ce) (w 0x4d424e407b80f6 0x3c38a41358a12 0x13a007c71b0d82 0x1404003415b87f6)))) (q (q (q (w 0x8841898959000f 0x54c0cbc0bb0182 0x13438a866f0e2e 0x54c4b9864082a7) (w 0x71c00d82be82a7 0x54c3a188450516 0x56c027804d0e2a 0x54428c814e82a7)) (q (w 0x5560e58154829f 0xc240adc4530355 0x8140b580ea836b 0x72e0af87e081d7) (w 0x3400980170031 0x179c1e08880801b 0x120a009c183028e 0x8442534017876e))) (q (q (w 0x49c4d941cf83ee 0x62093c57308c2 0x43a0e8c6d5080e 0xbbc22389b9019e) (w 0xc743bc89bb1192 0x11840a8811d00e2 0x41c1d083c70ae6 0x77626e86da819f)) (q (w 0x236c0f5c1c903d5 0x44c16341f58a32 0x6c50142078036 0x9ac0c1800c8437) (w 0x2522112c1370447 0xc0c28a80b9095a 0x57c0b081cb0492 0x21c006423188c2))))))) (q (q (q (q (q (q (w 0x1c6412d8289013a 0x3f420782070436 0x71c027801b0226 0x1c6406b800c813b) (w 0xedc00640d78226 0x8140e3824d1012 0x2522119c51903e6 0x15c404b84c7008e)) (q (w 0x25e42ae8519095a 0x144429c404788c2 0xc8400683c1012f 0x4400c4047808e) (w 0x32005c0150016 0x1c6424383b7086a 0x32008c1131306 0x44c22f882300b6))) (q (q (w 0x6443cb821a802b 0x8140e3801b040e 0x50c28784cc80b7 0x118c22e800c8287) (w 0x620c8c81d12ce 0x1af211ac05f00d2 0x1ec38342399502 0x90613786368477)) (q (w 0x157c4ce839907fd 0x93e2b985970b32 0x142128c06d0315 0x1bc2129c26f0852) (w 0x10f412940f781ee 0x1ed4054864484a7 0x12ec2e68291055a 0x28a407b425f887a)))) (q (q (q (w 0xe1c01d827304be 0x11f423b88991126 0x94c21488eb12ca 0xb6c0e7403b887a) (w 0x24fc38440f78a0a 0xee07c803a84a7 0x142c18380f707dd 0xee01d89cf0852)) (q (w 0x1b3c220857f00a1 0x90407c80a900a3 0x287c37c403b8076 0x161c29f841481ef) (w 0x279c2688199059e 0xe9443c81998442 0x1b1c35b806308fa 0x4ea120ca290852))) (q (q (w 0x113c1c0413b874a 0xd9403e847484bf 0x38409d825f0332 0x1adc51482410442) (w 0x10a435d86c50d8e 0xe3a070c03b0d7a 0x2a431a802b00f2 0x1b0c0fb821106b2)) (q (w 0x1af407082151452 0x1b0201dc03b0d76 0x2a409e407992f6 0x4f6054864081c3) (w 0xec360807901c1 0x11610a80448077 0x64c00641998e12 0x167c0c18017020e))))) (q (q (q (q (w 0x24fc321424188c2 0x4bc155827310a2 0x51c077841f06ee 0x342b183c10326) (w 0x93c00b828b024e 0x25ec2cf81830482 0x1562097c03b08c2 0x9c02287090a4a)) (q (w 0x9c4bd812f0dd6 0x3ec31e412f8076 0x187414582410afe 0x11842cf8897049e) (w 0x1be207dc12f0076 0x1ba437f80fb1436 0x73c3ff40fb825e 0xddc1be897307a2))) (q (q (w 0x5c2238635024e 0x60c009841f0482 0xec03f84610b3e 0x1cea009c0fb0d7a) (w 0xb3c18680c102ca 0x20c32286470276 0x10a411089730e72 0x3f400d840f009e)) (q (w 0x54c00985a1038e 0x4c11280130b42 0x3ee28a889a8077 0x18f207ec55f07fd) (w 0x199c093c13312e6 0xec00985a1038e 0x20a01dc013009e 0x71c005813312e6)))) (q (q (q (w 0xa8c01f80030b42 0x6aa041c03b0026 0x1be4374830900c2 0x18601d80830dfe) (w 0x71c2d188850435 0xec00980610232 0x422009c013009e 0x10a401dc22113ce)) (q (w 0x18603c8013065a 0x167c3a880cf0915 0x1e6230800b078e 0x1af2030c01300c2) (w 0x69a041c6e104de 0x20a067c171032a 0x142c11d406180c2 0x41c20b410980c2))) (q (q (w 0x1c408e81ed10ca 0x4c2cf8151078e 0x1b02083c0610212 0x41c03f86bf0e66) (w 0x3fc028406180c2 0x20a028c6bd0c7a 0x51400c406180c2 0x85406580c9021e)) (q (w 0x41e09f812481ff 0x2b420080a50e91 0x11dc225807101fe 0x1ce0a880730852) (w 0x1c410a80ff01a9 0x1ce0a8807301de 0x85407f80a9011d 0x4c039815100e2)))))) (q (q (q (q (q (w 0x95c3bf407380c2 0x62c000812902ae 0xa4c43c81fb0556 0x22dc00186d31322) (w 0x124410a87071166 0x1c2c00180450e12 0x18403880f90006 0x1cc0a882390e0e)) (q (w 0x4a047c0130006 0x296047807980f2 0x30e20b85570185 0x167c4dd80390691) (w 0x1143848151078e 0x294385800300e2 0x1840098003011e 0x10a43f385f48073))) (q (q (w 0x1ce03c8072811f 0x1e63f482db03ad 0x1ccc38584cb0e11 0x18405440a58ec6) (w 0x8f4130807881ff 0x62c22080d10456 0x2c038823b042a 0x29426483590422)) (q (w 0xe4030801301fe 0x132c0cc407980e6 0x1cc03c80270816 0x14201cc0610072) (w 0xe437d803901fe 0x264025810e80e7 0x8443c986fc8097 0x47416d804b0252)))) (q (q (q (w 0x1bfc03983c71376 0x4c03881510072 0x6b201cc061042a 0x6c0e3815100e2) (w 0xfc2009c0390026 0x544038811303da 0xe4009804e80c3 0xdc0de82628027)) (q (w 0xa4c4c8863703b2 0x8a01bc7fb01f2 0x83403880db05ea 0xe64f8816d0636) (w 0x279c3f780ed0485 0x174c0ab82210852 0x1aec36386b70026 0x1e651486c280e7))) (q (q (w 0x25ec35d86c100e6 0x8c4998a5a80e7 0x53c10280711002 0x158c18d85190126) (w 0x4c03980a59186 0x279c2d884ba80e7 0x274c17082dd017e 0xe0c110835f07d2)) (q (w 0x1b0c27e83250606 0x1b1c35b86bb09aa 0xea05fc6bf07a6 0x8e421480bf065a) (w 0x4c039897b0d82 0x14b41e0800c80e7 0x11844bc855d03ea 0x1fa05fc1f30b3e))))) (q (q (q (q (w 0x81403980bf12f6 0x2352039c0130016 0x21400640e581ca 0x21628c85a1012a) (w 0x11d42bb844b0eb9 0xe8c28284290b0e 0x814026824d0a6a 0x4c0e385a10a32)) (q (w 0x168c119404d80e6 0x1360098073009a 0x12a428282db0e69 0x12541088359094a) (w 0x8441ac802a80e7 0x1ca076c205092a 0x140c3a6407383fe 0x23ac4b281bf0b96))) (q (q (w 0x21e44c880b71122 0x10f437780f90526 0x11f205bc4291132 0x21e44c884550342) (w 0xb9451480f9141e 0x10a444c843d016e 0x294214889300e6 0x1aec0398078816f)) (q (w 0x13405b80a50852 0x13407040798026 0x83c0b58000814b 0x2943604001840a) (w 0x8bc012407980f2 0x3640758977036e 0xa410883590836 0x53c1028571092a)))) (q (q (q (w 0x1ccc12986ea804b 0x682014c42900e6 0x19b414582ad10f2 0x11dc23e844b070e) (w 0x10f438480f905ca 0xcb421488991126 0x1c408380010f8e 0x1cc0148733042a)) (q (w 0x81403c804d0016 0x1afa000c4290026 0x8ec03c80010e66 0x2024042400180f2) (w 0x71c2d08519040a 0x13402780008053 0x2c01280ec8003 0x3bc06f80c2804b))) (q (q (w 0x1414013807f0112 0x96c2cf83c10a66 0xee40e681d304ba 0x7240fa853301a2) (w 0x195400683c11012 0x7cc2cf80bf004a 0x15c40058519040a 0x13c000804d0026)) (q (w 0xa40418001809a 0x1b6437c404d8026 0x1360008221009a 0x1af40e385a1024d) (w 0x136000800b009a 0x2a2039c04f0d79 0x1bec0148051009a 0x2c0098205017e)))))))) (q (q (q (q (q (q (w 0x1bec07b80298002 0x21343a040798002 0xa4c1e0824503ea 0x9432a8439018a) (w 0x81403c81f30b3e 0x4c02680290df2 0x13403980010016 0xc0c08b40018002)) (q (w 0x15cc20184010abe 0x15ec52740258172 0xa643dd402984ce 0x7e414580fa809b) (w 0x1722039c15f0492 0x1e611482970532 0x157c2be867f0019 0x134c012807280ff))) (q (q (w 0x9418180fc804b 0x96269857302c2 0x2112039c5ed01cd 0x2ec0034083832e) (w 0x8840718313108a 0x18c44885e4800f 0xacc006406390f2 0x7343e982c28113)) (q (w 0x29a42c640a58dba 0x96205bc42913ba 0x124408f83111466 0x30e0af84c511ea) (w 0x25642b285010061 0x136c01d40318442 0x28dc3f78031030a 0x884014856512b2)))) (q (q (q (w 0x10a4449843d0a02 0xfa403182e88063 0x8041b285d701e6 0x3a42d785cb05a2) (w 0x224c21e829901ca 0xc1a01dc2550852 0x23a031c429050a 0x22c1f7403b8076)) (q (w 0x16d41d380588117 0x16bc14d815d01d2 0x12640408181030e 0x16342a1857b05be) (w 0x224c21e858b13ba 0x16633884290116 0x3cc10f84850b51 0x95421e829905a2))) (q (q (w 0x224c01d867100b2 0xee214808b0062 0xb2c2ee83a70b6d 0x224c074833305d2) (w 0x61c0ae80598852 0x16341b681c30302 0x10a404589dd01a6 0x3a41b280588103)) (q (w 0x288c39a815d0852 0x7040e28181030e 0x166214808b0102 0x164096850910d9) (w 0xba201dc4290076 0x176407983e911d6 0x39403c82d10402 0x95421488930532))))) (q (q (q (q (w 0x136c26b808f0062 0x17fc03140318076 0x740bf40598b5e 0x1640ac83ef003e) (w 0x224c04782550062 0x7601d84d70852 0x7404781c5060d 0xfa00ec2930002)) (q (w 0x27d411d401f8e66 0x1c54018c6ed0e26 0x426984db09ae 0x1662d081528077) (w 0x164031c2930d81 0x138c0f5401d803a 0x167c28c81cd03de 0x7441274079878e))) (q (q (w 0x146409b83a10d86 0x165c2be800d0b32 0x8dc2cf84610ae6 0x1b12040c027007e) (w 0x145400084c5026e 0x15f400685990a32 0xfc23085730b2e 0x20411b859f004e)) (q (w 0xa2c00e82930103 0x15742be8088803b 0x165c33c882d0a9e 0x2c2b98461017e) (w 0x132411b859f0002 0x102c03c86ea8113 0x2c26984db0112 0x2e450040798002)))) (q (q (q (w 0x229412485150606 0x2262b9815f0396 0x9cc13789910279 0x28da047c01d0552) (w 0x10f43dd80290aca 0x1b12068c4291126 0x1efc4d440d3809e 0x15dc2c385050292)) (q (w 0x14642dd866d0c9a 0x8a405c80d101a6 0x3c21488930116 0x7404780010112) (w 0xc4c068800e8113 0xcc401a40d98a02 0x72c45283890966 0x10f4001833f02be))) (q (q (w 0x3cc0548634806b 0x37e225842908ee 0x34c06f85a10149 0x11dc23a80ef006a) (w 0x2c21488930116 0xd8c2258001003a 0xd62328467001a 0xd4052c0590d81)) (q (w 0x4047808901b2 0xe7c0954035803a 0xb944d240898ba6 0x2ec06088ed0276) (w 0x10f43df86bb0d86 0x193402780e18852 0x15cc29e80d30112 0x4214808b1126)))))) (q (q (q (q (q (w 0xe8c04b40e38172 0x11d400680570d36 0x119c232859101be 0x8a4071844b0b1e) (w 0x10a406c88930116 0xd42b9801d0016 0x23c052808f0002 0xfc4c78706806b)) (q (w 0xd6001801d006a 0xd400e82710551 0x3661108958812f 0x37e2c581c50b0d) (w 0x382075c66d01a5 0x7342e980930b42 0x3ee01f80d30a32 0x1644044809301c1))) (q (q (w 0x3ec07180d300ae 0x1cfc121815702be 0x36406f85430aee 0x6e400e84290116) (w 0x25c01f8035033a 0x25c05280010006 0xb9c1208644806b 0x1fa045c2730b3e)) (q (w 0x167c4bc84610326 0x167c118808b08c2 0xd415482ad01de 0x2a203fc01d0002) (w 0xc15485570eb2 0x1fe00e807f0546 0x22e23081370361 0x1df40d882e70445)))) (q (q (q (w 0x11842cf80170116 0x22e362804f12e6 0x167c00b85250361 0x118428c80750d76) (w 0x22c04480178d86 0x7400082310102 0x167c001807f007e 0xa740234075806a)) (q (w 0x7cc03a80570dba 0x8c4040808b0a32 0xd42cf807f007e 0x74000800b0006) (w 0x140c3ec8194806b 0x1eec0bc875a80af 0x74362804f00eb 0x23c000803509a6))) (q (q (w 0xd400e807480ff 0x1434042401d8002 0x14644fa81490d76 0x21602786c28103) (w 0x135c26d84c90102 0x74040c01f0002 0xd401d808f00fe 0x20b41d081d0803b)) (q (w 0x4269840b0cf2 0x1c2203fc01d006a 0x1e403f80bf0112 0x132426b801d004e) (w 0x76000800b006a 0x11f43d783a50975 0x17fc05b82a711d6 0x172c2d785cd0be6))))) (w 0xd64b584291132 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114497064),(1,6980034645),(2,3911101585934151655442),(3,477438188907233321),(5,163),(6,14631420108),(7,1008924520876867648),(8,1153045214564884673),(9,140203169316904),(10,1153045214094958749),(11,5172586446146399525051065732603968),(12,9798992004),(13,12953526312),(14,140201960316976),(15,1148535559233904704),(16,968391030826131496),(17,8523364146483743998084),(18,9445881505704489836585),(19,15100207189),(20,53332018683957),(21,73753035317191154599526564),(24,9408879932257807892552),(25,5838954549),(26,2150183035314521505901593472892944),(27,3911169164119093190696),(28,1040457422434017320),(29,1148541064509726816),(30,631417127814501688359462371380),(31,140202094542912),(32,77077544427636639535734946),(33,7933054820930525233193),(34,1031441968183803944),(35,42540468468895521576820424262248939693),(36,1108007568553951367),(37,70126183936239890450153512),(38,3557154854),(39,1581108),(40,954868684588589140),(41,46733808074781),(42,8781695140107338227888),(43,2474701587461791034732604828270636),(44,140202766508128),(45,77380624441780933567479848),(46,1044945627757289607),(47,9195020328),(48,1153045213155434536),(49,123158187999295),(50,1144024266985046113),(51,15369674953),(52,9195003944),(54,9731907624),(56,13490004008),(57,262472607473148177262026522656),(58,57728521642025),(61,15033172055),(62,436901396831928373),(64,631419243323519103579135148084),(65,58281028919337),(66,125351036977204),(67,1153061707440578720),(68,1148544913941979177),(69,77077507516134644167524416),(70,62871743399174749788635270),(72,3984965149812209393705),(73,1071983719337238694),(74,1153061708313092311),(76,8560118003803140194344),(77,127008962699471),(78,9445881507353623797800),(80,1204276),(84,1286196),(86,1089588),(88,1744948),(89,14295474228),(90,55529699713065),(94,14905446628855235551270),(95,9408884439714115543202),(97,2150192940648814904262932832829481),(99,1040457422635442381),(102,1013427578130792464),(103,3689691124051275530284),(104,29319587351399605018632196),(105,126450682822708),(107,9445881507353623904449),(108,3557138473),(109,1044945627757707304),(114,53332488478743),(115,2150175601326982523293919311396896),(116,53332488618047),(117,77078245372373042389844020),(118,8523427202930135433256),(122,8302039254093500825732),(123,963886875000078401),(128,436884902009708561),(134,14362001472),(135,70126183868674899044253736),(136,123705862881296),(140,1013427578131193942),(141,9445881511201511907504),(144,14295285892),(145,123155839189076),(154,468429893160837165),(156,14362878038),(160,9408879932814342496418),(161,1040457422299570216),(164,71939794170730649237487668),(165,17614380569794185001388756693380546564),(166,468430990793498671),(168,15638011944),(170,1026924629963341877),(173,6510272582),(179,968387732828618887),(180,1148541615004549206),(183,8265006091682114347049),(185,106109785006121),(187,12885778485),(196,9445602261633180540950),(197,8560118009300698333224),(198,101166278246535),(199,1148544913002586313),(200,9445881507353623863456),(205,1639361395613409321),(207,127008023060627),(209,1769972931565568044),(212,32039965697035886888763408),(213,6308945990),(215,103915594154037),(217,3726625152293264719880),(218,56631359103049),(221,35737685041184),(227,12953460776),(229,495453140528119849),(234,633902378211985196394403463260),(238,9445804949459567386829),(240,3355828239),(241,7449518127),(242,1148524018724479016),(243,963876435478708310),(249,140203236532443),(250,633902378396425620482678194338),(251,15638241320),(255,128108608659496),(258,15638257704),(259,9445746381770938777640),(261,32038895664264827462058000),(262,128108608430120),(264,125905154768936),(265,11879456808),(266,12415565864),(267,70126220946838673094656133),(268,32040334685956157756317737),(269,9445746381771072995368),(278,864746109674258496),(280,633902377437118297628939370537),(282,9799016488),(285,15034138720),(287,468430992672464943),(291,860291444220592181),(293,970576426671518795111340769326),(296,8560118009300698406952),(299,4094124070),(306,4362559520),(319,123709957939393),(321,127008023134343),(323,53332018855968),(336,139650796069038),(344,8560329699926614810769),(358,9113736533434378551460),(359,3911124121526622298118),(369,47833453936662),(370,6778691661),(374,1040451924875878495),(379,53332421566486),(380,6308945939),(384,1026937276964839556),(386,13429779179795036676140),(392,463926289976598566),(402,9408879935014238273736),(405,1040449725718405255),(410,2150175606767148711559750597574688),(422,15053020595190753755202),(425,139653010940109),(428,16443547700),(481,1153045213423575185),(484,4362412049),(493,55529364168745),(498,4362510368),(505,1040449725382860933),(517,1035951623716372582),(521,139653077975252),(524,76775866352537745550262422),(531,35737148137504),(534,67076719624269),(542,67),(544,116558702321757),(557,9408839394919600980130),(583,8191322753158717087894),(605,1010191112280821755587106193452),(609,1153047412447191216),(615,3837377681477190885412),(620,1153061707843395774),(638,140203236565190),(640,3557105669),(651,201218077605934),(658,55531042054173),(685,77380661366797576711749703),(690,6174711827),(704,1751958533525987372),(716,1153061708313116862),(733,1148544913472233662),(738,14352044320389790793794),(742,1842030525603495980),(753,212949263467218831024366600196),(754,14942340130748496445506),(759,17614137148688570892724093505833017390),(761,3318097),(774,139647775719556),(780,486445941139087401),(788,4362510372),(810,1148545463630962895),(818,9408879921819226218658),(822,1148555359436914878),(828,126459138875433),(829,6778429481),(830,17046929473),(837,5839003701),(860,127008694149255),(870,125357748199465),(876,5839003698),(878,1148544911525945506),(880,491573),(911,1026879545892315177),(921,6510272597),(926,463922444504735766),(928,51682885394454),(930,5838979125),(941,434212),(954,262470492037476332793191841836),(958,123705863176220),(960,70126110207819738898301060),(963,954851638131720256),(974,50581561843748),(977,1044952225297277064),(978,1040445326731427912),(983,101553347930352102320373776),(986,57181517258799),(989,4161183782),(992,9445602264932790042685),(995,1148555905367113890),(996,454914145604223049),(1013,122602056810528),(1014,5839003686),(1015,3557081110),(1016,67074571878445),(1024,70126220901799928511668391),(1030,4058752127208035762198),(1034,468429892288585764),(1044,6510329885),(1046,126457259827241),(1054,3837359656632179826705),(1060,1040455222471213192),(1065,9445881521099733975103),(1072,139644487000149),(1073,532509),(1076,4058752127208774099017),(1086,468430992873930793),(1090,12818505781),(1095,876604),(1097,876636),(1099,140202833797265),(1100,6174548027),(1106,468430990793490473),(1110,6174416941),(1120,1071983720276877513),(1121,1148544913740849353),(1123,262471398990104467996261335084),(1139,14905446628855839596585),(1146,56631627472937),(1150,1040449725382860936),(1151,53332622442525),(1154,9445881521099197178046),(1161,17614339982688731633137785590465757223),(1162,8523395679379461947524),(1163,85771571437601),(1172,125354795368513),(1177,140202431144134),(1204,53332622811168),(1209,434205),(1212,1153061709118496990),(1213,532533),(1224,6510092336),(1235,7563957791726800871560),(1262,53332018757692),(1265,53332622835729),(1266,53332622778385),(1270,4362584093),(1274,1148544913942175945),(1295,6510272577),(1296,139648446504993),(1300,55531847458889),(1303,55531444805705),(1305,3837377684775725506565),(1307,262463237744544753136515039236),(1314,2398355985748044619813),(1316,6308945958),(1317,9261373541367915528358),(1320,1035953271506542656),(1321,1035937878343753792),(1325,119860794826885),(1326,609138438975003871660595593416),(1327,702640713217089569),(1328,1031442525657587809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1fba03cc0f90f5d 0x34451b807f81ca 0x10f428080290aca 0xa621488ad1126) (w 0x17cc1728a2900f1 0x7f444c88e7006a 0x10a445688930412 0x23e000801d00f3)) (q (w 0x17341d583a70975 0x10f414b80e90416 0x25e21488ad1126 0x150c2a4822700ad) (w 0x15c04b824280af 0x10a4456815f0f6a 0x28cc0a587c8812f 0x25c17284910186))) (q (q (w 0x23c069815f0f6a 0x10a444988ad0052 0x23e000843d003a 0xe3411388c700ad) (w 0x18c0e588a50486 0x1ed40af8717087a 0x179202bc6c10406 0xb9447a80c3145e)) (q (w 0x1ed436080bd00ae 0x1c5c38a805902be 0x421e801d011e 0x8240fe803480af) (w 0x1d201ac429115a 0x15cc069846510a6 0x46c261800d0afa 0x19e401a86c50b42)))) (q (q (q (w 0x7ec26984d70e4a 0x441684c9003a 0xec3928035003e 0x402b84d309ae) (w 0xe8c02a401f803a 0x112c2328475001a 0x3ac2bb85868077 0x2240a4803b0a0a)) (q (w 0x12bc0fd84dd0136 0xfc214801f0a32 0x400e802900f2 0x76c105403b8006) (w 0x5d42a482570486 0x133c3e489dd107a 0x3202ac42905be 0x63c4998801077a))) (q (q (w 0x24c461831b0ac6 0x13c28c86bb09c6 0xfc01d808500aa 0xa444988ad00f2) (w 0x7c00e80010852 0x5f40d940298006 0xb7c2678a2f0bde 0x291201dc2e503fa)) (q (w 0x164314826f00c6 0x1c1c00f84af001e 0x15601480010006 0x342be84650cd9) (w 0x26c04481490a1a 0x6cc2f240578a32 0xb7c0ba817d017a 0xb9438b86d7102a))))) (q (q (q (q (w 0xf2c1584063884a 0x18c03ac6ed09c6 0x3c00e82090c42 0x15402b8713095e) (w 0x400f80030e0e 0xec03a40638052 0x15402b871300c6 0x1c1c00782090c42)) (q (w 0xc01486d70e2e 0x7c257801d0002 0x20403f87ba801f 0x7c2148893006a) (w 0x74007817b09ae 0x136c26b80310002 0x3e000801f001e 0x167c28c81f3008d))) (q (q (w 0x94312401f834a 0x1184000859f112e 0x4007801d0412 0x10cc08884888053) (w 0xf0429c81d506fa 0x7c42638321001a 0x7c2cc855d0f8e 0xa428c81f312f2)) (q (w 0x8242cf81fb0016 0x11842b9801d0002 0xf0c0b44029801e 0x18fa018c10b0916) (w 0x167c013803110c6 0x410480cd079a 0xa6014800f003a 0x42cf80250115)))) (q (q (q (w 0x9c014803f08c2 0x7c22d4025801e 0x137400b801f88c2 0x740fd800b017e) (w 0x3c0138029007e 0x7f4039400f804a 0x1ba44c880f9002f 0x150c113848f0fe2)) (q (w 0xa4c12482430172 0x57c36787010016 0xa8c007800100a2 0x89c07383ae803b) (w 0x11ec4b485f3071a 0x2f40e588a50486 0x3e410481fd0406 0x7422589910526))) (q (q (w 0x57c00786cf0e02 0x3c37f86fb0002 0x7600786fb01ee 0x1bf429b85050121) (w 0x1cc37489f509c6 0xabc1e2829503f6 0x99400681bb0556 0x1c04233846501f2)) (q (w 0x187400e85190d9e 0x437d826f0202 0x15dc1824025801e 0xa2c2c0866d0bfe) (w 0x9bc06c8131148a 0x3c38080250c52 0x1bec07b8001003a 0x109c00b401d801e)))))) (q (q (q (q (q (w 0x5e07c899104ca 0x1bec15180a900a1 0x1be200ec01d001e 0x57c14987ed0462) (w 0x400e859f001e 0xc0c5258978804b 0x55c3a082e30896 0x1be43f686d9018a)) (q (w 0xa4c1e4861d112e 0x15c4000801d0b3e 0x3c01286ff0a32 0x1bf44fa80f6803b) (w 0x1bfc26d86e909ae 0x3c000801d09a6 0x7cc0ee800c804b 0x1bea014c5190b3e))) (q (q (w 0x13f418c8029004a 0x135c37f86e90dfa 0x400e84d309b6 0x1c027401d801e) (w 0x402181b90e02 0x1e007801d0d7a 0x3c00e81730d79 0x1bfc00386f90002)) (q (w 0x19ec37e4007801e 0x42d085990112 0x7435e804f0a32 0xf1430e4025801e) (w 0x1444374853913ca 0x112c233800d0cca 0x146404a800b0dba 0x402180250b42)))) (q (q (q (w 0x7435e80070df6 0xe0c3ba4025801e 0x292423482f703be 0x112c06287450066) (w 0x15dc2be80d9085a 0x22142dd89050896 0x16843678701009e 0x1bec000801d0d7a)) (q (w 0x9437c80070a32 0x1f041ed4025801e 0x1af43c3804f110a 0x1bf437c846d0b42) (w 0x50436e801f0082 0x1af40058025000e 0x6000800f003a 0x62003c00b03c9))) (q (q (w 0x124064800f815e 0x41ee85730806 0x190c05a8634803b 0x1c4c02c816e803f) (w 0x3e051800e804b 0x18d2018c103134d 0x84c03680311052 0x25ec36089e50c2e)) (q (w 0x1194233800d0896 0x3a018c01d08c2 0xc4010c0010042 0x132018c0010162) (w 0x66c06c833502b2 0x2ac32385c50bfe 0x119400683630002 0x11ec1d288ff08ce))))) (q (q (q (q (w 0x112c01884770846 0x18d201dc43d003a 0x10e07980f90156 0x14e432185050c31) (w 0x8643228519018e 0x136c00080f30c8e 0x2ac48b83c5043a 0x119c232800d0002)) (q (w 0x10c2d08031003a 0x2c421e80010076 0xf6c067403b8002 0xaac15782950406) (w 0x2c41b186c104de 0x42338465001a 0x74230803b0062 0x118401d80588063))) (q (q (w 0x48c3204043803a 0x10c360803101e2 0x118401d800107ce 0x1c43d14031803a) (w 0xf9435d403b82a2 0x1194006803b0062 0x10e000801d08ce 0x2ac31d844b11fd)) (q (w 0x11e0188001003a 0x7a010c0210085 0x2ac033844b11fe 0x84000801d008e) (w 0x223c041871c803f 0x19ec321404387b6 0x2ac332804304f2 0x7c010804700ce)))) (q (q (q (w 0x742338465001a 0x18ea00fc00b0002 0x401880f30156 0x23403b81208043) (w 0x1bc1df8343063a 0x8417580ab122e 0x119c232800d0002 0x2c400f80ef003a)) (q (w 0xec376401f8002 0x342308031003e 0x400e846708ca 0x1bb403380248043) (w 0x118400f80010062 0xf2010c021003a 0x7c37680210166 0x400e84610062))) (q (q (w 0x27c053860c803b 0x8600e86f6803f 0x1cac167802f003d 0xa1c1d2846f003f) (w 0xe940d44025803a 0x9423d8477075a 0x10f400e872b0e0a 0x25cc32540258042)) (q (w 0x1f2012c025003a 0x7a017c47308e2 0xbc2148475074a 0x7437b8025003a) (w 0x288200fc01d0e0a 0x7e012801f003a 0x245200ac5a50029 0x2c02040258016))))))) (q (q (q (q (q (q (w 0x2e00581f4805f 0x8d201ec31b042d 0x27c11a40418146 0x1694030404381aa) (w 0x1bdc0338722808f 0x1b2c00e86be8093 0x1c1c00e871a809b 0x15614584d880a3)) (q (w 0x15e386801d0e55 0x16637081c10eb5 0x18fa010c0210dd5 0x1c12030c64b003a) (w 0x46435f40638002 0x2924489874480db 0x8a037c22108a6 0x1ce038832b015e))) (q (q (w 0x81a03ac0010e21 0x1694055821b048e 0x2c4bc4077838e 0xf74141800e8017) (w 0x86c150820680fb 0xd2203fc1c70b4a 0x62040c7a50766 0x10c06480cb014e)) (q (w 0x7cc01d800c8087 0x1c404087110002 0x2063858205065a 0x2bc103815500b5) (w 0x1b402dc1c70b4a 0x1c2c4bd803f0d7e 0x6bc103403f8476 0x540e385a500fe)))) (q (q (q (w 0x25ec026806d803a 0x10a01fc051007e 0x118c00540438036 0xc942cf800b876e) (w 0x1c2c0ff80810e22 0x25ec365403f807e 0x14401f801d00da 0x272036c68b007f)) (q (w 0x7cc006407f8b46 0x212401d86cb0632 0x1b2a006c071008e 0x1543a2403b80b6) (w 0x15c428c865514ba 0x814006803b0b3e 0x1b4013806307ea 0xa2006c03f00f6))) (q (q (w 0x1b2a005c59f0016 0x7fc0a1800b00ee 0xa602080d48017 0xee05589730c69) (w 0xfc03d806d0015 0x1ec0138063001a 0x1fc394400b807e 0x2c205806d0d8a)) (q (w 0x2e01f83f500f6 0xfe257800d943e 0x15c01bc0370015 0x19201fc4af007e) (w 0xc410281c704a2 0x9e43ce8129021a 0x13400d80dd085e 0x84257800b007e))))) (q (q (q (q (w 0x41402181e68063 0x1cc08640418036 0x13402080610062 0x1bc0054031807e) (w 0xfc0558646807f 0x25cc370827704ce 0xc62578031007f 0x1b2a020c1050085)) (q (w 0xc4000872b006e 0x1ccc3884037895e 0x2c00080438e0a 0x62a023c031095e) (w 0x36c3c0802d038e 0xe4038820d0636 0xdc00d8047003e 0xb601884af0016))) (q (q (w 0x36016800d0d89 0x114c062873d0d75 0xc6110800d0db2 0x1ed40f1814d03d1) (w 0xde110816303c2 0x173440686070a2d 0x16401980c508b2 0x6ac184803702ee)) (q (w 0x1a2c52986bb0612 0x2e018800b005a 0x1ca44b980070c89 0x18ea018c1b5005a) (w 0x25cc01886f7000e 0x2e40c440078016 0x169400d81130052 0x2c003801b8476)))) (q (q (q (w 0x2e4bd86be800f 0x1e0038139000e 0xc3c1a685410859 0x56c2e683f905ee) (w 0x4d40198453018a 0x8b4014c491047e 0xcb41f3843d14a2 0xb4345817700ce)) (q (w 0x167c0c8400d801a 0x1a2c36589730efa 0x36003800d0476 0x190c32384cb0051) (w 0x32014c43d12e6 0x2ac01f80290036 0x2c003c00700ce 0x8ea003c0070272))) (q (q (w 0x4c382841310c2 0x4c388802d000e 0x132003c02d000e 0x361fa800b92f6) (w 0x1040034013800e 0x6c4b980608037 0x1e009800707ea 0x4e035819f0031)) (q (w 0x6e009803d0045 0x8e00e89e30c55 0x1c00e872b0105 0xc02014c01d0e52) (w 0xd4c1ce81671182 0x32c19580250832 0x2618d85750012 0xf2c52d82ed0045)))))) (q (q (q (q (q (w 0x6438d88fd0746 0xa40cf80090026 0xfcc07a4009803a 0x67c006827f0d72) (w 0x260048029078e 0xa2009c6b90035 0x2400f401b80fa 0x5403040098036)) (q (w 0x1c6c00683f512e6 0x12004c01d0012 0x114c002c29905f2 0x1a2c01d400d8e8a) (w 0x24086400b8016 0x3400340158546 0xbc392400d802a 0x1c7c03386f310d2))) (q (q (w 0x3427b84f90e56 0x360038009002a 0x1600380050e89 0x1694002844b0021) (w 0x2c00a800d0476 0x21c06b40058012 0x44c002872b0b46 0x24005800d0476)) (q (w 0x40048042800b 0x24002823b0017 0x2400280010826 0x1bac0338708800b) (w 0x1426b84db0012 0x25ec116400d800e 0x19c4168049005e 0x135c26d83e70012)))) (q (q (q (w 0x156a008c007000a 0xff414581570b42 0x1d142298a49045a 0x341f386d9018a) (w 0x136c26b80490a32 0x1c00280110cf2 0x1ae4007400d8442 0x1400886cd0cf2)) (q (w 0x24006823b000e 0x8ea003c00b000b 0x400480070826 0x1e0228005800a) (w 0x2c2004c005009d 0x1410a400b800a 0x17408a818c801b 0x1c40258099021e))) (q (q (w 0x2a40fb82110072 0x1fac204400f800a 0x84c52f802b0ac6 0x17c065818b0096) (w 0xb34076844106b2 0x2a400781f70422 0x14005846d0546 0x64034810e8023)) (q (w 0x28400780ed0022 0xa8c0fb82110016 0x1c006800508da 0x1c1401a8990800f) (w 0x36005849714c2 0x10f4010872b002d 0x2c0008007001a 0x132003c00b00ea))))) (q (q (q (q (w 0x1e0038005009e 0x2c00087330e09 0x2c0314007800e 0x3e00280a8801b) (w 0x142002c0050159 0x19f2003c00700f6 0x24000804d001e 0x104a008c00b07ea)) (q (w 0x1c008800b0002 0x460078060800f 0x1c6a00ac29313da 0x4a00bc001004e) (w 0x2ac494401389c6 0x6600387230002 0x92a008c5250021 0xc006401b8346))) (q (q (w 0x5600c84cb002a 0x83418d80050f01 0x82002c00700e2 0x2c03180050022) (w 0x1c4439180150e52 0x1ccc00b4005800e 0x16002800d07ce 0x14008c00b0001)) (q (w 0x1400486ca800b 0xa3400d40058022 0x1e44c840118522 0x144365800d000a) (w 0x3439184d70006 0x178a00ac007000a 0x4412480bb0182 0x57c43e8a330622)))) (q (q (w 0x4c394849111ea 0x1439186e50e56 0x1d40108007001a 0x1439184d70006) (w 0x46005800d000e 0x3c030827300a5 0x1c8c16f84d70006 0x440028007001a)) (w 0x2c00080150d96 0x12 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h62 h63 h64 h74 h76 h91 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1190,(R Z2218 u108 108),Z3816⟩,⟨Z333,Z1529,Z2476,(R Z4015 u63 63)⟩,⟨Z797,Z1763,(R u101 (R u85 Z2745 85) 101),Z4118⟩,⟨(R (R Z1011 u28 28) u148 148),Z1957,(R u121 Z3150 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u57 (R u27 Z1239 27) 57),Z2330,Z3909⟩,⟨(R u76 (R u74 Z488 74) 76),(R (R Z1605 u79 79) u91 91),(R (R Z2567 u58 58) u178 178),Z4036⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R u120 Z2841 120),Z4143⟩,⟨(R u21 Z1052 21),Z2009,(R u120 Z3299 120),(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1358 27),(R Z2376 u126 126),Z3952⟩,⟨(R u27 (R u15 Z529 15) 27),Z1655,Z2643,Z4070⟩,⟨Z921,(R Z1865 u108 108),(R u57 Z2924 57),Z921⟩,⟨(R u21 Z1081 21),(R u120 Z2051 120),Z3500,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z176 76),Z1500,Z2414,Z3993⟩,⟨(R u15 Z725 15),Z1727,Z2677,Z4093⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z946⟩,⟨(R u21 Z1141 21),(R u121 Z2102 121),Z3645,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1199,Z2222,Z3854⟩,⟨Z373,(R Z1551 u126 126),Z2485,Z4020⟩,⟨Z817,Z1773,(R u62 Z2771 62),Z4125⟩,⟨Z1016,(R u37 Z1961 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1016⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u57 (R u27 Z1251 27) 57),(R u62 Z2341 62),Z3913⟩,⟨(R u76 (R u74 Z497 74) 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2591,Z4040⟩,⟨Z883,Z1815,(R u120 Z2889 120),(R Z4153 u63 63)⟩,⟨(R u85 Z1062 85),Z2022,Z3318,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2381 u126 126),Z3956⟩,⟨(R u76 Z542 76),Z1659,Z2647,Z4074⟩,⟨Z925,(R Z1869 u108 108),(R u57 Z2928 57),Z925⟩,⟨(R u85 Z1106 85),Z2055,Z3521,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u62 Z1510 62),(R Z2430 u79 79),Z3997⟩,⟨(R u15 Z734 15),Z1735,(R u120 Z2685 120),Z4103⟩,⟨Z968,(R u37 Z1908 37),(R u121 Z2945 121),Z968⟩,⟨(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3665,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1217 120),(R Z2299 u173 173),Z3899⟩,⟨Z404,(R u27 Z1558 27),(R u57 Z2490 57),Z4024⟩,⟨(R u76 Z821 76),Z1787,(R u120 Z2795 120),(R Z4132 u63 63)⟩,⟨Z1037,(R u101 Z1985 101),Z3257,Z1037⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R u62 Z2346 62),Z3943⟩,⟨(R u76 (R u74 Z501 74) 76),Z1634,Z2604,Z4044⟩,⟨Z898,Z1825,(R u120 Z2903 120),Z898⟩,⟨(R u85 Z1068 85),(R Z2035 u56 56),Z3327,(R u85 Z1068 85)⟩⟩,⟨⟨Z151,(R u76 Z1434 76),Z2387,Z3983⟩,⟨(R u76 (R u74 Z602 74) 76),(R u37 (R u1 Z1678 1) 37),(R u60 Z2655 60),Z4082⟩,⟨Z932,(R u101 Z1890 101),(R u121 Z2932 121),Z932⟩,⟨(R u85 Z1111 85),Z2064,Z3598,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u62 Z1515 62),Z2439,Z4001⟩,⟨(R u15 Z780 15),Z1752,(R Z2697 u124 124),Z4107⟩,⟨(R Z988 u91 91),(R u101 Z1932 101),(R u121 Z3036 121),(R Z988 u91 91)⟩,⟨(R u85 Z1166 85),(R u74 Z2161 74),Z3690,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1226 120),(R u101 Z2313 101),Z3905⟩,⟨(R u74 (R u65 Z434 65) 74),(R u27 (R u15 Z1570 15) 27),Z2560,Z4028⟩,⟨(R u21 (R u1 Z836 1) 21),Z1797,(R u120 Z2837 120),Z4136⟩,⟨Z1041,(R u101 Z1996 101),Z3261,Z1041⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2362,Z3948⟩,⟨Z512,Z1641,(R (R Z2618 u59 59) u179 179),Z4066⟩,⟨Z904,(R (R Z1843 u44 44) u164 164),(R u120 Z2909 120),Z904⟩,⟨Z1076,(R u120 Z2047 120),Z3488,Z1076⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1462 21),(R u15 Z2400 15),Z3989⟩,⟨Z654,(R u101 (R u65 Z1704 65) 101),Z2663,Z4086⟩,⟨(R u27 Z941 27),(R u101 Z1895 101),(R u121 Z2937 121),(R u27 Z941 27)⟩,⟨(R u21 Z1130 21),(R u57 Z2076 57),Z3635,(R u21 Z1130 21)⟩⟩,⟨⟨Z288,(R u62 Z1519 62),(R (R Z2459 u64 64) u176 176),Z4005⟩,⟨(R u15 Z787 15),Z1758,(R u37 (R u21 Z2719 21) 37),Z4114⟩,⟨Z993,(R u101 Z1937 101),(R u62 (R u57 Z3111 57) 62),Z993⟩,⟨(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3769,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1193,(R Z2219 u108 108),Z3817⟩,⟨(R (R Z347 u69 69) u79 79),Z1537,(R Z2482 u108 108),(R Z4016 u63 63)⟩,⟨(R u76 Z814 76),Z1765,(R u101 (R u85 Z2746 85) 101),Z4119⟩,⟨(R (R Z1013 u28 28) u148 148),Z1958,(R u62 Z3168 62),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),(R u62 Z2332 62),Z3910⟩,⟨(R u76 (R u74 Z489 74) 76),Z1606,Z2588,Z4037⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2849,(R Z4147 u63 63)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z3300,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2378 u126 126),Z3953⟩,⟨(R u15 Z530 15),Z1656,Z2644,Z4071⟩,⟨Z922,(R Z1866 u108 108),(R u57 Z2925 57),Z922⟩,⟨(R u21 Z1083 21),Z2052,Z3501,(R u21 Z1083 21)⟩⟩,⟨⟨Z177,Z1501,Z2416,Z3994⟩,⟨(R u15 Z727 15),Z1728,(R u120 Z2679 120),Z4094⟩,⟨(R u27 Z954 27),Z1905,(R u121 Z2942 121),(R u27 Z954 27)⟩,⟨(R u21 Z1142 21),(R u121 Z2106 121),Z3651,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1206 u56 56),Z2276,Z3866⟩,⟨Z398,Z1553,(R Z2486 u108 108),Z4021⟩,⟨Z818,Z1774,(R Z2776 u56 56),Z4126⟩,⟨Z1017,(R u37 Z1969 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1017⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u121 Z1268 121),Z2342,(R Z3917 u63 63)⟩,⟨(R u76 (R u74 Z498 74) 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2592,Z4041⟩,⟨Z894,Z1817,(R u120 Z2892 120),(R Z4160 u63 63)⟩,⟨(R u85 Z1064 85),Z2026,Z3321,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2382,(R Z3960 u63 63)⟩,⟨(R u76 Z547 76),(R u37 (R u1 Z1666 1) 37),(R u60 Z2649 60),(R Z4078 u63 63)⟩,⟨Z927,(R Z1870 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z927⟩,⟨(R u85 Z1107 85),(R u120 Z2056 120),Z3524,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1511,(R Z2432 u79 79),Z3998⟩,⟨(R u15 Z740 15),Z1749,(R u120 Z2686 120),Z4104⟩,⟨Z969,(R u37 Z1910 37),(R u121 Z2980 121),Z969⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3668,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1219,(R u101 Z2304 101),Z3900⟩,⟨Z405,(R u27 (R u15 Z1559 15) 27),Z2511,Z4025⟩,⟨(R u76 Z822 76),Z1788,(R Z2804 u126 126),Z4133⟩,⟨Z1038,(R u101 Z1986 101),Z3258,Z1038⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2348 62),Z3944⟩,⟨(R u74 Z504 74),Z1635,Z2606,Z4045⟩,⟨Z899,Z1831,(R u120 Z2906 120),Z899⟩,⟨(R u85 Z1069 85),Z2042,Z3328,(R u85 Z1069 85)⟩⟩,⟨⟨Z153,(R u76 Z1437 76),(R u15 Z2389 15),Z3984⟩,⟨(R u76 (R u74 Z605 74) 76),(R u101 (R u65 Z1692 65) 101),(R u60 Z2656 60),Z4083⟩,⟨Z933,(R u101 Z1891 101),(R u121 Z2933 121),Z933⟩,⟨(R u85 Z1112 85),(R u57 Z2067 57),Z3601,(R u85 Z1112 85)⟩⟩,⟨⟨Z190,(R u62 Z1516 62),Z2444,Z4002⟩,⟨(R u15 Z781 15),Z1753,Z2700,Z4108⟩,⟨Z989,(R u101 Z1933 101),(R u121 Z3037 121),Z989⟩,⟨(R u85 Z1167 85),(R Z2164 u108 108),Z3694,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1227 120),(R u101 Z2316 101),Z3906⟩,⟨(R u74 (R u65 Z440 65) 74),Z1583,(R (R Z2562 u58 58) u178 178),Z4029⟩,⟨(R u21 (R u1 Z842 1) 21),Z1799,(R u120 Z2838 120),(R Z4140 u63 63)⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),Z3262,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u74 Z1331 74),Z2366,Z3949⟩,⟨(R u27 (R u15 Z524 15) 27),Z1643,(R (R Z2619 u59 59) u179 179),Z4067⟩,⟨Z906,(R (R Z1844 u44 44) u164 164),(R u120 Z2910 120),Z906⟩,⟨(R u21 Z1077 21),Z2048,Z3491,(R u21 Z1077 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1475 85),Z2409,Z3990⟩,⟨(R (R Z666 u69 69) u79 79),Z1712,(R u60 Z2667 60),Z4088⟩,⟨Z943,(R u101 Z1896 101),(R u121 Z2938 121),Z943⟩,⟨(R u21 Z1131 21),(R u57 Z2080 57),Z3639,(R u21 Z1131 21)⟩⟩,⟨⟨Z289,(R u62 Z1520 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4006⟩,⟨Z791,Z1760,(R u37 (R u21 Z2720 21) 37),Z4115⟩,⟨Z996,(R u101 Z1938 101),(R u62 (R u57 Z3112 57) 62),Z996⟩,⟨Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3773,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1194,(R Z2220 u108 108),Z3820⟩,⟨(R (R Z350 u69 69) u79 79),Z1538,(R Z2483 u108 108),Z4017⟩,⟨(R u76 Z815 76),Z1770,Z2753,(R Z4123 u63 63)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1959 37),(R u62 Z3178 62),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),(R u62 Z2335 62),Z3911⟩,⟨(R u74 Z495 74),Z1609,Z2589,Z4038⟩,⟨(R u85 (R u65 Z873 65) 85),Z1813,Z2850,Z4148⟩,⟨(R u85 Z1060 85),Z2016,(R u120 Z3310 120),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2379 u126 126),Z3954⟩,⟨(R u27 (R u15 Z531 15) 27),Z1657,Z2645,Z4072⟩,⟨Z923,Z1867,(R u57 Z2926 57),Z923⟩,⟨(R u21 Z1085 21),(R u120 Z2053 120),Z3517,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u62 Z1504 62),Z2420,Z3995⟩,⟨(R u15 Z730 15),Z1729,(R u120 Z2680 120),(R Z4101 u63 63)⟩,⟨(R u27 Z956 27),(R u37 Z1906 37),(R u121 Z2943 121),(R u27 Z956 27)⟩,⟨(R u21 Z1143 21),(R u121 Z2109 121),Z3661,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1213,(R u37 Z2278 37),Z3868⟩,⟨Z401,(R u27 Z1554 27),(R Z2487 u108 108),Z4022⟩,⟨Z819,Z1775,(R u120 Z2791 120),Z4127⟩,⟨Z1022,(R u37 Z1970 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1022⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),(R u62 Z2343 62),Z3941⟩,⟨(R u76 (R u74 Z499 74) 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2593,Z4042⟩,⟨Z896,Z1818,(R u120 Z2893 120),(R Z4161 u63 63)⟩,⟨(R u85 Z1065 85),Z2029,Z3322,(R u85 Z1065 85)⟩⟩,⟨⟨Z139,Z1431,Z2383,Z3981⟩,⟨(R u76 Z596 76),(R u37 (R u1 Z1672 1) 37),Z2650,Z4080⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u121 Z2930 121),Z929⟩,⟨(R u85 Z1108 85),(R u120 Z2057 120),Z3525,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1512,Z2435,Z3999⟩,⟨(R u15 Z743 15),Z1750,Z2689,Z4105⟩,⟨Z972,(R u37 Z1911 37),(R u121 Z2981 121),Z972⟩,⟨(R u85 Z1157 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3670,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1221 120),(R u101 Z2307 101),Z3901⟩,⟨(R u1 Z420 1),(R u15 Z1561 15),(R u121 Z2516 121),Z4026⟩,⟨(R Z827 u79 79),Z1791,Z2806,Z4134⟩,⟨Z1039,(R u101 Z1987 101),Z3259,Z1039⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2356,Z3946⟩,⟨(R u74 Z505 74),Z1637,(R (R Z2615 u59 59) u179 179),(R Z4049 u63 63)⟩,⟨Z901,(R (R Z1839 u44 44) u164 164),(R u120 Z2907 120),Z901⟩,⟨(R u85 Z1073 85),(R u120 Z2043 120),Z3351,(R u85 Z1073 85)⟩⟩,⟨⟨Z157,(R u21 Z1449 21),(R u15 Z2391 15),Z3987⟩,⟨(R (R u76 Z616 76) u108 108),(R u101 (R u65 Z1698 65) 101),(R u60 Z2661 60),Z4084⟩,⟨Z934,(R u101 Z1892 101),(R u121 Z2935 121),Z934⟩,⟨Z1128,(R u57 Z2070 57),Z3613,Z1128⟩⟩,⟨⟨Z284,Z1517,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4003⟩,⟨(R u15 Z785 15),Z1754,(R u37 (R u21 Z2710 21) 37),Z4109⟩,⟨Z990,(R u101 Z1934 101),(R u121 Z3039 121),Z990⟩,⟨(R u85 Z1168 85),Z2170,Z3756,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1228 120),Z2325,Z3907⟩,⟨(R u74 (R u65 Z441 65) 74),Z1588,(R (R Z2563 u58 58) u178 178),(R Z4033 u63 63)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1800,(R u120 Z2839 120),Z4141⟩,⟨(R u21 Z1048 21),(R u101 Z1998 101),Z3263,(R u21 Z1048 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1336,Z2368,Z3950⟩,⟨(R u15 Z525 15),Z1653,Z2641,Z4068⟩,⟨Z908,Z1845,(R u120 Z2911 120),Z908⟩,⟨(R u21 Z1078 21),(R u120 Z2049 120),Z3495,(R u21 Z1078 21)⟩⟩,⟨⟨Z174,(R u85 Z1487 85),Z2411,Z3991⟩,⟨Z671,Z1723,(R u120 Z2674 120),Z4090⟩,⟨(R u27 Z944 27),(R u101 Z1898 101),(R u121 Z2939 121),(R u27 Z944 27)⟩,⟨(R u21 Z1133 21),(R u121 Z2093 121),Z3641,(R u21 Z1133 21)⟩⟩,⟨⟨Z293,Z1521,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4007⟩,⟨Z792,Z1761,(R u101 (R u85 Z2736 85) 101),Z4116⟩,⟨Z1001,(R u101 Z1939 101),(R u121 Z3143 121),Z1001⟩,⟨Z1187,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3774,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,(R Z2221 u108 108),Z3825⟩,⟨(R (R Z352 u69 69) u79 79),Z1540,(R Z2484 u108 108),Z4019⟩,⟨(R u76 Z816 76),Z1771,(R u62 Z2770 62),Z4124⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1960 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 (R u27 Z1248 27) 57),Z2340,Z3912⟩,⟨(R u76 (R u74 Z496 74) 76),Z1620,Z2590,Z4039⟩,⟨(R u85 (R u65 Z875 65) 85),Z1814,(R u120 Z2888 120),Z4149⟩,⟨(R u85 Z1061 85),Z2020,Z3317,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2380 u126 126),Z3955⟩,⟨(R u27 Z532 27),Z1658,Z2646,Z4073⟩,⟨Z924,(R Z1868 u108 108),(R u57 Z2927 57),Z924⟩,⟨(R u85 Z1103 85),(R u120 Z2054 120),Z3519,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R u62 Z1507 62),Z2425,Z3996⟩,⟨(R u15 Z731 15),Z1732,Z2683,(R Z4102 u63 63)⟩,⟨Z959,(R u37 Z1907 37),(R u121 Z2944 121),Z959⟩,⟨(R u21 Z1144 21),Z2117,Z3663,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1215 120),(R u37 Z2287 37),Z3896⟩,⟨Z402,(R u15 Z1556 15),Z2488,Z4023⟩,⟨(R u76 Z820 76),Z1782,(R u120 Z2792 120),Z4128⟩,⟨Z1036,(R u37 Z1972 37),Z3247,Z1036⟩⟩,⟨⟨Z88,(R u121 Z1280 121),(R u62 Z2345 62),Z3942⟩,⟨(R u76 (R u74 Z500 74) 76),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z4043⟩,⟨Z897,Z1822,(R u120 Z2899 120),Z897⟩,⟨(R u85 Z1066 85),(R Z2034 u56 56),Z3325,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u76 Z1432 76),(R u15 Z2386 15),Z3982⟩,⟨(R u76 Z597 76),(R u37 (R u1 Z1677 1) 37),Z2651,Z4081⟩,⟨Z930,(R u101 Z1889 101),(R u121 Z2931 121),Z930⟩,⟨(R u85 Z1109 85),Z2059,Z3545,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u62 Z1513 62),Z2437,Z4000⟩,⟨Z777,Z1751,(R u120 Z2692 120),Z4106⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),(R u121 Z2982 121),(R Z983 u91 91)⟩,⟨(R u85 Z1158 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3689,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1223 120),(R u101 Z2310 101),Z3903⟩,⟨(R (R Z429 u10 10) u137 137),(R u27 (R u15 Z1565 15) 27),Z2541,Z4027⟩,⟨Z830,Z1796,(R (R Z2830 u56 56) u63 63),Z4135⟩,⟨Z1040,(R u101 Z1995 101),Z3260,Z1040⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2359,Z3947⟩,⟨(R u74 Z510 74),Z1640,(R (R Z2616 u59 59) u179 179),Z4065⟩,⟨Z903,(R (R Z1842 u44 44) u164 164),(R u120 Z2908 120),Z903⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2045 120),Z3359,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z160,(R u21 Z1452 21),(R u15 Z2395 15),Z3988⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),(R u60 Z2662 60),Z4085⟩,⟨Z936,(R u101 Z1894 101),(R u121 Z2936 121),Z936⟩,⟨Z1129,(R u57 Z2074 57),Z3632,Z1129⟩⟩,⟨⟨Z286,(R u62 Z1518 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4004⟩,⟨(R u15 Z786 15),Z1755,(R u37 (R u21 Z2716 21) 37),(R Z4113 u63 63)⟩,⟨Z992,(R u101 Z1936 101),Z3105,Z992⟩,⟨(R u85 Z1169 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3765,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1235,Z2329,Z3908⟩,⟨(R u76 (R u74 Z486 74) 76),(R (R Z1600 u79 79) u91 91),(R (R Z2565 u58 58) u178 178),Z4035⟩,⟨(R u21 (R u1 Z849 1) 21),Z1801,(R u120 Z2840 120),Z4142⟩,⟨(R u21 Z1049 21),(R u101 Z1999 101),(R u120 Z3298 120),(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1353 27),Z2370,Z3951⟩,⟨(R u27 Z528 27),Z1654,Z2642,Z4069⟩,⟨Z920,Z1854,(R u57 Z2923 57),Z920⟩,⟨(R u21 Z1080 21),Z2050,Z3496,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1496,Z2413,Z3992⟩,⟨Z721,Z1726,Z2676,Z4092⟩,⟨(R u27 Z945 27),(R u101 Z1901 101),(R u121 Z2940 121),(R u27 Z945 27)⟩,⟨(R u21 Z1140 21),(R u121 Z2096 121),Z3644,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1527,Z2475,Z4008⟩,⟨Z793,Z1762,(R u101 (R u85 Z2742 85) 101),Z4117⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z3144 121),(R (R Z1010 u28 28) u148 148)⟩,⟨Z1188,(R Z2217 u108 108),Z3810,Z1188⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
