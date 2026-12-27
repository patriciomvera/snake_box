import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 155655) (lf 99517816152213) (lf 8255168603) (lf 3195139)) (node (lf 7748434236364146507923) (lf 11732696719620923932718) (lf 436900847076114464) (lf 105562780467216)) (node (lf 12953329809) (lf 127008023044231) (lf 16712016103) (lf 14362001475)) (node (lf 7315267629) (lf 6510223377) (lf 2023651) (lf 7315267629))) (node (node (lf 9463472261) (lf 136902151184565) (lf 68725987057741) (lf 3326251)) (node (lf 46732801122309) (lf 35738154827808) (lf 15504023779) (lf 548899)) (node (lf 6778429477) (lf 1679555) (lf 13429720636300764741676) (lf 17046683715)) (node (lf 3288719399) (lf 102157552558725185994768402) (lf 2039929) (lf 3288719399))) (node (node (lf 13355786375) (lf 4362575931) (lf 1135028616763703500) (lf 3195211)) (node (lf 2147663892) (lf 581699) (lf 1044961022799544484) (lf 16644333688)) (node (lf 6912598055) (lf 14027432133) (lf 13503584176538449985582) (lf 136353804124246)) (node (lf 1450033) (lf 990910679573217476) (lf 16980599003) (lf 1450033))) (node (node (lf 927837190414786694) (lf 139101174472891) (lf 140202833862871) (lf 3195245)) (node (lf 12819112087) (lf 125908377247941) (lf 9076843046387410583718) (lf 138550545711156)) (node (lf 876591) (lf 7449862223) (lf 15906513073) (lf 15435915366)) (node (lf 434227) (lf 8191327264458147414166) (lf 1139548160517701820) (lf 434227)))) (node (node (node (lf 1335429) (lf 103915996881045) (lf 14832853203) (lf 3326211)) (node (lf 5704425491) (lf 140200686117039) (lf 123710025212065) (lf 117657408552976)) (node (lf 303139) (lf 5436399685) (lf 893035) (lf 15301640259)) (node (lf 11879686309) (lf 14027448465) (lf 2056403) (lf 11879686309))) (node (node (lf 10000375941) (lf 1531963) (lf 6241820749) (lf 3260721)) (node (lf 116558232961156) (lf 106115691389089) (lf 55531981545509) (lf 14228414548)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 15906676909) (lf 125358553464916)) (node (lf 7449468967) (lf 14698602707) (lf 136905708339416) (lf 7449468967))) (node (node (lf 13355901063) (lf 8389107771) (lf 53332690001999) (lf 3342667)) (node (lf 262164) (lf 1630403) (lf 61029808136231) (lf 17046986878)) (node (lf 3288653861) (lf 15906480325) (lf 17114718415) (lf 126458870415456)) (node (lf 3288702993) (lf 990910679573102740) (lf 16846119099) (lf 3288702993))) (node (node (lf 360314360616329228) (lf 139101174472877) (lf 17114603743) (lf 3162479)) (node (lf 999903581619536014) (lf 1026932878448541828) (lf 66527500755045) (lf 116561118134336)) (node (lf 1532077) (lf 14027448463) (lf 1071986469257216176) (lf 139653412798566)) (node (lf 417811) (lf 9076798001593970114710) (lf 69827176546398) (lf 417811)))) (node (node (node (lf 1597575) (lf 846776247694688404) (lf 53332555817045) (lf 3178789)) (node (lf 434197) (lf 1144019871287689390) (lf 1013431976714764496) (lf 15771762704)) (node (lf 1351843) (lf 6979977284) (lf 1941739) (lf 876611)) (node (lf 12684992677) (lf 15101206673) (lf 1728691) (lf 12684992677))) (node (node (lf 13221666949) (lf 4501284810151336230938) (lf 139103322218715) (lf 3350935)) (node (lf 188423) (lf 7121298999747529801888) (lf 468429893160960036) (lf 15033720928)) (node (lf 1026915284114751620) (lf 1053962173398220994) (lf 139104127590605) (lf 136353669906516)) (node (lf 11879702695) (lf 50583239802900) (lf 136904768684216) (lf 11879702695))) (node (node (lf 112159850864772) (lf 4362575917) (lf 69825364418639) (lf 3244383)) (node (lf 4093911067) (lf 5704884293) (lf 495453140528185382) (lf 116560312827956)) (node (lf 6979633188) (lf 15906480269) (lf 140203773452463) (lf 138553498501216)) (node (lf 12953460911) (lf 51682885648406) (lf 68727664902236) (lf 12953460911))) (node (node (lf 7674638256168252850316) (lf 1564735) (lf 140202699579599) (lf 3285391)) (node (lf 532513) (lf 6912860231) (lf 8121032807) (lf 126456722931776)) (node (lf 1925295) (lf 16040845519) (lf 1007715) (lf 16913358972)) (node (lf 1482805) (lf 136904298930389) (lf 1148555360443678942) (lf 1482805)))) (node (node (node (lf 1089541) (lf 4161159206) (lf 6241869909) (lf 3195179)) (node (lf 5704687637) (lf 35738221944865) (lf 1013431976446263456) (lf 12080021539)) (node (lf 1351717) (lf 745539) (lf 1941613) (lf 16643981379)) (node (lf 15906349229) (lf 6107603027) (lf 16712130775) (lf 15906349229))) (node (node (lf 4764917767) (lf 16845856923) (lf 139103322218701) (lf 3211591)) (node (lf 5838659591) (lf 869299194036617376) (lf 128108474179749) (lf 15436374118)) (node (lf 6912598055) (lf 7315529805) (lf 1957999) (lf 125358687682646)) (node (lf 16040452263) (lf 119311307530437) (lf 8389615675) (lf 16040452263))) (node (node (lf 11745239183) (lf 68723570810925) (lf 123710025195735) (lf 3342687)) (node (lf 6241296397) (lf 6778560517) (lf 131407143297191) (lf 126455917625396)) (node (lf 483373) (lf 7449747535) (lf 16040960209) (lf 15772450916)) (node (lf 11879686289) (lf 122610110881991) (lf 139105067180253) (lf 11879686289))) (node (node (lf 3422724115) (lf 8523358271) (lf 1843297) (lf 3187075)) (node (lf 4362346513) (lf 56630687883271) (lf 860261) (lf 138551351017536)) (node (lf 1417261) (lf 6510223439) (lf 811059) (lf 139654620758136)) (node (lf 29140413874196) (lf 136354476007636) (lf 1148553160883421374) (lf 29140413874196))))) (node (node (node (node (lf 9518817198302440767492) (lf 103916265447589) (lf 6376087579) (lf 3227907)) (node (lf 1220629) (lf 12953575611) (lf 53332622934048) (lf 9664225296)) (node (lf 15100813457) (lf 963883583311200390) (lf 16712016101) (lf 14362894422)) (node (lf 4094009381) (lf 12396644407632502292496) (lf 2023635) (lf 4094009381))) (node (node (lf 10000343173) (lf 12886417588) (lf 6510321741) (lf 3178801)) (node (lf 117110136283283) (lf 106115691421881) (lf 1876069) (lf 1335363)) (node (lf 6778298373) (lf 1794253) (lf 13429788191944845393964) (lf 17047249022)) (node (lf 4228259887) (lf 14430150867) (lf 136905775456441) (lf 4228259887))) (node (node (lf 11208351879) (lf 68723839311931) (lf 1826911) (lf 3244363)) (node (lf 2147663892) (lf 680003) (lf 1062975421309026468) (lf 16912449571)) (node (lf 6912532487) (lf 14832771277) (lf 17114718439) (lf 138552827412566)) (node (lf 4362477615) (lf 990910679573217428) (lf 16980598971) (lf 4362477615))) (node (node (lf 1187857) (lf 139100906021045) (lf 15101321431) (lf 3244397)) (node (lf 14966513807) (lf 117111747289221) (lf 9076870068535266164902) (lf 139650057355316)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 15638077617) (lf 15772467302)) (node (lf 3959857203) (lf 9076798002144061571222) (lf 139104060407996) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 846777897163571364) (lf 16846119067) (lf 3350935)) (node (lf 3556941843) (lf 17114341567) (lf 123709890961617) (lf 123154966773776)) (node (lf 319523) (lf 57179973926980) (lf 909419) (lf 15302418532)) (node (lf 12685025453) (lf 15101206733) (lf 2056371) (lf 12685025453))) (node (node (lf 11074117765) (lf 4228358203) (lf 8389369941) (lf 3326257)) (node (lf 1237015) (lf 106115691323553) (lf 59930162274341) (lf 14362001443)) (node (lf 125906229502117) (lf 1925327) (lf 16980484301) (lf 126458065109076)) (node (lf 4228243471) (lf 14430134419) (lf 136905708339384) (lf 4228243471))) (node (node (lf 13356032135) (lf 35738221977645) (lf 69825498701911) (lf 3178833)) (node (lf 6107389979) (lf 1728707) (lf 495453140528414790) (lf 105565196386356)) (node (lf 7046832165) (lf 13758931085) (lf 17114718383) (lf 15033262176)) (node (lf 4362477585) (lf 1761367) (lf 9372081034554964132026) (lf 4362477585))) (node (node (lf 6493974569610265067656) (lf 139100905971885) (lf 140202699612375) (lf 3211631)) (node (lf 999903581216882830) (lf 1026937276495052932) (lf 7047274597) (lf 117660629778496)) (node (lf 1925293) (lf 14966972615) (lf 130857723101360) (lf 16643981419)) (node (lf 12550840499) (lf 123709622509781) (lf 69827176546366) (lf 12550840499)))) (node (node (node (lf 1335443) (lf 846777897163456660) (lf 68725987057755) (lf 3227941)) (node (lf 696341) (lf 1581121) (lf 8302034753247350751392) (lf 136349106503696)) (node (lf 1368227) (lf 630851) (lf 1958123) (lf 1925187)) (node (lf 11611185293) (lf 1008921229322190992) (lf 1126035161941164210) (lf 11611185293))) (node (node (lf 13221798021) (lf 12819341499) (lf 139103053766869) (lf 3293509)) (node (lf 5838659591) (lf 869299194305118384) (lf 486445941139210276) (lf 15301640227)) (node (lf 1026919682161262724) (lf 1679437) (lf 139104127590573) (lf 138552693194836)) (node (lf 12819243183) (lf 46734747664404) (lf 2056315) (lf 12819243183))) (node (node (lf 112161729912964) (lf 68723839311917) (lf 12913153249393756520526) (lf 3277151)) (node (lf 4093911061) (lf 6778626117) (lf 131407277777095) (lf 117659824472116)) (node (lf 6979715110) (lf 1695823) (lf 131407143362735) (lf 139653010145376)) (node (lf 11879702673) (lf 47834259308566) (lf 68727664902204) (lf 11879702673))) (node (node (lf 7674638256168252850312) (lf 4362592315) (lf 14967038159) (lf 3309935)) (node (lf 794657) (lf 6912925767) (lf 860263) (lf 12885778496)) (node (lf 1532067) (lf 16040714383) (lf 1007699) (lf 17046683755)) (node (lf 33538661720085) (lf 123159866687700) (lf 1148555360443678910) (lf 33538661720085)))) (node (node (node (lf 2483200005) (lf 4161159190) (lf 8389369947) (lf 3244331)) (node (lf 3556941829) (lf 35738289143856) (lf 1013430876934635680) (lf 12080930868)) (node (lf 3557138469) (lf 876635) (lf 68726792429645) (lf 16644595832)) (node (lf 15906218125) (lf 5704933395) (lf 17114783975) (lf 15906218125))) (node (node (lf 4765048839) (lf 9224227824150620029082) (lf 139103053717709) (lf 3227975)) (node (lf 14429642899) (lf 869298094524989600) (lf 130307497435301) (lf 1335403)) (node (lf 319495) (lf 6241755205) (lf 69826438291535) (lf 126458199326806)) (node (lf 16040583343) (lf 121510599237829) (lf 8523833435) (lf 16040583343))) (node (node (lf 13892722831) (lf 8389107765) (lf 140202833862875) (lf 3195235)) (node (lf 6241624085) (lf 55531042086981) (lf 9076870068535266394310) (lf 12080472116)) (node (lf 876589) (lf 6375989319) (lf 16040960177) (lf 136354743648356)) (node (lf 12953460881) (lf 119311441649815) (lf 139105000063196) (lf 12953460881))) (node (node (lf 10134659219) (lf 69823350956079) (lf 53332690051153) (lf 3219847)) (node (lf 6509830161) (lf 98531217821735768159698950) (lf 991337) (lf 139650862661696)) (node (lf 3288703013) (lf 5436465169) (lf 679987) (lf 139654889193596)) (node (lf 32988905898004) (lf 1794139) (lf 9408965512754617893054) (lf 32988905898004))))) (node (node (node (node (lf 1106053) (lf 103916265447573) (lf 4501428942933745877018) (lf 3252619)) (node (lf 172051) (lf 140200686117051) (lf 53332622835744) (lf 13087408144)) (node (lf 15101075617) (lf 1035941177349128326) (lf 136355080093924) (lf 15033172035)) (node (lf 7315234853) (lf 15101206735) (lf 2023603) (lf 7315234853))) (node (node (lf 11074084997) (lf 16644513972) (lf 8389402717) (lf 3211569)) (node (lf 117110136283269) (lf 106115691421873) (lf 59930162520133) (lf 1597603)) (node (lf 55528357404677) (lf 1925325) (lf 16980484325) (lf 117661971955796)) (node (lf 7449485359) (lf 14698586323) (lf 136905775325369) (lf 7449485359))) (node (node (lf 13355835527) (lf 4094124085) (lf 53332690034775) (lf 3260747)) (node (lf 180244) (lf 811075) (lf 1062977070777794724) (lf 16912769148)) (node (lf 127005338427527) (lf 15906513101) (lf 16040911055) (lf 139652339056726)) (node (lf 3288719377) (lf 972894631594852500) (lf 17114816731) (lf 3288719377))) (node (node (lf 44533509529617) (lf 106115557138605) (lf 140202833862863) (lf 3309933)) (node (lf 855771900466610318) (lf 125908377182341) (lf 9076870067985174806694) (lf 12885450816)) (node (lf 1433773) (lf 14966989007) (lf 130857723298000) (lf 136354877866086)) (node (lf 3557187603) (lf 9076770979996205891734) (lf 2089087) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3244301)) (node (lf 46732801122323) (lf 17114325179) (lf 123709890896033) (lf 125353990062096)) (node (lf 417827) (lf 6979895364) (lf 876643) (lf 15435874371)) (node (lf 11879686285) (lf 123709085556881) (lf 1859795) (lf 11879686285))) (node (node (lf 13221601413) (lf 4094124083) (lf 8389369933) (lf 3211583)) (node (lf 188435) (lf 106115557171377) (lf 486445941139456068) (lf 14362632278)) (node (lf 125906229436549) (lf 1794243) (lf 16980484269) (lf 14227955796)) (node (lf 7449600047) (lf 1744981) (lf 136905708208312) (lf 7449600047))) (node (node (lf 9195012228) (lf 4362575925) (lf 69825498701903) (lf 3277139)) (node (lf 14698111123) (lf 1859779) (lf 495453140528414758) (lf 12080144436)) (node (lf 3221536804) (lf 15906611405) (lf 16040714415) (lf 15772418144)) (node (lf 11215908654132681342992) (lf 52232641372183) (lf 2072701) (lf 11215908654132681342992))) (node (node (lf 7674566190327676371080) (lf 864795044787683500) (lf 14967070935) (lf 3244399)) (node (lf 1318945) (lf 1630279) (lf 7047274597) (lf 123158187999296)) (node (lf 1433763) (lf 16040714439) (lf 130857454665904) (lf 16644923512)) (node (lf 12148170899) (lf 136903762043093) (lf 69827176415294) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 3422871575) (lf 6510321755) (lf 3309861)) (node (lf 3556941829) (lf 35738356260913) (lf 1013431976714764448) (lf 138548129792016)) (node (lf 1466531) (lf 745549) (lf 1925347) (lf 1597547)) (node (lf 15906218149) (lf 1728595) (lf 17114800375) (lf 15906218149))) (node (node (lf 1105927) (lf 12819325083) (lf 123709890928845) (lf 3342661)) (node (lf 712727) (lf 869299194305118368) (lf 130307766132933) (lf 15302156388)) (node (lf 1368103) (lf 5436448837) (lf 130307497500845) (lf 139652204838996)) (node (lf 12819226791) (lf 414377900465750036) (lf 8523849851) (lf 12819226791))) (node (node (lf 1216014783430647814) (lf 8389140541) (lf 12913288357932669026382) (lf 3293535)) (node (lf 6241394709) (lf 6778691653) (lf 128108608413863) (lf 123157382692916)) (node (lf 6979715108) (lf 5436465223) (lf 9372022478413690945710) (lf 126459138850916)) (node (lf 106114751766673) (lf 51682885550102) (lf 68727664771132) (lf 106114751766673))) (node (node (lf 7674638256168252833928) (lf 69823350956091) (lf 17114587351) (lf 3342703)) (node (lf 4362346513) (lf 5839052807) (lf 8121032805) (lf 15772155968)) (node (lf 1925307) (lf 8781650092566125265038) (lf 1007667) (lf 17047576702)) (node (lf 32988906012708) (lf 136354006221012) (lf 1148555360443547838) (lf 32988906012708)))) (node (node (node (lf 4630683653) (lf 3355754518) (lf 68725987057749) (lf 3260715)) (node (lf 5704425477) (lf 35738289143840) (lf 6913040483) (lf 12885426211)) (node (lf 6778363941) (lf 12175328519692063703106) (lf 68726792429613) (lf 16912449603)) (node (lf 8707709976289488437388) (lf 6107619411) (lf 17114783959) (lf 8707709976289488437388))) (node (node (lf 9597689991) (lf 1548349) (lf 1008927827197329612) (lf 3342663)) (node (lf 14429642887) (lf 1597507) (lf 1062977070778040516) (lf 1925283)) (node (lf 843815) (lf 7315497029) (lf 69826438291503) (lf 14362173526)) (node (lf 16040452239) (lf 121510599237781) (lf 8523833403) (lf 16040452239))) (node (node (lf 113811198713999) (lf 8389107757) (lf 15101321435) (lf 3342691)) (node (lf 414364153214615564) (lf 55531042021381) (lf 9076870068535266394278) (lf 15772057652)) (node (lf 385059) (lf 7449731143) (lf 16040730801) (lf 138553766936676)) (node (lf 864788446912544912) (lf 135804250415255) (lf 139105000063164) (lf 864788446912544912))) (node (node (lf 10403094675) (lf 8523341883) (lf 53332690051105) (lf 10939924496)) (node (lf 6510092321) (lf 127008023109831) (lf 15638257893) (lf 14227767363)) (node (lf 4094042157) (lf 6510223437) (lf 67076786634802) (lf 4094042157)) (node (lf 101716973740197) (lf 6376104027) (lf 3162371) (lf 101716973740197))))) (node (node (node (node (lf 1204357) (lf 101716973625493) (lf 14967087323) (lf 3293443)) (node (lf 3556941843) (lf 12953575599) (lf 53332488618016) (lf 116557896908816)) (node (lf 123708011454609) (lf 1035945575395639430) (lf 1925227) (lf 15033983072)) (node (lf 7315365933) (lf 123709085573265) (lf 2056419) (lf 7315365933))) (node (node (lf 13221568645) (lf 16644571321) (lf 68725718556749) (lf 3244337)) (node (lf 98966046916740) (lf 106115691389105) (lf 59930162520101) (lf 14227767331)) (node (lf 55528894275589) (lf 1695939) (lf 15906676941) (lf 123159530176596)) (node (lf 3154436111) (lf 14295916691) (lf 136904835801273) (lf 3154436111))) (node (node (lf 11208417415) (lf 68723570860085) (lf 69825498701915) (lf 3293515)) (node (lf 262166) (lf 1614019) (lf 1892455) (lf 17046683683)) (node (lf 95668720124038) (lf 14832738501) (lf 16040911023) (lf 125359358771296)) (node (lf 4362477613) (lf 990909030104334484) (lf 17114816699) (lf 4362477613))) (node (node (lf 360305563516649484) (lf 139101174472885) (lf 15101321423) (lf 3342701)) (node (lf 999887088542466190) (lf 954875284410613892) (lf 1908841) (lf 13087801408)) (node (lf 1417379) (lf 16040730831) (lf 130857723297968) (lf 138553901154406)) (node (lf 483379) (lf 9076798002144061472918) (lf 69826438225983) (lf 483379)))) (node (node (node (lf 1335431) (lf 828761849185206420) (lf 1810525) (lf 3211535)) (node (lf 172037) (lf 17114325167) (lf 123709622460577) (lf 126453501706256)) (node (lf 811043) (lf 6979977286) (lf 1007723) (lf 15436636262)) (node (lf 15906250925) (lf 14027432081) (lf 1859763) (lf 15906250925))) (node (node (lf 11074183301) (lf 8254890043) (lf 123709890978005) (lf 3277119)) (node (lf 5838659603) (lf 106115557171361) (lf 486445941139456036) (lf 15033172003)) (node (lf 810742502000967812) (lf 1925339) (lf 15906480301) (lf 15772319828)) (node (lf 4058562945784431820814) (lf 50583239802948) (lf 1121531562716496056) (lf 4058562945784431820814))) (node (node (lf 9887797121270329483268) (lf 68723839311925) (lf 69825364451415) (lf 3211615)) (node (lf 119859250946194) (lf 1613893) (lf 468430992672604198) (lf 13087703092)) (node (lf 57177826181156) (lf 14832738445) (lf 140203773452495) (lf 136354475212896)) (node (lf 106114751783057) (lf 51682885648454) (lf 68726792364093) (lf 106114751783057))) (node (node (lf 7674638247921714299016) (lf 1135012671898730668) (lf 17114587355) (lf 3260783)) (node (lf 270353) (lf 5839118407) (lf 8121032807) (lf 125357211287616)) (node (lf 1532079) (lf 13893165199) (lf 129757943038128) (lf 16912449643)) (node (lf 837768498751226002) (lf 136904298930391) (lf 69826371108926) (lf 837768498751226002)))) (node (node (node (lf 873787397950718084) (lf 4228177943) (lf 68725718605909) (lf 3162411)) (node (lf 5704425477) (lf 35738356162593) (lf 1013431976714698912) (lf 139647641436176)) (node (lf 1859747) (lf 647235) (lf 2056427) (lf 1925315)) (node (lf 12684992653) (lf 5839167571) (lf 16712130791) (lf 12684992653))) (node (node (lf 2617434119) (lf 12550824091) (lf 139103322218709) (lf 3162439)) (node (lf 5838659603) (lf 869299194305052832) (lf 130307766132901) (lf 15435874339)) (node (lf 385063) (lf 6241787981) (lf 9298226494919463764140) (lf 123159664394326)) (node (lf 11745419407) (lf 50583239688212) (lf 8389615707) (lf 11745419407))) (node (node (lf 9731956871) (lf 4094074925) (lf 12913288357382577635406) (lf 3318163)) (node (lf 4093812749) (lf 5704818693) (lf 127008828350631) (lf 125356405981236)) (node (lf 385069) (lf 6376005711) (lf 16040960233) (lf 15301697636)) (node (lf 12953460909) (lf 119311441748167) (lf 68726725247036) (lf 12953460909))) (node (node (lf 1543675923) (lf 4362592303) (lf 17114587343) (lf 3252619)) (node (lf 6510092321) (lf 6912794631) (lf 8121032805) (lf 136352327729216)) (node (lf 1053944579064430754) (lf 1712209) (lf 811091) (lf 138555109113976)) (node (lf 32988906012692) (lf 136354476007638) (lf 1148555359906676926) (lf 32988906012692)))) (node (node (node (lf 4630814725) (lf 4161060886) (lf 6510321749) (lf 3309867)) (node (lf 5704687637) (lf 35738289045536) (lf 106993846205060452603936802) (lf 12886237248)) (node (lf 3557072901) (lf 1695949) (lf 59930162339885) (lf 16913031292)) (node (lf 1433647) (lf 5839151123) (lf 16577781975) (lf 1433647))) (node (node (lf 10134560903) (lf 35738222026805) (lf 1135030266232520908) (lf 3162443)) (node (lf 2214780949) (lf 565315) (lf 1062977070778040484) (lf 16643981347)) (node (lf 6912532487) (lf 7315628109) (lf 13503516619794991923246) (lf 15772336214)) (node (lf 8781505959783715618958) (lf 121510330671253) (lf 17114833147) (lf 8781505959783715618958))) (node (node (lf 13892968591) (lf 106115557187765) (lf 123710025162959) (lf 3178861)) (node (lf 10805797015) (lf 97926681115943859833552900) (lf 8781695141208057757862) (lf 136351522422836)) (node (lf 483375) (lf 5302181903) (lf 15906709713) (lf 139653278580836)) (node (lf 1466419) (lf 9076798002144061571270) (lf 139104999932092) (lf 1466419))) (node (node (lf 14161191059) (lf 8523341871) (lf 53332622934096) (lf 98965710602256)) (node (lf 53330676293649) (lf 118211393151111) (lf 136904835916005) (lf 14228676692)) (node (lf 3288702989) (lf 53331750395921) (lf 2056439) (lf 3288702989)) (node (lf 103915996995749) (lf 6376087635) (lf 3187075) (lf 103915996995749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17b23bec2f3079d 0xe5c1e8477f8b6a 0x17442b983ae8f03 0xa1414481768f07) (w 0xa262b985ec850b 0x7843c2c09903ed 0x167423883de8f0f 0x133c2bc821c8f13)) (q (w 0x1e3617983d48f17 0x58c13f81370431 0xc30186050c36 0x1e4605a80c28f1f) (w 0x1e4e2c185890be1 0xf0c292803105d1 0xe942e085db0782 0x1e5e2ba821a8f2b))) (q (q (w 0x1e66233845d0661 0xf0a3cdc57b07a1 0x86a3cec5db0b12 0x16fc2ed479f83c2) (w 0x1e8e1cb83b08f43 0xf9a3d2c59d07c5 0x7da1f0c3e10b06 0x1e9e12683e78122)) (q (w 0x1ea637085250dad 0x1eae39985250e51 0x1be23d6c57f0bb5 0x5da3d7c751020a) (w 0x132a3d8c283050e 0x16fc2ef47b3893a 0x1d3c08286f68f6b 0x1ee629287a08f6f)))) (q (q (q (w 0x1eee37c86fb0dde 0x1ed23dec67b0c81 0xa3c0bb47bf84ce 0xe8c23a87a48f83) (w 0x1f0e36986d10dc6 0x12c23e2c28b0be9 0x118c1f147c78aee 0x1f2e2b985e88f93)) (q (w 0x17b23e6c5bf0bb9 0x161410647cf84f2 0x6ac0d382188fa3 0x6ae0f081f8834f) (w 0x1f4e2ca85990e89 0x17723eac5250bc5 0x4d410c47d78b16 0x187c32b86468fb3))) (q (q (w 0x16b23edc163063a 0x99c2ef47dd8b32 0x58c30586208fbf 0x1f862bc84b08c43) (w 0x5da3f1c5c302ed 0x1c6c00b47e58312 0x14ac2f1471b8d82 0x1fa622584848fcf)) (q (w 0x178a3f5c5950b55 0x118c1f047ed8a32 0x1fc62dd85ec8fdf 0x10323f9c5250ac9) (w 0x10e424847f58b82 0x1fe62bd83b28fef 0x16b230fc61f02c5 0x5bc0f747fb8b2a))))) (q (q (q (q (w 0x1ff60898221028e 0x17523ffc24d03ed 0x7da400c42504b6 0x16d42ea480383c2) (w 0x201e13c829e900b 0x164a404c2790431 0x15d42ea480b8b92 0x203e2bd81f6901b)) (q (w 0xf3a408c2710431 0x1ef433548138896 0x205e29f8815863a 0x121240cc5750f9d) (w 0x16fc2f8481b81fe 0x207e0d8856c903b 0x186c410c6770c05 0x9ac0bb48238006))) (q (q (w 0x2084321482584c6 0x7d2410c31d0006 0x15c4257482783c2 0x20ae16a83ae9053) (w 0x12c2416c1e10431 0x8d4148482f8242 0x1822148c0e901ce 0x14642e846098c16)) (q (w 0xebc2bb84ac8c17 0x20ce2da860a9063 0x164a41ac5770765 0x14642b348378b82) (w 0x20ee1bb856c9073 0x86241cc8390ba1 0x704150483d8aea 0x210612785d4907f)))) (q (q (q (w 0x120a421c4750be1 0x211e365884581fa 0x51a424c2d50ddd 0x63c2b2484b836a) (w 0xf642d4484d8ada 0x16a2428c5f9109f 0x44c0a3485387da 0xc0a42bc04b10ab)) (q (w 0x6d442b485986d6 0x21760d8814690b7 0xb2442d88590bf1 0x13642cb83cb0096) (w 0x44c425885090b3 0x171c0bb484b8096 0x21342f881b110a3 0xc0c1b1836b0ada))) (q (q (w 0xb2442c884b0e7e 0x135402581130b2e 0x207c42a484b89b2 0x216605a83d4903f) (w 0xd8c2b6485b8896 0x6c4430c30310bf 0x12c08982c9028e 0x2186164886090c7)) (q (w 0x219626a84d910c5 0x2022433c0910191 0x102c2c9886983be 0x159c1a2833101d6) (w 0x6dc0da81b10ada 0x1cbc09a8113028e 0x135402585970592 0x1b42435c4d709b2)))))) (q (q (q (q (q (w 0x21ac37482211002 0xf641ed87350b6a 0x219417e885307ae 0x200626a85970b52) (w 0x2002432c46d07c5 0x2ac06348019096 0x21b627c815090d7 0x13542cb88010b55)) (q (w 0x21be2da85d09003 0xec2305c60b097d 0x180c00148718ae6 0x182c3af46038c0a) (w 0xec2302c1190242 0x7e2305c0990af6 0x21c404c860b0c0a 0x212c20e84d709aa))) (q (q (w 0xeda302c8010132 0x6c441c460b85aa 0x136426a804b10aa 0x21c61c985649073) (w 0x181420e85b51071 0x6c415b46059002 0xddc2b24839836a 0x172c205808090e7)) (q (w 0x81c0968593002e 0x7f60b8816f03fa 0x164c2e5840b01d5 0x88c09780070ffa) (w 0x5c40db81b503fa 0x44c0a3816502de 0x14da205c5ab0b9a 0x1ff62b3856d068a)))) (q (q (q (w 0x13e418648758362 0x51c0b2887490ef 0x21da43ac1130eb2 0x21d62e6887505aa) (w 0x174428c840b097d 0xb3c3c1440b8b6a 0x7f425f84c10a32 0x44c20586e3028e)) (q (w 0xf641ed841d0b9a 0xb242d483f307ae 0xeb426b84790b2e 0x212c400860510ea) (w 0xbb402584d509b2 0x102e16a830c83fb 0x13542cb81fd0b55 0x1816055821e83fb))) (q (q (w 0x1b5a400c3a91015 0xbb443b480b85aa 0x21e6310867490eb 0x174243dc0ab0185) (w 0x2640d5487d867a 0x208e411816290ff 0x7da440c5b30ba1 0x210412780990aea)) (q (w 0x186e30d81629083 0x1742441c5790431 0x15c425648858aea 0x190e321831c910f) (w 0x1752444c25f02ed 0x222e1d785738ae6 0x3cc2438377103d 0x136426a841f0096))))) (q (q (q (q (w 0x223629284be903f 0x832447c0250099 0x2640fc48918322 0x225607e84849127) (w 0x12fa44bc1df0421 0x24c1db48998a66 0x22762ba85ec9137 0x17f4001489f9012)) (q (w 0x2d41e945fd8bfe 0x228620f84828bff 0x17fa451c0f30905 0x145c42848a5872e) (w 0x229e04983b090a3 0x22a62e2846f0bf5 0x30a455c0b1018d 0x16fc2f948ad8106))) (q (q (w 0x2176089885c915f 0x218e37483ed10c5 0x20da458c2c90605 0x159c295833110d2) (w 0x22c442983d70e6a 0x12c09a82c910be 0x16a440f84d709b2 0x22bc43184d50b2e)) (q (w 0x13640b881b50362 0x13542cb85a9103e 0x14fc13a887887af 0x135e2f485ed035a) (w 0x12c08983d7028d 0xf5e0f0821c828f 0x21862d483ed10c1 0x1eac431c12110d9)))) (q (q (q (w 0x217443086d10ace 0x165c2d581470442 0x136426a804b026a 0x8720a3c5cd103e) (w 0x130226cc3d30af6 0x112c241486185ca 0x21b60fe873290d3 0x21b243cc0950191)) (q (w 0x136240fc147103e 0xe0424244d9816a 0x22ce079886690db 0x17ea40dc3811035) (w 0x4d426c48b5851a 0xbb417e81fd0e86 0x214c1814147828e 0x135440f81470592))) (q (q (w 0x83a0a3c5970096 0x96c3c241fd83be 0x1e1603e80e68607 0xf8a40fc41d0ba9) (w 0x8dc2c948b78746 0x72c15042378472 0xc743de864e8473 0x22d245cc4570f7b)) (q (w 0x6dc03048b58b8e 0x2226132888880c3 0x22ee20780ed092d 0x1cd245ec4690be1) (w 0x165c2d448bf914a 0xfc445f87449183 0x1d4c17688c107de 0x135626a81471096))))))) (q (q (q (q (q (q (w 0x12fa425c11903f5 0xf1245fc4c10692 0x3c415048c38746 0x1752463c255118b) (w 0x15e425748c98856 0x10ac3d148cb83f2 0x15b41a285668f47 0x233e1f685ae919b)) (q (w 0x23461e985770995 0xae415a81cf1111 0x1e8e04987a291a7 0x16142ee84b70415) (w 0x12de2d885ad0afe 0x1f7246ac5030b55 0x62410547dd87de 0x235e0c785dd0b16))) (q (q (w 0xec246cc1d10571 0xfc42d648db8856 0x237e28085aa91bb 0x128427048e18b2e) (w 0xf7a471c59709fe 0x11641ef48e588be 0x1dc444448e78752 0x11a42fa48e984ce)) (q (w 0x23b60eb82ba91d7 0x2322477c8490765 0x4c410548c98b6a 0x1f6a478c16903d6) (w 0x133a479c53b0a7a 0x14042d848f58aee 0x23b613288ec91ef 0x1e6636786dd0f31)))) (q (q (q (w 0xad415d81d70f61 0xe5c40583b291f3 0x23f61c2849891f7 0x126247fc4630931) (w 0x1392480c38508be 0x6c415c490385da 0x241613288890f62 0xad415d81d50f61)) (q (w 0x73c02c81be920f 0x99444489050f62 0xbb427041bf920e 0xfac45b4905826a) (w 0x242629285dc916f 0x84c0f581b30fc9 0x17ca3f2c2bb041a 0xa1446c490b8b0e))) (q (q (w 0x24362a185f091b3 0x14a487c3450935 0x1824001491186a2 0x244e2cd84dc8c13) (w 0x138248ac46107c1 0x245e25084fd0b3e 0x83a48cc49d0999 0x11843d248919122)) (q (w 0x246e29284c28f4b 0xbcc48ec49d099d 0x2486179830c923f 0x17ca491c05b06e9) (w 0x1ec415c492590a2 0x10dc1e14927820a 0x9a413081769253 0x24b625084da9257))))) (q (q (q (q (w 0x2142497c5b50bd5 0x24c62fc85f50a96 0x17d2499c2550ecd 0x16cc10d893584e2) (w 0x1f0449849378aea 0x1f062cd8543116a 0x176c45ac5870985 0x5dc14685f49273)) (q (w 0x14442ee493b90a2 0xad410687e50b16 0x15fc2fc47e584ce 0x64c09845f78bee) (w 0x10c030402b8056 0xae088802a80c3 0x172a0f7c11503dd 0x144c2aa45cb8a2e))) (q (q (w 0xc1616483048aab 0xba2173c2c705cd 0xb1c17542e9858e 0xc1e164830685d7) (w 0x4c229bc5110a6d 0x44409741318222 0x4ce0888132825f 0x233a2fcc59910a5)) (q (w 0x142429148538b32 0x148628485208a47 0xb7a1d0c2c30741 0xb0417d42df857e) (w 0x1506285854085f7 0x127a29fc50b0a7d 0x424094449f8a1a 0x233e275891e8253)))) (q (q (q (w 0x23c246bc26b11ad 0x40448348f182e6 0x1e561968794920f 0x6fa479c50b11e5) (w 0x4243c741bf8202 0x181e30380028f1f 0x58a001c6010005 0x18640b146018c2e)) (q (w 0x58e30e81628c2f 0xc7230cc63f0639 0x191418e461d8c82 0x1906323831c8c7f) (w 0xe8218ec6490639 0x197424f43a18c9a 0x127e32d849e8c8b 0x19a231bc6790c6d))) (q (q (w 0x19e430046478cf2 0x186633c86188c03 0xa324c67b0cc1 0x19ec30b40038cf6) (w 0x187633d861c8c2f 0x184a24fc67b093d 0x19dc31d46138cee 0x1936338866e8c77)) (q (w 0x58a314c6710c51 0x19c431f41638ce2 0x18ce32b86328c7f 0x181a32ac6570ca9) (w 0x195c32046078cae 0x18ae318862a8c83 0x5a318c717002d 0xb2c00b4327864e)))))) (q (q (q (q (q (w 0xb1e16380168597 0x5a32bc715002d 0xb2400b42bd857a 0xb3616680168593) (w 0x5a190c321002d 0x1c2c00b432d865a 0x197637f80168cb7 0x5a330c6e7002d)) (q (w 0x1c8c00b46698e3e 0x19c638180168cdf 0x5a33bc70f002d 0x1b3c00b46798e0e) (w 0x5e34280168cf7 0xcc200ac0150661 0x2c19846858d4a 0x4600883308017))) (q (q (w 0x18c2198c6bd0d09 0x1aec32b46318d7a 0xaf635182bc8caf 0x1912166c1170599) (w 0x43c24f4645821e 0x196e35a865a893f 0x198232ec6a90cb9 0x1b1433446618d3e)) (q (w 0x19be364866e8cd3 0x19da338c6ad0ce1 0x1ac433c46778d72 0x19ee34d867a8cf3) (w 0x1e5200bc67d002d 0x484465467d8646 0x4400582ca8d0b 0x1a961d387930a92)))) (q (q (q (w 0x7d235ec1210965 0x208a367c1210fc2 0x7dc08f81e503c6 0x5438d46e783f6) (w 0x1bfe3b6800b0022 0x1c0e22d84650021 0x171c448826f0419 0xcf43ed47078b16)) (q (w 0x12bc25885090302 0x1c3e17986d88e17 0xf541cf82f50c05 0xb543af471587a2) (w 0x1c7e27a87288e2f 0x1194391c3850921 0x1f8627a86d68f2b 0x86a465c2cf078d))) (q (q (w 0x8f4150491f83be 0x24fe017820a927b 0x2082478c8f103d6 0x226a4a0c39b0732) (w 0x24c0644943883e 0x1fe63fc81f6928b 0x178c2ef818f0fc5 0x16641f685ac831f)) (q (w 0x4e409f88228fc7 0x25262df85f4928f 0x83401781950261 0x178c2ef858b0416) (w 0x7ac478820c9297 0x7540e7817691e3 0x2536056860283ab 0x1fc24a7c13d0999))))) (q (q (q (q (w 0x23c06447f1888e 0x254e09e891892a3 0x2556063821702a5 0x208a410c0ad1041) (w 0x54410c812303ce 0x42c084814e9047 0xeac05d808092af 0x2566080868c8103)) (q (w 0x20c05f891f0421 0x256e0588608923f 0x32406380970112 0x2b404480c292bb) (w 0x79c056821a92bf 0x4ec09b86210c12 0x5540a98123023a 0x2b40f4821a92c3))) (q (q (w 0x259604183b292c7 0x10444b3c4470905 0x167423a89488823 0x25ae2ce894892d3) (w 0x86a4b6c40f0905 0x170c2ef496f8af6 0x25ce145896a92e3 0x10544b3497588ea)) (q (w 0x25de1a5805292cf 0x30a4bcc03305d1 0x25e24bdc0ad010a 0x4f4267497d8692) (w 0xf0a4c0c49d12ff 0x2143034983814a 0x4400a8660930b 0x2ac1f149878016)))) (q (q (q (w 0x262e16a83109313 0x19ba4c6c13b0439 0x263e3ba800b0022 0xada4c8c40f0761) (w 0x12bc35949938516 0x25324cac109021e 0x23c4ad494d8162 0x256e064897b018e)) (q (w 0x8ac14081630c5d 0x18be28785d082c7 0x265e2ea85b71171 0x9244ccc5b90ba9) (w 0x2ec05e871a9337 0x68c0d285ea933b 0xb0c15f83ae933f 0x17ac29c856a9343))) (q (q (w 0x56c0b081cc9347 0x58604180c882b7 0x5424d2c2270425 0x18924d3c0c7006e) (w 0xce40e685230c92 0x197c29146498302 0x60419c89a98c32 0xe6441549ab8a12)) (q (w 0x120c1ab89a11356 0xb5441849ad890e 0x26b607989ad135f 0xada4d4c5091351) (w 0xbb418749b18f62 0x26d60c089a89367 0x267a4dbc11902a1 0x20f60d181a1107a)))))))) (q (q (q (q (q (q (q (w 0x54424e803b05f5 0x7340ac817b0e16 0x18743128639107a 0x188a0acc35b088e) (w 0x12ca385c1cd0c02 0x186432549b9803a 0x192e13e82188c33 0x12cc2bc81490431)) (q (w 0x60429149bb895a 0x192e0f3864a937b 0x197c25886010292 0x148c35082bf058a) (w 0x3224dfc5091352 0x188c0e649c1803a 0xafc16c817b0bfa 0x21da311c4ad095e))) (q (q (w 0xc740ac860905b2 0x2c4311850d058a 0xd5c06480c700ee 0x56641e8649088e) (w 0x19244ca862386fa 0x270e1c08293107a 0x1c840a881230c11 0x1f340ae81a10cce)) (q (w 0x14640c086490a46 0xafc43b49c58526 0x18a40ad49c78582 0x56e22b88b90ca6) (w 0x12bc2be8119112d 0x5fc0be80dc8c53 0x12a40a881a1039a 0x5fe16c80030c4a)))) (q (q (q (w 0x48c17d86090c79 0x12740bf84b310ee 0xffc20184010c52 0x27144ca89c702b6) (w 0x31c04180770162 0x99c14983570192 0x121c4e1838106fa 0x1434257415b8906)) (q (w 0x182408c831d02ff 0x26ec11e82d9134a 0x26540ac8279053a 0x26ac04180770162) (w 0xdf44e380c9018e 0x256a0acc44706ae 0x4342be49c38d3a 0x21dc16c84a50bfa))) (q (q (w 0x70c2a0895305f6 0x100431b86471386 0x26a432f866707fe 0x271c1ab81810a46) (w 0x31c05880c900ee 0x150c4a986f0894b 0x1bec2ce881d0a72 0x12b416c80028c6f)) (q (w 0x22e422b850d0c9e 0x181c120861e8c8f 0x12cc10b82d9053a 0x187a4e1c07702a2) (w 0x208c30389c584e6 0xc6c4e181490246 0x18dc0e181c70c8e 0x1dc05884a5132a))))) (q (q (q (q (w 0xdf44e380c9018e 0x110c0ad838102b2 0x3cc243848306ae 0x56e1c0862282b3) (w 0x17aa252c6c30526 0x256c18e46238a7e 0x9e44dd83351387 0x111c4d584a50df2)) (q (w 0x1c74361876f06ae 0x26ee2bc84ce894b 0x40449882651325 0x7041c086950516) (w 0x8c24e4c59d0d8a 0x187c13981e70482 0x100443b82d90c0e 0xfa445c82ed0806))) (q (q (w 0x31c03b80ab0162 0x70c0e3837d0192 0x1dec2ce89c90df2 0x1c7439983a3094a) (w 0xd5c0ac876f0d86 0x3cc24384830886 0x18ac18e4159935a 0x5f4284851b039a)) (q (w 0x111c22685d1133e 0x15f2200c5b5100a 0x1c44162870b045a 0x267c0be82c30d42) (w 0x10062da88050802 0x862252c12302a1 0x1424317462b8346 0x70414a89a28c5f)))) (q (q (q (w 0x4240a846a18b6a 0xe0420047118216 0x20142e885190d42 0x100624383770b6a) (w 0x1474350c17d0bad 0x146c16d8830935b 0x266612189989393 0x26b4317899b0e15)) (q (w 0x273617d88769397 0x2c44a986090c7a 0x54405681230956 0x22e42db85d1018e) (w 0x264a4e7c3570c5e 0x1c8444489d18202 0x1a8c38986e50d06 0x1742341c487139e))) (q (q (w 0x221e28d8335110e 0x67c0d281a10d05 0x121c44381c11396 0x1752341c71101e6) (w 0x1f6c2db89cf84aa 0x221c1ab862f138e 0x1c444e9c999090e 0x3cc4d686830386)) (q (w 0x3cc24384010702 0x11d437d415982b2 0x26b608c89a48d07 0x133a0acc1591145) (w 0x22ac00149d58072 0x1d9a4ebc1cd0c4a 0x1be24ecc5f70a86 0x25c06446378c6e)))))) (q (q (q (q (q (w 0x277624e84ae93b7 0x277e1ad83610995 0x32406380770c11 0xdc4ea49e18246) (w 0x278e23a85f493ab 0x7340d188970431 0x52409186030c4e 0x1dea313c11902f6)) (q (w 0x4044d8489788ea 0x26c636487750d2e 0x5760ae86491329 0x12b24f2c5430ad9) (w 0x48c4dc49e7893a 0x27a61bc86429373 0x27ae19d833f0965 0x189405880ad0005))) (q (q (w 0x5ec09181cd018e 0x208406349ed8212 0x12bc259850d1382 0x269c4f589b5132a) (w 0x27be06c80669043 0x2b4001860f00aa 0x27b406380c90162 0x113441081090246)) (q (w 0x15623e847b07fa 0x17a433683590a7d 0x2b42b889c10c06 0x277425784b3134e) (w 0x19240ae89ed018e 0x5762428381107a 0x177a02ac83d00a9 0x99c23ec2110b16)))) (q (q (q (w 0x56402a815c8c1f 0x99c3f6405581e6 0x1c74372815d895a 0x103c02a82bf058a) (w 0xcfc4da405582b2 0x9d433586228c93 0x15c428687db0c3a 0x18764f584af13ba)) (q (w 0x2024041822703f9 0x187408c81490192 0xff42268649132a 0x70c07e829302b2) (w 0x199a0fec055038e 0x187628489bd0c42 0x188e287850b0bd1 0x9d420a83790fb5))) (q (q (w 0x20c4d2823d053a 0xa4c08c81090192 0x121419b81c70386 0x1fc2410c62301fa) (w 0x192630e864904ea 0x12bc4ee857109ad 0x12ba324c6230c92 0x17a413a85710c3a)) (q (w 0xcdc32483590bde 0x42c08688088c3b 0x1214410861d0c93 0x70c07e815903fa) (w 0x17b20fec055038e 0x12b230ec2750b7a 0xb141898319137e 0x71c0fe8317057e))))) (q (q (q (q (w 0x1dca02ac0550386 0x7f63b786f30f7e 0x32403b89ef13ad 0xcfc2564313818e) (w 0x1054211831c862f 0x31c05680b10c12 0x20862a185f68633 0x26d63bd8767112e)) (q (w 0x254a31bc6830c6d 0xa2c4da85f70a72 0x18dc307877b112e 0x103c08c80c90106) (w 0x32404783188d07 0x1dec14289b4937f 0x26c24dac6c50ee2 0x5e44da82670f6a))) (q (q (w 0x3641af80670626 0x103c0e08379061e 0x54409e81a10192 0x7f406489bf011e) (w 0x3cc3418637081e 0x1a72033c15900aa 0x36636186c70f7e 0x1c7437287bf0e41)) (q (w 0x56420780d900ce 0x12744ea406780aa 0x7f61d183c681b3 0x186c3b789690ee5) (w 0x8f414e827104e6 0x2c404186030426 0x48c06380c9015a 0xc4e0e381c30232)))) (q (q (q (w 0x9cc1afc2410539 0x12bc286861f0c6f 0x18243038667137a 0x25444f581c70386) (w 0xc4c4d380c7015a 0xa4c02a8159044e 0x176a033c06701fa 0x2654189c5bf0a32)) (q (w 0x12b2341c6c30d8e 0xb1438e87210626 0x1543418067057e 0x17a202ac159081e) (w 0x19e226848506b2 0x174a0bfc50902fd 0xa72189c51d02fa 0xcc163468384ea))) (q (q (w 0x26562e784b28d87 0xc4a4dac3810621 0x152414c51d1052 0x4c202ac159084a) (w 0x271414e41598a5a 0x32404780db0c0e 0x71c06380ad0162 0x1c2435987570386)) (q (w 0x108c03389c281b7 0x177c3af85b3082a 0x36c37782670f6a 0x103c38486b30eae) (w 0x26fe2d9806681b7 0x109407980db0eb9 0x270416f40db80aa 0xfa4176837d061a))))))) (q (q (q (q (q (q (w 0x5424e0c7290746 0x32409e89c58036 0x2704303859f0eaa 0x1c2435980ab015a) (w 0x187c31a80c71156 0x18dc35987570c42 0x18de0e381c301fa 0x181c3098129134d)) (q (w 0x115a309c61f0c36 0x14fc2be85eb0732 0x864117813d0c8a 0x19d413981e7053a) (w 0x257c4ae86130cb2 0x110c1ab863713b6 0x70c0e38483090e 0x1acc3ab81f101fa))) (q (q (w 0xce418e44578e12 0x1d7c2da84470ba2 0x1d5c31a89c10b3a 0x18de1ab84430e12) (w 0x191638486b312b5 0x1d7c223837d0639 0x191431a89c10b3a 0x110c38487570156)) (q (w 0x1966063864586ae 0x196a4d3c483090e 0x270600580150022 0x15406d80f3134d) (w 0x27b629085d093d7 0x734309837f0b72 0x184e0c086a0839b 0x22244ac89930ebd)))) (q (q (q (w 0x7040cf81c5107a 0x732350c7590d6a 0x5e43d841cd8c26 0xdfc4ac89d7056e) (w 0x25cc3af8411063a 0x1a840e6875d04ce 0x1d5c3ac86b503e2 0x121c1ab84430dde)) (q (w 0xc312895d0cce 0x22ac359870912be 0x3cc4ed81c10906 0x15406d845713d6) (w 0x36e2a185fa80ab 0x5520e6c2cf03f9 0x255414f437f8246 0x23a2312c05508af))) (q (q (w 0x138a350c2670d8a 0x732474c59d0a86 0xde406483110106 0x1bcc37486030c86) (w 0x1c720e6c8ab0dca 0x57615f82c502ba 0x1ed42ef89bf0e69 0x1cb4399864304ce)) (q (w 0xc341bc82fa92b3 0x4f40fe82cf0622 0x256406481530106 0x57430180030c72) (w 0x1054211897b039a 0x22ac4ab837f084a 0x576312840f00aa 0x3240aa80831359))))) (q (q (q (q (w 0x3cc20f815c839b 0x189608886c282bb 0x372361c44307c1 0xc743068403009e) (w 0xde41c086030c12 0xdc03b811d06fa 0x5540a984870906 0x13e06380c906fe)) (q (w 0x12ca06ec6f5130d 0x262406344038232 0xcd419c88308c1b 0x1b0e17686c29063) (w 0x1f163bd88970f89 0x86a4acc66d0a7d 0x76c34b495f8456 0x261e12a82a092e7))) (q (q (w 0x2626284850d0959 0x187a4d6c5bd0bd5 0x255c317899b026e 0xffc31449bf82a6) (w 0xc7430d823d045e 0xdf42418357009e 0x55408e8083090e 0x32403b86030c12)) (q (w 0x271c0a980c7006e 0x191a027c95706fe 0x13c287831b0bd6 0xbec29f88770952) (w 0x18e44aa813d026e 0x26fc29180030cd6 0x197c24183570c0e 0xdc06480770bfa)))) (q (q (q (w 0x255c4e38153018e 0x474243837d06fe 0x57402a804f82aa 0x8be2a4881c82bb) (w 0x9ac18dc52d0f99 0x191e47881768c53 0x255e02d838900e1 0xe242a282fd06e9)) (q (w 0x5721bac47300b6 0x3f44c3415d81e6 0x8f43da875d137f 0x1d724e3c0fd0542) (w 0x120c22189bf12d6 0xa7c13889c7081e 0x574377805501fa 0x26fc13c875e937f))) (q (q (w 0x15437780fd053e 0xce43c149bf82ba 0x18dc24149c7866a 0x6c3048425090e) (w 0x3240aa88ab015a 0x1d744a280c70156 0x18de38486b30f7e 0x18dc2078945134d)) (q (w 0x121c32284828c6f 0x1482322c0c7084a 0x61c4d3c6410cca 0x121c40285d1138e) (w 0x19142da8411083a 0x1c243ab85b500ce 0x14fa208c6370ebe 0x17ac09e86458cea)))))) (q (q (q (q (q (w 0x1acc4aa815312b6 0x19c0bb819f0e12 0x177c29685b30b86 0x99c3ac86b50bc6) (w 0x19661d6865892ab 0x257418e83351135 0xd5c22386590e52 0x255420784870906)) (q (w 0x18dc3af84110eba 0x3cc38486b30eae 0x13ec02a815d137e 0x4d4252800280ab) (w 0x150c17d84e50c72 0x17520aec2ed098e 0x26f420a84118b6e 0x8f4333831d0542))) (q (q (w 0x46409189a50c12 0x1cec24e84ad0962 0xe41aa837d02ba 0x160c2c6830d0622) (w 0x1aac1e483c3059e 0x13dc375873d0e02 0xeba0aec0770106 0xc3401c89410632)) (q (w 0x262c16a837906fa 0x129627b80c713b6 0x1dc30489670639 0x100422389aa8c6f) (w 0x15c424e84d708f6 0xdfc4dc84b1038e 0xd541be86370246 0x1d1418683110072)))) (q (q (q (w 0x1c941e4815d059e 0x31c0648083094a 0x1c04355847907ee 0x1ce427b86eb0e7a) (w 0x71c4e9415d80aa 0x261c27b84830386 0x135e121868288f7 0x18de0e181c70c3d)) (q (w 0x11ea32cc27b053d 0x248a23dc6eb0d56 0xc3400582ed0a92 0x20c1e282cf05d2) (w 0x1cfc23c83f70192 0x1cea341c3770886 0x14e42a186b392a6 0x1a22491c4f7103a))) (q (q (w 0x10cc35283810d06 0x1cfc23d87430876 0x120c22184870d5a 0x1ce427b815d081e) (w 0x1294392447b80aa 0x1cf438086ab08f6 0x14fa23dc0550e72 0x19cc13a89ad01b2)) (q (w 0x1f6c03b808f0c06 0x31c06486430c82 0x71c0e184f706fa 0xd5c39e87010d56) (w 0x103c2418447090e 0x13dc37584570dd6 0x1ce40ae847b0e8a 0x10943a140d980aa))))) (q (q (q (q (w 0x189a0aec40f0f7e 0x68444481511156 0x272c0418077033e 0x1cfc1c080c70192) (w 0xa4c38086ab0d5a 0x1ce40ae84f7090e 0x13e27b804e88af 0x57639c845702ba)) (q (w 0x17dc2cd85390d65 0x19c222bc4f71246 0x1cfc00a800b0022 0x1296203847708f7) (w 0x1ab4314828508ad 0x1f341a684a50e7e 0x5743a182670f7e 0x25ec301415d8e72))) (q (q (w 0x190c1bf834d9156 0x121c2238401110e 0x16d403384250906 0x1d1439e87010d56) (w 0x1ce427b80d902ba 0x26e418c440180aa 0x16cc03384f70192 0x103c2f185df0a32)) (q (w 0x1ce439e87010d56 0x13dc0ad431984ce 0x120c24382930d56 0x1d1439c87430632) (w 0x1d0c18c804f02ba 0x3640ae87450802 0x13e07980550e72 0x265c12a851b0bad)))) (q (q (q (w 0x1dac243835704aa 0x146c2e840558e32 0x1bdc212805481b3 0xa7a02ac04f0eb6) (w 0x1094241415b84ee 0x1f6a02ac05502bb 0xa7c0e181c701b2 0x9e42da844d088e)) (q (w 0x16d421287cf1332 0x1c643b586bf00aa 0x15602786f70eb6 0xfa206cc93d0399) (w 0xe541d741cd8746 0x1f6a18cc2d507c6 0xe641d744018c3a 0x1296412864688af))) (q (q (w 0x14ac2b583430bb5 0x11ac23881b30dfe 0x12942a5881d0be6 0x1b042ce85bf0c52) (w 0x270a252c7770eda 0x1c643b586bf0846 0x189e223844d0c3b 0x1dac18e86bf12b5)) (q (w 0x189c243837d0e32 0x1002313c44d088e 0x1afc20a81c70386 0x12943bc87190ed6) (w 0x121419b837901b2 0x189c37b875b09f2 0x120c11384a50ef2 0x89c25287790c4e))))))))) (q (q (q (q (q (q (q (q (w 0x15602780550e82 0x1d9206cc8190435 0x17dc29c854312a6 0xa1449844018516) (w 0x13e423a8400894b 0xa1449244018eb6 0x1de2313c1d703a2 0x15402787410802)) (q (w 0x191e16c830c8803 0x270a341c49d0961 0x111c212848706fa 0x1c643b586bf089a) (w 0x1a960ae8401009e 0x1134223861d090d 0xfe2359c04f0802 0x134c37f83df0876))) (q (q (w 0x16242e085050a8a 0x178c2b7856b0afe 0xadc3d8852d0bba 0xddc1c086930202) (w 0x1b0423c81c10d66 0x1ddc13387410eda 0x13c22180550d4a 0xadc13889608d67)) (q (w 0x1a4c18e81db0202 0x1acc243838106fa 0x1afc22684470c3a 0x1d6c27c87190ed6) (w 0x1a943bb82670802 0x1872200c04f00aa 0x14ac37f8353082a 0x103c2ef85e30b82)))) (q (q (q (w 0x1ace09e81508c3b 0x10ec40cc9450e61 0x170428285450dfe 0x17742f1856f0ad6) (w 0x40415b87b10a5a 0xddc1c0869303b6 0x99c200861d0902 0x1db436086a50eee)) (q (w 0x1742027c055009e 0x9f430f40558672 0x76c08082b68803 0x254c1ae84ce8903) (w 0x187609e849d09da 0x2ac352c2ed07c1 0x249613882b29247 0x48c41186070801))) (q (q (w 0x10060a98151038a 0xba2027c0f3009d 0x208e1e183c5068e 0x10fa49ec0070146) (w 0x14042fc49558652 0x25762e185dc92b7 0x24ea4b0c3570905 0x18a44b5881d0376)) (q (w 0x261e13c877e92f7 0x5dc412852d0bb9 0x2696167830c932f 0x16641d183ed0c19) (w 0x262e27c898a8c1b 0x18924b6c96d0781 0x2c17449ab8022 0xf0c1e283471373))))) (q (q (q (q (w 0x17c42c384dc937b 0x136a4dfc5010a86 0x150c0a385f10b0e 0x24624dfc501137e) (w 0x24c248cc5f10a72 0x10944e749c3851e 0x1ccc27c89190b66 0x4f4354872f12f6)) (q (w 0x166439489bf0e56 0x113422386409397 0x22ac4f0815093a7 0x56e0e1815a93af) (w 0x278622684470c85 0x22541bc87f10c85 0xb64169894d13c2 0xc724f5c279043e))) (q (q (w 0xdf418849d793ae 0x275c4f584f913df 0x227c27c844d088e 0xde424249d784f2) (w 0xd344f087f10c86 0xd3613c82d905a6 0x11344f0863b1399 0xd3409e84f913de)) (q (w 0x17ba1a6c9d70276 0xa7c0e0856d0a72 0xd3431dc48506ee 0x4f43958501069b) (w 0x272c39a827913ae 0x1ca4353872d0dfa 0x1ba24e5c04f0c1a 0x183602789cb0c1a)))) (q (q (q (w 0x263a4e5c1e70431 0x18324c7c775002a 0xfb44b6460d928a 0x11d439a496d8746) (w 0x1a9c39689eb139b 0xb3c221896d057e 0x27be0b089bc93d7 0x1dd44f8c46d08e6)) (q (w 0x27341d183ed08ea 0x21d41f249f384f2 0x16644e683a307da 0xe8c1f683c290eb) (w 0x2ac44f887493eb 0x27ac22189f3043e 0x11d43af489f809e 0x11b44f749eb84f2))) (q (q (w 0x87c05583e506d6 0x1ca41d183ed13d6 0x13c2cc889f0eb2 0x140442788e8913f) (w 0x213e2cc87350e56 0x11cc33780a51379 0x24f443a80bd08da 0x25b416783a307da)) (q (w 0x21d623a87750886 0x213c43a895b0ea9 0xbb443583e4909f 0xfb44b682cf10ee) (w 0x110c02785990746 0x1cac280863a90eb 0x27cc09a884f10ea 0x110c027889f027a)))))) (q (q (q (q (q (w 0xe8c1f689ee8c77 0x1d64394846d08e6 0x27c231dc04f0c76 0x1ba41d183ed0dea) (w 0x2514306804f0c76 0x18ee1b685fa8c1b 0x6fc46981bb1111 0xaca0dfc101120e)) (q (w 0x129413281d70516 0x75c0e88176909f 0x1cbc427873490eb 0x17c43ba484f8d52) (w 0x444105489f8a2e 0x144c44f48d3822a 0x1f8c4a2884e913f 0x1002427c5990442))) (q (q (w 0x2b4058868702f2 0x9c410f81bf0f62 0x1cac43a813d0566 0x1a9c397872d0dfa) (w 0x23c446989450e52 0x6fc1c086868803 0x1cbc3998425090e 0x251402782210d52)) (q (w 0x213c200c40104ce 0x16ac28084e70fc6 0x13c2cc860d0442 0x213e31482848d4f) (w 0x2732474c58b041d 0x183411087e3128a 0x140420086a7009e 0x16643f185ab09ce)))) (q (q (q (w 0x1006027860d0442 0xfa2306c63905f5 0x1a9e055863985da 0x100249ec1db0d21) (w 0x95414e440181e6 0x27ae05182c892db 0x215206cc27901b1 0x6e627084db0372)) (q (w 0x8324f7c4430909 0x18141f0493f927e 0x27ce1d582ca93e3 0x17ca4fbc5b50bd1) (w 0x74c4288177051a 0x206c34449f983b2 0x11bc23d88cd13f2 0x26fc2a1844308ee))) (q (q (w 0x1bac2ca86ad0e7e 0xde41be88b89037 0x17542db8483090e 0x1d0c07e8255084a) (w 0x23362f2873d0e02 0x16fc48c49f98802 0x14ac21d87a09233 0x11dc237847b13f7)) (q (w 0x1cec09e89f91232 0x1ce427c86eb1036 0x11e41f9804f0b2a 0x13c2ca85a90802) (w 0x74c02c80709037 0x152c14785f29233 0x100446686ea93f3 0x1f342ab85f2919b))))) (q (q (q (q (w 0x27e44cb8825051a 0x1ab439f88cd0b7e 0x13c200881b0b2a 0x1c04355834c8aaf) (w 0x9e407e87390e7a 0x100437585570e8a 0x1cec09e89d6869b 0x1aac027834d0a02)) (q (w 0x1ce407e873d0e02 0x100437585570e8a 0x155e2ca85a8869b 0x121a1dfc3bf0421) (w 0x3ec1c0881b884a 0x1cfc0df8689119b 0xd3411084010d5a 0x56410549d7809e))) (q (q (w 0x15fc2c285dd127e 0x4f44db821282b3 0x14041f9873b077a 0x5642d585ad09ce) (w 0x275c3a182671296 0xd34110840108f2 0x18f417d404f809e 0x100612982a085f7)) (q (w 0x12b231ec09311b5 0xba24dbc2d30a36 0xbc418549d78692 0x27fe4ef848493fb) (w 0x1e0a500c6330cc9 0x121a16dc51b05b6 0x50c10e478392c2 0xd641aa84ca8287)))) (q (q (q (w 0x15f24ffc9ff12c3 0x840384a0383be 0x11ac1ef4a0580e6 0xb7404b83b6940f) (w 0x17ec29c84cc9413 0x282e2ea85b30ae2 0x136c26ac4d509b9 0x174a506c5950bca)) (q (w 0xdb41824a0f849e 0x21b2269c4d31423 0x84029486d81f6 0x14a010c07100e6) (w 0x1cc0c68029069e 0x10dc1e4402980da 0x284e29285da831b 0x150c3134a158b82))) (q (q (w 0x14642564a178b36 0x156c3e64a19893a 0x22bc2a5892b0566 0x287629685e29437) (w 0x287e1f1836b0609 0x16641d58a2187ca 0x288e28185b08757 0x289647682850569)) (q (w 0x289e01984b90261 0x28a610788910261 0x1df2515c3a5078d 0x4ac25f4a2d91ea) (w 0x51c26e4a2f8a52 0x128425f414789b6 0x13fc25084bc9463 0x28d61d183e49467))))))) (q (q (q (q (q (q (w 0x235244dc2d51135 0x12840a34a378b2a 0x16aa51cc59709fe 0x26a251dc59709fe) (w 0x2cc3044a3d830a 0x190c18e8715015e 0x14943d688d4947f 0x2906179830e8f5b)) (q (w 0x178a521c5951291 0x10ac44d4a45886e 0x29262228482948f 0x292e12986130541) (w 0x29361fe83ff0761 0x293e16182c10bfd 0xf0a528c4a10b25 0x872529c3c10062))) (q (q (w 0x3cc4a24a55827a 0x296607980c294af 0x121a52dc2551191 0x10744d04a5d81e6) (w 0x3cc04880c29343 0x298607e80c294bf 0x1c32531ca4f0e01 0xb04273850112fe)) (q (w 0x954402470d858a 0x299e2a585f694cb 0x125a534c23d07cd 0x166c06d4a6b8722) (w 0x29b602f80e881b7 0x2432537c4f70961 0x11942fb490d8b36 0x1ffa539c54914e3)))) (q (q (q (w 0x29d60f087ff813e 0x29de24c836901d1 0xb0453cc4fb0619 0x4845374a7b857e) (w 0x4ba537c2c5057e 0x12ec1e34a7d832a 0x29b62338a6c94ff 0x17da540c4690bed)) (q (w 0x1772541c54908ee 0x7841f34a8584d2 0x1e9e0f087a6950f 0xf92544c2790535) (w 0xf8a545c3e306d6 0x1f22546c59907da 0x88410647c987de 0x2a4613c829c951f))) (q (q (w 0xf9a549c3f11251 0x2a560f083e784b6 0x2a5e1e183470789 0x2a662cb85010b51) (w 0x16a254dc4ff1181 0x40c24c4a9d8a06 0xf7c02483e2953f 0xbfe17f83e09543)) (q (w 0xfb45504aa3817a 0x16a2552c5990746 0x295c37e4aa78b32 0x16a41f787050bf2) (w 0x2f41f44aa98b32 0x16641f785a89557 0x1c363868aa8955b 0x26fa554c38b0935))))) (q (q (q (q (w 0x150c50649bf8b2e 0x1c363868a62955f 0x160c2ef82051251 0x10dc2d485b10afe) (w 0x2ac610184be94c7 0x2ace292852b05d1 0x31a55ac0b50435 0x112c4c34ab7816a)) (q (w 0x2aee1388a669573 0x2a8255ec40f1145 0x178a55fc57f0b12 0x3c414e490f921e) (w 0x9e4561c2551583 0x2b1e2308490958b 0x2572564c0f50541 0x119c24c495d8a4a))) (q (q (w 0x2b360d9856a9597 0x10323fac4590fe9 0x17da567c45b0b8a 0x176a568c36506ce) (w 0xd141e08ad38b12 0x7841814ad58682 0x2b5e13c821a8607 0x88a54fc469153d)) (q (w 0xea45504ad9820a 0x210620e884095b7 0x2b762c285a50419 0x1c6256fc2210b55) (w 0xa72386c70d14f6 0xc141ef4ae181ee 0x21961d4886495c7 0x1502572c3a907c5)))) (q (q (q (w 0x10dc1e04ae78352 0x1e8621b87a095d3 0xa72117c465045d 0x1e6c10e4aeb849e) (w 0x2c00a865c95db 0x27ca577c72f0022 0x167c1f083e30602 0x2bc62cd84da93e7)) (q (w 0x2bce19f83fd0639 0x2bd613e827f0fb5 0x4ba57bc3f10b51 0x12f40c88af98066) (w 0x161c57ec4bf15f7 0x2bfe29287d50bb6 0x278a4c9c1051325 0x222a4f1c5bf051e))) (q (q (w 0x1ec3c24b01883a 0x10c41d487f48f0b 0x2c0e11a80ce8feb 0x2d43cdc79b0435) (w 0x6641198176960b 0x281a0ccc5df0bb6 0x39a119c59d0752 0x9642ea4a079606)) (q (w 0x14d629a84c2960f 0x2b7a584c0b50439 0x3f40634b0b8a02 0x2c3e2078804961b) (w 0x30a0aec0f702b9 0x14642574b1181e2 0x1f2e3e583d09627 0x252258ac52b0f99)))))) (q (q (q (q (q (w 0x83a58bc59d08c2 0x42c5844b198b22 0x140c0274b09821a 0x2c762cd88ae9637) (w 0xcf41854b1f8a86 0x2c8e2808aac9643 0x2ac36382ed1229 0x42c10e8809099e)) (q (w 0x16a4273810f021a 0x16641f78b230d6e 0x17da085c2210d3a 0x1c42087c5390886) (w 0x150c363491589e6 0x245435b8a390c92 0x1a7408586af069a 0xb9a085c3cb0442))) (q (q (w 0x16241f4434d8692 0x1fea34ec5fb0c93 0x2c6c2d546b787de 0x1b1e08585990796) (w 0x42c36387dd0d5d 0x16d422585e88217 0x42c58486aa8d5f 0x42c27d86be8217)) (q (w 0x2ac1f4410b8e22 0x1afe07780c88d57 0x289447688d91111 0x1c4604881f88d8f) (w 0x43408586990212 0x42e11e87ec8213 0x112c086c2f310b1 0x23662c483c68d33)))) (q (q (q (w 0x126a48ac54b1255 0x112c4224a2586ca 0x2c261bb8484908b 0x1552557c501155d) (w 0x2c6e2b3856f06ce 0xb9a592c39111fd 0xe2c2b74b278066 0x10e44874b298a56)) (q (w 0xe8c1f58928921f 0x2cb62d985f49657 0x2a32162c2c5093d 0x166c46f449f8746) (w 0x2476274891c91bf 0x51a4e8c1db13a1 0xd0c56a41478b2e 0x1f262cc87c8951b))) (q (q (w 0x278a56ac5950be9 0x142457949e38b3a 0x19f6219867c95e7 0xb6a383c5bf0e0d) (w 0x341d542db884e 0x254e27689528757 0x20a2341c4ed0d05 0xc7c4aa482982f6)) (q (w 0x228607988a092ab 0x137e26f858109c5 0x2722271c3f114c5 0xcdc41849c9884e) (w 0x298e2818afe9063 0x271a443c337110d 0x16744bd49c7884e 0x13c427b875492f7))))) (q (q (q (q (w 0x2cbe09081aa95ff 0x1c2a417c49d105d 0x2cc6084824704b2 0x2616084808f1309) (w 0x178c23e858914fd 0x544d54a7f8bbe 0x4f427681509357 0x19b42a04b338242)) (q (w 0x2cde1cb882a966b 0x15ba59cc13f02a1 0x2cf62968b3b83b2 0x12fa4c8c9910bb5) (w 0x226a59fc9090b0e 0x1bbc3748b41881e 0x14ec2654b438a06 0x176c17885bf0df6))) (q (q (w 0x12b408e85191352 0x12742e686e50962 0x1f2605587c88dcb 0x226c20c84290dc9) (w 0x139c37488491686 0x140c37785010de2 0x1b961a485e28833 0x10dc052820505d2)) (q (w 0x13c3768a9315d2 0x1bac1d187e307da 0x2d0e09e88ce9353 0x140c20c89a90dde) (w 0x31a20cc5010de2 0x138c37689a981e6 0x10642fc86eb016a 0x20ee29c883a89c7)))) (q (q (q (w 0x24c5a2c0b50189 0x2d2627186e9168f 0x1bac5568a570dd9 0x106427186e91692) (w 0x138e1a38b268833 0xbcc1cf80af07a5 0x2d2e1fa84949693 0x68c441c8830999)) (q (w 0x12e41744b4d834a 0xbcc2654b4f8066 0x27025a8c49d0997 0x9ac2f149c18eb2) (w 0x2bc1e8426b8a5a 0x27ae05289ea96a7 0x2de05b81e90439 0x2d56213887d075d))) (q (q (w 0x4a25abc17b0251 0x2d457641298c22 0x2d6e212880496b3 0x28fc062801d0621) (w 0x42405a83d505de 0x12b40c28522947f 0x5a291c5770962 0x1a44008800b002a)) (q (w 0x2896512849496bb 0x2d7e2ce846107d1 0x23aa5b0c3eb15d1 0xffc1d04b638516) (w 0x11c02583e08743 0xfc02083e096cb 0x118c05d89f2807f 0x17a2003c013000e)))))))) (q (q (q (q (q (q (q (w 0x39a020c5bb089e 0x1e5c2f540e78206 0x113c22887da96cf 0xcdc2414b698212) (w 0x4244794b6b890a 0x1b9e08486e691e7 0x17f24a3c109128d 0x42400145fd8212)) (q (w 0x250608489408007 0x180a304c1090c11 0x42430346038212 0x187e084861e8c0f) (w 0x186a310c1090c41 0x424300461b8212 0x185e08486168c03 0x1f6a38ac1090e29))) (q (q (w 0x42431b47db8212 0x1c2e084870a8c6f 0x25320b1c10902c5 0x42457a494d8212) (w 0x2bd6303861e8213 0x14fc5b6c6030cd9 0x1df4409835d05ea 0x2dbe09087389027)) (q (w 0x18521b9c37300dd 0x165440e4b718c0e 0x16542cb876896e7 0x2c008867896eb) (w 0xc725bbc74d002a 0x9cc31b4b798c12 0x13325bdc29d0542 0x1b925bec21d0af2)))) (q (q (q (w 0x170421e46e5868e 0x7e221ec5dd0bc6 0x24544574b7f8242 0x27cc18283e0922b) (w 0x5940b7826c9703 0x112422286429707 0x2e1e0d2853e970b 0x240a5c4c2d116f1)) (q (w 0x165c5854903826a 0x2e2e0f08ab49617 0x5525c6c2a711c1 0x1db409084f50382) (w 0x2c9c25f4b8f971a 0xc9427e8b91897a 0x1d641d685150a22 0xc945c84b8f971e))) (q (q (w 0x13925c8c5150a22 0x112c3bf4b93826a 0x9c41458775172b 0x24f61c0893c972f) (w 0x2ac1f1844308fe 0xe8c2cf81e10436 0x9c45cb847b084a 0xcac5bb8b8f0e5e)) (q (w 0x17725cbc32f064a 0x1dc25ccc5110a2e 0x2e5e1528b99172e 0x2e2a5cdcb8b0e7d) (w 0x1c0f74b9d84e2 0x167c1d1859302ea 0xc9428b8b9d08f6 0x7c428a832f0656))))) (q (q (q (q (w 0x1e5c7872f172e 0x2e6a0f7c4fd09b9 0x4840aa4b9787d6 0xe4c2b284fd1382) (w 0x2e3c39781db172e 0x144c0e0800709f6 0x1444197832b064a 0x1e5c6876d04e2)) (q (w 0x1394318830107ed 0x84c2c281ed014a 0x54c08c81350416 0x2e3e28a851302aa) (w 0x2ad610581df1569 0xfac39f81550232 0xa9c13881c1171e 0x13ec15280070dba))) (q (q (w 0x3125c6cb8d0eda 0x77c1068b8f8106 0x136a5cbc0b50436 0x289c5cdc4dd0096) (w 0x16440f683c50c4a 0x5ac109820d0b0a 0x2e6a5cec5150a26 0x1f625cfc5150a26)) (q (w 0x2ad439f47d984e2 0x1f642724ab58602 0x16140ef8201156a 0x80613885150a26) (w 0x5ac5cf84fd0261 0x167c5cb873e8fb3 0x9c4100820b0fb2 0x2e7405180a50c62)))) (q (q (q (w 0x1b7415382a5171a 0x229439f4201800e 0x1f6639782ed0602 0x4d40a781190415) (w 0x144c0e087d909ca 0x1f665cf84e70a2a 0x1b72452c2d50765 0x1fc31847d98fb2)) (q (w 0x145c49f820d0b26 0xa9410087d90a2a 0x1fe00386dd054e 0x1dc41cb808311b5) (w 0x167c2ee820d0e7e 0xa9c288851700fe 0x1cbc00386dd054a 0xc04555407f8402))) (q (q (w 0x110c5cb847b0403 0xcbc19583250efe 0xa2c3ba430184e2 0x1b742c882a70602) (w 0xa942ee8771000e 0x1fc2c285110a2e 0xd840d4853e8603 0x19b43ba877f125e)) (q (w 0x86410d894d0516 0x77c26382710e26 0x145c15285dd0ee2 0xc0431880190a22) (w 0x1c36e807f03da 0x1fe09e8218800f 0x1fa152c13d02a5 0x2e643b8407f83c2)))))) (q (q (q (q (q (w 0x18c647985ea8603 0xc9428981db10e1 0xa92336c5110656 0x1c3b187d98382) (w 0x1c3b184f110e3 0x1d8c276887091b7 0xfc45c84007800e 0x15942d8839310e3)) (q (w 0x1c3ac81db0a06 0x144c15388db0eda 0x1e288832b064a 0x8842d888710cd9) (w 0x140c25e84bf15f2 0x21c628a851102d6 0x1db43ecc4f10fb1 0x264062487190e2))) (q (q (w 0x2a941d18ae291b7 0x21c43ac493f8b32 0x70427682a490e3 0x179c10f487190e2) (w 0x2ad612388029557 0x2b8e43885010ec5 0x2b8c26e8b9f10b9 0x1d8c2cb85150a26)) (q (w 0x166c2f94ae390e2 0x2e460b88854971b 0x2e44021804701d1 0x137a021c443020a) (w 0x13ec1874b9185da 0x2b8e571876d172f 0x1cfc05a804315d9 0x137c26d81350b3e)))) (q (q (q (w 0x1c43887630a2a 0x2b8a021c66d0a26 0xbb4289851110e6 0x3bc06340438086) (w 0xcac1978b5d0cdb 0x21ce05a81db064a 0x13945cec13502a5 0x704439847b0b3e)) (q (w 0x144c43887630a2a 0xcac197804309ce 0x7045ce4873864a 0x2d43364b9d89ce) (w 0x1cbc1f5873f173f 0x2d744e0887705aa 0xcac19281db09fa 0x1d344388763065e))) (q (q (w 0x21cc1768ae3127a 0x21bc3b848738086 0x1cfa5aec40f086e 0xe541d18443079e) (w 0x1cbc5ae83c10922 0x55416782d50956 0xddc27e89c110ee 0x2e343ba81c115c6)) (q (w 0x144c00388710ec6 0xcbc02184e70a2e 0x2e8643983250656 0x18843224ba385da) (w 0x20143e581870c8b 0x2d7421b840f0ee2 0x9f413f872f0936 0x110c5828781020a))))) (q (q (q (q (w 0x1e0605a87750a0e 0x12625aec0ed018d 0x158c05a8b5d0f02 0x21c43b18b8d05de) (w 0x158e28b8513000e 0x118c2728b6510a9 0x2e842b1847b0b3e 0x1d8c28a81711746)) (q (w 0xcbc021851310e2 0x158e43983250656 0x1394176893d15c5 0x1d8c28a85130b3e) (w 0x176c3b8478190e2 0x11fc51f840f0842 0x1c4c2888507127a 0x112c05a83d1073a))) (q (q (w 0x21c43b18b8d0eea 0x1cfc28b8513000e 0x158c5bb8b9d0f02 0x139c192832b065e) (w 0xc417340078086 0x5c43508b988087 0x2be425e41718ee2 0x2d406c432f897e)) (q (w 0x8f412a83008ac7 0x1c37a81c10542 0x144428b85da8d43 0x21c607e829e8f03) (w 0x17fa439c89d0431 0x24f605a889d92de 0x294a4b7c3a316c1 0x87a571c4370746)))) (q (q (q (w 0x61c25743cd879a 0x26ec4044af98306 0x94c3ed4b61827a 0xa9627882a496cb) (w 0x4f4516c2f31459 0x16dc20b85d0973b 0x2e8e1388a809743 0x26ec10c4ba58a26)) (q (w 0x165445e49bb827a 0x1fbe05587ee917b 0x1a825d3c13d043d 0x1e00386f501e2) (w 0x9e45b083cd10e5 0x7cc15043cd827a 0x144c28b88bc8d43 0x2ea62da85d2917b))) (q (q (w 0x1c28885130acd 0x2eb609081f49757 0x3225d7c24f104d 0x14045d54bb181e6) (w 0xbcc1bb830e9767 0x1c28885130ad6 0x262a5dacbab09ce 0xfb4397856b06ee)) (q (w 0x144c2d68bb50e7e 0x2ecc3b180070a22 0x139c179897e9767 0x1d8c39f849d1756) (w 0x2ece5d985970b32 0x2eac5d985030eb1 0x2ed604c87f89767 0x2ede09182d90961))))))) (q (q (q (q (q (q (w 0x2ecc110807f0db9 0x2eac280876304e2 0x227c22188949773 0x1c288856b06ee) (w 0x1dd42f98bb90dea 0x144c28b8bb30b46 0x22f43a645a39756 0x1b722d1c7750b46)) (q (w 0x22565d982211666 0x5d40b5826d1731 0x27bc49f416b809e 0x5ac3b888410e5e) (w 0x1fa439f804f0dba 0xddc2d3832b01fa 0x14445d985130ad6 0x1d6444a86f5000e))) (q (q (w 0x2eac28087630a06 0x3e4403416b8b46 0x1d341c886910396 0x1d6444a86f502d6) (w 0x1404281856b0ec6 0x2eac00385110a26 0xe541d8416b8b46 0x9b6022830482eb)) (q (w 0x144c28b828b1719 0x1fa604c88a48b47 0x1cfa40dc0f31035 0x17dc2ce8443021a) (w 0x144c28b828b0be6 0x28fa28bc5a30ec6 0x13c225847f0826 0xb4c389850702e2)))) (q (q (q (w 0xc020b8c7590622 0x55409b823d1662 0x4840f0886303ea 0x139c28381710dba) (w 0xddc37a85170eea 0x18c3a684fd0eb2 0xc942b5832b0726 0x144428980070ace)) (q (w 0x118c1f583e080c7 0x19b405580b50e7e 0xbb43ac898b0e5e 0x159c2738377061e) (w 0x144c2b583910d22 0x13f403180070a22 0x1c28885130ace 0x54408c84c280c7))) (q (q (w 0x1d8c28a8505027a 0xddc0b58311059e 0x144c2b5856709ce 0x186a0b8c0070a22) (w 0xbc0974301929a 0xcae11e81f6864b 0x30a031c06302e1 0x2b43c74171815a)) (q (w 0x78c0fa43938162 0x1456598870b03c7 0xb7a28bc64b0e15 0x1fe22d1c6090c6a) (w 0x124a31ac09905aa 0x115a249c46307d6 0x1b7616a864b882e 0x9ec00d807715e9))))) (q (q (q (q (w 0x31c06482530076 0x54c14f815509ae 0x1a440e580f90542 0x141c1bb8391061e) (w 0x5ac3b684fb0e26 0x1bd6300865e82d7 0x1cbe08e81c702a9 0x3121c1c6190705)) (q (w 0xb7425846198112 0xbe448e473f8246 0xe44348413f827e 0xbe607e80f90e9a) (w 0x1dd40e58ba5053d 0xbe41c8816b0d22 0x1c28885130ad6 0x10841ad864282d7))) (q (q (w 0x1d3424384850826 0x1dc00e860302d6 0xc4406380c90072 0x139c3898507061e) (w 0x15ac17c83770ace 0x18c00385110a26 0xc4419d848682d7 0x35c034450786fa)) (q (w 0x1a440e582a10192 0x18c17c83770722 0x1c28885130ad6 0x121c207878080d3) (w 0xddc17c80690e9a 0x1c28885130ad6 0x1e0b5877100c6 0x26b2031c94d0185)))) (q (q (q (w 0x109c2e8406984ea 0x186c09d860281af 0x2bc059860882d7 0x144607e8aea85f3) (w 0x1f6a289c4251145 0x253410d4691866a 0x9ec13a861e8e27 0x1d6609a821e8e9b)) (q (w 0x13323b1c3910ad5 0x524416476d8ae2 0x5240fa47718536 0x78414d882d0293) (w 0x1e0609081508eeb 0x1f1e41582d50f8d 0x182c2bb81f30961 0x4640d544b19056))) (q (q (w 0x1fe600f81548c17 0x29aa44ac35d13ed 0x105c208489f88d2 0x26b628e85d2917b) (w 0x1a02140c62d0501 0x9e42f5462d94d6 0x5445ab815293df 0x2bae12681fa947f)) (q (w 0x26b2598c0fd090d 0xa3c45749ad84a6 0xaea457c59b0aa2 0x14642014b5784ce) (w 0x552201c5e308fa 0x71430d447d8036 0x2e662dd831c838b 0x1e3e0f0811b0f1d)))))) (q (q (q (q (q (w 0x2bc25d2c5330985 0x2eae27e85430942 0x2ece21384170c85 0x78a0e2c1c90389) (w 0x47c0d541c9848e 0x166c5b140a18142 0x8f4425893883c7 0x7ea425c5250faa)) (q (w 0x134212bc11b04ae 0x2d8e09e807f0bce 0x175c5dcc33d0a41 0x12842a181ee9777) (w 0xbd418641ef8b36 0x2efe09e84d0977b 0x12f230ac6330c29 0x14e45df46338b0e))) (q (q (w 0x166c2a8881c9783 0x2f1627e84bc9787 0x1b5c37181ef0db1 0x4f40f78766978f) (w 0x20442fb4bc9826a 0x2efc26785390af2 0x4d40f74bcb827a 0x12845e240b7816e)) (q (w 0xa160038284978b 0x1ec20bbc00702ed 0x1c3fe47b1800e 0x222600388888ffb) (w 0x1f0247cc00711f1 0x1c48347c1800e 0x249e0038926920f 0x2092495c0071255)))) (q (q (q (w 0x1c49d4825800e 0x2e003800a9277 0x7520c7c007031d 0x1c00841d5800e) (w 0x5600380148023 0x25ea381c0070e05 0x1c313497b800e 0x265e00389968c4f)) (q (w 0x12924dec0071379 0x1c4dc44a5800e 0x286e0038a1a9373 0x21d20dfc007037d) (w 0x1c3634875800e 0x213e003884e8d8f 0x66250bc007142d 0x1c4d54199800e))) (q (q (w 0x1e00389149357 0x1ae248ac62f0edd 0x44c35a86c903de 0x2f3e0c38520979b) (w 0xac25e8c1ef0e91 0x2c33d42b18382 0x2f5613b861e97a7 0x29aa5ebc42b0bad)) (q (w 0x543344bd98206 0x54008867697b7 0xe5c4534bdd8016 0x540088bd297bf) (w 0x454088820e97c3 0x299e1478a6697c7 0xa3c0bb4be5904a 0x281e50380e897cf))))) (q (q (q (q (w 0x7d25f4c24f0bad 0x445ed4beb8aea 0x92c30f4bdb8016 0x2fac2ea424b847e) (w 0x2b9c48e4beb8956 0xbd41e9491d8f66 0x1614147894895cf 0x17da5f6c20f104a)) (q (w 0x2e45734bef8a72 0x2f965f287b495cf 0xae25f8c2430539 0xcec1d94bf3850a) (w 0x11bc23b80dc97eb 0x2fe60c885e297ef 0x2f925fdc3770621 0x11a44864bfd88d2))) (q (q (w 0x2e2616b8b8897ff 0x300604480970c11 0xa6a601c1ad0a7d 0x125a5c3c5eb170e) (w 0x14943194c05870a 0xcde19b830a8c67 0x31a603c875056d 0x151c26e4c0981f2)) (q (w 0xe1c1c686fe9817 0x303e2338c04981b 0x15aa608c345092d 0x11bc37f4c138a9a) (w 0x2fb65f68212982b 0x2fb260bc4430ef9 0x14e426e4bed97c6 0x12fc018834c9833)))) (q (q (q (w 0x424318434d8982 0x2b561458ad48c63 0x30524e1c9c31275 0x14b43d84c1588ee) (w 0x10c421c8be09837 0xad429987b0983b 0x78456b4c1f8bba 0x137e29c84de9843)) (q (w 0x8725bcc2f516f1 0x105c3ed4c23826a 0x12a41d94c25884e 0x1bd637a85208953) (w 0x3082613c23d0f0d 0x3b40614c29816a 0x30b61f985b09857 0x137a492c9251715))) (q (q (w 0x10e437f44df85da 0xd9c37f4c2f8862 0x9cc13b8af49863 0x30d629681769867) (w 0xad25eac27317a9 0x309c2ef4c378f62 0x1e3e08f878e9873 0x63a5b1cb63079d)) (q (w 0xd8c24b418f8366 0x140c3aa4c3b86d6 0xdc44a44c3d8a02 0x1b5a61fc5bf0be6) (w 0x128c3d44c41966e 0xad446b87b08f53 0x106436548d796ae 0x310e07d80c896af)))))))))) (q (q (q (q (q (w 0x21fa622c0fb018d 0xafc5c44c478242 0x8841338158857f 0x95e12b86e682b3) (w 0x1a121ebc0b507ad 0x30da085c1fb0216 0x14b41424685820a 0x177460d82b28dcf)) (q (w 0x306e37387cc9713 0x1b9c2b34c37963e 0x1b9e50b8543163e 0x1ec2624c04709c1) (w 0x13dc3a34c4b84d2 0x13dc44686b4989b 0x313e2738111022e 0x1ec258ec5511639))) (q (q (w 0x7c41124c518d82 0x9a41428b1c98a7 0x4f41eb4b1d9256 0x31563d88c0687af) (w 0x29da62bc40f1095 0x257443a4a7788ce 0x17042a280dc98b3 0x62437289090ace)) (q (w 0x12fc19784bd0322 0x1bbc37885250942 0x316e27384f709e2 0x263a5fbcbf71219) (w 0x88a62ec5430a8a 0xa340bb4c5f8526 0x18dc3a6829e98c3 0x277627689dc8e9b)))) (q (q (q (w 0x15922d5c2230b55 0x4844134c638a9a 0x7960f281f898cb 0x15fc2c08afd1211) (w 0x12fa57ec5030a4a 0x137a633c32f0312 0x14ac4c844df826a 0x2f9e1468be69323)) (q (w 0x12b2634c0f10191 0x2c9a3f6c40f0fda 0x161c25e84bf0dca 0x2c9e28185251212) (w 0x1242518c4fd1461 0x3e40644c6b88ce 0x31be303824a98db 0x2f72475c27111d5))) (q (q (w 0x2fe444c4c7188de 0x64426148998a66 0x7d608d81f497f3 0x2b8a4bbc02d12ed) (w 0x13b44174ae387d6 0x227e081889e905f 0x25ea161c2c31281 0xfb449f494188ea)) (q (w 0x25ee0a08b4c927f 0x16c425a8a5305d1 0xfc42c183c10692 0x23742bf84370bb6) (w 0x2d362758b50896b 0x2d464a48bc30331 0xa3c5e1c28d132d 0x30d2639c5bf0d6a))))) (w 0x30d62ef85e30b86 0x1fa63ac2e70989 0x2f0c58f4c7784e2 0x457c5bf115e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(3,77078356160925530878091426),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,62871669684270893737582734),(20,66800826099900788803485832),(21,15302172813),(31,999917878961578119),(32,69826371084375),(33,116561924366485),(39,125356473065558),(42,563017029805285453),(48,113260906021007),(49,1787965338097451012),(51,572024229395554336),(52,69826370871355),(63,6912720949),(64,968371786755506323),(80,5704687621),(91,1148544913941127187),(107,563017030879060045),(108,69825297129494),(109,1148555359436914878),(110,981897982156210240),(115,8302034716959037333646),(132,314468809833471633322033012780),(133,76472675126447617643675668),(134,6912983127),(135,140200484135007),(148,14315123789751604518916),(151,98967590576260),(152,125355869642884),(153,125356406513796),(159,544992186539368455),(161,56628204453895),(163,9187550532977523703905),(164,270245118056210471),(172,9335174033409236803765),(173,4362461216),(174,68725987065921),(176,1220640),(177,38085074315869460290191404),(181,262463237744553761985037221892),(184,2147647507),(186,116004651442196),(187,102266259734690),(191,58830852235300),(198,9335065929974743072916),(199,9335043398231032996002),(204,9335178522162974015650),(211,3355828239),(213,3557064724),(220,9076843046387410583686),(223,869295895300292753),(226,1783483730447704081),(228,68723436593188),(230,9076798001594171441302),(234,869296994543485073),(241,1148555359436939457),(242,29139474219027),(247,140203236565158),(250,32988906012717),(254,990910129817288852),(256,9076838537839242788999),(279,1148557009711014095),(281,1148538315999994054),(283,1108009767241474203),(284,35738154696721),(293,14905446628856040955950),(299,32038969460250520578064390),(309,139102986346669),(310,126457663250575),(320,14462814842529937571886),(322,1148524020670759074),(324,69825297276990),(328,76774980764684476340158606),(338,8121016368),(344,7121298999747529670705),(350,80273342496835),(351,32039855016569794759639046),(353,32039670540121858879045636),(354,216060880781411),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(365,68726255427661),(367,11953940565911115702276),(371,116561924366468),(372,125358017388676),(373,125358554259588),(380,1842020080779714564),(381,15053002578593220976646),(383,8191327264457945694343),(384,32038969451239472898433028),(385,8389304373),(386,126457663250566),(387,126458200121478),(393,563017030409003053),(395,3837377684776262672452),(396,609133602681357503402127097941),(397,140204712624301),(398,15053020595190753755202),(400,923326993851793540),(402,98967590576277),(403,932334193106534532),(405,103907406004244),(406,986377388634980484),(407,8707908163813707776172),(408,119860593524899),(411,468425493705179204),(422,8560320698774942154901),(431,35738289135648),(441,72240992499850645983035528),(442,127008023109777),(447,57181383032837),(449,262472305868950137102397882384),(457,2576128482901506715617684325851140),(464,14757823148216879308818),(469,9187514495383337353363),(479,66801010733996155004666020),(486,572014334193623105),(491,6912925749),(496,999917878962077846),(499,8389042226),(512,562985690770808864),(513,626464157735272228321751769156),(517,57181383336006),(520,68725651497020),(524,1139547607808778304),(542,9335115473968623616188),(555,50583642480708),(573,981902380337037398),(574,57177826041861),(576,106115624304785),(585,8302025743299115614368),(591,1121518367436087446),(594,9408947485158948569250),(596,3726688205987186515988),(600,31435797966661147397955637),(602,1139547610023633080),(603,76473745600617077198487733),(613,495453140528414807),(617,131407277514886),(618,616568497283720817802066059390),(619,572025876515348512),(620,5839044646),(623,1044962114592628775),(625,121510263562405),(643,57181114834976),(648,563003284097843253),(649,8389402718),(650,2535563663089555993019238494535696),(651,314468808874110320605791567888),(656,1639370194458083372),(657,110016824845891427021455428),(666,8449626711987856973988),(667,1135037413527748780),(671,1648378493358686254),(672,1648386740299874350),(682,1144045712428351662),(683,140204444549336),(689,69825297309761),(697,68725651431484),(721,247613398103503846055725809668),(725,1121531562716299444),(741,1144052860663316666),(763,140203706269886),(764,136904768676053),(766,1751936540138848260),(767,5839142982),(768,1751958533056086060),(769,1787965337157812228),(770,10133946406),(771,1823994134176776196),(772,1842008532686258180),(773,11073396756),(774,14462706768234515324934),(775,9335043399330074755220),(777,68725651152941),(778,2662693),(779,1769972931565568044),(780,5704433683),(781,1783483730447679532),(782,6913040463),(783,1819512527466643500),(784,1842030525603495980),(785,8523702366),(786,108312969494662),(787,9408947493955041632418),(788,140204712566957),(789,27491079413798),(790,68010268698589099993858064),(791,8389484636),(792,21103969149531606475260609450996088876),(793,1139548710005153988),(794,55531041947701),(795,1819512527936503857),(796,9076798001593969721415),(797,77078245480477032680317118),(798,8389304402),(799,14794766178158820032578),(800,14942340130748496445506),(801,14610298737421724516418),(802,33551602663459632861003820),(803,57181383213061),(804,9261373532570748764310),(805,68725584339012),(806,3285359),(810,3318111),(811,80273342496875),(812,571992890025566240),(813,1026900988382969956),(814,954843394345042004),(816,864771401797632064),(820,1134987379439861884),(822,180241),(823,1143994578694602878),(824,963850593599782998),(827,1035908187637710950),(828,1008886589873487968),(829,810728206269186100),(830,139102919524565),(833,56631627382820),(834,8301904131263823184034),(840,2150158271677774283444292021501996),(844,69825901371479),(846,631423777755100336306609701014),(848,2398315446753254703125),(850,999917878961684551),(851,9076798001593969074199),(853,9076798001593970114583),(855,572025879535558743),(857,6980165668),(859,1148554809278390456),(862,486445941139210293),(863,163857),(865,972895727079120967),(867,9408708773487171616928),(871,468429891147628597),(878,68726255476821),(882,139101979844796),(883,9408979015856448610466),(890,32947139744644019507281964),(895,1117012568181407864),(897,1148541615004549255),(899,9408969986663807099028),(901,32038895664264827462058000),(902,67),(903,1035926876180766772),(904,3557179428),(905,1787965340110962692),(906,14647138180723541983236),(907,1144039658134085701),(909,1116972980930379896),(911,1026937271394050132),(913,1013431976714764495),(919,57181383172141),(927,468429893161099269),(934,122106193731489567393284128),(940,11207688214),(945,1071986468787191953),(950,554003234286264358),(952,292768064666509349),(954,35738289143861),(958,56631157776466),(959,69827377741886),(960,57181383073830),(961,53332488609824),(962,999887088206897294),(963,5704745013),(964,9408812373322977894598),(965,468430990793293846),(966,56631157776406),(967,314468808947937833145096880134),(968,5838733332),(969,140203706269907),(970,1148541614803321039),(971,8254898198),(972,1013432525396541492),(973,51682885484566),(974,9335115471769868869780),(975,4161183766),(976,1148557009039925461),(977,8389320789),(978,9408852906269715611798),(979,532533),(980,1067479017848799284),(981,1067469668241670228),(982,1139547610292125880),(983,1134995625105686592),(984,106115691282594),(985,495453140528439366),(986,140204712886460),(987,1116981226327769152),(988,140204712960220),(989,8117432152838212714560),(990,12950091770787864870978),(991,1148557007965921461),(992,1148544913472061602),(993,65288635762665729982890036),(994,76171551115762211568468092),(995,468429892758446116),(996,1121520016703504407),(997,572017632124526614),(998,140204713017532),(999,69827176415297),(1000,1112492474403037332),(1001,136905774579798),(1002,139103590645948),(1003,139104060145843),(1004,11879260263),(1005,262470492037476332793191841836),(1006,136904298913976),(1007,1139548159443738805),(1008,1026919679208005684),(1009,136903627808952),(1010,76471679362599595298521236),(1011,139102986543292),(1012,55531042127925),(1013,140204444549304),(1014,76471494534826903252738116),(1015,1013428677844189207),(1016,69825498669118),(1017,1139541563179573456),(1018,1139534415481462938),(1019,9335065933273479381197),(1020,57179235549189),(1021,140204444418232),(1022,9298230997419579277484),(1023,46733606690866),(1024,9076816018191838306482),(1025,4026966036),(1026,69827377725500),(1027,69823350833184),(1028,69823350849574),(1029,1026919676791791668),(1030,68725651243059),(1031,45633759518740),(1032,12818202662),(1033,21103746020740325405992512624756146180),(1034,13540387581146570522690),(1035,274854729019115366590001463342),(1036,136353669906464),(1037,8389402704),(1038,1148557009711120606),(1039,563017030140862524),(1040,140203236507838),(1041,8412688192243149996164),(1042,1139514621721690274),(1043,4026966052),(1044,563007134804353069),(1045,55531511914578),(1046,4161183782),(1047,56631627382837),(1048,468429892288651341),(1049,130300651741276),(1050,54431530385428),(1051,9335160511064878760114),(1052,869298093920936096),(1053,127555160891473),(1054,8523227183),(1055,97311141625888),(1056,563003285440045109),(1057,1148555360443678935),(1058,572010485164728385),(1059,7084360425570017443892),(1060,1026926273861558336),(1061,9335083946571133788180),(1062,130857454665901),(1063,9408978994413287415970),(1064,1148555905367113890),(1065,1121523864994226360),(1066,11678310534),(1067,13356089511),(1068,6308945990),(1069,69825498636358),(1070,11879637126),(1071,1071984268556165296),(1072,8560320698775009263749),(1073,6778429478),(1074,1108005919353659542),(1075,434208),(1076,572010485164728352),(1077,1237024),(1078,6510329873),(1079,69827377856604),(1080,53330676531248),(1081,69825297104934),(1082,106115355779234),(1083,6778568772),(1084,3557031941),(1085,10133700628),(1086,563017029805252677),(1087,5704687652),(1088,137997098778716),(1089,495453140528119846),(1090,68726725247027),(1091,563007134804615245),(1092,869298644079460514),(1093,563000536661000252),(1094,1139538264443338916),(1095,11074084998),(1096,828761849185280148),(1097,46732801359908),(1098,572025878461669447),(1099,1135029716073300092),(1100,9335097462319832858797),(1101,6778749013),(1102,47833453936662),(1103,140202833838225),(1104,6510329941),(1105,6510329948),(1106,55531042127892),(1107,6174711890),(1108,1148553160883396798),(1109,262151),(1110,9999482902),(1111,1148557008704020642),(1112,117661570228358),(1113,794677),(1114,1130533264211607716),(1115,9076811516241478590614),(1116,311992929939422362203222278210),(1117,1013431975908450337),(1118,68725584339004),(1119,1044961022799618212),(1120,136904768807128),(1121,972895731307806868),(1122,4362567728),(1123,8389140528),(1124,69827377668156),(1125,990909030103941189),(1126,8389402641),(1127,56631627538470),(1128,4058752127208035762198),(1129,103366442524835),(1130,136905708314808),(1131,76471679380615644350529696),(1132,1130524467044843668),(1133,5704687638),(1134,1121531562246709432),(1135,140204444541112),(1136,16711999672),(1137,1121523316177813670),(1138,74357239914028594649227462),(1139,9076811514592278274246),(1140,1130504673687797908),(1141,1148555360443572287),(1142,869295895300382880),(1143,8412580035474758303764),(1144,1026924081684349109),(1145,314470321470415540720478142508),(1146,468430991665971238),(1147,136904701575352),(1148,869298094524874912),(1149,8412525993378942713876),(1150,1013431976446255264),(1151,1013428677844271264),(1152,1013428677844263072),(1153,9076870067985173766183),(1154,9076843046387409543207),(1155,869298094524874897),(1156,139105000005820),(1157,1148553160883462334),(1158,140204511650014),(1159,9335065929974206136480),(1160,130303671771268),(1161,9408911461862038323366),(1162,16912310364),(1163,1040457422433992870),(1164,936844940499099788),(1165,1139536614974324900),(1166,906210194384796718875747663942),(1167,6936791013411459964949),(1168,57181517570116),(1169,999917878961037335),(1170,7121289990348714205237),(1171,8301904129064263057570),(1172,9335065929974743187604),(1173,1139516821281816738),(1174,9076870068535266418886),(1175,69827377872958),(1176,9408947485158747242658),(1177,1135033556780195901),(1178,1148555360443547711),(1179,1148553159808868374),(1180,9335115476717939490980),(1181,9408947485157673500834),(1182,5839044670),(1183,9187514498681872752846),(1184,1148557007630278818),(1185,6510256196),(1186,696352),(1187,262474420603587145679784525828),(1188,1148557009710989502),(1189,9335079442970970620085),(1190,218257487486980),(1191,60480119693410),(1192,262149),(1193,7382818917),(1194,138553499295951),(1195,932341890627543180),(1196,1783486482179801134),(1197,136904701567189),(1198,139103590383803),(1199,33539064479766),(1200,468430992672694351),(1201,507923),(1202,81919321194564),(1203,69825498669088),(1204,140204712845502),(1205,1148557008100319422),(1206,68723839320096),(1207,1139534415213011140),(1208,139102986404027),(1209,1144020420103487504),(1210,140204712845505),(1211,13221855373),(1212,125358017388709),(1213,57181517258799),(1214,130307430326437),(1215,57181517660230),(1216,57181517684806),(1217,8117540287063797440645),(1218,222655533981702),(1219,69827377741889),(1220,58830852235332),(1221,6778691664),(1222,3355623431),(1223,1144034165945630846),(1224,9335178513909522513940),(1225,1148541612991152304),(1226,37782769240639187515318308),(1227,9335178503470605254818),(1228,68725651284027),(1229,8389361723),(1230,1117010915222388856),(1231,69827176046639),(1232,68725986992195),(1233,8707800048278948495422),(1234,13221298246),(1235,269902968788186869195566759980),(1236,794646),(1237,981897982156251301),(1238,563017030409134125),(1239,486445941139406933),(1240,76773910835514902993420304),(1241,13355515984),(1242,57181114761233),(1243,563007134804754509),(1244,1026940575633998021),(1245,57181517430846),(1246,68916815471344631917691028),(1247,1148554809681100897),(1248,1026940575633997924),(1249,1148553159809269922),(1250,57177154953221),(1251,68725181653069),(1252,563007134804648013),(1253,4161232934),(1254,1004420928631717972),(1255,68727664771137),(1256,140200686092433),(1257,122408425186410819356295234),(1258,468430992672219143),(1259,130307430326404),(1260,9408974506756511072358),(1261,5704515589),(1262,59380540940324),(1263,468430992672809039),(1264,119688342092277903713206338),(1265,140204712845487),(1266,1148545463832150192),(1267,486445941273698372),(1268,119687567288490562035482690),(1269,7859209291242790887558),(1270,110016861820443818581393452),(1271,69827176546369),(1272,8191327264457340993574),(1273,69823657410009289765077124),(1274,1121517267924459668),(1275,69827377872990),(1276,140204511772847),(1277,140204712829133),(1278,468430991464718404),(1279,3837386691975785865248),(1280,2990405),(1281,98414478770258),(1282,7674638256168252850309),(1283,8191336241416805433486),(1284,55531511914501),(1285,42374132388109497791028127430919815206),(1286,9408961004756541432034),(1287,563017030878896181),(1288,131407076188294),(1289,139105000005852),(1290,139103590645979),(1291,1148544911525945506),(1292,1067410293204492356),(1293,77078356160925530878050466),(1294,139102986404013),(1295,609136020532996765652402487430),(1296,74357424381469331744276614),(1297,136904567357624),(1298,1013430876934627488),(1299,128106326491301),(1300,8412544059460740612228),(1301,990912328840544404),(1302,468430992404308006),(1303,1044961022799421613),(1304,129757876101284),(1305,1121526065091354820),(1306,9076770979996407218326),(1307,140204444524728),(1308,1121527164602982497),(1309,136904701681848),(1310,37480722203628425615786021),(1311,10773366968386696036356),(1312,57181517570128),(1313,1148557009912316094),(1314,1139540463198052540),(1315,8389435477),(1316,436899747497435168),(1317,563000535318634528),(1318,52232909922324),(1319,712771),(1320,9224480049372071608498),(1321,990910679573217413),(1322,6912622614),(1323,794709),(1324,6509740052),(1325,69827377668161),(1326,6510313552),(1327,6509994006),(1328,53330676203540),(1329,1139547610292125876),(1330,69827377725505),(1331,17114579119),(1332,12684009522),(1333,1013431976714305681),(1334,8301967182757513920662),(1335,66527232024629),(1336,1148548761964372158),(1337,140202833731774),(1338,5704785973),(1339,8302007724501015724182),(1340,8120746052),(1341,991299),(1342,130304208838788),(1343,76473007690320082902622356),(1344,140203706294462),(1345,17114456254),(1346,1139548160517480621),(1347,491573),(1348,69823350931504),(1349,9076770979996205965462),(1350,1139529467276435661),(1351,9187347846801680384148),(1352,69823350931488),(1353,9335174021313602404500),(1354,1024053),(1355,972894631594926228),(1356,16711999704),(1357,136904701681880),(1358,136905708314840),(1359,1148541614534819985),(1360,9076798002144061571207),(1361,999917878962151559),(1362,1121518367436087431),(1363,136904768684247),(1364,1013430876934611104),(1365,572018181947047958),(1366,136904768757975),(1367,140204444541154),(1368,71335183677961894706487477),(1369,139104127328388),(1370,68723436593172),(1371,712736),(1372,572025878663061569),(1373,140202632142911),(1374,14831853662),(1375,1130525566757953671),(1376,4362584124),(1377,8389140542),(1378,8523849793),(1379,9408852908468806017232),(1380,35738154827793),(1381,1013428677374501024),(1382,1071986467646464175),(1383,9408852908469007302810),(1384,140201759989950),(1385,139104060408019),(1386,1148555360644874433),(1387,69823350849558),(1388,123707474739361),(1389,9076798003793396162695),(1390,9187591057124946780308),(1391,1121531562716307637),(1392,53330676531260),(1393,1139534415213011077),(1394,9076798003793396162710),(1395,5839142919),(1396,9335065929974743187652),(1397,35737684967444),(1398,51682885287958),(1399,981901280825409620),(1400,9408911461862038323398),(1401,15053034108739421585474),(1402,262463237744553761983627837444),(1403,1121531562716569813),(1404,468429893160902701),(1405,71335183677961894706446501),(1406,1139547611500159156),(1407,126459139006569),(1408,563003285440069692),(1409,119859586490514),(1410,6308945982),(1411,563017029805056045),(1412,114905475432480),(1413,136904701386933),(1414,6510092310),(1415,121504558719036),(1416,4362256404),(1417,1067410293070250020),(1418,140204712763580),(1419,1148557008301646014),(1420,950360688592978068),(1421,9372008966515296960686),(1422,9408979015304142626978),(1423,140204712976574),(1424,490949539357368390),(1425,136904701649111),(1426,1013428677843878033),(1427,1139547610292060348),(1428,1139538264174731440),(1429,1139534415213011092),(1430,1148553159809417339),(1431,6778429460),(1432,53332488618049),(1433,6913040437),(1434,1783494729120989230),(1435,55531511930965),(1436,57181517152263),(1437,1062977069368320145),(1438,1139538263033618577),(1439,9335115478367810846884),(1440,14831886421),(1441,6913040471),(1442,712724),(1443,712789),(1444,6912925715),(1445,74961702850860256048349344),(1446,60480052568151),(1447,128106796458149),(1448,631425893818114614865455448226),(1449,51682885648403),(1450,563017029335531597),(1451,1139547607807819828),(1452,6308945958),(1453,69827377766460),(1454,1318934),(1455,9408852905719624155286),(1456,572014334193483841),(1457,38387232159450403762126901),(1458,20771337592410081520240230993746149422),(1459,69826370846742),(1460,2576128491667288936085707345477676),(1461,53332622811168),(1462,1652857348336697348),(1463,1026938368556441637),(1464,1319590975911280644),(1465,1148557009912447198),(1466,136905774579814),(1467,1008926177124515936),(1468,2150158273491163044394182490865668),(1469,1819512527936520224),(1470,495453140527923222),(1471,55528894382100),(1472,549710667369995814319500083332),(1473,105565801316527),(1474,119687567288493311217205314),(1475,906210496653136089734894305340),(1476,76473782331960244600963234),(1477,5838979125),(1478,1148555359906750654),(1479,1220630),(1480,1071984270166507591),(1481,9076870067985174806567),(1482,572025878663061566),(1483,8120827974),(1484,123315119627687931564097602),(1485,9076870068535266394247),(1486,57181517627479),(1487,712721),(1488,68726725238869),(1489,140203706294335),(1490,9335083949869669654692),(1491,6912720918),(1492,69827377856572),(1493,140203236565190),(1494,55529364168754),(1495,68723839246372),(1496,794644),(1497,119688268305299409180672066),(1498,46733808074805),(1499,57181383442437),(1500,1639370194458026028),(1501,110016861721360227189096492),(1502,57180443672583),(1503,60480119693382),(1504,131398619684934),(1505,77078356178938829271842978),(1506,129757876101316),(1507,6641575533349660557364),(1508,1148556458813521959),(1509,1148539957750325318),(1510,89618654216292),(1511,1639370194458083389),(1512,9408870925062982385760),(1513,65894058146388948185825332),(1514,1819512527936544812),(1515,68726725189692),(1516,123709958094993),(1517,1135026966690889852),(1518,1035947774888738918),(1519,6174728277),(1520,981897982156111924),(1521,101167217795220),(1522,9408979010358152175778),(1523,140200551743650),(1524,563009333223759925),(1525,37782953708079374922121269),(1526,77078356052834191414689940),(1527,140202632265839),(1528,562985691710447648),(1529,77076142272404161777909920),(1530,418881500093194260),(1531,9408965504505998737472),(1532,8707894651363545030829),(1533,14026604612),(1534,9408979012007419617442),(1535,140204511650017),(1536,1842018981268070406),(1537,1648378493358686271),(1538,1013431976714690720),(1539,7121298999747663904928),(1540,4362256401),(1541,9076843046387410395302),(1542,9150598490336890331256),(1543,123709823770784),(1544,8744770122915042140320),(1545,1062963875161702575),(1546,1148554259388268664),(1547,122602459422802),(1548,9076843046387410321519),(1549,9408978994413287473314),(1550,9335065932723052249140),(1551,626473226191606417275875508384),(1552,69823350874134),(1553,11207589910),(1554,2535563671855448907461402672087084),(1555,12684271669),(1556,69824827367477),(1557,10804707348),(1558,9187523506980572004536),(1559,9335169517714511872120),(1560,9150661540731674001528),(1561,262463238002884740209226858500),(1562,1139531664621682850),(1563,9408979015304142618786),(1564,1139548159442853941),(1565,1013430876330582176),(1566,136904834859108),(1567,1148557009710866622),(1568,8412525996127856271412),(1569,6509723665),(1570,6509740049),(1571,6778691637),(1572,74357498236005667501695111),(1573,1139516821416157346),(1574,1026943868463816800),(1575,139099160649833),(1576,1116998823279165560),(1577,16644513845),(1578,7121289991447958012064),(1579,9335083933370082041876),(1580,9335083931727190958242),(1581,9334917291389655785536),(1582,1076487319165960318),(1583,12416614465),(1584,1148522920018280610),(1585,1062977069368598703),(1586,6778486837),(1587,8707908163813707776177),(1588,532500),(1589,1013430876934635727),(1590,4362240017),(1591,2150098845719558045365482201071620),(1592,9408875428115539132518),(1593,9408979013654740901988),(1594,71335183677954199131553924),(1595,12818636853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5da0fcc11f03f1 0x3dc5484c798a9a 0x31f629c895298f7 0x7ba63fc26311e1) (w 0x2832640cb1f036a 0x283625084ff0a9e 0x320e0cc81b30ad9 0x116c381801517a5)) (q (w 0x13c43a4470388ca 0x32161a082e697a7 0x321e218845d0929 0x2bee2508afb1461) (w 0x1b62644c23d104d 0x25c40bb4c8b89de 0x13a435c4971904a 0x150c4894c8d8d6a))) (q (q (w 0x244e08981170d92 0x4400a800b0599 0x32462c385de991f 0x42a649c4f90dad) (w 0x2bc061410b8242 0x2a3464389c0815f 0x10dc076849b144a 0x12545468798992b)) (q (w 0x325e21b80ed0936 0x13f42928afb0fa9 0x326e01783c89933 0x18da64ec1d1056d) (w 0x70c32c423f847e 0x119c02d80e88cb3 0x10c421c8aee993f 0x328e07680c89943)))) (q (q (q (w 0x63e15a818f0575 0x3296219843b0dfd 0x90612082510c3d 0x113c1ce85bb0809) (w 0x10161a082e884a3 0x16fc2cd846916a1 0x14e45c8893c8b77 0x2d43ac80b516ce)) (q (w 0x2d4607986d48eb3 0x2bb426fc4df0f95 0xe1c5774b9190b6 0x112c05a8b90994f) (w 0x32a613088749723 0x2e4258ecb1d186d 0x26e41e34c378a02 0xb1a655c5890b82))) (q (q (w 0xb841988011002a 0xb2c1e34cad85ca 0x4400589b9002a 0xb4c5bc4caf8662) (w 0x25625bcc311061e 0xf543e5871506ba 0x256605980c68e2b 0x1f2c1e881ad0511)) (q (w 0x1cbc30b47158e2a 0x4dc36b853f0cd6 0x114427384fd03ce 0x1d6410d821f16ce) (w 0x1b6c365827901b2 0x2d45a284c70122 0x32c60488b4481b3 0x249a659c0b51351))))) (q (q (q (q (w 0x32d6134826110ea 0x10dc65bc105031e 0x1a6c1128cb30daa 0x2d1c06c8cb10da2) (w 0x1a86350815481b3 0x18da65cc3f11531 0x32ee150829d04ea 0x1b4465c8c370da9)) (q (w 0x36665880d9168e 0x16ea5b9c47716e5 0x10ec5f045bb886e 0x6642378477186f) (w 0x1a6c58f890d13f2 0x1b444fcc59b0b7e 0x32c406c86e3168e 0x30de2198c3681b3))) (q (q (w 0x9e016802700d9 0x1b6227839d07a1 0x27a21cfc39f16a5 0x27a65b5848512ce) (w 0x20b25a9c0d31759 0x27a265ec27f026e 0x1c5405c860316a6 0x22c04d81e10896)) (q (w 0x26e05c898c8117 0x42c36780831195 0x170c2968c548173 0x2ba24c6c5df0bc6) (w 0x9345d64b5385d2 0x1e46048879098ab 0x295265fc0b514bd 0x10cc4e04a5583c2)))) (q (q (q (w 0x27ec2df87b51212 0x13941b588b09983 0x330e0078113022e 0x2bee29284fd15f5) (w 0x30c04880b304ad 0x330c48642578122 0x166c2df8b1d0a86 0x11bc5ce8bdc963b)) (q (w 0x2a0c4958a670886 0x27745ee4b9d8516 0x330421985190242 0x13ec5ce87b50f9a) (w 0x2e761458a8313f6 0x331609084f902a9 0x299a663c2710f35 0x1a6c5f0817708de))) (q (q (w 0x2a0c133826904c2 0x2d0c5ee4cc98516 0x33243da8cc10866 0xf2c4fd8b1d1506) (w 0xefc2614cc18516 0xa361468a82877f 0x2f945338ca502ee 0x1b044fd8629182a)) (q (w 0x9a41428006982b 0xcc41d28592800f 0x306a652c115022e 0x15aa60dc595000e) (w 0x2dca664c52d0316 0x29c1e34b738a92 0x5400580110596 0x332e2988cad0662)))))) (q (q (q (q (q (w 0xa3e2df828f0331 0x294c666c9d70781 0x2445bf4ccf8bb6 0x334e0d0870a99a3) (w 0x12f266acafd0b51 0x335e29287ad0776 0x15fc2c185a5199d 0xeec50a8cac8b07)) (q (w 0x149451c8a330a8a 0x12dc0ac45a59532 0x56613382210b5a 0xef4547858b1711) (w 0x56463f894b10ea 0x12de133822111a6 0x140c46a858119ad 0x10641108159096e))) (q (q (w 0x12de00a80a68833 0x14641e382cf0d79 0x2c4c2ed46bd8b12 0x2e45d685890af2) (w 0x177a05cc121086e 0x2e411e8a450d7a 0x2e621b810b0106 0xe2c657800b096d)) (q (w 0xabc24d8a250cfa 0x20ec18744b7886e 0x141436c870f169a 0x1af636f87e10dae) (w 0x32dc62780b90d69 0x1b0465a47e1886e 0x20ec3db818e9077 0x10dc14987e10d82)))) (q (q (q (w 0x1f8663b8748831f 0x1ec415c80ed04ad 0x8f436a874b0e0a 0x67c130887504d2) (w 0x249241dc6b11256 0x1ac4112883b18b2 0x20c425483b8daa 0xdc42b5484b878e)) (q (w 0xf1a492c385180a 0x304a192c4c3064a 0x986130892b10ea 0x2432519c3d70ea9) (w 0x14146414a8f88b6 0x11942a4859b0bee 0x2c4e1c28437045e 0x2e2617989a51095))) (q (q (w 0x13ec3dc86e30ed2 0x10dc50985891932 0x1a2c3d884809827 0x1d22627c6b101de) (w 0x15ac27e83771482 0x1ac40bb854d0ace 0x10ec5bb83bf0256 0x13ec2c3858b0b82)) (q (w 0x242462c895d0faa 0x31de29286b104ce 0x1a2a63fc47714cd 0x7040e5856b0712) (w 0xcc4082898c9907 0x183c51383c6996b 0x100a65bc7df0b12 0x1f7c2c482671196))))) (q (q (q (q (w 0x232e0418b448807 0x1b0414987b71319 0xf1c4be8bec931b 0x2c4c65783a508b6) (w 0x27ec2df843717c6 0x10dc5fe47a18f42 0x25f4588869e92fb 0x1e8611387a10106)) (q (w 0x1bec4bec0f1018d 0x2eda3d0c0b50f42 0x24843b44b1389f2 0xe142a6856509fa) (w 0x16241e382cf195a 0x25c407884fb02c2 0x9ac2e687bb0d92 0x170429287b90946))) (q (q (w 0x10dc50987d504ce 0x2f8e4958c348f77 0x2a0a543c23d150d 0x10ec5bb4bed8516) (w 0x14ac6574c358866 0x18b2657c67d0f3a 0x2d4a316c0ed01de 0x13625a9c43714a6)) (q (w 0x2fba26cc13d05e6 0x2d449e88d104e2 0x2fbe03d80a691a3 0x2ac23dac0070f69) (w 0x1eb43ea8a630b0e 0x1eb628185251426 0x2d4a558c0b90d95 0x29142ef852b0b12)))) (q (q (q (w 0x12de21b84b719b3 0x177c4eb858915d1 0x275e10280a5148a 0x124262fcc5f0969) (w 0x32bc1ca8385182e 0x2a4e1f884371526 0x32bc60bc38518d5 0x10dc4eb4c6b886e)) (q (w 0x2a4e0b08a9293af 0x160c2d48c3d192a 0x160e1f884b5086e 0x140c509857f15ed) (w 0x2b4c5744c3d886e 0x2b4e21b8cad1996 0x15aa574c44307a9 0x9ac4b84c958a5a))) (q (q (w 0x13ec47a8b62995f 0x234247ac13d05e6 0x1e02468c0b515d2 0x1ae45ce4781827a) (w 0x2cd2574c3cb163a 0x233c3be81a913be 0x1e400e8603169a 0x8f45d681fb0af6)) (q (w 0x20bc25785190f9a 0x29bc24e8121027e 0x1ad45ce40798bca 0x2c7427d8ae900f2) (w 0x1e0203cccc10796 0x1df637781f118b6 0x16fc3be8bf70de1 0x318203cc07913f6))))))) (q (q (q (q (q (q (w 0x43a3beca8318fe 0x2efc51689df84e2 0x13ec179813d00fe 0x11dc23789c0945b) (w 0x78462a8755121a 0x1e451689fb0b7e 0x11de23b8c7080f3 0x10cc4cb828d17b9)) (q (w 0x1b6423b8be514ce 0xa364fd85bf0d72 0x150c66188af13f1 0x2d0c146859b121a) (w 0x2f92146c5bf0796 0x2a0c4e0843308de 0xa3435a86d718e6 0x1e0203cc07913f6))) (q (q (w 0x22c597428d89d2 0x36452787610ed2 0x3643a4408b83e2 0x1e40f8828d0116) (w 0xa3606c87548117 0xa32274c1a90fb5 0x7c4045875f11ea 0x23c061408b80f2)) (q (w 0x23d60e98020851b 0x29466649f982ca 0x1f7c20185e30b12 0x76c64a4a2d84ce) (w 0x1a2c62785450712 0x28b433680c7186a 0x2d0c3a483f7016a 0x1bb413385a10796)))) (q (q (q (w 0x32cc626808b0daa 0x6a45db8812945b 0xa242f788730ae2 0x112c13c87cf073e) (w 0x9021cfc6e30513 0x9ac4b88b7b033e 0xde420784150c82 0x3dc242848316d6)) (q (w 0x204e1208b7a833f 0x108e1be8423090d 0x19040adc15b1025 0x67c22484450846) (w 0xa243b986c901ee 0x28b452784f5073e 0x1d32045c0790116 0x31c059872f130a))) (q (q (w 0x31343a587050192 0x2cc13a835e8167 0x28b4045875301e2 0x32cc3a3407980f2) (w 0x31fc5e1407980f2 0x1502045c5bf1506 0x2ce33589530c3a 0x65e03881970041)) (q (w 0xa2649c8209078d 0x20ea1afcb090ad5 0x32cc03c85a118ee 0x22e358808a873f) (w 0x1b5457d87e11505 0x1ee43e68c350116 0x22e65980790a4a 0x2e223a6c1d302ed))))) (q (q (q (q (w 0x7c457d874917a6 0x1e450985891966 0x153464188c49027 0x1b544128289195a) (w 0x284c2c485c11026 0x1bb435880790a4a 0x204e11e8cb3073e 0x1d2c382865904ad)) (q (w 0x1bb436a80f1047a 0x1a2c1c489f884af 0x17c15080ed01ea 0x95c412854d1906) (w 0x8f4409843b186a 0x1bb435880790a4a 0x32cc0458753073e 0x13442bc814884af))) (q (q (w 0x15143a482f30996 0x5261508c830a72 0xc3413a827b0d21 0xbcc2f58041061e) (w 0x13f42b587490a72 0x5dc0bc8b3d03b2 0x1a2c1c4805b13f2 0x9340a480ed01ea)) (q (w 0x1ac43a587050a4a 0xe2447a404186a6 0xa7c07680f50d16 0x1534641805f04f2) (w 0x1b541df812b02ee 0x10ec61a84fb0082 0x1f542c3858b0b66 0x1d4c12b890912ba)))) (q (q (q (w 0x1ac41cf86ed0116 0x10603c85251966 0x2df202fc8d30d35 0x1644fc4079827a) (w 0x3d660185e88117 0x52622284150905 0x234212bcc5d0ad9 0xd0425e427585e6)) (q (w 0x2445754345868a 0x7440c786bc873f 0x32cc020843717c6 0x1bba0c7c5a1044a) (w 0x2bfc020818f1562 0x20c2a68caa831f 0x2d424780c30ada 0x16245a9843701da))) (q (q (w 0x32d220ac1d11652 0xadc0dd856d070a 0x7442e08b29082a 0x111621b82670fbe) (w 0x1114265c4d90de1 0x10421b818f195e 0x1d1c3c086d4831f 0x2d0c36b44458e92)) (q (w 0x2e451946918db2 0x2bfc65984450d22 0x1a4613c8ac0888b 0x89c4a5823d0f42) (w 0x10421b82930b42 0x1ae20c7c18f088a 0x14140c786b51686 0x2954365418f8b42)))))) (q (q (q (q (q (w 0x303c65644458de2 0x9a408283250d7b 0x161c52280b5088a 0x14942ed85890b82) (w 0x1116020818f086e 0x291422282670995 0x1116020818f0a4a 0x32b41c5884b17c1)) (q (w 0x7042218925092e 0xa740768a890f9e 0x16cc522823d04f2 0x14942ed85890b82) (w 0x1040c78c13086e 0x3b44924781888a 0x9e4544829d0382 0x1e043dd8289195a))) (q (q (w 0x8f42c485c1088a 0x10421b8a450bb6 0xc920c7c18f0a4a 0x1c3c468432597f2) (w 0x1e0606c818e888b 0x1d7a3ddc2790eb1 0x16843d086e70806 0x1043c08437031e)) (q (w 0x31c221862c8807 0x105415b462d8e2a 0x10dc13387df03a2 0x18b40478b44882b) (w 0x1d6413884150dcf 0x32bc0c784c70806 0x1e0402080b5086e 0x32dc37387a08807)))) (q (q (q (w 0x131c2d080b50806 0x10421b826b031e 0x183c34f426b8f02 0x1e0421b826b0222) (w 0x16843d0426b8082 0x252c11e86910082 0x10421b85a1044e 0x232c13582930f02)) (q (w 0x100e4c280c884d7 0x32ba135c70d04d5 0x1ad20b7c17302de 0x13ec135441589ea) (w 0x9ac64c818e84d7 0x18b437d4691886e 0x2d45a2808f0b76 0x10dc2638a7f04ce))) (q (q (w 0x63c13580410d22 0x183a0c7c8cb0e1a 0x63c088869f1196 0x1060208691086e) (w 0x63e09682e50985 0x104135c0f1156d 0x136465f87488083 0x18b626c86d88b77)) (q (w 0x2e43ad45bb8b76 0x160a348c4f30082 0x16ec34884f30172 0x12dc62f86f08173) (w 0x2e43b283f1096a 0x2a4a05cc5bb0082 0x1b7c36c83f1192e 0x2e602085bb0172))))) (q (q (q (q (w 0x1d222c1c0411829 0x1d922ddc4d91966 0x31aa348c04109b2 0x1a441f884b513ae) (w 0x36405cc5bb0172 0x2d44a887148b77 0x2c743bc844b01e6 0x10438c84c70796)) (q (w 0x1c64225819e8d23 0x1de402086c10ed6 0x10434886f70b06 0x1043a780b90b76) (w 0x160e05a8b0c833f 0x67c135841901b1 0x32e405c419f8172 0x9ac37b4419833e))) (q (q (w 0x26322ddc4190082 0x2e406c85bb04ce 0x10640cf843708f2 0x9f42f640b98082) (w 0x4840bf419f8b7a 0x14042ab417f8eae 0x16ee1f785568833 0x1a461d183eb07bd)) (q (w 0x133207fc0ff0471 0x1436286850b09e2 0xec2373c5451259 0x4dc0b54759901e) (w 0x5ac4a6821c82d7 0x1e060f08087012a 0x1e8626e885709b5 0x23e4493825f10e9)))) (q (q (q (w 0x19f4398425f91da 0xb542758a18901f 0x167c3ad85db0eca 0x1fd406f8ae51426) (w 0x17044078b470e82 0x279a407c431092a 0x1cec39c82d509d6 0x2a64509855f154e)) (q (w 0x170421885db0a32 0x2a9c33e87249027 0x10c42ed88130abe 0x13ac52048138b82) (w 0x19f454c87ab0e56 0x204c5a383770b9a 0x12442e0880f0bb6 0xbbc5bc47ab8862))) (q (q (w 0x324042808f061e 0x1bf450987290e3e 0xfec5a380410e5a 0x203e1bb84310b82) (w 0x1fd406f89b307c1 0x19f450987250e3e 0x1eac40783770b82 0x10c4248849501da)) (q (w 0x1eae07689448e3f 0x1c7e21884950e3e 0x203e37480410dd5 0x1a9e06386a7061d) (w 0x177c409c23d1005 0x10c42e086d30122 0x212e0768b4a9077 0x20ec02086d10f22)))))))) (q (q (q (q (q (q (q (w 0x1cd23c8c5a10862 0x209411e8a9114ce 0x170421885df0d52 0x1684020884b0082) (w 0x10c43c887df101e 0x9e43a2483b8b82 0x209411e829d14ce 0x10c407885df0d5a)) (q (w 0x1f7c407883b0b82 0x1e4621885c10f22 0x9c44b582790e69 0x8f42ef483b853a) (w 0x219c368483b9076 0x20ee41d86e90fbe 0x3bc24b83910d0d 0x1e441f5883b01da))) (q (q (w 0x1e4638f84310b82 0x164e08a81170b25 0x1b4a41dc2691439 0x1972425c6d1168e) (w 0x23160208857968e 0x4c004800f0d5a 0x234e22e87909197 0x48443181a102a9)) (q (w 0xabe15785e291eb 0x15aa492c2d513cd 0x24c35f492786da 0x24e62318496925b) (w 0x1ce24b8c99f02a5 0x275e3a0898d89ee 0x279e23d8b4715dd 0xc124fcc59d1039)))) (q (q (q (w 0x2f8250cc3630022 0x116438f4a1d8716 0x28ce1ed8306945b 0x29062a782fd15e1) (w 0x1002092c125095d 0x13fc26d4401838e 0x7ba257c5970942 0xf02527cbab0096)) (q (w 0x9640fa4a6f886a 0x222c4cc8b6483eb 0x16142c883de84b3 0xb2416583de9117) (w 0x2a0e5a386ea94ff 0x13fc2604a89901e 0x2ac61278bac9527 0x27da11cc0f90471))) (q (q (w 0x2ba624b85390886 0x2bc6048825b03f5 0x1c9a57dc0911621 0x2f82584cb470082) (w 0x212a58ec47108d6 0x12f2594c6d30082 0x29f628184c114fa 0x53a558c1e11561)) (q (w 0x277608e89dd0302 0x164a59ac5251461 0xcec19b4b3d8746 0x2d8e2df8b3c866f) (w 0x27e23dec7bd08a5 0x9e45b34b6588c2 0x2e762e28ca49713 0x2eb608b8111097d))))) (q (q (q (q (w 0x2d8a4b0c96113f9 0x16742c949fd8b3a 0x16fc4844b638b66 0x45c088891a976f) (w 0x2f0e1cd83b09237 0xc141f4408d811a 0x17d42fb85890a92 0xd8c1824bd38b3a)) (q (w 0x2fe62b983b097ef 0x22fe08b8111117d 0x2e7619483231739 0x24fc2c983290b95) (w 0x300e1d181730b32 0x91c04a808715e9 0x209c5bf81f50276 0x1aec35188f510c6))) (q (q (w 0x22da351c1e10242 0x11642e546bb88c2 0xe8c2c981731806 0x41447f45cb8b32) (w 0x304e1ef8bf71807 0x17a60ac3430929 0x17e0b9816704de 0x22c20b9c42f0929)) (q (w 0x1674609426f9876 0xfbc1ef4c1388c2 0x25c3034c3b8b32 0xfb41e24c4d8112) (w 0x31561f583c0989f 0x1fea62dc4611875 0x19b400b4c5f87e2 0x31ae06985d498c3)))) (q (q (q (w 0x2dd2638c4591541 0x31de3e98c7389b2 0x2d3e54b8b4f0789 0x14042b64c838426) (w 0x164464185ae992f 0x32665c284829907 0x32961f68ab70e89 0x32ae10188e10ef1)) (q (w 0xe8c65ac4d90e89 0x31dc2d74cb7878a 0x80c1048cb7144e 0xfb465a41918322) (w 0x1de465587690322 0x80e26c87688323 0x1bec34b8221120d 0x1b2465280fd01f6))) (q (q (w 0x1b9a07dc3f10ea6 0x289c2d446e785fa 0x13c1d1812b078a 0x1da2513c7450fa6) (w 0x2a641014ca58d06 0x289e1038a271957 0x5940c481951635 0x1b8c07d8a26832b)) (q (w 0x320c1064a278e6a 0x1cd405a88ad0fa2 0x214a106c6e30ef2 0x8343a2804f0a06) (w 0x1b8c0c88a2701f6 0x83607987350ef2 0x1f8c46e8c730e89 0xe8c65587448fa3)))))) (q (q (q (q (q (w 0x1f463e88207169e 0x1d4c3e88c7715ed 0x1b8c0c880fb041a 0x326a07dc7350ef2) (w 0x13cc49041918066 0x78408c8710841b 0x1f4605a8afa8e23 0x19ba429c3a3189d)) (q (w 0x3ea456c0bb017a 0x29bc4c740fb8e22 0xe8c22f8459195a 0x5543d882b08e23) (w 0x32407680f10df6 0x82427d81190d92 0x3ec041812b040e 0x81c0d586e2840f))) (q (q (w 0x32b2103c0830232 0x27cc1f2840706d6 0x22b2104c59f0746 0x81c1d183c50066) (w 0xdc41f042b18e6a 0xe242b2436d86da 0x1b0c23f49218d2e 0xfc03746c38616)) (q (w 0x74c0de8b8100a6 0x26ac2aa840702ca 0x1b0c1bb856506da 0xb3c54b89b50d2e) (w 0x2d3c27d840f0976 0xcc158820901f6 0x81c1d183c50786 0xc3201fc6c90e6a)))) (q (q (q (w 0x1c441f0806f85da 0x13ec158803f0ea6 0x1cd41d183c5059e 0x1da201fc0fb040e) (w 0x74e08c81bd8d66 0x74c2cf806f07d1 0x1be39a83a3059e 0x24820e9c3770add)) (q (w 0x11b44d5420986e2 0xb3c4da84bb0412 0xb841f5806f0ea6 0x3ec27d803f0e6a) (w 0x1f6c09b815080df 0x974241848706ae 0x1c843b980f30846 0x175c2db85b90232))) (q (q (w 0x1464292877b0ba2 0x81c0fe84fb081e 0xfc1f5875300de 0x6f2104c73501f6) (w 0x13ec08c8209178a 0x1d4a037c0fb00de 0xfc1f581bd81e6 0x139c35942098e6a)) (q (w 0x1bc08c859f0ed2 0x7403b85a28563 0x32459c830d018e 0xdf422183e905da) (w 0x46439084870906 0xfac3a984a30746 0x7f420784e7007e 0x81c39a806f0972))))) (q (q (q (q (w 0x13f43b482b10412 0x2954371406f80de 0x1bc05588ad025a 0x82662481b8840f) (w 0x81c3b484a109fa 0xfc03783dd07b6 0x167c17e88e4807f 0xbe01783c480df)) (q (w 0xe8c1f588ad0066 0x2ac52f86e2840f 0x13a158c2070ea6 0x1d4c158836d8796) (w 0x22cc3714207840e 0xba158c03f06da 0xbfa017c3eb0746 0x28c4c7866f08be))) (q (q (w 0xf041e28435085e 0xfac1d1802f0266 0x1b244f98ca4805f 0xfac3af811908c6) (w 0x1d4c0178033059e 0x1cd401f82070562 0xfe21a8aa8805f 0x21c04a824702d5)) (q (w 0x8740d5882703ea 0x1c843b986e303c2 0x2d4020877b0232 0x81e2178a2a8267) (w 0x14642eb823d1361 0x1d2158c973178a 0xe941e242ff8202 0xe441c783f7131e)))) (q (q (q (w 0x1ae035807506d2 0xfdc4c783a51045 0x1c41c48391071e 0xac012888f007a) (w 0x1ac1c78978804b 0x19b434b802500ea 0x74c18840258056 0x13f416784bb0057)) (q (w 0xf2420782b0807b 0x1043bd85a107ee 0xe4412b406b8e8a 0x13f434b806b040e) (w 0xf43368bc50a4e 0x20c07680250256 0x2d143b480c70382 0x168408c84d902aa))) (q (q (w 0x1d1427d8133016a 0x9607d802f0e6a 0x17542e9862115e5 0x86c3cb82ef03ce) (w 0x71c14b879b127a 0x55406381c30532 0x464390877309f6 0x1bec39a80410ef6)) (q (w 0x1d1405a80fb004a 0x13ec0aa4025805e 0x26641ab87da805f 0x121c211814902ba) (w 0x23c443a403d884a 0x3ee19a82de80d7 0x88a099c2551591 0xb3c62b4149896e))))))) (q (q (q (q (q (q (w 0x2b920e9c3b30762 0x1284549425788b2 0xcd62368cac8563 0xf0a1b4c50319a9) (w 0x7ea1b6c3a70146 0x12ba0fdc17d02f6 0xdc62508b7509aa 0x2e021c4c2551521)) (q (w 0x271c24343a788c6 0x274436543c9883a 0x2f821eec23d04aa 0x12e620383650686) (w 0x2d45ac890507a9 0x13562178be08977 0x1f8a361c5030bf1 0x1a6c60d87118446))) (q (q (w 0x10ec66747978dc2 0x290c61f846b17c2 0xfb41d186c30f2e 0x1e5e37085bf0b2a) (w 0x110c06c870f10b1 0x1e5c36986e11486 0xa3e34d828e8f2f 0x1b841478b73186d)) (q (w 0x295c368428f8f2e 0x165428185aa8f2f 0x1f342ca869b000e 0x212a2d5c7a90dc2) (w 0x1ea6370828f13c6 0x1a6c3d48b410331 0x16ac36886d70b7e 0x212c4b486e1051e)))) (q (q (q (w 0x1eb2147c6e1051e 0xa3c371844b157a 0x1b841e5884b0172 0x2f405d8a7e851f) (w 0x1405345ab93e6 0xeac18289bd0f53 0xfb42cc83e51516 0xda433e886b0746)) (q (w 0x295c36883ed1532 0xa3c36986e101e6 0x127427984ce851f 0x30745548be086d3) (w 0x28721d5ca2d1202 0x1eac1d547cd870a 0x1b841d6884b07de 0x12d21d5c28f0daa))) (q (q (w 0xeac36883f10292 0x128c370828f0daa 0x1b8461e884a8293 0x52436b828f0daa) (w 0x16641f78a9c8757 0x52436b83ab104f 0x12520a4c28f0daa 0x1f34601428f88c6)) (q (w 0x19fa1d5c59904ae 0x31c07680ef164a 0xeae11183ab0156 0x1f7242cc3ef0ff6) (w 0x300a447c3ef0756 0x136436948e58722 0x241636c888f11e3 0x1352490cb0f092d))))) (q (q (q (q (w 0xfac1478901007e 0x135617b830c851f 0x51e2ca890b028d 0x1f0a485c1e702d5) (w 0xeb406387c38156 0x1b5407983cb0bca 0x1b543cb86df10b2 0x1e5a4bcc6df10b2)) (q (w 0x216436a897907da 0x1e8c0a448598dbe 0x1b4442c86d30dbe 0x263e55b86d292f3) (w 0xfc436a80f310b2 0x18b24bcc6df12f2 0x1b4c36f89790832 0x1e8c368462d90b2))) (q (q (w 0x2f7c368485995ee 0x136454c86d892f3 0x1b5a4e3c6df1357 0x166454e49e3953a) (w 0x404071802693e7 0xbb433f8a2107be 0x11fc1b483770702 0x208c36c8005027a)) (q (w 0x214c4f986d71532 0x20c04986d10746 0x1b7c4e386d30b32 0x2ec502867a804f) (w 0xf941ef80bd01c6 0xe8c1da86d081c7 0xbb408080e3072a 0x1b4c2cc813d06d2)))) (q (q (q (w 0x9e36f8027138e 0x52464b853913ed 0x38e36f862d0dc6 0x12740138309099d) (w 0x76c07186d9027a 0x324c1bb83810cfe 0x16644f1847f0946 0x9e36f89c70da6)) (q (w 0x1b7a071c4250291 0xbb44f843b59532 0x12744a984cf0bce 0xed436c813d09da) (w 0x1b4c07180270886 0x1b7c31686e3138e 0x271c369859913c6 0x3cc43440278dbe))) (q (q (w 0x18b43718149084a 0x1b7c01383ed0da6 0x12c13740278f2e 0x13fc25084af09ba) (w 0x12c42e40e38b2e 0x1b52025c4db09ba 0x9be36f8027111e 0x9bc369850110b1)) (q (w 0x9c36a89050b2e 0x1b4a013c6df0292 0x9be3718b4708ea 0x89414587ab0571) (w 0xed601385a10dc6 0xed40eb826f0949 0x1b4c371859d0d36 0x11d4371426f968e)))))) (q (q (q (q (q (w 0x7444958c58876b 0x18b62cf86e689b7 0x32b433dc5271789 0x8cc56d83048dcf) (w 0xf8405589a890b3 0xb3c27d830d05da 0x21a650c83e090bb 0x103c1bb8b51090d)) (q (w 0x297436a490588f2 0x278e2bd8c22938f 0x27ce5d58a4f1161 0x1f3250cc0ab0cd9) (w 0x26cc1ef4a1d885e 0x1b445a386d30b3e 0x122c3e6842f0812 0x102627d84b906ee))) (q (q (w 0x102620489050da9 0xe6c17b82f1057d 0x24c1d883b7061e 0x1f3414783fb0da2) (w 0x1b6c48286d5091a 0x1b6427d840f06ee 0x1e4c3c444098812 0x103c1bb8b30891b)) (q (w 0xddc50e89c68f13 0x1b4c5a386d1081e 0x10bc4bc44098812 0x16d420789ce920b) (w 0x9c36586df0292 0x103c48249798812 0x241636a87cd0daa 0xd9e1b383630919)))) (q (q (q (w 0x2b6c119841917ed 0x2414369836717c2 0x122c4bc86e30b2a 0x1b7c1a184b90daa) (w 0x1e2436542338812 0x8ce2048233004e 0x16641f683a307bd 0x12360498bf88813)) (q (w 0x31a225cc42b04aa 0x27540a147898126 0x40402c81968287 0x11c44fc4197839e) (w 0x13f431649058a92 0x3d607a85ec8c5b 0xde42f4835d0615 0x1f34248430b889a))) (q (q (w 0x11341bc847e8bd3 0x12641198494889b 0x25c16183ae8bdb 0x271e2ce84a492f3) (w 0x16744e380070635 0x1d8e0ed87628637 0x17b24e7c3a30785 0x9c38849d588c2)) (q (w 0x1ec16447118b42 0x1ee2048aa5093e 0x211e2d08027108d 0x2f8250ec4431579) (w 0x1b5422f8a21886a 0x273e4e78407143a 0x1b54388885d0dbd 0x79c274485d939e))))) (q (q (q (q (w 0x424497821b043e 0xf12274c8a3088e 0x1b2a1e2c3a310ba 0x1b8440282551806) (w 0x103c11983a31252 0x8ce1d183c3078a 0x1b6c36680ab09d1 0x167c31886d8878b)) (q (w 0x259c22183c507c6 0x92412e848300ce 0x1b842da80f3100a 0x103c21a843b0daa) (w 0xccc1d186db0d9a 0xf165d886d480cf 0xe9a274c2330106 0x1a6c01880a7001a))) (q (q (w 0x19c11983c1063e 0x124a018c3a309d2 0x20c61580670716 0x19e11980310156) (w 0x2ac0338a590da9 0xc611980830062 0x2ec2033c00d0f51 0x2f821d3c2330106)) (q (w 0x281a274c45908be 0xdbc06480ed0f0a 0x20c5c780ab07c2 0x1b54274823317c2) (w 0xc3a318c031074e 0x19fc07780c11246 0x10bc24883770722 0x1c4436f84fb0c62)))) (q (q (q (w 0x1b5427482330106 0xf12018c031074e 0x27a2060c03107d6 0x26a436a423393c2) (w 0x2021d3c03107d6 0x25344f04081819a 0x2fc28386db0d9a 0xfac36a80c1074e)) (q (w 0xc41f686df09f6 0xe44d281fc819b 0x120c4f4840f0c06 0x1b5427d86db0d9a) (w 0xc41f686df07d6 0x1dc041808f019a 0xc606083a7017e 0x306076828f16a1))) (q (q (w 0x1a6c21287b50dc1 0x103c01886e30b3a 0x12441bb89b2819b 0x16741f584610d22) (w 0x9c27d80310dc6 0xa3c06686d4851f 0xc41da40cd881e 0x6640dd881c851f)) (q (w 0x27d20ccc5bf0bea 0xe8c1f68a5300f6 0x103c1f585e880f7 0x66437043a7851e) (w 0x1b8c2ce86d5084a 0x1a6c207828f0062 0x1b8449a896c876b 0x1b2c07885c50e3e))))))))) (q (q (q (q (q (q (q (q (w 0xa3c1da83eb019a 0xe9c01886e30b3a 0x10bc510428f876a 0xfb411185ac874f) (w 0x1b8c2ce86df004e 0xd2c17343b58062 0x244369402d805a 0x2ee450080fa878b)) (q (w 0x3ee00f81850956 0x13a6458836b0c75 0x16b638e80410df9 0x2cd22f4c2550dd1) (w 0x1242318c6c50222 0xea441b45598ab2 0x14d609585348c77 0x12f2388c12b1749))) (q (q (w 0x2d1c3a0471f995a 0x4ca3d4c7310f0b 0xce43ed41338396 0xa8414e85d70346) (w 0xada2ebca4b1332 0x2d2c0e88443198e 0x2d41e585a1195e 0x1045a386a904ce)) (q (w 0xe141fa8aca8f6b 0xf2c2d087b51942 0x4140208b4701b2 0x1ed413586e88f6b) (w 0x235a3dac041168e 0x1afa41bc10504ce 0x2564301485d8122 0x138c59a48a392a2)))) (q (q (q (w 0x2052271c525178a 0x20142e98b87067e 0x16d42ea83fd0b6a 0x2056497877f06c2) (w 0x2b9a1b8c4ff06e1 0x264419848b18af6 0x4542c9863b072a 0x3c5a38671022e)) (q (w 0x1aa404980130012 0x19c42ce89fd120a 0x2400985bf118a 0x13bc5e64117801e) (w 0x2b0c362459389ea 0x18ee138869f022e 0x279448681b310a1 0x1aee2ce86ba8367))) (q (q (w 0x87a46bc979076d 0x94c32281a9016a 0x1b3436d88150486 0x16d43e7836104f2) (w 0x24a659486e10da6 0x94c14d81810ba5 0x21bc19c8b208303 0x6b44fb4337866e)) (q (w 0x1bfa4b3c77f126b 0x32824bcc42f086a 0x10dc61a4991886e 0x1260248a32934b) (w 0x1f721b8c4c706e1 0x40c64f49b38442 0x27861d48c70939f 0x102a1b3c47106cd))))) (q (q (q (q (w 0x167c2d5440b89ea 0x16ae285864488e3 0x2772322c4f1177d 0x13cc35944ed89da) (w 0x79604381e48d67 0xc1a144c2890bc5 0x18bc2eb43079826 0x18be3dd877a8baf)) (q (w 0x2a3a3ddc04b0ad1 0x14645d449dd8b8a 0x1372503c23d1403 0x166c2c388510362) (w 0xc7422780f48363 0x175250ecb990cea 0x27021fec5b707fa 0x1ca2510c38b070a))) (q (q (w 0x28ae39c8a27968e 0x32406380b11801 0x290e54186e89467 0x257a315c62b029d) (w 0x22d4484422d845a 0x1eea52cc52512bf 0x12842cf812d190a 0x1eee27e8bc51462)) (q (w 0x23fe2318c1511fd 0x29765a380410e55 0x2252391c45f0e45 0x354402489586b6) (w 0xd5c4fb4a6f81a6 0x11740b9435986b2 0xd9c070849882e7 0x10bc2698bdb0bee)))) (q (q (q (w 0x102424f8aa5086a 0x11841f786c500f6 0x37c56744098b76 0x16645ed8ae50752) (w 0xfbc230849106ce 0x162407085f481bf 0xfbc2cc83e118b6 0x2514399436788c2)) (q (w 0x17c42dd84d3154a 0xd9c07684610b32 0x134c07085f68753 0x162455f85bb0f4a) (w 0x11841f783670752 0xea6204844086cf 0x10262f285990f89 0x24c2048c690df1))) (q (q (w 0xea42e2842f0e66 0xea406f84948753 0x126206fc46107de 0xd9c1d4c4950686) (w 0x37e1f7846101be 0x110c23485630ef5 0x102654c876686cf 0x514148444189b2)) (q (w 0x6e410488e300ae 0x3b407c82ed0d2a 0x2d414980c70bfe 0x179427f84a10b2e) (w 0x79c397816a828b 0x82627c821b043e 0x1d745a280970112 0x13641cb8767028a)))))) (q (q (q (q (q (w 0x11041f88733016a 0xd9c38e876f04f2 0x5e42a88850828b 0x9c45ea85f50bee) (w 0x1d9c10482f50c0e 0x2d142ff80970112 0x1c743b780b509b2 0x1dec2ca83670d8a)) (q (w 0x27ca104c397028a 0x13643b38291941a 0x1d740a2877b0796 0x13643b342098412) (w 0x37c3a1841906cf 0x2e9c3b344198ef6 0x1d0c1d187c91532 0x10641f88279028a))) (q (q (w 0x118c4f8414587e2 0x1d7409e836905da 0xfbc54c88270ece 0x1d0c06f877b04f2) (w 0x37e0a287330412 0x21a20a2cc470eb9 0x1ebc2318c0311fe 0x1be423c80ab04ae)) (q (w 0x26cc37081e1043a 0x13643a1859907de 0x4f426380df0df2 0x2d1c39940df8812) (w 0xfbc1f882098e86 0x4f43c540df81be 0x9c4582425789e2 0x26fc2a18443028e)))) (q (q (q (w 0x171423785f4828f 0x10661a780708813 0xec41cc839b057d 0x26140b842bf876e) (w 0x3c44a8815b0c0e 0x1c3458680b102e3 0x17cc0ef88108883 0x1a0c08c88e9041e)) (q (w 0xb0a269c2d5027a 0xb541db88a5067e 0x48c04189250aa3 0x1a0c17b82f109a6) (w 0xb5462383690da6 0x17943e9813d0e7a 0x13cc63e8a370e72 0x128c26385050b4e))) (q (q (w 0x154639e855089a7 0x13e429d82f10f65 0x13e42a889248a77 0x134c3f5453b8a76) (w 0x13e439f853b0e8a 0xbdc24e83ad07ea 0x238439d82d510ee 0x1baa269c3ad07ea)) (q (w 0x1b4c269822118d2 0x134e1d683f5188e 0x31b406380391801 0xd5418e838301f2) (w 0x29e44e486dd1316 0x54a29dc2d509f2 0x158e31b855182d6 0x103c512890f08f5))))) (q (q (q (q (w 0x32407683b7190e 0x13c39b82d504ce 0x24c2698c470da6 0x1baa269c4a30e86) (w 0xeda269c4d30f12 0x134e26982d50856 0x134a17dcc0105f5 0x181c2b144d38126)) (q (w 0x32400e80770162 0x110c1f482ed14f2 0x13ec52589990906 0x3f436686db0dbe) (w 0x167414783a30156 0x7636880310dc6 0xfb458e8161152d 0xc4371801d093e))) (q (q (w 0x2ac07e86d10746 0x25643018c98803b 0x66c1a8853682c3 0x147457c8ba886a3) (w 0x120c06888048a3b 0x346225841304a2 0x2082128c44b12cd 0xf7420845378516)) (q (w 0xdf41c0867f1172 0x1b8c1e586cd0db6 0x121c24183570062 0xc6a060c0cd0182) (w 0xc4371869b08ea 0x17b2060c0c10dc2 0x6ca066c03f0e06 0x27742fb87cd109a)))) (q (q (q (w 0x1b420d9c69b0a86 0x23c2147c41d051e 0x237c2d886d907de 0xc6e36f80270446) (w 0x88c26c86b70da5 0x8321eec6df004e 0x1b62208c4a31016 0x1b7c18d850107ba)) (q (w 0x40c099867e8637 0x17b401f87988267 0x104436883f10266 0x4ce01386cb0dbe) (w 0x4cc1eec88f0da5 0xeac47b41338dbe 0x300447d43ab87de 0x1b6c50e84a30d9a))) (q (q (w 0x35a208c2f50d9a 0x104443b40d78a36 0x16d406b84a31016 0x35c177887681af) (w 0x1b4440583ab0da6 0x1b64280859715ee 0x1b7c18d86e30266 0x132427640d78946)) (q (w 0x114c4fb80f511e6 0x18fc2da86730ca6 0x1b2c1aa826f0c82 0x102c16d86dd1316) (w 0x1b3436d853b168e 0x2d7207ac0d708f2 0x1b8c3d280cd0156 0x33601883a307d6))))))) (q (q (q (q (q (q (w 0x14e42a18b4d0db1 0xc6e2078c6a8267 0x31406380ed092e 0x11a42f885b3016a) (w 0x4cc4ee859b0f9a 0x2db21d5c0cd0da6 0x2d2409f891d0c8e 0x1b8c1d586d90e1e)) (q (w 0x33436984f90d9a 0x191c28e8946827f 0x1c3c24e8b49119e 0x13e436686db0db2) (w 0x31453780c68823 0x1b6c19b8a1d05f2 0x221c5bc43378d9a 0x14763048a1d062a))) (q (q (w 0x158e16988870621 0x147417c80850189 0xc4417a82d90a3b 0x13e42b18a1d061e) (w 0xc2416c83368b4f 0x158c28e8a1c8613 0x188219bc6cd0db6 0xcdc1bf899f0626)) (q (w 0x28742d38309177a 0x4fc2da8411098e 0x1b4c2b186cd0db6 0x35c07a86d1019a) (w 0x227c37140d789f2 0xc3c1bd83590cfe 0x35c1a982ef074e 0x3d436880cd0da6)))) (q (q (q (w 0x32cc36a40d789f2 0x16d44f740d781ae 0x1b442078c4081eb 0xe4457b8a3b092e) (w 0x1b5433f81030a02 0x261c2258c090886 0x1b642cb88df0dc6 0x2d4365814909b2)) (q (w 0x4fe2d080270446 0x9c36588c70291 0x3b44b643098b42 0xcde0ec874c8627) (w 0xf721bdc4630921 0xe5441543dd827e 0x1b541478148872b 0x1b54423828f87ba))) (q (q (w 0x16ba208c44307ba 0x21ac18c451d8446 0x1b2c07e83b50da2 0xa3c2cc85a1004e) (w 0x1b5c1ee86d50822 0x9c2cc851d0a06 0x26ac36943198b42 0x140c2ab43198632)) (q (w 0x1a431b8308876b 0x1b5436686db13a6 0x168401386cb07ba 0x2ae40a386e28613) (w 0xf7436a81490da6 0x14042d080270d96 0x1b5423a89be828f 0x2994365441187ba))))) (q (q (q (q (w 0x1b8c14785a1004e 0x51e0a381490822 0x31a208c4490905 0xb64208831d05f2) (w 0x1b6c524820d05a6 0xf7436a80fd0d9a 0xb4e2d080270d96 0xb6c36d84d511ad)) (q (w 0x52407e84eb0f06 0x1b542d080270d96 0xa3c368880b07ba 0x1b6436b831907da) (w 0x109436a42d9828e 0x1b4c16983dd0292 0x1b5c0a386d905b2 0x24ec2948b3a85a7))) (q (q (w 0x140c34d847514ce 0x90c12988f285b3 0x120c2238309100a 0xe0433f82d90dc6) (w 0x1b34243837706fa 0x1b2c1ee86d501fa 0x51c36c85a1004e 0x4fc369828f05a6)) (q (w 0x14845d0413f8292 0x1b4a0a3c667063a 0x16542cc86e31572 0x9c3658149027e) (w 0x9e1ee86d50b42 0xf209fcb71147d 0x57c1d586d501fa 0x1b3436d872f01ae)))) (q (q (q (w 0x2ca437084f71096 0xf636980270dbe 0x1b2c07e801d018d 0xeb406686d50182) (w 0x35e016819c803b 0x121a0a4c40f1065 0x57e21282550bae 0xa3e0cc8905186d)) (q (w 0x156210805508fd 0x1b52169c621028d 0x9dc30042d98f2e 0x1c3c29c864485f3) (w 0xa2c4f985f70db2 0x9c36f844317da 0x2eac38743098da6 0x2fb44f9431985da))) (q (q (w 0x15dc4bf86d90703 0x1b8c1848319079e 0xc2636b80c10da6 0xfdc5a280831379) (w 0x10245c685890757 0x3043698bed0516 0x166c01386d505b2 0x128c0998b430db2)) (q (w 0xb6406086d30612 0x1b62060c6e30daa 0x1b4c3718b43007a 0x30436582d9003a) (w 0x4ce05a86d28183 0x95c1e989e3178d 0x30436b83190266 0x1b7c16c801d0da6)))))) (q (q (q (q (q (w 0x205a00ec6e3004e 0x216c08680c1912a 0x4ce35782510896 0x42440b813d09d9) (w 0x1b3436d81328213 0xc4369844b00aa 0xc436980d10b6a 0x7616c86d5003a)) (q (w 0x1b8c2ce8475051d 0x1b7c34d8b290062 0x13ec00e40d1804e 0x1b7c16c80d10dc2) (w 0x13ec36f401d804e 0x149c2b440d1804e 0x57e07b815e8267 0x24a20cdc19b1221))) (q (q (w 0x1b84497821f027a 0xc43698b29016a 0x9c36f86cb04f2 0x9443c486d084a3) (w 0x2c1436942518d96 0xa3e00e844308c2 0x14ec01e80cd0da1 0xa3c0d984fd0dae)) (q (w 0x7423c86cd0db6 0x1b8c01386df0d96 0x2d94594403d84a2 0x33600e80270dbe) (w 0xf40d9cba30039 0x1b8c2a180cd0dc2 0xbb45af403d84a2 0x2ac05a897f0da6)))) (q (q (q (w 0x1e4c10c821f0af2 0x9c36f84f10366 0x33600e813d08d2 0x16745af858911d5) (w 0xbb42bc86d30432 0x134426680ab016a 0x74066853916fa 0x9c36f84f1027a)) (q (w 0x944371803d0db2 0x1b7c6458444807b 0x2d72066c6d9004e 0xf2c1f589d50f86) (w 0x6ce1d686e3003a 0x7401e8bed074d 0x11945ae849684a3 0x263a147c01d070a))) (q (q (w 0x8945f942d98366 0x1f345f0856b0a5e 0x33450b89dd0a86 0x7434d82d901da) (w 0x2d40138251051e 0x1b8c01e81b30da6 0x33413786d0819b 0x41424b40cd807a)) (q (w 0x74231801d007a 0xccc1ce80c08367 0xf544fb878d12ce 0x125c221879907a2) (w 0x2ca405a86e1020a 0x1b3436d81b30da6 0x1b7c066801d007a 0x1e6400e40c1804e))))) (q (q (q (q (w 0x1704509880a8367 0x7401386df0f22 0x190c4a6866c84a3 0x1b3436d82d105ae) (w 0xc45cf86d284df 0x1b8444a826f0da2 0x6cc188830f04a2 0xe2c3e6867f07f6)) (q (w 0x7406083770722 0x312018c0d1019a 0x34615f80c18162 0x30741a981b38126) (w 0xc4207801d0db6 0x89447c42518da2 0x16d42ea823d044b 0x1a6c08282510dc2))) (q (q (w 0x103c066801d007a 0x892128c0270062 0x16d42ea823d020a 0x103c12884370dc2) (w 0x9c34d80cd0062 0x2d6200ec01d007a 0x9b2013c0b51556 0x228439b403186de)) (q (w 0x99c26d806a807b 0x3363ea894a80d7 0x1a22112c1370c55 0x13f43d041c5838a) (w 0x9462cd85430942 0x1cea136c8890039 0xadc271827100fe 0x149426d87d5148a)))) (q (q (q (w 0x1ce2137ca870d5a 0x9be0f0826f19a2 0x15b41b584e50a09 0x11ec0dd8385180a) (w 0x17040e88839180e 0x32bc0b7852b0afe 0x29143ef87d51922 0x5be13386ad086e)) (q (w 0x1c940ddc4d30e71 0xa3e2d0816f03a3 0x11ea16bcb1f0e75 0x7216cc4310872) (w 0xcec43e426784ce 0x741e288028613 0xc6611e86ad1112 0xcee22d846508f5))) (q (q (w 0x1aca1b5c42b0919 0x4ac109436f8232 0xe9e14387b11112 0x28ba1e7c5070465) (w 0x8c21eec4a109fa 0x8c62de81e704fa 0x31a208c8b10135 0x3240478445929a)) (q (w 0x1cca1e7c0f3079e 0x1045134447883e 0x116e383801c8893 0x1982232c1e91215) (w 0x14521b6c36d14a6 0x1236622815503ea 0x2b52266cc470ea9 0x156c63344d588ea)))))))) (q (q (q (q (q (q (q (w 0x14762a183708a2b 0x54229dccb10e49 0x9f405680b10f1e 0x155e09e882d14aa) (w 0x14f40a0897b035d 0x30a0a0c27f034e 0x91407988790726 0x60e0f9818303c2)) (q (w 0xf9c12d84251019 0x6be61283b0834f 0x1c920f9c0910039 0x2d1c39a4245928a) (w 0x10ac41943938e8a 0x1cec5a3872a8ac7 0x96e12d8bf88ad3 0x1cea2d3c9970039))) (q (q (w 0x2c2439b45af94ba 0x112622487388b7b 0x15b22ebc4e30f59 0x123e247804b8096) (w 0x181c32c824b1975 0x17b61f78a2c8497 0x1cda06fc0df0ea1 0x94c310462b968e)) (q (w 0x1ce462387248c7f 0x1bbc62386e88c8b 0xbf423983e88c8f 0x19ce027801c8ca7) (w 0x1b3a33fcc470ebd 0x2104339468389f2 0x8e611c86888d37 0x1d12341c24f0d05)))) (q (q (q (w 0x2ecc59b46af968e 0x22417782f50c06 0xbd65a285ff012e 0x1d4a2ffcb230d5d) (w 0x1d4a2ffc5ff14ae 0x200a301c0831762 0x160c37d46af849e 0x1cd430189f50e8a)) (q (w 0x1cd465c87530bfe 0x28e43fe46038bfe 0x1ade28081650a8e 0x12360f082250919) (w 0x1b2e05a84f90242 0x8dc20684430975 0x165c35b81770b92 0x14a462e85150a02))) (q (q (w 0x12841b884bf05c2 0x1d4c1dc86cb0ebe 0x36457b88c10ef6 0x165c2808adf003a) (w 0x1cd401287730d92 0x36630182930bfe 0x1cd406c895b0e89 0xeec54c40d98bfe)) (q (w 0x3662ff873501b2 0x48405c848d0ef5 0x743a28753016a 0x140456f85f915ee) (w 0x1dcc2cb829309f2 0x364158875f0e6a 0x1d4a06cc5ff004a 0x17e457b87450b06))))) (q (q (q (q (w 0x17fc39a85970a02 0x183206cc0d90df6 0x122c07142b18006 0x13fc25085970096) (w 0x119410f404b9536 0x29c21dcc70d0436 0x93c3ba440d8a9e 0x1dd404d8c3288cb)) (q (w 0x178204dc1e10e1a 0x10cc1d28a5103fe 0x27bc37541ff8b82 0x64458c43a58b6a) (w 0x1baa0c8c983014a 0x13c39b448b84aa 0x12ee1b087bc891b 0xe944f787a30dd1))) (q (q (w 0x2abc06c85b50a72 0x123c02545018942 0x140427f84a10b2e 0x2a641f985d701be) (w 0x6dc18980e88097 0xf6c1ec8279036a 0x12bc1b884dd0f42 0x2a6427f84a10b2e)) (q (w 0x2abc07a80d8836f 0x128406f81b70a72 0x12c1f786ed0bae 0x1e24393404b9532) (w 0x2a641f786ed036f 0xdc65a384d28627 0x12c1b88b470e71 0x2644657404b8626)))) (q (q (q (w 0x1c921b8c5450a8e 0xc4c02586e904d6 0xfb413587368097 0x2a6402583f10dda) (w 0x72025c01d1616 0x26a402543139616 0xe943a143d9816a 0x14e414885a501b2)) (q (w 0xfcc1ec804f1472 0x12c23c8a99003a 0x295c39942918626 0x147406c40f581ea) (w 0x12c51c853901ea 0x13c54c83ed0bae 0x12c00e82910796 0x36652b86e8809f))) (q (q (w 0xfb40258313009e 0x18a025ca990522 0x1c3445589db1802 0x32c41e28bb0809f) (w 0x1912031c04b03e2 0x32c4031873707e2 0x28544f340638096 0x30e439240f580c6)) (q (w 0x38a148c04b1962 0x170c0bb855315b2 0x28ec35680f50522 0xfcc27f84a11132) (w 0x12c0f88cb100c6 0x38c298832e81c7 0x7c427f84a11132 0x18c27180630096)))))) (q (q (q (q (q (w 0xfc42d2873681c7 0x12c658806301c6 0x18c1f685d680c7 0x1c9c0f98bb081c7) (w 0xfbc02580f583e2 0x2ec20f9c06307da 0xa4602581f30132 0xa44189cc470e8d)) (q (w 0x38c03183ef0096 0x41447f406383e6 0x18e0318a9881c7 0x12a0f9c46d16ed) (w 0xf9c06f42919166 0x12c0f080630522 0x200c3c0861a8097 0x18e0f0870d03ea))) (q (q (w 0xbe2148c4630e71 0x166447342f984e6 0xe964a0801c865f 0x721e2c2210d8d) (w 0x1eb425b43d98442 0x88611083f1086e 0x82a1edccad0781 0xad2247c12b04ca)) (q (w 0x224a15cc2b91952 0x2642bc85770952 0x1cc502804c8953 0x12be1c587f680e7) (w 0x12de2928cad1789 0x138e2a58acd0be5 0x216227fc4751385 0x72280c32908d6)))) (q (q (q (w 0x104c24141ed83da 0x1dbc020872c8a2b 0x1c5458987288a3b 0x329a298c4c709fa) (w 0x82c00e438d871a 0x83e107801c8417 0x72132c2650039 0x84c00e42118422)) (q (w 0x29e0f880a68427 0x72051c0a30039 0x29400e4205840a 0x7ae0f5801c814b) (w 0x72131c2630039 0x4b400e412b8256 0x88e0f88222825b 0x72097c1f1025d))) (q (q (w 0x224400e454f91da 0x160e412801c8aa7 0x722cbc7e50039 0x18a400e45a5923e) (w 0x175e3df801c8b93 0x722ffc60f0039 0x213c00e41bf837e 0x183e3ef801c8c07)) (q (w 0x7230dc1f114c5 0x27ac00e462995ba 0x1ade0f88b828c8b 0x72363cbe50039) (w 0x7c457e46cb97fa 0x1b46457801c8d9b 0x720acc1590039 0x7c419243bf877e))))) (q (q (q (q (w 0xa26144801c864b 0x72369c1f115a5 0x32bc00e418f831e 0x97e12f801c8dab) (w 0x2fba36bc1f114f9 0x26cc00e46d983e2 0x1b7e514801c8db7 0x72370c8370039)) (q (w 0x28bc00e45358a6a 0x19e0f880668dc7 0x720f8c7110039 0x2b7c00e47038f76) (w 0xdb61b6801c8e0f 0x721d3c3a70039 0x33400e406b80d6 0xa3e147801c819b))) (q (q (w 0x720b7c16f0039 0x7fc00e43dd87ba 0x6460c8801c83ff 0x72246c48d0039) (w 0xf1400e437186e2 0x76247801c878b 0x201c41e82411581 0x1caa120c0f104f2)) (q (w 0x264a247c7310096 0x75c0b28c5304da 0x11842ce86a9094a 0x1c3e14586e8894b) (w 0x1cea252c4a5044d 0x1cf40d9425184a2 0xb641a9840f0e4a 0x64c0f682108367)))) (q (q (q (w 0xa9c3d88b0300e2 0x39e4e7805b01ce 0x64e34480ef0489 0x9bc13387d5051d) (w 0x1dfa0d9c1050366 0xa3e2da85eb0976 0x12ee08286ad04bd 0x1c940d9842b0411)) (q (w 0x194404b87128e23 0x2d5422983b70af6 0x18f204bc3150612 0x11e404b828f0732) (w 0xd8438887010e7a 0x16d439285eb0efe 0x64a04bc1b30412 0x25c13882b703b6))) (q (q (w 0x1c442ea823d020a 0x25e0d982090b6a 0xc3e1ac8895061d 0x1c940f782d50e71) (w 0x8221acc0970726 0x5aa328c1b31336 0xebc1db839b013a 0x1c94380873d06b2)) (q (w 0x1cec09a81870ca2 0x15ec453409d827a 0x276392809d0432 0x86409e81e30e75) (w 0x2742e888850b66 0x25c1c981b30412 0x1c940d982090856 0x8241b58724813b))))))) (q (q (q (q (q (w 0x1cea04ec09d0366 0xadc0f1ca170fb2 0x25c1c981050d5a 0xdaa04bc09d04e2) (w 0x6cc1048097047a 0x29343de40978e4a 0x6ce1f38742813b 0x9be0f0810504de)) (q (w 0xc4423d82cf040d 0x81e1bb83850716 0x25340a980e70389 0x153c1dc816b0156) (w 0x1c04356873d02f2 0x10d44cd847b0f62 0x81c24b840f085e 0x5bc3a186ad09f6))) (q (q (w 0x2142d0826f012e 0x7161388083011e 0x1d121acc1790771 0x714221877f0516) (w 0x25c0b7874304e2 0xba0e2c5a104de 0x21d40f582110232 0x1ab40e282b70382)) (q (w 0x1cda0e2c08304de 0x1e1c39284371762 0xebe1ec8091047a 0x140c36683bb0b51) (w 0xc021dcc3d9164e 0xc060f0821d197a 0x2445bf83b90e71 0xee61d783d903c2)))) (q (q (q (w 0x153e28186331211 0x2dfc39c83af0772 0xebe1ec81e10122 0xf621dcc61b0e71) (w 0x2dfc1dc461b8122 0xebc1ec81e10c36 0x15bc1a084c4875f 0x7841d781b28773)) (q (w 0x149c1dc43af87b2 0x7e604a81f88773 0x46c416827d0601 0x1b3446a4301823e) (w 0xf9c5bf87430e72 0xf9e0f083af0122 0x1cea30dc0ad0c0d 0xf6a319c48f168e))) (q (q (w 0x9b21edc3eb0746 0x16740e64197832e 0x18fe121863e839b 0x101e20383430dfd) (w 0x228a057c085015d 0x2b02057c0af0e32 0x194613c82930bd2 0x15dc39585311721)) (q (w 0x1bf457683d1027a 0x14c6392844b016a 0x137e57684df07a9 0x9e09e802716f9) (w 0x1b360638a6f1689 0x136439587b50e66 0x14c43938725016a 0x1cac3da848e8a63))))) (q (q (q (w 0x27344e347118e4a 0x17c2389c7350d52 0x17c62ce85c508d6 0xd1c2c580430421) (w 0x99c3ea890914b2 0x2b8c559896e8087 0x1a7c238472f948a 0x2a5437c447187d6)) (q (w 0x372238c47115c6 0xdb2217c435085e 0x118c550842f08e2 0x167c1d183eb00de) (w 0xbb426489f080df 0x314041820e86db 0xf8444580ab14aa 0xb544ca87c6885f))) (w 0x283c19f852088e3 0x19fc24f0baa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(3,9408979023550479835298),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(14,8449478081654073696308),(16,62871669684270893737582734),(18,139649050722388),(19,572014334193623062),(20,66800826099900788803485832),(21,1062977067220271172),(22,14228693133),(23,8120565796),(24,15436669071),(30,1008923970584100949),(31,1013428677710028960),(32,139102516093015),(33,9335083942172886859828),(36,126458401448087),(37,2040039),(39,224876770795552),(42,563017030140936269),(47,1135012671562997812),(48,113260906021007),(49,4612163432977130758190),(51,10000326709),(52,69826370871355),(53,9334921797192064974900),(54,69825095983126),(55,8523409190181766955072),(57,7674638256168252850310),(60,60480119693334),(61,9187478468785342161058),(63,6912720949),(64,986406527840714899),(69,936860884424458385),(70,50583239565331),(75,8301998720050741059670),(77,262469584863424211163059208196),(78,2150173131189781296628164591108116),(80,5704687621),(81,117107988783156),(82,117107988668468),(83,81923415244853),(87,1788065399561707552),(89,1765480330074824750),(91,1148544913941127187),(92,139103523479639),(96,163847),(102,1139531664621764660),(104,477432143741042708),(107,71334445664062866655125668),(108,116561118240832),(109,1148555359436914878),(110,981897982156210240),(111,138555176222816),(113,1013428677844246721),(115,168385269386802358421860073594541113387043551551037492),(122,123159530078261),(125,490938544308133925),(127,53330676514833),(132,21103746043025361843976138716644630574),(133,9335043350396437700628),(134,6912983127),(135,140200484135007),(139,140204712419449),(146,3984965149814423920645),(148,14315123789751604518916),(149,125905692565556),(150,125905155432500),(151,94569074032693),(152,125355869642884),(153,8781695140107338227888),(159,257521753752053888710598508548),(160,572014334193319983),(161,468430992672440327),(162,1135032458745126965),(163,8275532635339926829490472726577196),(164,130306959990909),(172,1139547609419489332),(173,222108462882848),(174,68725987065921),(175,4612122917074501124161),(176,2150175606163202355626893258145796),(177,38085074315869460290191404),(181,32038969451238373051219972),(183,5132063715993331685034277546410036),(184,58278545989638),(185,1013430327178862752),(186,116004651442196),(187,102266259734690),(191,125351507066933),(192,563017027993190445),(193,38387305919393554554593317),(198,9335065929974743072916),(199,8707894651364685422644),(200,8117540287062052216884),(201,117661972430934),(202,1144041864137384101),(203,62871669760841433385934900),(204,9408979023552426246306),(205,15905955972),(207,8523595835),(211,8389402677),(213,3557064724),(215,20771337580031890126993015319470374932),(216,631425288912419899384035377314),(217,1135024759613333554),(219,123159530176577),(220,9076843046387410583686),(221,125358687567957),(222,139653010145313),(223,869295894025084980),(226,557137702331060483516336357397),(228,68723436593188),(230,9408839394920943370390),(232,125358688600150),(233,9335083872346448502804),(234,869296994543485073),(241,77076917076188203309801558),(242,3557064723),(245,12550823988),(246,12013690932),(247,140203236565158),(248,9335083949869669654580),(249,8265145765950108827744),(250,68723033915437),(252,3557179397),(253,29140346839060),(254,990910129817288852),(255,5132058767558347808823805551616052),(256,9076838537839242788999),(257,139653412798551),(258,103916265185332),(259,68009973519168068293296214),(260,138552828133500),(261,846777896962129972),(262,6912925764),(263,828760198978109492),(264,846774597487591476),(265,846777896022474804),(272,9335174021313602265273),(273,12886417461),(274,57177960472612),(278,4094124054),(279,1148557009711014095),(280,69823015378970),(281,119688342092277902438055968),(283,1108009767241474203),(284,963849490866380860),(287,14905446628856040955953),(288,222109872504897),(290,117661971955744),(293,2576128482901764983538916796710916),(296,9408870919565961117782),(299,66527366266902),(300,170158797597617920302580027809389938745390),(301,563000536660877332),(303,8301904129063323435060),(304,76473265890690621108625570),(305,139100906020916),(306,106115557072948),(307,139101174472756),(309,712769),(310,869298643609600052),(311,1013427576855248949),(314,140194712707159),(320,14462814842529937571886),(322,1148524020670759074),(324,626468994951359377009343496244),(326,2147663877),(327,2576175536713659888931101622157374),(328,1026944425064693846),(338,8121016368),(343,9335115471768325136545),(344,252565762797351157964002607108),(348,9334921800491069620384),(350,80273342496835),(351,3911124121526621863942),(353,32039670540121858879045636),(354,216060880781411),(355,887298196832829572),(356,896305396087570564),(357,950348591616016516),(358,124804368744580),(361,20771337617170997999964174933450670124),(363,9408979005958091751510),(364,9335065932723589333078),(365,68726255427661),(367,11953940565911115702276),(371,116561924366468),(372,125358017388676),(373,125358554259588),(378,37782843027612184959664194),(380,1751958533525987372),(381,252565763055637102945328340998),(383,7674714826158011154568),(384,4685950412570168180773),(385,8389304373),(386,126457663250566),(387,631418941572179507526986375302),(388,68727664648261),(389,4686022491057880162372),(391,69827377823823),(393,1026943866785931317),(395,3837377684776262672452),(396,963876435814367318),(397,995364245313167381),(398,15053020595190753755202),(400,923326993851793540),(402,4787215711312213259218618181722165),(403,932334193106534532),(405,103907406004244),(406,986377388634980484),(407,9187491979034535583942),(408,119860593524899),(410,8449613206687674122437),(411,102266460979345),(413,9408852910117939150934),(415,110016861820443816769265708),(418,1044961022799651021),(422,8560320698774942154901),(424,138554371768461),(428,779181013812297732),(431,8781713125361339580448),(435,138553901154391),(436,56631627399206),(437,8389304380),(438,67103352950386711415283774),(439,1351783),(440,76473376674747748318871604),(441,72240992499850645983035528),(442,127008023109777),(445,1013430876934693072),(447,57181383032837),(448,1148544913942167745),(449,262472305868950137102397882384),(452,69827377504288),(454,8302016734450324480084),(457,139652339761278),(458,116005255479381),(463,4362510372),(464,14757823148216879308818),(466,1148557007630123060),(467,69218124476438666909220916),(468,1013431976446238880),(469,5030602150071418041267075807821911),(471,1121513967912951894),(474,140204444524760),(476,1044961021390094500),(479,4787215711312250152694669764755508),(482,9408960980012831604788),(484,563003285440143392),(486,572014334193623105),(487,572015433772441666),(491,6912925749),(492,136902151184436),(493,69219305198682468769243342),(494,127008962355252),(496,999917878962077846),(499,1121513967912140853),(510,68725852823612),(512,68723839180832),(513,222655534071814),(514,125358352932996),(515,9150589484786903531640),(516,140204243116222),(517,66527232172102),(518,1148544913673674942),(520,712711),(522,125355265302633),(524,66800826302577616448790670),(529,6510190624),(535,67103352950434545607671911),(542,9335115473968623616188),(544,7114334273),(546,218257487560708),(547,1135023662652203101),(548,1139536064412590180),(550,69825498677327),(555,50583642480708),(557,9408969986663806828596),(562,68723839320117),(568,4612154448319676391460),(571,1148544363783618662),(573,981902380337037398),(574,57177826041861),(576,106115624304785),(581,963875881762865213),(582,1026943874704785460),(583,116556286443604),(585,8302025743299115614368),(591,1121518367436087446),(594,77078171598921297712062548),(596,55531981676597),(599,1139534415682797773),(600,31435797966661147397955637),(602,1139547610023633080),(603,9335092958719668560078),(604,8389304385),(605,8301998709604776329268),(613,126456722808896),(614,1035953265466581045),(617,117654522871893),(618,1148555360644817089),(619,572025876515348512),(620,843863),(621,1139536612759576738),(623,8560329651540451844118),(625,9408965512754483560623),(628,77078245480472634096861318),(630,56631627194406),(639,1148553159339507874),(640,9408947489558740271319),(643,57181114834976),(646,66527634972710),(648,563003284097843253),(649,8389402718),(650,563003286044237856),(651,314468808874110320605791567888),(654,558512881428783188),(656,1639370194458083372),(657,110016824845891427021455428),(664,963886877013647444),(666,8449626711987856973876),(667,140203236507841),(669,117661971939381),(671,1648378493358686254),(672,1648386740299874350),(679,1139547610291929276),(680,262474722835042051536437002244),(681,828760199582089268),(682,1144045712428351662),(683,4685950433464244781109),(684,8818611144054810575064),(689,130300651741269),(692,126458200227942),(697,68725651431484),(705,1139514621251829812),(713,89618654371945),(715,76471679362589149803741236),(721,247613398103503846055725809668),(722,6936714396142030561301),(723,9335178503470135394356),(725,4095636594410358423596),(726,558512880086581315),(727,1139537163924217958),(733,1148554809748234455),(734,1139533865389334624),(740,140204712501300),(741,628949711471123401617901789347),(747,1148557007965921332),(756,954868682508107837),(758,1139547610023682263),(760,140203706245335),(763,140203706269886),(764,136904768676053),(766,1751936540138848260),(767,9335043399328933773364),(768,1751958533056086060),(769,9408978994413287260212),(770,10133946406),(771,1823994134176776196),(772,1842008532686258180),(773,11073396756),(774,14462706768234515324934),(775,1139548159443738676),(777,68725651152941),(778,2662693),(779,1769972931565568044),(780,5704433683),(781,1823994134512320516),(782,6913040463),(783,1819512527466643500),(784,1842030525603495980),(785,8523702366),(786,108312969494662),(787,9408947493955041632418),(788,9187591057124946509876),(789,123159664394325),(790,127008962699471),(791,76776087749504217673031745),(792,127008962273404),(793,1035945576267448422),(794,55531041947701),(795,1819512527936503857),(796,9076798001593969721415),(797,1148523470914871417),(798,8389304402),(799,15089999660526313381934),(800,14942340130748496445506),(801,14610298737421724516418),(802,7859209280796557885492),(803,1026937276158443573),(804,9261373532570748764310),(805,68725584339012),(806,3285359),(808,954832948380205121),(809,9076838533990616522902),(810,3318111),(811,80273342496875),(812,69823350824992),(813,1026900988382969956),(814,954843394345042004),(816,864771401797632064),(820,1134987379439861884),(822,180241),(823,1143994578694602878),(824,963850593599782998),(825,125350835830836),(827,1035908187637710950),(828,1008886589873487968),(829,127008962617540),(830,139102919524565),(831,1144039658134085685),(833,563005483322449973),(834,8301904131263823184034),(840,9076811516241478590662),(844,69825901371479),(845,8412278300897062854721),(846,631423777755100336306609701014),(848,3837215530447645442069),(849,734155465718276149),(850,999917878961684551),(851,74357129229057796870897696),(853,9076798001593970114583),(855,68723839246356),(857,843812),(859,105565801275445),(861,1148541614467752086),(862,69219305198682468634894496),(863,163857),(865,136904567349461),(867,9408979010358152020020),(869,9408979012007419461684),(870,69827377684502),(871,468429891147628597),(872,1148557008703864884),(873,626466879183592093268825456693),(874,1139531663682060340),(875,9187509997279992905781),(876,83023128199221),(877,1121520016703365172),(878,68726255476821),(879,8412544057809459773492),(880,9335065917328412917812),(881,1044961022799355956),(882,139101979844796),(883,8523427206229543993549),(890,32947139744644019507281964),(895,1117012568181407864),(897,71939794170730649237487668),(899,1121531562716307508),(901,32038895664264827462058000),(902,67),(903,1148534466030501952),(904,9335065928875163566164),(905,7933054820930525577300),(906,38387158331941711203450884),(907,1144039658134085701),(909,1116972980930379896),(911,71335183677961896652873934),(913,1013430876934693071),(919,1139534415213011132),(927,468429893161099269),(940,414377898989232148),(945,1071986468787331217),(950,554003234286264358),(952,292768064666509349),(954,35738289143861),(958,140201625485474),(959,69827377741886),(962,136353804124245),(963,5704745013),(964,696385),(969,140203706269907),(970,1148541614803321039),(973,51682885484566),(974,9335115471769868869780),(975,4161183766),(979,532533),(980,136353804877944),(981,1318997),(982,139104932896988),(983,1134995625105686592),(984,106115691282594),(987,1116981226327769152),(988,140204712960220),(990,262472306053458114634320543810),(992,1148544913472061602),(994,76171551115762211568468092),(995,468429892758446116),(997,572017632124526614),(999,69827176415297),(1000,5839003701),(1001,136905774579798),(1002,139103590645948),(1003,139104060145843),(1005,262470492037476332793191841836),(1006,136904298913976),(1008,1035951072416104501),(1009,136903627808952),(1011,139102986543292),(1012,55531042127925),(1014,76471494534826903252738116),(1015,1013428677844189207),(1016,69825498669118),(1017,1139541563179573456),(1018,1139534415481462938),(1020,57179235549189),(1021,140204444418232),(1023,46733606690866),(1024,9076816018191838306482),(1025,4026966036),(1026,69827377725500),(1028,69823350849574),(1031,9335016377178527531072),(1033,12684009492),(1034,314474552821518694062750154812),(1035,274854729019115366590001463342),(1036,136353669906464),(1037,8389402704),(1038,1148557009711120606),(1039,563017030140862524),(1040,140203236507838),(1041,8412688192243149996164),(1043,136904567431383),(1044,563007134804353069),(1046,4161183782),(1047,56631627382837),(1048,468429892288651341),(1050,54431530385428),(1052,869298093920936096),(1053,139102986444973),(1054,8523227183),(1055,97311141625888),(1057,1148555360443678935),(1058,572010485164728385),(1060,1026926273861558336),(1062,130857454665901),(1064,1148555905367113890),(1065,1121514519011033236),(1066,11678310534),(1067,954843394345042007),(1069,69825498636358),(1070,434193),(1071,1071984268556165296),(1072,8560320698775009263749),(1073,6778429478),(1074,1108005919353659542),(1075,434208),(1077,1237024),(1078,6510329873),(1079,69827377856604),(1080,53330676531248),(1081,69825297104934),(1082,106115355779234),(1083,6778568772),(1084,3557031941),(1085,10133700628),(1087,5704687652),(1088,137997098778716),(1089,495453140528119846),(1090,68726725247027),(1091,563007134804615245),(1093,999917878962077875),(1094,1139538264443338916),(1097,46732801359908),(1098,69827377619015),(1099,1135029716073300092),(1100,9335097462319832858797),(1101,6778749013),(1102,47833453936662),(1103,140202833838225),(1105,1787976885251342354),(1108,1148553160883396798),(1109,262151),(1110,1144032512986611838),(1113,794677),(1114,1130533264211607716),(1115,9076811516241478590614),(1117,1013431975908450337),(1118,68725584339004),(1119,127558718431395),(1121,972895731307806868),(1122,9334710100518767632471),(1124,69827377668156),(1125,139102583545977),(1126,8389402641),(1128,1148475086497046598),(1129,1139534415480692820),(1130,136905708314808),(1132,1130524467044843668),(1133,5704687638),(1134,1121531562246709432),(1138,1013428677844148369),(1143,8412580035474758303764),(1146,57181383073839),(1148,869298094524874912),(1150,1013431976446255264),(1151,1013428677844246688),(1152,1013428677844263072),(1153,9076870067985173766183),(1154,140204712845519),(1155,869298094524874897),(1156,139105000005820),(1158,140204511650014),(1161,127558852305022),(1162,16912310364),(1163,1040457422433992870),(1164,936844940499099788),(1165,139103590449315),(1168,68010268644528310065274940),(1169,999917878961037335),(1171,1062963875161890992),(1173,1139516821281816738),(1174,696337),(1175,69827377872958),(1176,9408947485158747242658),(1177,1135033556780195901),(1178,572025878461538351),(1179,1148553159808868374),(1180,1013430876867526816),(1182,5839044670),(1183,9187514498681872752846),(1185,6510256196),(1186,696352),(1188,1148557009710989502),(1190,218257487486980),(1191,60480119693410),(1192,262149),(1193,7382818917),(1194,138553499295951),(1195,932341890627543180),(1198,139103590383803),(1199,9335115476716328812708),(1200,468430992672677956),(1201,507923),(1202,81919321194564),(1204,140204712845502),(1205,1148557008100319422),(1206,68723839320096),(1207,1139534415213011140),(1208,572024229865054246),(1209,1144020420103487504),(1210,140204712845505),(1211,13221855373),(1212,9150598491986426708088),(1213,57181517258799),(1214,532502),(1215,57181517660230),(1216,57181517684806),(1219,69827377741889),(1220,58830852235332),(1221,6778691664),(1222,1026938370905677910),(1224,1139534415615606868),(1225,1148541612991152304),(1228,68725651284027),(1229,8389361723),(1230,1117010915222388856),(1231,69827176046639),(1232,68725986992195),(1233,8707800048278948495422),(1234,1139532216055480416),(1235,269902968788186869195566759980),(1238,563017030409134125),(1239,486445941139406933),(1240,76773910835514902993420304),(1242,57181114761233),(1243,563007134804754509),(1244,1026940575633998021),(1245,57181517430846),(1246,68916815471344631917691028),(1248,1026940575633997924),(1250,57177154953221),(1251,9408839394919600980130),(1252,563007134804648013),(1253,4161232934),(1254,1004420928631717972),(1256,140200686092433),(1257,122408425186410819356295234),(1259,1117018066275606614),(1260,9408974506756511072358),(1261,5704515589),(1262,140203236532443),(1263,140195182403647),(1264,9076811514592278274183),(1266,1148545463832150192),(1267,981902380739707084),(1268,119688342092277903646015520),(1270,110016861820443818581393452),(1271,69827176546369),(1273,1148544913942167758),(1274,1121517267924459668),(1275,69827377872990),(1276,1148557009174118615),(1277,140204712829133),(1278,1148557007630540963),(1279,3837386691975785865248),(1280,130300651741244),(1281,98414478770258),(1283,130304812507261),(1284,55531511914501),(1285,42374132388109497791028127430919815206),(1288,131407076188294),(1289,139105000005852),(1291,1148544911525945506),(1292,1237009),(1293,77078356160925530878050466),(1295,609136020532996765652402487430),(1296,1026944424730042468),(1297,136904567357624),(1301,125358688600164),(1302,1139534415481471191),(1304,129757876101284),(1305,224855832674336),(1306,9076770979996407218326),(1307,140204444524728),(1310,37480722203628425615786021),(1311,10773366968386696036356),(1312,9408884439714182652111),(1313,117661972824128),(1314,1139540463198052540),(1315,8389435477),(1319,140203236565127),(1321,990910679573217413),(1322,6912647190),(1323,794709),(1324,1139536612960993444),(1325,69827377668161),(1327,6509994006),(1328,53330676203540),(1332,12684009522),(1333,1013431976714305681),(1334,8301967182757513920662),(1335,69827377242133),(1337,140202833731774),(1338,5704785973),(1339,8302007724501015724182),(1340,8120746052),(1341,991299),(1343,609133602681357510002217107588),(1344,140203706294462),(1346,1139548160517480621),(1347,1548341),(1348,1139528366354800704),(1349,9076770979996205965462),(1350,1139529467276435661),(1352,69823350931488),(1354,1024053),(1358,136905708314840),(1359,1148541614534819985),(1361,999917878962151559),(1363,136904768684247),(1366,136904768757975),(1368,68726255263797),(1370,68723436593172),(1371,712736),(1373,140202632142911),(1375,1130525566757953671),(1376,4362584124),(1378,8523849793),(1379,9408852908468806017232),(1384,140201759989950),(1387,69823350849558),(1392,53330676531260),(1396,72241619747713540456177789),(1397,35737684967444),(1399,981901280825409620),(1400,8389042212),(1402,262463237744553761983627837444),(1403,1121531562716569813),(1407,126459139006569),(1408,563003285440069692),(1410,6308945982),(1411,563017029805056045),(1412,1139533859148005463),(1414,6510092310),(1416,4362256404),(1417,6778798085),(1418,140204712763580),(1419,1148557008301646014),(1423,140204712976574),(1426,1013428677843878033),(1429,1139534415213011092),(1430,1148553159809417339),(1431,6778429460),(1433,6913040437),(1434,139103724937380),(1438,1126035161202991267),(1439,9335115478367810846884),(1441,6913040471),(1442,712724),(1443,712789),(1446,60480052568151),(1447,8597155632980245651604),(1449,76472970819351584565772492),(1450,563017029335531597),(1451,1139547607807819828),(1452,6308945958),(1453,69827377766460),(1455,9408852905719624155286),(1456,572014334193483841),(1457,1148536116573659259),(1458,1148557009174143191),(1459,69826370846742),(1460,2576128491667288936085707345477676),(1461,53332622811168),(1463,1026938368556441637),(1466,136905774579814),(1467,1008926177124515936),(1469,1819512527936520224),(1470,495453140527923222),(1474,119687567288493311217205314),(1476,69826370871318),(1477,5838979125),(1478,1148555359906750654),(1480,1044962115666583639),(1481,9076870067985174806567),(1482,572025878663061566),(1483,8120827974),(1485,9076870068535266394247),(1486,1148553159608279203),(1487,712721),(1488,68726725238869),(1489,140203706294335),(1492,69827377856572),(1493,140203236565190),(1494,129757943210147),(1495,68723839246372),(1496,794644),(1498,46733808074805),(1499,140204712960188),(1501,110016861721360227189096492),(1504,131398619684934),(1505,50583239294995),(1506,129757876101316),(1508,1148556458813521959),(1509,1148539957750325318),(1510,89618654216292),(1511,1639370194458083389),(1512,9408870925062982385760),(1513,77077507502623843809411206),(1514,1819512527936544812),(1515,68726725189692),(1516,123709958094993),(1518,1035947774888738918),(1521,1139531664957227170),(1523,140200551743650),(1524,563009333223759925),(1525,37782953708079374922121269),(1526,17114456257),(1528,562985691710447648),(1530,418881500093194260),(1531,126457864577158),(1533,14026604612),(1535,140204511650017),(1536,1842018981268070406),(1537,1013428677844271297),(1538,1013431976714690720),(1539,7121298999747663904928),(1540,4362256401),(1541,9076843046387410395302),(1542,9150598490336890331256),(1543,123709823770784),(1544,8744770122915042140320),(1547,123709823844559),(1548,9076843046387410321519),(1551,626473226191606417275875508384),(1552,69823350874134),(1554,2535563671855448907461402672087084),(1555,12684271669),(1556,69824827367477),(1558,9187523506980572004536),(1559,9335169517714511872120),(1560,9150661540731674001528),(1561,262463238002884740209226858500),(1565,9187491980683735875782),(1569,6509723665),(1570,6509740049),(1571,6778691637),(1573,1139516821416157346),(1574,1824004582758588422),(1576,1116998823279165560),(1577,16644513845),(1578,8302025743299115630788),(1581,9408960997608574828742),(1583,1148554809278374072),(1584,657604719426961430),(1585,1062977069368598703),(1586,6778486837),(1590,4362240017),(1591,2150098845719558045365482201071620),(1594,71335183677954199131553924),(1595,16712130686),(1596,1076474122878681250),(1597,69825498456124),(1599,17114456239),(1600,1148557008704413871),(1604,12684009508),(1606,1035953269560516713),(1607,124809201172684),(1610,1139541561568526509),(1614,869299194305044640),(1617,1318932),(1622,1031444175731146949),(1624,712757),(1625,794711),(1630,8523259951),(1631,6510272565),(1633,9076870067984973611171),(1634,6778429488),(1636,1139541561568633005),(1641,32038895664264827327799312),(1643,626472924070994128540360417464),(1644,76472970819353783790379196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae615c8c4b11f1 0x275a3a6c23d18f5 0x9462d084f104a2 0x1ab45db8c7f0b05) (w 0x1ee4219843b08f6 0x1e0e63287388f03 0x6ca161c2c30fd1 0x6ce0f08319176e)) (q (w 0xe3c568846f08f5 0x314c53482b28633 0x6c4a6478b8b42 0x31c06483790c86) (w 0x1d0c39d84130d66 0x1cf424685d709fa 0xde620784790e02 0x120c1bc81e10f15))) (q (q (w 0x17dc221848516d6 0xde62b6828b01e6 0xa2c1bc8a810e6d 0xc64436868886f3) (w 0xe2c19d43198886 0xa2c2fb83190e6e 0x78e35681e28633 0xc660f1831906f1)) (q (w 0xadc0768951027d 0x254c39c81b304da 0x2df405880ad0516 0x152c39d8251027a) (w 0x78c18c85390a86 0x4fe37587010d5a 0x74446e83e70919 0x1d041d78a370b2a)))) (q (q (q (w 0x6aa09fc6eb027e 0x1cdc04888030306 0x60e380873d04de 0x235424688dd03a1) (w 0x41412f41b3875e 0x82c08c814c83c7 0xacc0e0887503d6 0x2d6c3a1414d8d5a)) (q (w 0x3062128c23d04ce 0x1cec49784a109fa 0x4d409e82170e86 0x1ab4159814d00d6) (w 0x674170805080d7 0x4ac052858f0986 0x1ec41d3801d0a52 0x94447c806b0556))) (q (q (w 0x6fc0c980f3018e 0x1ab425d8737091a 0x1cec27883ce803b 0x1cdc24687b107ba) (w 0x1d1438086ad0e7a 0x1d8c0a4849680a3 0x110c07786890722 0x24bc29c80c90efe)) (q (w 0x25c0b781c50e86 0xaa415180510e82 0x1d043a2818304e2 0x76c35f868880a3) (w 0x15aa035c1c5056e 0x146427d820715d2 0x8142ea8ba9081e 0x16d4035823d055a))))) (q (q (q (q (w 0x4143a0816f0e86 0xf3a035c741012e 0x1c0439e814d89f6 0x74028806b0e6e) (w 0x1d140c181b30e82 0x323c292871e803b 0x4ac2624051887e 0x132440b406b8a52)) (q (w 0x216c31187cb112a 0x9fc210841316b2 0x112c3868b9510de 0x13c40134183816a) (w 0x318c2c14027816a 0x73c02c84188367 0x166080826d032e 0x8e02d80230051))) (q (q (w 0x18044e989350fe1 0x113432f8665134e 0x572014c5cf0a42 0x16dc243815f06ae) (w 0x140c05c415d8baa 0x16540cc415f8b52 0x8ac0c38028838b 0x207c20e886f00aa)) (q (w 0x51a014c5b50efe 0x100c120405586ae 0x278418241cf81e2 0x81e2cc83ef065e) (w 0x74a115c09f0eb1 0x74e04f87ff0af6 0x269c37a836100d1 0x267c0d0876c80d3)))) (q (q (q (w 0x12c19482068343 0x90629e892e840f 0xde41680370f3d 0x93c5f48beb1601) (w 0x20c1084251883a 0xc441aa840a84bf 0x62445a8c1e8553 0x1a1415d868d0a66)) (q (w 0x16846298813120e 0x14cc095895e8557 0xc66133891b0f62 0x1d5c4e0835301a1) (w 0x103c21c84310632 0xb541678bd90902 0xc6415b432f84ce 0x1a3448d831989b6))) (q (q (w 0xb541678267065e 0xaac48d86b4865f 0x3b40778463065e 0xaae16782d50192) (w 0x1f9a18cc2670631 0x2d1c04b432f8872 0x303a1abc3ad0677 0x13421bcc105086e)) (q (w 0x13641f343a79246 0x30ea1d7c3790f52 0x12541b1840f02ea 0xfbc22f81051806) (w 0x209c62941758132 0x1b043db82b8879f 0x11e41d783cf0fba 0x5d43ad43af8526)))))) (q (q (q (q (q (w 0xde41d78a2b0e52 0x12c0ba873a875f 0x1ec45364175968e 0x162460f82691256) (w 0x236a134c45f07d2 0x1edc62982690156 0x1d6c3b2859f05fa 0x123c0ba87a90d82)) (q (w 0xde41498479075e 0x9a62078c0482eb 0x5d41bc8c470e61 0x2ac1388a76875f) (w 0x14ec52a807f07de 0xebc623848f020a 0xae20bac37902ea 0xde408286a918a6))) (q (q (w 0x246a15cc1750b42 0xaea1d7c00905ce 0x136c13082bb98a6 0xebc2d083850a4a) (w 0x4140ba831f06f2 0x262418b82c284c3 0xb5425481270962 0x1d5c13480d0824f)) (q (w 0x7dc0d580c1024e 0x41422f809903c2 0xae41ab835304c2 0x5d60ba84fb02ea) (w 0x6ae37f804b17b9 0x7de5a384d9091d 0x16242e08cad0649 0x14943ea8a130b0e)))) (q (q (q (w 0x2d1c4c881f70172 0x9841f3874084c3 0x2174349426182ea 0x30bc2318bd904d3) (w 0x2bba15cc26102ea 0xb0e1c58a21188e 0x5d45778c471381 0x14ac157849a862f)) (q (w 0x88416183170872 0xfbc3ee85ed104e 0x8860ba82610572 0x10e42958a870bc5) (w 0xabe4698aee84c3 0xb3c16a8a590cb5 0xedc00580150022 0xaea15cc40f0862))) (q (q (w 0xae42f184970ac2 0x8f408c810508c6 0x5d43c3809910fe 0xabc1ab82210b42) (w 0x986110817504c2 0x28b436980e316a5 0x10413783a307d6 0x38e0ba822104c2)) (q (w 0x5d621c8c110bc5 0x88639284d90e21 0x39c05e81db00e5 0x19b4343838d00b6) (w 0x118c469817515de 0x31407680830b2e 0x1b6c39886a9018e 0x1ce071822104ce))))) (q (q (q (q (w 0x10c18c812d05cd 0xdc464a87b084c3 0x1acc0e0872b056e 0xe1427d86a902aa) (w 0x414231817515de 0x1b6c39888d304ce 0x1412137c0e30442 0x14b42b7856b06e2)) (q (w 0xa9e37087b1054e 0x301c0e082290aa1 0x48c08e82a7056e 0xe14130872904de) (w 0x13ec354872d0e1a 0x5d44698aef015a 0x1cc082826708c6 0x38c11086db0e62))) (q (q (w 0xf6405c816e80e7 0x414066872f0faa 0x1cc21b80e304ce 0x3364ce83e880e7) (w 0x1cc36d892d0d25 0x1740bb412381c6 0x7c2010c31f0042 0x754010812b01ae)) (q (w 0x99c2ee85870b86 0x1f401180a88043 0x4b44ce80e68047 0x7ac11d80230422) (w 0x314415b82b503aa 0x125c01085d90a66 0x99c194845f070e 0x41c3608073075a)))) (q (q (q (w 0x8607186db0246 0x99c0108c2f0fa9 0x24e2010c0e30db6 0x1b6c30785c1181a) (w 0x103c1db4023820e 0x1d6c04982d50046 0x38c36d81230042 0x1c342a8402180e6)) (q (w 0x24c15583b68047 0x176039840f0042 0x12b42ff857712c9 0x270400582d50262) (w 0x17043ea883b0a56 0x99c2f185190c1e 0x13ec03980e300ba 0x41460240218042))) (q (q (w 0x86010805d08be 0x1ab43d483d90dc1 0xeb45a3802106ae 0x73a010c0e300e6) (w 0x66202ec0f11156 0x1f4c117846905b2 0x49a039c6ad0e8a 0xb5431a887f12c2)) (q (w 0x1f60f0849d0286 0x3362054c03b0815 0x305c23d40d7886e 0x19f40c6879d0692) (w 0xfc406b8223040a 0x10dc05c8741096a 0x12c26c863281cf 0x8407387a903a2))))))) (q (q (q (q (q (q (w 0x8e139802281cf 0x1c340a9813b02e1 0x15aa083c73d09f6 0x17bc23d85390a56) (w 0x1d14607844304f2 0x40c1c88a6b11a6 0x7040e58689113e 0x134c0e88437020e)) (q (w 0x39c0108a890892 0x840738a8904d6 0x2d1c135880e820f 0x167427f41238042) (w 0x50e43c824a824f 0x5be05680b10bf9 0x2cfa0b8c425088d 0x6ca0bac5250a06))) (q (q (w 0x140c3d682d9070a 0x39c356852502ea 0x1684025873b00fe 0x168428180e682eb) (w 0x7462d080e6831b 0x6543f9895d18f1 0x1fc0ba83850366 0x74429287ad05b2)) (q (w 0x63435685e504f2 0x12c39d80210dd6 0x1e9c339407380e6 0x1cc39b850302eb) (w 0x65611185b0831b 0x103c1dd87590e49 0x2dbc29287ad098a 0x934048839f0232)))) (q (q (q (w 0x6560c68293032a 0x16042d483bb07e5 0x1eb429284c5097e 0x65403987370ce6) (w 0x12c39d836f031a 0x18a41de85de831b 0x219c13341958afe 0x1cdc079818d0dd6)) (q (w 0x65400e41b380e6 0x6cc433815907e6 0x634375813f01e6 0x8e200ec0730e6e) (w 0x10dc3ea823d0206 0x10dc3dc810680e7 0x1f3c2218a6a82b3 0x1cc14e80f90d12))) (q (q (w 0x284c3ea85b3047a 0x5643a28279020e 0x56601086eb086e 0x63601080f10dd5) (w 0x11ec1c583f50935 0x7450985c1181e 0x74c2a68582832b 0xe1415081c10ad6)) (q (w 0x8437586ad05b2 0x1c940ca823d0a4a 0x20c35e88d8832b 0x10dc50985c10192) (w 0x1baa0c6c18d032a 0x3b4122802100e6 0x40c0c94073831a 0x1c401681f0831b))))) (q (q (q (q (w 0x22c02d833702ee 0x1ab40c681d30326 0x10e44ae80210dd6 0x1f5416c83850b0e) (w 0x1cc52287251212 0x4fc3a2405b8a4a 0x1ce11e88c880e3 0x26ea045cb5505a5)) (q (w 0x464105418d89de 0x65646680168327 0x150c4f98a1710bd 0x14da0d9c4fd1756) (w 0x1ac40d941d188ea 0x2fb41d541b383a2 0x17142c48b470e4e 0x150c2cd828b0be6))) (q (q (w 0x12c0e887370366 0x75623981f28367 0x7c62df859d1085 0x2a120cec1d70339) (w 0xd842d541f38a5a 0x1cea114c9ef0443 0xc5422942398096 0x916167864a8477)) (q (w 0xcc2125cb330ce5 0x19ca130c45908be 0xc1462d426f905e 0xba42e583a3063e) (w 0xa9e025882705d6 0x20c06480ed0925 0xe8c1f584351046 0xc441bb82eb05d2)))) (q (q (q (w 0xa9c38d84fb059e 0x89a155c2c70b9a 0xb84130842f1806 0x28ca157c62507d6) (w 0xccc18e838300ca 0xabc32e82e70c96 0xaac48b8677054a 0xc341bb835505da)) (q (w 0xa9c38d84fb0622 0x44c16782bd0cae 0xa9e2e68479058e 0xaae2518a6f1799) (w 0x89c156807518c1 0x1a8c1a586df0422 0xddc155865b05d2 0x3b45a283110106))) (q (q (w 0x12c38d84fb018e 0xb3c02684d90d72 0x2d416381150c4a 0x17e113805e8557) (w 0x1242155c2ab0ce1 0x14642e8840f17f6 0x98417383eb175a 0xab62da82c7059e)) (q (w 0x149c1a085550ac9 0x5b433782ad063e 0x1c6c33b84ef058e 0x22fc16342ad904e) (w 0xc1c31d8a72856b 0xfac5ce8691195a 0x118415a82e70746 0x209c38d82c70b3a)))))) (q (q (q (q (q (w 0x13742078558856b 0x19bc156886f0b3e 0x146444686690226 0x98431282cd097e) (w 0xb1c45f82e707d6 0x44c0f782b484c3 0xaba130c261058e 0x29e4176831106ee)) (q (w 0x13f433b84e7059e 0x209c38d82c704c2 0xecc1cc8382855b 0x19a2157c09318da) (w 0xabc3308021054e 0xccc188830d06aa 0x139c156865d05ce 0xb3c15e865704c2))) (q (q (w 0x3b4548426188f2 0x8401f823d0d3e 0x19bc15386c501ae 0x10141f58435158e) (w 0xb1c13082eb05d2 0x39e02080e681af 0x39c130c2ab0cd1 0x29e2073c0d70ce2)) (q (w 0x13f438d867705e6 0x982153c2cf0a06 0x2ea2130c0d70042 0x2eb4334851904aa) (w 0x18941668503111a 0x39c16382610d3e 0xa9c5008bac8557 0x1a7c462866904aa)))) (q (q (q (w 0xaac36042a7858e 0x98406b8671054e 0x2bda130c0e7058e 0x2342153c5030b2a) (w 0xbcc153871b0b26 0x128c13086c9179a 0x35c33882c701ce 0x35e06b867110ae)) (q (w 0x35c33c82cf1285 0x9bc33b40e78cba 0x35c33c865b059e 0x8f4367826684c3) (w 0x205a137c2cf0dca 0x21c42f587f1133e 0xccc137869f04f2 0x2cf417485b30616))) (q (q (w 0x195c13084c70b3e 0x19bc32d82cf057a 0x19e433880e713fa 0x105416386c501ae) (w 0xbb453c426f858e 0xb3c16684e10557 0x1c2a089c2c70226 0x72447a8683030e)) (q (w 0x484367802f0966 0xb3c32b8673136a 0x35c33c826f0cb6 0x14520e4c2c7082a) (w 0x12c130426f87fa 0x72616381c90d82 0xb3c025820d0ced 0x1a0c02f42618392))))) (q (q (q (q (w 0x76c17f405f8d3e 0x9844da801700be 0x2e4026834b0cd2 0xb1c16782e9080a) (w 0x39c32d80d70cf2 0x13ac33b405f8392 0xab6273865b1226 0x98438d8b911919)) (q (w 0x72402f84e7055a 0x17e06b8679058e 0x1b0402584f30ced 0x19c20e4c2c709f6) (w 0x19dc28184d90bf2 0x22fc173805f0096 0x98602f82c70a06 0x14642cf81830ce1))) (q (q (w 0x13f451889130226 0x19e402f82c70c4a 0x44e130871b01ae 0x60e06b84250cf1) (w 0x20142ea8b630d91 0x1894108823d0306 0x39c1d182c7022a 0x16dc58389ec8307)) (q (w 0x1824333831d0826 0xdf40c18087012a 0xc4433882f105ee 0x44c33b820d14f2) (w 0xb3c15e86570106 0x98438d80d70cf2 0x21e0e4805f0946 0x21c06b8bb10cf1)))) (q (q (q (w 0x44e0798678810f 0xdcc2aa418381ae 0x8360ed856b12ee 0x1a7c0a18227041d) (w 0x31c0418077041a 0x5c1bb81830192 0x29e44da831105ee 0x19dc4fe866f009a)) (q (w 0x1b1431885251196 0xb3c15e8657010e 0x5b408a81670c4a 0x17c16380e70392) (w 0x98438d80d70cf2 0x25bc0ba867880bf 0x17c48d83cb0d3e 0x35e05c8670810f))) (q (q (w 0x21e043805f1236 0x21c32e87890d3d 0x219c33940878cd2 0x3cc02f891b0172) (w 0x19a435480210cf2 0x2cbc33940e7810e 0x39c5a381158126 0x19e402f891b0cb6)) (q (w 0x21e33480870042 0xf62073c9750ce1 0xa142ca8a1b10ce 0x3cc04385bf03e6) (w 0x50e33480210cf2 0x50c38d804101cd 0x195c0a640e78cd2 0x19a40108679057a)))))))) (q (q (q (q (q (q (q (w 0x19c20a1c0e70cde 0x19bc02f88530d32 0x50c37f81ab01ce 0x21c1908327065a) (w 0x39e33480210cf2 0xf642a787e301ad 0x1bfc07380a704ce 0xcb4193805f0286)) (q (w 0x29e33480870642 0xb34292860b0985 0x140c02840d780be 0x1bfc1f880b90f5a) (w 0xc84193832d0082 0x19ba028c669010e 0x2694422815f0b2a 0x17c02883c1081e))) (q (q (w 0x1bfc05386610596 0xcb419086690082 0x1102028c087064e 0x25bc33c80b98cae) (w 0x14433880a70cc2 0x29fa028c05f0cd2 0x297a053c59d08ea 0x1f432d40e78156)) (q (w 0xf942cf867701ae 0x279c16582c901ce 0xc9c1908669065a 0xfe432e8099010e) (w 0x13ec2d0847900a2 0x8453a866080fb 0x14432e807d0cf2 0x311c32d407d8cd2)))) (q (q (q (w 0xb3403e86ff0dae 0xcb4028865d00be 0x1f604383270642 0x147206bcb470b59) (w 0x4c04340e7968e 0x50e2398aa2810f 0x18ca0afc365080d 0x118c0ea416d8b5e)) (q (w 0x60e025893e82eb 0x14020e4c31f0dcd 0x13e447a41d58b3a 0x83628486f483e7) (w 0xbea130c4f5135d 0x142c40b42858582 0xabe28489a6855b 0xaa20d0c1a50341))) (q (q (w 0x3f405741a589ea 0x14452b865c815f 0x19bc05881ce8553 0x84330807d074a) (w 0xaa433c8657057a 0x144193832d13ce 0x25f433480870642 0xaa433c80210cc2)) (q (w 0xa40ba40518cd2 0x46412f40298886 0x155c3598073018a 0xa41f0888b0156) (w 0xaf432b80a70cde 0x19dc02883210592 0x103c437866e8053 0x14a424b812700e7))))) (q (q (q (q (w 0xe44081851900fb 0x72c08c80170986 0xfe40a986b308c6 0x128c014805f059a) (w 0x140c32e84e700a2 0x21e27e8677027a 0x130c28c855f00f9 0x1acc23181050232)) (q (w 0xb34043866107f2 0x19dc251802900be 0x1974273805109fa 0xfac33c40298a06) (w 0x21bc20784250782 0x146429481270cde 0xa435981190986 0x17c16684fd0cee))) (q (q (w 0x1302014c2cb00a2 0x17c16686b30232 0x167c0dc407d8052 0xa601482c9059a) (w 0xa6014807d0ced 0x334a03ec1b510a9 0x21e0aa81511052 0x19da053ca9500a1)) (q (w 0x6e638d804b09b2 0xa428181110981 0x19c438d82cd00be 0x2c9400b41cf8372) (w 0x19841f780ed01f2 0x73c33986790db6 0x29c38d81b90ce2 0xbb41f787ee81f3)))) (q (q (q (w 0x19c4339867906d2 0x73c32d80a70372 0x1c6c0258677027a 0x197207cc0f9018e) (w 0xf841f581b98126 0x41407484c70062 0x73e13884630cc2 0x19dc2cf88b70371)) (q (w 0x118c05580c9039e 0x150c5e941b9818e 0x9e433781cf8bee 0x31c05584630372) (w 0x25b402841b984e2 0xa2c0e7425f8372 0x2e840c388bc839f 0x31345aa861f051e))) (q (q (w 0x14f41b683eb0cba 0xf2c32b82bd099e 0x15ec2bc846308f2 0x8642ba85eb03ce) (w 0x55c0a342a980a2 0xa1433a840b0a7e 0x22dc32e8c0116aa 0xd8415486770b3e)) (q (w 0x73c33785eb10e6 0x32410c85750af6 0x118c12f866109f6 0xaf410f80ab0162) (w 0x3e41e580510cae 0x102c32d40b18372 0x22dc17684fd0cba 0xb342cf84e509ba)))))) (q (q (q (q (q (w 0x4f433b415781f2 0x14e4055846302ae 0x6e4028892f018e 0x2c20abc0b1026a) (w 0xa2c31d41b9827a 0x150c27285f70592 0x167423081b90cee 0x3e416681570cde)) (q (w 0x14a058c0b1026a 0x2f64014834f02ce 0x118c1c881db00ea 0x3bc44d80170cb6) (w 0x2c407680510856 0x3c43304053809a 0x5a029c0b100a6 0x3c4077866111ca))) (q (q (w 0x2c4029865d07d6 0x130a029c113002f 0x76c08080750336 0xa40ca804d0222) (w 0xb3402f80510ce6 0x29c00b86790796 0x1094029848706ee 0xa600b867900a2)) (q (w 0x5c33c80b90cc1 0x2d1c33840298052 0x13d407c40538052 0x2c61a8856a814f) (w 0x43405cc9df043d 0x43605a813d12a6 0x243449b831b11b1 0x14c32e805f00a2)))) (q (q (q (w 0x166c0148671016a 0xb245c941138106 0x44c2218cc316b2 0x150c2cd8b45018e) (w 0x2d4166810d0cee 0xab2086c0290ce2 0x6a42bc8113936e 0x87c10d8451089e)) (q (w 0x29c15e879b16ce 0x19bc01380b500a2 0x3e40148671021a 0x15dc1ce811282af) (w 0x179c1ea83d105de 0x19c405a8051057a 0x21ba089c27f0052 0xba0b3c51b085a))) (q (q (w 0x59c5b48829023a 0x9fc13e811313ee 0x434337802702ae 0x14432b82bd014e) (w 0x196c07c80290ce2 0xf1c5d58072805f 0x130408882cb0592 0x20c5e284fd0a32)) (q (w 0xbc26c8b450cee 0xa433880530cba 0xa6028805f059a 0x1c9c3438391153d) (w 0x1392017c3f50e6a 0x24342a1858710aa 0x1dac025876080a3 0x1ce20e8be880bf))))) (q (q (q (q (w 0x87441680391865 0x4400580f88073 0xea44808207002a 0x1c8a053c3ef0b42) (w 0x118c39240f987de 0x149c17084c4821b 0x44e1d18c548223 0x1d0208ec3230391)) (q (w 0xb84089815789b2 0x4741f88765086a 0x11e43d789388227 0x59e5a38530823b) (w 0x1bb20cac06f0de1 0x8f4109419b8366 0x86e50f8a348373 0x230a12fc3d90ff5))) (q (q (w 0xe8c10d428585ca 0xaa627d81528437 0xf42140c6170501 0x272a15ac3d306b6) (w 0xae60e3863717aa 0xaee09a813d17a1 0x90215ec5710ba5 0x7443a4424184f6)) (q (w 0x249a0e8c7530dda 0x1674003427b86c6 0x1ac413281268583 0xa161c751152a) (w 0x19ac076828d1156 0x9c43138541056e 0x14e41ae81ad03d2 0x95c03c821d043e)))) (q (q (q (w 0x162431c4257827a 0x11d414585f51796 0x1ac438282570156 0xb0c2ce81b30e92) (w 0x16f435883a4851b 0xd0c27142c38ea2 0x14ac58a85db0b06 0x24343f042c78b7e)) (q (w 0x16fc2de846b12d6 0x4840e987468593 0x27ec393809f15d6 0x16f448282c916ee) (w 0x27e3a886ed0586 0x17c20e9c7a70dd9 0xb1c2c180dd0a96 0xb0e16089050b3a))) (q (q (w 0x10cc115c22b0dd1 0xb043dc823d081e 0x8aa164cbb70586 0x103c16480dd13f6) (w 0xb0448287b9047a 0x1caa115cbb70586 0x150c0f842c980f2 0x33c02280ea83e3)) (q (w 0x102405e85c7039a 0x343e288970516 0x225c0e740458b3a 0x225c29b40bd8156) (w 0x161c2c583be839f 0x99c2ee42cb8faa 0xb4e09e8882859b 0x2c0088015002d))))))) (q (q (q (q (q (q (w 0x15aa16cc4390862 0x7762aa8cc903ba 0x4ba170c0210dd1 0x21340d8412f8066) (w 0x125a0d8c54313ca 0x51439942e7868e 0x2ac3c98b5e828b 0xb4c10f82ed0a72)) (q (w 0xba6230813d1796 0x54008800b0051 0x2d7a008c3850017 0x166c02884e5008e) (w 0x24342c385430f26 0x14bc2b5401588c2 0xbf400580478716 0x24040054015802a))) (q (q (w 0x414028c8ff02e6 0xfac02842eb87d6 0x5cc233800a80a3 0xadc13885a485df) (w 0x2afc50883de85e7 0x16742fa85f70b12 0x10942f4815c85f7 0x8bc16c415d8dfa)) (q (w 0xb642f1422f8332 0x1fd217ec9050a5a 0x152c0058177046a 0x2d94482832f05fa) (w 0x3c00b4235962e 0x41a00bc0130012 0x118411742fd80b6 0x11d417d422f8b3a)))) (q (q (q (w 0xa2c59642fb8516 0x8d217fc23d0baa 0x31d200bc0170582 0x8f44c942c18a52) (w 0xb6648282d8860f 0x3de37480f702b9 0x16dc1e882b508a9 0xad62458bd682bb)) (q (w 0x4c004800f00a5 0xc2e52b875080a7 0x2a07bc0f70e65 0x14c354430d88d6) (w 0x7c60f886f880a7 0x6c4520838b0015 0x2774230890d0b0e 0xb1c2f8800a8363))) (q (q (w 0x1b4407b4317920a 0xa7c11f829c81ef 0xbb432485f4847f 0x29545e582710156) (w 0x207a18cc59d00fe 0x1d9a123c2470b72 0x7ac400431b854a 0xc7e3c486f883d7)) (q (w 0xc864558c4d0191 0x27140b78611147d 0x576327815c82df 0xc8e3a88b1f0e91) (w 0x4ca16bc2d70411 0xb1c1864325868a 0xb1e2ce896b120a 0x2c040fa833d0419))))) (q (q (q (q (w 0x93c0f0825100e6 0x4a617c812880e7 0x94620e8bbb1601 0xf242418055090d) (w 0x185c059812880ab 0xc2a059c27704e6 0x9c45a3813f12d2 0x1fe423e83b68253)) (q (w 0x7a403b821c8617 0x1d1c0038bb683d3 0xb1c599859d03a6 0x2d1c3a883230e6e) (w 0x253c3a4400780a6 0x15c42fd80db0a72 0x109c10641d38b66 0xaa2186c5d50ba6))) (q (q (w 0xeca154c7470576 0xb54000839b189a 0x1d2c5ea870d0046 0x20d2000ca570552) (w 0x43fc873f08fa 0x627d8a570552 0x1d1c0c282bb029d 0x11d40e989ad0ba6)) (q (w 0x94c5a387370b3a 0x17941464023800e 0x1bb401180008553 0x13ec5a387370552) (w 0x9c452b80070b9a 0xa8445d85d48003 0xb6016819c8047 0xc6c1c582550045)))) (q (q (q (w 0x150c2d985c50016 0x2c5c23085f70bea 0x15a2011ca730b3a 0x8c5408543054a) (w 0x3b4027419d84e2 0x148424b86670cc6 0xccc2ea85d3081e 0x4ac105404f8716)) (q (w 0x1bbc113831904ab 0x4ac01642a18de2 0xb629785050a6a 0x75c2b782b318a6) (w 0x1684027823d0542 0x150c2d9858b0b0e 0x2c297838b0bee 0x24c453985f50b8a))) (q (q (w 0x4fc23080530b3a 0x75c183404f968e 0x254c21586f10baa 0x14e42d980531262) (w 0x16742fa85f70a86 0x13c5a3813f08c2 0x17dc2a1831b009f 0x67409f8b1708c2)) (q (w 0x6761388001168e 0xa862ce84611261 0x16c0c282b50411 0x254c09e8739029e) (w 0x2a043e085390ad2 0x5e4150833b08d2 0x45a384fb033a 0x1a000c05304e2)))))) (q (q (q (q (q (w 0x21c20c2c00110e2 0x2ac34e419d8002 0x26ec10f853905da 0xad62ce813d05a6) (w 0x53c23882bb0e8d 0x464113820a829f 0x1d2406d858b029e 0xa4c2d0819d056a)) (q (w 0xa6c0c2824f047a 0x27620a7c4750002 0x11d40c2c96b056a 0x91c046816a8577) (w 0x107448a870d105a 0xb4371408d8b9a 0x161c2e286730016 0xbfc2fb85f50a92))) (q (q (w 0x14c2d086f1138e 0x234410802d8b3a 0xad40e8841d0616 0x53c15d8b470bca) (w 0x2340e8414f8002 0x53a17fc0a100fe 0x293c03e414f88ea 0xdfc2a8407d83de)) (q (w 0x1d2403e874712c6 0x1d2c386814f054a 0xa6c149809f0486 0x1bc20cec19d0002) (w 0xc1e03f876712ea 0x150c40e81cf03e1 0x73e2f2859d060e 0x19cc115828b0df1)))) (q (q (q (w 0x1f433941f180a6 0x2d1c0e781f08457 0xa2c37841cf88ea 0x2d1c152822b03e3) (w 0x42f281cf05fe 0x180a115c19d029e 0x74414682ff80fe 0x53c0ce822b0dda)) (q (w 0x53e00080530bca 0x53c09f88710e6d 0x27a0a7cb470002 0xa4c14d825310e2) (w 0xaea0cec14f0002 0x73e5a3813f039e 0x17420fac1e103e9 0xb20c3c5d5030e))) (q (q (w 0x11d4016c13f01b6 0x4f45f3841d027e 0x61c2ba85b30432 0x14c0e7841d03ea) (w 0x6740a781790002 0x1fc163414f968e 0x1bb40e8828d0516 0x17940ce813f029e)) (q (w 0x53e5a3800100a6 0x29cc2fa85c50015 0xa7a0cec4610b3a 0xb0a115c00101e2) (w 0xb6411a87b90c8e 0x13a00bc053002e 0x14c150818502f2 0x6165a3813f08c2))))) (q (q (q (q (w 0x1bbc43b890302a5 0x150c03e859d1092 0x6140f8890d0b0e 0x4fc230800105d2) (w 0xa2c0a78b470456 0x40a7822b030a 0x22145aa820c8003 0x627d8000829f)) (q (w 0x197c128829900a9 0x10744cc86010c42 0x128c34d40559342 0x152c2c1405580aa) (w 0x6162ce8bb7062e 0x181c62680ad14c1 0x1dbc15c422b8e1a 0x22ac4ed822b1792))) (q (q (w 0x14c53a818501fa 0x11d418c422b8002 0x2d1c1158673099a 0x2b842218aba8457) (w 0x8f46138583007a 0xf65a38053176e 0x82401e824b0e71 0xa4c04f822b0e76)) (q (w 0x4a40e7403d968e 0x9c417f403d807a 0x1d2404f80070ea2 0xa02003c053007a) (w 0x91c04681a300e6 0x184c2e689150142 0x70c02a403d883a 0x184c2e68915168e)))) (q (q (q (w 0x79c0a74055883a 0x74a039c5750af6 0x9cc14a830d08ea 0x1bb40e3859d04e2) (w 0x79c6128072811b 0xb4c4dd821906ba 0x4f43a5870d011a 0x1ce37681c712f6)) (q (w 0xb6c30e86dd0c81 0x4f437682b900e6 0x1d2c3a487370552 0x2d1c00385cd14ae) (w 0x612003c70d0002 0x1d9c39d8bb71912 0x13ec0034073968e 0x22a4192800a800f))) (q (q (w 0x13f4250807d0c5a 0x150c2cd80010382 0xa641af40a1800e 0x110c00587750a56) (w 0xc5c4fc85f104e2 0x166c0e08905163e 0x4543ae41298a86 0x402980a10252)) (q (w 0x1b42050cb47000e 0x82403e8a2b188e 0x131c02980a105ae 0x17da050cb47000e) (w 0x4fc1388b1f112e 0x150c2f280a1039e 0x27a050cb47000e 0x27e00380a10366))))))))) (q (q (q (q (q (q (q (q (w 0x11fc00583770265 0xb2050c44308d6 0x1c0c05085191102 0x70427e862d00fa) (w 0x10740038543098e 0x179401e8055027e 0x19cc5a38001013e 0x2d1c00085e5007a)) (q (w 0x10ac04f402d813e 0x1b740d28258807b 0x15616d81c305aa 0x93c623808d0ee1) (w 0x27c2e682a9175e 0x17940e880010386 0x2d1c39b8007098e 0x11ac06d408d805a))) (q (q (w 0x1c0c293800b0b8a 0x2862a1862d00fa 0x2843a3803d00a9 0x1d2c39b81d1011a) (w 0x2d1c04f802d0e0a 0x1c26380010bca 0x14c117400789f6 0xa5c190402d800e)) (q (w 0x1dbc09e82e90572 0x4386802d0ece 0x2d9418f402d800e 0x1c149802d0a86) (w 0x6c40398754805b 0x139c27884f70296 0x40038053005a 0xb417e8208805b)))) (q (q (q (w 0xada016c007168e 0xc6413882650f5e 0x11e400081c105d2 0x118400b86f9138e) (w 0x14c5a3802d027e 0x277400a403d800e 0xf200ac1650a86 0x271c00a876709e2)) (q (w 0x4fc23080170df2 0x40e08053005a 0x12e400bc007168e 0x9c40bd804e805b) (w 0x5c00082e90d66 0x1c5a3802d027e 0x5e40f8804e807b 0x14c01e86f1138e))) (q (q (w 0xb409f8461002e 0x271a00bc007168e 0x139201ec461002a 0x5442881b50556) (w 0x13f42c3803d1092 0x150c0d8890d0bee 0x167400081c100a6 0x2d1c016813f08c2)) (q (w 0x13ec00b4001800e 0xaf44ff40018002 0xb4a003c7db041a 0x27e44b5853904e2) (w 0x9cc1278062802f 0x6c059402d84ee 0x282a00dc6b30192 0xa5413780070842))))) (q (q (q (q (w 0xb433984a3054a 0x1cb4138827304ee 0x100409e80010dfa 0x77c12a400781fa) (w 0x8643398be7047a 0x1c28882b515c2 0x168400b8733044e 0xf2c149800100a6)) (q (w 0x17944e6813d0b3a 0x439587270002 0x1c9413a872a800f 0x2072003c001000e) (w 0x150c2cd85e5139a 0x197c2d9833e802f 0x1dc413882f901b6 0x2ebc12781f50242))) (q (q (w 0x1cb400b873308ea 0x1dd200bc0070002 0xf658f8271049a 0x47c39480b70135) (w 0x2ebc12781f50242 0x5c392803d0e66 0x3dc00380010e5a 0x4393829300a6)) (q (w 0x26443dc4007800e 0x2ccc138872914e6 0x264200bc00100fe 0x5c2e486cb0efa) (w 0x5e000873300a6 0x16fc00b8bff0e55 0x5e00380010e66 0x7a454080391781)))) (q (q (q (w 0x7d43578271023e 0x1cb40f0807f175e 0x5c00380010dfa 0xa5c00d4039827a) (w 0x49c13881790046 0x1cb402985e505d2 0x6e00380010072 0x1e410f85391745)) (q (w 0x4f400d8725016a 0x82a00dc0070002 0x54113818b0312 0x56234890d0b16) (w 0x1c9405a8c09005d 0x1f041388465002a 0x1cac2a184691502 0x17942d080170036))) (q (q (w 0x11e4149800100a6 0xc62003c4fb000e 0x1a1a00ac5e5139a 0x95c0b78c4313a2) (w 0x5433982650946 0x17941e5859d0e26 0x1ba427886fd00a6 0x5e09e8001000e)) (q (w 0x2d6403c828b021d 0x4f400b8725016a 0x1c374872b09e2 0x1ba200bc0010e4e) (w 0x11d400080070a6e 0x1c387401b802e 0x240c1ea40238002 0x2e34221858716b2)))))) (q (q (q (q (q (w 0x166c05a80231042 0x6c39280170a86 0x75c15940178002 0x1c4c252826504e2) (w 0x17942d0801505d2 0x1cac27880070dd2 0x2e416440158002 0x5439280b516b2)) (q (w 0x5c39584f1027a 0xa2c54040158002 0x5c00a85430037 0x600080070dd2) (w 0x1e176886b0399 0x66400ac4330015 0x5e2ce89fb120a 0xa2011c001022e))) (q (q (w 0x260098009001e 0x179402280bd14bd 0x34067400f8002 0xc4024830501d6) (w 0x4e4558402801b 0x322016c02d08c9 0x2f5411f402f8d42 0x22ac0e380ad0c0e)) (q (w 0x13ec07e802f018e 0x1be2017c1e103f2 0x5c3b7802f001e 0x69c004870d0002) (w 0x1bb43a5802c801f 0x3c3a884fb0552 0x3e0048001002e 0x2b453c89510b45)))) (q (q (q (w 0x31c28388ab000e 0x19cc2518001075a 0x13ec38680f30796 0x4c0ad4007801e) (w 0x1c143a586ed01e2 0x8c27d82a9000e 0x3ec0a84007800e 0x3b41bb8498801f)) (q (w 0x2ac1f580c7172e 0x1c34882ed0d76 0x1e23a80010b3a 0x5e287850b13dd) (w 0x9e43ba803718dd 0x162c2f04023997a 0xbe1a2800a805b 0xc600484750389))) (q (q (w 0xde36c80670435 0x1bfa01cc4250eed 0xcd201ec62d0392 0x4bc25e404588e6) (w 0x1265098587111a 0xfb44fa8a53006d 0xde2cc804b0746 0x12628185250091)) (q (w 0x88c51b404f8626 0x140c2c3889880a7 0x311c29687470bb6 0xcdc0234055809e) (w 0x7742e181770aaa 0xe2c19785db0d6e 0x12c07c800b0a56 0xc600485ed0062))))) (q (q (q (q (w 0x81c005838b06f5 0x1c8c005404781f2 0x118c031c4af145a 0x2c4ee81d480cf) (w 0x1ce56387950716 0x20ec07a841f009d 0x2a9c28180370c8e 0x1c9a027c7a7081e)) (q (w 0x13c207803702e2 0x51420e8312806f 0x13c01b83ad153a 0x107c37440378b32) (w 0x13cc085404f8dda 0x107c24787290122 0x103c41d83ed0092 0x12402a87268093))) (q (q (w 0xfb43d3840f009e 0x10ac06f4049806e 0xfb402481710e4e 0xc044494037806e) (w 0x9a2024c1e1027a 0x2441d87b10902 0x103c0f080910656 0x13e01b87a70dee)) (q (w 0xe202ac59f0401 0xde01b874f009e 0xe622c845f07b5 0x1ddc21582eb0e61) (w 0x1e9c37b80370042 0x13c1f78046809f 0x1d3a01bc40f006e 0xb4415740479166)))) (q (q (q (w 0xec41db85d10732 0x1e6432800a809f 0x1ec2046c00902ed 0x24136409b8012) (w 0x28600488f8813f 0x169a059c0090b05 0x2432240b78012 0x2f600486c68173)) (q (w 0x1b5206dc00917c5 0x245f340eb8012 0x3de00489c681eb 0x1ea07cc00909b5) (w 0x24093407b8012 0x42e00483c481f7 0x78a087c009037d 0x2402c41158012))) (q (q (w 0x45e004819680b3 0x61208fc0090ef9 0x2a543bb40098012 0x4a617586f6824f) (w 0xdc12d412f808e 0x11c37b80210eee 0xde09787310132 0xfac21b803900c5)) (q (w 0x11e21b80668073 0x54a01bc7a7006d 0xbea033c1390342 0x311c395412f8096) (w 0x1ca2099c04b0eaa 0x1c343ab875f0092 0x12209cc1331666 0x2ccc3a340498e1a))))))) (q (q (q (q (q (q (w 0x4e402582eb0e92 0x124393413f8a06 0x209c3a487530e96 0x4fc2fc81390096) (w 0xc2024c0371166 0x2bc406f4031886e 0x1bbc32381210062 0x12445986ed104e)) (q (w 0xfb40974031806e 0x15ba024c0370062 0x14a42c385c5005e 0x3ec5f684d503ae) (w 0x341f4402f8a06 0xa2c0b485890b8a 0x11d45f6812f09aa 0x2ac2cc804b01f6))) (q (q (w 0x4cc0f0813d043a 0xdc0188049005e 0x191c11187e2801b 0xdc018800d00a6) (w 0x19fc39a400d8f4e 0x8452f874e805f 0x1d0405a81270dee 0x2a346184031801a)) (q (w 0xde33e85670ade 0x343a087d10061 0x12615689f68063 0x20ec06d809b1939) (w 0x36e1dc82c080a7 0x49e3bb80210ded 0x1baa097c01d0e85 0x4ce018800d07ce)))) (q (q (q (w 0xc400681a7025d 0x88c51187828273 0x1cdc1f8800d0062 0x4cc149824f0272) (w 0x34018812f0e4a 0x34181812e8267 0x32fc099c0310266 0x9c423b89488273)) (q (w 0x1da45ba89fb1716 0x12c006876702da 0x1bc2006c1330062 0xc4025874901c6) (w 0xd9a09fc13309b2 0x4cc09c813f152a 0x2a09cc0310096 0xfc0b982ef11fa))) (q (q (w 0x30a409c413f87e2 0x2ac43aa41458266 0x12c3b4800d146e 0xa4c11181450062) (w 0xf5c099400d8272 0x20fc2b7400d801a 0x160466b85b08063 0x84379413391aa)) (q (w 0x142c3b9876f13de 0x8437541398a1e 0x2ac1768a34828b 0x20c16780c514f2) (w 0x167c1f58b2b12de 0x308405680228297 0x53e17087328047 0xa20a2c1450e85))))) (q (q (q (q (w 0x1e9c0ca416580aa 0x5a639d876701c6 0x1bc20b6c2fd0e85 0x1d9c39580e314ea) (w 0xedc25487ec82e3 0x5ce0a788490dde 0x5de3b480070e75 0x2645da823d02e5)) (q (w 0x2a04cc14f1092 0x1c3a141738392 0x5a40b841798ef6 0x245a0b4c8b30e92) (w 0x54453c813505da 0x2cd45e28119059e 0x2bd20b8c4fb0a4a 0x25405f822d02fa))) (q (q (w 0x3194662813b03ca 0x218c0908b2f03e6 0x29ec45988670e8e 0x5c400684fb02fe) (w 0x16f204ac169001a 0x3404ac0951166 0x7e40118098817f 0x3453d81e101c6)) (q (w 0x4e427d814b02e2 0x51204cc00d0bca 0x5a405f80990f4e 0x26445987508133) (w 0x8f43c38732817f 0x1be43d780a105d6 0x314c0f081f90046 0x11e43b7800d0b42)))) (q (q (q (w 0x29ec04c8743017e 0x2540bc4023801a 0xba04ac00d0046 0x3400381710296) (w 0x5dc0bc809502da 0x2a54658800d0046 0x1bec00386ea8047 0x1cdc0038752805f)) (q (w 0xfac21b8062812b 0x461c5801080c7 0x26639e80070ee5 0x155a050cb090ea1) (w 0x2fe006813d0a1a 0x38e08d81fb02a9 0x342778a7b017d 0xbc01081bc817f))) (q (q (w 0x46e0068071000e 0x1fc152897b0501 0x46c0bc8ab5001a 0x26427780e30192) (w 0x8c3d3800d017e 0x1fe1d0857c801b 0x8c26c80910019 0x8e31684b6801b)) (q (w 0x103200ac43b0029 0x1cda048c9f300fa 0x53c39340bf828a 0x1c010875281c7) (w 0x1cf208dc179017e 0x4e43a5412181ce 0x2d1c020814e8273 0xba0a2c5bd017e)))))) (q (q (q (q (q (w 0x439a411b8236 0x25e04b86ea8297 0x1d120aacb470e4d 0x340f541698f02) (w 0x5f63b7844082db 0x1dbc38e805d02f1 0x13f4048862e82ff 0xf2c0be875106ce)) (q (w 0x1c740a6409182fe 0xbac3a8417d8ede 0x1d0c04886f902fa 0x164240417982f2) (w 0x19b434a839117b2 0x137c04d87510886 0xf741c0877b1722 0xf2c05a836709fa))) (q (q (w 0x340bc80910df2 0x8c0ff8b348123 0x8e00685250b3e 0xe8c172804502c9) (w 0x541de814282cb 0x3405180a50052 0x11b411b80ce8287 0x5c0a640cf81ca)) (q (w 0x1bcc0a640e594f6 0x1acc3b0814c82f3 0x1f5c2c383bf0232 0x5e413387d51212) (w 0x342928a7b01ca 0x3240b780c681cb 0x3cc00684fb14f6 0x128c0728769027a)))) (q (q (q (w 0x396003809102e2 0x17202bc057019d 0xb2c48440cf94f6 0x46406786ed04ce) (w 0x1d2400685250d66 0x4e401c81710ea6 0x396048800701ca 0x59453c80bb0c71)) (q (w 0x167c1d182cf008a 0x2ac02b8054808b 0x28c05280c50052 0x342cf83a30106) (w 0x104380814c80af 0x5a407280910242 0x34048804101ca 0x2ec02d87368177))) (q (q (w 0x246048804101ca 0x2ee04886c30eed 0x15fc10881430bbd 0xa12072c00d0b0a) (w 0xe43a74121814a 0x341b782128073 0x1acc01681928273 0x1d3400681390286)) (q (w 0x1de429286f7044e 0x2ec01187650012 0x24401c800d0122 0x332011c6c30176) (w 0x2342a6856b02be 0x9ec0c783bf0256 0x1f5c00a857f0b0e 0x3e43ea895d059a))))) (q (q (q (q (w 0x3413383a30a4a 0xe62cf8652805b 0x8c05d80910059 0xb41ec87e2805b) (w 0x27a2011c00d0046 0x1c643b5844b015e 0x32043b2402d81fa 0x1de45db80b309b2)) (q (w 0x8c3a0800d005a 0xb604886f70eee 0xe142a6883f0ad5 0x16242e08289195a) (w 0x284c07580f1047a 0x10dc37b85250faa 0x2443bb802d0e9e 0x20c5a7402d801a))) (q (q (w 0x162407983bf0192 0xb343eb80370b0e 0x99c29280f90faa 0xfdc00680210e9e) (w 0x2443bb802d0042 0x12c1b3402d8046 0xde011802d025e 0x2d5a048c4d90e91)) (q (w 0x140c09983d904d6 0xb4011812f001a 0x3408a4023806e 0xde0f68080805b) (w 0x206233845d02e5 0x2be44e8903043d 0x2ce006812d10c1 0x1baa05dc00d0241)))) (q (q (q (w 0xc3c2d540cd832a 0x85c0bb892f17e2 0x31c0b7813d026e 0x1c3427d84010192) (w 0x8a44c340eb801a 0x3e62da865909ae 0x7bc14e80250371 0x20c0b78135042e)) (q (w 0x3e427d80c9018e 0x128c07584c70802 0x34011870d075a 0x9ac149822701e2) (w 0x1934162807e81d7 0x24bc3bf853f0cd6 0x5dc03fc5b5061e 0x85c10a813d026e))) (q (q (w 0x324063807702de 0x45600684fb0e1a 0x19c286817b0a2d 0x13ec09e86b3054a) (w 0x28fc30a82de80cf 0x194188801f0612 0x4f435982a500ce 0x7e00685b509f6)) (q (w 0x48639d80510e91 0x19c03880510129 0x3b407980ef0242 0x8c1d684a3022a) (w 0x9402284c08243 0x7bc03f8071025b 0x4d409b8217042a 0x324063807702de)))))))) (q (q (q (q (q (q (w 0x8c38683ad0946 0x13f425084c709f6 0x7f2099c00d0242 0x11402b8bc50292) (w 0x1bc37640458136 0x8c022868a80af 0x14400683dd0942 0x8f4490404580ae)) (q (w 0x26c04080578902 0x1bac39b86890722 0x8c07980ef008a 0x11600680ed07ba) (w 0x11403880070259 0x48425084fd0266 0x7c08a4045875a 0x85c10a807e803f))) (q (q (w 0x31c03b816f026e 0x3427d870d0192 0x116075804480df 0xc4203fc0b50d99) (w 0x61c15783390612 0x20627d85b510de 0x3ae022807f0045 0x57208accb30089)) (q (w 0x34c00185d50ae6 0x454042808f01aa 0x1c342088b45018e 0x3ac0118045016a) (w 0x34e0b780c8808b 0x1c3409e84f3043e 0x356006827901fa 0x4f4079870d01a5)))) (q (q (q (w 0x3cc063800d09e6 0xa2075c4a301a7 0x8041f480b9006e 0xf4059846d133a) (w 0x167c25083a309fa 0x1d040758765001a 0x2b140944037808a 0x1de44ce86ba807b)) (q (w 0xfac05d8023007a 0x1143a080370e9e 0xe4408b8480806f 0x1d3c05a866d0d26) (w 0x1bdc1ee809b1722 0x13643b284fd04d6 0xf60068045006e 0x1edc01e8113007d))) (q (q (w 0x13f45c8874f04d6 0x11401b84d90eca 0x2e422d84e8807b 0x293c5d5807d044e) (w 0xf43bc83810b36 0xdc26c87650796 0x8a01bc00d008a 0x2a2c03c403d958a)) (q (w 0xed40128111115a 0x16641d183ad0a06 0xf401b83ed0176 0xed45628744807f) (w 0x11601f80370046 0x1ac0ec82cf0055 0xc2015c00d0a52 0x102423d838f0a4e))))) (q (q (q (q (w 0x1a2401580f5023e 0xa4c281848b01fe 0x12c39d84f30046 0x3543a287d3006e) (w 0x1141f8873701fa 0x12c251803f0e76 0x1b0c01b4023806e 0xfc406987368057)) (q (w 0x1cec37583d90b62 0x12c25185030056 0x8e0068023006e 0x343a9825f0dd9) (w 0xc626c80228057 0xa9c0188b0d0e91 0xf401b804b0406 0x1a3a018c023016a))) (q (q (w 0x1bc41ec8c45021e 0xc401b804b09b2 0xf60068023016a 0x1d241ec83f11445) (w 0xdc02584d90de2 0xc4011803d001a 0x1cd4396814c8047 0x1c3452b80230002)) (q (w 0x17445e785d48063 0xf660082be806f 0x2d1c3bb80090e81 0x2600680230e62) (w 0xc40118a570e61 0xfa40028bf68063 0x70405580db0ade 0x17d41388871043e)))) (q (q (q (w 0x14a437185870b1a 0x31dc4e680fb0256 0x4f406a87250e6a 0x12c251848f09b2) (w 0x3401185030b42 0x1407e8944800b 0x1c1c2cc8c2c800b 0x36201fc00d07b2)) (q (w 0xc4281803f000a 0x4ba002c02308f2 0x341074031968e 0x11600683d8807f) (w 0x842035c00d04c9 0x340514079801a 0x28e006820480fb 0x98a052c00d0149))) (q (q (w 0x3413340b3801a 0x27e006809e8173 0x172205dc00d0aa5 0x3405b40d3801a) (w 0x3560068672816f 0x2d5a06cc00d0c1d 0x3405e40db801a 0x3ae00686da817b)) (q (w 0x1c1a07ac00d0e05 0x341ee40fb801a 0x3fe006810a81fb 0x642085c00d021d) (w 0x34021410f801a 0x16600680588087 0x5ba088c00d05e5 0x79c045400d801a)))))) (q (q (q (q (w 0x90444a81810af6 0x4f45b082791012 0xb2045c4f10b6a 0x22f40344113808a) (w 0x1a60a3863f1752 0x3f407a85470119 0x94c11041158046 0x20543bf892f0486)) (q (w 0x2e6c41c8854822f 0x2fd41d8412189ba 0xd6c2bd800d013a 0x2d844048873043e) (w 0x128c13c813d09e2 0x43a9874b0e1a 0x4a601180050e4e 0x4a4376836f0085))) (q (q (w 0x832021c023000a 0xedc2bd833d0282 0x18f443781871336 0x4a62da80930856) (w 0x15ec0f3800d035d 0x4a2095c219043e 0xf2c021875109e2 0x1c9c00087530946)) (q (w 0x1c9c3158023000a 0x2a021c023000a 0x170c0b685e1068e 0x167c5e281150166) (w 0x1d4439b85250c5a 0x8c0028727168e 0x61c02740b38942 0x13ec18780930856)))) (q (q (q (w 0x16d4393870d0946 0x1d4c02187490166 0x10e00280230002 0x3ec3768023036d) (w 0x10c3a785030b32 0x140aa4043800a 0x1402187370046 0x83432a823a8087)) (q (w 0x13e0c085d10c3e 0x1cc2059c0e10339 0x5c02e40e18f12 0x1e240a540178e1a) (w 0x243bc40fb8046 0x26413801701f6 0x60404580f101f1 0x128c328892f0a16))) (w 0x16d413c870d0046 0x1cc2045c0430012 0x209c011808b14b6 0x45c0430012))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,1769950938648330244),(2,1876065),(3,17114521721),(4,1031448024155390017),(5,14631420108),(6,3837373163580757827605),(7,4021858628614853533734),(8,15101280465),(9,27179630624),(10,139103053717710),(11,1040449),(13,140203706294465),(14,139104932773974),(15,4665268683393259123046434566996032),(16,16980385985),(17,1876181),(18,139649050722388),(19,69827109380183),(20,9798992004),(21,9187487473779599999040),(22,15101075640),(23,864760405808562240),(24,136903559970901),(27,13429792702690895822924),(28,1040449725517127830),(30,123616576179717359735947270),(31,101167016476820),(32,139102516093015),(33,1876192),(34,16711688377),(35,1139534415280136405),(36,2576175535504660282335779562733614),(37,2040039),(39,11419342031401130288249699757784349165262305968174),(40,123709488275616),(41,1139531664957341856),(42,1040453574143393927),(43,4564091869070332473175255584596093),(44,995409879811727505),(45,1139536614907363414),(46,69826102444097),(47,8053940326),(48,113260906021007),(49,1139534415682789589),(51,572023680042270736),(52,1416267478904454459064050296558173572991139884),(53,12953559213),(54,69825095983126),(55,314474553374921034967143841824),(56,117656200593472),(57,1148541614803321047),(60,103366039732372),(61,1121518367771648213),(62,14295408787),(63,8523849815),(64,314474553374912023370110976066),(67,309517050192942522480126623760),(69,125908510826561),(70,12483674284),(72,126458870366295),(74,1008875593884500054),(75,8301998720045908934720),(76,69277353599062),(77,12953575596),(78,2150173131189781296628164591108116),(79,12953559214),(80,1008874494372872279),(81,12685090965),(82,14295408773),(83,1121520017173307552),(84,544991085953605639),(87,74357719596934544566501398),(88,9298230995219213844621),(89,9408852905719221198999),(91,139104999653550),(92,16980123837),(93,101167016550548),(94,140204712902876),(95,963838496421363776),(96,163847),(102,8301994205449890218048),(103,69827109404737),(104,477432143741042708),(105,17114833069),(106,15301615702),(107,68177841807427),(108,139104999932097),(109,139104932593728),(110,981897982156210240),(111,138555176222816),(112,136353669906497),(113,954831297166606400),(114,9335165008616789344420),(115,68177841971287),(117,136904298913985),(122,8781713155606768705748),(123,1148539965200146604),(126,15504023725),(127,140204444229792),(131,139103523578070),(132,21103746043025361843976138716644630574),(133,12953518225),(134,1013432525932642388),(135,990910679573004421),(136,58337607564901277579354133),(137,16711950529),(139,314474552821518694062750154798),(141,4649138019455497584704),(142,76170628661464936785870912),(143,17114456236),(144,609138438975003871659186159776),(145,1139534415145148503),(146,3984965149814423920645),(147,1117016410968490048),(149,170158797841031594347185735462958785724454),(152,125355869642884),(159,136904298897568),(162,9335016339795132284992),(165,116556689252436),(167,1013426472713093184),(171,136353804124263),(172,1139534415145902166),(173,222108462882848),(176,2150175606163202355626893258145796),(177,38085074315869460290191404),(179,963886877013647447),(181,32038969451238373051219972),(182,1108009767845683387),(184,1139537714687434873),(186,122609976574048),(192,563017027993190445),(193,1121518367436087502),(195,68727664771117),(198,66527366266942),(205,1148544913605656640),(207,8523595835),(210,544991085953933380),(213,981897982155620454),(221,125358687567957),(251,14228062295),(257,139653412798551),(259,136904298946775),(260,138552828133500),(274,57177960472612),(280,69823015378970),(281,119688342092277902438055968),(284,136903559790678),(288,572025879065534511),(290,108310284689493),(304,544994935318478933),(309,712769),(314,140194712707159),(327,2576175536713659888931101622157374),(328,1026944425064693846),(338,8121016368),(342,33551455035463848864268334),(344,252565762797351157964002607108),(371,8302034746649542697120),(373,123709488275649),(378,37782843027612184959664194),(391,69827377823823),(398,15053020595190753755202),(422,8560320698774942154901),(428,779181013812297732),(436,56631627399206),(437,8389304380),(442,127008023109777),(447,57181383032837),(449,262472305868950137102397882384),(452,69827377504288),(457,139652339761278),(458,116005255479381),(467,549710667369563436866280407063),(486,572014334193623105),(512,68723839180832),(513,222655534071814),(529,6510190624),(542,9335115473968623616188),(546,218257487560708),(548,1139536064412590180),(555,50583642480708),(576,106115624304785),(581,963875881762865213),(583,116556286443604),(591,1121518367436087446),(604,8389304385),(613,126456722808896),(620,843863),(630,56631627194406),(643,57181114834976),(649,8389402718),(657,110016824845891427021455428),(664,963886877013647444),(671,1648378493358686254),(689,130300651741269),(692,126458200227942),(725,4095636594410358423596),(733,1148554809748234455),(763,140203706269886),(770,10133946406),(771,1823994134176776196),(774,14462706768234515324934),(780,5704433683),(781,1823994134512320516),(783,1819512527466643500),(784,1842030525603495980),(790,127008962699471),(798,8389304402),(801,14610298737421724516418),(822,180241),(829,127008962617540),(830,139102919524565),(840,9076811516241478590662),(850,999917878961684551),(851,74357129229057796870897696),(853,9076798001593970114583),(857,843812),(861,1148541614467752086),(863,163857),(878,68726255476821),(901,32038895664264827462058000),(902,67),(906,38387158331941711203450884),(907,1144039658134085701),(927,468429893161099269),(959,69827377741886),(962,136353804124245),(964,696385),(969,140203706269907),(973,51682885484566),(981,1318997),(983,1134995625105686592),(987,1116981226327769152),(990,262472306053458114634320543810),(995,468429892758446116),(1009,136903627808952),(1026,69827377725500),(1036,136353669906464),(1037,8389402704),(1041,8412688192243149996164),(1043,136904567431383),(1048,468429892288651341),(1050,54431530385428),(1053,139102986444973),(1054,8523227183),(1079,69827377856604),(1083,6778568772),(1085,10133700628),(1091,563007134804615245),(1101,6778749013),(1105,1787976885251342354),(1109,262151),(1121,972895731307806868),(1124,69827377668156),(1143,8412580035474758303764),(1158,140204511650014),(1162,16912310364),(1164,936844940499099788),(1174,696337),(1175,69827377872958),(1177,1135033556780195901),(1182,5839044670),(1186,696352),(1190,218257487486980),(1192,262149),(1193,7382818917),(1194,138553499295951),(1195,932341890627543180),(1201,507923),(1208,572024229865054246),(1209,1144020420103487504),(1212,9150598491986426708088),(1213,57181517258799),(1215,57181517660230),(1216,57181517684806),(1219,69827377741889),(1221,6778691664),(1222,1026938370905677910),(1225,1148541612991152304),(1228,68725651284027),(1229,8389361723),(1233,8707800048278948495422),(1240,76773910835514902993420304),(1243,563007134804754509),(1244,1026940575633998021),(1246,68916815471344631917691028),(1252,563007134804648013),(1261,5704515589),(1271,69827176546369),(1275,69827377872990),(1277,140204712829133),(1281,98414478770258),(1283,130304812507261),(1284,55531511914501),(1292,1237009),(1305,224855832674336),(1310,37480722203628425615786021),(1313,117661972824128),(1315,8389435477),(1340,8120746052),(1349,9076770979996205965462),(1366,136904768757975),(1371,712736),(1376,4362584124),(1378,8523849793),(1387,69823350849558),(1407,126459139006569),(1410,6308945982),(1416,4362256404),(1417,6778798085),(1441,6913040471),(1442,712724),(1443,712789),(1446,60480052568151),(1469,1819512527936520224),(1470,495453140527923222),(1474,119687567288493311217205314),(1476,69826370871318),(1487,712721),(1496,794644),(1505,50583239294995),(1506,129757876101316),(1516,123709958094993),(1536,1842018981268070406),(1541,9076843046387410395302),(1565,9187491980683735875782),(1574,1824004582758588422),(1583,1148554809278374072),(1617,1318932),(1625,794711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3e601184b90295 0x340b5824316f5 0x22ac4ed8089189a 0x13ec20080c9018e) (w 0xd340ef803e801b 0x54414b81190432 0x22044c02302a6 0x384045804301f2)) (q (w 0x260218023104e 0x4aa02dc12300b5 0x142c09e84f10482 0x261c1b085b50302) (w 0x222045c279125e 0x45c25084fd026e 0x3404584fb0ad2 0x14c4497850b044e))) (q (q (w 0xe4c13c805b0412 0x8c25185a10002 0x2414980430e1a 0x16e26c8724801b) (w 0x7dc01187890e49 0x260118009001a 0x36497850b051d 0x38c044c92d00cd)) (q (w 0x22e00280230012 0x3e637881710df1 0xe44240805917b1 0x26c496869500b3) (w 0x3e4010876701fa 0x38c08d808b08c6 0xf2c0048043000a 0x128c00f408b8046)))) (q (q (q (w 0xf2c0048089098e 0xe4402b401f8116 0x43404d80ef0d0e 0x1cac03780fd01da) (w 0x2402184a30dd2 0x7c04580230796 0x8c2b180f480af 0x19ec12287bc80df)) (q (w 0x2340b680dd0666 0x1bc29c854713ee 0x18b42cf84fb061e 0x1bc437984a101fa) (w 0x1be1e580050e1a 0xf460084270139 0x4ec09b853f0cea 0x20f40bd812a807b))) (q (q (w 0x1dfc01e815302a2 0x34201ec30f125e 0x1d8418780930856 0x142c01e409d89f6) (w 0x281c090403d925e 0x13f4250802301ea 0xb9c5e240d18b3e 0x156c2ae800b01bb)) (q (w 0x27c04682b702da 0x41404d80d10a8e 0x3f4316859f08c6 0x15c037809d0942) (w 0x22c0048043003e 0x634178812a803f 0x5ec27d897b027a 0xdaa02bc6b3054a))))) (q (q (q (q (w 0x25ec0bd805702c6 0x13ec04c86b3054a 0x8f44b989b080af 0x1da407e836b125a) (w 0x7c017814b00ae 0x8c25180010116 0x7e1e580090e1a 0x4f410c857b0c79)) (q (w 0x5ec35f870a805f 0x13cc09e86b302a6 0x24c017827d04fe 0x1bdc01087770ed6) (w 0x8c00f87310012 0x6aa017c043104e 0x5b42ad855d01ba 0x137404f808d056e))) (q (q (w 0x13f407e84a11816 0x209c3b2859f0c5a 0x3bc43d80e880af 0x15c02c869300c2) (w 0x24c3db84630136 0xbc3b280fd0c5a 0x1cc400486f7000a 0x10c4138023003e)) (q (w 0x75c0358992800b 0x143bc846101ee 0x10c413801f0dee 0x59c04b40058012) (w 0x7e01180010726 0x55a017c0231485 0x1400f802f0226 0x123a017c0430012)))) (q (q (q (w 0x290c08980230f0a 0x1400f8023005e 0x13a002c0430012 0x122004c4271332) (w 0x7e21384170f7a 0x8e18a84270101 0x16d40c080690efd 0xc7420b8036805f)) (q (w 0x37c3bb40378cce 0x12605686188087 0x1cc2027c3a716f9 0x1d9202bc6e901d6) (w 0x1d02030c6f101d6 0x2543a740698472 0x1d04000874480d7 0x23c222823280df))) (q (q (w 0x1bcc040cbb10846 0x22e386801701e6 0x1d3c376874b019d 0x294014408b8116) (w 0x181c0ad402980fa 0x1f607889db1156 0x1a2a040c0f30101 0xcc098408d8216)) (q (w 0xce002883b078e 0x1dfc4fb827f0b55 0x27600280d4812f 0x324041803300f1) (w 0x364029858b01da 0x39435540338172 0x19c17681190cda 0x13dc24e897f0d66)))))) (q (q (q (q (q (w 0x286434540a58746 0x2943a483750072 0xa4c019801508e6 0x1405c87470746) (w 0x92406582308067 0x100c4a6861f0c86 0x26dc58980ef0cda 0x13b424e80670a7a)) (q (w 0x13dc187813d12a6 0xab420d81868073 0x27dc199827f012e 0x110c0ba877f033e) (w 0xd401c874900aa 0xc3c3a587050b6a 0xd6002874709ee 0x12744bf82f70071))) (q (q (w 0x2b4158403989ee 0x3bc33689511156 0xd2c026807480ab 0xdd41fd89b905c6) (w 0x1a2c1c1810103b6 0x29e41bb888700aa 0x1d2c38282cf0622 0x143a4874709ee)) (q (w 0x29e40b5800e809b 0x1544a886a7015a 0x1e2007c0ef0cda 0x21c08c84a71406) (w 0x110c3de83ff001e 0x61c28d823d012e 0x103c2e885d51336 0x1d242cf804d078e)))) (q (q (q (w 0xc3c01a80290072 0xa4c01987510b6a 0xe8c27b874b0e0a 0x2743a3808b0e4e) (w 0x89430f400f800a 0x17442bd86070956 0x2f0c1db825d1412 0x10ac31e899b0182)) (q (w 0x1d442da80931192 0x1d1c27b874b0e0a 0x268a014c005013a 0x14b42d9843d0686) (w 0x26c1418053016e 0x12046518271050e 0x24c05c83ad03b6 0x1cfa019c92d0d16))) (q (q (w 0xa201ac2dd106a 0x3c045809d0066 0x1cf43808080801f 0x1d3a007c00f0e6e) (w 0x3e002800f01aa 0xa603d89550305 0xce09e860507c5 0x26f429580a30bc5)) (q (w 0x127c5458175002a 0x16641d183ed0cfa 0x251439387e3000a 0xe243a8821f0156) (w 0x12c3a48279027a 0x27437680f1001e 0x324077808c809b 0x1143f187270126))))) (q (q (q (q (w 0x3e007809d009a 0x1400780d50e6d 0x1bdc02086f8801f 0x14e05d8130809b) (w 0x208a02accb3001d 0x1c3408440678b22 0x11243ae4075835a 0x24203cc0050eb6)) (q (w 0x3c050874f0096 0x1fc007405580aa 0x1e24394400f80aa 0x84377829100c6) (w 0x1d740028739001e 0x13643aa4055800a 0xf2c03c80818096 0x1bba02ac00500aa))) (q (q (w 0x1c24007805d05d6 0xba02ec0050eae 0x27bc12083610012 0x1c2423c8279130e) (w 0x15400785b50eae 0x1439c805d0e52 0x1ce402e87290112 0x2b1402a4009800a)) (q (w 0x176175800e805f 0xdc00f81870c41 0xf4011827f04fa 0x17439484fb061e) (w 0x11e4004802f0dde 0x16d43ab8709001e 0x26002873900aa 0x1d6c0758ac50ddd)))) (q (q (q (w 0x1ce402a800f0012 0x13c41e64009800a 0x15403f8008803f 0x14402387ae8013) (w 0x3c23c80e307d6 0x1a040778a328047 0x10a42918bd90cce 0x24c44d88ef081e)) (q (w 0x1423182d50e1a 0x1f1c22b8a3c805f 0x20c408e840f04c2 0x844c581a506ee) (w 0x3c01182d5005e 0x8e004870d002e 0x1ba2009c70d0025 0x1ef44fb402f819a))) (q (q (w 0x10b420d800d00ea 0x24386800f08f2 0x187c0b58970801b 0x25440648013010a) (w 0x9c44d140378e1a 0xf61c881db00b2 0x146401b80ef0d0e 0x3443781871336)) (q (w 0x118c01c802f05d6 0x3c18785b50e1a 0xbe0118009002e 0xbc39682eb0de5) (w 0x22017c017001e 0x13d4011802f148e 0x1a9443b40238012 0x230c1e182cf0912))))))) (q (q (q (q (q (q (w 0x32406380830156 0xe8c1f5805101da 0x1c944b1807c805f 0x1c04007874302b2) (w 0x11e13c80230e7a 0x1bac13c848b1581 0x11e01186eb008e 0x110c077803d0d11)) (q (w 0x266c28c8097006e 0xe4006886f030e 0x2fc2da898d061e 0x3c23c80470526) (w 0x8c39e87010012 0x72c0a9400d800a 0x4f408186870047 0x118c398848f014e))) (q (q (w 0x18c01cc789006f 0x11e4006804308c6 0x36c37b403d801e 0x340218021007a) (w 0x1d0201ec00f08f2 0x13e401e401d803a 0x3c23c8043003a 0x2b1400ec00d0012)) (q (w 0xc09e860c807b 0x11e386837f02a6 0x15613883590135 0x1bdc1758a470e61) (w 0x34004800f007a 0xcc499403d803a 0x1762e68279100a 0x103c02e898100c1)))) (q (q (q (w 0xe8c348807b05da 0x3c1f785990096 0xe601c800e80bb 0x17401c894500ad) (w 0xf423180a701da 0x740068009001e 0x139c556803c8073 0x1baa01cc00f0072)) (q (w 0x1d0400e8ac50226 0x3601c800f001a 0x3c23c81070085 0x7656280050796) (w 0x19ac28f81250005 0x79c156853f0b56 0xd6c01d81a90af2 0x1e6c56b806d043e))) (q (q (w 0x9e44b1893d1712 0x13dc06b80b5003e 0xe562800d0012 0x1c54221805500b1) (w 0x2d14336808f0d2a 0x51402680b5004e 0x11e407380d7029e 0x340078b470796)) (q (w 0x1fc00640038006 0x3400e80038006 0x76582800c8013 0x25e44ab85450161) (w 0x1a4c1c881db17b2 0x8400e8443173e 0x1bdc08281570eca 0x341e5800f0012))))) (q (q (q (q (w 0x246200ec0050006 0x120404f85470162 0x14082839103b6 0x7c3368692803f) (w 0x55c3b2801d04e2 0x8400680b50796 0x3c00180090dee 0x245a387308013)) (q (w 0xfa001c003001a 0x1bc2004c00500a6 0x12c00784d90226 0xe00b8003001a) (w 0x54005846f0179 0x2e4fd80d3023e 0x1457f82750ea9 0x206c4438b84801b))) (q (q (w 0x1dec04288a30a26 0x1dcc27b80410186 0x35405a875f0e42 0x1de4002800301e6) (w 0x1d4c06a82030096 0xa2007c003000a 0x19c004401588ea 0x24540b04009800a)) (q (w 0x32403b80d50a0e 0x5e00280c709f6 0x103c00b80b50129 0x20c0048019021e) (w 0x2c07880c9018e 0x168400383f7044e 0x26001870d0526 0x5e0028ab701a9)))) (q (q (q (w 0x543a484d90e6d 0x2c00b874f0096 0x26007800901e2 0x1c4659819b0121) (w 0x272003c003000e 0x1364038400b9966 0x66c015874907da 0x3c003800b0e9e)) (q (w 0x352003c0030012 0x52c247800509b2 0xf2c06a40098006 0x1c00487268017) (w 0x14421a80b2800f 0x9c4057400980e6 0x166c48685f70b0e 0x11462f400f8a86))) (q (q (w 0x3c4009815a802b 0x5e00187730027 0x9ac00180990025 0x1aec1f580088027) (w 0x40c01186888013 0x1ce4275813d027e 0x14004874100d2 0xda009c01304d6)) (q (w 0x123c394805b09d6 0x1c00b80130296 0x7a009c003000a 0x25cc01681110546) (w 0x31c33680ed0d2e 0x1d1405a8203018a 0xc3af8021005e 0x1cd401286fb000a)))))) (q (q (q (q (w 0x5e0018013000e 0x1645a68b9f0d1d 0x11a400d828b0a72 0x3a006c4cb001a) (w 0x360068469016a 0x132c00a81570ec9 0x150c00d86f6801f 0x1c4006800f0096)) (q (w 0x16a004c0030012 0x240a5848f00ae 0xc0098007002e 0xc06a806a800f) (w 0xeb40034009800a 0x3c430d815a801b 0x24c01a8b110182 0x1d7c27b87210ee6))) (q (q (w 0x1bec0028003000e 0x22007c0030ef2 0x38437b4009968e 0x3e006800f0002) (w 0xe52009c0050015 0xfbc2488c3b081e 0x118c00382070022 0x1d4c09e836905da)) (q (w 0x12c3b4875f0026 0x4600780050006 0xca009c789000d 0x562fb879304e2) (w 0x14009800b0dd9 0x5429c804e8017 0x16ec27384610b32 0x4c3788011027a)))) (q (q (q (w 0x3c00583ef0096 0x1400381bb0017 0x44040800e8023 0x445a18015800a) (w 0xe5c17a8030802f 0x17c00a870d0016 0x4400780170b42 0x43ad400b800e)) (q (w 0xc002800d0ebe 0x1d4c5a380d4801f 0x4600280070006 0x3fa004c009000d) (w 0x1c00880090f56 0x2a402340098016 0x1245a38a7902a6 0x3c38b84f9034a))) (q (q (w 0x1400180070ef2 0x4403283828023 0xc440d2831d1466 0x1de427c89c90dba) (w 0x1c343b987170ef6 0x3c004802108f2 0x2c0028003000e 0x1a4c1458058800b)) (q (w 0x24230881901de 0x3400580050002 0x1bc1cb82f48023 0x4093876b0022) (w 0x24386800f000a 0x4c0018007001a 0x580090226 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h14 h15 h20 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1322,(R u37 Z2290 37),Z3319⟩,⟨Z455,(R Z1577 u15 15),(R (R Z2457 u44 44) u176 176),Z3903⟩,⟨(R u79 Z811 79),Z1811,(R u120 Z2678 120),Z4083⟩,⟨(R u21 Z1080 21),(R u36 Z2029 36),(R u121 Z2936 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1433,Z2343,Z3525⟩,⟨Z479,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3989⟩,⟨(R u20 Z898 20),(R u101 Z1890 101),(R Z2776 u56 56),Z4101⟩,⟨(R u21 Z1130 21),Z2086,Z3052,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1503 14),(R Z2380 u78 78),Z3663⟩,⟨(R (R (R u12 (R Z587 u4 4) 12) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z4012⟩,⟨(R u27 Z954 27),(R u101 Z1932 101),(R Z2830 u56 56),Z4130⟩,⟨Z1182,(R Z2164 u122 122),(R u121 Z3137 121),Z1182⟩⟩,⟨⟨(R Z349 u69 69),Z1530,Z2414,Z3811⟩,⟨(R u79 Z756 79),Z1755,Z2644,Z4048⟩,⟨(R u21 Z1052 21),(R u37 Z1972 37),(R u120 Z2901 120),Z4148⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2218,(R Z3209 u122 122),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1331,(R u101 Z2307 101),Z3327⟩,⟨(R u12 Z463 12),Z1588,Z2465,Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),(R u37 (R u21 Z2710 21) 37),Z4087⟩,⟨(R u85 Z1103 85),(R u120 Z2047 120),(R u121 Z2940 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1447,(R u14 Z2347 14),Z3548⟩,⟨(R (R Z507 u76 76) u78 78),Z1638,Z2551,Z3996⟩,⟨Z908,(R u101 Z1895 101),(R u120 Z2792 120),Z4116⟩,⟨(R u21 Z1142 21),(R u121 Z2102 121),(R (R Z3099 u122 122) u128 128),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u14 Z1510 14),Z2387,Z3670⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2613,Z4016⟩,⟨(R u20 Z990 20),(R u101 Z1937 101),(R u120 Z2840 120),Z4134⟩,⟨(R u20 Z1194 20),(R Z2169 u122 122),(R u121 Z3150 121),(R u20 Z1194 20)⟩⟩,⟨⟨(R (R Z379 u4 4) u136 136),Z1541,(R u79 Z2418 79),Z3818⟩,⟨(R u79 Z775 79),(R Z1761 u100 100),Z2649,Z4068⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R u120 Z2908 120),Z4153⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2222,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1339 u122 122),Z2330,Z3488⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1601 u91 91),(R Z2482 u128 128),Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z4091⟩,⟨(R u85 Z1107 85),(R u120 Z2057 120),(R u121 Z2944 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1470 u157 157),Z2358,Z3613⟩,⟨(R u27 (R u12 Z520 12) 27),Z1653,(R (R Z2565 u58 58) u178 178),Z4000⟩,⟨(R Z932 u84 84),(R u101 (R Z1904 u69 69) 101),Z2796,Z4121⟩,⟨(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3104 u122 122) u128 128),(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u14 Z1514 14),Z2399,Z3753⟩,⟨(R u14 Z674 14),(R u36 Z1723 36),(R (R Z2619 u59 59) u179 179),Z4039⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u148 148),(R u101 Z1941 101),Z2850,Z4139⟩,⟨(R u120 Z1217 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u120 Z1217 120)⟩⟩,⟨⟨Z403,Z1553,Z2425,Z3823⟩,⟨(R u14 (R u12 Z789 12) 14),(R u36 Z1771 36),(R u20 Z2656 20),Z4072⟩,⟨(R u85 Z1068 85),(R u101 Z1998 101),(R u57 Z2923 57),Z4159⟩,⟨Z1288,Z2261,(R Z3258 u128 128),Z1288⟩⟩⟩,⟨⟨⟨Z35,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u14 Z2336 14),Z3519⟩,⟨(R u12 Z475 12),Z1620,(R Z2486 u128 128),Z3983⟩,⟨Z883,(R u37 Z1882 37),Z2753,Z4097⟩,⟨(R u85 Z1111 85),(R u57 Z2070 57),(R u121 Z3028 121),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1493 85),Z2369,Z3644⟩,⟨(R u27 Z532 27),(R Z1657 u128 128),Z2583,Z4004⟩,⟨(R u20 Z943 20),(R u37 Z1908 37),Z2806,Z4125⟩,⟨(R u85 Z1168 85),Z2145,(R u57 Z3112 57),(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1518,Z2409,Z3757⟩,⟨(R u14 Z689 14),(R u36 Z1728 36),Z2639,Z4043⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R u120 Z2888 120),Z4143⟩,⟨(R u120 Z1224 120),Z2201,Z3192,(R u120 Z1224 120)⟩⟩,⟨⟨(R u1 Z414 1),(R u27 Z1560 27),Z2435,Z3866⟩,⟨(R u12 Z794 12),Z1785,(R u36 (R u20 Z2663 20) 36),Z4077⟩,⟨Z1076,(R u36 Z2016 36),(R u57 Z2927 57),Z4166⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u100 100),(R Z3262 u128 128),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1325,(R u37 Z2291 37),Z3321⟩,⟨Z459,(R u79 Z1582 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u79 Z812 79),(R Z1813 u100 100),(R u120 Z2684 120),Z4084⟩,⟨(R u21 Z1081 21),(R Z2035 u56 56),(R u121 Z2937 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1441 u76 76) u84 84) u91 91),(R u14 Z2344 14),Z3545⟩,⟨Z495,Z1633,Z2541,Z3991⟩,⟨(R u20 Z899 20),(R u101 Z1891 101),(R Z2777 u56 56),Z4102⟩,⟨(R u21 Z1131 21),(R u121 Z2093 121),Z3087,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1504,Z2382,Z3665⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z4013⟩,⟨(R u27 Z956 27),(R u101 Z1933 101),(R u120 Z2837 120),Z4131⟩,⟨(R u20 Z1187 20),(R Z2166 u122 122),(R u121 Z3138 121),(R u20 Z1187 20)⟩⟩,⟨⟨Z353,Z1533,(R u79 Z2415 79),Z3813⟩,⟨(R u79 Z768 79),Z1756,Z2645,Z4049⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u120 Z2904 120),Z4149⟩,⟨(R u57 Z1242 57),Z2219,(R (R Z3210 u122 122) u128 128),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1336 u122 122),(R u101 Z2322 101),Z3328⟩,⟨(R u14 Z465 14),(R u79 Z1589 79),Z2472,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u37 (R u21 Z2716 21) 37),Z4088⟩,⟨(R u85 Z1104 85),(R u120 Z2051 120),(R u121 Z2941 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1449 21),(R u14 Z2348 14),Z3551⟩,⟨Z512,Z1640,Z2560,Z3997⟩,⟨Z927,(R u101 Z1896 101),(R u120 Z2793 120),Z4117⟩,⟨(R u21 Z1143 21),(R u121 Z2106 121),(R (R Z3100 u122 122) u128 128),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1511,Z2388,Z3689⟩,⟨(R u14 Z628 14),(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u59 59) u179 179),Z4035⟩,⟨(R u20 Z1002 20),(R u101 Z1938 101),(R u120 Z2841 120),Z4135⟩,⟨(R u20 Z1199 20),Z2170,Z3155,(R u20 Z1199 20)⟩⟩,⟨⟨Z400,Z1544,Z2420,Z3820⟩,⟨(R u79 Z776 79),(R Z1762 u100 100),(R u36 Z2650 36),Z4069⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),(R (R u120 Z2909 120) u128 128),Z4156⟩,⟨(R u121 Z1268 121),Z2250,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1340 u122 122),Z2332,Z3491⟩,⟨(R u14 (R u12 Z472 12) 14),Z1606,Z2483,Z3915⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1874 37),(R u101 (R u85 Z2742 85) 101),Z4092⟩,⟨(R u85 Z1108 85),(R Z2059 u100 100),(R (R u121 Z2945 121) u122 122),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),Z2361,Z3639⟩,⟨(R u12 Z521 12),(R Z1654 u128 128),(R (R Z2567 u58 58) u178 178),Z4001⟩,⟨(R Z933 u84 84),Z1905,Z2797,Z4122⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1515,(R Z2404 u15 15),Z3754⟩,⟨(R u14 Z683 14),(R u36 Z1724 36),Z2626,Z4040⟩,⟨(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u148 148),Z1958,Z2851,Z4140⟩,⟨(R u120 Z1218 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u120 Z1218 120)⟩⟩,⟨⟨Z404,(R u27 Z1554 27),(R u79 Z2426 79),Z3824⟩,⟨(R u14 (R u12 Z790 12) 14),(R u36 Z1773 36),(R u36 (R u20 Z2657 20) 36),Z4073⟩,⟨(R u85 Z1069 85),(R u101 Z2000 101),(R u57 Z2924 57),Z4160⟩,⟨Z1305,(R (R Z2271 u76 76) u100 100),(R Z3259 u128 128),Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u14 Z2339 14),Z3521⟩,⟨(R u14 Z476 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2487 u128 128),Z3984⟩,⟨(R u20 Z894 20),(R u37 Z1885 37),Z2770,Z4098⟩,⟨(R u85 Z1112 85),(R u57 Z2074 57),(R u121 Z3036 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1496,Z2372,Z3645⟩,⟨(R u79 Z551 79),(R Z1658 u128 128),Z2586,Z4007⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1910 37),Z2823,Z4126⟩,⟨(R u85 Z1170 85),Z2154,(R u57 Z3117 57),(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u14 Z1519 14),Z2411,Z3767⟩,⟨(R u14 Z690 14),Z1729,Z2641,Z4044⟩,⟨(R u21 Z1048 21),(R u37 Z1969 37),(R u120 Z2889 120),Z4145⟩,⟨(R u120 Z1228 120),Z2205,(R (R Z3205 u122 122) u128 128),(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1562,Z2437,Z3868⟩,⟨(R u12 Z795 12),Z1791,(R u36 (R u20 Z2667 20) 36),Z4078⟩,⟨(R u21 Z1077 21),(R u36 Z2018 36),(R u57 Z2928 57),Z4167⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3263,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1326,(R Z2299 u173 173),Z3322⟩,⟨(R u14 (R u12 Z460 12) 14),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u79 Z813 79),(R Z1814 u100 100),(R (R Z2697 u84 84) u100 100),Z4085⟩,⟨(R u21 Z1083 21),(R u120 Z2045 120),(R u121 Z2938 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1444 u76 76) u84 84) u91 91),(R u14 Z2345 14),Z3546⟩,⟨Z505,Z1634,Z2547,Z3992⟩,⟨Z902,(R u101 Z1892 101),(R u120 Z2790 120),Z4114⟩,⟨(R u21 Z1133 21),(R u121 Z2096 121),Z3088,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1506 14),Z2383,Z3666⟩,⟨(R (R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z4014⟩,⟨Z981,(R u101 Z1934 101),(R u120 Z2838 120),Z4132⟩,⟨(R u20 Z1188 20),(R Z2167 u122 122),(R u121 Z3143 121),(R u20 Z1188 20)⟩⟩,⟨⟨Z373,Z1537,Z2416,Z3816⟩,⟨(R u79 Z771 79),Z1758,Z2646,Z4065⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R (R u120 Z2906 120) u128 128),Z4151⟩,⟨(R u57 Z1245 57),Z2220,Z3211,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1337 u122 122),Z2325,Z3375⟩,⟨Z469,(R u79 Z1595 79),Z2476,Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u164 164),(R u37 (R u21 Z2719 21) 37),Z4089⟩,⟨(R u85 Z1105 85),Z2052,(R u121 Z2942 121),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1452 21),(R u14 Z2349 14),Z3608⟩,⟨(R u27 (R u12 Z515 12) 27),Z1643,(R (R Z2562 u58 58) u178 178),Z3998⟩,⟨Z929,(R u101 Z1898 101),(R u120 Z2794 120),Z4118⟩,⟨(R u21 Z1144 21),Z2117,(R (R Z3101 u122 122) u128 128),(R u21 Z1144 21)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u14 Z1512 14),Z2390,Z3703⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u59 59) u179 179),Z4036⟩,⟨(R (R (R u20 (R Z1010 u4 4) 20) u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2842 120),Z4136⟩,⟨(R Z1206 u56 56),Z2188,Z3158,(R Z1206 u56 56)⟩⟩,⟨⟨Z401,(R Z1547 u78 78),(R u79 Z2421 79),Z3821⟩,⟨Z777,Z1765,(R u20 Z2651 20),Z4070⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),(R (R u120 Z2910 120) u128 128),Z4157⟩,⟨(R u121 Z1271 121),Z2252,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1355 27),(R u14 Z2333 14),Z3495⟩,⟨(R u12 Z473 12),Z1608,(R Z2484 u128 128),Z3916⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101),Z4093⟩,⟨(R u85 Z1109 85),Z2064,(R u121 Z3026 121),(R u85 Z1109 85)⟩⟩,⟨⟨Z88,(R u85 Z1487 85),Z2366,Z3641⟩,⟨(R u27 (R u12 Z522 12) 27),(R Z1655 u128 128),Z2579,Z4002⟩,⟨Z936,(R u37 Z1906 37),Z2798,Z4123⟩,⟨(R u85 Z1166 85),(R (R Z2142 u58 58) u170 170),(R u57 Z3106 57),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1516 14),(R Z2406 u15 15),Z3755⟩,⟨(R u14 Z684 14),(R u36 Z1726 36),Z2630,Z4041⟩,⟨(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u148 148),(R u37 Z1959 37),Z2858,Z4141⟩,⟨Z1222,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1222⟩⟩,⟨⟨Z405,Z1557,(R u79 Z2427 79),Z3825⟩,⟨(R u14 Z791 14),(R u36 Z1774 36),(R u36 Z2661 36),Z4074⟩,⟨(R u85 Z1073 85),Z2009,(R u57 Z2925 57),Z4161⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2273 u76 76) u100 100),(R Z3260 u128 128),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2341,Z3522⟩,⟨(R u14 Z477 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3987⟩,⟨(R u20 Z896 20),(R u37 (R Z1888 u5 5) 37),Z2771,Z4099⟩,⟨Z1128,(R u57 Z2076 57),(R u121 Z3037 121),Z1128⟩⟩,⟨⟨(R u65 Z115 65),Z1500,(R Z2377 u78 78),Z3651⟩,⟨(R u79 Z556 79),Z1659,(R Z2588 u122 122),Z4008⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1911 37),Z2824,Z4127⟩,⟨(R u85 Z1171 85),Z2156,(R u57 Z3118 57),(R u85 Z1171 85)⟩⟩,⟨⟨Z336,(R u14 Z1520 14),(R u79 Z2412 79),Z3774⟩,⟨(R (R u14 Z695 14) u142 142),Z1732,Z2642,Z4045⟩,⟨(R u21 Z1049 21),(R u37 Z1970 37),(R u120 Z2895 120),Z4146⟩,⟨(R Z1229 u84 84),Z2206,(R (R Z3206 u122 122) u128 128),(R Z1229 u84 84)⟩⟩,⟨⟨(R u65 Z437 65),(R u27 Z1566 27),Z2439,Z3899⟩,⟨(R u12 Z796 12),Z1808,(R u120 Z2674 120),Z4081⟩,⟨(R u21 Z1078 21),(R u36 Z2022 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1078 21)⟩,⟨Z1316,(R u37 Z2278 37),Z3317,Z1316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1328,(R u101 Z2304 101),Z3325⟩,⟨(R u12 Z462 12),(R u79 Z1587 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨Z823,(R Z1815 u100 100),Z2700,Z4086⟩,⟨(R u21 Z1085 21),Z2046,(R u121 Z2939 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1445 u76 76) u84 84) u91 91),Z2346,Z3547⟩,⟨(R (R Z506 u76 76) u78 78),Z1637,Z2548,Z3995⟩,⟨Z903,(R u101 Z1894 101),(R u120 Z2791 120),Z4115⟩,⟨(R u21 Z1141 21),(R u121 Z2100 121),Z3098,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1507,Z2385,Z3668⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2594,Z4015⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1936 101),(R u120 Z2839 120),Z4133⟩,⟨(R u20 Z1193 20),(R Z2168 u122 122),(R u121 Z3144 121),(R u20 Z1193 20)⟩⟩,⟨⟨(R (R Z375 u4 4) u136 136),Z1539,(R u79 Z2417 79),Z3817⟩,⟨(R u79 Z772 79),(R Z1760 u100 100),Z2647,Z4066⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R (R u120 Z2907 120) u128 128),Z4152⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2221,Z3231,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1338 u122 122),Z2329,Z3384⟩,⟨(R u14 (R u12 Z470 12) 14),(R u79 Z1599 79),Z2479,Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u164 164),(R u37 (R u21 Z2720 21) 37),Z4090⟩,⟨(R u85 Z1106 85),(R u120 Z2053 120),(R u121 Z2943 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),Z2356,Z3610⟩,⟨(R u12 Z516 12),Z1644,(R (R Z2563 u58 58) u178 178),Z3999⟩,⟨(R Z930 u84 84),(R u101 Z1901 101),(R u120 Z2795 120),Z4119⟩,⟨(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3102 u122 122),(R Z1154 u151 151)⟩⟩,⟨⟨(R Z270 u5 5),Z1513,Z2394,Z3752⟩,⟨(R (R Z669 u69 69) u78 78),Z1712,(R (R Z2618 u59 59) u179 179),Z4037⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 Z1940 101),Z2849,Z4138⟩,⟨Z1216,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178,Z1216⟩⟩,⟨⟨Z402,(R Z1550 u78 78),(R u79 Z2424 79),Z3822⟩,⟨(R u14 (R u12 Z788 12) 14),(R u36 Z1770 36),(R u36 Z2655 36),Z4071⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R (R u120 Z2911 120) u128 128),Z4158⟩,⟨(R Z1282 u91 91),Z2255,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u27 Z1358 27),Z2335,Z3517⟩,⟨(R u12 Z474 12),Z1614,(R Z2485 u128 128),Z3917⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1878 37),(R u101 (R u85 Z2746 85) 101),Z4094⟩,⟨(R u85 Z1110 85),(R u57 Z2067 57),(R u121 Z3027 121),(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1490 85),Z2367,Z3642⟩,⟨(R u27 Z528 27),(R Z1656 u128 128),Z2580,Z4003⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1907 37),Z2804,Z4124⟩,⟨(R u85 Z1167 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57),(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u14 Z1517 14),(R Z2408 u15 15),Z3756⟩,⟨(R u14 Z688 14),(R u36 Z1727 36),Z2636,Z4042⟩,⟨(R u21 Z1044 21),(R u37 Z1960 37),(R u120 Z2886 120),Z4142⟩,⟨(R u120 Z1223 120),Z2198,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u120 Z1223 120)⟩⟩,⟨⟨(R u1 Z408 1),(R u27 Z1558 27),(R u79 Z2428 79),Z3854⟩,⟨(R u14 Z793 14),(R u36 Z1775 36),(R u20 Z2662 20),Z4076⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,(R u57 Z2926 57),Z4165⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u100 100),(R Z3261 u128 128),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u14 Z2342 14),Z3524⟩,⟨(R u14 Z478 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2511,Z3988⟩,⟨(R u20 Z897 20),(R u101 Z1889 101),Z2772,Z4100⟩,⟨Z1129,(R u57 Z2080 57),(R u121 Z3039 121),Z1129⟩⟩,⟨⟨(R u65 Z116 65),Z1501,(R Z2379 u78 78),Z3661⟩,⟨(R u12 Z566 12),(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z4011⟩,⟨(R u20 Z946 20),(R u37 Z1913 37),(R Z2829 u56 56),Z4128⟩,⟨Z1180,Z2161,(R u121 Z3132 121),Z1180⟩⟩,⟨⟨(R u79 Z346 79),Z1527,Z2413,Z3810⟩,⟨(R u79 Z751 79),Z1737,Z2643,Z4047⟩,⟨(R u21 Z1050 21),(R u37 Z1971 37),(R u120 Z2897 120),Z4147⟩,⟨Z1235,Z2217,(R (R Z3207 u122 122) u128 128),Z1235⟩⟩,⟨⟨(R u65 Z441 65),(R u27 Z1571 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3901⟩,⟨Z797,Z1809,Z2675,Z4082⟩,⟨(R u21 Z1079 21),Z2026,(R u121 Z2935 121),(R u21 Z1079 21)⟩,⟨Z1319,(R u37 Z2287 37),Z3318,Z1319⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
