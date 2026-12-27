import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 6241869851) (lf 3326217)) (node (lf 9731940485) (lf 9002857885867424645268) (lf 53332622934048) (lf 3244363)) (node (lf 47830433718279) (lf 1468229558850871302) (lf 8389501005) (lf 1884262)) (node (lf 55528088969221) (lf 6510223437) (lf 16443416757) (lf 55528088969221))) (node (node (lf 10000343173) (lf 3154436111) (lf 123709890978005) (lf 3178785)) (node (lf 26940249612297) (lf 4228341787) (lf 55531981545509) (lf 3318163)) (node (lf 18143619768329) (lf 972891882010476680) (lf 69826438291535) (lf 138553498501216)) (node (lf 1026919682631049348) (lf 12470404365078758055954) (lf 2072701) (lf 1026919682631049348))) (node (node (lf 2582715319200744800263) (lf 1450033) (lf 1826911) (lf 3162411)) (node (lf 7748434236364146507923) (lf 12685058221) (lf 56631493189671) (lf 3219847)) (node (lf 1269787) (lf 7315497029) (lf 60480388137008) (lf 1269787)) (node (lf 1384489) (lf 9003002018649834406036) (lf 9445872510601273245884) (lf 1384489))) (node (node (lf 9740061023700435124228) (lf 417811) (lf 140202833862863) (lf 3309887)) (node (lf 14295408787) (lf 1459221259950268420) (lf 860263) (lf 1376296)) (node (lf 120958896734348) (lf 6375989319) (lf 2056439) (lf 120958896734348)) (node (lf 8560118009301034123400) (lf 9076798002144061472918) (lf 141304359002337) (lf 8560118009301034123400)))) (node (node (node (lf 1106053) (lf 11611185293) (lf 9224371956933029675162) (lf 3244303)) (node (lf 13758472325) (lf 4228177943) (lf 1013431976714764496) (lf 3211601)) (node (lf 10256777027746147745798) (lf 15503909063) (lf 68726792429613) (lf 123159530176596)) (node (lf 10773348923201055662084) (lf 15101206735) (lf 2056315) (lf 10773348923201055662084))) (node (node (lf 13221601413) (lf 4058562945784431820814) (lf 14832853205) (lf 3293473)) (node (lf 792713258540826760) (lf 12685107355) (lf 468429893160960036) (lf 3228003)) (node (lf 17593863946248) (lf 1044953874766004360) (lf 140203773452463) (lf 139653278580836)) (node (lf 2751782919) (lf 14698602707) (lf 68727664902236) (lf 2751782919))) (node (node (lf 11208351879) (lf 26941055115281) (lf 69825498701911) (lf 3309867)) (node (lf 46732801122323) (lf 1135011022429913260) (lf 468430992672604198) (lf 125353990062096)) (node (lf 1269907) (lf 14832771277) (lf 1007715) (lf 1269907)) (node (lf 26940786663433) (lf 1761367) (lf 69827243532351) (lf 26940786663433))) (node (node (lf 9731907719) (lf 1482805) (lf 14967070935) (lf 3227973)) (node (lf 14295441557) (lf 14295801989) (lf 7047258153) (lf 138549740404776)) (node (lf 122058542629014) (lf 6375989263) (lf 2056419) (lf 122058542629014)) (node (lf 483375) (lf 15101272279) (lf 3162371) (lf 483375)))) (node (node (node (lf 1409359877) (lf 15906218125) (lf 68725718605909) (lf 3326229)) (node (lf 113809185431687) (lf 4161060886) (lf 1153045214430691536) (lf 3178845)) (node (lf 14429659287) (lf 127008023044231) (lf 130307430383788) (lf 139652204838996)) (node (lf 99517145063557) (lf 14027432081) (lf 8523833435) (lf 99517145063557))) (node (node (lf 1006706695) (lf 16040468655) (lf 15101305045) (lf 3227941)) (node (lf 936845489248239752) (lf 68723570860085) (lf 9003074085041039229092) (lf 3309933)) (node (lf 101715094446217) (lf 181425459019852) (lf 131407076245678) (lf 101715094446217)) (node (lf 6912598055) (lf 51132995510293) (lf 68726725247036) (lf 6912598055))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 12913153249393756520526) (lf 3178813)) (node (lf 46732801122309) (lf 1432213954964701230) (lf 8781695141208057757862) (lf 1245208)) (node (lf 10403094669) (lf 13758931085) (lf 811059) (lf 10403094669)) (node (lf 468400752277356552) (lf 51682885648454) (lf 69827176415294) (lf 468400752277356552))) (node (node (lf 9731907717) (lf 32988906012692) (lf 17114587351) (lf 3162439)) (node (lf 12147925125) (lf 125908377182341) (lf 128108608659625) (lf 125356405981236)) (node (lf 158331889188880) (lf 16040730831) (lf 1859763) (lf 158331889188880)) (node (lf 3288703013) (lf 123709622493337) (lf 3252619) (lf 3288703013)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 68725718556749) (lf 3244315)) (node (lf 13892706439) (lf 12416516248) (lf 15504023779) (lf 3342685)) (node (lf 963853893275631750) (lf 14564253833) (lf 7449927759) (lf 138552827412566)) (node (lf 125906229502117) (lf 6107603027) (lf 16980599003) (lf 125906229502117))) (node (node (lf 1543626759) (lf 12819226767) (lf 139103053717709) (lf 3211559)) (node (lf 5570207763) (lf 1423205656064065580) (lf 9003074085041038983332) (lf 3309935)) (node (lf 972878684850667668) (lf 5436448837) (lf 7449976881) (lf 972878684850667668)) (node (lf 127005338443943) (lf 50583239688212) (lf 9445872513900345131196) (lf 127005338443943))) (node (node (lf 13745036271621) (lf 434227) (lf 15101321435) (lf 3326269)) (node (lf 10268876947) (lf 1613893) (lf 1908841) (lf 126454038577176)) (node (lf 120956615032972) (lf 1695823) (lf 2056437) (lf 120956615032972)) (node (lf 128105521225897) (lf 9076798002144061571270) (lf 9445881521099733975230) (lf 128105521225897))) (node (node (lf 10268844169) (lf 9002857885867424759972) (lf 53332690051105) (lf 3293511)) (node (lf 1237015) (lf 56630151012359) (lf 1941613) (lf 1736788)) (node (lf 29140078370853) (lf 8781650092566125265038) (lf 16980549845) (lf 29140078370853)) (node (lf 3020201997) (lf 1794139) (lf 3350935) (lf 3020201997))))) (node (node (node (node (lf 155653) (lf 12685025453) (lf 6376087635) (lf 3178765)) (node (lf 11611021453) (lf 4228276263) (lf 53332622835744) (lf 3260747)) (node (lf 5838675991) (lf 14430101703) (lf 8389500973) (lf 2064508)) (node (lf 55528894341157) (lf 53331750395921) (lf 17114783975) (lf 55528894341157))) (node (node (lf 11074084997) (lf 7449468967) (lf 139103322218715) (lf 3211553)) (node (lf 2951695233922430500872) (lf 8254906427) (lf 59930162274341) (lf 3342687)) (node (lf 18143619751945) (lf 1044949476048404616) (lf 69826438291503) (lf 139653010145376)) (node (lf 1368103) (lf 14430150867) (lf 68727732019293) (lf 1368103))) (node (node (lf 10134560903) (lf 26941189333009) (lf 53332690034775) (lf 3195179)) (node (lf 1220629) (lf 139100905971885) (lf 61029808136231) (lf 3342715)) (node (lf 155035032051730) (lf 5167947789) (lf 60480387940400) (lf 155035032051730)) (node (lf 26940786663461) (lf 9002984002601856041108) (lf 2089087) (lf 26940786663461))) (node (node (lf 9740061028098481635332) (lf 12550840499) (lf 15101321423) (lf 3326271)) (node (lf 117110136283283) (lf 14295867589) (lf 7047274537) (lf 116559507521576)) (node (lf 12819062935) (lf 7449731143) (lf 2023651) (lf 12819062935)) (node (lf 8560118009301034107016) (lf 9076798001593970114710) (lf 17249059068) (lf 8560118009301034107016)))) (node (node (node (lf 1204357) (lf 15906218149) (lf 1810525) (lf 3293455)) (node (lf 918828891648401540) (lf 4161159206) (lf 1153045214564942040) (lf 3342673)) (node (lf 10268893331) (lf 14430036103) (lf 13429788191944442740780) (lf 125358553464916)) (node (lf 10773348927599370608644) (lf 14027448465) (lf 8523849851) (lf 10773348927599370608644))) (node (node (lf 13221666949) (lf 11879702695) (lf 16980353243) (lf 3326241)) (node (lf 936828446616682632) (lf 12819325083) (lf 486445941139210276) (lf 3309923)) (node (lf 17593863929864) (lf 647245) (lf 131407143362735) (lf 138553901154406)) (node (lf 6912548903) (lf 14430134419) (lf 68727664902204) (lf 6912548903))) (node (node (lf 11208417415) (lf 3288703017) (lf 69825498701903) (lf 3326251)) (node (lf 29138736029701) (lf 1564735) (lf 495453140528185382) (lf 126453501706256)) (node (lf 1532059) (lf 15906513101) (lf 1007699) (lf 1532059)) (node (lf 468400752277372964) (lf 52232641470535) (lf 69826438225983) (lf 468400752277372964))) (node (node (lf 92919001325703) (lf 29140480991253) (lf 17114587355) (lf 3260741)) (node (lf 99516071190661) (lf 15369543813) (lf 7047258153) (lf 1474612)) (node (lf 122058542629006) (lf 7449731087) (lf 2056403) (lf 122058542629006)) (node (lf 163831125229612) (lf 123709622509721) (lf 3187075) (lf 163831125229612)))) (node (node (node (lf 2483101701) (lf 8707709976289488437388) (lf 53332555767885) (lf 3211543)) (node (lf 11745239183) (lf 101716973658265) (lf 1859683) (lf 3244381)) (node (lf 118207768879239) (lf 1035945575865442438) (lf 138554371571884) (lf 123159664394326)) (node (lf 125906229469349) (lf 15101206673) (lf 8523833403) (lf 125906229469349))) (node (node (lf 1543577607) (lf 12819226791) (lf 139103322218701) (lf 3309861)) (node (lf 1543675923) (lf 68723570810925) (lf 8707908163813707907236) (lf 3342701)) (node (lf 119309428007061) (lf 1695949) (lf 139654017433774) (lf 119309428007061)) (node (lf 6912532487) (lf 50583239802948) (lf 141304224653501) (lf 6912532487))) (node (node (lf 13745036271623) (lf 97318524493969) (lf 12913288357932669026382) (lf 3195197)) (node (lf 10182836929063844724740) (lf 17114325179) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 12684845197) (lf 15906611405) (lf 679987) (lf 12684845197)) (node (lf 128104447402149) (lf 51682885648406) (lf 69826371108926) (lf 128104447402149))) (node (node (lf 92919001325701) (lf 29140413874196) (lf 17114587343) (lf 3211591)) (node (lf 14295408773) (lf 1026937276964839556) (lf 15638257833) (lf 126455917625396)) (node (lf 158336117121048) (lf 13893165199) (lf 1728691) (lf 158336117121048)) (node (lf 4094042157) (lf 14564368537) (lf 3260675) (lf 4094042157)))) (node (node (node (lf 4630683653) (lf 3288719375) (lf 12839366271999406669900) (lf 3277083)) (node (lf 13892968591) (lf 4228358203) (lf 1876069) (lf 3211615)) (node (lf 1253401) (lf 14027366537) (lf 7449927727) (lf 139652339056726)) (node (lf 125905692565637) (lf 5704933395) (lf 16980598971) (lf 125905692565637))) (node (node (lf 2617434119) (lf 16040583343) (lf 14832804045) (lf 3227943)) (node (lf 1812127763) (lf 12685107381) (lf 1892455) (lf 3342703)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 7449747505) (lf 7969822186296669536392)) (node (lf 127004935774343) (lf 121510330785941) (lf 9445872513900345000124) (lf 127004935774343))) (node (node (lf 22541666164741) (lf 3959857203) (lf 123710025162959) (lf 3211583)) (node (lf 99516071190675) (lf 55531042086981) (lf 7047274597) (lf 138548666662936)) (node (lf 120958896783508) (lf 5436465223) (lf 2007267) (lf 120958896783508)) (node (lf 6789194545579406164104) (lf 8191327264458147414166) (lf 9445881521099197104318) (lf 6789194545579406164104))) (node (node (lf 11342585993) (lf 9002857885867424759956) (lf 53332689952801) (lf 3342663)) (node (lf 1677910035) (lf 56630687883271) (lf 8389501029) (lf 1753174)) (node (lf 55528357437477) (lf 1712209) (lf 16980549813) (lf 55528357437477)) (node (lf 7315234853) (lf 6376104027) (lf 3178761) (lf 7315234853))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 8255168603) (lf 3244301)) (node (lf 13758505101) (lf 4228276247) (lf 53332488618016) (lf 3293515)) (node (lf 5838659603) (lf 15503843527) (lf 7315497005) (lf 2080894)) (node (lf 55528894275589) (lf 6510223377) (lf 17114783959) (lf 55528894275589))) (node (node (lf 13221568645) (lf 4228243471) (lf 15101305051) (lf 3244321)) (node (lf 2951695242168969052172) (lf 4501284810151336230938) (lf 486445941139456068) (lf 3162467)) (node (lf 17593863946260) (lf 1044953874094915720) (lf 13503584176538181550126) (lf 126459138850916)) (node (lf 3154452519) (lf 14698586323) (lf 68727731888189) (lf 3154452519))) (node (node (lf 11208302727) (lf 3288719401) (lf 69825498701915) (lf 3244331)) (node (lf 29138736029715) (lf 16980091061) (lf 495453140528414790) (lf 1179664)) (node (lf 155037179535378) (lf 7315628109) (lf 60480119504944) (lf 155037179535378)) (node (lf 22542605918217) (lf 9003002017000365523092) (lf 69827243663455) (lf 22542605918217))) (node (node (lf 84122371432583) (lf 12148170899) (lf 17114603743) (lf 3350935)) (node (lf 10268876933) (lf 15369609413) (lf 7047274537) (lf 123156577386536)) (node (lf 14966546575) (lf 5302181903) (lf 2023635) (lf 14966546575)) (node (lf 385069) (lf 123709622509781) (lf 17249059040) (lf 385069)))) (node (node (node (lf 9798992004) (lf 12684992653) (lf 53332555817045) (lf 3178773)) (node (lf 1216014783430647814) (lf 4161159190) (lf 1153045214564942032) (lf 3227987)) (node (lf 118207768879251) (lf 15503777927) (lf 139104127590605) (lf 126458065109076)) (node (lf 99517413531813) (lf 123709085573265) (lf 8389615707) (lf 99517413531813))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 123709890928845) (lf 3178789)) (node (lf 936845489248256140) (lf 9224227824150620029082) (lf 130307497435301) (lf 3342691)) (node (lf 101715094462601) (lf 745549) (lf 140203773255855) (lf 139653412798566)) (node (lf 56627600613383) (lf 14698569875) (lf 68727664771132) (lf 56627600613383))) (node (node (lf 13355901063) (lf 3288702993) (lf 69825364451415) (lf 3178801)) (node (lf 46730922074117) (lf 8523341883) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 1794203) (lf 14832738501) (lf 1007667) (lf 1794203)) (node (lf 468396903785332744) (lf 52232641470487) (lf 69827176546398) (lf 468396903785332744))) (node (node (lf 10268778631) (lf 33538661720085) (lf 140202699579599) (lf 3293509)) (node (lf 117108257235077) (lf 125908377247941) (lf 860201) (lf 116560312827956)) (node (lf 122058542596238) (lf 14027448519) (lf 2056371) (lf 122058542596238)) (node (lf 12483674284) (lf 14564384921) (lf 3195139) (lf 12483674284)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 68725987057749) (lf 3326231)) (node (lf 13892722831) (lf 12416614568) (lf 6913040483) (lf 3277149)) (node (lf 14429642899) (lf 14564253893) (lf 1957999) (lf 125358687682646)) (node (lf 125905424130181) (lf 1728595) (lf 13946306041455445753914) (lf 125905424130181))) (node (node (lf 2617319431) (lf 11745419407) (lf 15101305037) (lf 3326245)) (node (lf 1812111379) (lf 1423171021246464044) (lf 9003056068993060733092) (lf 3260783)) (node (lf 828746454143238280) (lf 14631420108) (lf 7449976937) (lf 828746454143238280)) (node (lf 10847144907794660253702) (lf 50583239802900) (lf 139104127525053) (lf 10847144907794660253702))) (node (node (lf 22541129293831) (lf 97318390276241) (lf 12913288357382577635406) (lf 3244349)) (node (lf 10182981044251920580612) (lf 17114325167) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 14832279693) (lf 15906480269) (lf 67076786634802) (lf 14832279693)) (node (lf 101716705222821) (lf 47834259308566) (lf 9445881521099734106334) (lf 101716705222821))) (node (node (lf 10268778629) (lf 32988905898004) (lf 1843297) (lf 3227975)) (node (lf 14295670933) (lf 1630279) (lf 15638241449) (lf 138550545711156)) (node (lf 158336117121040) (lf 16040845519) (lf 9224480056518695862450) (lf 158336117121040)) (node (lf 7315267629) (lf 15101272217) (lf 3293443) (lf 7315267629)))) (node (node (node (lf 4630814725) (lf 7449485359) (lf 12839492374438441861196) (lf 3293467)) (node (lf 927837190414786694) (lf 4094124083) (lf 59930162520133) (lf 3277151)) (node (lf 18143619768341) (lf 14564237449) (lf 8523735119) (lf 125359358771296)) (node (lf 125906229436549) (lf 6107619411) (lf 17114816731) (lf 125906229436549))) (node (node (lf 4764917767) (lf 16040452239) (lf 16980353237) (lf 3309863)) (node (lf 3422740499) (lf 139100906021045) (lf 61029808365639) (lf 3252619)) (node (lf 972878684850667656) (lf 7315529805) (lf 7315529777) (lf 972878684850667656)) (node (lf 127005338427527) (lf 9003002018649834406084) (lf 9445872513899808129212) (lf 127005338427527))) (node (node (lf 22541666230281) (lf 3557187603) (lf 140202833862871) (lf 3244351)) (node (lf 117108257235091) (lf 55531042021381) (lf 7047274597) (lf 139648178307096)) (node (lf 120958896783500) (lf 6376005711) (lf 2007251) (lf 120958896783500)) (node (lf 8560081976655523119240) (lf 9076798002144061571222) (lf 9445881518900173848766) (lf 8560081976655523119240))) (node (node (lf 11342651529) (lf 9002839869819446395028) (lf 53332555735073) (lf 3162443)) (node (lf 47830433718291) (lf 1468229559387799623) (lf 7315693645) (lf 1835104)) (node (lf 29139809902597) (lf 6510223439) (lf 16443547861) (lf 29139809902597)) (node (lf 4094009357) (lf 6241869907) (lf 3211529) (lf 4094009357))))) (node (node (node (node (lf 141838207991812) (lf 12684992677) (lf 4501428942933745877018) (lf 3211535)) (node (lf 11610988677) (lf 3422871575) (lf 9445746397716005191888) (lf 3342667)) (node (lf 5838659591) (lf 13893165191) (lf 68726792429645) (lf 117661971955796)) (node (lf 10773132750418941878276) (lf 12396644407632502292496) (lf 16577781975) (lf 10773132750418941878276))) (node (node (lf 11074117765) (lf 7449600047) (lf 139103053766869) (lf 3277089)) (node (lf 2951695242168969035784) (lf 12819341499) (lf 486445941139456036) (lf 3195235)) (node (lf 13745371906056) (lf 1044953874766020744) (lf 140203773452495) (lf 138553766936676)) (node (lf 56628003282983) (lf 14295916691) (lf 68726792364093) (lf 56628003282983))) (node (node (lf 13355786375) (lf 3288719377) (lf 53332690001999) (lf 3260715)) (node (lf 46730922074131) (lf 16980091053) (lf 495453140528414758) (lf 117657408552976)) (node (lf 155037179789339) (lf 14027432133) (lf 59380607877168) (lf 155037179789339)) (node (lf 57727112241189) (lf 9003002018649834291348) (lf 69827243663423) (lf 57727112241189))) (node (node (lf 92918464454791) (lf 12550824083) (lf 140202699612375) (lf 3178821)) (node (lf 12147957909) (lf 15369674949) (lf 860261) (lf 125355600674856)) (node (lf 122056126677134) (lf 7449862223) (lf 2023603) (lf 122056126677134)) (node (lf 483373) (lf 14564384981) (lf 17249042656) (lf 483373)))) (node (node (node (lf 1089541) (lf 15906349229) (lf 68725987057755) (lf 3227925)) (node (lf 9731956871) (lf 3355754518) (lf 1153045214564909264) (lf 3277139)) (node (lf 10268893319) (lf 127007486173319) (lf 139104127590573) (lf 138552693194836)) (node (lf 125905692598437) (lf 15101206733) (lf 8389615675) (lf 125905692598437))) (node (node (lf 1105927) (lf 11879702671) (lf 139103322218709) (lf 3195173)) (node (lf 936845489248256136) (lf 1548349) (lf 9003074085041039229124) (lf 3260781)) (node (lf 119309428007063) (lf 745551) (lf 139654017630414) (lf 139654889193596)) (node (lf 3154436103) (lf 1744981) (lf 563017030879117372) (lf 3154436103))) (node (node (lf 7305658333200028598407) (lf 3288670225) (lf 69825364418639) (lf 3211569)) (node (lf 46732801155093) (lf 8523341871) (lf 9076870068535266394278) (lf 98966247473176)) (node (lf 14698111123) (lf 15906480325) (lf 811091) (lf 14698111123)) (node (lf 468400752277372936) (lf 52232641372183) (lf 69827176546366) (lf 468400752277372936))) (node (node (lf 11342520455) (lf 32988906012708) (lf 14967038159) (lf 3342661)) (node (lf 117110136316053) (lf 117111747289221) (lf 15638257893) (lf 123157382692916)) (node (lf 53328528744465) (lf 14966989007) (lf 1859795) (lf 53328528744465)) (node (lf 1417261) (lf 15101272277) (lf 3227907) (lf 1417261)))) (node (node (node (lf 2483134469) (lf 3288719399) (lf 68725987057741) (lf 3195163)) (node (lf 11745222791) (lf 12416614552) (lf 194620404039779) (lf 3293533)) (node (lf 14429642887) (lf 14564335815) (lf 8523735143) (lf 126458199326806)) (node (lf 99517413499013) (lf 5839167571) (lf 17114833147) (lf 99517413499013))) (node (node (lf 4764803079) (lf 16040452263) (lf 16980386013) (lf 3162407)) (node (lf 3422724115) (lf 1423205656064114732) (lf 9003074083391570215076) (lf 3285391)) (node (lf 972861642219094152) (lf 1679437) (lf 7449976913) (lf 972861642219094152)) (node (lf 96218610196615) (lf 46734747664404) (lf 9445872513900345131228) (lf 96218610196615))) (node (node (lf 22541666164743) (lf 1466419) (lf 123710025195735) (lf 3309885)) (node (lf 10182981059645083369476) (lf 139650796044462) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 103364428988556) (lf 8707854109071898083468) (lf 2023669) (lf 103364428988556)) (node (lf 101716168319113) (lf 51682885550102) (lf 9445881521099734106302) (lf 101716168319113))) (node (node (lf 11342520453) (lf 6936804533563976614036) (lf 53332690051153) (lf 3260743)) (node (lf 117110136283269) (lf 56630687948871) (lf 128108541542568) (lf 139650057355316)) (node (lf 1351717) (lf 16040714383) (lf 16980549861) (lf 1351717)) (node (lf 4094009381) (lf 1008925627905638552) (lf 3326211) (lf 4094009381)))) (node (node (node (lf 9463472261) (lf 4228243495) (lf 12839492372788973043788) (lf 3326235)) (node (lf 1187857) (lf 8254890043) (lf 59930162520101) (lf 3293535)) (node (lf 13745439023113) (lf 1044953874766020804) (lf 8523735087) (lf 126458870415456)) (node (lf 1026915284316102788) (lf 5839151123) (lf 17114816699) (lf 1026915284316102788))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 16980353229) (lf 3326247)) (node (lf 3025491222364862709779) (lf 16980091067) (lf 61029808365607) (lf 3187075)) (node (lf 972878684850651272) (lf 6241755205) (lf 60480388137040) (lf 972878684850651272)) (node (lf 95668787273862) (lf 8117540287063797563540) (lf 9335178535360133824700) (lf 95668787273862))) (node (node (lf 9739988966106397196292) (lf 483379) (lf 15101321431) (lf 3277119)) (node (lf 12147925139) (lf 1459212463857246212) (lf 57731273498665) (lf 98967321215016)) (node (lf 990895282450497676) (lf 7449747535) (lf 2007219) (lf 990895282450497676)) (node (lf 8560118005452542083208) (lf 9076770979996205891734) (lf 9408965512754617893054) (lf 8560118005452542083208))) (node (node (lf 1207006484530044932) (lf 9002857884217955877012) (lf 53332622934096) (lf 3195211)) (node (lf 1677910023) (lf 1468220762757849094) (lf 7315693613) (lf 1867876)) (node (lf 55528894308389) (lf 53331750412305) (lf 16443547829) (lf 55528894308389)) (node (lf 7315365933) (lf 8255152219) (lf 3227913) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc617b844707a1 0x9de13b855f0501 0x65e07881970582 0xa06078819104ed) (w 0xf4a2afc58b0ba1 0x152c1d94733872e 0x152c2e847358b52 0x5b402683788e6f)) (q (w 0x8b6116823108c6 0x16f21a8c3510115 0x9c22dec5c10ab2 0xf622e0c259019e) (w 0x12e239cc58508da 0xa2a259c4b30ab6 0x6240f582cf034a 0x17ac2f8862d0c8a))) (q (q (w 0x12e600385e90bde 0xa3239dc1030249 0x154c1e9473d8a9a 0xf1c2ae83be8e7f) (w 0xf1e2b583c0877f 0xa323a0c5790b6e 0x165c2db474384b2 0xe5c1da47458af2)) (q (w 0x4442c283dc8e8f 0x1d2e2c585ac8e93 0x75e13f81d704f5 0x42c3a6c10f0019) (w 0xf6c2b283e08e9f 0x1d4617483c287b7 0x1d4e2b5855901ee 0x13123aac2930dc1)))) (q (q (q (w 0x3bc1e04757892a 0x1d6e1cb83d08eb3 0x1aba3aec6c10cfd 0x165c2dd46af8d6e) (w 0x165c16185ba8ebf 0x13842a247618bc2 0x1d96185804e8ec7 0x1d9e37084f50dfd)) (q (w 0x12ba3b4c3f30df1 0xc24269476b89ea 0x1dbe18483de8edb 0x9ca3b8c58b0b99) (w 0x152c2e6477384b2 0x1b423bbc3d10eeb 0xb8c1de47798eaa 0x1df61fa86fc8ef7))) (q (q (w 0xf823bfc58b0b9d 0xf862c284710616 0xf6a3acc5810eb1 0x17843af47818616) (w 0x185e36086168ebf 0x4d2309c6130211 0x884145478381ce 0xb8c1df4221844a)) (q (w 0x1e1e1aa85be8f0b 0x1e2620584f90b7d 0x1d8a3c5c7550dd5 0x1a84342478d8a2e) (w 0x1e3e0f583310c92 0x1dda3c8c26504f5 0x321b5c36506d6 0x17e432547778616))))) (q (q (q (q (w 0xe5c1db464b83d6 0x1e562a884a88f27 0x1e5e162857b0b75 0x1bb23a4c4710e91) (w 0xf02376c0e701d2 0xc9a3ccc43d0af2 0x18523cdc325068e 0x15742dd46158bf2)) (q (w 0x1e7e18583de8f3b 0xb8c21d80e1077d 0x1e8e0a480c08f43 0xb9c13f85730789) (w 0x16f23d2c5810326 0x117c1ed47a789f2 0x1eae2c885d08f53 0x7aa3d6c553076d))) (q (q (w 0x145c2e946498c92 0x13cc0dd81e08f5f 0x1ece21b87968f63 0x53e1d6814f0811) (w 0x1ed624a85170989 0x4da3dbc43b0f09 0x39409f47b980f2 0x1ef617384b48f77)) (q (w 0x17ba3dfc5970ba9 0x1c32287c18d7a 0x12d410585128f87 0xb0c0f647c5895e) (w 0x1f0434042bd857a 0x16aa161c331000e 0x96413747c189f2 0x1f2635e86808f8f)))) (q (q (q (w 0x10223e5c549094d 0x12ba3e6c14d0856 0x143425847cf8a1a 0x99c2cd85748fa3) (w 0x1f5612c828a8fa7 0xafe15f82c703d9 0xb5a3ebc17f0951 0xaae0b681670556)) (q (w 0x129216bc5f90bed 0x1e422fbc3b30a9e 0x5fc0e545f981be 0xed405a81428f23) (w 0x1f6e2c585a88fb3 0x7b23eec54f076d 0x40c1eb459f8b3e 0x1f8628185aa8fbf))) (q (q (w 0x1a3f1c3850905 0xed22f7c5f10bde 0x4a22f8c2730aa6 0xd042d447e580ba) (w 0x1fa606183b88fcf 0x1dca3f5c1b903d9 0x1f0c0f547ed819e 0x191632281ea8f87)) (q (w 0x16a23f7c5510515 0x12923f8c3b50a96 0x1a0419847f38a92 0xb0415d81ec8d03) (w 0xecc2a585ac8feb 0x1fe60a684088fef 0x9ea3fdc59d08d6 0x143c2584207840e)))))) (q (q (q (q (q (w 0x17ac2f480068ffb 0x17ae224875a8bd3 0x175a3ffc0ff0251 0x96414748018b2e) (w 0x201617884b49007 0x4aa403c4fb0b51 0x15342d648098196 0x20360a6815a9017)) (q (w 0x203e28182b30b55 0x1d76198875d0d35 0xaa4164445588aa 0x27611a809c8553) (w 0x122211ac07d027d 0xb641df42c988be 0x9cc2a884a69023 0x20562a784c49027))) (q (q (w 0x26c0b5481787aa 0x206e04980ae9033 0x58240ec5170b99 0x14a40f6481f8106) (w 0xea422b83d89043 0x209623285d89047 0x9da413c495098d 0x148c3c7482982ee)) (q (w 0x153c264482b8a42 0x20be1c78490905b 0x1d43dd48318866 0x20d627d85aa9067) (w 0x4e241bc4fb0955 0xefa41cc13d0042 0x39c13b483b8816 0x20b641683d4907b)))) (q (q (q (w 0x9da156c14b0559 0x6fa010c0210046 0x1c32011c2330096 0x11c26941bf8a2e) (w 0x20fe28b87708467 0x21062ad857104f1 0x9f2421c58309a5 0x1a422c55b0ae2)) (q (w 0x11741ed42d785ae 0x1b3612786cc908f 0xc9a424c08f015d 0x81c13e484b861a) (w 0x213628b8540840f 0x1322414c2af1051 0x16242df484f892a 0x2541bc485189f2))) (q (q (w 0x214e21783c086f3 0x215616e82db0585 0x19a242bc24f0d89 0x1f2617083310f92) (w 0x176242cc4fb0a02 0x216e2cf81ed05a6 0x176e2ed85610bb9 0x8260138209033d)) (q (w 0x272014c02906a1 0x15ec3b040498092 0xd4608b83e0813b 0x1f421f0c06f0f61) (w 0x15f43de45dd8aee 0x1ec62bb87fc8ec3 0xdaa3dec57d1009 0x8bc116436b889e))))) (q (q (q (q (w 0x17d62fa8006845b 0x1a2f6c5ed000d 0x19040f540078be6 0x190632181ea8be7) (w 0xcc20f5c64703d5 0x19fc19846438cfa 0x19f634183308c8f 0xcc233fc6850661)) (q (w 0x1a341d043318d0e 0xe8634783a08d07 0x125a342c6a9092d 0x1a9c24b46878d5a) (w 0x1a3e35584968d1b 0x165224bc6a5092d 0x1afc31b45958d86 0x19c635f86708c6f))) (q (q (w 0x190a2f9c6bf0be5 0x1afc24b46438d7e 0x18be360862e892f 0x17b2329c6c10ca5) (w 0x1b0432045ed8d82 0x191e36086468c83 0x17fa346c6c10d19 0x1af430745ff8d7a)) (q (w 0x18c635e86308c1f 0x19a231dc6bd0c75 0x1af433a46698d7a 0x1a0e35e86828ceb) (w 0x1ad2342c6bd0d09 0x1adc33546a58d6e 0x19de35b86768cd7 0x7aa003c6b7000d)))) (q (q (q (w 0x1adc33e41eb8d6e 0x182e350860a8cfb 0x18a230ec6a10c39 0x1a8433646298d42) (w 0x19e635086788cdb 0x1a7a34bc6a10d2d 0x1a842fa469f8d42 0x19fe350867e8beb)) (q (w 0x18d2331c6650cc5 0x199430f46358cca 0x18fe332863e8c3f 0x1842300c6650c01) (w 0x199432c46118cca 0x18ae332862a8cb3 0x12da332c17f1025 0x12aa350c5b109f2))) (q (q (w 0x1e5413746a782fe 0xba400646a982fe 0x10bc1e083bf074e 0x83c2dd46ab8af2) (w 0xd3c2b586ad8a22 0x1d042bc83c1077e 0x8040d046b5885e 0x6ec27983e103be)) (q (w 0x80612c82708343 0x12a40fa83410f1d 0x139c39343e1894e 0x1af6273870a8d6f) (w 0x742356c6ad0b6d 0x9ba35fc24f00ba 0x20d42a686c182fe 0x1d0612b828c8d87))))))) (q (q (q (q (q (q (w 0x5823cac66705bd 0x15242d447d18412 0xe6416147fd894e 0xe0424248058736) (w 0x217610585109027 0x15b40b085b9087e 0x217e13b827b0412 0x9c2430c44107c5)) (q (w 0x6b43e148638f5a 0x165c2ec41a7834e 0x219e07d85ee90cb 0x21a62a8825f07c1) (w 0x125428b81ab098d 0x1eae22287aa90d7 0x21b61be83810661 0x21b4437c591080d))) (q (q (w 0x1552438c47d08f6 0x151c2a2849f0b8e 0x17d405a80b910e2 0xa34166864b0c92) (w 0x6a40d2827f04ae 0x73c0bb817b0302 0x30c091811d03a2 0x73c1448126816b)) (q (w 0x100413080be8173 0x11fc19885f507fa 0x192402d80570242 0xb3405c85cb0c96) (w 0x2ee05d81448803 0x21b4438c5910b99 0x21d623d853b10e7 0x9fc288856d0b7d)))) (q (q (q (w 0x5841048083010a 0x14fa43cc57b10ef 0x172c33f887b89fa 0x21d423f844b088a) (w 0x21d6166864b0c92 0x70c2e8844b07c1 0xa442a6855104be 0x102c43a87ab051a)) (q (w 0x704061811d10f2 0x174a1f0c24b048a 0xa4243ec47b0a76 0x21c20e4c1270392) (w 0x6ac4134871888a 0x12143c4854690ff 0xab613182ac8f13 0x604440c25f0f85))) (q (q (w 0xed2441c1cd0516 0x11f41be8381100a 0x13f428e8400910b 0x22142a3854509fe) (w 0x2d405c805b00ae 0x1f6420340b5859e 0x186c43683990b22 0x2212200c1eb0c96)) (q (w 0x1f6602d80570246 0x171c443c68f0aa9 0x31c2a088050bea 0x7ec0d581a90506) (w 0x7440e780b90032 0xdf41c084010fb2 0xb34167847d08f6 0x7b40de804e9113))))) (q (q (q (q (w 0x14404781170622 0x192c05c800d03de 0x166c06180f101be 0x10342df88790662) (w 0x1c9423f840b0826 0x13e428b851d0b96 0x1b2444485470a8a 0x5bc2bd81c1016a)) (q (w 0x1f0a05ac2cd059e 0x5ec0c081a9018e 0x22260e881cf0172 0x166423483a90f99) (w 0xeac08a80c08f9b 0x37c0a482650183 0x2236040800d1117 0x21b415082a3080d))) (q (q (w 0x69440282d71112 0x73c06680c70352 0xdf41c087d90172 0xa3205cc47d08f6) (w 0x1cdc2a683b5023a 0x222623e847b0ba2 0x30c08e874104fd 0x60427e82c28e83)) (q (w 0x19fc358850a911f 0x104c1a083b88d63 0x49c07d888f0d62 0x5dc0fd81a90e82) (w 0x15ec2d081d1039e 0x174423c83b4911f 0x48c146854d0aa6 0x151428e888f0242)))) (q (q (q (w 0x22263d588890a8e 0x33406380ff05ad 0x492447c12b0252 0xb5a448c0fb018e) (w 0x223c449c05b00ae 0x112c19848919122 0x21b424284830826 0x225e3d588959122)) (q (w 0xb5c12f80fb0519 0x5ec0d481a50c96 0x22660e881cf0302 0x3ec44dc2610519) (w 0x22744498898913b 0x222644488969127 0xa9244bc49d0aa9 0x154c2a582b9028a))) (q (q (w 0x195c324861b065e 0x17d40038525076e 0x6ac0d481a50e82 0x73c0bb81810946) (w 0x15ec2d0826903a2 0x224e44986bb113a 0x120244cc40d0765 0x1e9a44fc40d088a)) (q (w 0x1e9e24285470816 0x1d04442801d0771 0x7440e781770352 0x1552442c47d0fb2) (w 0x7440e782870942 0xd4c28848a18252 0x177c28a854486a7 0xa3205cc2cb0172)))))) (q (q (q (q (q (w 0x102c1da88a38aa6 0x224c2df81230242 0x151c2a284f909fe 0x170c2bd80b9110a) (w 0x1bfc2c284710b2e 0x225c2a040b98df6 0x177c13d851504ae 0x110420280c305c2)) (q (w 0x103424083b50766 0x2244402866f10da 0xb2c2b3838106fa 0x15c08f8257051a) (w 0x33417088a104f6 0xed41d984050186 0x21b420683990902 0x46c14c88910cde))) (q (q (w 0x1e241c084ed0382 0x1be42bd85970172 0x2d444440b989da 0x217a05ac6fb0e0a) (w 0x10341cc83b50186 0x46c14c889110da 0x11d42f2857b0382 0x2e42f280b50f4e)) (q (w 0x2d637c84ed08ea 0xa205cc4131025 0x5841e288790422 0x15ec21e80f50b7e) (w 0x1e9e1d181c10ada 0x3d40b0820904fd 0x7043d3857b087a 0x10f407a88788f4f)))) (q (q (q (w 0xf02363c7a70d8e 0x10f407a87a787ce 0x107a409c3a30af6 0xfec42fc6430d22) (w 0x2d640980b4910b 0x1322409c43d0b7d 0x224e24a88898356 0xf0205ac0b50df5)) (q (w 0xc0c39c48a181ea 0x10e621c877a8e73 0x2d2452c37d0909 0x21d443e40b5858a) (w 0x21442e648a788fa 0x11e4198851d0a7e 0x192c2058413081a 0x214645382cd10ea))) (q (q (w 0x3443ac0810161 0xc2c18b83190d96 0x153414548a98612 0xa340e188689157) (w 0x112c1f180f90522 0x104c3c748698882 0x174423f851d0b26 0xf72456c7ab0ba6)) (q (w 0x222c0e488a901f2 0x21a418486cb07c2 0x21ac122824f0482 0x2152434c4410f56) (w 0xf840e483b901fe 0x112c43485870d96 0x22743d588ad08f2 0x9142bd88a710a2))))) (q (q (q (q (w 0xf86435824f0496 0xa4442ac1a905ad 0xb6c16e811d0662 0x11e422583b3076a) (w 0xe5444e87ab115a 0x15ec1f088a710a2 0xf86276824b048a 0x21f423d82cd0801)) (q (w 0x147429f440188fa 0x104c20683310a16 0x6a414748518d66 0x4742a985ef10d3) (w 0xee41d980cd018e 0x172c33f853f0682 0x214423f84450896 0xb3432586490c8a))) (q (q (w 0xc6444680b090a3 0x220218bc30b062e 0xa4414680cd0352 0xf8a0e4c89d0392) (w 0x1c942c383dd062e 0x154c1ca828b0356 0x72407c811d076a 0x2144456844108f2)) (q (w 0x16841f086c90802 0x93c12582450482 0x594056431789da 0xcd421f808502ba) (w 0x904238846f0d9a 0x1c4058415d8f9a 0x1b3400681658102 0x8443a43198482)))) (q (q (q (w 0x45c3628299001a 0x704445815d07c6 0x161c18480218482 0x101c436415d8e02) (w 0x6a42a4814105ae 0x8240e684a702ae 0x30c063827f02ee 0xe541d983b505ba)) (q (w 0x15ec08d815d0ae6 0x11ec29e847d06f6 0x21fc0e0824f0fb2 0x1c020a0c4ed0a76) (w 0x57617a83091126 0xe2c1f0c3910669 0x1b1229dc6cd0803 0x11c42ef837107c2))) (q (q (w 0x1f34010853b0b2e 0xc6403488488043 0xc6612086cd0a76 0x16fc1f0c40b0769) (w 0x14fc13d84f90186 0x14542b983950532 0x161423885df0042 0x222c0ae83190b2e)) (q (w 0x93c2bd81c10f9a 0x1a404787648043 0xa640f68197001a 0xc6416a82d30d8a) (w 0x5760e087cd1116 0x57218cc4f90a7d 0x3fc09088830346 0xb2c44e81c901f2)))))))) (q (q (q (q (q (q (q (w 0x914276811b0042 0x1bfc0a0824f0496 0xe2c0584021862e 0x5060408071066a) (w 0x3c40a0843f10f1 0x2d401086fa8283 0x2252010c2c50df2 0xd9c29f415d913e)) (q (w 0x16fc19884f90393 0x120c2058413081a 0x8240584317890a 0x30c006827700d2) (w 0xe641da888b0282 0xdec43683f9081a 0xa642cb8891062e 0x46c0ae87050d8a))) (q (q (w 0x93c120857b0382 0x8437c80b509da 0x219a010c2c50df6 0xf9c1ee414181fe) (w 0x145c29f415d8746 0x93c0e086c6862f 0x861628021016a 0x1f6a05ac1170f01)) (q (w 0x13ec252453b882a 0x1c2c2c588348d8f 0x13ec29d46c98e1e 0x1b3632882b48a77) (w 0x16a414f87658be6 0x13ec20a87818b62 0x13ec20a87fc8fb3 0x1bfc3ec86f89093)))) (q (q (q (w 0x9a4122824b0e06 0x190c36647d98042 0xdf41c0858d053e 0x5ec2a385b10b52) (w 0x1b3620a884909f6 0x197e16881eb0cbd 0x1b3437f48518536 0x1f6437c82690e06)) (q (w 0x1e7a010c4ed0042 0x97c2aa46cd822e 0xcd423783da8f3f 0xba400681170616) (w 0xf041e184290876 0x3d444583a307ce 0x163c2d647d98b02 0x21d62c285de90cf))) (q (q (w 0x8637d87d90041 0x1f6610c821d0b9d 0x21e610c821d0ba5 0x1f6243ec29904ed) (w 0x220e10c82171156 0xf62446c01b0955 0x19ba448c5870612 0x224e00d82df05ae)) (q (w 0x35e2f4860d01ad 0xa4244ac2370579 0x155244fc219042e 0x86414548a7853a) (w 0x22ae0f985b09153 0x22b628382db0bed 0x1322457c4710e09 0x33409548b1807a))))) (q (q (q (q (w 0x125425348b380b6 0xee416d8804916b 0xd9c26248b7876a 0xec45848b986c2) (w 0x22ee19c82de9163 0xb4245ec2cb0515 0x125425248bf8546 0x22360c0888c9183)) (q (w 0x230e19f83450955 0x17bc34a80c7083d 0x21f220fc6810cfa 0xa240e648c5858a) (w 0x9fc2b685ba918f 0x232e2c985d09193 0xa92466c3b11125 0xd1425242b98572))) (q (q (w 0x23262bd88c8919f 0x22c2468c3090999 0x127c2aa48d3892a 0x1fce3f985aa91ab) (w 0x7323ffc0570ffd 0x7d445548d78032 0x23662f385d89157 0x236e0c0805b03a1)) (q (w 0x23761d183e70edd 0x21f246fc1c5051d 0x11041ed47d18fa2 0xa3243ec0f905ea) (w 0x164c2e748e18536 0xce419e873491c7 0x239e2c685ac91cb 0x1322474c3990765)))) (q (q (q (w 0x125426f887f06c6 0x7d425348eb8356 0xf9c1d1889091db 0x3e417a83da9123) (w 0x23c6184832691df 0x23ce22584450cfd 0x23d622584450d01 0x174a44cc3991131)) (q (w 0x11bc19a48f78a2a 0x13ec2a348f988d2 0x104c1c1848491f7 0x3e417a83e28707) (w 0xf8c2b784d291fb 0x105427d85f691ff 0x240618183348bef 0x16a2481c0e30019))) (q (q (w 0xc241ed49058b1a 0xc0c23783d8920f 0x1e6c17983249213 0xc9c012831e9217) (w 0x243e07183c2921b 0x14c2488c2af0b61 0xeac006423b8476 0x245604281609227)) (q (w 0x9fa054c08f0151 0x22e4241491784ca 0x246601f82fe9173 0x246e28382db0e69) (w 0x50448ec1b3051d 0x247e32486450bea 0x22e41af835b0989 0x23c040800c9173)))))) (q (q (q (q (q (w 0x9f2490c0af0162 0x6cc264492382ee 0x119c1ec42f985f2 0x249e0fd8186924b) (w 0x24a616e80cd0771 0x15242ef8515098d 0x67a495c5ad0b12 0xe24247492d85ce)) (q (w 0x554055448f88c6 0x1d4075813e82ab 0x24c621783be925f 0x1b9a022c0450465) (w 0x1b4006423389ce 0x24ce1c284848dcf 0x24d609c8043027d 0xb82496c2e91259))) (q (q (w 0x213249bc5e90cce 0x160413d484d89c2 0x21861ca88609273 0xefa49dc4990961) (w 0x33c1da492d925a 0x24fe28e85cc927b 0xef24a0c3a30779 0x24b24a1c3ef05ce)) (q (w 0x136c253492d87de 0x100c1da4945892a 0x40c1ea494787f6 0x176c11e816c9293) (w 0x1d661f887589297 0x253607982e9077d 0x160c29383050999 0xa4c0c98276929f)))) (q (q (q (w 0x254e14f879e92a3 0xf7a4aac58711a1 0xb9c1e143df8b0e 0x161c3b743c38afa) (w 0x255e25683c48edf 0x1eca409c5791025 0x12643b049598b2e 0x257617384b292b7)) (q (w 0x4da429c57910a5 0x257e0728161003e 0x1361ec804d07b9 0xf8a4b0c34f0a21) (w 0x8ec2ec4963822e 0x15e421c423b8baa 0x25961d183e70873 0xa423f1c16f0fc5))) (q (q (w 0x15ac3ce49678346 0x25a61fa848a8f3b 0xc3424c81bb1085 0x117c1f480b49087) (w 0x25b61c7848892d7 0x5a24b7c5170efd 0x64c13e497181f2 0x17409549738afe)) (q (w 0x25de17383be92eb 0xe9c1e0497981de 0x25f6108851292f7 0x12d24bfc3a70785) (w 0x118c24449818932 0xdbc1b885da9307 0xef42b585b6930b 0x261e2bc83470696))))) (q (q (q (q (w 0x12ca4c4c3ab0edd 0xfcc4bc498b82ee 0x263620a83b292f3 0x2502266c30d0999) (w 0xea41ee494185ce 0x25fe06e897e931f 0x1d124c8c06d0279 0xa3a3a2c42f0bc2)) (q (w 0xb4c15649938e7e 0xf741888912855b 0x32489c58707b6 0x9e24cac0d901ca) (w 0xf524cbc19304c6 0x161c46e4999872e 0xb34167878e91bb 0xde61c583789337))) (q (q (w 0x267606480d105ad 0x20924cfc4150fed 0x20962b585650bc2 0x26861c4838f0669) (w 0x1cfe081873f0519 0x83c153c2a703d9 0x76a4d1c5bb0b6e 0x250200fc027003e)) (q (w 0xea449240278afa 0xacc2d649258b0a 0x26961d882009283 0x18c408388690311) (w 0x269e32486450bea 0x14c24d4c1fb0b61 0x9ba11ec23d06ee 0xf52298c2b31352)))) (q (q (q (w 0x26a6083828f007e 0xf4a4d5c35b0601 0x26be2ef89ad8882 0xf0a3bac77507a5) (w 0x23424d8c3a307ce 0x15ac1f148d18932 0x11242e649b38bbe 0x10543a349b58b16)) (q (w 0x26e603e8134936f 0x26ee2be82e70789 0x14424dec34b095d 0x27061aa89bf8422) (w 0x16ec2de81610aee 0x8d61fa82349387 0x16ea4e2c1710905 0x15ac1e249c7887a))) (q (q (w 0x204606188109393 0x122a4e3c597138d 0x94c40d49cb88ca 0x273603e81369037) (w 0x15524e7c36f0921 0xbd419249d18b22 0x213e26e884e93a7 0x1e9a4c4c10d1311)) (q (w 0x1e9e21e83a30af2 0x9a4bec35512f9 0xfcc4bf402787ce 0x26261f6898892ff) (w 0x234a4eac4dd104d 0x15f44a148d389ba 0x261e1a489869287 0x1aaa4cbc57f132d))))))) (q (q (q (q (q (q (w 0x138c43546ab87de 0x1ed626d87b490d7 0x68248dc4191235 0x139c36341a18012) (w 0x23662c188d88d8f 0x1346268856309a9 0x68226ac4df10fd 0x106445641a180de)) (q (w 0x22b620c88e490ff 0xae192802b1215 0xcc2472c17f0ee5 0x1f5a485c40d0826) (w 0x15ac4ab47d7892a 0x10f42dd85bd1192 0xf124abc0f5058a 0x16f42b5820b12c2))) (q (q (w 0x3d416287971192 0x1f5a4ebc579087a 0x27040b047d789ba 0x22c43e149d98b7a) (w 0x9bc10c829b0166 0x1f5414781cb04e6 0x9ba3e1c1ab04b2 0x9643e181cb03e6)) (q (w 0x4413947c38356 0x137c0e682590f86 0x5fc3e1c4950356 0x2776343855493b7) (w 0x1efa4efc18504e5 0x6ac14747bf8bc2 0xe7c07e83d493c3 0xa6c14e828a93c7)))) (q (q (q (w 0x8643f784c693cb 0x135437247ef843a 0x40c09349e78e3e 0x27ae07e83d293d3) (w 0x27b6323869b08a5 0x240a4f7c4fd0949 0x10441d940f781ee 0x98414749038662)) (q (w 0xeca4f9c10513e3 0x14923f3c4190fce 0x183406949f58446 0xa4c4dc49f78bd2) (w 0x62e0f8818a93f3 0x36e08680db0271 0x13424fdc1031325 0x14a42ef49fd8a52))) (q (q (w 0x13ec3e5883493ff 0x160c41084d68f97 0x20d64e7848a9043 0x40c082810713ed) (w 0xff4201847e939f 0x85c11185449403 0x24fe2a5893e9407 0x14fc2a281f50d61)) (q (w 0xe8620183a0940b 0xa9a201c2d51031 0x5640ad8239041a 0x4220b3c16902ce) (w 0x426146828b0076 0x2c22f81151225 0x161c18488228017 0x164422685cc841b))))) (q (q (q (q (w 0xa9e39e85ce8473 0x122239ec67b0601 0x113c3c743e187c2 0x15bc1e24819889a) (w 0xcec24048238ab6 0x18f40da4a078906 0x256c38b4a098bea 0x13bc468495b8e2a)) (q (w 0x282e2f485fa91a3 0x17d43194a0d80c2 0x113c2e94a0f8312 0xa3c2a884c69423) (w 0x1f5250ac1ab1427 0x9ca50bc1b1059e 0x83c0b04a1982fe 0x1fac2684a1b8422))) (q (q (w 0x190c348841a943b 0x9c400c8a0e943f 0x88c3ea4a2184de 0x10444cd878f0efe) (w 0x288e15982b10832 0x14742e6835d0a7d 0x289e05989f6944b 0x28a622384430d01)) (q (w 0x3b4515c3f3077d 0x40c1464a2d85d2 0x10541da4a2f84b2 0x1a0433a83009463) (w 0x28d60d5828a9467 0x28d251bc1ab039d 0x5bc4994a3584b2 0x28e606781269267)))) (q (q (q (w 0x27ea51dc5030f1d 0x1740e74a3d8356 0x29062e58290947f 0x802521c2b10401) (w 0x160c2eb4a458186 0x291e17a84d08baf 0x2522524c2d70e79 0x40c525c28f0aa6)) (q (w 0x293e1cf8554949b 0xf4a528c5c90aa9 0x20141d94a53820a 0x40c451894894ab) (w 0x1e0e03e87829147 0xa4252bc40b0765 0x1e0a52cc84f079e 0x640c347838526))) (q (q (w 0x7dc0ff84a694b7 0x184e2f6861294bb 0x20b202fca0b00bd 0x1912416c2fb020e) (w 0x10442d44a0b8c62 0x296451e4a5f8b1a 0x4441ed4a3d8356 0x298e28d878e94c3)) (q (w 0x299627d817f1289 0x20aa533c58b0b55 0x112423f482b881e 0x218e067886294d3) (w 0x29ae27f84fd0f1d 0x20e608888391225 0x1f7a536c1410c89 0x249c25247df8892)))))) (q (q (q (q (q (w 0x31416149278952 0x112c29085cc94df 0x117c1f284888a43 0x130c0e643e58862) (w 0x29ce063812694e3 0x29d60c082dd0951 0x6b60d682fb109d 0x492427c44f0661)) (q (w 0xfa41644a778282 0xd6c49f83d08593 0x23462c388d094f3 0x132a53dc4190b51) (w 0x1741c34a7d8356 0x19140d485ee94ff 0x2a0e16688e29503 0x16a2542c1030e65))) (q (q (w 0x21b2543c58d07f6 0x2a262408483081e 0x2a2e07e810105ad 0x2a362c782b10b55) (w 0x1f82547c1f30f1d 0x1a5420e47e1855e 0xfbc244467d8cfa 0xdc01a8a4a9523)) (q (w 0xa840a34a4b8206 0x227413080bf028f 0xa86198861f05ae 0x151a549c6410c71) (w 0xcec29f4a958676 0x14fa54bc5010b52 0x2a4c0da4a9989f6 0x1f9e1cb87e69527)))) (q (q (q (w 0x1e0a54dc2930469 0x131a54ec73301f2 0x2a7e28b881d0a92 0x2a862f98651056d) (w 0x131a551c1b31059 0x9ba552c21f044e 0x2732553c7d50386 0x7fc2a34aa987da)) (q (w 0x2ab606885ee9557 0x2abe02b8101024d 0xdc558c03f039d 0xd742a24ab38602) (w 0xf45134ab586ce 0xe5c39983d1156f 0x440c081d09573 0x2af634e84529577))) (q (q (w 0xeca55fc01d03a1 0xbec1ea4ac1926e 0x151a561ca8b05ae 0x23a2456c8ad0a02) (w 0x19bc19882e107f6 0xb6c46783b291d3 0x19bc1708902919f 0x2b161ff85549207)) (q (w 0xf44563c3630ee1 0xcbc20e4ac9889e 0x2b364d583d09597 0xb5c1ea80571561) (w 0x10444734ab19516 0x2b3e28485aa91cf 0xb0a568c2db0765 0x28cc569c1ab13e6))))) (q (q (q (q (w 0x251c19f82dd1496 0xd841da83b713d2 0x40c39983971292 0x3341b08a4895ab) (w 0xc642df4ad7818e 0x2b662bd87050b2e 0x2b6e21284350669 0x242a56ec3610c85)) (q (w 0x11e422381251516 0x49a545c397076a 0xfc0e64adf80ae 0x40402b83d515c3) (w 0x2b9632d82d095c7 0x17b411385cb04be 0x6b451e84d5051e 0x33408187330356))) (q (q (w 0x2b9251ecad5018e 0x86446786411032 0x154412f81cf02f6 0x26a402b8ae30522) (w 0x2b5451e8ad70352 0x40c39983971292 0xb7452582a0947b 0xedc4f48947067e)) (q (w 0xe5c4a48361076a 0x2b3a150c1030e66 0x2b3e226899b14ba 0x107251eca3d0dc1) (w 0x1a44904ad78d22 0x3f449b4ae5801a 0x2ba605d82a495cf 0x49c1b0805b0f91)))) (q (q (q (w 0x251c19f810307aa 0x28f41cb83b5076e 0x62c5714aeb950a 0x2ac631a8ab105ae) (w 0xcd41c9822d15c9 0x534045800d03da 0x6740cc826304ca 0x231413d815b02c2)) (q (w 0x1bf4381857f058a 0xcdc20c822d8dfe 0x46c14c840b0186 0xd841988a3d15d6) (w 0x31c0818ab107aa 0x9a451e8aeb019a 0x242c54283fb072e 0x2bac06680c71562))) (q (q (w 0xf541b08269147a 0x231654283970206 0x114c572c32d11d1 0x1c0c21b822c95db) (w 0xcc419b83410fb6 0xa6457686fd089a 0xf541b080c30236 0x40c55886a3150a)) (q (w 0x28f457580cd018e 0xe5c46283b304d2 0x2bb60918484845b 0x6ac51b818b0399) (w 0x2bbe2fa8a490c66 0x26a457182571245 0xce4576829915de 0x30c37f857f0662))))))))) (q (q (q (q (q (q (q (q (w 0x40c55883d506c2 0x28f457580cd018e 0xe5c46283b304d2 0x46c1168a850886) (w 0x7340c581ce845b 0x248e11382d0918b 0x24da558c33f126d 0x543e44ae3802a)) (q (w 0x2bae1ea812706c2 0x2a2c23c80150255 0x2a2e1cb83b7076a 0x2a144a3810315d5) (w 0xed41db833f147a 0x251c5754a3d872e 0xed41db833f0e66 0x1b82576c103072e))) (q (q (w 0x169c13a422d845a 0x2bc60f98aa095df 0x251c5578ae715d5 0xe5c1da83b7067e) (w 0xcc2557ca8515aa 0x1134227858b0fce 0x8b406786ea95ab 0xcbc5724aaf955e)) (q (w 0x33402d89e895cb 0x33c51e4aaf955e 0x8b61168aaf0dbe 0x1b410489170019) (w 0xb144af813702c2 0x1c0c3be80e70af6 0x104436886eb0413 0x102c39980f9045a)))) (q (q (q (w 0x23b40e549178936 0xa24167864902f6 0x173450885490b26 0x17d416b833106c6) (w 0xe5c1e8803d020a 0x5ec0e548ed85ba 0x1ccc19f88ec92bf 0xe5c1db83b5122e)) (q (w 0x1b6c2f0895891db 0x245e36786d50dba 0x82620580f90411 0xcd24acc9170936) (w 0xfd42f088351062 0x256437786f50dee 0x8b41fc8411122e 0x20021fcc40b0e66))) (q (q (w 0x1bde2c1852905aa 0x1df438285e11395 0x4142f48ad69003 0xfe416e803d067e) (w 0x1ccc47683b5076e 0x2a62418c39707a2 0x177a4acc35b06c6 0x2b4a4e5c16d047a)) (q (w 0x28ca51ec03d05ee 0xfe44188a3d12b2 0xf41da833f11da 0xedc16e873307a2) (w 0x145c4f343f9872e 0xc0425e85549063 0x107419783ff0472 0x199c33486710d26))))) (q (q (q (q (w 0xcfc49b82e1017a 0x24da05ec3d1007a 0xe5c05e44bd820a 0x29c451940bd8e66) (w 0xd8c3e48015003a 0x1342476c4110ee2 0x6ac38084ef11ee 0xf4417a86ff0512)) (q (w 0x23de0e681a3072e 0x1ccc05e8015003a 0xf4401e833f11da 0x1c0a05ec733072e) (w 0x102c37e88019002 0x740e640bd817a 0x23b657181ab126e 0xd6c1b188570a89))) (q (q (w 0x39c3be8a330f72 0x104408288ed0dd6 0xedc19f80f9017a 0xe5c1e8803d076a) (w 0x8b41fc86d10e66 0x18cc33682e0817b 0x19240bd81cc87f3 0x284416782cd0512)) (q (w 0xb5c2fa890b06c6 0xe5c1e8803d020a 0x257c322466d8e66 0x28416782cd0512) (w 0xd6c1b184831422 0x17c16b85ef1216 0xf4401e866d020a 0x19b616e8733072e)))) (q (q (q (w 0x1ee638182c515b1 0xb5c485835b06c6 0xf4401e840b020a 0xb7420a8733072e) (w 0x19b611686eb0cda 0xd8c0e682891421 0x2b8c49b8a33003a 0x257e01e810511da)) (q (w 0x257a4f3c015157d 0xe5c1e8840d067e 0xd8c18c495f8e66 0x165c51985bf06b6) (w 0x1c142bf810511da 0x1bac37f8703058a 0x102c336895f007a 0x1ccc1cb83d1067e))) (q (q (w 0x189a336c415081a 0x14fc0b8850b0d5e 0xedc33680bc8c4f 0x1cca05ec397076a) (w 0x126c11686d10412 0x6447b42098b42 0xf451387330022 0x824399839707a2)) (q (w 0x235a104c22d017a 0x640e8466d8022 0x6446346af8022 0x1c0c2af8ab90022) (w 0x1ccc05e822d0412 0x23c032804e8413 0x68c006824f0d8a 0x1abc0b381cd0292)))))) (q (q (q (q (q (w 0x2ae400780110032 0x1bf4368870508ca 0xbd407c840b0186 0x824399839707a2) (w 0x19613480bd045a 0x2ada104c2430c89 0x1ccc1d983d10036 0x2f41168243872e)) (q (w 0x1960328269118f 0x1baa46bc22d0da1 0x164419848ed80ca 0x23de2e985d106c6) (w 0x4143b9817f126d 0xcfc39983d1007a 0x257e1cb83b5076e 0x257c508c17d0ee5))) (q (q (w 0x28f629e81d092bf 0xa54061877d0271 0x257c39980f900ca 0x17a032c8d711da) (w 0x7f40e880a5814a 0x5e413788ed83e6 0xb3c1668645011a 0xcac19c8a49146a)) (q (w 0x18244ce866f05c2 0x96406480d10bde 0x29c616688ca8c13 0x5fc12c81790971) (w 0x2ade1fa813c9533 0x157c15982cf0c89 0x164c125864a957f 0xa2420985d111ee)))) (q (q (q (w 0x1abc0e683b310f2 0x2ae4008801b0032 0xf44399822d017a 0x174243cc065072e) (w 0x72a56bc5930536 0x2b6614482b703e6 0x174c571c3631491 0x9bc55f8ad9146a)) (q (w 0x17bc32a8a711532 0x964082895f01a2 0xe5c1e8803d10f2 0x19ac17048798e66) (w 0x19ae19f841d0d2a 0x1f2433382f7092d 0x19ac2d2855505c2 0x9143224497867e))) (q (q (w 0xd1428546958496 0x106420886808a17 0x8261248208957f 0x732124c4370df9) (w 0x1914104821700be 0xcac5654ad98bde 0x29605281ce9597 0x69e0d38ad90395)) (q (w 0x2ac61da8ab1076d 0x2b061958acb1581 0xffe1ff829f0b29 0x10dc37e88010da1) (w 0x72a400c6fd0e06 0x3445084ae7834a 0xb5c34c8ac09423 0x2bae112808c9583))))) (q (q (q (q (w 0x2bce0f989e515b1 0xa7c2aa849d0a7d 0x191257ac8ed056e 0x8a43224af78432) (w 0xa1612f8285050e 0x2be614582a30aa9 0x257a57dc54d0b51 0x28c4e2495f8762)) (q (w 0x9bc3ea807f038a 0x16541ff82a303ce 0xd9434782590aaa 0x18142fa873106b6) (w 0xf405985ef0c4a 0xa8c553436587a2 0x9642aa859507fe 0x242c39883650d1e))) (q (q (w 0x2cc068899d0bea 0x1034209895f076e 0x1ccc1cb83d1007a 0x24dc19c847e8547) (w 0xed41d980b301a2 0xe5c1e8803d0546 0x8b443c80650e66 0xd6c19c89028547)) (q (w 0xecc23f80d1133a 0xf41518415076a 0x1941cb873307a2 0xd8c31384828547) (w 0x92c1278a3306b6 0x7440e683d10356 0x2ae400080110032 0x104c206822d072e)))) (q (q (q (w 0x19420a82a3017a 0xd9415188c686cb 0x1e444d58a028547 0x69c3248ad90cf6) (w 0x97412d82d70bea 0x9cc13a82dd03fe 0x69e0bf83b70cca 0x151412dc24f02e1)) (q (w 0x242c1ad83630906 0x3242f78625133a 0x1ccc01e81a701a2 0x25121b2c39707a2) (w 0xe144d5805f147a 0x3440bf836508fe 0x69c4ce867b0192 0xf411680650546))) (q (q (w 0x69e399839707a2 0x194c32080bb0571 0xa240b886230c2e 0x1524127853d0906) (w 0x73410b81f50aa2 0x6455d8a75111a 0x8b42068ab90022 0x69c05e82a300ca)) (q (w 0xb7455c42178e66 0xa8c11682170766 0x85e1cb81a7017a 0x8b410b84150485) (w 0x1960d380bd00ca 0x73205ec03715c1 0x2f41ea803b0066 0x69e1a08546817b))))))) (q (q (q (q (q (q (w 0xfec33e83451529 0x69c1984217956a 0x10dc24541a790da 0x1c142f086fc8547) (w 0x2fe08280be86cb 0xcfc33584470f91 0x28441da83b7128e 0x2b042294595872e)) (q (w 0x267457286178d46 0xa92311c3970192 0x9b425c82cd0b26 0x132a25cc25902f2) (w 0x189e0d58a350b96 0xadc0f2808d11d9 0x189c3438555053e 0xce425c826f011b))) (q (q (w 0x113422781450662 0x9640b986230c12 0x1944310899d072e 0x181c003861b0bd2) (w 0x185a0f2c0c90bda 0xa7e064899d072e 0xa340d585c913b9 0xf3c0464609851e)) (q (w 0x51425c826f0c12 0x2b2c19d829f02e6 0x7941d983fb083a 0x1944310899d0d32) (w 0x181c003861b0bd2 0x1942ca80c90bda 0xe5c12c89a91422 0x96c2a3408d845a)))) (q (q (q (w 0xecc19c83410172 0x2342238a291216 0x26742f485ef0c42 0x19411685950192) (w 0xe5c12c89a91422 0x16ec21b871e811b 0x165c2ec85570b06 0xe1c127854083cb)) (q (w 0x5fc3e189f50a7e 0x2bcc3c8425b85b6 0x127412d429f82fe 0x1a2c19884050aaa) (w 0x96414f82db0d76 0xd9c57a425b872e 0x5cc12d835d06d2 0x26740bf839704b2))) (q (q (w 0x3242f486510c42 0x230c1fd841c84b7 0x96c226884e853f 0xe5c14f83b305b6) (w 0x96e4ce869902fe 0x111c514890b15a1 0x3244ce85ef04b6 0x2340bf877304de)) (q (w 0xe5c12c8a111352 0x16c2046c065045a 0x12f41ea425b84da 0x9c420a8419092e) (w 0x28441da83b7128e 0xa7e1cb82591352 0x6943ea82190149 0x9640bc807f134e))))) (q (q (q (q (w 0x9ba1c3c5e90c06 0x15542c783870b4a 0xd9c0b98a7d0d0e 0x2afc1b0835d06d2) (w 0x17bc4ce84150832 0xa7c06485e90c42 0x28441cb82591352 0x26745088ae4870f)) (q (w 0xe5c12c89a9053e 0x8245738648883b 0x16c40b8826d0562 0xce41a084850a62) (w 0x1a8c12c833108a6 0x82419582e08413 0x18841c383b3083a 0x17d42f7866f15aa))) (q (q (w 0xa7c064899d0bd2 0x28440468065045a 0x8261cb82591352 0x6943c882190fa9) (w 0xac415985f50c92 0x5fc3b9826f0192 0x96450889a90412 0x221a046c397011a)) (q (w 0x2312104c5c50a2e 0xf54019803b07f2 0x1f24116c00106c2 0x14a43df429f8002) (w 0xfe615e83878b06 0x1c0220ec1051135 0x1c142bd875f07f2 0xd9c53e86fd07f3)))) (q (q (q (w 0x12e622089ed06c2 0x12f61308a510839 0x734180828707a9 0x155416b801d002a) (w 0x113c1cb868f097a 0x7400a81cc8b2b 0x742301c9f305ae 0x206400e80150496)) (q (w 0x165425e859305ae 0x180c0d281ab0d1e 0x19fc32383310ce6 0x12e42278397053e) (w 0xcfc20589470dd6 0x1c0c1cb83b5076e 0x181e00d8a488973 0x6a430bc0371189))) (q (q (w 0x6a430b83d48c37 0x185e31785ed020e 0x19c4311c1ab0601 0x18d4333861b0c06) (w 0x189e19688e905c2 0x14542a888bd0bb5 0x194e0d58a7d0992 0x24da335c9cf07a9)) (q (w 0xd8411683d50166 0x189c229422d8656 0x19c61cb86170d36 0x7942c182c50de5) (w 0x19c420e82cb10ca 0x1c141b2801b0882 0x1c3138abc83cb 0x7940d582fb13e6)))))) (q (q (q (q (q (w 0x6c1cb866b0036 0x1e00d8397045a 0x1a3c0f2c6790601 0x1a52116c005097a) (w 0x186c559825f0c62 0x181c30dc6731352 0x19c600d83970c2e 0x1a5433f85050a81)) (q (w 0xb3434786850c8a 0x107425e81a50b96 0x11341cb867113e6 0x1e25c8007089e) (w 0x7042d08aaf1001 0x196415c864a8a0b 0x155430e86870176 0x14fc12585c50412))) (q (q (w 0x7340d28289050e 0xcec00880190d5e 0xf5433e89cf068a 0x113c226808d0972) (w 0x16841d980650a0a 0x1e7a05dc3970382 0x19e4324868d0b26 0xc0444f824b0ce6)) (q (w 0x29220e6c0010d5e 0x113c0e686170c36 0x2ec1e783970a0a 0x19404685a10972) (w 0x1414227822d0382 0x70403280bb072e 0x6c003866a8177 0x23425c83970176)))) (q (q (q (w 0x1e0e080650b42 0x27cc416866d13ed 0x12e400380bb8356 0x1684557808d00ca) (w 0x97c57c40078382 0x23400d89f6839b 0xf52116c1c1155e 0xe5c11681070ce2)) (q (w 0x1940038447011a 0x22fc2aa422d8382 0x19ec34686630573 0xf540d283010ce6) (w 0x41405b89f3083a 0x111c1cb822d000a 0x70403280070892 0x27cc41689f6845b))) (q (q (w 0x6c0d5808d155e 0x2812116c22d0382 0x19b406944b98b42 0x27d425c450593e6) (w 0x183428284b98356 0x104c33f86430d72 0xe5c11683b308ee 0x11242238aaf011a)) (q (w 0x70403280070886 0x1ae425c8602845b 0x104c33f829f1216 0x8b41da83b708ee) (w 0x1124223808d072e 0x70403280070886 0x8b61418554800f 0xb6419b84ef0f89))))) (q (q (q (q (w 0x1072141c4990afe 0xb5c0d280b70572 0xae6331801b0c06 0xcc45148685053e) (w 0x12e62218449088e 0x1bd439382830e55 0xae439e83d48507 0x15342a489a9139e)) (q (w 0x2341cb82830fce 0x1942248447000e 0xe5c25c801b0382 0xa0e0e0808d00ca) (w 0x1ae428289f51409 0x104c485867f0c22 0xa0c4c683b308ee 0xe5c22384490886))) (q (q (w 0x7040328aaf011a 0xec01988c48507 0x2f40c58ab307aa 0x12e618083d48317) (w 0xf522e2c3611465 0xe5c083829f0c4e 0x185e0e0808d00ca 0x198c168829b0b59)) (q (w 0x27b420285550d0e 0x1f6c0ff899a8c37 0x69430d844d0e96 0x27dc05b89f3083a) (w 0x273c1ea83610c2e 0x2abc0468065072e 0x6c1d882830382 0xae205bc0070e06)))) (q (q (q (w 0x18bc34686770316 0x114c34d869d0d46 0x42c006418b8036 0x1c0a30bc9350272) (w 0xcb41a0818b0fb6 0x1941cb80b70656 0xa0c00381c1011a 0x106438140b78762)) (q (w 0x20620c5c3fb13da 0x27dc12f86af0496 0x6a40d284bd0aaa 0x2afc30885050d0a) (w 0xe5c56a858b0832 0x7040328aaf011a 0x704032818b0e06 0x2dc1d98283000e))) (q (q (w 0x2ba4325418b872e 0x169c2aa86870c3e 0xa24125853f0b46 0x1abc33681a5050e) (w 0xecc1fd808d139e 0xf541ae80b706ce 0x704032818b06c2 0x2de0038703072e)) (q (w 0x2ea0c5c58f0f3d 0x2dc0e08aaf011a 0x176c11e816c816f 0x1df41c783e08177) (w 0x3e40b3814d066a 0x27b41ac836107aa 0x102c03289470882 0x1bac07386fd0832)))))))) (q (q (q (q (q (q (q (w 0xe5c1da8415011a 0x1b440038703016e 0x165211ec1c1155e 0x19fc30186750356) (w 0x113c2c58ad5157e 0x251c20c829f047a 0xe5c38183b5076e 0x1c0e0808d00ca)) (q (w 0x20a42d84007816e 0xad205bc4fb0ffa 0x168c44b423d94ba 0x127414d85ae8507) (w 0x113433182b905a2 0x6ac519873d080a 0x144f9841d034a 0x1c1d983b510fe))) (q (q (w 0x7040328361072e 0x5ec57b81ce850f 0x2f401b825f0522 0x27dc30789a90352) (w 0x273c1ea828701a6 0xe5c1da83b305ba 0x1c0e08aaf011a 0xa7e4cd89ec850f)) (q (w 0x27cc1ea81ab0b89 0x21fc1cb8005020a 0x70403283fb000e 0x62c56c82848573) (w 0x17bc24e85090506 0xda41b383d50a7e 0x17bc55f836106ba 0x2abc0328397017a)))) (q (q (q (w 0xb7414382b90382 0x15342d54283800e 0x29410c828b050b 0xd741b481a502e6) (w 0x2afc322807f047a 0x17bc30286250caa 0x23420a887f00ca 0xa1c15c81c1155e)) (q (w 0x62c251817b05ba 0xe5c00382830942 0xa441b0829e80ff 0x1fc08381a907aa) (w 0x21fc1cb828302f6 0xa1c1fd8415000e 0x20dc03fc1c100ca 0x2b7430640a5800e))) (q (q (w 0x644e780d307aa 0xae403f83b7014a 0x1941cb828707f6 0x21fc0e08aaf011a) (w 0x2b4c25c407f800e 0x1922052c005020a 0xa440bd8ab30432 0x2f40d683d504be)) (q (w 0x17bc08389a90352 0x28a433f8675014a 0x2002069c4470886 0x6ac1b08a33089a) (w 0x1408289f307aa 0x248c52c4173872e 0x125426a81ab039a 0xb7406988008317))))) (q (q (q (q (w 0x1c1cb83b305b6 0x704557806500fe 0x5ec1678818847b 0x6a405e825f0522) (w 0x1a042f781071352 0x5cc11e844d089e 0xecc16e82db01a6 0x7045578065072e)) (q (w 0x1e2205ec07f000e 0xb142cb8525048a 0x1c0c38287b90af6 0x198c35c818b0dd6) (w 0x11e4209890b0cfe 0xe5c223844908ee 0xfec205807f011a 0x1c0e08065017a))) (q (q (w 0x233c53a8ad281a7 0xe5c24a88eb035a 0xfe43814173800e 0x110404686fd0dd6) (w 0x5cc069840b00fe 0x70403280bd07f6 0x1540d481ce82e7 0x29436282d7049e)) (q (w 0xcc41f086750726 0xb6c1d8877d0d02 0xfec220839705ba 0x5cc2278007017a) (w 0x70455786d100ca 0x19f202ac0d30dfa 0x34c05e83fb00fe 0x7040328173089e)))) (q (q (q (w 0xa3c0e18216814b 0x233c00c8551139e 0x1541db80a51186 0x1941cb80bd01a6) (w 0x1fc00381c1011a 0xd5450d8510800f 0x165c2bd81610b7e 0xfd41514055858a)) (q (w 0x39c02a40658bc2 0xb6c561833080ff 0x24a41da83b3018e 0x7dc0c3408d872e) (w 0x29627d88490b62 0x2f6375893d0da1 0x17bc069c2591351 0x212412d80a482e7))) (q (q (w 0x34c4ce40a589f6 0x27b41ae81c88317 0x21fc0e4c4fb150e 0x28a431880a4847b) (w 0x26344db82dd05b6 0x8f43818007072e 0x2e43e440a58e06 0x6c45687c8847b)) (q (w 0xa1e12381708507 0xd04198878f0c56 0x16b42d888ab0b1e 0xecc00d823d0506) (w 0x7c40d3428b872e 0x34c137899d1442 0x324003839704b2 0x211415786a0853f)))))) (q (q (q (q (q (w 0x9fa151c57f04ee 0x12cc2b884f91222 0xecc16c8767096a 0x1b840c987030186) (w 0xe5c05e857f000e 0xae63a380a50dfe 0xa8e3aa81930545 0x52c1698971113d)) (q (w 0x8840b881ed0146 0x19142428063042a 0x17ec15883390686 0x17a451083310c4a) (w 0x34c298899d0bde 0x6c08d839704b2 0xb6415186eb0192 0x85637086ff0186))) (q (q (w 0xa1e31282870c89 0xa0c14582b102e6 0x32410a81ef047a 0xb6400d82a30dd6) (w 0xe5c2238443131a 0x1c0c00386e10882 0x5ce061811b0dfe 0x114a10ac2350df9)) (q (w 0x6c49b832b065a 0x34c4ce86a30192 0xb6415186eb072e 0xe5c06181730766) (w 0x1bfc38180070dc2 0x1d1c15c8705014a 0x181c0468766814b 0xb640288a4b064a)))) (q (q (q (w 0xe5c1d9894905ea 0x2343804173818e 0x1ec19284f30ece 0x5cc094816f0d8a) (w 0xecc4a482d905ea 0x110c1fb87470206 0xf241d78475088e 0xe5c36880070dc2)) (q (w 0xd943d986fc811b 0x165c1cb80bd011a 0x76a046c0a50e0a 0xb544d78231112a) (w 0x9dc13e82bd0ace 0x43c00680730322 0x15ec4fc80f90216 0x77a05ec7050b2e))) (q (q (w 0xa3c00681a3032a 0x4d407c810b021e 0xb6c37f876700fa 0x34c4ce83b30662) (w 0x30c05e86eb04b2 0x1d1c00386e1072e 0x279425f8952817b 0x7cc1238525050e)) (q (w 0xa7c0d3853f02e2 0x188435d85ef090a 0xb6c06880c90bd2 0x267419883410672) (w 0xe5c1d980d3076a 0x69e16a81ec82e7 0x110c05e81730f15 0x46c0528007088e))))) (q (q (q (q (w 0x165c4e1408d811a 0xcd41a585b6817b 0x21944c287fb0aae 0xafc2cb82d5104a) (w 0x30c124848d017a 0x1c143a386fd0882 0x23604680a506ca 0x1b3c37980c71585)) (q (w 0xe5c0c540a5872e 0x5ce040802c817b 0x26020c5c54d04dd 0xfd44e6423d89e2) (w 0xa2e26081b48507 0xcd214fc2c512a1 0x108c21983f5091e 0x160c16980ba8547))) (q (q (w 0x252a05dc85b03da 0xd2c24642b985aa 0x14421aac5b70d5a 0x5842df8083010a) (w 0x4bc4e983d486d3 0xb544ff412f81f2 0x19437243e18b06 0x2ee15c80ba80cb)) (q (w 0x3340948a4b083d 0x10541fd86d10206 0x234223841308f2 0x1b844a8807e8573) (w 0x1c0c061807f858a 0x105420580070572 0x2a2c36842b9811a 0x8bc024801e87ef)))) (q (q (q (w 0x20416a840302d6 0xa0401687f502a6 0x43c00680730322 0xa4c07389f90216) (w 0x39c03f401f8dd2 0xb641fb801f00ff 0x1c1cb82b9076e 0x23420a840b0882)) (q (w 0x2061cb8948803f 0xb942b787fb0669 0x64c27a84b30962 0x14fc36b84f90afe) (w 0x102c1cb89490392 0xd9c1ae835911ae 0x10641fd89ed06c2 0x14920a9c703011a))) (q (q (w 0x87406680c71586 0x14fc10b83b70d4a 0xcec19f869d0d46 0x13e41b0867d08a6) (w 0xb1448b85bf0102 0x2341fd840b072e 0x15ec2cb85a1003e 0x8d20a9c01f02a6)) (q (w 0x2a6c390421781ce 0xa7c02a421d8dd2 0xedc061821d00ca 0xe5c4f68419067e) (w 0xfec2058441000e 0x1960a9801f011a 0x122210ec9f90dc9 0x59c0a683f51342))))))) (q (q (q (q (q (w 0x3e42058441045f 0x39c10e83611332 0xd844cc80f9000e 0x54c00f808d00ca) (w 0x178404e80ba803f 0x64c11e40658dd2 0x10644f641538afe 0xd8404683fb082a)) (q (w 0x7c375421d8102 0x39406c874c803f 0x394006806b156e 0xa0c36f429f81b2) (w 0xfde02981288573 0xfe604684150df9 0x17bc20e8147017d 0x2f413983b7003a))) (q (q (w 0x187c1cb80d304b2 0x104c514890b017f 0x7c04683fb088e 0xa861508aec828f) (w 0x56c041814b03d9 0xeda201c2bf02c2 0x114c19f86a3133a 0x1a4a202c3fb13da)) (q (w 0x10145658699017e 0x2fe1cb80d307f6 0x7c04683f9028e 0xfe60618282828f) (w 0x24da202c0070dc1 0x1dcc1db801d0392 0x41423a82830186 0x27b41b083d501f2)))) (q (q (q (w 0xe5c069847507f6 0x7c10e86d10832 0x7262028147011a 0x7e60fc81f10145) (w 0x2fa10ec28b0aa9 0x51c23a808d0392 0x85a00fc705003e 0xcfc1db408d8526)) (q (w 0x15b40c98368817f 0x15ec162827b04ee 0x11fc1c28170828f 0x85e54286d08393) (w 0x90e1cb82430769 0x90a145c01f042d 0x30c4dc42938236 0x10ac19a44338e8e))) (q (q (w 0x18940e484808857 0x3e421941c98bde 0xffc2aa44338e66 0x2ac41ffc2d70942) (w 0x1dcc10083b7003a 0x1e2c06881c888a7 0x1d1c2198105020e 0x72608d80070e66)) (q (w 0x10ce23584730669 0x101400f81c90515 0x1fe003807e8393 0x27940e6849f04dd) (w 0x91c143850b036a 0x151429f8171049a 0xd8c24186250c72 0x21b42f785ed0e62))))) (q (q (q (q (w 0x2f406886b31216 0x34c20a840d000e 0xf44399810504b2 0x96422941cd872e) (w 0x34c3998105039a 0x1c0c03f86eb072e 0x72400f840b082a 0xffa03fc28b0236)) (q (w 0xedc139827113be 0x6dc04b804e8393 0x25e2868334809f 0x37e06f80f10019) (w 0xb742f78959157d 0x340378322836f 0x56428981490696 0x13d4259897d1436))) (q (q (w 0x5a416a87f4839b 0x936132814904fe 0x9fc4be85710961 0x1bc02787f502c2) (w 0x340c9857f09ea 0x1b5c2bf8193049a 0x289c0078019106e 0x3e436780c30762)) (q (w 0x13e20584650b42 0x1fec03789a10645 0x12d40e6856f01be 0x13d42bf8193001e) (w 0xb640db86d71562 0x90c205804f076e 0x41436788d70b42 0x2a1436a8733020e)))) (q (q (q (w 0xe5c1e882f500fe 0x7c5428917003e 0x1e0c372404f80fe 0x39c232822e839b) (w 0x1ccc07c8007039a 0x32117c2930816 0x1cc03582438292 0x2ada09ac13502ce)) (q (w 0x364072800d00d6 0x1c15c4135826a 0x6dc27a86f082cf 0x4cc1db82d9064a) (w 0x4d40b380c30262 0x1b7c377810508ca 0xf4149840b045e 0x1ccc07c83d105ea))) (q (q (w 0x732098c007072e 0x4ce003873301f2 0x178423282a300c9 0xed406189f90dd2) (w 0xe5c099873301f2 0x1fc0278131000e 0xfe41da4065803e 0x1b7c377873301f2)) (q (w 0x13c003839700ca 0x2ea032c01f00fe 0x1ba42f0809d08ca 0x1c20580f913f2) (w 0x4c4099873301ce 0x19400f807f009e 0x13b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,57180443811881),(5,1040455223477985427),(15,567510734029381717),(16,8412530502476195242009),(17,105014636109975),(19,125908847091925),(20,108313439240333),(21,70126110225840184721842312),(34,9076843046387410083975),(36,113260906021007),(38,9076798002144061571207),(39,77074629378141751083704372),(42,9408979013656687059092),(47,885524789128048197636),(50,77073670048364129315102772),(63,9408406988326034923605),(64,47834460635161),(70,123707206213785),(75,1139541013222342862),(78,77075699289298026237698100),(82,8296075034718874563037500253839364),(84,792713258406576263),(90,122060287959175),(91,55617266090229096201887836),(92,53332018831392),(94,1842020082055028757),(95,418881500093194260),(96,968371786755506323),(105,47834259169287),(107,3099287203109908037636),(109,7969961814929628668051),(111,12147925126),(123,117110136283270),(132,10256777048638680662034),(151,574463422419562005420531441746),(152,5172393296365966502592408619491380),(160,218254736023556),(163,76472675486779576083972241),(167,1126021967399051411),(169,1040457421158785193),(170,8154397711225463095432),(174,1108007568553975958),(178,114361021636741),(185,7231862348606625349765),(197,67623992074276),(203,101167217877125),(208,8523422683936004055175),(211,140200551858348),(214,463926292795170823),(223,1035944471051493460),(228,171522918010841304290395776262076853534726),(235,73751411787513494880026761),(242,1824013929413140486),(245,220455974060076),(252,2951681734118866010120),(256,4026966036),(259,9002839869819446468756),(260,122106193754026809466961970),(262,1040455223679320279),(266,828755250437587040),(267,83569192656981),(270,5963330505628775702391204922843142),(272,3355828239),(278,549493036112404519),(281,125355600715816),(282,1013411082570768532),(284,69826371084375),(285,77380661420849021262217422),(286,9003051565391419875492),(289,10402971780),(292,16980353120),(301,4612172457768235868181),(315,846777897163456660),(320,846777897163497605),(321,1013402835159793812),(322,68726724984883),(323,14610082542097340309528),(325,684616419572899925),(335,1013411082570768533),(336,47834460266516),(339,69826370846742),(340,1135011022027194523),(341,1144036362820960398),(342,1148555356550946997),(350,139100905971886),(351,16980091054),(353,3320765255821304053764),(356,123709823836368),(363,224851335888900),(380,468430992672677895),(395,572016533284118608),(396,130299510718544),(408,224306412503116),(424,140202229817479),(425,130307430523052),(426,633901773896676366566932857052),(434,141304223744096),(436,626473226745166383066574389393),(437,69824827482127),(444,1071978770998018193),(449,436895898266763281),(451,9408979015306290380975),(464,14757823148216879308818),(479,990910679573102740),(481,1031443076219551892),(483,9261364524272049627284),(493,999917878962077846),(495,8523368657784919343254),(496,1148555359436914863),(498,123709488275664),(507,144128933447737351),(508,1013402835159793685),(512,14631444625),(513,1139531663681945745),(514,92365956767829),(526,5838979091),(527,2515249074903823188992562502352900),(533,139103053660364),(537,17114587340),(540,1139529467276443853),(554,4649007398023202455628),(587,136128899390811753019663568973790565515268),(601,1062977070777794724),(614,9076870068535266394247),(616,1071984270166769830),(656,572024229798355023),(664,563000534513369133),(669,572025878931578965),(687,69827377741886),(719,140204578291884),(734,1153060608667254972),(736,46733271146521),(747,9445881521099197178046),(749,1153061708313116862),(750,9335097462319832735908),(756,213856219611140),(757,572010484829167686),(758,216055242866692),(759,218254266122244),(760,414377898519330836),(761,213858904293420),(762,222652312633348),(763,4612154448320481894468),(764,1098981675520925843),(767,3252489),(768,3350793),(772,1010197459141419770583825326102),(773,3318031),(775,3252501),(777,3172948079714691497988),(778,3350807),(779,972878684850651268),(782,3318043),(785,12027628455864977121286),(788,3318049),(789,3350817),(792,3252517),(794,3350821),(795,3186983),(797,3252519),(799,3350823),(800,216057927548972),(801,213861052039244),(802,217707194990636),(803,216060075294796),(804,222105241501740),(805,224854020571180),(809,77380661294670157846200361),(812,3350845),(815,567488191557648428),(817,3350847),(818,3984965149811403989012),(820,3252549),(822,468396903785209861),(826,3252551),(828,3318087),(831,222657145061452),(832,217709342736460),(833,14647120165776485146642),(834,218259904036963),(835,224307217989731),(842,217707195015209),(843,3318109),(847,3318111),(851,3984965149812410720297),(852,3837377668281373466665),(853,1139534415078260870),(854,77380587633871626778149068),(855,468400752277233669),(856,37480722248671019093557292),(858,77380587534781988810170516),(859,138553766936681),(862,125358553505876),(863,468396903651024913),(864,454896551270432809),(865,563005482785480745),(867,68726255534148),(868,9298185950421410545724),(870,1108004270019068039),(883,84122438541444),(886,84122639433780),(891,1153061709319823535),(921,51682885672982),(922,563009333223923780),(923,69825297276990),(924,1148536666665402575),(925,47830903496724),(927,51682885484569),(928,604171565363247440830805516309),(929,4161183766),(930,1148557009039925461),(932,1148536666665402521),(933,69827377725500),(934,84122774159492),(935,10268893316),(936,9002984002601855647877),(937,1130522268021465221),(939,495453140528439366),(940,8302025742199402438809),(941,51682885673030),(942,192970331111500),(943,9408979022453115945148),(944,1044961022799683748),(945,60480052396080),(946,274751466596843564),(947,15637184552),(948,14563876948),(949,9003074083391570215081),(950,9076843046387410722982),(951,1040450275608510614),(952,69827377872990),(953,3557064724),(954,572017632124526614),(955,118210855846020),(956,101716972601368),(957,9003002018649834406093),(959,69827377872958),(960,4612172457768168833068),(962,990910679573176468),(963,76473782561661419192287373),(965,101715093651496),(966,69825901232176),(967,3320765255823988736044),(968,3837377660034230853670),(969,47834460618772),(970,1747442840008957956),(971,1153060609606779061),(972,1139529467276443796),(973,1044953874564694152),(974,1153060607593439420),(976,118761551667347),(977,945853788350218387),(978,69219120699700039325655188),(979,139102651064468),(980,1013428677844189334),(981,69825498669118),(982,46733808001044),(983,69825901346878),(984,9335097462319832473764),(986,69825901404230),(987,118761551667348),(989,972878684850552965),(990,8560320698775009263749),(992,130300517498940),(994,76171329691790631067287748),(995,4026966052),(996,3689754181594427990020),(997,563007134804443172),(998,16980336855),(999,76473561146694288360972484),(1000,68916889132202542184464532),(1001,76473634987712128386293907),(1002,4161183782),(1003,463926291520200745),(1004,69827176046639),(1005,69827377856604),(1006,54431530385428),(1007,572010484829044761),(1008,103912238432301),(1009,53332622385169),(1010,184665178586136593),(1011,563017029469773901),(1012,81919790981188),(1013,1040433780048076967),(1014,46732801245209),(1015,468430989384081446),(1016,563009333223923732),(1017,4612172464368527114300),(1018,12685058222),(1019,563000536661000252),(1020,1126021967399051474),(1021,140202498285778),(1022,4612172464368527310884),(1023,22542136057863),(1025,3557081110),(1026,3136320334185749331972),(1027,68727664844892),(1028,238708374114467845),(1029,68725651243059),(1030,120960977436820),(1031,68727664451629),(1032,990910679572062229),(1033,1139548160517644476),(1034,495453140528291910),(1035,4058752127208035762198),(1037,936844941103079560),(1038,69827176489054),(1039,990895283725566097),(1040,77077544414117043620905126),(1041,1022438075987951764),(1043,495453140528439334),(1045,2576175538225075449395465706487852),(1047,1153045214430691533),(1048,69521499525860762724376672),(1049,118759605084293),(1050,1153045214430691535),(1051,563007134804508708),(1052,8523395679932774809753),(1053,972894630654935133),(1054,846777897163456665),(1055,69827377815646),(1056,1022420481855627428),(1057,9408884439714383601799),(1059,9408852906269715513494),(1060,4612154448320481894436),(1061,8560329700476370092167),(1062,69826236964912),(1064,567488191758975020),(1065,9335065929974743187604),(1066,1841994790200295428),(1067,9664077865),(1068,4612176960270029594628),(1070,130307430383781),(1071,4575211414528975290444),(1072,9076766467046702309459),(1073,382843355748802585),(1074,9445881522749001416894),(1075,68725651243067),(1076,27490542338055),(1077,69825901404201),(1078,224306882363473),(1079,4685896383670841393178),(1080,69826371133531),(1081,15053115181779320029265),(1082,9408965508355497582782),(1083,5132053813379933015035347532415121),(1085,495453140394049613),(1086,972895723387936791),(1088,1881775085291697127428),(1089,8523227183),(1090,4575220423377497473100),(1092,468430992672604201),(1093,14429888659),(1095,1842018978986401800),(1096,127008492937429),(1097,3099395315889445421062),(1100,53332421550148),(1102,4160954387),(1104,9003002018649834406069),(1105,47833453936665),(1106,53332488609824),(1107,549493036112388155),(1108,27491079413798),(1111,14967038078),(1112,468430992672219143),(1113,382828510462550021),(1114,486445941273698340),(1115,30528771529027799841030148),(1116,3837386691975785865248),(1117,1459212464192790532),(1118,12818202662),(1120,486445941273698372),(1121,468429892825489444),(1122,722988418703555085364703068164),(1124,77380587498732848476881044),(1125,69825297104955),(1126,3431436709216217350150),(1128,130857387729111),(1129,56631627014151),(1130,4501496501875354517541),(1132,77078319285472674971369662),(1133,3837377657284981891077),(1134,127008023158934),(1135,225202523840102409),(1136,33539064479766),(1137,69826370846779),(1138,55528894308372),(1139,68725584339004),(1143,999917878961037335),(1144,8560329700476840444040),(1145,1824027674583752780),(1146,1783495277937418316),(1147,15053115172981817532478),(1148,14967038156),(1149,563007134804607024),(1150,9076798001593969074199),(1151,609136625549340423124380074134),(1152,119861197504711),(1154,68726725247067),(1155,1040453574210543766),(1156,1108004270019068111),(1157,1837521980522930254),(1158,1044953874766020741),(1159,73752444949314404689027219),(1161,8523395679932774531204),(1162,990904630581035153),(1164,1468220762757849127),(1165,68726255427661),(1166,56628204453895),(1167,255033179362054345897000714244),(1168,936845489315389576),(1170,1148538315999994054),(1171,722988418740655753939327975428),(1172,454914145603756037),(1173,42374132388109497791028127430919815206),(1174,68010194880076613185478804),(1175,972878686729740421),(1176,9335065929974743072916),(1177,53332488167441),(1179,3689691126247949647876),(1180,7859159753297432559764),(1181,9003074085041173471396),(1182,414377900465627161),(1183,69825297277007),(1184,563017029805056045),(1185,1031448024491663570),(1186,59380540940324),(1187,52232909922324),(1188,47834259308569),(1190,120960776315013),(1191,1148545463832297679),(1194,1071984270166999255),(1195,9445872510600803426485),(1197,70125593703468927250366550),(1198,1062977070777933988),(1200,130307430326444),(1201,9076798001593970114695),(1202,139102651064525),(1203,11207688214),(1204,1153045214564941977),(1205,15101255815),(1206,1013431976714764493),(1207,69827377815614),(1209,8449437547608159887508),(1210,184665178586120209),(1211,1031445275444158612),(1212,1031445275242569881),(1213,9003002018649833898131),(1214,16913375373),(1215,125908376821907),(1216,9003056070092773687460),(1217,1013430876934635727),(1219,9445872495206566863053),(1220,127008022667411),(1221,1062977070777794597),(1223,9076798003793396162710),(1224,972878684850667655),(1225,51682885287958),(1226,10268876934),(1227,8449455565305607004329),(1228,47834460635158),(1229,4685878361574743728172),(1231,563003285440069692),(1232,15101280465),(1233,77380587633871626241040558),(1234,418881499220639797),(1236,47834259144711),(1237,1468229559052197894),(1238,122601385639958),(1239,631424986976139899957829845014),(1240,125908511531156),(1241,631423777755100336306609701014),(1242,572025879535558743),(1243,563003285574426644),(1245,1031445275242807444),(1246,73753035317191154398240964),(1247,130307430383757),(1248,15906668685),(1251,9445881522748867125436),(1252,9261364524271848161428),(1253,77078245480481431733387414),(1256,572011034853392434),(1258,60480052568102),(1259,1153060608130326709),(1260,9445872501804106219668),(1261,56631627259945),(1263,454892702778163205),(1264,56628204609558),(1265,47833453633555),(1266,4094124070),(1267,468412297619251205),(1268,47830433693704),(1269,423386199231766547),(1271,468429893161033796),(1272,2550317075),(1273,5838782483),(1275,1918569481602930360324),(1277,51682885287961),(1278,9408884439712303276198),(1280,53332421533776),(1281,57179973738535),(1283,53332622811168),(1284,30829305680793252013326340),(1285,161082346160172),(1286,1475820599486753849348),(1287,30224768984008543076139012),(1288,46732801286149),(1289,495453140527923222),(1290,495453140527947798),(1291,69825901010991),(1292,454892702778335252),(1293,130306893258900),(1294,71939646596761015184359593),(1295,3542193746401240399948),(1296,247606143699950350403966746630),(1297,38388006877664403509452853),(1298,572024230133956687),(1299,1918569482702643314692),(1300,1783478785128718412),(1301,990909029164458132),(1302,120960574496901),(1303,47832916992025),(1304,563003285440184340),(1305,3763541157889266212870),(1306,56629010014249),(1307,468430989316923400),(1308,382835107062530056),(1309,37782953658532082909397038),(1311,3837138962656239230993),(1312,572018181947047958),(1313,68723436593172),(1314,9999712309),(1315,1071984270166507591),(1316,3763487110841554223108),(1317,47830433603591),(1318,47833453740057),(1319,549493036447842323),(1321,51682885648403),(1322,27808430148951558582222852),(1323,121501739794500),(1325,10773132750418941878293),(1326,468429893160902701),(1327,68726725238869),(1328,999917878962077849),(1329,33551491928951996283306028),(1330,563006585048571945),(1331,69827377856572),(1332,572010485164728400),(1333,4021845121114304888878),(1334,2140029502324100751364),(1335,222852783928994738480156295172),(1336,8523595835),(1337,382819713698390024),(1338,3837377684775725506565),(1339,1787946645930016772),(1340,572008835561693263),(1341,563017030879060045),(1342,495453140528185385),(1343,831924723608170158328480210953),(1344,17531121683047830522052612),(1345,8523726907),(1346,51682885672985),(1347,68726725271643),(1348,1837537373954228256),(1350,68726724976693),(1351,27203708975711765798461486),(1352,1013431976714739920),(1353,30829748429675369062522886),(1355,563017031013433421),(1356,314454301358410541687518576644),(1358,6678482547138831769685),(1359,572014334193680422),(1360,558479892791279660),(1361,57181517570055),(1362,468430992672546863),(1364,968366838886088852),(1365,468418345805676589),(1366,14647097629632178044934),(1368,30226281806164425760096260),(1377,123616465476733266517180420),(1378,441403896880578610),(1379,572025878461669447),(1380,572025877991931983),(1382,98531217857769513719308294),(1383,172884214057982372452576508377031131103295),(1386,15053115190025522962517),(1387,69825297096763),(1389,15101305038),(1391,184661330094096391),(1393,4095636590559383044100),(1397,1216014784571498502),(1399,4612176961917619044372),(1400,558479892791304238),(1405,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd42f0846512d1 0x194205809d0dde 0x1fc00f804f0262 0x15542508496809f) (w 0xf4400e85a50822 0x1dcc13883b5076e 0x27603f86fc80cb 0x1ccc07c82830dc1)) (q (w 0xa2c061801f000e 0x964032409d813a 0x13c03f801f072e 0x7245074065813a) (w 0xed41db801d03ee 0x1ccc082877304e2 0x274032825901a6 0x13c00f8007072e))) (q (q (w 0x87c0da401f8e0a 0x1964f9841d009f 0x634045856d0f0d 0x9dc0b0827b028e) (w 0x85a03fc2810af6 0xad204ec01f0892 0xb84284849d114e 0x162c1d987db0e96)) (q (w 0x2b3c4b986fe8177 0xfc12b85510522 0x31c06682d71352 0x2b5436881031292) (w 0x113c20283970186 0x4c600f858b0fce 0x4c4099c2a10da1 0xabc3e041318dd6)))) (q (q (q (w 0x64c24c827f0962 0x13cc56786ff0afe 0x1c0414882570aa2 0xb5c561803f1352) (w 0x252406180c7019a 0xe5c3bc82a10206 0x162c3f3844f000e 0xcd209ac01f15aa)) (q (w 0x2874006852b0112 0x52c0a6814903da 0x7bc3f0816102b6 0xa44279840b1336) (w 0x294017803f0176 0x31c06682f505ae 0xa8408189490186 0x195c33381350d9e))) (q (q (w 0x4c433f864315aa 0x10141cb858b0fce 0x29600f844f089a 0x1c0c162824900fd) (w 0x27420281330186 0x2ba03fc6eb014a 0x6340ea808b071a 0x1724167821c8117)) (q (w 0x22a05dc28d051e 0x2ec12b827f03ae 0x18e419b83350132 0xbc16b85ed0662) (w 0xb2c0b6408b801a 0x7b412b809b051a 0x21c08c827f066a 0x22c00481910112))))) (q (q (q (q (w 0x56c0a5814d0292 0x15ec162824902c2 0x1c0c06180c7019a 0x40c04082a10dfa) (w 0x1c1cb83c90ef2 0x7c227844d0882 0x1014052807f0dd6 0x85203fc217013a)) (q (w 0x1014073801f0892 0x22e03f80070f16 0x1bbc003878b0469 0x7c224807f080a) (w 0x22c377829f0116 0x1e2c202801f0892 0x1012045c07f000e 0x1bac045807f153a))) (q (q (w 0x6d40f2863c80ff 0x31c06682d68117 0x26e28f85ce8133 0x62204ec1931301) (w 0x130418040a583ee 0x18f42e486790aaa 0xf3c05d828f051a 0x7416140bb889e)) (q (w 0xfe41db8273067e 0x2ec1ea80f9020a 0x964003844d089e 0x1fc00f839701a6) (w 0x4c61fc83b68233 0x17bc32282cf11ed 0x2b5c00e81f705ae 0xcfc4d282730267)))) (q (q (q (w 0x3e408281310762 0x96408c875b0e66 0x1fc00f839701a6 0x2ec04086d08233) (w 0x34c12c801f000e 0x46410b807f072e 0x7c22486fc8103 0xcfc09941198102)) (q (w 0x9641db827304e2 0x7f40f980a28263 0x4cc0fc826e8267 0xb34241864502e2) (w 0x23dc1ad836b059e 0x1d6c12c84131216 0x18c37e81338c4a 0x2f42f785e90bf6))) (q (q (w 0x1ccc082813101a2 0x20408c8a850eb6 0x7c1cb80d3000e 0xa0c37e408180fe) (w 0xf5407c81198da2 0x96400384490176 0x34c061893d003e 0x1fc1cb8081076a)) (q (w 0x2ee0618118800f 0xb84198849513a1 0x11fc1ad83391356 0x1d6c39980f90176) (w 0x2f4337867b000e 0x24f41d983b501a2 0xe5c06982590102 0x1e202807f003e)))))) (q (q (q (q (q (w 0x55a00fc97d0059 0x63c3d8407f810e 0x7b42cf82ac8103 0x17842328354810f) (w 0xb1441e41198b2e 0x21043d881ec8263 0x78c11582bd132e 0x64c03e84f503be)) (q (w 0x51e01f8a48826b 0x146c0a5c1b1098d 0x59e2808a3a82af 0x12a20dbc52d0bbd) (w 0xdb418941c984d6 0x13420e6c3250652 0xbac25941d58a2a 0xbac00f84f5032a))) (q (q (w 0x158c25a401f832a 0xd840a341d78aae 0xe5c1ea8733051e 0x1064208878e828f) (w 0x7be10f885083cb 0x7f651781f9851e 0xb0a10acacd08fd 0x75210bc2fb05ee)) (q (w 0x13d442141d585ea 0x8ae04a80ae843b 0x2a82117ca0b0311 0x93614d824983ee) (w 0x9ae0bb82d90479 0x10aa140c2bf0b75 0x5f454c428b887e 0xdd41bb82aa8527)))) (q (q (q (w 0x5bc3f2429f8a56 0xaae0b789748547 0xcd2156c81d0e01 0x12d215cc6ad0b32) (w 0x8ca161c2eb033a 0x139c38e423389da 0xbee29484ce85c3 0x8f617581950479)) (q (w 0x1a180c4e1000d 0x2942e0431389da 0x33c15040a58fda 0xd5627087248673) (w 0x17f410a80630265 0x17b42f7867b0892 0x34406480bd0176 0x1dca05dc39701a6))) (q (q (w 0x1d3c05d879304d6 0x1bfc3808577047a 0x1b8437584e709c2 0xce4368800709da) (w 0x1fac17d40bb8dd6 0x1f3a05ec58303da 0xeb419a813385ca 0x253c05e82670aea)) (q (w 0x126411e800d0102 0x1c042bb821d0b06 0x165c27384e10dfe 0x13b437080bb0e0a) (w 0x133a040c00709b2 0xcd40f687eb0a56 0x2ee2b085990b36 0x1b8436887790269))))) (q (q (q (q (w 0xb6452b85ba817b 0x1ec405d857b013a 0xb1424c81930bba 0x138437086ff0e02) (w 0xe5c04084ed09ce 0x51a05dc00709b2 0x33413f813584ae 0x40c3c980c3018e)) (q (w 0x27425882d90b66 0x1c040c980bd0932 0x1b8427384e10dfe 0x2ec040857b0626) (w 0x22d2040c00709b2 0x68c0ea409d89be 0x2f616981a68177 0x120a0a3c38b0155))) (q (q (w 0xa4c13741a786fe 0x85602b812883ab 0x8764ec86f7057d 0xd5a11ec51914c5) (w 0xb9421f8391010a 0x5e413742578a1a 0x8361f4820c84cf 0x255a135c33f1199)) (q (w 0x15fc16142d38afe 0xbee2728a368587 0x21a19cc58711fd 0x1dc00f40878fea) (w 0xd5e22f8838803f 0x1fba14fc527053d 0x1403243638362 0x1961ae8a78800b)))) (q (q (q (w 0x17e2096c12d025d 0x2582097c57b058a 0x15cc1e284ad0416 0x10f413d856d0b7e) (w 0xb1407a82770af6 0xb4e16989d686d7 0x2da1abc3eb06ad 0xe1c4d140b789ce)) (q (w 0x7fc2a0437f90ca 0xe360d48a32870f 0xeb6239852706f1 0x21da1d8c17d04e5) (w 0xb540db43f9858a 0x2540a341b788e6 0x122a1ffc083028f 0x260a202c42308b2))) (q (q (w 0xc3400644118712 0xd5627383548833 0x1e8a211c4e10db1 0x13ac332442b874e) (w 0x11ae04a816c88a7 0x11de24c84ef0ec1 0x12360fd81f10a8d 0x123e105820503b9)) (q (w 0x125e24c81950f79 0x1276226839d10dd 0xdfa24fc0150951 0x165c2c185e108ca) (w 0x145452388a286ff 0x40c4b38103054e 0x12e61cf8a08895b 0x292c0fb829b1525))))))) (q (q (q (q (q (q (w 0xa3c4f48201043e 0x40c12c8773145e 0x2ee05d8774897b 0x32267c7df1326) (w 0x237c25e44d581c2 0x1bac08182590ee6 0x12e2282c4bb13d2 0x1cfc4c983d3059e)) (q (w 0x40c26744b98206 0x141436844cf8892 0x142e01f83d68a0b 0xcd2292c107051e) (w 0x101441a8491130e 0x10f41404405885e 0xfbc35a42818af2 0x158e1f789768a5b))) (q (q (w 0xcd2296c42f0a5a 0x15c57142ed85da 0x15b609483d70eea 0x1bf2080c1010429) (w 0xe543ef879907de 0x1be450489a9007e 0x204517828f059e 0x1fe210ac2590206)) (q (w 0x15d621e8599074a 0x150409185cb0ad9 0x192434a81ff03a2 0xa4c2fa85ef04de) (w 0xb3c16681a909da 0x30c10a8a2f051e 0x31406582590206 0x85628286eb0976)))) (q (q (q (w 0x40c4c9850b0971 0x142e2f0852c8973 0xa062cb86f70501 0x1c12296c14f0669) (w 0x30c10a86fd0a16 0x15dc10e450b8a0a 0x1c242f0843706fe 0x30c040850b0e22)) (q (w 0x1c1210ec505042a 0x123c2884215842a 0xb8c4fe82bf1026 0xf143cc89bb062a) (w 0x13cc21e85970af2 0x15e41e28799063a 0x26fc0af431d887a 0x3415f81491026))) (q (q (w 0xba417181a10372 0x15e41e289bb063a 0x28220afc43d0b2e 0xe5414780d3043e) (w 0x12ec0af8259145e 0x30c08181c1052e 0x28320afc0c50196 0xb8c1e241a19496)) (q (w 0xf844d78433072a 0xb2c36284030a52 0x1b840818a2f0546 0x165c2bc80c302be) (w 0x141410e843d0b06 0x20437c415f842a 0x2040af86f8842b 0xe741e9415f8dd6))))) (q (q (q (q (w 0xcd215fc44d043b 0x183406a431d8822 0xe7c529437f8bd2 0x10ce0af86d087c3) (w 0x123e16781a50fa9 0x2aa282c0e90865 0x94006450b811e 0x214c1d38931026e)) (q (w 0xfc409b806d07e2 0xcd2012c4330a0a 0x321a3c34706e2 0x10bc085810f145a) (w 0x192a012c433004a 0x10741f08609043e 0xa4c1cf810513e6 0x8040fb825911ca))) (q (q (w 0x41c43441058ee6 0x41612c81050217 0x6a41e685f50411 0x238c56b828d083a) (w 0x5f408282cd13ca 0x41612c877311ca 0x9d2012c0250df9 0x43e0bf86a91022)) (q (w 0x224a104c2590d81 0xef21e6c27504ba 0xef62bc8427074a 0x40c1f8c25913c1) (w 0x109e08182a2883b 0x10e2282c2d90d4d 0x55c440443987e6 0x60414789f31546)))) (q (q (q (w 0x40c0d58495128a 0x14460d58a4c8303 0x14ac0de830f09ad 0xe544d68864837b) (w 0xb2c06183c50aca 0x40c2bc8a2f0402 0x10bc2bc8118861f 0xfbc1c484868233)) (q (w 0xfbc1c784868a57 0x1d1423080968adb 0x16561668648812f 0xf841bf8af10d5d) (w 0x42c224848f15ae 0xe9c373459984b2 0xfcc51683c1026e 0x1baa2cfca2d0e9e))) (q (q (w 0x70c4ea45a385a6 0x10f42cf41c3813a 0xb340ea45a581d2 0x75612c810b07c2) (w 0x9bc08588cb0525 0x75612c83e103aa 0x70e42685170385 0xdfa149c579138d)) (q (w 0x42c20e81ab13e6 0xa04380410b84b2 0x804336810a8503 0xb14375410b8356) (w 0x2040858280858b 0xdfa085c4ed055e 0x42c162428187c2 0x1c1414986e10e0a)))))) (q (q (q (q (q (w 0xabc22481d48217 0xa4e162810b0dc2 0x13b40ea85990209 0x93c2a341058892) (w 0x6f419a41d5870a 0x16660d58a9e837b 0x2042d081050b45 0x162415641058236)) (q (w 0x10f416985bb0866 0x1b842248579020a 0xf0a082c10b0526 0x29044fd410b87e6) (w 0xab628b8a148527 0x1dd2082c1050df9 0x1692169c5170206 0x3d402a45898af2))) (q (q (w 0x230c42f45a3887a 0x1bac07a87d08b4b 0x1aa22d7c43d058a 0xf360bf86c1079a) (w 0x16ce28c82f70ead 0x10f42bc80f507f1 0x22ec29e88da87f3 0x5fc38087d7128a)) (q (w 0x199c2d185af0866 0x168442f864308fe 0x1b842f282330102 0x16243688475020a) (w 0x1c042d184328b8b 0x40c36845a38b66 0x17142eec39d07a6 0x11d408285e50b46)))) (q (q (q (w 0x16ba2e2c2330b12 0xe0423f85a502fe 0x17942d185c5065a 0x1b842c480810b42) (w 0x1bfc1198475020a 0x204c15783cc8b47 0x1c044a281ad09f2 0xfe42d7843302fe)) (q (w 0x20442f89330d8a 0x165c3688443088e 0x16242d185a10bca 0x11d408286e10466) (w 0xfe42198700835b 0x92c12786c50302 0x6b41c084fd0a8e 0x1b842c482330da2))) (q (q (w 0xa243ba41818dfe 0x8ce07483be835b 0x10f411943cd87e6 0x604119c2e707e6) (w 0x1bac20e87008303 0x1b4414c836b0866 0x1b820c0c1810dc2 0xb9c51543f989da)) (q (w 0x1f427a83288b47 0x4ca2d2c2e707e6 0x18fc00245af8ade 0xdf42ee885e8b8b) (w 0x16842418481140e 0x12943b345dd8102 0x1440d184bf03c2 0x1c040818129051e))))) (q (q (q (q (w 0x14fc12086d1052e 0x217c1a2833f0a8e 0x70404085a1090a 0x3140d041e18866) (w 0x40c09281290196 0x110c0f083850da2 0x6040e085dd088e 0x6862c4825904d2)) (q (w 0xbdc29f834510bd 0x168423f87010986 0xa6c10041e18102 0x85c33180cb05a2) (w 0xdf41c0886d1466 0xf5c1e9839d03c2 0x10cc2e1852507c2 0x40c147821f04d2))) (q (q (w 0x16243688a2f04b2 0x32c06282d683c3 0xb4414d8201097f 0x54420145dd8cc6) (w 0x25440d80ab02d6 0xcc419b83350716 0x10f42ba807b0bba 0x110c38086c51546)) (q (w 0x87c0f08441088e 0x40c517828f0596 0x10cc0d086d102de 0x16240c0826904b2) (w 0x1e9402a40ab8b86 0xb14375843d01ea 0x8aa055c1810156 0x1de41b541518716)))) (q (q (q (w 0x1124382416b8d9e 0x145c0d687ae8343 0x9a421986d9153e 0x162405586dd0892) (w 0x16240c081c102d6 0x24fc40e808a82d7 0x87c01f854b0e0a 0x1cfc4c983d707a6)) (q (w 0x40c05581810382 0xfe05581a102d6 0x22e2a783cb0989 0x2ae4048185093d) (w 0x1d820b5c2f50995 0x54255418589ea 0x64c23b41a18026 0x786270803e835b))) (q (q (w 0xc92115c4330db1 0x1f44bf82e70832 0x1bfc19bc49707e6 0x8ac38084d909ce) (w 0x78601f818103c2 0x57c115c4e10e01 0x57e01f81e10236 0xfc0f0c4e70dfd)) (q (w 0x100c0d6822a8807 0xfe0af803f0302 0xdb419a85af0871 0x1f42d283bd064a) (w 0x57e173857907e6 0x6062408a0710bd 0x11dc19b81930865 0x4144188364835b)))))))) (q (q (q (q (q (q (q (w 0x8cc01f871d007e 0x742119c03f0daa 0x191c0fd868914fe 0x151419e80650d62) (w 0x19628b8239109a 0xfc1b281030559 0xcde1d287fa83a3 0x8cc27081d10209)) (q (w 0xfbc20241058dc2 0xd9443586fe83a3 0x414370803f03a2 0xca4023831e83a3) (w 0x100e22085988467 0x145c29f837b090e 0xb9c1e686d0880b 0x14ac19a4419885e))) (q (q (w 0xfbc17383bd012e 0x15ac2bc85b70a1a 0x1c1204bc42f1286 0x16dc27c8097080a) (w 0x15ac1f784e10af2 0x122204bc42f1286 0x93c36283930806 0x106404b836500ca)) (q (w 0x126c270803f0b42 0x4140e8842f07de 0x1bf2032c7010dc2 0x16243684097807e) (w 0xa9c2e4822c820b 0x209c1e783cb03a3 0xd9428b82d30f6a 0x1d7c157830e845b)))) (q (q (q (w 0xfc37e842f0af2 0xfc08c86fc854f 0x14ac2b682b88233 0x46438282d30882) (w 0xfc37e842f0af2 0xd5437f8495045a 0x2132082c03f020a 0xe7c4f5411983e2)) (q (w 0x1b5427a815e845b 0x57e0328105007e 0xae640b82890995 0xef42b781330639) (w 0xfbc17384f51286 0x1940af842f0af2 0x15bc0c2415f820a 0xa9a0c2c1931286))) (q (q (w 0xfc1b2870505ce 0x130404581d0854f 0xa3c28b82b90eea 0xa9c0818259145e) (w 0x6160c286ea8117 0x228c40b85cb07ad 0x22c0c242a78206 0x4140af8097085e)) (q (w 0x196380822b00ca 0x96032803f0049 0xfe2df885d04fd 0x22e35581bd0579) (w 0xfa082c34f0b7d 0x15bc1d282e30116 0x24c42b2856b0ae6 0xfbc217857910a6))))) (q (q (q (q (w 0x25c012806501ea 0x22e059837e807f 0x57e0ce82f1096d 0x344d0830d063d) (w 0xfbc49683bd01c6 0x940ce8097085e 0x13bc25781ad0a1e 0xfc24c847705ce)) (q (w 0x1932012c57900ca 0xfa41ec403f8be6 0x10542d6406588ba 0x38e2ae83d8812f) (w 0x15020c2c1a51501 0xa3a0d6c4fb09d2 0x31406581850282 0x9437d41bd84b2))) (q (q (w 0xaf6019812a8573 0x116c1f4830307b1 0xf642b784d685a7 0x155c07142f18b0e) (w 0xc0e088813c81c7 0x174a032c58500c9 0xcda187c44b0a3a 0x44092431d8852)) (q (w 0xcc45b40118252 0xcde49481250256 0x16f42df85970bc9 0x99e1598266869f) (w 0x20121b2c4f90b61 0xee41da8033002a 0x13221bfc1250256 0x234c0948035006e)))) (q (q (q (w 0x159c2b983d8877b 0x100e00386fa879f 0xcd2202c38110f5 0x7d40e544198f9a) (w 0x144a04ec17b013a 0xd1450f417b85ca 0x10e63ae8450885f 0x128c1df840b0b61)) (q (w 0x10d44b6443d85b2 0xdcc1bb89b2886b 0xa521b9c16d0b0a 0x2ab2243c1391552) (w 0xe6c1da44978192 0x12be32c82b6893f 0x94226bc42d105d 0x107c53b403f807e))) (q (q (w 0x131c48c84c4883f 0x13a62078904898b 0x122a295c4150fe1 0x70414c455d8842) (w 0x15b634b841a8533 0x15d61f581110f51 0x17d22bcc5010b51 0x201a2c4c0c7019a)) (q (w 0x19d426245af8b16 0x16662718598898b 0x114a2dbc0c31075 0x60c0c5445389f6) (w 0x17ca0c5c80f0566 0x29740c3862d02ae 0x12542d8858f003a 0x1322dec8071182)))))) (q (q (q (q (q (w 0x115c026445b88b6 0x16fe4de87c4809b 0x156c2b4834d0209 0xd360778938820b) (w 0x142a2eec0c50bd9 0x202c360450b80d2 0x17e620b84848bc3 0x322fec66905bd)) (q (w 0xcd2301c115022e 0x243a302c43b0852 0x612303c3a70b02 0x99c06280cb0562) (w 0x96414787730f8e 0x56415481608c13 0x5860fc828c82b3 0xf020fcc457131d))) (q (q (w 0x10c454842a98852 0x102c37683c08c1b 0x39409b4611875e 0x79628e81e48c37) (w 0x244a262c4c50c89 0x13040e8461f8c06 0x25120e8ca130796 0x7c627f884d03e2)) (q (w 0x1d921e5c24f147d 0xf1227fc2cd059e 0xc6c1df43c581c2 0x188624a86c68637) (w 0x134a313c8b11239 0xc2424c84ef046e 0x8de29785330b0e 0x2952297c0750dcd)))) (q (q (q (w 0xc441ef4533819a 0xb9c1d383c487bf 0x3cc26a43a78afa 0x18be21d88f8878b) (w 0x23e2255c1f70955 0x2b2317c62f0f0a 0x32c2ee408f811e 0x32c0098772815b)) (q (w 0x83c13f45dd9012 0x83e2bf81990962 0x3231ec7bd0019 0xb231ec63d033a) (w 0x3b4006463f81e2 0x99400640dd81ba 0x9dc2bf819d04f6 0xa34027828e81db))) (q (q (w 0x14ce29983b8809f 0x191e2af82270ee1 0x57a099c5770265 0xea4026415f8afe) (w 0xdce2398372809b 0x272326c4e514f9 0x138c156409d89be 0x121e1f68486855b)) (q (w 0xc9a1dec4dd0779 0x1caa26fc07d07ea 0x33c37a44e389c2 0x71c25e46598db6) (w 0x33c12c828f0ee6 0x5620e3c103000e 0x562331c97d1436 0xfe400340298052))))) (q (q (q (q (w 0x1564296874c82b3 0x199e115800687f3 0x7c0c783f91275 0x198c014866703c2) (w 0x1e6c20583890726 0xbd422083b309be 0x4b44cc873305b2 0xe5c11a828301f2)) (q (w 0xfd4040800709b2 0xa60ac808d00fa 0xb64192830d0455 0x3640728793001a) (w 0x1c26c80290186 0xa60ac807d07ea 0x1b42046c135041d 0x8ac01484bb038e))) (q (q (w 0x78400340e5800e 0x31c0468512825b 0x12c417280c3019a 0x15fc0c981530542) (w 0x136425d84990dd6 0x4b40728159000e 0x236003822b0102 0x144c061840b1435)) (q (w 0xb6417287930766 0x15fc0c981530962 0x236081808c826b 0x108c36784990269) (w 0x20400384d9072e 0x4b407281590052 0x50c24e4029811a 0x299c0fd87c6811b)))) (q (q (q (w 0x106c3ed40e58566 0x4b6321869102ce 0x4d62c683fb0b59 0x1be40a9c0290df5) (w 0x71e45481ca82b3 0x72e27782eb0969 0x1db2107c29d11c1 0x8d62c3849909de)) (q (w 0x1c32141c0e112f5 0xa7638b8081004a 0x15e2150c361158d 0xd743b842e5867e) (w 0x89c265430d86be 0x11642ae435f843e 0xe4e03a861a8713 0x24021fcc4311299))) (q (q (w 0x109420443fb886a 0x10844a1414d829a 0x130c3ba4409874a 0x4441f689068847) (w 0x1d6224ec471084b 0x2642210c3a50842 0xc9a261c11307da 0x137446044df860e)) (q (w 0x266c30a810889bb 0x154c1cc839b0662 0xcc443685f88213 0x157654484470886) (w 0x16362848a5d14cd 0x26c22fcc4490c8d 0x190c3ca4615878a 0xbbe17783be8c87))))))) (q (q (q (q (q (q (w 0x179a2c4c5890c91 0xfbc1fc46478b2e 0x11fc19e85a887f3 0x23f4264433d882e) (w 0x154c1ca854f051e 0x198e0d182348993 0x186a232c4650c19 0x44430f829500e6)) (q (w 0xfa41fd435786ae 0x15140fa803e87f7 0x40c149403f8a7e 0x49c050812483eb) (w 0x6960d281c68143 0x136026845b0669 0x35a0e3c3111041 0x6c32142938cda))) (q (q (w 0xa0629282808623 0x266a22dc4291019 0x1d4230dc737127e 0x33c4db466781e6) (w 0x19ae4b5800c8cd3 0x3020a6c4590299 0x3840a4815d0ace 0x242430240c1822a)) (q (w 0x34333894d0aae 0xf9c1d180b50182 0x6c41b182288183 0x57616782210a46) (w 0x6c41b1c8830451 0x116616782210a46 0x119c0a7c14f0eed 0x290c16844678b3a)))) (q (q (q (w 0x19fc10b86610196 0x152c1ce82f7067a 0x28bc1e9822d07ae 0x964081828f0362) (w 0x148e1588866873b 0x18222b3c2d1082e 0x10c4245460982fe 0x83c10f82488cc3)) (q (w 0x1782146c28f051a 0x14141df45e18816 0x4da282c40b0b4e 0x1e12333c3930dce) (w 0xfd4077842d885a 0x36c261800c8ce3 0x229419b40db925e 0x97612e8a4e866f))) (q (q (w 0x262a261c0cf0be1 0x10b22f8c4f905b2 0x7ec13a442d87de 0x19de1598a6704eb) (w 0x20aa33dc90107c5 0x32c537467d882e 0x199406185048d13 0x32282c17f0ffa)) (q (w 0xf7a332c94d0506 0x178408743df822e 0x178616b855c821f 0x1c0a010c0210dd5) (w 0x872345c081136e 0x1814177421d8886 0x1406a42ef866a 0x13441a38326800b))))) (q (q (q (q (w 0xe9415440d5864a 0xc1618283ac8553 0x13ec3f9843d0f95 0x116022884a868f) (w 0x24321d6c8850905 0x12c06a443d9342 0x20437d40438086 0x26453b404b8df2)) (q (w 0x14ca04cc7ff1166 0x5043a140d5926e 0x13460de86448887 0x1a3612c82670402) (w 0x137a141c4310505 0x73226fc3351342 0x146c12841cd85d2 0x272229fc53f0a8e))) (q (q (w 0x6cc2c4468f8ab2 0x1de437545898362 0x1a4e4cd855e8d23 0xa9a34aca1f0b5d) (w 0x40c28b881d03a2 0x113c167812c83a3 0x1dc43bf8a83152e 0xdfa11cc58b0472)) (q (w 0xa5409f42a7819e 0x3d607a86ea827f 0x6da073c0e70dd5 0x1baa34bc7390ad6) (w 0x9410a426584ca 0x1a6e08988dc842b 0x1baa160c2c10dd5 0x9e4375418d831a)))) (q (q (q (w 0x9f613e86ea84f3 0x1baa0cbc1970dd5 0x3bc375427b84f6 0x9fe13f86ea81df) (w 0x1baa13bc2770dd5 0x3ac37540f181e2 0x15ee2bd86ea81d7 0x1baa2c0c5810dd5)) (q (w 0x644375457f8afe 0x98e13186ea8323 0x1baa15dc2bb0dd5 0x66437541938326) (w 0x6760ce86ea8333 0xa5a34ec7530dd5 0x9a414a429784d2 0x1a863cb86ea852b))) (q (q (w 0x1baa351c7f50dd5 0x21043754207840e 0x1a9e44586ea8d4b 0x1baa354c7410dd5) (w 0x25e437546ab9192 0x3de07b86ea8d5b 0x1baa05bc0b70dd5 0x1543754087810e)) (q (w 0x4c609886ea80ab 0x1baa1b5c36b0dd5 0xb0c375412f825e 0x57e0af86ea8587) (w 0x121a219c2690865 0xd34375448784d2 0x181e30386ea869b 0x1baa32cc2690cb1)))))) (q (q (q (q (q (w 0x18f4375463f8c7e 0x37e06f86ea8c7b 0x1baa076c0ed0dd5 0x36c37544218842) (w 0xd5e134835681b7 0x1baa338c6710dd5 0x9a409f46af9142 0xb743d689de827f)) (q (w 0x1ace07f8ade84d3 0x10e20e5c4990395 0x162c2e7855f06ce 0x1ae60a081268d6b) (w 0x29b235dc43b0669 0x1b0612c828f091e 0x1b021d8c0cb0761 0x5f40bc87d5059a))) (q (q (w 0x1b06541891e82f3 0x13ec5128a870d29 0x1f6454746958b16 0x28942a08a870536) (w 0x2a5c3b8877f14ce 0x191c2ed46cf8b16 0x21a2edc5830bbe 0x23c2323c6a3103e)) (q (w 0xaec13f46d587d2 0x1a9c33542bb84c6 0x18f42b783c28daf 0xc7c194804701ee) (w 0x11c453040478c0e 0xbc401185de81ef 0xf6c4a7852709e6 0x161c1ec856f0ad6)))) (q (q (q (w 0xf9c39c40238612 0x253426a42f18746 0xe3e1c783e48653 0x3841f4894d0cd5) (w 0x14b422b833481c3 0x15641df82e9001a 0xf042ab804d05a6 0xfa41c783a301c2)) (q (w 0x2ec1eb404d8862 0x7d450940bb9326 0x13840e840e18356 0x7c121815a83a3) (w 0x12f402780c3005e 0x19043b2863904b2 0xcec157854303e6 0x4b43ed8a670816))) (q (q (w 0x172c227844d02ce 0x12b405d82cf059a 0x168437184d90d7a 0x744386810308ea) (w 0x2ea00fc7070b16 0x2ee08184ad0b96 0x26d411c412d89e6 0x230c34a83d282b7)) (q (w 0x1d942c681f70a9e 0x1b2430485af041e 0x40c2d084ef0e16 0x4b437180bb0a3e) (w 0x162c0e8870d02b6 0x87451987de8473 0x6a411c8449067a 0x14740fa812d0dc6))))) (q (q (q (q (w 0x744386810302b6 0x7c384412d8b16 0x4b426c84ed099e 0x162c38381d10e1a) (w 0x4b60408702803f 0x5320d4c23711a1 0x117c1ab41d18752 0x444243423987d6)) (q (w 0xa3c31386128487 0x42219dc5530736 0x4261da83b90682 0xd0616280e704f5) (w 0x1f5219dc54f0675 0x1514113c223044e 0x10aa1abc4ed048a 0x16d4289438f84ca))) (q (q (w 0x42e074810a8737 0x66c25b82110059 0xc1c06e813e805b 0x14bc2d282e70642) (w 0x9fa0cdc3f312fe 0x66c0ce815f0736 0x37400685a3005a 0x15cc2be8333060e)) (q (w 0x14bc1f983210ade 0xe9435d82e712fe 0xcd2016c2e7079a 0xfcc09f40dd86da) (w 0xf344bf83bb0a5e 0xd2c06e413f85ce 0x15f427a876b064a 0xe942b783f305ce)))) (q (q (q (w 0x376016897f0a5e 0x215c3c6413f827e 0x57e372871f0e46 0xdec0af8a690e09) (w 0x179a0afc6fb0816 0x57c2ea86fb004a 0xdb41b7832509de 0xd2419a83710716)) (q (w 0x268406e813f0d5a 0xe941d1852f005a 0x25fc17385650ad6 0xcd2016c10b07e6) (w 0x108c25c40dd874a 0x112408189fb0fbe 0x1394070410b8196 0xd9425940e18206))) (q (q (w 0xbdc40a83d0827f 0x17820afc4470a32 0x11243ba40118022 0x8460cc827e8337) (w 0x245217bc2270b9d 0x16740e843078876 0x33c57784c283a3 0xa440d787648643)) (q (w 0x1d0a0d7c0ff041e 0x9fa107c7d50076 0x268416443338fd2 0x9a21a5c20d0593) (w 0x7fc255426981a2 0xdb62d383b886cb 0x132a1b7c9a10921 0xd4c2dd439b91de))))))))) (q (q (q (q (q (q (q (q (w 0xb3c17b43538b72 0x3ec07f85e885ef 0x28e401a804e874b 0x18b431b83a51006) (w 0x3942ca404f814a 0xc2403240a5859e 0x13e12c804e8777 0x9ea0f1c1e30dc1)) (q (w 0x1b8213dc55b0ae2 0x110453841938326 0x3ac03a813a8783 0x1ae03586e08277) (w 0x320efc1df0dc1 0x3c413f43c39312 0xa6e14d88e2879b 0x4ac07d80ff1419))) (q (q (w 0xb3c04d43d1824a 0xc5e280831687af 0xa0a045c0190115 0xb9426e428387de) (w 0x136c2d942e58a0e 0x108e334812c87cb 0x135a079c0f305dd 0x160435742ef87de)) (q (w 0x8e23680228857 0x36a1a0c57b0681 0x14ec09640db87da 0x115e2c28696889b) (w 0xef2236c5810c21 0x141408743bd892a 0x95612a86e0821f 0x1b820c6c18d0dc1)))) (q (q (q (w 0x13d4370449189e2 0x12b627986e08957 0x1b82129c2530dc1 0x1ec37041d983b2) (w 0x1f603e86e080f7 0x1b82039c0730dc1 0x1bc370406780ce 0x6460c886e080df)) (q (w 0x1b820dcc1b90dc1 0x63c37041bb8376 0x6560ca86e0831f 0x1b8203bc0770dc1) (w 0x76c37041d383a6 0x7760ee86e083b7 0x13da0cfc1c1033d 0x70414a44b78382))) (q (q (w 0x56e003815a8383 0xa561f489a1063d 0x133e2bf81930969 0x13561f6807d0649) (w 0x135e37f802d0df1 0x218a0a5c2270295 0x33c19084a306da 0x7e00f870e8643)) (q (w 0x32c093801304e5 0xb5429485da86db 0x58c160807e8947 0x21a03fc0f1017a) (w 0xc541ee4163836e 0x70403e431587c6 0x73209cc139026e 0x1c1a004c00907e6))))) (q (q (q (q (w 0x130440141cd88be 0x13062a781031292 0x13c61e484330539 0x43a279c0190311) (w 0x2434006410f89f6 0x126411b8371008a 0xc242c388d109de 0xdc6302894c808b)) (q (w 0xdc4492842908cd 0x13ac087442985e2 0x13ae145834e88cf 0x30c06789b10e11) (w 0x154445e887489eb 0x6ac53e88890a2a 0x12640ca87bc89ef 0x1f409e45058922))) (q (q (w 0x14b64c48044827b 0x3ae075819104ed 0x1e42297c3ab0eed 0x6b612281ad0446) (w 0x6e00e801b0ee5 0x13ec0c58a8d0cbd 0xf541b083d28317 0x19e03380a88447)) (q (w 0x2a62848183094d 0x60e1c484630669 0x19821c4c4610669 0x95410943d587de) (w 0x12c2109c18f0106 0x63e2bb850f031e 0x1ae03580730019 0x1ce102820b03c5)))) (q (q (q (w 0x2aaa102c4030df1 0xd843ab420b83e6 0x11861fe8ac48807 0x130c29585f10771) (w 0xcd2231c415019e 0x23c05780850122 0x153c3138936810b 0x23e19085010036)) (q (w 0xd4408889950271 0x3e409c409187da 0xd4607c89ca815f 0x242c1b384030311) (w 0xb5c49987e30c5a 0xcc07d83d1074a 0x33c09581250bba 0xb5e2e087ed03ee))) (q (q (w 0x1f5412a81a303b5 0xa320edc2cb017a 0xd462d0859706a2 0x28c41dc849f011d) (w 0xd4438184150fe2 0x5bc362807b03b6 0x33c380825905ae 0x11c43f681770b82)) (q (w 0xa5c2c286d10456 0xb22047c0910dfa 0xe5416941db83a2 0x76c2058adb076a) (w 0x1b44067858503b7 0x121a047c08f0122 0x23c37c40918186 0x1c042708204811f)))))) (q (q (q (q (q (w 0x143c109408f811e 0x21c0db83348427 0xb1412b82130f9a 0x14ba169c5970b0a) (w 0x44407b87490276 0xc2c4b140f787da 0x9e413b857301be 0xf8c0a7867a8277)) (q (w 0x5420583b7072a 0x4ac1e8837f001e 0x3c286834e801f 0x4941bf80f90816) (w 0x543ee88b8801f 0x30c09583d1001e 0x45c18a400f84fe 0x5626782c3001a))) (q (q (w 0x12ac2b8857304ca 0x64c2bd800e829f 0xffc05e400f829e 0x5205ec5d90476) (w 0x1a9c05e85690ad6 0x1ec23884ab0b0a 0x13e40db84ea802b 0x5dc0c68945010e)) (q (w 0x2f6162857b0b2e 0x24040c880890c7d 0x3da044c3230eee 0xd3a07bc6d10d22) (w 0x103422a83670632 0xe143f1814f8816 0x2e4457800f1266 0x1bf4162857b000e)))) (q (q (q (w 0x5bc16986c4801f 0x165c2c285c3001e 0x684030400f8dfa 0x180444784f90fc6) (w 0x1034485834f08aa 0xb142bd80070816 0x2220d0c6fd0172 0x1ec044c92103b2)) (q (w 0x14cc362837b05b2 0x4ec0d08933090a 0x22bc3e686a7017a 0x170c05c83bd1172) (w 0x1bf4162857b0b0a 0x68600786ff092a 0x37c2a3824100cd 0xd3c1b484f91382))) (q (q (w 0x19e2bd840b08fa 0x249c1bd82d90111 0xcc422a863508fe 0xdca044c6a700f6) (w 0x5cc165828b0c06 0xb6406186a900aa 0x15ec1cc8899076a 0x27ba02ac16f0d8a)) (q (w 0x100c23f417385b6 0x5cc044837d0a32 0x4ec033892900aa 0x22bc03d87cd017a) (w 0x12540d0816f0d8a 0x3dc162800f0dfe 0x170c38185970af6 0x1bf43808585000e))))) (q (q (q (q (w 0x1b1400a86fe800f 0x16f2007c4151266 0x3dc007884909f6 0x1c2d084150bce) (w 0x81404786fd0e02 0xb642b88332800f 0x13e42bf84b30962 0x115c351827e801f)) (q (w 0xcd40c880e3079e 0x74436b80df07f6 0xfa422e843512d6 0x8ac1028007011e) (w 0x1fdc16c813e800f 0x1e00386f8802b 0x21642a482f9126d 0x239c2d885ad0a02))) (q (q (w 0x3a02ac415133e 0xacc117400f855e 0x19e10087731486 0x2e4241814f0909) (w 0x135417583c28113 0x8d40dd8309095a 0x340ca81ca811f 0xcd40f683a90fa6)) (q (w 0x12b40998577031e 0x8d40dc81bb0932 0x8c3cd8334817b 0x12b403e83ed124a) (w 0x2f438140238612 0x160c24c8463129e 0x180a071c6d1095a 0x12b40ef833900ee)))) (q (q (q (w 0xc8415b40f78612 0x89c10c86550a82 0x200c4f288510282 0x277c07b81a30faa) (w 0x22bc07181e10dfe 0x17043b981f702ee 0x33c2e1829704b2 0x1c37e80230da2)) (q (w 0x5c414380a28047 0xe041a180630442 0x17ec15886490172 0x28842fa89370c4a) (w 0x1a2c06484970bd2 0x34c1d985310036 0x118c20a839704b2 0x1bec27381e10e06))) (q (q (w 0x8c37e82050096 0x32011c007095a 0x211c21e83ab0086 0xfa410683090776) (w 0x12b4011815900c7 0x279415b4023800e 0x14aa05cc6550346 0x12b403140e3819e)) (q (w 0x74c0e3800c80c7 0x3ac13d8263031a 0x39c1a0812f0262 0x8c003878b058a) (w 0x7b429484cc81ef 0x9ec131818d001a 0xd04097813101d6 0x1e2c2c182c501ce))))))) (q (q (q (q (q (q (w 0x8c003870301ee 0x12644a780bc81d7 0x191a07bc4ad0b06 0x14a414581bb01be) (w 0x160c4aa894f09a6 0x1cd2097c309095a 0x12c425a84f905b2 0x4c624c81930afe)) (q (w 0x4fe1c583910831 0x12a417981770799 0x4fc19182d9020a 0x1ec09785710926) (w 0x3dc2bd8309095a 0x41601182c5000e 0x1be03780770019 0x1de04182550161))) (q (q (w 0x1b140b783850111 0x1bfc0f082c5020a 0x3ac1e485c30da2 0x1c07b80230af6) (w 0x4c2058c7030dfa 0x18c432a40eb8922 0x163c52e8a5b056a 0x201c25085b10a56)) (q (w 0x78442485f709f6 0x1c20a80eb0dfe 0x2c637e80b10046 0x3de058812d0df5) (w 0x105410280eb03c1 0x2c4011800701ee 0x18c00340238dfa 0x1be401181590046)))) (q (q (q (w 0x16b44a081ee8047 0x1494094854b08f2 0x87c5048a4b01a6 0x18e06580c51006) (w 0xb540498253047d 0x272a049c5290372 0xfc416580f9115e 0x165c2e18701146a)) (q (w 0x8c04086fb0b0a 0x214413681a48163 0x1054133892b1462 0x15ac17a84f681ef) (w 0x4162c283dd07b6 0xfc407c83ed08e2 0x3fc558412f89da 0x1b6c32c83b101f6))) (q (q (w 0x170c26480f704b2 0x276c1f8858504b2 0x11c451a82cb0356 0x8c27680b1025e) (w 0x4be280893681ef 0x127a07bc0f70e01 0x5f419d40c98192 0x4c60d587731462)) (q (w 0x15401e835f10a1 0xc4c09880d10c26 0x28d412c826714ca 0x13b420a80c907e2) (w 0x3fc09783b880ab 0x15406780e30762 0x105453283f10192 0x96407b87030e2e))))) (q (q (q (q (w 0x2c401185c30626 0xfa408240558dfa 0x15422e83f101f2 0x1bec380802309ca) (w 0x127402ac0550052 0x38e0e287728163 0x25a07bc20b10a1 0xcd204bc2b10b1e)) (q (w 0x1bfc3e6830504ae 0x33c15588e50d8a 0x2c401180550da2 0x484153412f8e06) (w 0xe041c2803300be 0x9141ab81cf06fa 0x6143ea88030cbe 0x105404b82670192))) (q (q (w 0x96427685c3025e 0xce37e80231422 0x2c436880cf03b5 0xce01980550b06) (w 0x15624c84ef0265 0x8c18980330df5 0x4441f681048067 0x13b42e18701115e)) (q (w 0x170c45784250046 0x142c038800c812f 0x1c60438083028e 0x1b1412b8335036e) (w 0x1a9c3e6837b070a 0x13b42c285c30112 0xf24010857b0b2e 0x20e01982c50046)))) (q (q (q (w 0xcd40db838b00e1 0x1a9c3e6859704ae 0x1614041816f0d8a 0x25c36883c90042) (w 0x1c637e80330046 0x20e006877712c5 0x48c14782611561 0xbec02d80570242)) (q (w 0x1c438140578356 0x27dc51389f080e3 0xbec29c8afa8113 0xf401b8a15051e) (w 0x1324518866d0112 0x1c042f381ab0ca6 0x13b42c280330236 0x1c420a85a10046))) (q (q (w 0x2742c7823c806f 0x2263e4880713aa 0x2cc01e811f00bd 0x14f450a8a7d05f6) (w 0x19b40448a5f0a6e 0x6ac2648a310766 0xe141c0841509da 0x31c24d80d480bf)) (q (w 0x841bf88b30ffe 0xd741c0805f0db2 0x16141e48481090a 0x14e43c0405f882a) (w 0x474122824b142a 0x6ac2648a3100ae 0x1c0436880210936 0x105427685850792)))))) (q (q (q (q (q (w 0xcc038803700be 0x127401bc4710046 0x1a8c0cc813a80af 0x842bf84a3010e) (w 0xf2401186d10532 0xcc01b80570b0a 0x84201bc6fd08e2 0x19202bc57f0582)) (q (w 0x11742b5859d07f6 0xcd40cb816280bf 0x161414c81d10dae 0xcc1f4843500be) (w 0x25c01b845d0046 0xde06f80ec8067 0x8c18980330df5 0x1a9c1f686668047))) (q (q (w 0x8c37c403381ce 0x47c31688c48047 0x15e202fc66d074a 0x4410b854d08f2) (w 0x27ec4f9828f00b6 0x6ac55182fb0a22 0x1962768103043a 0xa44147825f0cbd)) (q (w 0x984059828e80e3 0x25e12c82668113 0x2762d681ff0b51 0x9a058c6b90c89) (w 0x1212013c3550c0a 0x1e8448040b3875a 0xf9c1b884290eee 0x3561f383d905e2)))) (q (q (q (w 0x35206fc1411005 0x35601183a30b0a 0x352073c29906d5 0xca418d40d588e2) (w 0xc9418f80430692 0xb8c1f3830911ba 0x1dcc12482008087 0xb3c11385d281db)) (q (w 0x47e14d8aa0820b 0x486138824d04e5 0x532097c2c70425 0x4c61d481f90ac2) (w 0x4ce37e84150e05 0x91c2a2413b8df2 0x51e28f81e4827f 0xb3c1108a0306c5))) (q (q (w 0x58e0ab84c4829f 0x5c615882b30c89 0x21b418b41738282 0x190a0bec44511e6) (w 0x9640fe4185803a 0x15641e3418d8206 0x6464d08464831f 0xfda0cac25d123d)) (q (w 0x87410b419782de 0x96408187df06da 0x1c8a0ccc449045a 0x1ff20d0c7110846) (w 0x5344d041a584b6 0x42e08584bc836f 0x18e40f481b513c9 0x3ec32885ed056e))))) (q (q (q (q (w 0x6e60fb828d074a 0x37e3228a9301bd 0x53e12c8227029d 0x105c2078a250cfd) (w 0xac42d784fb0c92 0x50430c41bb8b16 0xa942228743028a 0x642c98a71059a)) (q (w 0x96413880c50f8e 0x247c0fd8118828b 0x1f1c1388019018a 0x7cc1c3411984b2) (w 0x5f60be883e838f 0x72e28e844b0b99 0x320e7c1450d19 0xa7439540f381e6))) (q (q (w 0x290c2db852283a3 0x191432f844283a7 0x76612c85230a62 0x9c2058ca430161) (w 0x35438b41db850a 0x35438c41df8e5a 0x10bc29141e58e5e 0x35437d41ef951a)) (q (w 0x35439141f38e0a 0xac40a241f98e26 0x1dcc1468200828b 0x76a0fdc2590206) (w 0x11420edc2b304ea 0x7dc3b941fd8b22 0x13cc10041f78402 0x47402041ff8f8e)))) (q (q (q (w 0xe04358420b8246 0x53c2c8844b0a82 0x147c17b81051106 0x48410781b8820b) (w 0x9643b9820113be 0x1f541078a088243 0x29ac4368546829f 0x280446a8546841f)) (q (w 0x12942a784068423 0xb7c108853708fa 0x1f8c128820f065a 0x19bc28e85cb0b8e) (w 0x83e320864f0c96 0x101401f88f310e5 0xd4094820f032e 0x5043e381431006))) (q (q (w 0x191406f8aa10c3a 0x53c166864b0c92 0x48406780cb018a 0x14e4051403f84b2) (w 0xaf409240a38a6e 0x49646a826e8243 0x4fa0a1c5510391 0xadc138413f870a)) (q (w 0x1eac33f854d0cae 0x53e0f4830f0136 0x15442e6847b0155 0x182055c9df0a9a) (w 0x11ec2ff812b0242 0x12bc436406191ea 0x17342a6859104e2 0x8642a280ab00c2)))))))) (q (q (q (q (q (q (q (w 0x4fc20281e9029e 0xe411440618a3e 0xc411440398076 0x14f401c8129006a) (w 0x86c02040318166 0x47423d8a030a8a 0x19d417e80310246 0xcc434084a5097e)) (q (w 0x1eac2e983110a92 0x147c202830f0136 0x82c0c04031819e 0xadc17e81250b92) (w 0x12fc33a86830286 0xcc434083110cae 0x21c406280cf0cfe 0x8642a0854506fa))) (q (q (w 0x184018821f044a 0xc628f81e9080a 0xe638d87a70e21 0x234428a811f0401) (w 0xee0f986fb0e02 0x7cc01d803f0dfd 0x33c3d386f88077 0x1bec01d803f8186)) (q (w 0xeac037403b8e06 0x268422f83d9064e 0x12b42c383e9041a 0xc408240418612) (w 0x7cc02086fd0076 0x1c52018c7010df6 0x3201dc72901aa 0x23e2030c505074e)))) (q (q (q (w 0x186a04dc89112ca 0xedc1dc841308f2 0x13c00d85dd1132 0x139c37c80ab819e) (w 0x224438740b38136 0x234411b83750156 0x35427380b30d6e 0x11a402183348167)) (q (w 0xc2021c89108de 0x2a82059c7010166 0xe541eb83e30782 0xdb41db80f90a96) (w 0x33c2e0804f0036 0x161c12c809b0df2 0x1dba027c4e70612 0x1441ca8a3901f2))) (q (q (w 0x33c16c86d5076e 0x83437c82951342 0x13c39083e9009a 0x1c04059830909b2) (w 0x11bc33d404f8062 0xedc05e8055072a 0x6e4134801b0076 0x5843e680f901fe)) (q (w 0x1c4406785c10fda 0xc426c82590086 0x77c2c380d503ca 0x1c0a018c6fb009e) (w 0x642018c03109e2 0x1e9c386404f863a 0x1cac0fb80c3019e 0x10e256804280a3))))) (q (q (q (q (w 0x1440fb80cf0df2 0x10cc37d40318062 0x1c0c018805183a2 0x8d40d181788063) (w 0x29c44308ab080ab 0xa3455080f901f6 0x1acc13880550e16 0xc242c388e50ee6)) (q (w 0x26c12c83b1091e 0x15406786f880ab 0x15601887010136 0x3e401c81611489) (w 0xf2412c83af11ba 0x2e411a403981aa 0x2394146803b0282 0x1c4406785c10fda))) (q (q (w 0xf2406a83b10072 0xc4380805504b2 0xe401f81f68073 0xee237846a8073) (w 0x6a41bb846f02d9 0x11a4079403f91a2 0xf9c1ef8909022a 0x161c1d188dd1122)) (q (w 0x5e4331872680ab 0x1c3c06787ed11ca 0x1cac1e481e500aa 0x11da018c0390062) (w 0xe14053403982ee 0x15602e816f049e 0x27a2018c03100a1 0x146081880301c6)))) (q (q (q (w 0x47a018c0310e05 0x145c5418119038e 0xc4270825902ba 0x29e10a81f30137) (w 0xb22059c4f50e39 0x60a05cc4370f9a 0x178c1f783d505de 0x14fc1358932817b)) (q (w 0x79c0ff84fd09ba 0xcc406282d101ee 0x28bc552815f10da 0x193c25f821d0982) (w 0x17d431980ad0cb6 0x2a8c12c810306da 0x138c0f281fb018a 0x29c018809b0976))) (q (q (w 0x38c027872081c7 0x29c04d872f0046 0x34034808481c7 0x1074071406982ca) (w 0x29c04d81e50062 0x1dc429b87da8063 0x1a0c1d0840f1402 0x62434280030aaa)) (q (w 0x5c40f581bb0c62 0x1dcc12c86771486 0x2162c582f70402 0x2c40a080351005) (w 0x8040b88a4301be 0x9c01d86ca806b 0x256c3ea88dd0596 0x1364549816f01f2)))))) (q (q (q (q (q (w 0x42ee836d13be 0x290c1d78035010a 0x162c17b82590cee 0x9e3b981770062) (w 0x19dc04281bb0155 0xee2c582f70402 0x1af4386803f003d 0x3e43ea80ab0596)) (q (w 0xdb401d89df1526 0xbdc01380350002 0x162c2e185a104b2 0x9e01886771486) (w 0xee1f3862f0181 0x1be401380c30df6 0x9e0858027019e 0x40c031403f83e6))) (q (q (w 0xfc12c84bd145e 0x1c42013c031004e 0x1bc0ee403f8046 0x1924270817c80c7) (w 0x39412c84590c96 0x2572042c1f3028a 0x214018409b8956 0xcf40cc4085804e)) (q (w 0x1cea053c58b0892 0x111c23c84170d12 0xdb410e839d03b2 0x200c0d881b304b2) (w 0x9c04280a70206 0xbdc01a40278062 0xc401ac1db0b16 0x10f430f40858bba)))) (q (q (q (w 0x21604281f2814f 0x1dc457580a30fb5 0x1a0c1d0832f07fa 0x6d42aa81750faa) (w 0x1a1c30586290c76 0xc0008013002e 0x192c324864503d6 0x1dcc17b803513be)) (q (w 0x290c0ed858b04b2 0x52402480628007 0xb2c120816902da 0x150c22084d9013e) (w 0x24fc51281750faa 0x51c2d38359061a 0x18a431d81b501f2 0xdb41dc83b71446))) (q (q (w 0x5dc32486450002 0xbdc01a801b0006 0x162c12c82010ee6 0xc40f98a4303b6) (w 0x1c32001c085004e 0x112009c717009a 0x10c384400b8016 0x29a00dc71f0e26)) (q (w 0x83418483e9039a 0x53419a4035809a 0x10b4208818f01ba 0x1c1c021c43107de) (w 0x6c00984ad006a 0xc06180cf004e 0x132c15082fe8007 0x41b686790512))))) (q (q (q (q (w 0x96422c8067014a 0x145c36784fb12de 0x4c41fd400189c2 0x600081f28027) (w 0x6e12c8a170d81 0x6a01ac04d0165 0x32c2c58517101e 0xc0188001018a)) (q (w 0x102c030400183e6 0xbc0b382e10fb6 0xafc06f844f02b6 0xbdc16684b90176) (w 0x1c242568a2f0206 0x12f406580cf0e3e 0x6da001c58b101e 0x102c1f78489031e))) (q (q (w 0x26a40b383950fb6 0xafc06f8441089e 0xbdc166801f0972 0x168412c8a2f0206) (w 0xc2c5880f0792 0x12f406580cf0186 0xe01880270002 0x624280856d0c65)) (q (w 0x203c0c687c70b56 0x7644d483fd0a96 0x200c10f8a090316 0xc12c8a2f0206) (w 0x12f406280cb019e 0xe01880270002 0x394166836d0329 0x28bc08184c1142e)))) (q (q (q (w 0x80200dc58b04b2 0x7ba00fc1db031a 0x1a64168841b0656 0x33c05684bf0cb6) (w 0x6c40ec8461003e 0x13041b688030366 0x6c12c8a2f0206 0x9c01880010006)) (q (w 0x1c0402086fa8003 0x6e02686f88007 0x8cc40e84ef0e2d 0x10c430686650882) (w 0xb9c204857d1342 0xfbc2c584670e2a 0x7e02680310002 0x68c0d582350e19))) (q (q (w 0x2864139870b02f2 0x4d435a402784b2 0x16b41a28a71059a 0xbe2c58a670d1a) (w 0xac4020c1bd02e1 0x39417b8027005e 0x9e23a858b0e0e 0xbe05881c502f1)) (q (w 0x284417b80458fda 0x162c01380cf03b6 0x7e0188001003e 0x76c508848f0089) (w 0x5cc1044027819e 0x11612c83b10c12 0x1060e781450081 0x394247802f0ee5))))))) (q (q (q (q (q (w 0x1c4a017c2590762 0x1140178041006a 0x1c2201ac0e5091e 0x6f40174027804e) (w 0x39401381450c8a 0x7c0008035091e 0xb34268401f8062 0x28bc028848f01ca)) (q (w 0x113c49f8ac8804f 0x4013801e805f 0x9e0f9801f8062 0x694065833f0bf9) (w 0x13ec229883702e2 0x13b4361817f035a 0x1060278728806b 0x10c42b180c300a1))) (q (q (w 0x13b41f7810f0082 0x9c014803f0002 0x682020c031003e 0x100403440458046) (w 0x1f1c01c87008093 0xebc01a86ff083a 0x9c00f8041008a 0x63201ac0310002)) (q (w 0x9c00f8035012e 0x636880310002 0x181419a85570ef5 0xf1423784690d9a) (w 0xf9c1d1803b0182 0x2e1f4800a803f 0x32013c87d14f9 0x434089806b0f76)))) (q (q (q (w 0x8e40004031827a 0xd637e87010df6 0x1bf401285c30179 0xf240ac80350073) (w 0x201dc0350dfa 0x13c37e404181d2 0xa401d803f0e0a 0xf0a01ac0350dfa)) (q (w 0xc2434d84d505d2 0x22c138403b895a 0x116000811b04de 0x16307863b0009) (w 0x11612c81070089 0x64000811b0501 0x13e12c827104de 0x87c02785671451))) (q (q (w 0x197402287431006 0x9bc1388019000a 0xd412c80010236 0x1040578160800b) (w 0xacc00083f304b2 0x9438183af000a 0x4e2002c4bb03e6 0x2a4c4c980f90ed2)) (q (w 0x1c0c02085f901ca 0x149401283af0002 0xd42248a7104b2 0x1bea002c4bb000a) (w 0x1600280010076 0x292200cc0230e09 0x1a2c06480d301a2 0x4ec37d83970bd6))))) (q (q (q (w 0x642c581cb0df2 0x1c0a00cc4750b42 0xd400c803b8096 0x90a00cc0050976) (w 0xfb4047807d0056 0x6425680010612 0x663808005800a 0x1d0c17481d30cbd)) (q (w 0xfcc09c80f90e9e 0x52c05480410002 0xebc1aa84d7092a 0x640028001005a) (w 0xae37d80250e06 0x19f4349861d0119 0xf8453880a50a42 0x17444da801901ca))) (w 0x112419e84490b16 0xac01c80198b16 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1245237),(1,123701903933480),(2,15502581800),(3,140203169316904),(4,70126184003809827041116293),(5,1144041314314887383),(7,574473395282612384192801513524),(8,309514329482348321241177407494),(9,8302034751048260313238),(10,70126146885093315647807548),(12,4686035998007800274984),(13,15101255764),(15,1761493),(16,8412152194057900466201),(17,2089172),(18,16980287575),(19,534855080792840692283134517271),(20,15100207189),(21,7896165798993633648680),(22,15369674905),(23,69827377684559),(24,972895729361297448),(25,118207768870964),(27,1031427681109983284),(29,14363033724),(31,14228111444),(32,14295408693),(33,15101239444),(35,70126147119328882568233012),(36,119858579783825),(37,16980295892),(38,15101255893),(42,436871705521168396),(43,1031422182813761588),(47,257521753235495515051299889173),(50,37782732329133341709508633),(55,9799016488),(56,567478844769222678),(57,8744801627218558124072),(59,936843839980765224),(61,9731907624),(62,10268778536),(63,1148522918474457140),(64,16979255381),(65,9076798001593969688708),(67,140199410892852),(68,2550308883),(72,968358042590945301),(73,1148544910317723688),(76,15091224628078475214873),(77,1062975420436348968),(78,68727664771117),(80,220690127113060369),(90,122060287959175),(91,6789068420596221313076),(92,16980386007),(93,8560329651541592694809),(95,418881500093194260),(106,2089175),(107,3099287203109908037636),(109,118209849270324),(112,572013783363690521),(114,69827377405997),(115,1139527813914066985),(117,69823915254531130474790952),(118,558478243188293652),(119,117108257234996),(120,10000310324),(122,14295408692),(128,391835709717291015),(132,2576135918400793430707230216486932),(150,8322211925),(151,1139536611417137192),(153,138553498247253),(157,138553499222109),(160,218254736023556),(168,113811265822856),(169,15101247573),(170,8154397711225463095432),(171,57181517660207),(172,15101247700),(173,572025879535616087),(174,572014334193319983),(176,567487091509133334),(177,272378244514564320068234592300),(181,896276805966422054),(189,1135037413594800300),(194,3320792278522472734757),(201,125905154768936),(203,436862909226819591),(205,572017632325853206),(206,125905155432500),(207,1026915284114505769),(211,436900846203306001),(215,2287671013307509317639),(223,1035944471051493460),(224,12415574057),(225,572016533216993321),(229,69827176439887),(230,1013432525932642388),(234,486445940870553617),(235,1112516666678870180),(240,1867881),(241,8560118009300698333224),(248,69825901404205),(249,1032278),(250,572018181410177049),(252,123153758814294),(254,105785695243270312113651790),(256,4026966036),(258,14363033704),(259,9002839868169843277876),(262,127008694296791),(273,47834259382294),(277,1884265),(289,118207768854581),(297,97318524297256),(298,97318390079528),(318,9002839868169239298100),(321,134155519828115),(325,16980353230),(329,257516917532217056534332588038),(332,12416385065),(335,131407143362710),(337,436871705521209361),(340,1098998720098902164),(341,436871705521192977),(342,69825900912662),(348,16980295893),(349,1098981124422664244),(351,69825095983126),(354,16980090932),(370,563017030543646797),(374,1031444175731146949),(384,6912925781),(385,972895729361297544),(386,140203236384913),(387,959379433189441681),(393,5839167529),(398,17114554581),(408,224306412503116),(411,30528956027997583424299028),(414,563017030140936269),(419,65289853238766847010840636),(421,127008694304983),(422,7859159753297231028276),(423,9335151509363517784252),(425,77380587633871626777886892),(434,468429891147636781),(439,1153045214430707928),(444,1071978770998018193),(449,436895898266763281),(452,1148541615004664012),(454,30830929165428868816117799),(455,959349193935314996),(457,118757524684933),(461,549710667369563436866280407063),(479,990910679573102740),(485,468396903785242641),(498,56631627538511),(508,15101239429),(512,14631444625),(527,65965454539901354016040421777473585156),(528,1013430326977044532),(531,436896995362414609),(533,990910679573217332),(540,3542202753600629358668),(550,572012684523528277),(557,120410818969748),(566,7969952822022145548340),(579,968358042591723573),(582,57179973722149),(597,15638241320),(598,15638257704),(603,128108541542441),(615,8560320698773867495464),(622,59380540940356),(623,70125999554385141145075847),(628,68726725288027),(639,571991791386394668),(656,572024229798355023),(662,9371986446866953461913),(665,27808430148951558582378502),(686,1837537373954170912),(687,69827377741886),(698,123709488152729),(701,16980549684),(703,16443547700),(704,16443416628),(708,31132976062802202133209109),(716,69825901346857),(719,1098999269652897940),(727,69827377799260),(735,76171329691790631067328708),(738,1842028328526348307),(747,9445881521099197178046),(758,216055242866692),(759,218254266122244),(761,213858904293420),(770,14832804046),(774,123709958037712),(778,125908511531142),(779,972878684850651268),(784,68726389776452),(785,12027628455864977121286),(789,3350817),(800,216057927548972),(801,3320792278522472734724),(803,9408830365177337749556),(804,222105241501740),(806,60480052314153),(822,468396903785209861),(824,1013427027905290292),(826,3252551),(832,217709342736460),(839,1130524467044843668),(840,101708315557912),(846,1130522268021071924),(847,3318111),(848,1153060609606778932),(849,12685000756),(850,1022420481855488052),(851,14429610036),(853,77380587498732847335899188),(863,468396903651024913),(867,68726255534148),(870,1108004270019068039),(925,47830903496724),(933,69827377725500),(935,10268893316),(944,1044961022799683748),(945,60480052396080),(946,274751466596843564),(948,14563876948),(952,69827377872990),(959,69827377872958),(965,101715093651496),(974,1153060607593439420),(981,69825498669118),(983,69825901346878),(986,69825901404230),(987,118761551667348),(998,16980336855),(1005,69827377856604),(1006,54431530385428),(1007,572010484829044761),(1017,4612172464368527114300),(1027,68727664844892),(1041,1022438075987951764),(1043,495453140528439334),(1049,118759605084293),(1066,1841994790200295428),(1095,1842018978986401800),(1102,4160954387),(1132,77078319285472674971369662),(1143,999917878961037335),(1146,1783495277937418316),(1148,14967038156),(1149,563007134804607024),(1152,119861197504711),(1157,1837521980522930254),(1165,68726255427661),(1168,936845489315389576),(1172,454914145603756037),(1177,53332488167441),(1186,59380540940324),(1187,52232909922324),(1207,69827377815614),(1226,10268876934),(1232,15101280465),(1240,125908511531156),(1265,47833453633555),(1267,468412297619251205),(1273,5838782483),(1289,495453140527923222),(1290,495453140527947798),(1298,572024230133956687),(1326,468429893160902701),(1327,68726725238869),(1331,69827377856572),(1337,382819713698390024),(1338,3837377684775725506565),(1341,563017030879060045),(1342,495453140528185385),(1345,8523726907),(1361,57181517570055),(1387,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xac01ac0250e05 0xc04396402b8df6 0x1401580070e22 0x56437e40078032) (w 0xac01d802b000e 0x10412140078df6 0x2b5a00cc0070002 0x80407680b50882)) (q (w 0xfb424380c3132a 0x1c04382825902ba 0x1c088800501aa 0x244084402b8002) (w 0x3943ed85210222 0x1c1401584150b16 0x408d86f90e02 0x1400380d50792))) (q (q (w 0x117c00940198032 0x1bf41f585750222 0x1e00380190002 0x1600380050455) (w 0x140e083030001 0x43406c8486800f 0x1d4036800d0002 0x41f68001000e)) (q (w 0x1044198616800f 0x140e0800107e6 0x1e00386fa8003 0x400383130df1) (w 0xc1c19a4001800a 0x3d44d8400588b6 0x13bc2df8046800f 0x12642bf82e707de)))) (q (q (q (w 0x75c36640138002 0xb9c30a83e70956 0x6600081930746 0xae2003c001000d) (w 0x39a00cc7030032 0x1c0c01680190002 0xae01686d08033 0x12c2016c2bb03d9)) (q (w 0x41c740398d4a 0x10616a85d68077 0x1814351868f0a52 0x418e800505da) (w 0x144a022c30501ea 0x3d402b88230876 0x42b880190b42 0xb9c255809b0ec2))) (q (q (w 0x10a023c0010326 0x88c311404f81ea 0x17bc1cf89f313c6 0x1bea028c1030cea) (w 0xcf41c64007800e 0x66c3ef844903ea 0x1c7a02bc58b0206 0x56a027c001009e)) (q (w 0x13b402784ef0176 0x40c15f802f00ae 0x1c023801901c2 0x92c038402f8056) (w 0x6ac50a851b00ca 0x1b12027c4ed0206 0x168438285e7008a 0x13c38080010032))))) (q (q (q (q (w 0xac0038047084e 0xbe01784750032 0x1892022c0010525 0x49c02d817500a2) (w 0x27cc1e580450e76 0x13b408181ab1546 0x1c0400986fc808b 0x642d083af008a)) (q (w 0x11c0158007005e 0x3f400b80d6800f 0x15435f82ab0202 0x4e000816f0546) (w 0x5e00084310855 0x3e00a800f0fb5 0x3a00ac00101b5 0x444019400f8002))) (q (q (w 0x1a4400a40198002 0x9c15640158002 0x14b438085170b32 0x13b4003802307da) (w 0x1b4437d81f3002a 0x19b404485ec802b 0x153c17f83b50ce6 0x29f4263844b007a)) (q (w 0x145c0d58599055a 0x1cc01c402789da 0x64c0f1857f0406 0x133c258817b0002) (w 0x12640c9869100fa 0x81426c822b0626 0xf242bf86f90096 0x543688001000e)))) (q (q (q (w 0xcd42378082802b 0x1aac2b0850d01e2 0xb14350834f0f3a 0x42bf86a70f9a) (w 0x8c4016402b8bca 0xde404a815102aa 0x10fc09789010802 0x64c2bf87cd0516)) (q (w 0x1be2016c00100f6 0x279c075402f800e 0x14d429c85330bde 0x1dfc0d786810e02) (w 0x13fc44e87ab12de 0x162c28185010396 0x4cc381874b0fb6 0x1c01184750e0a))) (q (q (w 0xce00a802f0002 0xae003802b0095 0x1c01184750816 0xb201cc0010326) (w 0xac362828b08de 0x8c23a804b1266 0xe40008193000e 0x158447c8082805b)) (q (w 0x1e74286819d0d4e 0x17941a7802b0b76 0xb14003857f0096 0x8c205802b8002) (w 0xa7a01cc475000e 0xdc4808379022e 0x11bc14c86c50e02 0xac21f8001066a)))))) (q (q (q (q (q (w 0x9c00087cd058a 0x24cc040811b08ea 0xbc011802d0072 0x1bec0198015000e) (w 0x1c1401780330102 0x9f200ac0070046 0x407a40278002 0xb600081868057)) (q (w 0x1602019c0010af5 0x434e40378002 0xf600082c48073 0x1a8a022c0010d21) (w 0x410340478002 0x14600086a68097 0x2da010c0010041 0x404340558002))) (q (q (w 0x16e000876480af 0x13fa030c0010699 0x423640638002 0x19e000867080cb) (w 0x3ba034c0010841 0x4323406b8002 0x1ce00081ae80e3 0x1e2a03ac0010325)) (q (w 0x403f407d8002 0x6000805e80ff 0x1bf202fc0bf0769 0x17c21c4081802a) (w 0x131c4a383610a9e 0x13b428b85990c9a 0x60d582ad0002 0x20402fc0b90e05)))) (q (q (q (w 0x3c205848a8107 0x170c00385e30df2 0x145c3b884410b42 0x12ac041808107d2) (w 0x170c005870100ea 0x3ec539400f8102 0x145c0b5857480eb 0x284a041c7010356)) (q (w 0x6ac53e83e911de 0xf2438681bf039a 0x117c1cd8a12810b 0x1b640d5851707d2) (w 0x1c042768000810f 0x1c24d8085010e 0x13b404183c9002a 0x170c0058081001e))) (q (q (w 0x54c01740018102 0x1c8a000c0010102 0x7ca005c0230052 0xfc00a800b0002) (w 0x1be2000c0070002 0x7b2003c6fb003e 0x95412983530b36 0x69a005c0010066)) (q (w 0x64368400f8896 0x1242f2800a802b 0x107a00cc03d0d8a 0x1a04447805300b2) (w 0x640b7800f1216 0x4ec209840d0f9a 0x1441d785c3082a 0x2c381400f8dfa))))) (q (q (q (q (w 0x94c2f280470b5e 0x5bc1bd86c51242 0x1bfc2e1848108fe 0x17ba005c0010dfa) (w 0x27403188f500e6 0x24a42c5874b1236 0x5040cb85ee803f 0x1f3400c838311ea)) (q (w 0xcdc063801f0e06 0x2c37f89290b86 0x1bf4028806f001e 0x18c44e402f8002) (w 0x162c3a5809d003e 0x1c0c3e68018803f 0x2c017816f003e 0x1bfc2e1806f001e))) (q (q (w 0x8400086fd00a2 0x400386fd002a 0x1d442a40078df6 0x2640ba805d0796) (w 0x2e19886810c56 0x3e16e87dd14e9 0x67a00ac0010dfd 0xd400340198096)) (q (w 0x7e003812d0df2 0xdc02a840b0b3d 0x1b4400a804500d6 0x153c52e8062805f) (w 0x139c2af83d314ce 0xbc08186ff09f6 0x400f80070892 0xd944f38642805f)))) (q (q (q (w 0x18c20784170496 0x157c53387db144a 0x1bfc27d858b0892 0x13b41d7801f000e) (w 0x5200fc001005e 0x1c00f86f9089a 0x1f401840078dfa 0xac021401f87d6)) (q (w 0xc62838a7a805f 0x660008019004d 0x9e1f483f50da5 0x7e003801f0da1) (w 0x1ebc2e7836103f9 0xce28b800708ea 0x94400d85890141 0x58a00dc6410c9e))) (q (q (w 0x7c00d876306b6 0x55c3da85170df6 0x540f884db092a 0x1a7c0198289000e) (w 0x12540ab8a830c92 0x136c41387b503e2 0x1a00dc517002a 0x18b401640038006)) (q (w 0x6c001401f8be6 0x1c02f86fa8007 0x178c106836e8037 0x9c00385c30e02) (w 0x70c00d85a1000e 0x542d7840b09f6 0x3a013c01b0006 0xc452f800b019a))))))) (q (q (q (q (q (w 0x1341a5870c8017 0x11d4005400f800e 0x162c27d8a25000e 0x70c007801b09da) (w 0x9c2d7840b09f6 0x1bec00d8003002a 0xa401786f88007 0x1232001c003000e)) (q (w 0x74321801f0702 0x1bc26f800c800f 0xa0c15487b707f2 0x1dc02b400b8056) (w 0x3e03d84010126 0x2e1f780370015 0x251200ac0030e09 0x13ec31083e5030a))) (q (q (w 0xb942c780068037 0xf9400d84dd128a 0x13ec274849502ae 0x15742e28010800f) (w 0x3c362816f032e 0x40c18e80070e02 0x1bfc37d8045000f 0x3e00081e101aa)) (q (w 0x194157857300c1 0x1ac3b48055068e 0x4600086ff03c2 0x3c00880070da1) (w 0x1bec37f803503c2 0x400a80d5007e 0x137438040078006 0x2c1df84ad05b2)))) (q (q (q (w 0xfbc37f802b0862 0x1bfc01a84fb0002 0x1c01f86fd0df6 0xc000801501aa) (w 0xd942a88160800f 0xc27d87f30d8e 0x1c1d780228017 0xec0064007802a)) (q (w 0xac1c9813700da 0xe24306400d87e6 0x3e03480671342 0x12008c5730031) (w 0x162938529008e 0x3403c80090e9d 0x1c36c84b70d96 0x1fc46c40098002))) (q (q (w 0x18143a784730072 0x362cf83f3001a 0x7e200cc4ed000d 0xc00380010042) (w 0xac01b800c803b 0x13a400d80090da2 0x13ec37e801903aa 0x35437d80250e06)) (q (w 0x1c37f803f002a 0x16a004c0030002 0x16c412582450b1e 0xe0420b88fb100e) (w 0x9438184fb0012 0x1bfc00c86fd007e 0x1c00a80d50df6 0x1b42004c0030002))))) (q (q (w 0xfc0048015001e 0xd401f40098006 0x36004801d0006 0x14347804100e1) (w 0x2c02a82d90816 0x13c01587010d8a 0x1bf42f382990026 0x6408d803f0dfe)) (q (w 0x74081800d0b42 0x400380030012 0x4400b4001802a 0xa641f7802b07f2) (w 0x46c01f8007006e 0xebc00180090002 0x401180148003 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h32 h33 h44 h56 h58 h59 h60 h64 h78 h79 h80 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),(R u37 Z2285 37),Z3359⟩,⟨(R u78 Z284 78),Z1340,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨Z521,(R (R Z1788 u33 33) u36 36),(R u56 Z2767 56),(R (R Z4072 u32 32) u96 96)⟩,⟨Z899,(R u56 Z2025 56),(R u121 Z2982 121),Z899⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1141 21),Z2356,Z3469⟩,⟨Z370,(R u21 Z1461 21),Z2551,Z3756⟩,⟨Z570,(R u100 Z1866 100),Z2823,Z4139⟩,⟨(R Z934 u81 81),(R Z2086 u33 33),Z3158,(R Z934 u81 81)⟩⟩,⟨⟨(R Z113 u131 131),Z1182,Z2382,Z3517⟩,⟨Z455,(R u78 Z1543 78),Z2610,Z3868⟩,⟨Z618,(R u37 Z1911 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z618⟩,⟨Z989,Z2166,Z3210,Z989⟩⟩,⟨⟨(R Z164 u36 36),(R u57 (R u27 Z1251 27) 57),Z2416,Z3611⟩,⟨(R u78 Z492 78),(R (R Z1735 u33 33) u36 36),(R u60 (R u56 Z2652 56) 60),(R (R Z4019 u32 32) u96 96)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1969 37),(R u121 Z2935 121),(R (R u78 Z723 78) u80 80)⟩,⟨Z1040,Z2221,Z3293,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1108 85),Z2325,Z3385⟩,⟨(R u78 Z291 78),(R u27 Z1358 27),(R Z2483 u80 80),Z3690⟩,⟨(R Z534 u15 15),(R u100 Z1799 100),Z2771,Z4115⟩,⟨(R Z906 u17 17),(R u100 Z2042 100),Z3105,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1154 u151 151),(R u78 Z2362 78),Z3473⟩,⟨(R Z400 u80 80),(R u85 Z1481 85),(R (R Z2565 u58 58) u178 178),Z3769⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z1870 100),Z2850,Z4147⟩,⟨(R u27 Z944 27),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z126 65),Z1194,Z2388,Z3524⟩,⟨Z469,(R Z1548 u96 96),(R (R Z2618 u59 59) u179 179),Z3910⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1933 101),(R u57 Z2923 57),(R u79 (R u78 Z645 78) 79)⟩,⟨Z995,Z2170,Z3227,Z995⟩⟩,⟨⟨(R u100 Z174 100),Z1288,(R u79 Z2421 79),Z3635⟩,⟨(R u78 Z498 78),(R u100 Z1753 100),(R u56 Z2660 56),Z4032⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1973 37),(R u121 Z2939 121),(R (R u79 Z773 79) u80 80)⟩,⟨(R u21 Z1050 21),(R u100 Z2254 100),Z3317,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1112 85),Z2335,Z3420⟩,⟨Z333,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2487 u80 80),Z3742⟩,⟨(R u79 Z545 79),Z1811,(R (R Z2802 u117 117) u120 120),Z4123⟩,⟨Z923,(R u100 Z2050 100),(R u57 Z3117 57),Z923⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1159 85),(R u78 Z2368 78),Z3491⟩,⟨(R Z405 u80 80),Z1507,Z2589,Z3816⟩,⟨Z605,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2855 u117 117) u120 120),Z605⟩,⟨(R u27 Z954 27),Z2135,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u27 Z954 27)⟩⟩,⟨⟨Z141,(R Z1203 u32 32),(R Z2404 u15 15),Z3598⟩,⟨Z479,(R (R Z1577 u15 15) u32 32),Z2643,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u78 Z702 78),(R u101 Z1938 101),(R u57 Z2927 57),(R u78 Z702 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2427 79),Z3642⟩,⟨(R u78 Z502 78),Z1758,Z2677,Z4042⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1987 101),(R u121 Z2943 121),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1077 21),Z2262,Z3322,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),Z2346,Z3445⟩,⟨(R u79 Z344 79),(R (R (R Z1445 u91 91) u96 96) u124 124),(R u121 Z2516 121),Z3749⟩,⟨(R Z562 u91 91),(R u100 Z1853 100),(R u56 Z2812 56),Z4131⟩,⟨Z927,(R u57 Z2070 57),(R u121 Z3137 121),Z927⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1169 85),Z2372,Z3500⟩,⟨(R u1 Z415 1),(R (R Z1526 u14 14) u32 32),Z2593,Z3824⟩,⟨(R Z614 u80 80),(R u37 Z1906 37),(R u56 Z2863 56),(R Z614 u80 80)⟩,⟨Z969,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3206,Z969⟩⟩,⟨⟨Z152,(R u57 (R u27 Z1239 27) 57),(R u79 Z2412 79),Z3604⟩,⟨(R u78 Z486 78),Z1712,Z2647,Z3933⟩,⟨(R (R u78 Z719 78) u80 80),Z1958,(R u121 Z2931 121),(R (R u78 Z719 78) u80 80)⟩,⟨Z1033,Z2217,Z3260,Z1033⟩⟩,⟨⟨(R u100 Z185 100),Z1336,Z2439,Z3649⟩,⟨Z512,Z1784,Z2753,(R (R Z4068 u32 32) u96 96)⟩,⟨Z894,Z2009,(R u121 Z2978 121),Z894⟩,⟨(R u21 Z1082 21),Z2276,Z3328,(R u21 Z1082 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1104 85),(R u37 Z2287 37),Z3372⟩,⟨(R u78 Z287 78),(R u27 Z1352 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u27 Z522 27),(R u100 Z1796 100),(R u56 Z2768 56),(R (R Z4077 u32 32) u96 96)⟩,⟨Z901,Z2026,(R u121 Z3036 121),Z901⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2358,Z3470⟩,⟨(R Z376 u136 136),(R u21 Z1462 21),Z2560,Z3757⟩,⟨Z576,(R u100 Z1867 100),Z2824,Z4140⟩,⟨Z936,(R u121 Z2093 121),Z3166,Z936⟩⟩,⟨⟨(R u65 Z116 65),Z1188,Z2383,Z3519⟩,⟨Z459,Z1544,Z2613,Z3872⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1912 37),(R (R (R u56 Z2883 56) u64 64) u184 184),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z990,Z2167,Z3211,Z990⟩⟩,⟨⟨(R Z165 u36 36),(R u121 Z1268 121),(R u79 Z2417 79),Z3612⟩,⟨Z495,(R u100 Z1749 100),(R u56 Z2654 56),Z4023⟩,⟨(R u79 Z762 79),(R u37 Z1970 37),(R u121 Z2936 121),(R u79 Z762 79)⟩,⟨Z1041,Z2222,(R (R (R Z3312 u96 96) u120 120) u124 124),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),Z2329,Z3388⟩,⟨(R Z296 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2484 u80 80),Z3696⟩,⟨(R u79 Z539 79),(R u100 Z1800 100),(R Z2778 u53 53),Z4116⟩,⟨(R Z908 u17 17),(R u100 Z2044 100),(R u57 Z3106 57),(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),(R u78 Z2365 78),Z3475⟩,⟨(R Z401 u80 80),(R u85 Z1487 85),(R (R Z2567 u58 58) u178 178),Z3773⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1873 37),Z2851,Z4152⟩,⟨(R u27 Z945 27),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1195 56),Z2390,Z3525⟩,⟨Z473,Z1553,(R (R Z2619 u59 59) u179 179),Z3911⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1934 101),(R u57 Z2924 57),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2181,Z3231,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z175,Z1296,(R u79 Z2424 79),Z3637⟩,⟨Z499,(R u100 Z1754 100),(R u60 Z2662 60),(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1974 37),(R u121 Z2940 121),(R (R u79 Z774 79) u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2256,Z3318,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1128,Z2340,Z3424⟩,⟨(R u79 Z334 79),Z1434,Z2488,Z3745⟩,⟨Z547,(R Z1817 u97 97),(R (R Z2803 u117 117) u120 120),Z4124⟩,⟨Z924,(R u100 Z2055 100),(R u57 Z3118 57),Z924⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),Z2369,Z3495⟩,⟨(R u1 Z408 1),Z1518,Z2590,Z3817⟩,⟨Z607,(R u101 Z1889 101),(R (R Z2856 u117 117) u120 120),Z607⟩,⟨(R u27 Z956 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3199,(R u27 Z956 27)⟩⟩,⟨⟨Z146,Z1214,(R Z2406 u15 15),Z3599⟩,⟨(R Z480 u14 14),(R u79 Z1595 79),Z2644,Z3930⟩,⟨(R u78 Z705 78),(R u101 Z1939 101),(R u57 Z2928 57),(R u78 Z705 78)⟩,⟨Z1019,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1019⟩⟩,⟨⟨Z181,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z3644⟩,⟨(R u78 Z503 78),(R Z1763 u97 97),(R u100 Z2683 100),Z4043⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u101 Z1997 101),(R u121 Z2944 121),(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1078 21),(R u100 Z2264 100),Z3323,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1132 21),(R Z2351 u14 14),Z3446⟩,⟨(R u79 Z346 79),(R u21 Z1449 21),Z2541,Z3752⟩,⟨Z565,(R u100 Z1857 100),(R u56 Z2813 56),Z4132⟩,⟨Z928,(R u57 Z2074 57),(R u121 Z3138 121),Z928⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1170 85),(R u78 Z2373 78),Z3501⟩,⟨(R u1 Z417 1),(R u78 Z1532 78),Z2594,Z3825⟩,⟨Z615,(R u37 Z1907 37),(R u56 Z2869 56),Z615⟩,⟨Z972,Z2150,Z3207,Z972⟩⟩,⟨⟨Z155,(R u57 Z1242 57),Z2413,Z3608⟩,⟨Z488,Z1729,(R u56 Z2648 56),Z3938⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1959 37),(R u121 Z2932 121),(R (R u78 Z720 78) u80 80)⟩,⟨Z1036,Z2218,Z3261,Z1036⟩⟩,⟨⟨(R u100 Z186 100),Z1337,Z2444,Z3651⟩,⟨(R u27 Z515 27),Z1785,(R u56 Z2764 56),(R (R Z4069 u32 32) u96 96)⟩,⟨Z896,Z2011,(R u121 Z2979 121),Z896⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3351,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),(R u37 Z2290 37),Z3375⟩,⟨(R u78 Z288 78),(R u27 Z1353 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u27 Z528 27),(R u100 Z1797 100),(R u56 Z2769 56),(R (R Z4078 u32 32) u96 96)⟩,⟨Z903,(R u56 Z2031 56),(R u121 Z3037 121),Z903⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1143 21),(R u78 Z2359 78),Z3471⟩,⟨(R Z377 u136 136),(R Z1470 u157 157),(R (R Z2562 u58 58) u178 178),Z3765⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u100 Z1868 100),(R Z2832 u53 53),Z4141⟩,⟨(R u27 Z941 27),(R u121 Z2096 121),Z3168,(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1189 56),Z2385,Z3521⟩,⟨Z462,(R u78 Z1545 78),(R (R Z2615 u59 59) u179 179),(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1913 37),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z992,Z2168,Z3225,Z992⟩⟩,⟨⟨Z172,(R u121 Z1271 121),(R u79 Z2418 79),Z3613⟩,⟨(R u78 Z496 78),(R u100 Z1750 100),(R u60 Z2656 60),Z4025⟩,⟨(R u79 Z765 79),(R u37 Z1971 37),(R u121 Z2937 121),(R u79 Z765 79)⟩,⟨(R u21 Z1044 21),Z2250,(R (R (R Z3315 u96 96) u120 120) u124 124),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1110 85),Z2330,Z3412⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2485 u80 80),Z3701⟩,⟨Z542,(R u100 Z1801 100),Z2796,Z4117⟩,⟨Z920,Z2046,(R u57 Z3111 57),Z920⟩⟩,⟨⟨Z87,(R u85 Z1157 85),Z2366,Z3488⟩,⟨(R Z403 u80 80),Z1496,Z2586,Z3774⟩,⟨Z599,(R u37 Z1875 37),Z2852,Z4153⟩,⟨Z946,(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190),Z946⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1198 56),Z2394,Z3545⟩,⟨Z474,(R u27 Z1566 27),Z2641,Z3917⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1936 101),(R u57 Z2925 57),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z176 100),Z1305,Z2425,Z3639⟩,⟨Z500,Z1755,(R u60 (R u56 Z2665 56) 60),Z4039⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1985 101),(R u121 Z2941 121),(R (R u79 Z775 79) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2258 100),Z3319,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2341,Z3430⟩,⟨(R u79 Z335 79),(R (R (R Z1442 u91 91) u96 96) u124 124),(R u57 Z2490 57),Z3746⟩,⟨(R u79 Z551 79),(R u100 Z1846 100),Z2806,Z4125⟩,⟨Z925,Z2064,(R Z3129 u53 53),Z925⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),(R u78 Z2370 78),Z3496⟩,⟨(R u1 Z411 1),(R (R Z1521 u14 14) u32 32),Z2591,Z3822⟩,⟨(R Z612 u80 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2860 56),(R Z612 u80 80)⟩,⟨(R Z959 u17 17),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3204,(R Z959 u17 17)⟩⟩,⟨⟨Z147,Z1220,(R Z2408 u15 15),Z3601⟩,⟨(R Z481 u14 14),(R u79 Z1599 79),Z2645,Z3931⟩,⟨(R u78 Z715 78),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z715 78)⟩,⟨Z1026,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3258,Z1026⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2435,Z3645⟩,⟨(R u78 Z504 78),Z1765,(R u100 Z2689 100),Z4048⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1998 101),(R u121 Z2945 121),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1080 21),(R u100 Z2267 100),Z3325,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1133 21),(R Z2353 u14 14),Z3447⟩,⟨(R Z349 u69 69),(R u21 Z1452 21),Z2547,Z3754⟩,⟨Z566,(R u100 Z1859 100),(R u56 Z2814 56),Z4133⟩,⟨Z929,(R u57 Z2076 57),(R u121 Z3143 121),Z929⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),(R u78 Z2374 78),Z3505⟩,⟨(R u1 Z420 1),Z1533,Z2606,Z3854⟩,⟨(R Z616 u80 80),(R u37 Z1908 37),(R u56 Z2875 56),(R Z616 u80 80)⟩,⟨Z981,Z2164,Z3208,Z981⟩⟩,⟨⟨Z158,(R u57 Z1245 57),Z2414,Z3609⟩,⟨Z489,Z1732,(R u60 Z2649 60),Z3939⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1960 37),(R u121 Z2933 121),(R (R u78 Z721 78) u80 80)⟩,⟨Z1038,Z2219,Z3262,Z1038⟩⟩,⟨⟨(R u100 Z187 100),Z1338,Z2450,Z3661⟩,⟨Z516,(R (R Z1786 u33 33) u36 36),(R u56 Z2765 56),(R (R Z4070 u32 32) u96 96)⟩,⟨Z897,(R u56 Z2019 56),(R u121 Z2980 121),Z897⟩,⟨(R u21 Z1084 21),(R u37 Z2281 37),Z3352,(R u21 Z1084 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1107 85),(R Z2299 u173 173),Z3384⟩,⟨(R u78 Z290 78),(R u27 Z1355 27),Z2482,Z3670⟩,⟨(R u27 Z532 27),(R u100 Z1798 100),Z2770,Z4114⟩,⟨(R Z904 u17 17),(R Z2033 u36 36),(R u121 Z3039 121),(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),Z2361,Z3472⟩,⟨(R Z379 u136 136),(R u85 Z1475 85),(R (R Z2563 u58 58) u178 178),Z3767⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z1869 100),Z2849,Z4146⟩,⟨Z943,(R u121 Z2100 121),Z3178,Z943⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1192 56),Z2387,Z3522⟩,⟨Z463,(R u78 Z1546 78),(R (R Z2616 u59 59) u179 179),Z3908⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1932 101),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z993,Z2169,Z3226,Z993⟩⟩,⟨⟨Z173,(R u121 Z1280 121),Z2420,Z3632⟩,⟨(R u78 Z497 78),(R u100 Z1752 100),(R u60 (R u56 Z2658 56) 60),Z4026⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1972 37),(R u121 Z2938 121),(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1046 21),(R u100 Z2251 100),(R (R (R Z3316 u96 96) u120 120) u124 124),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1111 85),Z2332,Z3415⟩,⟨(R u79 Z331 79),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2486 u80 80),Z3703⟩,⟨(R u79 Z543 79),Z1810,Z2797,Z4122⟩,⟨Z922,(R u100 Z2048 100),(R u57 Z3112 57),Z922⟩⟩,⟨⟨Z88,(R u85 Z1158 85),Z2367,Z3489⟩,⟨(R Z404 u80 80),Z1500,Z2588,Z3814⟩,⟨Z601,(R u37 Z1879 37),(R (R Z2853 u117 117) u120 120),Z4167⟩,⟨(R u27 Z953 27),Z2117,(R (R Z3183 u58 58) u190 190),(R u27 Z953 27)⟩⟩,⟨⟨Z139,(R u56 Z1201 56),Z2399,Z3546⟩,⟨Z475,(R u27 Z1571 27),Z2642,Z3923⟩,⟨(R u78 Z651 78),(R u101 Z1937 101),(R u57 Z2926 57),(R u78 Z651 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3641⟩,⟨Z501,Z1756,(R u100 Z2676 100),Z4041⟩,⟨Z795,(R u101 Z1986 101),(R u121 Z2942 121),Z795⟩,⟨Z1076,(R u100 Z2260 100),Z3321,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1130 21),Z2343,Z3443⟩,⟨(R u79 Z343 79),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3747⟩,⟨(R u79 Z556 79),(R u100 Z1849 100),(R u56 Z2811 56),Z4126⟩,⟨Z926,(R u57 Z2067 57),(R u121 Z3132 121),Z926⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),(R u78 Z2371 78),Z3498⟩,⟨(R u1 Z414 1),(R (R Z1524 u14 14) u32 32),Z2592,Z3823⟩,⟨(R Z613 u80 80),Z1905,(R u56 Z2862 56),(R Z613 u80 80)⟩,⟨Z968,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3205,Z968⟩⟩,⟨⟨Z149,Z1235,Z2409,Z3603⟩,⟨(R Z484 u14 14),(R (R Z1601 u91 91) u96 96),Z2646,Z3932⟩,⟨(R (R u78 Z718 78) u80 80),Z1957,(R u121 Z2930 121),(R (R u78 Z718 78) u80 80)⟩,⟨Z1029,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3259,Z1029⟩⟩,⟨⟨(R u100 Z183 100),Z1335,Z2437,Z3647⟩,⟨Z505,Z1782,(R (R Z2695 u120 120) u124 124),Z4049⟩,⟨Z883,(R u101 Z2000 101),(R u121 Z2977 121),Z883⟩,⟨(R u21 Z1081 21),(R Z2272 u124 124),Z3327,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1140 21),(R Z2354 u14 14),Z3449⟩,⟨Z353,(R u21 Z1456 21),Z2548,Z3755⟩,⟨Z567,(R u100 Z1865 100),(R u56 Z2815 56),Z4134⟩,⟨(R Z932 u81 81),(R u57 Z2080 57),(R u121 Z3144 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),Z1180,(R u78 Z2375 78),Z3506⟩,⟨(R Z429 u137 137),(R u78 Z1536 78),Z2607,Z3866⟩,⟨(R Z617 u80 80),(R u37 Z1910 37),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z617 u80 80)⟩,⟨(R (R Z983 u81 81) u91 91),Z2165,Z3209,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R Z163 u36 36),(R u57 (R u27 Z1248 27) 57),(R u79 Z2415 79),Z3610⟩,⟨(R u78 Z491 78),(R (R Z1734 u33 33) u36 36),Z2651,Z4017⟩,⟨(R u78 Z722 78),(R u37 Z1961 37),(R u121 Z2934 121),(R u78 Z722 78)⟩,⟨Z1039,Z2220,Z3263,Z1039⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1339,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u27 Z520 27),(R (R Z1787 u33 33) u36 36),(R u56 Z2766 56),(R (R Z4071 u32 32) u96 96)⟩,⟨Z898,Z2020,(R u121 Z2981 121),Z898⟩,⟨(R u21 Z1085 21),(R u37 Z2284 37),Z3353,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
