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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 12470404365078758055954) (lf 2056371)) (node (lf 9731956871) (lf 101716973740181) (lf 68725718556749) (lf 3162371)) (node (lf 155037179535378) (lf 4161241136) (lf 1859683) (lf 3162463)) (node (lf 6641602578041397330052) (lf 876623) (lf 1941739) (lf 126455112319016))) (node (node (lf 4630585349) (lf 7449468967) (lf 134705007239381) (lf 8523849851)) (node (lf 936845489248239752) (lf 4161060886) (lf 139103053717709) (lf 3293461)) (node (lf 103364428988556) (lf 15369609413) (lf 130307766132933) (lf 3252619)) (node (lf 127005338427527) (lf 6241755205) (lf 130307497500845) (lf 14362894422))) (node (node (lf 4764803079) (lf 3288719401) (lf 47834259308566) (lf 68727664902236)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 140202833862875) (lf 3260715)) (node (lf 794657) (lf 14430101703) (lf 495453140528185382) (lf 15771762704)) (node (lf 128104984289445) (lf 6375989319) (lf 140203773255855) (lf 123159664394326))) (node (node (lf 2751602697) (lf 1466419) (lf 1794139) (lf 69827176546398)) (node (lf 188423) (lf 16980091053) (lf 53332690051153) (lf 3342663)) (node (lf 55528088969221) (lf 14027366537) (lf 7047274537) (lf 15302156388)) (node (lf 876603) (lf 6510223377) (lf 1007667) (lf 138553766936676)))) (node (node (node (lf 1106053) (lf 12684992677) (lf 14698602707) (lf 9224480056518695862450)) (node (lf 11745222791) (lf 9002857885867424759972) (lf 123709890978005) (lf 3252619)) (node (lf 1794203) (lf 4026925088) (lf 1876069) (lf 3293535)) (node (lf 3154452519) (lf 1679555) (lf 1941613) (lf 139649252048936))) (node (node (lf 10000343173) (lf 11879702695) (lf 9003002018649834406084) (lf 8523833403)) (node (lf 5570224147) (lf 4094124083) (lf 1826911) (lf 3178789)) (node (lf 120958896734348) (lf 15369543813) (lf 9003074085041039229092) (lf 3342715)) (node (lf 26940786663461) (lf 14832771277) (lf 1957999) (lf 1597547))) (node (node (lf 10134560903) (lf 3288703017) (lf 122609976631495) (lf 141304224719069)) (node (lf 10182981059645083369476) (lf 68723570860085) (lf 15101321431) (lf 3195197)) (node (lf 319523) (lf 14430036103) (lf 135805189808295) (lf 11275624488)) (node (lf 128105521225897) (lf 14966989007) (lf 1144045712696787118) (lf 15772336214))) (node (node (lf 11342520455) (lf 483379) (lf 6376087635) (lf 141304358887647)) (node (lf 5838659591) (lf 8523341883) (lf 53332622934096) (lf 3260747)) (node (lf 88253503491431971867082756) (lf 14564335753) (lf 7047258153) (lf 1335403)) (node (lf 1433763) (lf 123709085573265) (lf 67076786634802) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 15906218125) (lf 1744981) (lf 16443547861)) (node (lf 1187857) (lf 9002857885867424645268) (lf 14832853205) (lf 3350935)) (node (lf 14698111123) (lf 1859779) (lf 59930430971973) (lf 3342691)) (node (lf 56627600613383) (lf 1925327) (lf 8389501005) (lf 123157382692916))) (node (node (lf 13221601413) (lf 12819226791) (lf 9003002017000365523092) (lf 16980598971)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 69825498701911) (lf 3162407)) (node (lf 14966513807) (lf 125908377182341) (lf 9003074085041038983332) (lf 98965710602256)) (node (lf 468400752277372964) (lf 13758931085) (lf 8523735119) (lf 117661971955796))) (node (node (lf 11208417415) (lf 3288702993) (lf 9076770979996205891734) (lf 9445872513900345131196)) (node (lf 12147925125) (lf 68723570810925) (lf 140202699612375) (lf 3178821)) (node (lf 1368227) (lf 127007486173319) (lf 9076843046387410583718) (lf 1597603)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 7315529777) (lf 126458870415456))) (node (node (lf 11342585993) (lf 12550824083) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 2214780949) (lf 8523341883) (lf 141302345474265) (lf 3211601)) (node (lf 95119098552453) (lf 1044949476048404616) (lf 15638257833) (lf 17046683683)) (node (lf 1925307) (lf 15101206673) (lf 2007251) (lf 17046683755)))) (node (node (node (lf 873787397950718084) (lf 4228259887) (lf 50583239802900) (lf 17114783975)) (node (lf 792713258540826760) (lf 4228177943) (lf 15101305045) (lf 3260681)) (node (lf 14832328845) (lf 55531042021381) (lf 486445941139456036) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 68726792429613) (lf 15772057652))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 52232641470487) (lf 2072701)) (node (lf 1220629) (lf 12819325107) (lf 12913153249393756520526) (lf 3326247)) (node (lf 122058542629006) (lf 56630151012359) (lf 61029808136231) (lf 123154966773776)) (node (lf 97318121824421) (lf 1695823) (lf 110621361574202983892762670) (lf 14227955796))) (node (node (lf 1140924423) (lf 97318524493969) (lf 14564384981) (lf 9445872510601273245884)) (node (lf 954862087049461892) (lf 16980091067) (lf 14967038159) (lf 3342661)) (node (lf 29140078370853) (lf 14564335815) (lf 7047274597) (lf 14362632278)) (node (lf 483373) (lf 6510223439) (lf 60480119504944) (lf 139653010145376))) (node (node (lf 13758505101) (lf 32988906012708) (lf 68725718605909) (lf 141304359002337)) (node (lf 2147663892) (lf 139650796044462) (lf 1153045214564942040) (lf 3178845)) (node (lf 125905424130181) (lf 647245) (lf 893035) (lf 116559507521576)) (node (lf 4094042157) (lf 6107603027) (lf 2023635) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 14430150867) (lf 1859795)) (node (lf 113809185431687) (lf 99517816152213) (lf 12839366271999406669900) (lf 3187075)) (node (lf 155037179789339) (lf 4161241120) (lf 6913040483) (lf 3211615)) (node (lf 8412490009117514285188) (lf 876635) (lf 1958123) (lf 11275165736))) (node (node (lf 2483200005) (lf 4228243471) (lf 121510599237781) (lf 8389615707)) (node (lf 1204243) (lf 1515700) (lf 14832804045) (lf 3162395)) (node (lf 120958896783508) (lf 13758931077) (lf 130307766132901) (lf 3187075)) (node (lf 783718705347707014) (lf 7315497029) (lf 139104127393965) (lf 15033983072))) (node (node (lf 2617434119) (lf 3288719377) (lf 51682885550102) (lf 68727664902204)) (node (lf 5704425477) (lf 1548349) (lf 15101321435) (lf 3309867)) (node (lf 6509830161) (lf 15503843527) (lf 131407277777095) (lf 138548129792016)) (node (lf 101716168319113) (lf 7449731143) (lf 1144045712696983758) (lf 125358687682646))) (node (node (lf 9740061023700435124228) (lf 434227) (lf 6376104027) (lf 69827176546366)) (node (lf 5838659591) (lf 1135011022429913260) (lf 53332690051105) (lf 3162443)) (node (lf 55528894341157) (lf 15638143173) (lf 7047274537) (lf 15435874339)) (node (lf 10994736881380318609442) (lf 12396644407632502292496) (lf 811091) (lf 139653278580836)))) (node (node (node (lf 1204357) (lf 11611185293) (lf 14430134419) (lf 16980549861)) (node (lf 13892706439) (lf 9002857885867424759956) (lf 139103322218715) (lf 3260675)) (node (lf 14698111123) (lf 1614019) (lf 59930162520133) (lf 3318163)) (node (lf 56628003282983) (lf 1925325) (lf 8389501029) (lf 13087703092))) (node (node (lf 11074084997) (lf 12819243183) (lf 8117540287063797563540) (lf 114248139091603012690067514)) (node (lf 3025491222364862709779) (lf 8254890043) (lf 53332690034775) (lf 3227941)) (node (lf 12819062935) (lf 125908377247941) (lf 8707908163813707907236) (lf 9663963152)) (node (lf 22542605918217) (lf 15906513101) (lf 8523735143) (lf 1925315))) (node (node (lf 11208302727) (lf 3288703017) (lf 9076798002144061571270) (lf 141304224653533)) (node (lf 12147925139) (lf 4094074925) (lf 140202833862863) (lf 3277117)) (node (lf 417827) (lf 15503777927) (lf 9076870068535266394310) (lf 12080021539)) (node (lf 128105521160329) (lf 16040730831) (lf 7449976913) (lf 138552827412566))) (node (node (lf 92918464454789) (lf 417811) (lf 8255168603) (lf 141304358887615)) (node (lf 14429642899) (lf 516143) (lf 53332622934048) (lf 3293515)) (node (lf 88255274378863047984037892) (lf 15638143113) (lf 860201) (lf 1925283)) (node (lf 1532079) (lf 15101206733) (lf 2023669) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 8707709976289488437388) (lf 46734814781461) (lf 16443547829)) (node (lf 44532435656713) (lf 4228276263) (lf 16980353243) (lf 3178761)) (node (lf 14698373275) (lf 1613893) (lf 57731139018789) (lf 3260781)) (node (lf 6912598055) (lf 1794243) (lf 8389500973) (lf 125356405981236))) (node (node (lf 11074183301) (lf 16040452263) (lf 9003002018649834291348) (lf 17114816731)) (node (lf 12013723795) (lf 12819341499) (lf 69825498701903) (lf 3211559)) (node (lf 104463940632718) (lf 8412670172895966150788) (lf 1892455) (lf 13087408144)) (node (lf 468396903785332744) (lf 15906611405) (lf 8523735087) (lf 123159530176596))) (node (node (lf 13355901063) (lf 401449) (lf 9076798002144061472918) (lf 9445872513900345000124)) (node (lf 14295408773) (lf 11658900734477227950124) (lf 14967070935) (lf 3195205)) (node (lf 1466531) (lf 127008023044231) (lf 9076870068535266164902) (lf 14227767331)) (node (lf 8560118009301034123400) (lf 16040714383) (lf 60480388137040) (lf 15033262176))) (node (node (lf 9731940485) (lf 837768498751226002) (lf 1810525) (lf 9445881521099197104318)) (node (lf 1543675913) (lf 8523341871) (lf 141302345441489) (lf 3244369)) (node (lf 125905692598437) (lf 1044953874094915720) (lf 15638241449) (lf 17046986878)) (node (lf 1053944579064430754) (lf 1008921229322190992) (lf 2007219) (lf 17047576702)))) (node (node (node (lf 1089541) (lf 7449485359) (lf 46734747664404) (lf 17114783959)) (node (lf 936828446616682632) (lf 4161159206) (lf 139103322218701) (lf 3293449)) (node (lf 12684796045) (lf 1459212463857246212) (lf 468429893160960036) (lf 3260783)) (node (lf 96218610196615) (lf 5436448837) (lf 110016824868412175078228012) (lf 138550545711156))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 52232641372183) (lf 68727732019261)) (node (lf 3556941843) (lf 12819325083) (lf 12913288357932669026382) (lf 3162411)) (node (lf 122058542596238) (lf 56630687883271) (lf 495453140528414790) (lf 125353990062096)) (node (lf 101716705222823) (lf 5436465223) (lf 140203773452495) (lf 15772319828))) (node (node (lf 2751537159) (lf 97318390276241) (lf 15101272279) (lf 2089087)) (node (lf 1237015) (lf 12685058221) (lf 17114587351) (lf 3211591)) (node (lf 55528357437477) (lf 15638077639) (lf 7047274597) (lf 15033172003)) (node (lf 876589) (lf 6510223437) (lf 59380607877168) (lf 126459138850916))) (node (node (lf 11610988677) (lf 32988906012692) (lf 53332555767885) (lf 17249059068)) (node (lf 1476558856) (lf 4228358177) (lf 1153045214564942032) (lf 3244381)) (node (lf 99517413499013) (lf 745549) (lf 909419) (lf 117659019165736)) (node (lf 7315267629) (lf 5704933395) (lf 2023603) (lf 7315267629))))) (node (node (node (node (lf 155655) (lf 12685025453) (lf 14698586323) (lf 1859763)) (node (lf 11745239183) (lf 103915996881045) (lf 12839492374438441861196) (lf 3195139)) (node (lf 1269907) (lf 34088887386144) (lf 13060772241828668530722) (lf 3244383)) (node (lf 8412526040113556504708) (lf 1486246157188972620) (lf 1925347) (lf 15771959336))) (node (node (lf 4630683653) (lf 7449600047) (lf 134704738771093) (lf 8389615675)) (node (lf 1543675923) (lf 1515688) (lf 16980353237) (lf 3244315)) (node (lf 120958896783500) (lf 15369674949) (lf 130307497435301) (lf 3219847)) (node (lf 1035923583015338118) (lf 7315628109) (lf 1067481769849749676) (lf 15302418532))) (node (node (lf 4764917767) (lf 401455) (lf 119311441748167) (lf 68727664771132)) (node (lf 5704687637) (lf 4094124085) (lf 123710025162959) (lf 3326251)) (node (lf 1335331) (lf 13893165191) (lf 131407143526599) (lf 139647641436176)) (node (lf 128105521160357) (lf 7449862223) (lf 1144045712696983726) (lf 126458199326806))) (node (node (lf 92918464454791) (lf 3959857203) (lf 6241869907) (lf 69827176415294)) (node (lf 712727) (lf 1564735) (lf 53332689952801) (lf 3195211)) (node (lf 55528357404677) (lf 14564237449) (lf 860261) (lf 15436374118)) (node (lf 1417379) (lf 15101206735) (lf 811059) (lf 15435915366)))) (node (node (node (lf 1335429) (lf 15906218149) (lf 14698569875) (lf 16980549845)) (node (lf 13892968591) (lf 9002839869819446395028) (lf 15101305051) (lf 3293443)) (node (lf 14698373275) (lf 1630403) (lf 59930162520101) (lf 3342687)) (node (lf 2751782919) (lf 1695939) (lf 7315693645) (lf 116560312827956))) (node (node (lf 13221568645) (lf 11879702671) (lf 9003002018649834406036) (lf 17114833147)) (node (lf 10134659219) (lf 4228341787) (lf 69825498701915) (lf 3309861)) (node (lf 12819062927) (lf 117111747289221) (lf 9003056068993060733092) (lf 10939924496)) (node (lf 26940786663433) (lf 14832738501) (lf 7449927759) (lf 16913031292))) (node (node (lf 13355786375) (lf 3288702993) (lf 8191327264458147414166) (lf 141304224653501)) (node (lf 14295408787) (lf 8389107765) (lf 15101321423) (lf 3326269)) (node (lf 811043) (lf 127008023109831) (lf 9076870068535266394278) (lf 12080930868)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 7449976881) (lf 139652339056726))) (node (node (lf 9731907717) (lf 12550840499) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 14429642887) (lf 1040447) (lf 53332622835744) (lf 3342667)) (node (lf 88255274414894044026257412) (lf 1044953874766020804) (lf 15638257893) (lf 16912449571)) (node (lf 1925295) (lf 14027432081) (lf 2056437) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 1433647) (lf 51132995510293) (lf 16443416757)) (node (lf 114908697043081) (lf 4228276247) (lf 123709890928845) (lf 3211529)) (node (lf 10403094669) (lf 55531042086981) (lf 59930162274341) (lf 3309933)) (node (lf 56628003266567) (lf 1925339) (lf 7315497005) (lf 126455917625396))) (node (node (lf 13221666949) (lf 12819226767) (lf 1761367) (lf 17114816699)) (node (lf 12013756563) (lf 12685107379) (lf 69825364451415) (lf 3227943)) (node (lf 122056126677134) (lf 1630279) (lf 61029942616135) (lf 116557896908816)) (node (lf 468400752277372936) (lf 15906480269) (lf 69826438291535) (lf 125358553464916))) (node (node (lf 7305658333200028598407) (lf 3288670225) (lf 9076798001593970114710) (lf 9445872513899808129212)) (node (lf 14295670933) (lf 12685107381) (lf 17114587355) (lf 3227973)) (node (lf 1859747) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 14228414548)) (node (lf 8560118009301034107016) (lf 8781650092566125265038) (lf 60480388137008) (lf 15772418144))) (node (node (lf 95117487743109) (lf 1482805) (lf 53332555817045) (lf 9445881518900173848766)) (node (lf 2214780937) (lf 17114325179) (lf 9445746397716005191888) (lf 3342673)) (node (lf 99517145063557) (lf 1044953874766020744) (lf 128108541542568) (lf 98967321215016)) (node (lf 1417261) (lf 1728595) (lf 2056439) (lf 139654889193596)))) (node (node (node (lf 1409359877) (lf 4228243495) (lf 50583239688212) (lf 16577781975)) (node (lf 936845489248256140) (lf 4161159190) (lf 15101305037) (lf 3326217)) (node (lf 14832279693) (lf 1459221259950268420) (lf 486444291670442020) (lf 3285391)) (node (lf 127005338443943) (lf 6241787981) (lf 139104127590605) (lf 139650057355316))) (node (node (lf 1543577607) (lf 1450033) (lf 51682885648454) (lf 68727731888189)) (node (lf 5704425491) (lf 16845889723) (lf 12913288357382577635406) (lf 3195179)) (node (lf 270353) (lf 1468220762757849094) (lf 495453140528414758) (lf 126453501706256)) (node (lf 128104984289447) (lf 6376005711) (lf 140203773452463) (lf 138552693194836))) (node (node (lf 1140924421) (lf 97318457409704) (lf 15101272277) (lf 69827243532351)) (node (lf 188435) (lf 139100905971885) (lf 17114587343) (lf 3227975)) (node (lf 29139809902597) (lf 15638143175) (lf 57731273498665) (lf 15033720928)) (node (lf 483375) (lf 53331750395921) (lf 1007715) (lf 15301697636))) (node (node (lf 13758472325) (lf 29140413874196) (lf 68725987057749) (lf 17249059040)) (node (lf 2147663880) (lf 4228259873) (lf 1153045214564909264) (lf 3277149)) (node (lf 125906229502117) (lf 876621) (lf 876643) (lf 123156577386536)) (node (lf 4094009381) (lf 6107619411) (lf 2056419) (lf 4094009381))))) (node (node (node (node (lf 1161947396767268868) (lf 15906250925) (lf 14295916691) (lf 1728691)) (node (lf 13892722831) (lf 6936804533563976614036) (lf 12839492372788973043788) (lf 3227907)) (node (lf 1532059) (lf 4161142816) (lf 15504023779) (lf 3277151)) (node (lf 1368103) (lf 1695949) (lf 2056427) (lf 138549740404776))) (node (node (lf 4630814725) (lf 4058562945784431820814) (lf 134705007206549) (lf 8523833435)) (node (lf 3422724115) (lf 4228358203) (lf 16980353229) (lf 3326235)) (node (lf 990895282450497676) (lf 14295801989) (lf 9003074085041039229124) (lf 3277179)) (node (lf 1384489) (lf 14027432133) (lf 1135037413930401964) (lf 15436636262))) (node (node (lf 4765048839) (lf 3288719377) (lf 122610110881943) (lf 68726725247036)) (node (lf 46732801122309) (lf 8389107771) (lf 140202833862871) (lf 3178813)) (node (lf 303139) (lf 15503909063) (lf 131407143297191) (lf 11274616867)) (node (lf 101716705222793) (lf 14027448519) (lf 1076488969238724782) (lf 14362173526))) (node (node (lf 9731907719) (lf 3557187603) (lf 8255152219) (lf 69826371108926)) (node (lf 5838659603) (lf 516155) (lf 53332555735073) (lf 3244363)) (node (lf 55528894275589) (lf 15638143185) (lf 7047258153) (lf 1925155)) (node (lf 1925293) (lf 14027448465) (lf 679987) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 15906349229) (lf 8043744303020015894674) (lf 16980549813)) (node (lf 927837190414786694) (lf 9002857884217955877012) (lf 139103053766869) (lf 3326211)) (node (lf 12550627475) (lf 1728707) (lf 55531981545509) (lf 3309923)) (node (lf 6912548903) (lf 1794255) (lf 7315693613) (lf 117659824472116))) (node (node (lf 11074117765) (lf 16040468655) (lf 9002984002601856041108) (lf 16980599003)) (node (lf 10403094675) (lf 8254906427) (lf 53332690001999) (lf 3326245)) (node (lf 12819030159) (lf 125907840311429) (lf 9003074083391570215076) (lf 92368640737296)) (node (lf 26940786647049) (lf 15906480325) (lf 7449927727) (lf 17047249022))) (node (node (lf 13355835527) (lf 401453) (lf 9076798002144061571222) (lf 9445872513900345131228)) (node (lf 117110136283283) (lf 8389107757) (lf 17114603743) (lf 3350935)) (node (lf 1351843) (lf 118211393151111) (lf 8781695141208057757862) (lf 1597475)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 7449747505) (lf 125359358771296))) (node (node (lf 11342520453) (lf 12148170899) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 117657878806662) (lf 8523341871) (lf 53332488618016) (lf 3178833)) (node (lf 99517413531813) (lf 972891882010476680) (lf 128108608659625) (lf 16912769148)) (node (lf 1532067) (lf 123709085556881) (lf 2007267) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 50583239802948) (lf 1135041811574325428)) (node (lf 114910844559501) (lf 3422871575) (lf 139103322218709) (lf 3227913)) (node (lf 12684845197) (lf 46734412128261) (lf 486445941139456068) (lf 3342701)) (node (lf 6912532487) (lf 1053962173398220994) (lf 68726792429645) (lf 12080472116))) (node (node (lf 13221798021) (lf 16040583343) (lf 52232641470535) (lf 16846119099)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 69825364418639) (lf 3309863)) (node (lf 122058542629014) (lf 56630687948871) (lf 56631493189671) (lf 117657408552976)) (node (lf 468400752277356552) (lf 8707854109071898083468) (lf 69826438291503) (lf 126458065109076))) (node (node (lf 1122313) (lf 401425) (lf 123709622509781) (lf 9335178535360133824700)) (node (lf 117110136283269) (lf 139100906021045) (lf 140202699579599) (lf 3293509)) (node (lf 1351717) (lf 14564253893) (lf 1908841) (lf 14362001443)) (node (lf 385069) (lf 1712209) (lf 60480387940400) (lf 138553498501216))) (node (node (lf 11611021453) (lf 33538661720085) (lf 68725987057755) (lf 9408965512754617893054)) (node (lf 2214764553) (lf 17114325167) (lf 1013431976714764496) (lf 3277139)) (node (lf 125906229469349) (lf 1044953874766004360) (lf 1925227) (lf 13087604776)) (node (lf 3288703013) (lf 5839167571) (lf 2023651) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 3154436111) (lf 117112149942421) (lf 2056315)) (node (lf 936845489248256136) (lf 3355754518) (lf 16980386013) (lf 3178773)) (node (lf 14832607373) (lf 14295867589) (lf 486445941139210276) (lf 3309935)) (node (lf 127004935774343) (lf 7315529805) (lf 139104127590573) (lf 14228676692))) (node (node (lf 2617319431) (lf 3288719401) (lf 51682885648406) (lf 68726792364093)) (node (lf 46732801122323) (lf 12550824091) (lf 123710025195735) (lf 3244331)) (node (lf 6509830161) (lf 1468229558850871302) (lf 468430992672604198) (lf 9664552976)) (node (lf 101716705222821) (lf 7449747535) (lf 131407143362735) (lf 139652204838996))) (node (node (lf 2751537157) (lf 97318457409680) (lf 123159866687700) (lf 69826438225983)) (node (lf 5838659603) (lf 16980091061) (lf 1843297) (lf 3293511)) (node (lf 55528894308389) (lf 15637995657) (lf 860263) (lf 15301640227)) (node (lf 876591) (lf 5436448785) (lf 1007699) (lf 15772450916))) (node (node (lf 918828891648401540) (lf 32988905898004) (lf 68725987057741) (lf 17249042656)) (node (lf 2147647496) (lf 4094042145) (lf 1153045214430691536) (lf 3293533)) (node (lf 125906229436549) (lf 745551) (lf 1007723) (lf 125355600674856)) (node (lf 7315234853) (lf 5839151123) (lf 2056403) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f2315c57f0c55 0x3e23fbc337095e 0x17cc14847f9818a 0x5ec16d8287850e) (w 0x1884332417b81a2 0x1fee1fb843e8523 0x1ff632085df082d 0xf523ffc5df0cc9)) (q (w 0x8bc266813b00a6 0x15c41b848018456 0xec61d8807e9007 0x195632c85ed0ca9) (w 0x98c32cc0c504f5 0x186c26b844a900b 0x14fc2f2829e900f 0x16c02f80069013))) (q (q (w 0x14ac2f785309017 0xbcc0c4829a8a57 0x1aa435f816b03c6 0x1a0434386830d12) (w 0x39407c4531800e 0x203e2d58662901b 0x20462fc85ff0cd9 0x1994409c5e10539)) (q (w 0x13342618396902b 0x20662f3843e902f 0x10ae21985f10855 0x193c219c5ff0859) (w 0x98c14e481b8c1a 0x1834316864e903b 0x20861fb8418903f 0x1912411c61b089d)))) (q (q (q (w 0x70c14548258c42 0x17e422941c3851e 0x13141a0844d889a 0x20a6193842e904f) (w 0x140c29d482b81ae 0x20be1fb843c905b 0x1c4a418c7250dc9 0x18b432947138e3a)) (q (w 0x20d62af85d89067 0x154241bc34900a9 0xd1c2284839868e 0x20f631086609077) (w 0x198241fc26304f9 0xc7c21448418bbe 0x211631086629087 0x114a423c62d0ca1))) (q (q (w 0x114e30d84db0692 0x5bc0bb87df03e5 0xd242264849829e 0x213617686649097) (w 0x20ca427c19f00a9 0x17ec14548338cf2 0x88c10f829a90a3 0x88e18f842a843f)) (q (w 0x195a429c2e5060d 0x1e3242ac4730b12 0x1baa42bc60f0c1a 0x78c1c286c30e16) (w 0x216e137828a90b3 0x1b1242ec3490031 0x10b2362c1e30d22 0x1ffc21e485f8806))))) (q (q (q (q (w 0x218e1fb841a90c3 0x194a432c5e50a35 0x7ca433c2df0c1e 0x183421648698c62) (w 0x17c4329486b894a 0x21be1a4845090db 0xc7c25180cd0855 0x21ce176830690e3)) (q (w 0x21d614786070861 0x21de30a8177064a 0x146a42ec30d10b9 0x5440e848798a06) (w 0x162432a487b829e 0x21fe313866490fb 0x106a440c62f08e1 0x1b0c0f148838bce))) (q (q (w 0x221626784fc8d87 0x74a443c5ab0ccd 0x219a444c571033e 0x42c238488b893e) (w 0x16ac29d410b881a 0x128c111488d8a06 0x2246176829a911f 0xb02449c2570611)) (q (w 0xc9429648958c0e 0xe144188718912f 0x226e316866c9133 0x1afc44ec7210d0d) (w 0x8342d3489f800e 0x7ca450c5270a5a 0x1b9a16bc2d705ba 0x22761c28007113a)))) (q (q (q (w 0x1b9a451c26304f1 0x177428c48a58e42 0x22a6258843c914f 0x22ae084849308e1) (w 0x149a456c26d03e5 0x18c430448af8b3a 0x98c14d48b184e2 0xb6417081f29167)) (q (w 0x22de0af851a916b 0x4ec09a82bb05f1 0x1a3e348868e8577 0x1a4620b85e30a2d) (w 0x105c45cc3130a4d 0x216e065885a9177 0x22f62b3815f0361 0x22ca45fc6210c81))) (q (q (w 0x178c20d48c185da 0x231631786089187 0xc2231ac63503e5 0x39422148c7859a) (w 0x232e2c986429193 0x13b2466c5cd0c85 0xf5c27748cf87c2 0x1a24343800691a3)) (q (w 0x9f42f3841891a7 0x235e083813691ab 0x191246cc06101f9 0xe8c32048db859a) (w 0x237e11e830691bb 0x7ca470c0b90839 0x31441f48e3833a 0x227e44f81e291cb)))))) (q (q (q (q (q (w 0x314473c5e104f5 0x1dd4474c8db059a 0x236c16688e691d7 0x1afe35f81e291b7) (w 0x1902476c5e50535 0x145a477c4190bbe 0x1b9c1c248f18bba 0xb6c16a81f28dcf)) (q (w 0x105c2ef864491e7 0x23de084847091eb 0x22c247cc63309aa 0x94c45e48fb8816) (w 0x23f6062827c917b 0x84a139c0b504e5 0x1a1c40548ff80ee 0x167c29446878d12))) (q (q (w 0x22442f086648d13 0x240623d84169017 0x1a063418681000d 0x18d2341c4b1105d) (w 0x52c47e46358b0e 0x135433b482f828e 0x241620686089207 0x105a483c4a909d5)) (q (w 0x38407e49098626 0x2436316866e9217 0xa7a487c2e50541 0x173c276491184c6) (w 0x24562f3829e9227 0xcc429649178882 0x246e2c586409233 0x48a48ec0c101fd)))) (q (q (q (w 0x1784322491f820a 0x1a8e39186a29243 0x1e22491c3310855 0x10b2492c77b0962) (w 0x4240914927894a 0x24ae05781349253 0x190a496c403089d 0x1c0a497c59305a2)) (q (w 0x12f4418c3851062 0x24ce2d986609263 0x14a249ac4c909ed 0x10aa49bc52d075e) (w 0x179428c49398626 0x14ea49ec27d1277 0x2506220893f8bc6 0x194430082030511))) (q (q (w 0x23409c4943840e 0x2516042809e811b 0x4a24a3c5ab0cc1 0x16f40f9494980ee) (w 0x102425f844a9297 0x253e2678670929b 0x1b4a4a8c5030a79 0xf342e446d38e4a)) (q (w 0x254e2f1853e879b 0x13fa4aac5dd0a75 0x256624d895787d6 0x205e3c58799102d) (w 0x13f2142c2850a5d 0x127427f495b8992 0x12fc24684f892bb 0x25862c5864292bf))))) (q (q (q (q (w 0x15424b1c58b0a3d 0x11024b2c187066a 0x11cc412495392a6 0x25a608382c092cf) (w 0x24b24b5c31306dd 0xc4c28d492d88ae 0xa4015828692db 0x8c402881a292df)) (q (w 0x25ce2d587b692e3 0x20f24bac04d0aa1 0x18642a849778b56 0x17bc302828c92f3) (w 0x25f630e855492f7 0x1132347c68f000d 0x20404f497f898e 0x184c0bf828c9303))) (q (q (w 0x26161a583749307 0x17524c3c4c71045 0x16a433b49898b56 0xbc094498b85ca) (w 0x263e281853e931b 0xf524c8c20304b9 0x125c2164993810e 0xe1445286d4932b)) (q (w 0x19c24cbc31d114b 0x266631a81f305ea 0x19ce33985f50ce9 0x19d6017820b0305) (w 0x25c21d8c0310761 0x53c33a497182a2 0x170e2c185c28ceb 0x171a1aac30d06a9)))) (q (q (q (w 0x160c2e245c78b06 0x103e187840e8b8b 0x209a199c30b0665 0x5440d1482788b6) (w 0x6960a881a48347 0x16922e4c5830b91 0x16042d345a58b02 0x60e0a781828b4f)) (q (w 0x6120c0c14f0301 0xafc1394185829e 0xafe2c183cc84e7 0x6621e6c5790b35) (w 0x51c0b441998292 0x166e2bd85b882d3 0x5aa282c57d0a09 0x51c0b6416b828e))) (q (q (w 0x114e076845282db 0x225a2dcc0691111 0x182c34448898c22 0x225e30889188d13) (w 0x200216ec2dd1285 0x51c2984801845a 0x1a3634680068a63 0x1a342c685000d)) (q (w 0x1aec0f140078d16 0x1aee35e81e28d17 0xe120f1c6c103c5 0x1b941c246bd8dc6) (w 0x1b8e37483848d83 0xe12372c6eb0709 0x1bdc20043858dda 0x1ba638885048803))))))) (q (q (q (q (q (q (w 0x18aa282c70f0a09 0x1ca431546eb8e4e 0x1ac639186b08c57 0x1a2a376c7230e01) (w 0x1c8c35e468b8e46 0x1b2639286c88d7b 0x1aea342c7250d09 0x1c9436046bb8e4a)) (q (w 0x1a5e39086968d83 0x1ad2355c7210d55 0x1c8436a46b58e42 0x1b7639086dc8dab) (w 0x1a6237bc71d0e35 0x1c7400346998e3a 0x78e38e81e2800f 0x1a6a371c71d0dc5))) (q (q (w 0x1c2c350469b8e16 0x1b5e38586d68d43 0x1bfa36fc70b0dbd 0x1c2c38446ff8e16) (w 0x1a36385868c8e03 0x1aba372c70b0dc9 0x1b3c35346af8d9e 0x1ae636786b88d4f)) (q (w 0x1b3234ec6cf0d39 0x1eac00c46cd8d9e 0xe361c680188d9f 0x62187c30f0031) (w 0x1d3c00c430b8616 0x1c2e3d480188e13 0x62186c30d0031 0xe2400c43118622)))) (q (q (q (w 0xe4e1c980188713 0x62387c7770031 0x1e7c00c47118f4a 0x1c763d680188e37) (w 0x62390c7af0031 0x1e9c00c47238f42 0x1c9e3d180188e4b 0x62394c78b0031)) (q (w 0x5c1cb40198e66 0x1cce3a88396802f 0xe5a007c00f072d 0x1dac39940138026) (w 0x1b3e3b586ce872f 0x1c22139c15304e5 0x1da43854709828a 0xc460aa83108e17))) (q (q (w 0x1412374c14d0dd1 0x1d243874505829a 0x1c463b087108e1f 0x1c7238dc7550e35) (w 0x1dcc390471d8ede 0x1c8e3ac87228e43 0x1c9a392c7650e49 0x1d3439447278eba)) (q (w 0x6639680188e53 0x24f216ec60f05b9 0x1624297472d82be 0x147a3a7c6470e67) (w 0x219413c475182be 0xc9c187477782be 0x125c216842b080e 0x99444f478b8c1a))))) (q (q (q (q (w 0x83c329479f84ce 0xebc2ff87a18b4a 0x206c306842d0856 0x80c0c247a3892e) (w 0x67c2b885b903a2 0x16e6131827a830b 0x15e40fd83a310b1 0x1e523d2c5190a36)) (q (w 0x95c18347a78b56 0x1eae2b287928f53 0x1f823d6c5650fc5 0x15943da47af8aca) (w 0x1e863d0864e9037 0x207c3168429075e 0x6da432c4970c1a 0x9e248cc25500c2))) (q (q (w 0xc4c218494382be 0x25842f089429337 0x267e2d48662933b 0x26862fe861f0aaa) (w 0xc6a4d1c2610539 0x19d409449a58da2 0x14642ee8640934f 0xfec1fc889c9353)) (q (w 0x26ae1ed84ee913b 0x129c4d6c20d0b49 0x19d430081290ca2 0x26b24d7c2870516) (w 0x194432982890766 0x9ea4d8c5f50bf6 0x81c43449b39106 0x1912434c6550ca6)))) (q (q (q (w 0x18b433849b591ce 0x26e62d485d4936f 0x1efc423890d0b12 0xb9416189b105da) (w 0x50412983070612 0x6c24d8c81b0c1e 0xb4a4ddc157030e 0x163c4dec68b0d8e)) (q (w 0x136c33b85a90baa 0xa9c30d862d05d6 0xc1c33e830905ca 0x9d426f814104a6) (w 0x26fe3dc87530c72 0x11524e0c0dd11a5 0x14f24e1c5ff068e 0x271628185ab031e))) (q (q (w 0x206c3da89bf1361 0x21fe256887e9363 0x26fe1ec83db0709 0x195a4e3c0cb0e35) (w 0x1e414785a50c02 0x183c094867500ee 0x272e2c685d29393 0x176a4e6c18f12a1)) (q (w 0xa9242ac4ef10aa 0x1ec44d889cf834e 0x274613689689363 0x274e07e82990369) (w 0xc224eac269113d 0x15ec2ea49d784a6 0x51c0d849d98af2 0x102445549db8292)))))) (q (q (q (q (q (w 0x2da455c62f09a6 0x9bc4eec40b01d6 0xa3a4efc0cb020a 0x1c541e649a39346) (w 0x227420b49e18dca 0x6d40b08515031a 0x38434749e3836e 0x3fc07e80c3017a)) (q (w 0x37405e80f893cb 0x17c02d868e93cf 0xa724f2c9e713ca 0x27ae06e89e984d6) (w 0x106a4f6c50b0bd1 0x11d420b49ef8172 0x11d425684ea93e3 0x27d630d89b693e7))) (q (q (w 0x13bc2ed847310f9 0xa5c28785e893ef 0x27e607e81b7036a 0xa724fdc3b30b49) (w 0x27b42ea49fd8bce 0x19dc14585a904c2 0x12a423580b9063a 0x11d42758419082e)) (q (w 0x279444e86d9137e 0xb942fd83db07b2 0x16c0798261053a 0x30c18e89f90516) (w 0x106420b846b0172 0x26fc23a83f909d6 0x69c15289e50db2 0x19da4f6c3db0ad6)))) (q (q (q (w 0x27fe2d489f989b6 0x18b40a089ed10a9 0x26c44ec89db0c1e 0x2e44d749ed8ad6) (w 0x26fc23a83f90832 0x183c0d382a513ca 0x5044fb84df0cfa 0x276c4ec89ed0cfa)) (q (w 0x26be4d8856b09be 0xec24d8c47b1355 0x4a421889c90422 0x183c25280d50cae) (w 0xec620181a70c02 0x3540948675051d 0x69c1d8860f094a 0x129406a89c88763))) (q (q (w 0x4fc1d889c98e6e 0x116421643b1834e 0x12944fbc0d513db 0xc6a500c4030c1e) (w 0x280e28b851902c2 0x281635e86f9090d 0x1afa500ca01135d 0x1a1e17589d30d0e)) (q (w 0x14fa503c4a50cad 0x1844e44a09831e 0xec40d3830713a6 0xec62b589af1402) (w 0x183c25280d50859 0x27261a08806935f 0x13ba500c4a11085 0xb7c1d84a0b87b2))))) (q (q (q (q (w 0x28362f0829a8763 0x1c82507c18d053d 0x28463f9800f0026 0x284e039806d0141) (w 0x174a4c0c0671301 0x94c1d84a158b12 0x285e28c87e28763 0x15e450cc57b0ba5)) (q (w 0x53428c875e9437 0x3844e04a1d828e 0x100c22c844e9383 0x212e076884a943f) (w 0x145a510c47d117d 0x17343314a238b16 0x289e23e84ee944b 0x15e42bf86430fd9))) (q (q (w 0x28ae31089609453 0x26fa510c58b1441 0x13bc31182ab0d8a 0x26a2516c6470c82) (w 0x1b0a517c58b08fa 0x6c42f4818904d2 0x105c34685150a16 0xfe4235805f00b6)) (q (w 0x13bc1ec89bf13c6 0x163c4d889db09d6 0x17641e284ec93c7 0x28c64ec89bf070a) (w 0x177431188a51405 0x19cc4f189b8914b 0x1fd451884db08ea 0xb9417689e713ca)))) (q (q (q (w 0x1f840a083071362 0x28b24f1c9d913b6 0x56c2ea8307044a 0x11f44ec8a2f0b16) (w 0xb3c4f3868693cb 0x5041848307058e 0x1a1e4ec89db13c6 0x1b1451684771461)) (q (w 0xb1c16783db044a 0xc2418385db0baa 0x1ef43da858b0282 0x276c4ec867f0d0e) (w 0x15ac1d884df04a6 0x1fd44e287e88d0f 0x27da4e2c61b0c3a 0x19024f1c4030c2a))) (q (q (w 0x3b443749e78afe 0x10bc193871d10df 0x100c30a80d513be 0x27163f089c508b2) (w 0x6dc28f805f0635 0x1b14153829093ef 0x8941834a2d8b36 0x140c4fb815b145a)) (q (w 0x1b0436887191406 0x139c2708a310d7a 0x22944b0864108ee 0x176c2ea83d907b6) (w 0x1c664ec89db0b16 0x1132452c2690bd1 0x3b41a4801309b2 0x124425183270e22)))))))) (q (q (q (q (q (q (q (w 0x100c22c842d085e 0x185406a89df0fbe 0x280e312864493ef 0x27da516c61b0ced) (w 0x104412989c50e32 0x1a1e2b583b10d0e 0x94c38c814113c9 0x1a1c3ab87c30f96)) (q (w 0x20aa1d8c3b10ad6 0x6240da46878c2a 0x16bc0c5853c8e33 0x86410d86629057) (w 0x27961528286938b 0x86410b8a0d1389 0x283635e86ee93ef 0x28c630e83470895))) (q (q (w 0x9418d868f0db1 0x1a0434f80c89467 0x28d62be85188d3f 0x5442c1823305ad) (w 0x28e62f2853e946f 0x28ee10c82170541 0x191a4f3c57913cd 0xc543484a3d83f2)) (q (w 0xb1c5014a3f8b2e 0xe6c47886409407 0x11429f4a418b2e 0x86c10b89509487) (w 0x17c06180fe948b 0x29262818518948f 0x106420e83151139 0xf041e2853a9497)))) (q (q (q (w 0x293e36c831a949b 0xc6a521c0431485 0x136c3fa4a518736 0x2956172829a94a7) (w 0x147a52bc5030a2d 0x121a52cc3a1074a 0x1b8c46986fd017a 0xb7c4f24a5b8dce)) (q (w 0xa3c300865294bb 0x15fc2bd866094bf 0x5240a5889094c3 0xba4314866494c7) (w 0x299e20a8a3294cb 0x297a534c3a50a2d 0x18543de4a5f8c1e 0x29b616f828e94d7))) (q (q (w 0x290a537c3470a95 0x100c2184a718a06 0x29d616f865694e7 0x29de17282c30605) (w 0x198253cc5890c9d 0x29ee25984ed077e 0x190a51ac5791469 0xc0a53ec59903f2)) (q (w 0x23c43214a7f85d2 0x16644538a7c91e3 0x229e02d890a8b33 0x1c4253ec0230365) (w 0x2a0600780170026 0x270a51ec1fb1479 0x19fc33849c38c36 0x6da4e1c9c31507))))) (q (q (q (q (w 0x20ea542c16100be 0xa7a543c40308b2 0x183c5354a898356 0x2a2e0c381b494d7) (w 0x100c546c0d50861 0x269e4d389e4951f 0x147a548c4a90899 0xe7c3484a9382ae)) (q (w 0xcd45484a958736 0x2a5e25986649523 0xc1a54cc2a70539 0x15f428b4a9b93a6) (w 0x18a43314a9d8af2 0x2a860768710953f 0x1ff2551c0170619 0x227a552c39b073e))) (q (q (w 0x11f42754aa7859e 0x2aae31186449553 0x1b0a53fc2c714fd 0x297211fc23f0492) (w 0x4c3914a5d81aa 0x2ab63e48017001e 0x1c3425e4aaf89ba 0x2ace1fc84169563)) (q (w 0x28c622c84031461 0xdd255ac6e10679 0x14443204ab7868e 0x56c28f4511882e) (w 0x19b42fe854a9573 0x12cc25686e49577 0x12cc25686e6957b 0x2b0623184bc957f)))) (q (q (q (w 0x28424f8c3f913e1 0x1efa508c7f3002e 0x16a43334ac389b6 0x2b1e2c585da958b) (w 0x1fca564c3dd09dd 0xa22565c5870cda 0x2b2a566c153029e 0xcd422a4acb8b06)) (q (w 0x180c2a84acf81b6 0x162c3484ad188aa 0xd245514ad388fa 0x33c1864aa38682) (w 0x1a1e201868695ab 0xc2256bc6230c81 0x13642254ad9859e 0x23141cb4adb8682))) (q (q (w 0x2316188830d02a6 0x68a40ac2ed1029 0x68e2a8854b0466 0x2b761ba802d06d9) (w 0x10ba56fc33306d9 0xb0c3234ae1819e 0x55c0c781b095c7 0x2b9e11b85c695cb)) (q (w 0xcf24fac9f51136 0x2ba62598abf0dba 0x4a2575c40b061d 0x20404c4aed80f2) (w 0x2bc651d830695df 0x2bce0a4814b053d 0x5a257aca45060d 0x13b257bc0230d56)))))) (q (q (q (q (q (w 0x11c19e4a4d949a 0xc7436b871495f3 0x165c18a87fc8e2b 0xbac0c9829a95f7) (w 0x2bfe0cb829e95fb 0x1b0c35f868d1382 0xefc1dd853a9603 0xc22526ca4d1607)) (q (w 0x65c29f424d849a 0x134422543398672 0x2c1e0758710960b 0x2c2618c80c30839) (w 0x190a585c5a90a79 0xc940c14b0d859a 0x2c461768302961f 0x1334589c3e509f9))) (q (q (w 0x4d411a808e962b 0x23e1c784c3026e 0x175211ac11d0135 0x103c3044b178b16) (w 0x2c6624b842a881f 0x25d258dc58b11e1 0xb3458d404b8096 0x2c762b2877e92eb)) (q (w 0x13ba58fc3e10bb5 0xc9c5874b2187c2 0x14463108510961f 0xc72591c3d706e1) (w 0x195a592c6810da2 0x157c4c44b278b3e 0x2cae25486709653 0x1c3a596c3f5087d)))) (q (q (q (w 0x2c3c2154b2f8196 0x2cc6072843e961f 0x1982599c0c50831 0x100c2144b358b62) (w 0x11741928428966f 0x2c3e22e8b0e9673 0x195242fc45710bd 0x3444c14b3b892e)) (q (w 0x140c2ac85189307 0x2cbe0688b2e967b 0x28f61678a3d0611 0xa744f5819313a9) (w 0x11a420c49d58542 0x52c14d4b3f88c6 0x3942204b418292 0x2676166899c9687))) (q (q (w 0xd621480350859 0x198a5a2c14101f1 0x98c2f448cd919a 0x34c193842a968f) (w 0x2d2e0bb828e9693 0x18642dd83430a95 0x229615588a4969b 0x11425a7c61d14dd)) (q (w 0xc942174b518c3a 0x8340c04b538c22 0x20ee30e883a96ab 0x68a5abc5250861) (w 0x133c3394b598ada 0x281e3068a0696b7 0x222a56fcadd15bd 0x141c4444b5d8c5a))))) (q (q (q (q (w 0x2d86192852a96bf 0x13aa5b1c60d1329 0x13743384b658282 0x10b41d6842e96cf) (w 0x2dae310884c96d3 0x113a5b6c47309ed 0x16925b7c44b00a6 0xb344024b71875e)) (q (w 0x2dd631d851696e7 0x13d25bbc0ed08a9 0x19c25bcc3d70952 0x149a573c66d15ce) (w 0x12c45b54b7b864a 0x28063068a0096fb 0x233a5bfc40308b2 0x61c15048cf827e))) (q (q (w 0x2e0e32d867c9703 0x27a436c5ff10d9 0x67c4bc48019002 0x212a4bcc34b0a0e) (w 0x13da5c2c4c908b6 0x16ac4224b8787d6 0x2e2e26784fa9713 0x3fa5c6c0b910c5)) (q (w 0xc942154b8f80c2 0x2e4e203842c9723 0x14b25cac2110b4d 0x133427b4b978a0e) (w 0x2e6e17683009733 0x193a5cec0db0539 0xe9c1d584290bfe 0xb3c4654b9f8c1a)))) (q (q (q (w 0x2e860b681b69197 0xa725d1c49d09ed 0x2e9e1318ba585da 0x17625d4c20f0b4d) (w 0xb3413c4bab84a6 0x2ebe03c80a0975b 0x105a5d8c1570a55 0xd2c2a54bb388fa)) (q (w 0x2cde1928b36976b 0x1ea25dbc409089d 0x2d542934bb98286 0x2d562f886030a5a) (w 0xc02429c8530ced 0x18342144bbb85ca 0x19e440f4bbd892e 0x12a427b4bbf892e))) (q (q (w 0x2f0e23986569783 0x6025e2c4c70cd9 0xb341814bc78416 0x2f2e036836e9793) (w 0xa7a5e6c0c51019 0x5c38d4bcf9032 0x2f463dd8013001e 0x2baa4e8c2f513a1)) (q (w 0x1874226844f06a6 0xd4c040884e95d7 0xb9c052889e909f 0x2f4e14d8afd053e) (w 0x152a5eac3f70881 0x118c1c24bd78c32 0x18745434bd9874a 0xbc41798858950f))))))) (q (q (q (q (q (q (w 0x2f7601b818097b7 0x1a3a4c9c3e71325 0x23d25efc0bf018e 0x2b44954be188fa) (w 0x17e433c894e815b 0xfac009492b8bfe 0xa1432b494f87ca 0xa1630185f10bfe)) (q (w 0x2f8e07288190539 0x193c10782b303e5 0x1a3c5ec4be58ca6 0x191413d86430046) (w 0x1e7c13d4be784f2 0x2cde3088b368f3f 0x2c1630d84091609 0x1ac0b8825b039d))) (q (q (w 0x3a4507816a82e3 0x1b0c35f868d0d56 0x2fae0ff864697d3 0x8e611c83d30b8d) (w 0x2fae1688beb04f1 0x3a414f80470881 0x2fbe068870897db 0x28763af858b1439)) (q (w 0x1a1a4edc25313b5 0xa40e8468788b2 0x162c4d4402982ea 0x2fce254843e97e3) (w 0x15ac4ed4bf58cee 0xfdc5e1841693b7 0x2106420843e97ef 0x26da5fcc8910ee1)))) (q (q (q (w 0x1dc4172861b098e 0x52c0a488911682 0x52433c8bf897f7 0x3943ab4bf98296) (w 0x52c0a48bfb053e 0x39414f4bf997f2 0x2ff60be868897f7 0x2d4a5ffc0e515e5)) (q (w 0x195a600c40308b2 0xc2423985890586 0xf840a184ef0bb6 0x5bc4564c0384ae) (w 0x1d9c0a282870516 0x7cc05782c0915b 0x5d40b782830e12 0xa2602c767028a))) (q (q (w 0x115438485430a8e 0x3014144860704de 0x1944274029915a 0x213c16b8028909f) (w 0x16a429e87630b7a 0x1d5c30d84db0cee 0x1d9c0a2814901ca 0xb9457980db029a)) (q (w 0x1cac5a089db0e8e 0x2fe43ad862d1806 0x151422a40298c1e 0x102c5f745458c12) (w 0xa0630782810a8a 0x15140ba840b0e11 0x151c0b84545851e 0x115438481f30a86))))) (q (q (q (q (w 0x1514303826f04da 0x16f442782d70502 0x19dc2d4853d0ec6 0x3943ab861b09b6) (w 0x1d1c601872b0052 0x36c5a089db05ca 0x5140a4862d15e6 0x1d6c307814d0ece)) (q (w 0x141c537402997f2 0x5c65318770828b 0xbb440740298052 0x15440cf87088503) (w 0x3943ab834713be 0x5dc2968329053e 0x1d8c3af86190a0e 0x15ac2af85650e8e))) (q (q (w 0x524014855702e2 0x19ca014c60f0296 0x11520b8c5a90952 0x151633b85438bfe) (w 0x12c43304709866a 0x11f4410472b8c42 0x14fc2d487088e8f 0x5340a4855f0a7a)) (q (w 0x1132384c4db0c36 0x1d8c26d834708b6 0x1c265ff87570e12 0x136c30d80291385) (w 0xb943848bff0eae 0x52414f80db1682 0x1d6e53187710296 0x19fc2af8b0b0ce5)))) (q (q (q (w 0x136c014814d0292 0xb943848bff0eae 0x52414f80db1682 0xa653187710296) (w 0xa6014875b0ec5 0x52630883250861 0x52428384a31141 0x1d8c3af8611064a)) (q (w 0x155c3b3855f0aca 0x67c1a58550829b 0x1d6e1d585268e13 0x1d7e014882f0e95) (w 0x16923b1c2c310f9 0x1dc61da87678422 0x194c32a81290c16 0x22b6252865290fb))) (q (q (w 0x22b249cc0b91271 0xf2427f48ad8c5a 0x121e1ce84868793 0x13fa4e1c4b116c9) (w 0x177c45449db88ba 0x13b2531ca7b0776 0x5041844a6f87ae 0x249e05c892695e7)) (q (w 0x1d4a4c7c55b131d 0x18344f6482f905e 0x2c2e25289ed8806 0x100c30684571329) (w 0x2d061d985a6932b 0x2ffc3ab8459105d 0x249a417c0290e96 0x2e441f49278c1a)))))) (q (q (q (q (q (w 0x52c493827c97df 0xa43a5882f028e 0x1d5c3af87530806 0x53450e492797fe) (w 0x1d4c201882f16a6 0x2e45ff87570ebe 0x1d2c0a5814704fa 0xa6493876d0052)) (q (w 0x2e520a3c3f11425 0x116459b414b876a 0x1d2e30a8a8e829b 0x29c23a9c55b12a1) (w 0x184459c47578ab6 0x1db61d48b9e8ebf 0x2f62417c0ed109d 0x11743c5484f8af2))) (q (q (w 0x22362ac888c8f17 0x612493c48115f5 0x19e443241858012 0x27862bc89e090cb) (w 0x27d250ec2ed1015 0x159451149f58c36 0x26862fa89a09447 0x2b622ccc1f70b31)) (q (w 0x18645414a71849e 0x153c2fb85529507 0x154e2ae89cc8a9f 0x28fa0c2c0690309) (w 0xe7454a49cd8902 0x29061ce8a40951f 0x20fa54ac4811549 0x11ec1c24aa582be)))) (q (q (q (w 0x140c45b4afb88ea 0x297c2ff8b56916f 0xb7c25286530caa 0x2dc42184b3781aa) (w 0x297c32a85ff041a 0x129406a82df10ce 0x156c45b4b398c1a 0x2d5e3b88128916f)) (q (w 0x290c44f4b958caa 0x9e410c82a7014a 0x22cc14f81b104fa 0x227e014818f04c6) (w 0x227c0d881f904f1 0x9f244fc18f04c6 0x6cc131889f003a 0x57c281818f0aba))) (q (q (w 0x1afa44fc5530af6 0x2e7e014857b0b1e 0x2c925ecc16704f9 0x19e444d4b258052) (w 0x2ffe0c7829e97f3 0x3016317849310cd 0x1102603c3af0ca9 0x2c02604c3ff01be)) (q (w 0xa7c14e8193054e 0xaa414d4c0b8052 0x23b429e4c0d854e 0x303e10d821911db) (w 0x2a02608c0e501f5 0x2945194a818fbe 0x304e01480ff01fa 0xff460ac0df087d))))) (q (q (q (q (w 0x1b4435e86810956 0x12ea60bc0290636 0x2b5260cc6c10e06 0x102422a4ad581ae) (w 0x11e420b4c1b8c36 0xa43478b25070a 0x39c135829e983b 0x120446e8416983f)) (q (w 0x19140128aa691bb 0x2a9e0148419082e 0x5b2610c2210b35 0x3945e74c2383ee) (w 0x309e2de854e984b 0x252a614c5bd0ced 0x252e30c85550b06 0x195a1e4c3c909f1))) (q (q (w 0x8842ec4c2b893e 0x177c59a4c2d842e 0x30be22b8bbc966b 0x26a439684150ea1) (w 0x30c60af85690b16 0x174c2ec81fb13c1 0x30d616786449867 0x23261bc13d0499)) (q (w 0x134226408d85ee 0x3ac5754c398092 0x2e00a800b0992 0x14641d1858f10b1) (w 0x253261dc0290a36 0x19824a6c61d068e 0x198a61ec627096a 0x1b8419f4c3f9026)))) (q (q (q (w 0x310e18b841a9883 0xa425a84b710b1 0x19661328658988b 0x311e1f783e9001d) (w 0x31262f786030861 0x312e276839d09d5 0x1e92626c55b0d21 0xa434047a58052)) (q (w 0x1e01480068d03 0x2272342c0290d09 0xa4347489d8052 0x234e01488d28d1f) (w 0x1b0a346c0290d19 0xa436246c38052 0x1afe01486be8d8b 0x1aea345c0290d15))) (q (q (w 0xa40f146bb8052 0x292e0148a4a83c7 0x8fa42cc02910b1 0xa44de423f8052) (w 0x299e0148a66937b 0x1a7a52dc02914b5 0xa4519469f8052 0x270601489c09467)) (q (w 0x2752580c0291601 0xa45e949d58052 0x2f6e0148bda97a7 0x2f9a3cfc0290f3d) (w 0xa45ef4be78052 0xa60148be897bf 0x6625f4c0cd0e1d 0x1bf2627c68d0d6e))))))))) (q (q (q (q (q (q (q (q (w 0x1f12243c4870dc6 0x5125afc7c316be 0x1a3436141458ada 0x18c340869298a3) (w 0x9f45ec815f18a7 0x315e34686ac98ab 0x6bc00f8c5982d6 0x315606288fd18aa)) (q (w 0x1c9a62dc4b70ccd 0x1f5400b800f0026 0x317634783848e4f 0xc0c18482e7047d) (w 0xa7c2f2853c847f 0x301a630c18f18bf 0x57c13e4c07875a 0x188c2cb885898c7))) (q (q (w 0x319632286470c4a 0x846108820f0251 0x120a471c15111c5 0x3162633c6bd0df2) (w 0x316613c827b0046 0x16c433083bd0ba5 0x31ae0b1827898d3 0x18740cf83530aa1)) (q (w 0x12bc25586e698db 0x31c6072829c98df 0x127c32a4c7384c6 0x31de0af88d498eb) (w 0x16042c3860b0ca1 0x31ee23e841898f3 0x11cc23e86550fdd 0x15b45bd4c7d8b02)))) (q (q (q (w 0x16142c0861116f7 0x161c306865098ff 0x31fc3ef4c818b02 0x31c61308c709907) (w 0x12a45654c858512 0x1b9c36e833e9597 0x161c3078650990f 0x63c14d4c898b02)) (q (w 0x32360c781b49917 0x2072645c2631915 0x4fc5904c8f81b6 0x11cc63b8a809643) (w 0xe441c5865518f2 0x149a63bc581072a 0x16142c083250c22 0x324606280fa98f3))) (q (q (w 0x14fc34785ad1569 0x106c2f183fb0a7a 0x2ad62b0886300b6 0x2e406282870f31) (w 0x1e1419287bb156a 0x55c00f852f0626 0x16142c081b1036a 0x1e1255ac7850ac2)) (q (w 0x28341f14c93831e 0x12c425b839f141b 0x262442085d9187a 0x2ad264ac5770b56) (w 0x160c5ad4ab59926 0x105c01289969927 0x15dc1fb8821187a 0x116c5564c978b56))))) (q (q (q (q (w 0x13f427d8473192e 0x16441eb84a9077a 0x18844c485d90cc2 0xe2c64987f30b56) (w 0x1e142b083950722 0xc94297438b8f76 0xe4630885850b02 0x21621cac45d09f9)) (q (w 0x63c6124c978b26 0x326e05d8a329933 0x1eec3cc80c518ed 0x2cee2c08b3b1912) (w 0x6d2591c3351645 0x15cc63c4c7780c2 0x327e3fd87bb193b 0x27e2650c2c90b71))) (q (q (w 0x2e40a44ca38c36 0x11c4694ca581f2 0x32743ef4ca78dce 0x18643374c9d8b16) (w 0x32ae19a854e9953 0x3102656c3ff0d3d 0x281c3f74c418d1e 0x2c5e58b87ee995f)) (q (w 0xcd4658c0e5122d 0x1f242a6854b030e 0x32ce2c18585169e 0x149a65acc7f0f75) (w 0x16040f3852917ba 0x15c412e4bdd8b0a 0x1eea65bc1ed03ce 0xfd41fb86090c2a)))) (q (q (q (w 0xaea65cc5850b0e 0x972027c053009e 0x105a65dc1ed03ce 0x39440a4cbd913a) (w 0x18644294cbf8962 0x330611e887290a7 0x161c66088530fe5 0x1f540a08583047a)) (q (w 0x161c306864e90a7 0x21242944cc18b02 0x16040f881ed0fbe 0x5041834cc38b0a) (w 0x34406586ce998b 0xb9418082c3050e 0x160c2c386190cee 0x6e40dd819f047a))) (q (q (w 0x3441864cc79976 0x17ac09b854b015e 0x98406d82870512 0x2e6c44882a10586) (w 0x331c3f982f905da 0x61c0cf81bb0372 0x7c40f6876b0b06 0x2be65d823d0b0a)) (q (w 0x3940dcc9fd1685 0x1fcc3e482ed0377 0x153c30c861d066a 0x16142c180af0a9a) (w 0x15342f58c2a815f 0xb0c16681870fde 0x160c2c383011166 0x27f611e85850b02)))))) (q (q (q (q (q (w 0xbb43f986190ced 0x331e2c1858705ca 0x214c05789fd0f31 0x30ba057ccb7198e) (w 0x100c01a48538806 0x21824fec4970c1a 0x218630c87f305da 0x30ec35981fd0d75)) (q (w 0x16cc2ee86270332 0x199c42680430b62 0x202c40a8b9b14ca 0x14cc11e857705da) (w 0x155c05784a9034e 0x30be65d856f0fbe 0x1fca50eca1d0fe5 0x79c2a7894b185e))) (q (q (w 0x16140f8876b0b06 0x6f45eb8a1c985f 0x16142c18c2f030e 0x6f605784a91976) (w 0x6f465b85491965 0x1524430854c8a93 0xcd465b83470f92 0x160c05784a9037a)) (q (w 0xb2c63540af8b0a 0x2c0c57e8858837b 0x1774313839f0402 0x26242ec8a9f0bc2) (w 0x15dc2af85ab101e 0xbb405787e7047a 0x218611e8b9b0a93 0x177429d843b1929)))) (q (q (q (w 0x157c2d5880f0cce 0x287605787e7047a 0x2e414581bf051d 0xb0c17d80e501f2) (w 0xa7c29c8b42837f 0x25842ea85e10bbe 0x19cc33c87ef0b16 0x3940a087d5099e)) (q (w 0x2bc3f3823d0b06 0x25b64b68430985f 0x6fc617cc2f0611 0x1f242fd823d05ca) (w 0x156c43087f30c36 0x2bc3f385eb1986 0x14e46158b1698d7 0x3940a082a10faa))) (q (q (w 0xc1c18082c30376 0x161c661855b18d6 0x2bc3f3823d0b02 0x21843f9861b0f92) (w 0x8f46174b178bd6 0xb0c1668cae985f 0x3192635c5810b0e 0x11ac37584bb09c6)) (q (w 0x110421f85e9066e 0xa7c0cb88d307fe 0x1c0c0f186bf0a06 0x2f4a0f1c5770d76) (w 0x59c0f180e90532 0x9e413d82e702c6 0x8f42bb83010612 0x2bc3f3826315fa))))) (q (q (q (q (w 0x9405f88d283c7 0x11cc5f68821082e 0x1fbc3dd865707ee 0xb341628c6b0d7e) (w 0x161c0f182c30596 0x98c57e85810aee 0x1eea375c0af0fce 0xb3463587ef17ee)) (q (w 0x55c18982790586 0x1bac3ef85290a4e 0x1f2458b879904c6 0x17ac43087f30c36) (w 0x2c5e2c285810b0e 0x26ca5fbc1571145 0xc4c3dd8c65818a 0x14a42958611192b))) (q (q (w 0x2fde2c2858117ee 0xc4c23980c50839 0x1eec30585270cae 0xb0c1668c6b0fde) (w 0x16142c0858717ee 0x31ac06287ba97ef 0x8f41eb85da995f 0x29343ab889c996f)) (q (w 0x1064664c14101f2 0x15dc18c8315195e 0x2bc3f385030ab6 0x195c2398c6b0f76) (w 0xb343f78c2b0faa 0x32be2c382c30b02 0x32bc28d82770839 0x16042c3865708e6)))) (q (q (q (w 0x1f9c3ef85030ab6 0xb343f782c3015e 0x1f52657cc6b0f76 0x156c2bb845b1992) (w 0x332605787e70a06 0x1f9c665c1411499 0x6544a84ccd815e 0x15dc42c889d0b5e)) (q (w 0xbbc407419587f2 0x19e437c87f30d16 0x65466687d5090a 0xfe423983a50caa) (w 0x59c20d841d0bbe 0x15dc28d851704ee 0x1f9c281855b0b02 0xb1416582c3015e))) (q (q (w 0x31ac3dd82cd0fde 0xfc40388376832b 0x7b40f3845b04be 0x30ec23a88d4999b) (w 0x4a42d685af0172 0x32dc04b88350a2a 0x97c038837707ae 0x8f42bb81ed03ce)) (q (w 0x2bc3f385030ab6 0x22345654cb78626 0xdcc1eb833509d2 0x192412f807106ee) (w 0x7b40f38cb708e6 0x192618980af0fce 0x106423a82eb10b1 0x5046648307149a))))))) (q (q (q (q (q (q (w 0x33343ea8649018a 0x6541898319062a 0x31ac3f787bb195e 0xb0c16582cd058a) (w 0x156c58b823d0aee 0x1f9c5fb87df0a06 0x27e43f94195815e 0xb942c1858705da)) (q (w 0x161c26386768c93 0x2e6c3f949f98b06 0x65432483009597 0x19da0cacb17047a) (w 0xbb43f98caf899e 0x32de2c1858705ca 0x1fcc12f80911439 0x1fbc24f86550cf2))) (q (q (w 0x32dc18082c3059a 0x8f42c081ed03ce 0x234c0638bd8996f 0x98c57e86bf1993) (w 0x161c5fa875701ce 0x2bc3f385770b06 0x39c6644bf587ee 0x2bf414e8bed0d7e)) (q (w 0x31ac3dd83f704c6 0x15dc18082cb058a 0x332605787e7047a 0xb146358bf50f75) (w 0xb9417687f30596 0x2fdc3ef87c91992 0xbb40f18195162e 0x1f7c0ca87c91992)))) (q (q (q (w 0x2bcc3ea419597ee 0x161c33b823d099e 0x8f45dd8b170b06 0x330a0f1c23d1596) (w 0x3112565c7df0c26 0xbb442688450b6e 0x2bc3f385770c42 0x2fd621d82a09777)) (q (w 0x11e425d4bf7931e 0x1104553833708fa 0x15dc2f4826b052e 0x2bc3f381970326) (w 0x146418c8168852f 0xa5c31d863d189a 0x1afc35d86ab0e06 0x140c2bb8bf70326))) (q (q (w 0xb3c05787e70ab6 0xa5e0d38be3058e 0x12a42678aa90fa9 0xa5c17282fb0cee) (w 0x2eec3f985830b0e 0x1eec16782c7139a 0x183c30a8cb90fde 0x1f9c2ad87990be6)) (q (w 0xc4c5114297815e 0x1fcc5fc83710fde 0x28743ea807107e2 0x50419a84a90e82) (w 0xc1c0dd8be3027a 0x140c11e8583037e 0x6fe05787e71596 0x3e250ec02302d1))))) (q (q (q (q (w 0xb9c17d86bf15ee 0x15dc0fe80e5053a 0x13b43ea4af7834e 0x1fcc33b84a9099e) (w 0x161c17282ed05f6 0x31c40df4bbb8b06 0x1f2456581e3052e 0x313658b81950f32)) (q (w 0x12a419a83fd0879 0x2c0c33b83710dca 0x2eec36187f307ae 0x313417282e705da) (w 0x146418983a30402 0x160c2c38af70a36 0x98457e85030aee 0x156c0f18297037e))) (q (q (w 0x1e6405787e71596 0x2bde3e48b17032a 0x71c4b780690d9d 0xb0c0df826f15ee) (w 0x1f2456581e3052e 0x6fe0ca8799162e 0x71e0fe82010a31 0x29040a0813d07c5)) (q (w 0x15dc35d86f1137a 0x176c2d785ad038e 0x1fbc163858b0baa 0x136c0a087d517f2) (w 0x156c281823d0b06 0xc1c3f980af0fce 0xc042a4823d0c92 0x2b2c58b823d0c92)))) (q (q (q (w 0x6560df81950f32 0x1924176861b0fe5 0x161c30d8bc4837f 0xb2c36241e38b06) (w 0x28e44484549858a 0xb3c42c4649831e 0x331251cc2c712df 0x254a57bc23d037e)) (q (w 0xc224a9c33b01d2 0x234c35f814103fa 0x331417382eb12a6 0x15dc57b87c9183e) (w 0x7c05787e7047a 0x79c0ca825c95ef 0x2bdc0d8419583da 0x1f9c11e818f191a))) (q (q (w 0x2bde0ca8557015e 0x2c5e172823d1989 0x1e6414482c3185d 0x17ec30d87c90dd6) (w 0x1f7c58b866f0bd6 0x155c2c185870ae6 0x1e140e481c10cb6 0x26f2375c19515ee)) (q (w 0x281c3dd81c7179a 0xc2431c85030586 0x161c2b9867f0fbe 0x1f9c11e85810aee) (w 0x97426f8557015e 0xbac3e481ed03ce 0x50446f81bf05ce 0x1afa375c1950dd6)))))) (q (q (q (q (q (w 0x2bde0b488df8d56 0x2c5e31184790c81 0x1b4c3608bbb94a2 0xe6c58183e30de2) (w 0x146428b85db004e 0x1f9c281823d0aee 0x15cc3ef858b015e 0x9743f780910aae)) (q (w 0x7b40f3867904be 0x24637587d5032a 0x2d6a057c5730329 0x97212fc58305ca) (w 0x2be0f681e7015e 0x1b4e0c78bf71931 0x1e6464285eb052d 0x8f418082c3059a))) (q (q (w 0x32ec0e481c104be 0x2440f187c9032a 0x2bc3ef86eb0faa 0x17ac65b8798815f) (w 0xc0416186511912 0x97c11e85810b0e 0x1f5404881e30f92 0x24605787ef0dd6)) (q (w 0x24604888610fe5 0xbb43248bf51015 0x69c12e40af831e 0x7060ab8278832b) (w 0x23a214bc5af10b1 0x57c59e464988fa 0x218631086428dd7 0x305a581c21d10b1)))) (q (q (q (w 0x93c42c4b5b804e 0x2fd61768b88978b 0x21625fbc15704fd 0x234a60bc58f0b1a) (w 0x2ec5804c2f950a 0x1afa638c0c1189b 0xcc0c04c859382 0x232625888c89913)) (q (w 0x32de0ab88e50f75 0x28c65cc0810d9d 0x330e13282789977 0x3326264845709ed) (w 0x11e45594ccd8932 0x56c12481b6999f 0x27c65d868e99a3 0x24402b805f00b6))) (q (q (w 0x30c44ef87989977 0x33345c287bb0d9e 0x4f43a080911426 0x37c05e80fa99a7) (w 0x64419d898e99ab 0x1e6416f8a068323 0x14bc1c88c9499af 0xb0c16f87990302)) (q (w 0x161c0f3860b1856 0x2a7a64ac5850b02 0x1bc435d8cd985d2 0x163c1dd818b07c6) (w 0x32543ef888d0ea6 0x16ac4c48835073e 0x1e14129856b0aee 0x1f541f880911426))))) (q (q (q (q (w 0x2f523a9c13d0e82 0x32ec07181b5008e 0x15dc373838511a6 0x163454785da992b) (w 0x1b3c0518c9519b7 0x27c25b84b50102 0x11741b587c90f76 0x24425484f708b6)) (q (w 0x33762b58a8507e2 0x16c442c86271099 0x17642c7858d0b66 0x299412985770bb6) (w 0x8843624cdf8ad6 0x189c66881b50cc2 0x1bc437a86c11976 0x244509857707c6))) (q (q (w 0x4f43a087d507e2 0x116c49a4ce194ca 0xeec59a843c99c7 0x1eec3a88cd6966b) (w 0x33842c68a8f0736 0x337466bccdf166a 0x16042c3856d0fbe 0x24450982530ad6)) (q (w 0xfc467187c90fce 0x1f5424f813d0e82 0x16042c38cd699bb 0x338c3e482530ad6) (w 0x127c09e874107e2 0xb7c6154cd78faa 0x161c3058bdd19bf 0x32ec66a4bdd8b02)))) (q (q (q (w 0x336c2bb8385192a 0x12d427b845d0f76 0x2a1466b84a9096e 0x1f2466e8bdd0fbe) (w 0xfc4509875319c6 0x1e14129856b0122 0x1f5424f813d0e82 0x161c3078cde8ea7)) (q (w 0x1d4c4394bdd8b02 0xa423a9c78504a6 0x16cc520885908c6 0x31a432082c705f6) (w 0x162c4b085d50bb6 0x325631088cb0aee 0xe941c284791969 0x16c436286450c86))) (q (q (w 0xa4433082ef05f6 0x1884465857714ca 0x15ac1298c950fbe 0x335630e8144996b) (w 0xc041638c450f92 0x17642c885b30cbe 0x94c2bb85830bb6 0x335e2b586211196)) (q (w 0xbec66dc5cb1089 0x13ec23988250c82 0x32d42548cd707ae 0x94c64a87df0c42) (w 0xe541c54cb58ad6 0x2e2425483d705ca 0x1f9c2d58947106a 0x94c2b58c95196a)))))))) (q (q (q (q (q (q (q (w 0x19ec43986210f0a 0x196c12987530fde 0x21121c5c7850faa 0x6da1cac859054e) (w 0xc4c0ab886301ee 0x2d3c29385290f92 0x16142c085830ada 0x3dc0628ba08ea7)) (q (w 0x2acc59f86a9004a 0x2e862bb88590d16 0x150264ac26b0bd1 0x16c42ec4cb5831e) (w 0x162c6414cd7877a 0x33762d58c838fce 0x13da66fc39d18cd 0x2f743cc4ce187e2))) (q (q (w 0x13bc36289be99cb 0x80463e82e905de 0x19f418389f30586 0x196c2bb81410612) (w 0x30c4cb4c7d89be 0x33a620b841919cf 0x172c33085df0c4e 0x15dc27483db07b2)) (q (w 0x1afc0c688d299d7 0xe2c1298c7c99db 0x19f46604cef8f0a 0x137c32d84eb08e6) (w 0x33ce3f78cf18282 0xc6c51888b70fcd 0xec455f87990daa 0x15dc2848a850b1a)))) (q (q (q (w 0x1f2425487bb0ad6 0x12940a64cf58962 0x1fbc67a87df19ef 0x1eec67984b10f92) (w 0x1e141c58cef04a6 0x32ec4e080fc99df 0x291c4df86e71426 0x2442bb814113e6)) (q (w 0xf6c1eb85d50b62 0x15ac2ed83e10e82 0x33c43dd4cbb84a6 0x1f9a678c7ef1976) (w 0x94c4c48cf39462 0x33c425484b10f92 0xe2c6778cbb0f76 0xe524c4c7850ad6))) (q (q (w 0x12cc63e82410b9a 0x11f44128ceb095a 0x16442c9858b0aee 0x18844a38c82872b) (w 0x33745ed884498fb 0x12b42c885930aee 0xe543dd8c7d0966 0x24cc153896e872b)) (q (w 0x11dc63485770522 0xe54320864308fe 0x33ca499c6210ad6 0x13843e485d30b56) (w 0x1eec49984a90962 0x18841ca864108fa 0x1e142b5838b1312 0xe5612983008717))))) (q (q (q (q (w 0x2cec1618c9305ca 0xe2c3f987850cf2 0x25be07287fa9267 0x2cee30d89898f92) (w 0xa9455a87530fcd 0xb0c16687990c26 0x27e417283070602 0x1fcc59d896f0f92)) (q (w 0x1fbc3c2856b0716 0x1d4e3c282531266 0xcec02f8c1f1839 0x1f9c5a18c8d031e) (w 0x2cee1fb85770c32 0x3945d08c2d0541 0xf142c885930b16 0xc04163863f0bb2))) (q (q (w 0xc1c3c2856b05ca 0xf1459d867705ca 0x1fcc2c185870bb2 0x15ac2c8858b0716) (w 0x1c6263ec4a90f0a 0xb1c4108ba101ee 0xb9418383010c7e 0x31f41de8b3b0cee)) (q (w 0xe2c3f985830b0e 0x15ac2c885930b16 0x1f7c3a984a90f0a 0x1c6649987ef0b16) (w 0xa9455a81450fcd 0xb0c16687990c26 0x186c4fc82e50602 0x1fcc2c187190f92)))) (q (q (q (w 0x1fbc2c587df0716 0x5163c282531266 0xb942c18587195d 0x186464c87e68e33) (w 0x186c4fc47198e32 0x1c6617287190f92 0x126406a8b0f13c9 0xb0c635879913f3)) (q (w 0x79c38c8ab58602 0x1eec1c587f30f0a 0x2b941c84b3b828a 0xe463c286190fce) (w 0xe4433b82e51569 0x161c0f38b3b0952 0x1f7c0a287bb0b06 0x15ac1c587f30b16))) (q (q (w 0x94c49987ef0f0a 0x1c643f941458f0a 0xe463ea87850716 0x25bc3ef8cd30f91) (w 0x5142ed83d70ea6 0x1e1449987ef0ad6 0x1d4e0f389f88e33 0x1e643a987190f75)) (q (w 0xc1c18082c3059a 0x1f5449987ef0722 0x1afa1c8c78504a6 0xa7c46985e11196) (w 0x63c02f805b183e 0x1f9c1738c8d01ca 0x19dc30d86190f92 0x160c2c382e5044a)))))) (q (q (q (q (q (w 0x12a41c587f30aee 0x1e142b585d50722 0x1f5449987ef028a 0x188c23186408e33) (w 0x1b0454a87ba93f3 0x12ec3cc87030ea6 0x15dc18082c3059a 0xf142ed89f90716)) (q (w 0x5143c2856b0baa 0x1f541c889330fde 0x5163c282530e32 0xe463fd80f11041) (w 0x26fa38ccca30f91 0x1d4e27584ed08ee 0x61c0c7894b0fcd 0x3942218bcf066a))) (q (q (w 0x16140f8876b03ce 0x1c643c2838b0fe6 0x1fcc2c1858705ca 0x38c34747198716) (w 0x1854304493381be 0x1c646624ab58f32 0x7fc3614719828a 0x26fc29e85db044a)) (q (w 0x1a3434785e504d2 0x16c0d88c1f053e 0x394646818f00be 0x18643e487e70956) (w 0x161c17286770c36 0xe2c3f985770b06 0x12a40a287850ad6 0x5160a28cc50e32)))) (q (q (q (w 0xe2e31282c90c85 0x51238cc3d910b1 0x33920a2c78504a6 0x19e412f47858596) (w 0x1f5412fc2ed0fe6 0x125c6604ae597c6 0x2b9657287ee9677 0x199c4e085b30d7d)) (q (w 0x3143f9829d17b2 0x2fe416282630fbe 0x1e642f5860b0f76 0x2f746158a070992) (w 0x161c18082c30f0a 0x6fc2c085770b06 0x1fbc3ea8ae50f92 0x1fbc12f8be295cb))) (q (q (w 0x78e33c81e284bf 0x202c40980430331 0x29942d586bb0d66 0x69c2bb86650cce) (w 0x6fc122824f028a 0x2162332c1e30fe6 0x19943e44ba183f2 0x1fbc3ea8ae504be)) (q (w 0x1f9c2b8854e84bf 0x61c0a28583128e 0x9c60546658bbe 0x288c28c85d503f2) (w 0x14e43ef858b12c2 0x252c3f3855f193e 0x178c1ff86650fe6 0x20640c383350bbe))))) (q (q (q (q (w 0x3945e78443087e 0x15dc0f8876b03ce 0x2b9612f81450b0a 0x2b94605c1bf0f91) (w 0x31ae2b88cb29857 0x98c55a4c7d828a 0x24b406d829d04c2 0x24b62c285870806)) (q (w 0x1e643ef85731595 0x1eec0a2880512c2 0x1af419c8680956b 0x19040b484790d52) (w 0x162c4e68b3d0a06 0x5d40e785730fbe 0x694367801b00de 0x2442bb845b08a6))) (q (q (w 0x1f9c0f68145034e 0x14ba0d2c7991196 0x1f7c42483398c26 0x1e644ef81a488a7) (w 0x31f44f58ab5059a 0x186c263892d0f76 0xb3c1278300834b 0x1e640bb8338939b)) (q (w 0x9c18c88e50fbe 0x2c04061841b0626 0x17842ef862515fa 0x5142c285810aee) (w 0xce42af81a48673 0x1eec63e87e7139a 0x1fcc263861b125a 0x97c3ea89eb0522)))) (q (q (q (w 0x97e6158ae50f92 0x155c2af8b4f0fcd 0x13b255ac5850b06 0x7ec2e94ae5937e) (w 0x31f618988629857 0x145c29d804716b5 0x15dc59e850312a2 0x320e307879896b7)) (q (w 0xff41ec801d14b5 0x13b462580f901fa 0x110c21f804709d6 0x97c2bb8bcf0282) (w 0x32dc3cc4c9381ca 0x2b2c3058c790a52 0x31e62ab85650fbe 0x51464cc61d18d5))) (q (q (w 0x324e6498c0a995f 0x216432b82c51905 0x11cc23a83d90586 0x312c181824f048a) (w 0x50466284eb09da 0x97c2c085770b0e 0x195a641cc930fde 0x1eec23982c30c1a)) (q (w 0x50464184eb0606 0x1fbc12f85810b0e 0x32643f34c839926 0x11f41c88aa89927) (w 0x2f260a08bc88723 0x162c320847f16b5 0x327c29c83370fbe 0x19943f9894b0fce))))))) (q (q (q (q (q (q (w 0x10fc0c383350bbe 0xe440728bcf0886 0x16140f8876b03ce 0xe4612f8c83028a) (w 0x320c0a289771925 0x1fca332c3910f92 0x161c17286651946 0x19961c887c90b06)) (q (w 0x11cc4f18bc90f31 0x50455484eb0f76 0x97c1c887c90cca 0x26243dd425f9906) (w 0x1f9c3ef8c7f156a 0x97e12f855f0aca 0x12121c8c0c519c9 0x13da332c6e30dfa))) (q (q (w 0xe8433246fd88ba 0x218c41083c11313 0x15dc1c88bd5167e 0x3943ea87ef04be) (w 0xbb46398ce496b7 0x1eec59d86790fe6 0x2cee3ea87ef16b6 0xe842ed82ff18c9)) (q (w 0x1b0a5adc39d074a 0x335c54f824f048a 0x1be437f86bd0b62 0x2cfc2bb8b5b090a) (w 0x2f743cc839104be 0x14c237fc7d50fde 0x1e1416285b11496 0x9ec3318043004e)))) (q (q (q (w 0x1e6414d829d11fa 0x10745ee85e70bbe 0xbb44f586ff0832 0x78c3f983910aee) (w 0x1f543f78b3b0f92 0x1e641318c548a63 0xc1c3d4878517ba 0x38406e82ed0606)) (q (w 0x1fcc1c880f901fe 0x2cec3e481e30a62 0x2bba1c8c7d50fde 0x46c06686cf00ca) (w 0x514048813d0e82 0x27f421682c31622 0x183422b84030cae 0x1fcc1c887bb092e))) (q (q (w 0x161c59d87c903c6 0x78e3ea87ef0b02 0x2f4061804111a5 0x3944068b4301fa) (w 0x97c2bb83f718de 0x27c5098cb88723 0x13bc1eb807113be 0x300c3a0865708e6)) (q (w 0x2442c085870c1e 0x6fc18182c3028a 0x10c62a45318282 0x98c45987f901fe) (w 0x14c43d48799018a 0x6fc18389eb049e 0x5044d883910f92 0x245a1c8c1e30fde))))) (q (q (q (q (w 0x14c60728041007e 0x1b3e637869700c5 0x97c0a281a70aee 0x11cc53a46ff803a) (w 0x16042c383db09de 0x300c29886fe8e83 0x161c07280f901fa 0x1eec30681410e82)) (q (w 0x1bfe3f781e30722 0x18241308b9d143d 0xb0c640867d0c36 0x16142c381bf0606) (w 0x183426f825f0952 0x1f243a0c4030282 0x1fbc1c887bb0dfe 0xd8c0e946ff83c6))) (q (q (w 0x1294151843110d6 0x15c0c386770bf2 0x3f414f82e50172 0x3941318c7301f2) (w 0x161c3e484b10fe6 0x12a40a280910b06 0x1e640a0860d04be 0xe443dd86ff0e82)) (q (w 0x1fbc63c87ef03c6 0x78e0a285850b02 0xa821c8c3f109f5 0xbb425a88dd194e) (w 0xfdc0f185770c42 0x2f412f83c101ca 0x15dc60c46ff8186 0x162c18984528e83)))) (q (q (q (w 0x7b423189f91566 0x5142c2858103e2 0x2fb2229c1e304be 0x1c0c46e86850bc2) (w 0x78c37f84bb0e82 0x97c1fb8b430782 0x1bfe22980c3017a 0x9ac05582ad0205)) (q (w 0xe14353868f13d6 0x12042988021055b 0x1bfc43188211822 0x15dc0728b430782) (w 0x78c22983f704be 0x1aca229c7990f92 0x66413486a78d76 0xa8414e85b3008e))) (q (q (w 0x232c0dd8b89108a 0x69c2bb862105da 0x176237fc1e3028a 0xf041e281bb05fa) (w 0xe742ed4785877a 0xbec17e86470fdf 0x21244d149178b22 0x19142c582c305f6)) (q (w 0x7b4311846313f2 0x78c12f814503e2 0x190417f87ee83db 0x164448b88130c86) (w 0x1e1406a81ed0e82 0x39430a825f0dfe 0x32744fc41ed83c6 0x21260f1825f028a)))))) (q (q (q (q (q (w 0x1f9c1e083c51281 0x1d062548cc70e82 0x18a4d1c9eb0d3d 0x1aec34c82cf186e) (w 0xde425d87030e0e 0x268c17382eb0e82 0x3f400e85311092 0x15dc07286ff01f2)) (q (w 0x78c12f8145034e 0x114c3cc87bb03da 0x188c5f341ed8f92 0x2ec3f38741032e) (w 0x16e414f8cc7122e 0x39463986ff0f0a 0x12a42bb82cd04c6 0x7b40f187c904be))) (q (q (w 0x19041ce85d288a7 0x7040e646998b22 0x61c02b82a3059a 0x98c072829f01fa) (w 0x1f240f6827508a6 0x2460f181450122 0x24b43dd83390349 0x1f9c5c487f30c36)) (q (w 0x6fc4e689eb195e 0x1f540f1825f0952 0x116c27c40918122 0x6fe3538198834b) (w 0x302a0e0c69910b1 0x324a0f6c25f0962 0x12c43e481ed1712 0x78c048825f028a)))) (q (q (q (w 0xb9433f867283db 0x137c31c84a90b06 0x2440f687f303c6 0x232c0e0433984be) (w 0x252c3f385390326 0xa8419a8269030e 0xce40dd8813053a 0x79c25784ab01ca)) (q (w 0x16142bb81f10ed6 0x1fcc0f1809104be 0x19fc33641c183da 0x1fcc0e087c90c36) (w 0x12a42c1858703da 0x24426f863904be 0xba4361409183c6 0x17ac45c41c185de))) (q (q (w 0x1eec0628c6b10c6 0x1e6455a8c7f0f92 0x15943f387df1596 0x160404885570abe) (w 0x203a048c1450b0a 0x2f520a2c5ab12aa 0xfdc46e41e38eae 0x7b6314880e83cf)) (q (w 0x10aa0f8c0d31245 0xb341ca425f8932 0xce60fb827885d3 0x251c229c5dd0a79) (w 0x12ac42c45778b56 0x160e23f8ac88b03 0x254a2c2c0e911a5 0x89429e4587832e))))) (q (q (q (w 0x6a413c46a7843a 0x6a613183011166 0x176a37fc18d0d19 0x182c29447418402) (w 0x1e1606388d28ed7 0x1b0a3ccc157107d 0x3ea3ddc6e502b6 0x6d23e4c05b01c6)) (q (w 0xcfc3eac041008e 0xf141de85d88fbf 0x1fce09e87a88fcf 0x1102424c679136d) (w 0x22e6499868f0676 0xe1418e84631565 0x2d743f548dd8db2 0x105a48bc7d10fd2))) (q (q (w 0x17a2491c31514d2 0xf0c41e492d88ce 0x78a4a9c4b7087a 0x1a7403141e38676) (w 0x11024d1c38512ab 0x1f56499868f0faa 0x13ba4fec4791555 0x127c4d34a69951e)) (w 0x27e450649a785be 0x3172506c58b0bb6 0x63c2a98c1f0af6 0x14eb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1040455223477985427),(7,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(20,17614299400529598587940015374877212676),(26,9003002018649834406021),(37,9076843046387410083975),(39,1144036364498878599),(70,1148539964663128218),(71,8302021206160155213958),(72,235),(86,122055791108238),(87,572014334193623081),(133,1126021967399051411),(162,572014334193483838),(163,123706870472837),(164,1031445275242807444),(165,16913375373),(166,125908847091925),(180,10773132750418941878276),(181,10773348923201055662084),(182,10773348927599370608644),(184,1153061705090981983),(189,101167217877125),(192,810742502202318980),(193,1026915284316102788),(194,8523422683936004055175),(200,463926292795170823),(202,97318457409577),(204,10847144907794660253702),(209,74357498236005667501834374),(210,1153045214564942039),(212,34088887427113),(220,47833453936662),(221,5839044670),(222,55528894382125),(223,262474118076930293647676858374),(224,1819524075560099884),(225,73751411787513494880026761),(227,468429893160902701),(241,463926292795531271),(243,563017029469773901),(246,69825901084731),(248,1031445275444158597),(264,130306893258900),(271,3355828239),(273,990910679573176468),(282,8154397711225463095432),(284,16040902799),(287,1819512527600820256),(294,32988368994321),(303,1013428677709955220),(313,12081062043),(320,8523825255),(322,626468994951359375908892221589),(323,846777897163456660),(328,69827377741886),(331,274854729056008854737420501036),(342,2150158271980005769848954900496388),(349,1144036362820960398),(351,139654017376430),(363,9335106447525834768546),(366,9445872477612233072813),(372,68723637919785),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(409,1026937276964839556),(412,270245118056210477),(426,1035945575865442438),(450,1837526928123871308),(452,923326993851793540),(453,68726724976693),(454,932334193106534532),(456,1153045214564941969),(457,986377388634980484),(458,4161241129),(459,119860593524899),(472,1026920227353051177),(484,1153045214430691535),(486,13429788191944442740780),(512,14757800630218742456338),(519,5071211541165059919798140304507026),(533,990910679573102740),(537,9261364524272049627284),(550,999917878962077846),(553,554003234286264358),(579,307041169708493863709477290060),(642,222108194734179),(648,38388006931716396070641746),(661,1062977070777794724),(664,5838544903),(673,9261373532570748764310),(674,631423777755100336306609701014),(676,1842030525804879918),(679,1071984270166769830),(681,60480052568105),(699,572014334193680422),(704,2150175607069896729350563697115180),(705,563003284902903825),(706,1787976882365546500),(707,57181517570055),(716,563007134804353069),(717,13503584176538181550126),(722,130307430383788),(723,138554371571884),(732,4026966036),(737,139654017630414),(738,139654017630382),(739,131407076245678),(740,139654017433774),(789,15053110685878018850874),(794,1148555905367113890),(804,68725986992181),(810,1153060608667254972),(812,46733271195701),(818,37480611550193828399530060),(825,1153061708313116862),(826,125355601207437),(832,213856219611140),(833,572010484829167686),(834,216055242866692),(835,118211795656837),(836,9335097462319832473764),(837,1751958533056086060),(838,222652312633348),(839,224851335888900),(840,3984965149814021595204),(843,3252489),(844,563017031013433421),(845,3318025),(846,3350793),(847,3099287203109908037636),(848,3318037),(849,3186971),(851,468430992672546863),(853,3252517),(855,3350821),(856,3186983),(858,3252519),(860,3350823),(861,1769972931565568044),(862,1751958535203831884),(863,1783483730447679532),(864,1769972933713313868),(865,1819512527466643500),(866,1842030525603495980),(868,3219773),(870,3350845),(871,17614238573116593932890688833116487684),(873,463926292795342889),(874,3252549),(875,3318085),(878,3252551),(879,3318087),(881,1806001730732277836),(882,1824016129241759820),(883,1783483732595425356),(884,224307217989731),(885,486445391383273513),(886,3187039),(891,3285359),(894,1013431976714739920),(895,1823980391690813444),(896,3318111),(900,9076843046387410346119),(901,80273342496875),(903,756685010740740136),(904,1026900988382969956),(905,3285357),(906,1643868844672458756),(908,262472608100405039658971807788),(909,954843394345042004),(910,1134987379439861884),(912,1143994578694602878),(913,963850593599782998),(914,1035908187637710950),(915,1008926177124515936),(916,810728206269186100),(917,572025879535558743),(918,3984965149811403989012),(921,9003042556542897651821),(928,468418345805676589),(931,563003285574426644),(933,990910129817288885),(935,604183958513249628683049336892),(936,3984965149812410720297),(937,15053106172381042032672),(939,56631627014151),(941,73753035317191154398240964),(943,1031448024491663570),(945,1153060607592603709),(947,130307430383757),(949,9335115478367811158180),(950,9445872495206566863053),(952,15906668685),(955,3837377668281373466665),(962,14647097629632178044934),(965,9335065928322052685958),(972,11073396756),(975,262461424171356899302904479748),(976,77380587633871626778149068),(977,77380587534781988810170516),(978,2109620692289712716710386317246500),(979,1035926878865449012),(980,4161011729),(981,125356406022196),(982,139653278580841),(983,138553766936681),(989,2150185509078721687464053985058853),(996,47831507435527),(1002,1012666387416853835611963015172),(1007,98531291680769657035685929),(1011,57180980633648),(1015,486445940602413104),(1017,507921),(1019,463924093772251215),(1020,46732801212438),(1021,51682885672982),(1022,563009333223923780),(1023,69825297276990),(1024,557135889458781340596358414471),(1025,8523332619641111781512),(1026,5704745013),(1027,9408812373322977894598),(1028,468430990793293846),(1029,69825297104934),(1030,5838733332),(1031,69827176489022),(1032,1153061708313116883),(1033,8254898198),(1034,8523595798),(1035,1013432525396541492),(1036,51682885394454),(1037,125358553505876),(1038,4161183766),(1039,9445881522748330311893),(1040,50583374045204),(1041,9408839395470833500310),(1042,69827377725500),(1043,123709488226454),(1044,9002984002601855647877),(1045,468430992672415785),(1046,495453140528439366),(1047,1040449722765156487),(1048,1580821749363753036),(1049,9408979022453115945148),(1050,60480052396080),(1051,7932847631706153353351),(1052,9076843046387410722982),(1053,1040450275608510614),(1054,69827377872990),(1055,3557064724),(1056,572017632124526614),(1057,9003002018649834406093),(1058,69827377872958),(1059,9445881522748867313852),(1060,9408979023552627589310),(1061,122060287959175),(1062,8523825246),(1063,1837528577726980174),(1064,9113790554088039424148),(1065,1139534415213011140),(1066,5132068673494926748087891515539488),(1067,139104663273524),(1068,32039854985043497118449708),(1069,1098981675520925843),(1070,968383332164452484),(1071,9003024538847128756372),(1072,69827377856572),(1073,47834460618772),(1074,77078356079878331516494034),(1075,1153060609606779061),(1076,5192923329947815094563755007525026),(1077,1139529467276443796),(1078,1153060607593439420),(1079,1108004270019068039),(1080,118761551667347),(1081,8523218976),(1082,604181237950540163048856125588),(1083,69219120699700039325655188),(1084,468430992873914404),(1085,1044936279962443912),(1086,9445872513898734125204),(1087,69825498669118),(1088,9335052421375286984858),(1089,46733808001044),(1090,1153061707440652496),(1091,69825901346878),(1092,1044961022799683748),(1093,1153060609606820021),(1094,69825901404230),(1095,118761551667348),(1096,8523235366),(1097,4026794001),(1098,9224322400842373619866),(1099,8560320698775009263749),(1100,1652879343401680972),(1101,9445881522749001547998),(1102,32039670540121858879045636),(1103,56631627259945),(1104,623995532908949338447685451972),(1105,4026966052),(1106,53881573187643),(1107,2751725575),(1108,572010484829143110),(1109,16980336855),(1110,9445881522748867125436),(1111,76473561146694288360972484),(1112,76473634987712128386293907),(1113,4161183782),(1114,1139539361270186146),(1115,463926291520200745),(1116,15089900570890291265540),(1117,604186074354943536038968729682),(1118,55528894308390),(1119,69827377856604),(1120,8523259942),(1121,54431530385428),(1122,42041825443638678169279933591151755396),(1123,68723033899040),(1124,69825498636358),(1125,8389607469),(1126,4686036011750017957937),(1127,6510329873),(1128,114905475416096),(1129,218254266122244),(1130,414377898519330836),(1131,122058542899350),(1132,22542136033297),(1133,68725651185684),(1134,1010191112280866795431804895236),(1135,1319612968828518444),(1136,81919790981188),(1137,8634116660276118233255),(1138,5704687652),(1139,67623992074260),(1140,68725651447861),(1141,6641584539998488272936),(1142,495453140528119846),(1143,563009333223923732),(1144,4612172464368527114300),(1145,1053946228801650850),(1146,563000536661000252),(1147,1126021967399051474),(1148,140202498285778),(1149,76473634987712128721838227),(1150,46732801359908),(1151,8707709976289488437393),(1152,436895898602676292),(1153,9408965512754617868478),(1154,75566940623001157109170323),(1155,122602056810528),(1156,108308070047826),(1157,2147549191),(1158,9445881522749001547966),(1159,12818104342),(1160,3557081110),(1161,499952891260706848),(1162,5570347030),(1163,77379738772830983683883104),(1164,57177356402705),(1165,68727664844892),(1166,29139205685253),(1167,120958896734355),(1168,68725651243059),(1169,3837377684775725842509),(1170,9371909852130196578344),(1171,68726255427661),(1172,120960977436820),(1173,1148557008301613246),(1174,441403896880578610),(1175,68727664451629),(1176,38085074455495893823635532),(1177,224855966539780),(1178,1013430876934693072),(1179,9003056068993060806820),(1180,990910679572062229),(1181,486445941139071012),(1182,3984965149811403948052),(1183,495453140528291910),(1184,4058752127208035762198),(1185,454896551270432809),(1186,936845491261546632),(1187,69827176489054),(1188,990895283725566097),(1189,631419243840446821342454792354),(1190,1040455223679320279),(1191,1053966022494265479),(1192,495453140528439334),(1193,572025877991931983),(1194,15089616805076205092868),(1195,1153045214430691533),(1196,1153060607929024717),(1197,1153045214162247888),(1198,1153045214162190541),(1199,1153045214363582679),(1200,68727664844860),(1201,563007134804508708),(1202,9076843046387409543207),(1203,121504558719036),(1204,1126004373065261234),(1205,972891882009985093),(1206,4949452701291341344343972727504932),(1207,6308946005),(1208,105014636109975),(1209,1035944471051493460),(1210,563007134804508725),(1211,69827377815646),(1212,9408884439714383601799),(1213,1022418282630906004),(1214,8781690634858913120422),(1215,9408852906269715513494),(1216,114361021636743),(1217,1031425481885761669),(1218,8560329700476370092167),(1219,9408852906269715611798),(1220,37480611550193828399530053),(1221,9408965512753543241791),(1222,990895283188695173),(1223,56631627399206),(1224,97318457376933),(1225,1071978770998018193),(1226,1139534415213011092),(1227,32040223973969267557703684),(1228,633902378211967181993612247202),(1229,9003002017000365129797),(1230,68726255165481),(1231,131400163344446),(1232,9261305965378909757502),(1233,2150158270771006001125145029165060),(1234,1747442840008957956),(1235,9335079445719279796372),(1236,4612172464368527310884),(1237,53332488593440),(1238,130307430383781),(1239,1139529467276443829),(1240,53332018831392),(1241,382843355748802580),(1242,563000534983155732),(1243,9445881522749001416894),(1244,131398888128560),(1245,752191854459879465),(1246,37480611392548597437677612),(1247,1837526928593731665),(1248,26642407428),(1249,69825498677335),(1250,69827176046639),(1251,7822234720708013883476),(1252,1148536666665402575),(1253,495453140394049613),(1254,8389115949),(1255,1515561),(1256,1148555356550946997),(1257,3837206520499141869576),(1258,32040334528314224926572548),(1259,4026867744),(1260,7181500464),(1261,1153045214430666960),(1262,968371786755506323),(1263,14429888659),(1264,37480722248671019093557292),(1265,120960709206197),(1266,846776247023599764),(1267,8389484636),(1268,4160929811),(1269,507923),(1270,1139531666433941652),(1271,81919321194564),(1272,53332421550148),(1273,572010485097603104),(1274,77380661434351023514378446),(1275,8523227183),(1276,68726725271643),(1277,130307430523052),(1278,68725584339004),(1279,9408965512753074126959),(1280,1139529467276443853),(1281,8389361723),(1282,37480611536681379847323724),(1283,1139548160517644476),(1284,468430992672604201),(1285,53332488609824),(1286,20771337627079354681694037294084128784),(1287,27490542338055),(1288,1144034165945630846),(1289,114361021636741),(1290,130299510718544),(1291,76775201828339497806086180),(1292,59380809400400),(1293,7181500496),(1294,10773132750418941878293),(1295,1108007568553975958),(1296,572025878931578965),(1297,68726255534148),(1298,572024230200721457),(1299,563003285440167968),(1300,16912310332),(1301,69827377799228),(1302,9408965508355497582782),(1303,4612154448320481894436),(1304,127008492937429),(1305,3099395315889445421062),(1306,58830852235300),(1307,1139542110049312935),(1308,37782842978067640652111918),(1309,3288719382),(1310,68725651120160),(1311,4612154448320146350157),(1312,563007134804615245),(1313,468430992672219143),(1314,468430992873758767),(1315,46731995906053),(1316,486445941273698340),(1317,262473817100029646078455365636),(1318,3837386691975785865248),(1319,1837514832556367876),(1320,1459212464192790532),(1321,1135029716073300092),(1322,12818202662),(1323,486445941273698372),(1324,468429892825489444),(1325,2515281262251981704483687591100420),(1326,1139527815861174436),(1327,77380587498732848476881044),(1328,8523702366),(1329,4685909891720273322016),(1330,8523595835),(1331,3431436709216217350150),(1332,31435797989182994966487072),(1333,134702322122836),(1334,9335151479123860553876),(1335,114905475432480),(1336,8388976672),(1337,9003002018100078477460),(1338,2089338280268098726602633526689796),(1339,12819341344),(1340,9445872513900345000045),(1341,572024229395554336),(1342,3837107435808439205893),(1343,69827377455136),(1344,1026940575633997924),(1345,77078319285472674971369662),(1346,468429889805295621),(1347,127008023158934),(1348,225202523840102409),(1349,752158315597078536),(1350,9003002017000365523125),(1352,972895727079120967),(1353,743153319124181060),(1354,68725181653069),(1355,572024229395554366),(1356,33539064479766),(1357,468400752277323784),(1358,58830852235332),(1359,69826370846779),(1360,8412683654554367066212),(1361,70730204196258027511496836),(1362,55528894308372),(1363,20771662150582052776581281220162371590),(1364,563003286044188704),(1366,981902380337037398),(1367,9408843900169905340502),(1368,15053110669932885622862),(1369,50583642480708),(1371,8560329700476840444040),(1372,3984965149812410654761),(1373,633902378211985201893505482950),(1374,14942434715138039472204),(1375,14610393321811267543116),(1376,12913288357382778961998),(1377,1004420928631717972),(1378,131400163115070),(1379,563007134804607024),(1382,1098981675520925859),(1383,9076798001593969074199),(1384,609136625549340423124380074134),(1385,4612154448320481894468),(1386,7859209291242790887558),(1387,68726725247067),(1388,68722698330144),(1389,1108004270019068111),(1390,1044953874766020741),(1391,70126110225840185393381574),(1392,73752444949314404689027219),(1393,103912238317660),(1394,15053020599040118308896),(1395,77380661420849021262217422),(1396,314468810091802617045861326854),(1397,69823657410009289765077124),(1398,990904630581035153),(1399,792713258406576263),(1400,34088014839830),(1401,6510051376),(1402,3837386693622704234528),(1403,262460819671553603842240454660),(1404,1468220762757849127),(1405,15053020599040051159118),(1406,6912622639),(1407,56628204453895),(1408,262474420308403212803259908100),(1409,262470492037476331143924383783),(1410,1148538315999994054),(1411,8412683654553561759844),(1412,55531511914501),(1413,139102651064468),(1414,68727664902197),(1415,68010194880076613185478804),(1416,8523317280),(1417,1153045214564909263),(1418,140752589619407),(1419,68726725238869),(1420,9335065929974743072916),(1421,563007134804508732),(1422,125355600715816),(1423,486445940870610961),(1424,6510313489),(1425,1044942874816946247),(1426,3689691126247949647876),(1427,76473782561666368001245357),(1428,69826236964912),(1429,9445881521099733712991),(1430,116004785676310),(1431,815243901531111464),(1432,6308946002),(1433,50583239802933),(1434,572008835561693263),(1435,9445872510600803426485),(1436,1153060608130326709),(1438,59380540940324),(1439,52232909922324),(1440,138554371711148),(1441,5839142982),(1442,6509740052),(1443,67076786634805),(1444,120960776315013),(1445,73752924452054386326446228),(1446,1148545463832297679),(1447,1071984270166999255),(1448,8523368657784919343254),(1449,1031443076219551892),(1450,70126147096801536703266948),(1451,1067478470777864340),(1452,74357461333510320827990150),(1454,1153061709319774389),(1455,70125593703468927250366550),(1456,1062977070777933988),(1457,9335065929974743187604),(1458,6510329948),(1459,9445881521099733852350),(1460,9002984002601856114836),(1461,8523849822),(1462,1013431976446263389),(1463,9076798002144061571207),(1464,130307430326444),(1465,8389304373),(1466,37783470230429187420225597),(1467,9076798001593970114695),(1468,9445746396616224137297),(1469,9003074084491283415253),(1470,69827377766487),(1471,139102651064525),(1472,11207688214),(1473,17248813183),(1474,15101255815),(1475,1013431976714764493),(1476,69827377815614),(1477,1153061707440685264),(1478,81919455436868),(1479,22542136016913),(1480,1031445275444158612),(1481,9003002018649833898131),(1482,9445872501804106219668),(1483,9003056070092773687460),(1484,1013430876934635727),(1485,8523317296),(1487,14610321265866765189166),(1488,262470492037476330044412796974),(1489,1013431976446263501),(1490,8523235350),(1491,8523259926),(1492,138554371571901),(1493,60480119504937),(1494,68723033915428),(1495,936861434247258248),(1496,1062977070777794597),(1497,563003285440184388),(1498,9076870068535266394247),(1499,9076798003793396162710),(1500,6510067729),(1501,97927603561242183510564868),(1502,9335065929974743187652),(1503,1148557009039925461),(1504,1013430876934635615),(1505,9335178535360133562461),(1506,32039854985043497118474286),(1507,810740302977540228),(1508,68725986803765),(1509,7969930297429825036421),(1510,47834460495904),(1511,51682885287958),(1512,981901280825409620),(1513,262474420013228281626552745988),(1514,47834460635158),(1515,9408911461862038323398),(1516,454892702778163205),(1517,38387305887874955239481388),(1519,1842018980395655174),(1520,563003285440069692),(1521,6308945982),(1522,5192923331761572821935160869372066),(1524,7859069662060277170216),(1525,563000534513369133),(1526,47834259144711),(1527,9999654948),(1528,563007134804705316),(1529,122601385639958),(1530,8523849831),(1531,90713736257556),(1532,9408979023553500029150),(1533,5838880806),(1534,9335097462319832539309),(1535,56628204609558),(1536,125908511531156),(1537,9335178535351274446865),(1538,140754468692149),(1539,1153060606586691772),(1540,5839044627),(1542,4094124070),(1543,468430989384081446),(1544,5838635016),(1545,3099395315890183536646),(1546,51682885648403),(1547,32947139749155317058322478),(1548,38085074460002242498510924),(1549,9408839397120100843670),(1550,20771337617170998147547140217255280644),(1551,5838782483),(1552,13503584176538181550119),(1553,10773348927599706152964),(1554,6308945958),(1555,9408884439712303276198),(1556,77078245480481981489201327),(1557,495453138984509485),(1558,57179973738535),(1559,119989724974409230571421702),(1560,563005484463202345),(1561,307042379040186887255003611212),(1562,68727664771117),(1563,4026900497),(1564,999917878961578119),(1565,2150192940044241336510272697122852),(1566,69826371084375),(1567,69826370846742),(1568,3763487110841554223108),(1569,382851053470777349),(1570,314468810017979606455237853228),(1571,8634089656273022886021),(1572,1022438075987951764),(1573,53332622811168),(1574,2150190451166549817764247190544388),(1575,30829305680793252013326340),(1576,32038674249289996760563716),(1577,1475820599486753849348),(1579,161079661477892),(1580,247606143699950350403966746630),(1581,572017631654699070),(1583,495453140527923222),(1584,495453140527947798),(1585,454892702778335252),(1587,32040076413534074370113612),(1588,572024230133956687),(1590,8560329705974398263431),(1591,14610298741271156154444),(1592,262474420308416725801299705877),(1593,5838979125),(1594,1153060608667295932),(1595,468400752277372945),(1597,563003285440184340),(1598,108307734503444),(1602,3910970977696532848644),(1603,32040297760945562395926534),(1604,810742502202318997),(1605,56629010014249),(1606,468430989316923400),(1607,10133946421),(1608,46732801130504),(1610,67076786634771),(1611,309517956961044677848734318638),(1613,3099395315891592929286),(1616,68723436593172),(1618,8449599694789077630998),(1620,9445881521099197178046),(1621,1071984270166507591),(1622,26297236003449925537939460),(1624,5839044646),(1626,495453140528185385),(1630,262471096758649569837196558340),(1631,8523620439),(1633,32989308690468),(1634,6510067760),(1636,1013430876867567824),(1637,468430992672825423),(1638,123709488275664),(1639,68725584339012),(1640,468429889603969032),(1642,130857387729111),(1644,8523726907),(1645,572025879468318782),(1647,32040076413534074370138190),(1648,1013431976714764433),(1649,123709823836368),(1651,262473514794787766130082095125),(1652,262473514868597264271750578252),(1654,262460819450183666109136388100),(1659,139103590605013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c0d58a350d81 0x29d4620833f183e 0x2cfc1d083190a62 0xf0420c841b1822) (w 0x3943fd83f71686 0x1afc0ad8b3c94eb 0xb9c175857b173e 0x644369855311a6)) (q (w 0x1b4e1e08c408aa7 0x6d2547c0bd0186 0x63402d82a105fa 0x2f42a98a8f114e) (w 0xfdc5a18a750186 0x268a2a9c0e50ff6 0xe8418c813d0a62 0x106c4068c11167e))) (q (q (w 0xfdc5a183c10832 0x27524d1c0e50ff6 0x2a9c61a8a8f85d6 0x17a44d382690f0e) (w 0x31bc231846b0efa 0x22e449188d3070a 0xf0428485030676 0x3943fd83f71686)) (q (w 0x268c05e80c30172 0x2d0a555c5530f06 0x3943fd83f70da6 0x1e0c4d180bd0186) (w 0x1e1a369caab0aa6 0xbf43be89a7141a 0xa844918141027a 0x14c402385e501fa)))) (q (q (q (w 0x268c05c86d317da 0x1fec1e085530f06 0x14241fb80e51686 0x3e44998afa8da7) (w 0xfdc20c84e3095e 0x110402381b29247 0xab24d1c0e300b6 0x2cfc1d083190a62)) (q (w 0xf0420c841b1822 0x3943fd83f71686 0x283606f8b24855b 0x174a555c6250c85) (w 0x15ec36a86f307c6 0x138c4cb831d0af2 0x3e41e0805f00c2 0xe84072844101f6))) (q (q (w 0xfdc20c841b167e 0x13ba55ac96f0da6 0x2b2657d84170736 0x1f543478c231345) (w 0x63462047d58d5e 0x2b2e17680af0542 0x11041e084630976 0x3943ea870d12de)) (q (w 0x1b4c55a80c3017a 0x198a59dc3f704ea 0x15fc2bd8b5b85da 0x2bec2708a18973b) (w 0x2f43ea884f1676 0x9d43698ab50186 0xfdc07284410782 0xdec46e484f92de))))) (q (q (q (q (w 0x2b2a50cc4bb11bb 0x2b2e1fb84410782 0x2b2c25d838311b9 0x1c344b784410782) (w 0x30c05e80e50faa 0xfdc13a86d3156a 0x13bc1cd831c91bb 0x1f5436c88dd0282)) (q (w 0x1b4c55a80c3017a 0xfdc427841704ea 0x6cc61181b4909f 0x23761d08b248367) (w 0x265a55ac0211649 0x110407d83c10042 0x2cee01080fe9597 0x106c20c892309c6))) (q (q (w 0x394565492387ee 0x1e0c369896f167e 0xfdc20c841b0742 0x2cfc5654b9f909e) (w 0x106420d83a10ff6 0x2f9e0728bdd87ee 0x1e24283861916b1 0xec19d84b50f02)) (q (w 0x1dfc3c18b25132e 0xa825acc3c1066a 0xbb4605cc3f0a72 0x1a1462087030976) (w 0x18643c44c238782 0x141c2b681a305da 0xcec02387810542 0x2d641bd8c230076)))) (q (q (q (w 0x110419a87fb0efe 0x2f406186d307ee 0x2d6642780e5173e 0x1cbc1f8867b09f5) (w 0x3f425d813d0cb6 0x1a3c24280410c72 0x1b8c1c286f90e0e 0xf0425487830d7a)) (q (w 0x118c239877d0882 0x4c1f483d498ab 0x1c3c0f985a90112 0x414083807f0ba6) (w 0x5f409181290212 0x1e1c16f89e502fe 0xe64240839d074a 0x2d6420b847318aa))) (q (q (w 0x1b4c3bf87490efa 0x2e7c05e80c30172 0x110419a87fb0952 0x24442783f701ca) (w 0x1a3c564838480ff 0x50425580fd0082 0x2f4061878300fe 0xfdc22083c1173e)) (q (w 0x1fe42780e50ff6 0x1f243cb8a0d1595 0x15f413385e88da7 0x3ec5ee8ab50afe) (w 0x213c3e48a0c909f 0xe8459f87c90da6 0x29d41fb84190836 0xcfa369c96f00fe)))))) (q (q (q (q (q (w 0xbb405782a1031a 0x2d0c1e080e50dc2 0x1e5c50c40af87ee 0x2d0c1e080af0e1a) (w 0x2f406285530faa 0x79c1c240af87ee 0x154e25a84b70c42 0x1b4c03f80af12dd)) (q (w 0x30c02f8c10815f 0xc5448040af815e 0x1f260a080fc8da7 0xe14469893300b6) (w 0x30c25584af18de 0x25bc3cb8923017a 0x13ba369c3f70da6 0x105c1cd884f8282))) (q (q (w 0x1b4c3ea838515f6 0x1e5c49180c3017a 0x25bc25584af07ee 0x2f32369c0af00fe) (w 0x1b4c062841909c6 0x2be1fb80af12de 0x1b4e165816304fd 0x1dd406287830559)) (q (w 0x1e0c5f380af00fe 0x1fc0578775018a 0x1f5633c8b5c80ff 0x18642de82f71219) (w 0x4ec11c86769203 0x28361e185d2921b 0x141250ccac50a9d 0x5b40d845058dbe)))) (q (q (q (w 0x2b161638aaa94eb 0x2b2635686d70639 0x2162565c25313b1 0x28325acc3370316) (w 0x7453e4a0d8776 0x7401181b694fb 0x2e7e33c888a96bb 0x2f362bf857d0bd1)) (q (w 0x31560ac82cb04fd 0x199a62ec15d107d 0x20402a4c658b66 0x31e61e18c4098d7) (w 0x1afa63fc6d50639 0x330a120c24b0482 0x237420d424b8592 0xaac31548dd8832))) (q (q (w 0x31c62e446788ce 0x320611285d498bb 0x2fda641c5e10c81 0x18bc5084bf78586) (w 0x19941d287ee9927 0x14bc0178bc68fdf 0x1f9c23187ee805f 0x2f1e24f84f88fdf)) (q (w 0x2fe264cc46b0bd1 0x27a264ec6190b7a 0x167c0c049e981ce 0x328e12985da993f) (w 0x19ca653c18f067d 0x14fc2d485e514aa 0x7ca657c18f196a 0x24445a41f38122))))) (q (q (q (q (w 0x23ce04888f2916b 0xb5a450c0911141 0x2444cc42d78122 0x3e048800e9333) (w 0x4a434c09110d1 0x24400b40138122 0x2a8e0488aa2802f 0x253a5f2c09117c9)) (q (w 0x244623494f8122 0x24604888e2988f 0x17a2471c6df067d 0x279c3f64cb38526) (w 0x32e60ff816c996f 0x6c265dc00f0e51 0xf0460c418b8316 0x330e17586c29983))) (q (q (w 0x6d2057c1a7015d 0x8442d24cc7807a 0x8460948657076a 0x253c00780170e39) (w 0x8421dac3eb07ca 0x84616f862d0c1e 0x334e1f583e51421 0x3c00b80130e49)) (q (w 0x33761d587a099af 0x1e72672c57106d9 0x98c5f64b339666 0x32ea5efcbdf19d7) (w 0x33be00b8cbb8026 0xa3a3a7c3130e9d 0x14ac302858915c6 0x5c3874ae38a5a)))) (q (q (q (w 0xbdc0f94cf1801e 0x21f6316887c99e7 0x2f7a428c5eb10a1 0x14c44694bdf87ee) (w 0x33d605e89c101fa 0xc1c46980e91475 0x1b0a51dc2eb13d2 0x33d46374cf9947a)) (q (w 0x213c012839b09ca 0x33d61fb84171042 0x28ee51d8a0319f1 0x191a67cc0730071) (w 0xbec4094cfb859a 0x105c1d181e70c8e 0x178413c41e787ee 0x33fe1e08b4299fb))) (q (q (w 0x14c45538a8f1881 0xfdc2208c351406 0xc240e386c2954f 0x9a43f9825705d6) (w 0x1a4c28180630bd2 0x1a043468ab51882 0x2d0c07280fd0a62 0x2a3e54786be8d27)) (q (w 0x2a3c127858f0bb5 0x17a446983e304d2 0x22e428181e30dea 0xed403888030fd2) (w 0x2d0c19a80e50626 0x2f4349813d0e86 0x105c41080250fae 0x1ba2680c3f7015e))))))) (q (q (q (q (q (q (w 0xbac28585370d8a 0x29c4f48c1f0bd2 0x1c143808a3a8a17 0x9407284bb03ce) (w 0xfdc20b837b06f2 0x11c4ea8c4083cf 0x2a9c07e82fb0542 0x28ee1fb8cfe93ab)) (q (w 0x394220850b13a9 0x11ac4fc89fd186a 0x9467a8a3b1832 0x280c41083f7082e) (w 0xa3c302852c8a17 0x33d40f3850a93ab 0x1c41b841e79042 0x2e5a1dac573076a))) (q (q (w 0xed43a1450b8ade 0x1a4c680813d0fc2 0xc4c60c846108d6 0x33d43eb8417004a) (w 0xf0419a8821017a 0x79c05787871686 0xcec61143b587ee 0x15cc29685070fd2)) (q (w 0xc543f081770c26 0x2d0c07283b506f6 0x940f38787017a 0xfdc41084170626) (w 0xc021daccf5015e 0x1a4e13c8c5903ee 0x2a9e16282cb0d85 0x79c5cbc0c50f35)))) (q (q (q (w 0x79e1fb83b50832 0x19121dac0c50f21 0x2b240b54c3599fa 0x14642c786be9593) (w 0xa3416b8157042a 0x234c13082690516 0xfdc28181e30bd2 0x7141b942158c1e)) (q (w 0x17a413081c3051e 0x183c1fb8503042a 0xdcc13081c2838b 0x1f44620857117da) (w 0x117c16f81c5066a 0xfdc21a84110eba 0x70e19a807f0c1e 0x93c61b83e30bb5))) (q (q (w 0x9a454781c70b1e 0x78c37a85e911a6 0x3941fb88b90a06 0x11ac5cf81c2838b) (w 0x18b45a183c11832 0x2f405c8b0903ce 0x105c18a83130832 0x1c820e1ccf507ee)) (q (w 0x1fac01d880300de 0x48c08281c51882 0x3064230846b19a6 0xb7c24f83350782) (w 0x79c0e187d91686 0x2f405c8b0900fe 0x105c18a83130832 0x27520e1ccf507ee))))) (q (q (q (q (w 0x7160bb82df0ae6 0x2e45cf860f0f9e 0xfdc20b83130832 0x78e67a81e70c5a) (w 0x78c30781c50fc5 0x106420b80b90626 0x1fc0f383f70386 0x71617b86728387)) (q (w 0x193c3d083ab09f5 0x127c33c862d03c7 0xf941f58396842b 0x23e45ca84fb116a) (w 0x26dc11b849f0cf2 0x8542f585f117f2 0x19e405c84a90a12 0x3143c94215876a))) (q (q (w 0x16a40e288b4851b 0xd9c1b485d310f6 0x19e427c84fb07ae 0x20cc3278589093e) (w 0x12a410a828d0c16 0x19e431682a300fe 0x2ccc67a83b5093e 0x79c1fb81c30832)) (q (w 0x1dc03c85a480ff 0x30a20e1c1290cae 0x19ca0e2c61905ee 0x9142cd41e78b52) (w 0x14c452d42158ba6 0x118c07280c301fa 0x12bc23d84e308fa 0x2d0a146c92300fe)))) (q (q (q (w 0x28ec60c436987ee 0x1bd603f848108c6 0x1bdc45c82150fdd 0xe9425d87070e1a) (w 0x2f42318665073a 0x19941d0841b0186 0xfdc37a83690782 0x1fe146807f08c6)) (q (w 0x142a10ac2c70605 0x262146c61302ee 0xab45f34099810a 0x1dc08381f2855b) (w 0x199645a81290246 0x106a37ac6a902d5 0x1fc4b746f78742 0x4a412c88b480ff))) (q (q (w 0x248e1f680790142 0xc124eac1570a31 0x18142944305948a 0x2a3e01388dc9477) (w 0x33c2599c4d50e4d 0x9141834b9f8026 0x8740cc4be785d6 0x33c660f89e91853)) (q (w 0x1fba67ac2210331 0x154c18b8417049e 0x1ae436086850d76 0x9a402381990d66) (w 0xa7415085390442 0x12c41fb8441187e 0xbb44f484b7096a 0x1ada18bc0af00fe)))))) (q (q (q (q (q (w 0x8840cc855391c6 0x199c40583c30a72 0x10f402280af05da 0x1fe03f87fb07ee) (w 0x1fbe05e80c30d1d 0x2e6a471c1f70611 0x1884167864303f6 0xc5e072831699ff)) (q (w 0x1fa680c5b30cc5 0x7fc13c407f862e 0x340e4e28300862f 0x5aa682c5b30ba9) (w 0x342613d8d0783fa 0x33d64598cf50ccd 0x1bba685cb9d00fd 0x13841f184bb0dda))) (q (q (w 0x15e44ec85d304ae 0x15ec1c1837d0702 0x184c5a5437d9042 0x2e420a8a9d0fba) (w 0x14c40108c228ddb 0x11f4376841b01f6 0x15e432186410586 0x1e5c1b480e50706)) (q (w 0x9ac13080af0f06 0x15f41fb857f0bd2 0x28d43ee436980fe 0x29b21c1c15702ee) (w 0x1fb41be860f0172 0x17a41308d0b06d2 0xe0c2be83f70afe 0x1fc05787830f2e)))) (q (q (q (w 0xfdc5a340af92de 0x2bc03f857d0afe 0x2be15f854c80ff 0xe215fc31306e1) (w 0x4e21b4c52b0296 0x5cc344437d8472 0x7cc31a89d08707 0x19e426781e28d13)) (q (w 0x12c43fd41e38c5a 0x1bbe18988f48ddb 0x153a410c59f03e5 0x271468249d1845e) (w 0x342e0238c409697 0x343625783370885 0x343e2d781930a79 0x5a64bc591192d))) (q (q (w 0x1752688c48d093a 0xe2689c5db077e 0x8420d407b80f6 0x105c1898ae29a2b) (w 0x345e2e0867695c7 0x22d268cc03f189d 0x18645fc4d1b846e 0x344465d4d1d8b76)) (q (w 0xbbc6814cbb891a 0x347e1228d049a07 0x26ca690c5a90a9d 0x17dc2964d23804e) (w 0xf046854d258bd6 0xfdc22087fb053e 0x34a60c3829e9a4f 0x34ae1eb823d0bb1))))) (q (q (q (q (w 0x34b6240847910b1 0x235a287c50f0835 0x4f444948d785ea 0x34be0cb8c509127) (w 0x1762690c3351a41 0x9c20d4d3187c2 0x25e2699c27d11ba 0x1a8c35449798ae6)) (q (w 0xb140b584750206 0xc07380ab0596 0x34cc13d827d0832 0x27a055c3f704c6) (w 0xb2c0b54103810e 0x7ca351c27b04fa 0x33d269ac25b04b2 0x230434186670a72))) (q (q (w 0x34de46f816a99eb 0x262620d89890831 0x248a58fc257163d 0xb9c6614923894e) (w 0x127c45a88329987 0x34ee2cf88469a73 0x2a3e4d98a8f04fd 0x34f60ab83130a15)) (q (w 0x103a69fc5fb016d 0x2d12139c273020a 0x1062207c0e5018a 0xd0c2a84d4188f6) (w 0xf441e982ba9a87 0x4fc46c4d458b7e 0x2e3e09f8b8e91b3 0x351e13f87630e59)))) (q (q (q (w 0x26626a4c3e706e1 0x26dc17b82d71a76 0x352e4b481f29a77 0x182c2938c9f0a59) (w 0xca40bf852c993f 0x353e02885509a9b 0x1e0258ec56b1639 0x15ac3c44d518ad6)) (q (w 0x35562b587489aa7 0x15326abc5650f9d 0x15ac3ba4d598b7a 0xca40bc850a9ab7) (w 0x357e2b587829abb 0x153a6b0c55f00fd 0x99c46e4d638686 0x359e2b5807e9acb))) (q (q (w 0x341e4728d071009 0x1fc41f851310c5 0x15f45a387969ad3 0x35ae1fb82ad0afe) (w 0x25ba6b6c56500fd 0x157c3ed4d6f8962 0x218c69e883e9ae3 0x7cc0488d589a7b)) (q (w 0xc844574d598c32 0x35ce1308d26915f 0x34822aec55d1491 0xbd46794a49830e) (w 0x348624f883299e7 0x13b26bac3e70135 0x130c5cf4d7787b2 0x26c116825c9af3)))))))) (q (q (q (q (q (q (q (w 0x4f407f422d8142 0x2a9a6bdc06104bb 0x62445e4d7d8d1a 0x208631888209aff) (w 0x22d26c0c05b01f9 0x21626c1cb951202 0x208432a4d8584ca 0x193a410c8b50ca6)) (q (w 0x197c2ec4cdd99ba 0x36261228aa69b0f 0xa5a6c5c49f1041 0x1e41db42978b5a) (w 0x167419084a707da 0x363e0ac82789b1b 0x25326c8c60b1a41 0x134460d494d88b6))) (q (q (w 0x119e31e84669837 0x232533c3a114cd 0x184c59b408d89ba 0x2b2e2b58aca966f) (w 0x32326a6c6131a99 0x18745684c8d8ac6 0x1a26479868895a3 0x362a410c60b1041)) (q (w 0x16ec6a24d8b8c16 0x325e2bc8c969a8b 0xa5a60bc579182d 0x64c60742978af6) (w 0x21f624f887c981f 0x248a002c00519e1 0xef459a492380e2 0x30ee51a8c3a966b)))) (q (q (q (w 0x216a60ec89d1839 0x2dc242dc60f05be 0x181c2188525041a 0x129414586010cae) (w 0xb7c06a82870c1e 0x2cde59b8b388a4b 0x21f255ac0411569 0x32745f2487d8cf2)) (q (w 0x315c0b44b39936e 0x32761768c7298af 0x9ca678c34506e1 0x16ac62042738212) (w 0x8042ea4d938b62 0x27460d089d09b2b 0x365e1f583e5001d 0x366626e85bb1325))) (q (q (w 0x26f2089c1130581 0x15840d84d9b83fa 0x367e0ae827c9b3b 0x2a9a6d0c13d01f9) (w 0x1bfe6bf88bd0dfe 0x345e26e82f71a2d 0x1dc6bac0871ae9 0x2d0c68582a09aff)) (q (w 0x27a41fb80c301ca 0x368e62788c09a17 0x199a6d2c56b0ef9 0x12c4454880b1492) (w 0x11cc32588ba9153 0xf945cc48bb8c16 0x369e17688a89493 0x36a603f840f1ab5))))) (q (q (q (q (w 0x182c6aa89011a71 0x1fc2af8d51163a 0x1fc6d48da50cf2 0x34e464e8d529a73) (w 0xc3269cc07f1ab6 0x1a242de8bd70696 0x2ff41528d5510b6 0x155c58e85071a9a)) (q (w 0x34e42af8d511aa6 0x12dc6854d3980fe 0x25bc0728bdd1b53 0x357c2848d3905da) (w 0x2f7603f8b1d0abe 0x34e63f1855b0fd5 0x10f26afcda70f21 0x33ac34945358a6a))) (q (q (w 0x3102349c2ed04c6 0x3f46d5c4af0a62 0x5044b780e51686 0x36b61fb80bd0186) (w 0x36b41cd855b1649 0x2d0c07e84ef0082 0x1fc05e814101ca 0xfdc20c8417004a)) (q (w 0x36a66d4896e9b5f 0xbb4156857b187d 0x36ce0a0880c9b63 0x35c26d6c5331b5a) (w 0x17bc3294d718aca 0x36c43d64db58bfa 0x355c0728d6b0faa 0x1f5603f8d711b5a)))) (q (q (q (w 0xbb43d686191091 0x12a41e08d0b05ca 0x355c3ea896f1686 0x35c429983f71b5a) (w 0x33ac05547d580fe 0x1d82055c3f71ad2 0x157c3ca4d0b8aca 0x35ae2af87d09ad3)) (q (w 0xc4c5ee87990a15 0x1e663ea860b10c6 0xb6439482710581 0x35644bc827305ea) (w 0x357c3ce862d0c32 0x142c0a781790f32 0x104421a88630626 0x141c1c1860b07ee))) (q (q (w 0x1fc2ab87d517ba 0x7641628c588583 0x11d418e8ab285b3 0xb6417ac62b06f6) (w 0x2f7c36c86e9168e 0x31c6d3826319d6 0x155c1fb8639017e 0x14245ee81a700fe)) (q (w 0xb0616085330faa 0x1ca41388905002d 0x35744578b4d12f2 0x1e7431686191ab2) (w 0x182c1fb874d1abe 0x1f545ee85070706 0x175a482c07f0aae 0x16241c284170736)))))) (q (q (q (q (q (w 0x194c3288c5b08e6 0x189c16185b3048a 0x19f417686931b46 0x182c5ee81a70fb2) (w 0x2d1c30f8ceb0fa6 0xfdc3ea85090dd2 0x2d3459988d68baf 0x22bc06d85d71ab2)) (q (w 0x2f7c05f80c71a4e 0xb043ae8d3d04c6 0x14cc2838383120a 0x182c5ee807f0aae) (w 0x14045a342c18faa 0x55c1bd852d0c56 0x1a4c13c8313164a 0x2bf457d8aa7082e))) (q (q (w 0x1fc2ab83f70fee 0x1a34284826305b2 0x175e05580bf018e 0xbd417684b119e9) (w 0x1acc2eb86e9168e 0x2f7c16c86850db2 0x142405580bf018e 0xfdc1318bcd19d6)) (q (w 0x18e41608d691ad6 0x182c5ee81a700fe 0x3143cc40ab8faa 0xbd63cb82ac8583) (w 0x26622ebc2ed1b51 0x18646ac81eb099e 0xbd42eb879d0cf2 0x141c1c182c10e9a)))) (q (q (q (w 0x2f7403f85570a66 0x330a055c0ab0faa 0xe844f4831d0dae 0x106469980270596) (w 0x33ac431883f0b72 0x3141fb8263179a 0x142403f80ab1ad2 0x31f414640ab8faa)) (q (w 0xb065ee87d50156 0x30c693826114d9 0x14cc17ac0bd01ca 0x2ac05c81770c16) (w 0xb061608bdd0faa 0xb042af87e50559 0x157c17a42c180fe 0xb0405c81770c16))) (q (q (w 0x1fc5ee87d50156 0xb060af8d468157 0x1e7a17ac1c1060d 0x175e369827f02ce) (w 0x13fc27c876d102d 0xfa427b4693892e 0x123c2508b9e8dd3 0x334203886a8f33)) (q (w 0x327c019898c8fab 0x12942b683251112 0x89434548178a0e 0xc0c6c48306920b) (w 0x15a439649798382 0x1334043813a931b 0x141c2b688889667 0x7fc0fb85da97bb))))) (q (q (q (q (w 0x316611581f297bf 0x33d626e84d519dd 0x1cd2699c24f0381 0x81c0e74d3d9806) (w 0x5e444b4d47841a 0x2bc4d04d598a0e 0x2a9c2eb40af8bfa 0xc0c69983089abf)) (q (w 0x35ae010851a9a67 0x186433c84cf1671 0x75c5534b398c5a 0x33124bcc9791a66) (w 0x19463542438486 0x996132827a9b13 0x30fc2d48cab0375 0x2e060728b8101ca))) (q (q (w 0x1e44655c49f1671 0x215c3a680e5168a 0x369e3ce8da38156 0x36a617685711701) (w 0x61c02b857103a1 0x20fc0ab829f1822 0x36a46d380e504c6 0x2f3435d4da78546)) (q (w 0x66462786b307fe 0x7c29881fd054e 0xa7c60885b9043a 0x394131883f18e6) (w 0x36b606687289b53 0x98c41f8a891b51 0x2f0440a4a8981ca 0x127c3ce845d07e2)))) (q (q (q (w 0x3945a28da30f22 0x18439880ab0f1a 0x369c6088a890eea 0x33448f40618a66) (w 0x2a261f48bd0923f 0x238e16588e304fd 0x22a625887ff1151 0x2e423d1c45d0f45)) (q (w 0x125c3d18b9188ba 0x2cb659684308f47 0xe5c00980170615 0xc0a195c3310656) (w 0x6143c543318282 0x38c6c04bc19722 0x18bc20288f69b03 0xbb44544da3894a))) (q (q (w 0x1e4424b8bc09153 0x1e3405c85711152 0x1a7a6d3c74d0156 0xa844f48b5d031a) (w 0x369c3ba8d5b04a6 0x327417680e50156 0xa26d3c0610546 0x2ce2014c15f02b2)) (q (w 0x98c0144db1894a 0x1e8e33c87a28053 0x1dda6dbc10b002d 0x1f8c3c483130dfe) (w 0x2e445e0842b0f5a 0x1e8c3b987f108ba 0x96411d46ff894a 0xa42de80850efa))))))) (q (q (q (q (q (q (w 0xbec39c82790cca 0xb943ae87d3027a 0x61c63982eb05ce 0x1e8e13180e5053e) (w 0x1a346278aa7047d 0x1e8c07e8bc18a62 0x1f64639829f05d6 0x98c15186ff0fa6)) (q (w 0x2ec060853301ca 0x18405c8da7094a 0x2ce43058d828dff 0x1efc3d98679093e) (w 0x2e405586ff0eaa 0x2f0237fc0611b4e 0x31cc07e829f05d6 0x14cc0a080e504c6))) (q (q (w 0x1bfc03080bb0182 0x35f23d1cda70fe2 0x6dc0d8805b043a 0x313a5e0c30904ee) (w 0x3f414f82eb0a62 0x21417b823a9b07 0x19942de819d04b2 0x10fc6d584409b73)) (q (w 0x281c6a385a49b57 0xd5c18f8c27116a 0x1834218886b0292 0xd942b884a50c5a) (w 0x1294306843110d6 0x281c3b381269a8f 0x67418588b5020a 0x351c193831f030a)))) (q (q (q (w 0x18b430684310292 0x21ec1fa8127894a 0x3f402b85711b56 0x39415185330282) (w 0x1d9e05d80c10172 0x215243dc53118a5 0xc2434782c3137e 0x21ec565825300b6)) (q (w 0x52458e81411806 0x3f46d583f507fa 0x3940a084a50c1a 0x1d9c05d80c10172) (w 0x18437f862d0a66 0x168c0f947678f46 0x2f0418347a392d2 0x2ec060814104a6))) (q (q (w 0x14c43e4487b8ad6 0x21ec62747c981ca 0x31cc14f821d0f92 0x1d9c3dc80e504c6) (w 0x2ec06085330156 0x1cc237fc6ff00c2 0x19dc4c982e50fe6 0x1d9e30c85bb0686)) (q (w 0x61419381110e51 0x10140a4843108e2 0x44667a876719de 0x300a0c2c4a119dd) (w 0x1cc430188af0f56 0x15c46dc81270222 0x1d346d887910c5a 0x205c0e14111894a))))) (q (q (q (q (w 0xc2416188d90e62 0x394088877504a6 0x1e4425281410546 0x1e3403080b91b62) (w 0x18b405588570e9a 0x18637f8da70f3a 0x26a088c48f0309 0x10fa018c031005a)) (q (w 0x61625a812787fa 0x22ca0e1c3ff1829 0x328a250c2f30312 0x193c27f858907ae) (w 0x94c12b872e8ecf 0x205e040809a8f93 0xe9e1d383cb0025 0x250a43dc0e9141d))) (q (q (w 0x283e0af893b9276 0x1ddc4cdc0b91335 0x9fa5e0c60d0582 0x24e60af87771272) (w 0x28ca60ac2631285 0x10a267ac27f04ce 0x351e306848f080a 0x3945ffc26317fd)) (q (w 0x266e4cd87509b4f 0x1e7246cc0e511b1 0x10143044dab966e 0x36ee0a98155072e) (w 0x36f631682f717c9 0x10aa694cd290aa1 0x183440f87a1075e 0x1bac3e84dbf8c5a)))) (q (q (q (w 0x1bae3c8877d0f9e 0x10c23a8c3130ea1 0x1a32644c52f1912 0x2ec0608dc18a62) (w 0x3f417582e70d86 0x39463981bd01f2 0x63c6584dc384c6 0x6841a885549b8b)) (q (w 0x2fcc4db43518b7e 0x2e421885f907ea 0x183463985b905ca 0x18340f145bf81ca) (w 0xb940f341e3892e 0x79e07281bb1282 0x34725f9c397061d 0x12a42214d1d8996))) (q (q (w 0xf520f3c0e503ce 0x88442c4dc78116 0x372e59b87929b93 0x207c16185891275) (w 0x18b40af860d0ca6 0x37361928c889277 0x36ac306899b0581 0x175c64d85168583)) (q (w 0x1e04416833b0a06 0x1dd42e885cf00c2 0x864055877f0f06 0x13b462583030612) (w 0x1b9466145d1963a 0x12bc25587a10732 0x1e242e8824f0c5a 0xc2430682530f06)))))) (q (q (q (q (q (w 0x5041618b370606 0x30f437245d1894a 0x298c1848d330b9e 0x12c453084ed1896) (w 0x17462e882c30282 0x21322ebc60d1159 0x11cc4cdc6530c3e 0x24940a08a6389d6)) (q (w 0x183421a85d70f12 0x18b416087e28baf 0x195432985890bfe 0x320442c42c18c1a) (w 0x12941604c8193c2 0x298a160c5d7163a 0x50416084b10c1a 0x187c53c42c18ba2))) (q (q (w 0xd461a880128ba3 0x1d322ebc18f0aed 0x93c5804a63959a 0x30405d82eb05ce) (w 0x98c63987810612 0x1e0c3ba806101f2 0x275c1618b3701ca 0x1e22566c1410586)) (q (w 0x13aa64dc60d115a 0x162423985d502e2 0x5c631688470ca6 0x1843ce8da70fd5) (w 0xc1c1728171166e 0x326c0a082530c1a 0x2d343cc4171959a 0x18b46a886530a0e)))) (q (q (q (w 0x155c2b58d530abe 0x2b34160860d02e2 0xb06129887282e3 0x129430684b11335) (w 0x1f420b8cacd02e2 0xb942d48ca91b4e 0x2cdc3c883010baa 0xb0c6d2881f0b12)) (q (w 0x1df43ec82530c5a 0x2ca23ccc4a502e2 0x37322e8c9470ba2 0x162432785fd0bfe) (w 0x29e240fc60d1652 0x18345e08a0f0bfe 0x18440f87d0908f 0xb843c888470f9e))) (q (q (w 0x1e641618da5166e 0x1e660b8877d04a6 0x1e6240fc0610fa1 0x7c0b64799894a) (w 0x183445687d882db 0x3182423c1710f32 0x2ca440f48ad8b56 0x1df412988470b12)) (q (w 0x5c42528b370caa 0x93c66141718f32 0x1c3a3ccc3090606 0x2cc240fca131302) (w 0x121e243884787fa 0x312c27584ed07b2 0x5043c180ab0c72 0x129406a82109303))))) (q (q (q (q (w 0x266c6e187749337 0x1dfc3c1867d0282 0x1dda507c4df02e2 0x1dde0af894319ea) (w 0x29e62528b57140d 0x2472566c05f1265 0xcdc4164b3180be 0xb0c3bb4bc18b5a)) (q (w 0x326e2c68ca28eef 0x32a645e821d154d 0x24cc34783ff0881 0x31045288a5699eb) (w 0x162402280df0db2 0x195c21e843f1266 0x281416183fd150a 0x13ac27689d708e6))) (q (q (w 0x94c2b480ab0c72 0x283c565860d0282 0x137c0b8867d0c5a 0x34ce0a084ec808b) (w 0xf6c64d4dab87b2 0x15a46d580451937 0x163c55c4045941e 0x1b1c6548a5105a6)) (q (w 0x31bc35e86e50daa 0x2a1415384ab095e 0x94c4eb830709de 0x2b2c2578569140a) (w 0x2ac02284ab141e 0x15a464d81410c72 0x211c5024045941e 0x1f74055863909d6)))) (q (q (q (w 0x2a9c4cd87928d8f 0x89436384ab0dca 0x281c1ec85890baa 0x275c18382c310aa) (w 0x18b430682530fba 0x5c433e8a0f0282 0x1160228b1d09be 0xf6c65183a5109d)) (q (w 0x1165078b1d008a 0x10e61fa84391949 0x27c363c22f1325 0x2e402b83350cca) (w 0x21c07c80fd0882 0xf9c5cf484787ce 0x2b2c2434a0787da 0x13b462583d91302))) (q (q (w 0x121e055863909d6 0x36345cf80e5108d 0x368c25287490872 0x18b4601872f0952) (w 0x1143068435124a 0x63c6104439890e 0x80438f81b10baa 0xa9c64086e503fa)) (q (w 0xb0c316885507b6 0x2b2c4eb867d060e 0x12bc255843904a6 0x183431c84870962) (w 0x11428484df02e2 0x61c48744398282 0x18241418148890f 0x1014009830e8507))))))))) (q (q (q (q (q (q (q (q (w 0x35343258283080e 0x1844578527169a 0x18b4283861917ba 0x157c33e8d51064a) (w 0x11426f81710c1a 0x11621c8d550aae 0x34a2073c0e70b09 0x1e62141c3350876)) (q (w 0x1a3a21cc6e5154e 0x29e22c2c0c10176 0xf9c081490f90ee 0x14c46018c528207) (w 0x2d1407e80c10176 0x1140d3860d01ca 0x1a7a4c0c1410c5a 0x33ba507c01d0386))) (q (q (w 0x12946d188471246 0x243a423c74d0e62 0xffc42384a505be 0x283c2548c030d3e) (w 0x3f405c8531003a 0x183405580e5168a 0x211e4c0862d008a 0x129406a82df10ed)) (q (w 0x211e0a0884690ef 0x14e462080c11b51 0x1ada1e1c0470786 0xce4184490f8dbe) (w 0x1a346278b01154e 0x2ec14f82d905d6 0x5041318dc318e6 0x19f459b42d981ca)))) (q (q (q (w 0x14c400e82d90f3a 0x2d1465f80fd0fe2 0x137c423814101ca 0x32b216cc045034e) (w 0x10fc221801d0082 0x35aa19cc0fd01f2 0x21d20b3c91d02ce 0x2cf428b81570626)) (q (w 0x140c30686570b12 0x21d62b98888908f 0x248e00f80210a3d 0x360a4c0c55f05b1) (w 0x36a440e80c10176 0x157c3ca80e504c6 0xb6402281a700c2 0x142a98b42941f))) (q (q (w 0x14c4257869f07fe 0x3e407e8339003a 0xce66b8853301ca 0x6641fe86b915c9) (w 0x110c21f82eb008e 0x154e0728be3179e 0x1140d380ab0671 0xa3a19cc27505b2)) (q (w 0x1fac05c8d3b0c9a 0x154c25484b1168a 0x55407289810fca 0x21d42958d250c0a) (w 0x155c0d3860d064a 0x11419c817705b2 0x11419c817717ba 0x2812022c141141e))))) (q (q (q (q (w 0xc3a16cc4eb1896 0x55443a4339801e 0x5dc0304553829e 0x17fc4b6498197ba) (w 0x18344f2884702ae 0x1d9a4b6c0d50a06 0x1db46494a058c5a 0x18341e484ff0ece)) (q (w 0x22343c443c9892e 0x33645ac44ff8efe 0xc2404981b68edb 0x1bc410081ff07c6) (w 0xe7c59a86c113c2 0x24e61e8b291756 0x1e52507c5ab04a6 0x1fac33c893b122e))) (q (q (w 0x269a48bc4970c72 0x2e2a49dc79501aa 0x19e42c48ca307ae 0xdb24d3c497177e) (w 0x36fc66e8335083e 0x18b433c81e710ca 0x79e22e84970c1a 0x70437887f307c5)) (q (w 0x163c2c686e50d82 0x35e20e0c5d50bb2 0xdb427b8a49063e 0x30f40e087c907e2) (w 0x1e2427f85ab066a 0x15d43bf8bc103ce 0x1df422e84970f06 0x24aa0e0c55f008a)))) (q (q (q (w 0x1dd20f3c6791b7a 0xa14297865717ee 0x107e05c86030bfe 0x107c2ce8a49173d) (w 0xc943af8b911a8e 0x1df424b845d0382 0x195a0e0c0450c1a 0x1bac2c4858d0eee)) (q (w 0x25b220fc7cf0f22 0x2ac20f84ff85be 0x19f431681910c1a 0x1142af81c10f9e) (w 0x24a0c8c4a502e2 0x101447c40938b56 0x15c1eb8cf0883f 0xc3c0db8ca30e4e))) (q (q (w 0x16242ce8407080a 0x5240ab817f0a46 0xb7c06a8a5d0cae 0x19f43168da70f22) (w 0x5c43ae860d04a6 0x1294192855f008a 0xd520c8c1c10322 0xddc1b983e5129e)) (q (w 0x6dc18980571a8e 0xd5622e815f116e 0x30f42c7858d0ed9 0x1e9c594888d12a2) (w 0x148e56582530f3a 0x16ac2e88b790bb1 0xddc026836c8ba3 0x28142e883c88dd7)))))) (q (q (q (q (q (w 0x117424b860d04a6 0xd5427f85228793 0xf2433c8497086a 0x94c0c8855f0aea) (w 0x283c3f143558382 0x2b2c1e4867906aa 0x7042af80450c72 0x18343b343558322)) (q (w 0x1d7c2ff845d0abe 0x7040c88355092e 0xd142668dc68793 0x175400984ff8b52) (w 0x35c2c4859d0e42 0x334c6d3879d050a 0x19e456582530126 0x2e446a384070792))) (q (q (w 0xd5428483250ebe 0x7040c8849708ba 0x24e02286390abe 0x1f6c48b8c9d1275) (w 0x24c3e887811aa2 0x32743f54191808a 0x1143e88781134e 0x13fa0e0c0931aa2)) (q (w 0xc3c2ea8cd7129e 0xa1406b85890b3a 0x101c12981c10f2a 0xc943af8b911a8e) (w 0x1d9424b845d0322 0x24c3e88d510f02 0x19746594093808a 0x39c57f40d7987e)))) (q (q (q (w 0xb9c66186bf0d1a 0x177421d853a81cf 0xbb461f86630cce 0x7dc0138c568323) (w 0xb0c59e8a570602 0x18345df88330b12 0x302c0dd41c1892e 0x1a32142c0e505da)) (q (w 0x9ec66180bb0182 0x370c13182fb037a 0xf263e983558b0e 0x129416f80d5108d) (w 0xf2427fc7910877 0xf2602287d90c5a 0xf240228c7309fd 0xf2602287d90c5a))) (q (q (w 0xf241aa81e30fe1 0x326460c43559ae2 0xffc0e1826b179a 0x9c18d86d10d02) (w 0x1e8459e8a570732 0x2ac5df86790b12 0x125c28180450c1a 0x1e7227fcbc10b0e)) (q (w 0x26ba21dc4ff0876 0x17fc316879d08ba 0x35c41e483550876 0x70221dcc7306ab) (w 0x1d120e0c9eb0b0e 0x7043f9845d19c2 0x10ec24b8be30952 0x24c0d383c906aa))))) (q (q (q (q (w 0x19e42df41c19ae2 0x18343f188330586 0x372c02287cf092e 0x20cc10785a5075e) (w 0x1f8c24b8bbf0cf2 0x11430681c10f9e 0x2e45c841c1850a 0x1d7c301887486ab)) (q (w 0x16e417d880c8793 0xf0c5a1443b98e6 0x149c12785890baa 0x10c462480e707ea) (w 0x10ec05c80bb0182 0x2bf414f83250ae6 0x1834072826318e6 0x1140d384a50fa6))) (q (q (w 0x39c43b879081cf 0x110a073c55f008a 0x3940dd89410cbe 0x125c1aa843a8787) (w 0xd5604981c101ce 0x5dc3ce86790d25 0x39c24b845d0792 0x24c0e08355050a)) (q (w 0x39c0f187d081cf 0x70607387eb008a 0x2c64202831f0025 0xa1622e878b10d6) (w 0xa120e0cc9d0381 0x1e5422e80d51492 0x1f4424b87650382 0x4a0e0c04501ce)))) (q (q (q (w 0x351c301830f115e 0x1d7c52481f10faa 0x183422e83250ae6 0x1f4424b87650126) (w 0x24e07381c1008a 0x39e2fd86050345 0x24a0e0c1c71379 0x266c3ec41f180c2)) (q (w 0x2cdc5c1804503e2 0xbb45c0428583e2 0x17e42b8870886ab 0x26b414743c98c06) (w 0xd4416b443b8cae 0xebc32b42d78f16 0xc7c16b843a86a3 0x17fc3038603080a))) (q (q (w 0x18345b18b190bf2 0x297216bc45d092e 0x24c06a82d7029e 0x36ea16bc28503e2) (w 0xc7c3c581511a86 0x17e42ff86030792 0x15c43068b631632 0x7c416b80d508ba)) (q (w 0x3522142c2850126 0xc3c02587270696 0xb5e2fc8407080a 0x1ce416b80d50291) (w 0x1df46d2864b1232 0x55c0a7804502e2 0xc9429388af1302 0x5fc283856d0c1a))))))) (q (q (q (q (q (q (w 0xa140498bdd03e2 0x253c1a5836c808b 0x1d7c6a380cf061e 0x11424b845d161e) (w 0x26042cf81f102fe 0xc942b6814f0a4e 0x24c142850717ba 0xbb43c440458c1a)) (q (w 0x131c22d844a8127 0x11f40a687b882e3 0x7c63f68cb708e6 0xb5e3ee815f1469) (w 0x10ee1a385710aa1 0x17a227fc47d0c89 0x2c343cb44018802 0x16962f8844a8a47))) (q (q (w 0x2c322dfc18919d9 0xa413c45d18b12 0x1334374402984c6 0x162c2b385d48d27) (w 0x16fc4e0829e8dd3 0x1bc613180bb0182 0x17de2f585f71141 0x13e2384c67913e9)) (q (w 0x25cc2e947678916 0x79c32787bf0b12 0x11c41eb80610be2 0x22ac08484fb0f62) (w 0x18bc24588670eaa 0x18422d87b08c9f 0x1d9c327855f0f6e 0x368c317848b10ce)))) (q (q (q (w 0x179c1338a8e80c3 0xbe611b82f884cf 0x193e0a981550c11 0x1db63c680ab0f1d) (w 0x1dde02280ab0e35 0x112a030c4c300c1 0x114c331478b8682 0x131422d878a8fab)) (q (w 0x116c2628b128f17 0x2ab40558bd09067 0x21963018554908f 0x2fe2435c61d0896) (w 0xc2c42948778c36 0x2f440098017072e 0x1692429c3ef188e 0x186c0b845a58bd6))) (q (q (w 0x107e248841e916f 0x245e2dd834d17ad 0x7607e801d01f1 0xcee0cb833b1961) (w 0x1afa0b2c1650a31 0x2122495ca3d1406 0x292a424c61b098e 0x2c2407c80ff007a)) (q (w 0x195c316867c9277 0xb40e749418caa 0x10a2016c1790a5a 0x363a4b6c32b092a) (w 0x1624323498185a2 0x269e23b83849337 0x106401e80211139 0x26b607c80ff083a))))) (q (q (q (q (w 0x3f401f80410a7d 0x35442f47578eae 0xfc628485f8c2a 0xa8400e80fd04d2) (w 0x26be4f58af1053a 0x27d62fd86070895 0x2816186830f0895 0xb9417688490e41)) (q (w 0x11f43a5871a941f 0x1384596474b88e6 0x2c0c14f4a3588e6 0x7f431286231026) (w 0x191c4d486411906 0x328c52083d9146a 0xa1438e86150e16 0xa161d887110ad2))) (q (q (w 0x204e36287170799 0x325a4e5c3db1395 0x14aa51ac6250c46 0x9ec0ab85e10ba2) (w 0x1eca2e8c2cd04fe 0x1542525c0ab008a 0x18741a3815102aa 0x13446774a518eb2)) (q (w 0x1143b64a5d89ae 0x12341cb476d8f1e 0xcf436e86be94f3 0x2cf45948a0d03ee) (w 0x5540a8897c941b 0x100c306864e92fb 0x2ae61f78ba2951f 0xa3a53cc49d14f1)))) (q (q (q (w 0x18b45474ae58c2a 0x20c641884b8951f 0x30fa43bc4c710ed 0x2c4e06d8b0385da) (w 0x25f258cc2530dd1 0x11cc323497d868e 0x2cb618985150856 0x2a3a59ac4d9072d)) (q (w 0x16742974a8f8c36 0x5540a7832116b3 0x10241cb4b638c16 0x2e0e26d890c96f3) (w 0x2d5a5c3c49d170d 0x2d5e25386570b3a 0x186c1e783d30a89 0x151605f8784879f))) (q (q (w 0x2cd23c2c3fb0831 0x12544ab4b3589a6 0x1d3406a8ae492af 0x1dbc1988bc90586) (w 0x5403f87770e36 0x53c008800d02a6 0x53c49b4ae585ca 0x24de29485a702aa)) (q (w 0x15541a68b791189 0x544008800d002a 0x79449b4b7982aa 0x66249bc155029e) (w 0xf445184b8b807e 0x163452d43d192fa 0x13bc2e98711095a 0x154c07c801d09da)))))) (q (q (q (q (q (w 0x65c3a483e1027e 0x264c62f88ad0032 0x16ac59a844d01b6 0xf4439285c50abe) (w 0x1da40f483b90682 0x1dcc22c8b7f0c72 0x343bb8723151e 0x1e821e8c011002a)) (q (w 0x123c317814d0cfa 0x183454783d1072e 0x1ddc39184df16fe 0xf460088015001a) (w 0x343bb88ab0e45 0x2ba2247c011002a 0x332c60b45538ed2 0x18a43138769141a))) (q (q (w 0x14ec02388870d4e 0x15dc2d586610bba 0x1fbc6a0458d8abe 0xcf436e86e10dce) (w 0x1d845b183970772 0x189c29d80470b1a 0x19842bb85dd0bbe 0x5400887770ed2)) (q (w 0x123c2d5855f001a 0x4fc4d88c328aef 0xd044c9801907c2 0x543b08b63072e) (w 0x163631c8011001a 0x272c4a880470aa5 0x12b4259858d111a 0x16ac24785770952)))) (q (q (q (w 0x1c8c0f487730b8a 0x4400a800d0eee 0x2cfa247c55f0a66 0x1b6c37086c10fde) (w 0x254402383c1067a 0x154e3b4882d1396 0x2e40628a6d0e99 0x30ca2bbc14f02a6)) (q (w 0x106459f84e108f6 0x10241cb83b90aee 0x2d8c305864f07ea 0x1c8c31c85530ec2) (w 0x154e0088015001a 0x30cc4cb84e71675 0x106c1cb847b0772 0x193c1fa84090832))) (q (q (w 0x1da42848b630c16 0x1c8c30d855f0c72 0x4400a800d0eee 0x14ea2c6c48f0c5a) (w 0x16322e2c53d15f2 0x140c3b0860b0aee 0x1da437386dd0b8a 0x50427683d91362)) (q (w 0x123c30d862d0aa6 0x443bb855f0e46 0x13ac23a800d002a 0x18b430d855f0aa6) (w 0x1ddc391848f0282 0x154e0088015001a 0x3142bb860f0e99 0x18c28483b08aef))))) (q (q (q (q (w 0x300c20d8021132e 0x186c307864f07ea 0x3e401e84750c5a 0x26b457d869d01fe) (w 0x123c0a089b10aee 0x5400687770e46 0x16b43b4855f0022 0x196414b448f8aa6)) (q (w 0x1b942d788e3154e 0x123c39487690b5a 0x16b42bb89ad08ea 0x1da40a089b10aa6) (w 0x123e0088015001a 0x15dc1d88aa50e51 0x15b438885710e1e 0x123c3b2877714a2))) (q (q (w 0x1d54008800d002a 0x1b1452743d187a2 0x191c555847d08fe 0x23c410c824f004a) (w 0x1da40a083310612 0xf443b7858b0aca 0x154e0a08be6891f 0x5a431286a90d16)) (q (w 0x28bc1d881fd0c82 0x1d5423e807f0186 0x123c161828f0c2a 0x1da40a781530e9a) (w 0x162c2b285090172 0x10fa247c3d10ede 0x1d64499858d98de 0xc6c22c86d90daa)))) (q (q (q (w 0x11fc18985e30856 0x26a428f851908e6 0x54006871b0ed2 0x38c2c6451f8022) (w 0x116418d87590daa 0x2cb42ef847f14ce 0x9dc47889610c8e 0x30405d871b0a3e)) (q (w 0x15942c5848f018a 0x341e8876f0ed2 0x9de05c8011002a 0xe14247c47715ad) (w 0x5241fa87f71172 0x16242d383990766 0xc943ac87250a5e 0x1c6c6008bdd0c22))) (q (q (w 0x79406280c10176 0x53c008800d002a 0x2e43b7876902aa 0x2b9433f866e8a3f) (w 0x171c0a487730bf2 0xe1c1d9861f0c42 0x14bc2c485a70c86 0x79460083250eb2)) (q (w 0x1dbc26f81e902aa 0xb0c49b856d0aae 0x53c0a98613051e 0x11f43a788f48b1b) (w 0xa3c161858d0eaa 0x1d8428f874d0c26 0x53c0a980b904ee 0x9de1e8876f02aa)))))))) (q (q (q (q (q (q (w 0x177c18987330c81 0x53c23e8419083a 0x3542c6451f82aa 0x1dbc309851f0e36) (w 0x4400a800d07a2 0x18f413d451f84ee 0x369c3ac458d8bc2 0x14bc2d383b3029a)) (q (w 0x21d419287250e1e 0x53c0f28bdd0c22 0x147c39483d102aa 0xece0088015001a) (w 0x1c3c27482410fcd 0x155c2b983d90daa 0x9c2958997063a 0x106420e83f90626))) (q (q (w 0xb243b4814f11aa 0x23bc2c88589136a 0x1ca41d9875508fa 0x3413b87610a3e) (w 0xf443b78011002a 0x1d346d983b08483 0x162c284870f131a 0xf443b782770482)) (q (w 0xece0088015001a 0x248c58f80dd18a5 0x50407c80ff007a 0x9dc12085650b16) (w 0xecc0d383d10ede 0x9de2ff8dba8483 0xece2ab89371a15 0x25f41a381710b91)))) (q (q (q (w 0x17c42f5878b03d2 0xf4624484f882e3 0xece68586130765 0x147e5248b87072d) (w 0x1dcc263845b11f2 0x2584323862108e6 0x17c430987110b16 0x5400682410eba)) (q (w 0x102428f463d8022 0x186c263845b0c9e 0x187c31084730ee6 0x1d742c589610c8e) (w 0x13240d2451f8482 0x1dcc33d882508e6 0x1bbc29741a58c72 0x2e1c27b85a708e6))) (q (q (w 0x224c00c845b07e2 0x147c3b081a5098e 0x5540a781e50c7a 0x18e43aa82410eba) (w 0x6960088015001a 0x24dc53185730549 0xb0c31c82750c26 0x248c628451f834a)) (q (w 0x3fc5f380e101ba 0x338a31ec76901f2 0x18f417f85db07ae 0xb3c16382410eba) (w 0x18f62c588ef08e6 0x2e1c53c88f9072d 0x22fc22d8adb0ee6 0x1d92337c4c9082a))))) (q (q (q (q (w 0x1d743378a5702e2 0x17c42f5858b0482 0x54c31e80b9051e 0x5438882c3029e) (w 0x69428f8011001a 0xfbc050414f8eaa 0x2de40e581c900f2 0x198c3b285a9015e)) (q (w 0x7a40a8861f101e 0x2be120875d0ee6 0x106c27b844912d5 0xfd422d83f100e2) (w 0x127c3aa80af0c9e 0x9043ae876f1a42 0x11ac1de8988815f 0x203c44385d30bbe))) (q (q (w 0x195c39285890b56 0x6405785f50c3a 0x1da41528a0f0fe6 0x34843b98577093e) (w 0x1d54120875d0ede 0x298c008800d002a 0x53c3b7860f05be 0x187421d40af84ea)) (q (w 0x157c2b587650e92 0x217a0a7c15502a2 0x1d740a780af0932 0xc7c13b40af8482) (w 0x1174215842d1492 0x1c6c30a80d50932 0x1d643bb83b300fe 0x440068015015e)))) (q (q (q (w 0x2e6a0a7c2410eba 0x54631082ed119a 0x53c2fc845d0859 0x1c6c30a80d50932) (w 0x1d643bb83b300fe 0x34120875d015e 0xe5a057c011002a 0x1264599812900f2)) (q (w 0xb9405c871b083e 0x31cc2dc88050ee6 0xb3421a80ef193a 0x5400887770ede) (w 0xb344498019001a 0x1dbc0f781e505c6 0x3405787290eee 0x9043ae8011002a))) (q (q (w 0xb3443e876e81df 0x31406c85b90586 0x3405787290eaa 0x9043ae8011002a) (w 0x6424c8ce081b3 0x1d7422b84c71126 0x2a3c3b782cd0482 0x1ca4077872301b2)) (q (w 0x540068011015e 0x1dcc166815081b3 0x34057872901b2 0x338a057c011002a) (w 0x53e00c83f1093e 0x1c8c120875d0fe6 0x4400a800d01de 0x1dcc17680af0ede)))))) (q (q (q (q (q (w 0xfc4671400d81b2 0x2be09e814e8023 0x186c3928b890e41 0xc3422d844b0c3a) (w 0x2bc38e800d061e 0x50439340af8992 0xe241c68393015e 0xbb439040af801a)) (q (w 0x136c22a40af815e 0x50445b872681b3 0xe341868393015e 0x2be006830f0712) (w 0x3be3cc82cf1985 0x34187830d116d 0x54e38589ae829f 0xc340a980db01b1))) (q (q (w 0xc1c127861b061e 0x26fa0a9c00d015e 0x13bc4d8831d1566 0x1b5c38d801d1236) (w 0x3bc30f86c508b2 0x1d2c33f867114e2 0x2bc185870b0c72 0xe241c6814f0e4e)) (q (w 0xb9c17582e50726 0x136c22a8a0501b6 0x186c006830f061a 0x157c39240ef82a6) (w 0x93c100894b0baa 0x1a34361879903ea 0x3f40c3803f017a 0xc4414f801d168a)))) (q (q (q (w 0x556006830d0e16 0x16a40aa84590e35 0x182433b826104da 0x3bc38e862d0c1e) (w 0x136c22a8a0501b6 0xc3418882eb05ce 0x1c9c30d80af061e 0xe4c1c4838d029e)) (q (w 0x3be0a982e5001a 0x19120aac5910c81 0x17b430f8a7308e6 0x3e4338871b0172) (w 0x115406d867f0c92 0xc2c31c82cd09b6 0x186c057830f061a 0xe241c6814f0e4e))) (q (q (w 0x54c172800d0726 0x28120a7c0ef0e52 0x54e006861b08b2 0x54c0b8c7f90e35) (w 0x54e0778729015e 0x1c920b8c60d02e1 0xc442ab855f0aa2 0x1c6a0d2c00d061a)) (q (w 0x3e405c80c5085e 0x36c0a9844702e2 0x34057830f0616 0x3bc394814f0e3a) (w 0x34187830d01b2 0x244c39340d98c36 0x3be25484c90cce 0x14ec36f83c10679))))) (q (q (q (w 0x203c54f85dd0d86 0x1c942af85ab110e 0x38407784550c3a 0x93c12289af01b6) (w 0xe4c38582ed060e 0xc3c1c4838d061a 0x1c840578435001a 0x30c34640af81b2)) (q (w 0x8cc2e440d9817a 0x246a077c5510a96 0x1b742e2414f8c42 0x15842eb41538dce) (w 0x15944508a8082e3 0x184c54041c98aae 0x4820e5c5650392 0x12643af41e580ee))) (q (w 0xc3c2b5807f0e36 0xe241c680af155a 0x97a0f4c00d0726 0x263438d80b908ba) (w 0x1c442c5830b1862 0xf4c00d03d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378741267),(3,220453289377796),(5,1040455223477985427),(6,163),(7,119860593524869),(8,123709823836305),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,2147663877),(20,2150150837689940076354300782198788),(22,604184865318429918686031954053),(23,604186074244249544311061151885),(24,936857034120347781),(26,9003002018649834406021),(34,16980287575),(37,9076843046387410083975),(39,1144036364498878599),(48,1153060607929049172),(61,7231902889799566033029),(63,6980034645),(70,140201625510042),(71,8302021206160155213958),(72,1040433780048076967),(73,139649251532840),(76,792729751416569992),(85,16979255381),(86,122055791108238),(87,118207298977924),(107,38387453497865688186150934),(108,222656809050118),(115,8560329690578819547270),(119,76775866388575340004491462),(129,113811265822856),(133,1126021967399051411),(136,9335047913926496256052),(137,9224358429639392583858),(147,51683154124822),(162,572014334193483838),(163,123706870472837),(164,1031445275242807444),(165,16913375373),(166,125908847091925),(167,69827377799260),(168,8523849788),(169,2231327531125884027914266243350604),(170,68727664771149),(178,3984965149814423920645),(179,3837377684773577949189),(180,10773132750418941878276),(181,10773348923201055662084),(182,10773348927599370608649),(184,69825901346857),(189,101167217877125),(192,810742502202318980),(193,1026915284316102788),(194,69825095983126),(197,3837386664484639416356),(200,572017632795746391),(202,97318457409577),(204,10847144907794660253702),(209,74357498236005667501834374),(210,9076545762076585394281),(212,34088887427113),(217,722988418703555085364703068164),(220,47833453936662),(221,5839044670),(222,55528894382125),(223,262474118076930293647676858374),(224,2515281265576933626857288125284398),(225,6308945939),(226,1148555359436914863),(227,468429893160902701),(228,623995532613738370227689259113),(229,623990092152348154921473187945),(241,1148557008503054549),(242,846771848037433489),(243,77078356151935925822840994),(244,68007464406147340490416169),(246,69825901084731),(248,1135033014608027745),(249,102266259734690),(264,9408979013656687059092),(266,68723637968928),(271,3355828239),(273,990910679573176468),(278,7674620246167789863048),(282,8154397711225463095432),(284,16040902799),(287,1819512527600820256),(289,53330475081745),(293,68723436593188),(294,32988368994321),(302,1342316552),(306,32989308690452),(307,30226281707103378114510854),(313,619044377583625476291826188443),(320,8523825255),(321,609136625549358371544742027314),(322,2542574905778865057049024881947894127677218838),(323,846777897163456660),(326,1040457421158785193),(328,69827377741886),(331,4095641104608263618604),(342,58279955439636),(349,1144036362820960398),(351,1044949476047913029),(352,8523161632),(363,1026879545892315177),(364,307041169856085833996399394848),(366,9445872477612233072813),(372,68723637919785),(378,14905541226987331616800),(380,139654017310906),(386,31435871794157193961791520),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(395,490925348289396781),(405,1031444175731146949),(408,6510067772),(409,1026937276964839556),(412,65894242622850079749456006),(413,6912925703),(424,76473782561661419192361148),(426,127558852010071),(436,623991905946860888497117528197),(446,1076486769678467226),(449,9335097462319832473769),(450,1837526928123871308),(452,923326993851793540),(453,68726724976693),(454,932334193106534532),(456,1153045214564941969),(457,986377388634980484),(458,4161241129),(467,1076480171736342663),(472,1026920227353051177),(474,1008905279020638229),(481,572014334193623110),(484,127007754363015),(486,13429788191944442740780),(487,77077212323189069018480783),(488,9445746397715938083029),(512,990388907281769675807300927506),(519,53332153114677),(527,17114554581),(533,990910679573102740),(537,9261364524272049627284),(540,32039854985043496782905376),(541,9076838540038265708710),(550,999917878962077846),(553,554003234286264358),(563,1837537925454864445),(579,12819161110),(583,68726725288027),(592,69822545518633),(639,563017030140862524),(642,179776997064803),(645,9003051565391419875492),(647,3726688205987186515988),(648,38388006931716396070641746),(657,810716660591591531),(658,139102516609205),(661,1062977070777794724),(664,5838544903),(666,4095650118955552137298),(673,9261373532570748764310),(674,1787975784867209222),(676,1842030525804879918),(679,1071984270166769830),(681,794671),(686,486445391383175204),(704,2150175607069896729350563697115180),(705,563003284902903825),(706,224853684822022),(707,57181517570055),(710,563017579627978772),(716,563007134804353069),(717,13503584176538181550126),(722,1103503968993730758),(723,138554371571884),(732,4026966036),(735,32038674240281149647765508),(737,139654017630414),(738,98531513050719486512644174),(739,131407076245678),(740,139654017433774),(744,8560320682276428357652),(763,9298271529816292950212),(789,15053110685878018850874),(794,1148555905367113890),(804,68725986992181),(810,1153060608667254972),(812,46733271195701),(818,9335043388883439091857),(825,1153061708313116862),(826,125355601207437),(832,213856219611140),(833,572010484829167686),(834,216055242866692),(835,118211795656837),(836,1148517422460141730),(837,1751958533056086060),(838,222652312633348),(839,224851335888900),(840,3984965149814021595204),(841,1013430876934627473),(843,3252489),(844,563017031013433421),(845,3318025),(846,3350793),(847,3099287203109908037636),(848,3318037),(849,88255274419400942389723140),(851,468430992672546863),(853,3252517),(855,3350821),(856,3186983),(858,3252519),(860,3350823),(861,1769972931565568044),(862,1751958535203831884),(863,1783483730447679532),(864,1769972933713313868),(865,1819512527466643500),(866,1842030525603495980),(867,8191286722713437462673),(868,3219773),(870,3350845),(871,17614238573116593932890688833116487684),(873,55528894341140),(874,3252549),(875,3318085),(878,3252551),(879,3318087),(881,1806001730732277836),(882,1824016129241759820),(883,1783483732595425356),(884,563010433339228201),(885,1044953874766004359),(886,572010484829167638),(888,119989798567733490413281301),(890,14315123785353289572356),(891,418881500093194260),(894,1013431976714739920),(895,1139537711398051893),(896,3318111),(900,77078356088885531173904590),(901,80273342496875),(903,756685010740740136),(904,1026900988382969956),(905,3285357),(906,1643868844672458756),(908,262472608100405039658971807788),(909,954843394345042004),(910,1134987379439861884),(912,1143994578694602878),(914,1035908187637710950),(915,1008926177124515936),(916,810728206269186100),(917,572025879535558743),(918,3984965149811403989012),(928,468418345805676589),(931,563003285574426644),(936,7268503610982702424105),(937,15053106172381042032672),(939,3837386693625120030727),(941,73753035317191154398240964),(943,1031448024491663570),(945,1153060607592603709),(947,9445872500154973249752),(949,9335115478367811158180),(950,139102583685172),(952,15906668685),(955,1139490979067232343),(962,50583239294995),(965,1108009217821393103),(972,222108462841888),(975,262461424171356899302904479748),(977,5132068671379934140420398895186082),(978,2109620692289712716710386317246500),(979,1035926878865449012),(980,4161011729),(981,125356406022196),(982,139653278580841),(983,138553766936681),(989,2150185509078721687464053985058853),(996,11275468849),(1002,4685968447862754230310),(1007,98531291680769657035685929),(1011,57180980633648),(1015,224855832305670),(1017,507921),(1020,46732801212438),(1021,51682885672982),(1022,563009333223923780),(1023,69825297276990),(1024,557135889458781340596358414471),(1025,8523332619641111781512),(1026,5704745013),(1027,9408812373322977894598),(1028,468430990793293846),(1029,69825297104934),(1030,5838733332),(1031,69827176489022),(1032,1153061708313116883),(1033,307042076882518952194490089516),(1034,8523595798),(1035,936828446482432135),(1036,51682885394454),(1037,125358553505876),(1038,4161183766),(1039,7674638260566366494760),(1040,9445872502353861918882),(1041,9408839395470833500310),(1042,69827377725500),(1043,123709488226454),(1044,9002984002601855647877),(1045,468430992672415785),(1046,495453140528439366),(1047,1040449722765156487),(1048,32040076422541273759072332),(1049,140752589611215),(1050,60480052396080),(1051,7932847631706153353351),(1052,9076843046387410722982),(1053,1040450275608510614),(1054,69827377872990),(1055,3557064724),(1056,572017632124526614),(1057,9003002018649834406093),(1058,69827377872958),(1059,9335034403677772824780),(1060,1148557008301646014),(1061,122060287959175),(1062,8523825246),(1063,6510313552),(1064,1112492474403037332),(1065,626465669999504546960073957460),(1066,5132068673494926748087891515539488),(1067,139104663273524),(1068,32039854985043497118449708),(1069,139100570427539),(1070,968383332164452484),(1072,69827377856572),(1073,47834460618772),(1074,9076870067984168173734),(1075,1153060609606779061),(1076,633901773675207329297907171490),(1077,71939609662750368669941926),(1078,1153060607593439420),(1079,1108004270019068039),(1080,118761551667347),(1081,8523218976),(1083,1148557009174143191),(1084,468430992873914404),(1085,47832111587335),(1087,69825498669118),(1088,9335052421375286984858),(1089,46733808001044),(1090,1153061707440652496),(1091,69825901346878),(1092,1044961022799683748),(1093,1153060609606820021),(1094,69825901404230),(1095,118761551667348),(1096,8523235366),(1097,491537),(1098,9224322400842373619866),(1099,8560320698775009263749),(1100,1652879343401680972),(1101,9445881522749001547998),(1102,32039670540121858879045636),(1103,56631627259945),(1104,76171329691790631067287748),(1105,4026966052),(1106,53881573187643),(1107,2751725575),(1108,1044962115666583639),(1109,16980336855),(1110,572014334193246230),(1111,9335151507164830122189),(1112,76473634987712128386293907),(1113,4161183782),(1114,139100905914530),(1115,1148541614467727558),(1117,636377653311096785368995504210),(1118,55528894308390),(1119,69827377856604),(1120,8523259942),(1121,54431530385428),(1122,42041825443638678169279933591151755396),(1123,68723033899040),(1124,69825498636358),(1125,8389607469),(1127,6510329873),(1128,114905475416096),(1129,218254266122244),(1131,140202632241302),(1132,53332152754193),(1133,68725651185684),(1134,30226281806164425760096260),(1135,1319612968828518444),(1136,81919790981188),(1137,29140078297108),(1138,5704687652),(1139,67623992074260),(1140,68725651447861),(1141,6641584539998488272936),(1142,495453140528119846),(1143,563009333223923732),(1145,103915996954786),(1146,563000536661000252),(1147,1126021967399051474),(1148,140202498285778),(1149,76473634987712128721838227),(1150,46732801359908),(1151,8707709976289488437393),(1152,1153061709319823535),(1153,9408965512754617868478),(1154,14352066847183013888044),(1155,122602056810528),(1156,108308070047826),(1157,2147549191),(1158,77078245480481431733387414),(1159,2679079),(1160,3557081110),(1162,5570347030),(1163,9408884439714182652111),(1164,57177356402705),(1165,68727664844892),(1166,29139205685253),(1167,120960574783635),(1168,68725651243059),(1169,486445941138726917),(1170,9371909852130196578344),(1171,68726255427661),(1172,120960977436820),(1173,14610384314611676856352),(1174,441403896880578610),(1175,68727664451629),(1176,38085074455495893823635532),(1177,224855966539780),(1178,1013430876934693072),(1180,544758907138607916221928480809),(1181,32040260876468462656159764),(1182,3984965149811403948052),(1183,495453140528291910),(1184,9335151509363517784252),(1185,454896551270432809),(1186,936845491261546632),(1187,69827176489054),(1188,990895283725566097),(1190,127008694296791),(1191,123709689569415),(1193,572025877991931983),(1194,15089616805076205092868),(1195,1153045214162231501),(1196,1153060607929024717),(1197,1153045214162247888),(1198,1153045214162190541),(1199,1153045214363582679),(1200,68727664844860),(1201,563007134804508708),(1202,9076843046387409543207),(1203,121504558719036),(1204,1126004373065261234),(1206,4949474987839121394242693149343949),(1207,6308946005),(1208,105014636109975),(1209,1035944471051493460),(1210,563007134804508725),(1211,69827377815646),(1212,1819524075560017952),(1213,1022418282630906004),(1215,9408852906269715513494),(1216,562979093835259945),(1217,1031425481885761669),(1218,8560329700476370092167),(1219,9408852906269715611798),(1221,9408965512753543241791),(1222,486444288650321940),(1223,56631627399206),(1224,97318457376933),(1225,1071978770998018193),(1226,1139534415213011092),(1227,32040223973969267557703684),(1228,77380661402821424854696098),(1229,130300517253180),(1230,68726255165481),(1231,131400163344446),(1232,9261305965378909757502),(1233,3837314625581896466439),(1234,1747442840008957956),(1235,123315045764145496264917068),(1236,4612172464368527310884),(1237,53332488593440),(1238,32039928803546090067722260),(1239,477415648314785814),(1240,53332018831392),(1241,382843355748802580),(1242,563000534983155732),(1243,9445881522749001416894),(1244,131398888128560),(1245,752191854459879465),(1246,37480611392548597437677612),(1247,1837526928593731665),(1248,26642407428),(1249,69825498677335),(1250,69827176046639),(1251,7822234720708013883476),(1252,1148536666665402575),(1253,495453140394188877),(1254,8389115949),(1255,1515561),(1256,8560329690578685386887),(1257,3837206520499141869576),(1258,743153319124181090),(1259,4026867744),(1260,7181500464),(1261,1153045214430666960),(1262,968371786755506323),(1263,14429888659),(1264,37480722248671019093557292),(1265,120960709206197),(1266,846776247023599764),(1267,8389484636),(1268,5838979091),(1269,507923),(1270,1139531666433941652),(1271,81919321194564),(1272,53332421550148),(1273,572010485097603104),(1274,999917878962077875),(1275,8523227183),(1276,68726725271643),(1277,130307430523052),(1278,68725584339004),(1279,9408965512753074126959),(1280,1139529467276443853),(1281,8389361723),(1282,609133602681357510002217107588),(1283,981899629007347752),(1284,468430992672604201),(1285,53332488609824),(1288,1144034165945630846),(1289,114361021636741),(1290,130299510718544),(1291,76775201828339497806086180),(1292,70126220825214540153864254),(1293,7181500496),(1294,10773132750418941878293),(1295,1108007568553975958),(1296,572025878931578965),(1297,68726255534148),(1298,572024230200721457),(1299,563003285440167968),(1300,16912310332),(1301,69827377799228),(1302,9408965508355497582782),(1303,4612154448320481894436),(1304,127008492937429),(1305,3099395315889445421062),(1306,563017580701925422),(1307,1139542110049312935),(1308,37782842978067640652111918),(1309,9003074085041038844068),(1310,68725651120160),(1311,4612154448320146350157),(1312,563007134804615245),(1313,468430992672219143),(1314,468430992873758767),(1315,46731995906053),(1316,123709823844559),(1317,139103254085719),(1318,3837386691975785865248),(1321,1135029716073300092),(1322,12818202662),(1323,486445941273698372),(1324,468429892825489444),(1326,9408843898519966613556),(1327,77380587498732848476881044),(1328,8523702366),(1330,8523595835),(1332,31435797989182994966487072),(1333,134702322122836),(1335,114905475432480),(1336,8388976672),(1338,5922721126019523290836145675747332),(1339,12819341344),(1341,572024229395554336),(1342,468396903785209861),(1343,69827377455136),(1344,1026940575633997924),(1345,77078319285472674971369662),(1346,468429889805295621),(1347,127008023158934),(1348,68010121088617062100770900),(1349,752158315597078536),(1350,9003002017000365523125),(1352,972895727079120967),(1353,743153319124181060),(1354,68725181653069),(1355,572024229395554366),(1356,33539064479766),(1357,468400752277323784),(1358,58830852235332),(1359,69826370846779),(1360,8412683654554367066212),(1361,8043748802220791185540),(1362,55528894308372),(1364,563003286044188704),(1365,68726724984891),(1366,981902380337037398),(1367,9408843900169905340502),(1368,15053110669932885622862),(1369,50583642480708),(1370,3689691127350883926025),(1371,8560329700476840444040),(1372,1013431976446238865),(1373,633902378211985201893505482950),(1374,14942434715138039472204),(1375,14610393321811267543116),(1376,12913288357382778961998),(1377,1004420928631717972),(1378,8389492795),(1379,563007134804607024),(1380,30225949706237499448532996),(1381,876585),(1382,1842020079101992969),(1383,9076798001593969074199),(1384,70126220933327874010955926),(1385,4612154448320481894468),(1386,7859209291242790887558),(1388,68722698330144),(1389,1108004270019068111),(1390,1044953874766020741),(1391,70126110225840185393381574),(1392,73752444949314404689027219),(1393,40546159957499229248344856622038425682),(1395,77380661420849021262217422),(1397,69823657410009289765077124),(1398,990904630581035153),(1399,792713258406576263),(1400,34088014839830),(1401,6510051376),(1402,3837386693622704234528),(1403,262460819671553603842240454660),(1404,1468220762757849127),(1405,15053020599040051159118),(1406,6912622639),(1407,56628204453895),(1408,262474420308403212803259908100),(1409,8523726870),(1410,1148538315999994054),(1411,8412683654553561759844),(1412,55531511914501),(1413,139102651064468),(1414,68727664902197),(1415,68010194880076613185478804),(1416,8523317280),(1417,10134478958),(1418,140752589619407),(1419,68726725238869),(1420,68726859538473),(1421,563007134804508732),(1422,15302197353),(1423,59380608016401),(1424,6510313489),(1425,1044942874816946247),(1426,3689691126247949647876),(1427,76473782561666368001245357),(1428,69826236964912),(1429,9445881521099733712991),(1431,815243901531111464),(1432,29139809861637),(1433,1013423728363749521),(1435,140754468642997),(1436,77078356151939224693342370),(1437,37935298805765),(1438,59380540940324),(1439,52232909922324),(1440,138554371711148),(1441,5839142982),(1442,6509740052),(1443,67076786634805),(1444,120960776315013),(1445,572024230133956655),(1446,1148545463832297679),(1447,1071984270166999255),(1448,8523368657784919343254),(1449,1031443076219551892),(1450,70126147096801536703266948),(1451,9335178535358053187732),(1452,76473561133181838802059428),(1453,8523825262),(1454,468400752277233669),(1455,70125593703468927250366550),(1456,1062977070777933988),(1458,6510329948),(1459,9445881521099733852350),(1460,9002984002601856114836),(1461,8523849822),(1462,1013431976446263389),(1463,9076798002144061571207),(1464,130307430326444),(1465,8389304373),(1466,37783470230429187420225597),(1467,9076798001593970114695),(1469,9003074084491283415253),(1470,69827377766487),(1471,139102651064525),(1472,1044962115666501694),(1473,77078245480481431263625366),(1474,15101255815),(1475,123709958062285),(1476,69827377815614),(1477,10847144907794660253705),(1478,81919455436868),(1479,53329065574417),(1480,1031448024491663508),(1481,9003002018649833898131),(1482,9445872501804106219668),(1483,1135006070466060309),(1484,1013430876934635727),(1485,8523317296),(1486,1040491),(1487,981897982156013608),(1488,262470492037476330044412796974),(1489,1013431976446263501),(1490,8523235350),(1491,8523259926),(1492,138554371571901),(1493,60480119504937),(1494,68723033915428),(1495,936861434247258248),(1496,1062977070777794597),(1497,563003285440184388),(1498,9076870068535266394247),(1499,9076798003793396162710),(1500,6510067729),(1501,97927603561242183510564868),(1502,9335065929974743187652),(1504,468430992874070095),(1505,9335178535360133562461),(1506,32039854985043497118474286),(1507,1153060607929073880),(1508,68725986803765),(1509,7969930297429825036421),(1510,7181320242),(1511,51682885287958),(1512,981901280825409620),(1513,262474420013228281626552745988),(1514,47834460635158),(1515,9408911461862038323398),(1516,454892702778163205),(1517,38387305887874955239481388),(1518,127008962683044),(1519,57179973722149),(1520,563003285440069692),(1522,633901773896676362166604251298),(1523,385056),(1524,7859069662060277170216),(1525,563000534513369133),(1526,47834259144711),(1527,9999654948),(1528,563007134804705316),(1529,65894242622850078675615876),(1530,8523849831),(1532,9408979023553500029150),(1533,5838880806),(1534,9335097462319832539309),(1535,56628405936150),(1536,125908511531156),(1537,9335178535351274446865),(1538,140754468692149),(1539,1153060606586691772),(1540,5839044627),(1542,4094124070),(1543,57181517258799),(1544,5838635016),(1545,3099395315890183536646),(1546,55529364168745),(1547,4021845121114304888878),(1548,38085074460002242498510924),(1549,1148538315932745878),(1550,2535563673971069091792498601279492),(1551,5838782483),(1552,13503584176538181550119),(1553,237713202851742561160629633028),(1554,6308945958),(1555,9408884439712303276198),(1556,10847144917140509089798),(1557,495453138984509485),(1558,57179973738535),(1559,119989724974409230571421702),(1561,307042379040186887255003611212),(1562,563000534983155748),(1563,4026900497),(1564,999917878961578119),(1565,257522057164271571864060805156),(1566,69826371084375),(1567,69826370846742),(1568,3763487110841554223108),(1569,382851053470777349),(1570,314468810017979606455237853228),(1571,1013429776952729733),(1572,1022438075987951764),(1573,53332622811168),(1574,2150190451166549817764247190544388),(1575,30829305680793252013326340),(1576,32038674249289996760563716),(1577,1475820599486753849348),(1578,29140078370836),(1580,860289795288826018),(1581,572017631654699070),(1582,46732801286149),(1583,495453140527923222),(1584,495453140527947798),(1585,454892702778335252),(1586,69825297104943),(1587,32040076413534074370113612),(1588,572024230133956687),(1589,7305658333200229924999),(1590,8560329705974398263431),(1591,14610298741271156154444),(1592,262474420308416725801299705877),(1593,5838979125),(1594,1153060608667295932),(1595,468400752277372945),(1596,4095636590559383044100),(1597,563003285440184340),(1598,108307734503444),(1599,1787984032748314628),(1601,68726725247027),(1602,3910970977696532848644),(1603,32040297760945562395926534),(1604,332154806985943009991273135773549839351976),(1605,56629010014249),(1606,56628070391816),(1607,10133946421),(1608,46732801130504),(1610,67076786634771),(1611,4612176960270029504558),(1614,8523538485),(1615,626467786025566774630070681732),(1616,68723436593172),(1617,59380607877161),(1619,12027628455864977121286),(1621,9408979022453518639266),(1623,77380661294670157846200361),(1626,495453140528185385),(1627,16912310364),(1628,10773389486384832880644),(1629,8302030241950336450612),(1630,262471096758649569837196558340),(1631,8523620439),(1632,38085074460002242498494535),(1633,222108462866476),(1634,6510067760),(1635,3837138962656239214599),(1636,1013430876867567824),(1638,123709488275664),(1639,68725584339012),(1640,468429889603969032),(1642,130857387729111),(1643,1035947774888738918),(1644,8523726907),(1645,572025879468318782),(1647,32040076413534074370138190),(1648,1013431976714764433),(1649,123709823836368),(1650,8523368653935823323305),(1651,262473514794787766130082095125),(1652,262473514868597264271750578252),(1653,47834259169287),(1655,981897982156111924),(1657,140200551743650),(1658,1842020081048010756),(1659,139103590605013),(1660,7231862348606625349765),(1661,68726725247029),(1662,67623992074276),(1663,8523849773),(1664,69827176153135),(1665,69827176136751),(1666,572016533283668015),(1667,10773348945741916471300),(1668,722987208043732520057752944644),(1670,463924093772226582),(1671,57181517660207),(1672,123709890871443),(1673,59380607868976),(1674,382851049645481989),(1675,1148555360443424943),(1676,30829305680793252013350916),(1677,1139542110183596194),(1678,1148557008704381135),(1679,69826236973103),(1681,3136216737647807332357),(1682,1112516666678870180),(1683,30830818516475327010717700),(1685,114910844272744),(1686,309517049787042102961060036652),(1687,262474420308385197304903254020),(1688,495453140125351953),(1689,6510329936),(1690,837766848812695697),(1691,262473513614020486333089488900),(1692,1144040764491153513),(1694,626473226745094283685457043540),(1695,9113637413006729183379),(1698,131407143362710),(1701,75564874335436931207626914),(1702,1044961022799421573),(1703,74357498236005667501695111),(1704,126455112343654),(1705,139649252049001),(1707,125359358812256),(1708,8560329707623531487365),(1709,98967321649204),(1710,1099005318040723589),(1711,122105418945713875579994118),(1712,6912925781),(1713,1071984270166843558),(1714,247613700556247612757293187076),(1715,5839167529),(1716,126455917649972),(1718,6778708053),(1719,69825498636373),(1720,15436906601),(1721,54103193955405590618587140),(1722,113809185407112),(1723,53332622827552),(1725,2751627281),(1726,32038784961280735921094660),(1727,113811064496264),(1728,47831507533831),(1730,262470492037476325645896499244),(1731,4685941421315644186672),(1732,7305671852795540676743),(1733,9445872502354197463202),(1734,139103590523025),(1736,1148557008570163388),(1737,4685972933314735030276),(1738,495453137709432877),(1739,123709689569413),(1740,1148544912465641617),(1741,37480611392548597437677605),(1742,463897152650002468),(1743,238718270792957957),(1744,1476534280),(1747,56630687735849),(1748,459414994304696340),(1750,7859123705255805616180),(1751,53332488675413),(1752,77078356151939224693285026),(1754,1153060608063275196),(1755,9224371956932157210771),(1756,631425893117021212385293271185),(1760,1824005679048892420),(1762,56630687875113),(1764,274854728576339464524724011047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a40f7c7770e39 0xe241c680af155a 0x26320f4c00d0726 0x2e438882418b16) (w 0xc2c214842b0c22 0x1c6c3bb871d061e 0x2bc556856b00fe 0x341c98389071a)) (q (w 0x15b46d3872484bf 0x109c1208a811142 0x1c6c38e83110172 0x97c185877700fe) (w 0xe340578aad0ad6 0x9de00683930712 0x1c442c5815f1351 0x97c239827716a6))) (q (q (w 0x1c6c3bb871d061e 0xe340578aad00fe 0x15ac00683930712 0x1afc415872484bf) (w 0x268c45088d30ada 0x177c54080c10176 0x26a45f5827d0bba 0x11cc2108c830c82)) (q (w 0x1c6c185870b0622 0x15ac1c5825f00fe 0x2bc55687770e3a 0x341c98389071a) (w 0x178c4d18a3284ef 0x26a428c83a10176 0x52438889630482 0x1ddc38e830f04ee)))) (q (q (q (w 0x2bc556807f0e36 0xe241c683930ad6 0x28400c4277801a 0x169c0a582071642) (w 0x14bc239836706d6 0x2a0430881491112 0xc2c188815702be 0x7a43938777061e)) (q (w 0x2bc556807f0e36 0x341c98389071a 0x2820a4c25f0ad6 0x82c101836706d6) (w 0x184429788a10302 0x642c4858b1502 0xc440a4891904ee 0x1c740d382750616))) (q (q (w 0x2ab403f871b0eee 0xe4c12f856b015e 0x5260068389071a 0x14bc03b82030141) (w 0x81c05042039912 0xdac10185a70296 0x6454088a106ce 0x10942118b8f0482)) (q (w 0x1c6c12f81490172 0x1ddc2b5807f0e3a 0xc440d381e90e4e 0x2bc556830f0616) (w 0x341c4838d0726 0x1ddc450414984ea 0xc4430881e98ae6 0x1d5c06f8c528407))))) (q (q (q (q (w 0x37e28180ff01f2 0x944103c4af10b1 0x176c2768477048e 0x4fc1f08b210b06) (w 0x11fc23b82068417 0x13bc276821b040f 0x37a120c5d30bb6 0x59c6098c530176)) (q (w 0x1c942818a570eae 0xc2c1eb83db1006 0x82c00c8071061a 0x1ddc38e858b0716) (w 0x1c2c0578aad0aca 0x341c4838d0726 0x90206fc1490e1e 0x1c2c06f85db0b32))) (q (q (w 0x1c742c585650716 0xe340578aad0eee 0x37e00683930712 0x24bc168816319f9) (w 0x138c078843e8417 0x258432385df0b1a 0x50406f42418b16 0xe341c9845d0e4e)) (q (w 0x91e208800d0712 0x2e416688e712c1 0x10a4215860d0e3a 0xc2c1018711048e) (w 0xe4c0578aad061e 0x1c3c0068389071a 0x162c67d42038292 0x184430687110e3a)))) (q (q (q (w 0x902128c20308e6 0x2ab439380df059a 0xe4c1c4838d015e 0x1c41f940df801a) (w 0x1c42120c36d06e6 0x1ddc38e857301be 0x2ab4186830b0482 0xe241c68393015e)) (q (w 0x10440a4870f001a 0x2a0206fc2030932 0x94406f824703d2 0x2bc556830b0622) (w 0x341c4838d0726 0x2fea06fc1490e1e 0x1fc0d2818704c6 0x1c6c1858a810bee))) (q (q (w 0x2bc06f8847155a 0x341c683890726 0x1fc30b81c88293 0x1c6c556830b0622) (w 0xe241c980af108e 0x524284800d071a 0x1fa0a4c0df04ea 0x2bc55681490aae)) (q (w 0x341c4838d0726 0x2a3206fc0df0e36 0x1aa20a4c61508e6 0x5a414e85d3120a) (w 0xdc401380e507ae 0xaac0fe85dd1446 0x26a4323891b1906 0xc3445087110b16)))))) (q (q (q (q (q (w 0x640388615034e 0x1c9c18781491642 0x1c2c03f871b08ba 0xc2c06f87290396) (w 0x2ab43bb871d0622 0xe241c68393015e 0x343c3454019801a 0x9c0e381690d52)) (q (w 0x140c3238625034b 0x162c4d4891b14ae 0x15cc2b887110e4a 0x69c18781490032) (w 0x72c03f871b0e3a 0x2ab4188830b0eee 0xe4c1c4838d015e 0x37c394870b001a))) (q (q (w 0x72606a842e8033 0x1fc38d86150032 0xc2c18887770396 0xe4c0578aad061e) (w 0x1ca40068389071a 0x16bc64b401981be 0x317c25582691906 0x3946128337053e)) (q (w 0x72422e87271b8a 0x22842b68725031e 0x6438786390622 0x37c394807f0e36) (w 0xe2418780af155a 0x341c9830b071a 0x35407282848397 0x1c9c0e587110b16)))) (q (q (q (w 0x1c6c00c870f08ba 0x2ab406f872900fe 0xc2c1c68389015e 0x1c6c0e4800d0726) (w 0x2ab4187830b00fe 0xe241c68393015e 0x72606f8729001a 0x72403f81490e35)) (q (w 0x2bc556830f0616 0x341c4838d0726 0x2ab40f780df0e52 0xe241c68393015e) (w 0x1fc38d4149801a 0x2bc55681490c2a 0x341c98389071a 0x1c3c2b580df0e52))) (q (q (w 0x169c29740198032 0x5261728b2a81bf 0x7261fe89f90879 0x2dba0e5c4c516dd) (w 0x19e43b341e9897e 0x80e3ad88a083df 0xeac0c0802b06e1 0x8364508527041a)) (q (w 0x9063f385b11079 0x17bc2fe83ad06a1 0x94605d8684848f 0x97e28186a70609) (w 0x1a1417380a50539 0x31cc34f40a58d76 0x7dc57b427793d2 0xc0c15787a5035e))))) (q (q (q (q (w 0x140c001825f0612 0x29046518168835f 0x1a2c42c863b0d52 0x97e1558003137a) (w 0xa1628186a715e9 0x26f412f863b0a31 0x6bc15581c7050a 0x29c2f48bcd08d6)) (q (w 0x140c07e80f90176 0x97e0338816835f 0x2842157c9211285 0x81a171c3e907de) (w 0x13bc276821905ce 0x1fd2103c3090606 0x11fc277430588fa 0xcac1718b98861b))) (q (q (w 0x4a409186750212 0x1d1424c80d50856 0x94c6ce42e3827a 0x3ac07687208623) (w 0xd461318bac8657 0x55c5f780d50f39 0x68a1b3c7bf1802 0x1244007436b9a9e)) (q (w 0x34e443c438d8946 0x100c0ab883b0fd6 0xdc19583130fc6 0xe5e3df836708b2) (w 0x1fd21d5c61515c1 0x11cc30683b397e2 0xeca1f9c42b085e 0x55c2148473094a)))) (q (q (q (w 0x2e449e43b38806 0x1e743fa858b07e6 0x55c1d986150c1a 0x1f8c1cb87ad0806) (w 0x1efc22c87bf06ce 0x8040fd830886cf 0xeae20383aa872f 0x2ec06082c90b7d)) (q (w 0xa7c41f88a31302 0x1fc43ce83b384c6 0x39402287f502ae 0x19c1b843f38f12) (w 0x31bc1f144218696 0x166c2ea85d90b22 0x1b7c36e871f0de6 0x63c0d683c10fbe))) (q (q (w 0xffc60f821d0882 0x39434f82770386 0x6dc0d6c05f00b6 0x3941d9891904a6) (w 0x1fc40ab80450fea 0x6de3df83670f9a 0x1174587820905c5 0x3e43ec80d50932)) (q (w 0xfcc07281b7168a 0x1efc1b387cd034e 0x285a0dbc1a71aa6 0x190c3ce85dd02ee) (w 0x322104c1571146 0x42988c11000a 0x1aec35086b31852 0xbac173829f1986))))))) (q (q (q (q (q (q (w 0x2bc2064c0e5053a 0x319c42c8cc30282 0x27e41d082cf0dca 0x1fc464186430a3a) (w 0xd443ce81770fc6 0x17840db878902ae 0x11041e082690bca 0x1fd407288190bce)) (q (w 0xd9c3e687bf008a 0x1e740bb87ac85c7 0x1efc02287f506a2 0x1e240ab83670f9a) (w 0x162c3f143f3836e 0x1fd41a8879d02ee 0x55c1b387cd008a 0x108e3df81b70f12))) (q (q (w 0x82459e82cf0191 0x5dc3f187f10846 0x1143fa83510f3a 0x55c1b387cd0f7e) (w 0x3261f981b70f12 0x1f8c064858b05c5 0x1e241a8879d02ee 0x1143fa8157036e)) (q (w 0x3261b387cd0f7e 0x2dd20dbc4910859 0x126437e42098bba 0x101c067842c85c7) (w 0x2a5427743678c2a 0xd0400743f388fa 0x23ec04844239546 0x18741c1843b0e52)))) (q (q (q (w 0x182c2838d5d18da 0x155c3d58d5b1ad2 0x30944b284428123 0x16c4696438381ca) (w 0x2afc3138946884b 0x109e36d86dd0d82 0x54e4d88a4d02a5 0x303412782451379)) (q (w 0x281221dccc50606 0x111e57580ed01d6 0x317c21b853701ad 0x10de4b384fa81af) (w 0x1e52224cc39061d 0x115e19a8347111a 0x24c228ec2690b7d 0x95463b451f87b2))) (q (q (w 0x109e21385c484ab 0x152e308896d19dd 0x10a2218c0cd0861 0x297441144298946) (w 0x1e3c03f878c8aef 0xd861b0842a8b1b 0x5043c8847311a1 0xf9465d45998f22)) (q (w 0x33ba2ccc5990752 0x22822ebc3e5129a 0x1eac19286110a0e 0x1e9c42245f78aae) (w 0xdf61be86768bf3 0xf2c1e38811100d 0x18ee2818a228c2f 0x2bfa31ec41f0f19))))) (q (q (q (q (w 0x1364677464f9486 0x3ac394466f89a6 0x246048876c8ceb 0x1a862f185011175) (w 0x2d6a353c9bb0a51 0x2cec4cb46d98bbe 0x33543d346ef882a 0x27cc61946fd8b52)) (q (w 0x2441f0813f1362 0x18e43b686fd0a12 0x19c0758018827f 0x1db41ba8add089a) (w 0x2b430280b68e17 0x2d5464f80eb020a 0x1b403880670032 0x1384674436586ca))) (q (q (w 0x26c40a98c330bc6 0x54c2ee8a7b0cc2 0xafc20b472193e6 0x1cc4410847306ca) (w 0xf2c1e9813f0db2 0x3bc11983b909b2 0x3354283856d0aa2 0x1c843ca861d068e)) (q (w 0x1d343cb865b0cfa 0x5040488509086a 0x116c3c884590f1a 0x6209fc6390eda) (w 0x14405980e71aba 0x33bc2048c1b0c12 0x15b42a885bb115e 0x182c1a38cd50a0e)))) (q (q (q (w 0x2ce316876d0c36 0xa6c06d82e51219 0x61c29e85e5053e 0x1e54048862d0c36) (w 0x182c4578a5d0166 0x39e09f879d0eda 0x14dc3f780e1053d 0x1bbc0a9841b0bca)) (q (w 0xa6e4d8847515f6 0x2f455a890b1649 0xa6c4d68417004a 0x235c69a429b9362) (w 0x32d43ba807103a6 0x33bc1fa83b90536 0x1d343cb8c1b08aa 0x1e340a08509086a))) (q (q (w 0x300c398861b08b2 0x24422d87910c5a 0x22bc52e80b30f2a 0x39c09f879d0c16) (w 0x314a0e9c76d0546 0x3f40c78197017a 0x36c62f801d01f2 0x50422c878d03a6)) (q (w 0x116c3c8862d1806 0x1e54048876d0c16 0x74e09f879d0166 0x94c462802d0ee9) (w 0x11c42ea80b5047a 0x149c30486a10b12 0x1114211853b15ce 0xcd41a0834906ae)))))) (q (q (q (q (q (w 0x22bc52e80e703a6 0x11643c6860b0e9a 0x18b43b6861b0122 0x4fc3ce80b30f2a) (w 0x29341fc829a805b 0x1e5c280853b02a6 0x11643c68509086a 0x1db422d87910282)) (q (w 0x1e7405987950122 0x55c0c540b5827e 0x16241cb852f1026 0x275c2ea8307054e) (w 0x15cc1b1877504a6 0x2cc3ca80b5005a 0x14243cb813f0f3a 0x50404889b10c16))) (q (q (w 0x116c3c884590f1a 0x24c2016c6390eda 0x213c27680b588ea 0x19dc1728cc50b9e) (w 0x300c3988d8d14ba 0x1e5430d862d0b5a 0x16a437e8cd50f3a 0x1e340a089b1005a)) (q (w 0x1e5c22d84590f22 0x182c048876d086a 0x13bc4d880b4805b 0x173c3c684ed016b) (w 0xb943258307029a 0x167452e86771136 0x16b430d84350f2e 0x1e7431688770f22)))) (q (q (q (w 0x16a466a87950dfa 0x29dc32b40e78eda 0x13bc25484730cee 0x241a09fc62d09da) (w 0xb944a0867708e6 0x173c18483070586 0x186c30580e7027e 0x1e7443b87910c5a)) (q (w 0x5043b685a90dfa 0x1bf43ce88770f22 0x442073c76d0b52 0x1db4201814d1392) (w 0x36346774111805a 0x182c60187310926 0x1db44e480910c5a 0x179414e413f805a))) (q (q (w 0x36c17283350a76 0x29742bb86770896 0x186c073802d1b1a 0x182c60187310eda) (w 0x24405987950c5a 0x33bc2118992829b 0x300c398874d14ba 0x1024048862d0c16)) (q (w 0x1cc46c6876d029a 0x244316860b1806 0x62e6c68730829b 0x108c1b7806d0891) (w 0x105c189818b14ba 0x124c09f83f50816 0x1db43a684730b32 0x300c398878d005a))))) (q (q (q (q (w 0x244088862d0c16 0x1dd41298a9a8223 0x1cc402b814100e2 0x244316860b1806) (w 0x171c117809e827f 0x1cc4016836f0682 0x244316860b1806 0x4fc059814d0472)) (q (w 0x102447c40b38eda 0x1db4088874d0846 0x22d42908940827f 0xf9c2e080b30e16) (w 0x297409f8b0519de 0x137c3b6802d0e9a 0x18b43058c030e62 0x3634088814d0122))) (q (q (w 0x18b43058c030e62 0x8dc6c540b38122 0x1e4443b88490cf2 0x2ce3b6874d0166) (w 0x141c2b682330aa1 0x170c2e4861d068e 0x4fe589844c8223 0x5120a6c2ed0ccd)) (q (w 0xcd41a3879505da 0x1e740a684a9027e 0x1db401680e70166 0x4fc3b6402d8122) (w 0x2f9c5e28cc48167 0x5044d882ed19b2 0x1e443c684ad0966 0x1e5c059845b08b2)))) (q (q (q (w 0x1db422b84a90eda 0x2ce0a6802d0f26 0x145c3ba83150f75 0x30ec60b85710f1a) (w 0x1774313854f150e 0x2994426818701b6 0x1e4c3cb880b102a 0xd1c2d885b30b52)) (q (w 0xbb43b680b30f4e 0x10ea073c02d0122 0x1e442aa8141030e 0x113422a845b0c06) (w 0xd1c30e85a90f2e 0xbb43b680b30f4e 0x4fe07384a90c72 0x1dd43c882531989))) (q (q (w 0x153c435857108b6 0x4fc06d82a1030e 0x16a417680e70952 0x1db405987a7068e) (w 0xdc42cc8db88167 0x640ea8033006e 0x1c407680eb0546 0x94c39887750ae2)) (q (w 0x1e743a6823d04ae 0xce3b683470166 0x1754184858f1379 0x19dc3c885a90282) (w 0xb9417382eb1092 0x1db430d87930f2e 0xb4059879d0c5a 0x221201bc6390122)))))))) (q (q (q (q (q (q (q (w 0x1e4422d867907e2 0x331409fc73101cf 0x1db426d80370fe6 0xce01980b30f3a) (w 0x18c05380a50d29 0x3f400e875718a6 0x140c06d879701f2 0x24401987950f26)) (q (w 0x95c122824f005a 0x504073403784a6 0x1db412b8731006e 0x4fa01bc0b30f3a) (w 0x2963b68141027a 0xa14053c2a70381 0xdc05283070612 0x1e5c01987950a06))) (q (q (w 0x18e401687930122 0x1752019c0b30f3a 0x1e7430d858f13fe 0x39e3cb89bc806f) (w 0x16ec4a084a719dd 0x162422a86770be2 0x39c11285d509b6 0xa9c30d83471836)) (q (w 0xb9442480370586 0x18b40198309060e 0xb43c980b30f3a 0x39e31c876d0122) (w 0x39c3ca82851379 0xc2417282a7006e 0x1db43c98797060e 0xb4059879d0c5a)))) (q (q (q (w 0x15da01bc6390122 0x1db4201845916fe 0x17344ea81ce81cf 0x140c29f882d030e) (w 0xd7419a83470f2a 0x24452e857708aa 0x1e7430d802d0f26 0x8f4019876d0166)) (q (w 0x1cc4129877500e2 0x173452b413f84ae 0xfe444e81530632 0x26f415582a90bd2) (w 0x1e5c2818a4d0eae 0x1e343c9876d086a 0x2cc3ce803301ce 0x93c31c8091005a))) (q (q (w 0x2d3a016c037048a 0x11541238c070cd2 0x186c1a385711006 0x53626387088123) (w 0x1e540a9c02d0f22 0xe1c1cc83ed0122 0x1e74019876d027e 0x94c3ba80710166)) (q (w 0xb0c01b82570e62 0x1db429981528123 0xe641c380b30f3a 0x200c191830e82a7) (w 0x54c3ca83470792 0x1dd4038874d07da 0xdc12b873104a6 0x54e3b680910816))))) (q (q (q (q (w 0xb43ca8571122d 0x33bc41387911362 0x244301840902a6 0xcc073878d0eda) (w 0x94c3ba80b30f3a 0xf3c04f402d806e 0x4fc2048cef07ce 0x1c411e803314ba)) (q (w 0x95c39882530eea 0xce059879d0eda 0xcc1f68071175d 0x1dd4016830305ca) (w 0x8f412b82530e62 0x2cc3ce80a5006e 0x11344258674805b 0x13f42cc84f88067))) (q (q (w 0x2460618cbc806f 0x2c42052c35316a1 0x101c21840b38282 0x10a2073c611064a) (w 0x11342f5866f063e 0x100c22c834908a2 0x34c6d6413f81da 0x62e251866e82a7)) (q (w 0x19d20e9c49519dd 0x43c4ee429b81da 0x62c111866e821f 0x113c2378d3e8317) (w 0x1ca4019829b0846 0x100c3a6813f064e 0xc9c14d40338316 0xcc21685eb089e)))) (q (q (q (w 0x3722019c18b0806 0x211414e82a104d2 0x12cc5b584ad17b6 0x36c100859716d6) (w 0x1e6c3c98825117e 0x18343088473089e 0xcc217842b0bd6 0x62c20187970f22)) (q (w 0x2c41c940338932 0x100c211832708e2 0x16942278b6f0163 0x10b421585eb0bda) (w 0x62c201874d0066 0x10ac196829a8067 0x2da40c585eb089e 0xcc25184030066))) (q (q (w 0xcc09f81528067 0x62e24888f68067 0x2cc15fc1f9060d 0xc560a082ed135e) (w 0xca1aec0810139 0x18cc573403388b2 0x17b418f80b086c7 0x112c0a9842d0856)) (q (w 0x1d3422c8a1f027e 0xcc3ce861b0806 0x11cc019879d09b6 0xd960fc89ae8163) (w 0x19c45f282371135 0xb43cd43938c5a 0x74e24481d28793 0xf3e17685ab0fa9)))))) (q (q (q (q (q (w 0x140c522875718a1 0x946060825087a7 0x816159820518b1 0xace46585e11301) (w 0x2474060801f107d 0x10be1f6825e8853 0xc6a017c02f076d 0x83c147431b8042)) (q (w 0x83e309817d0a52 0xc2e29688970615 0x184c185817f0031 0x3c1978b588617) (w 0x62197c61302fe 0x1dea218c0cb01a2 0xc0221dc7790156 0xb343108b0d144a))) (q (q (w 0x122424a8b9e888b 0xcfc4878c288893 0x115e2f0889088a3 0x5fc145826f0031) (w 0x9da237c2870c26 0x2034150801d008e 0xc0a290c0e50376 0x30a414f40f181e2)) (q (w 0x24420e4577853a 0x165e20587288123 0xb3c18081fb0c85 0x170e08381388b33) (w 0x35622e3c55f1aa1 0x13040f745cd8ade 0x54e06a815283df 0x22ba087c271021d)))) (q (q (q (w 0x10240f446098c16 0x185e26b861683d3 0x36c20c5c4050315 0x17c40f3464b8c1a) (w 0x19be1f4885283cf 0x111a33ac5791025 0xfac2eb44478c3a 0x114602384508baf)) (q (w 0x2d5a350c5631969 0xbac57846d98c5a 0x1c262b088ac8ddf 0x1d5a385c9e71255) (w 0x156c1e947218ab6 0x1c8e2b5878687a7 0x2f52399c55f0fd1 0x10641d080fb156a))) (q (q (w 0x265a3a5c86307ee 0x1d2c3fd80030782 0x31f42e8400397aa 0x174603f8557018a) (w 0x9ac14580b90e95 0x16f414188f304c2 0xcd46a98bd70c32 0x3944b78b4306aa)) (q (w 0x17446ad8613054a 0x1c8c006855707ee 0x171c28385090156 0x2c922e8c07f163a) (w 0x16245d843a38746 0xc4c20a8cfb186a 0x35cc107474b859a 0x39405c80c3017a))))) (q (q (q (q (w 0x14a419082ad0b4e 0x155c3098177051a 0x1ccc283855f0fda 0x83e03f80ab0f5e) (w 0x83e1078b970559 0xa146c0ab0fda 0xe84289826701c6 0x28a413f827b10c6)) (q (w 0xb3406288e913fa 0x174414680ab00fe 0x321c1f8873e81c7 0x15c020813d1006) (w 0xe8423c80fb01f2 0xfdc43184190626 0xcd46b88533051a 0x3945ea87fb0782))) (q (q (w 0x1f72133c07f0ba2 0x196c33d43218aca 0x120423c83911832 0x200c189841708e6) (w 0x159439d807107e2 0x10407e813d0642 0x99c06180bd1882 0x1fec19a84a90782)) (q (w 0x35c429980e517aa 0x2ac1fb807f09be 0x12ea133c5d1051a 0x11e4371870706aa) (w 0xfdc26f84170902 0x1fec1e0807f0aae 0xbec322432197aa 0x1042f082a101fa)))) (q (q (q (w 0x10546208d27008e 0xc8415680c3017a 0x2f5429987fb0782 0x12ea156c5d1051a) (w 0x11c38382a105da 0x120423c8c1d0dc6 0x30c05e8ae30782 0x1fc2ab83f70172)) (q (w 0x184c3fd8bd50a12 0xe84001432182ee 0xc844318419167e 0x137c3fd82ad1ad2) (w 0x174414683f700fe 0x394133850901c6 0xa3c1898b8c8007 0xb0c13087e50a16))) (q (q (w 0x2f342af861302ee 0x99c00187971452 0x2ac03f85d101c6 0x15e4291400387ee) (w 0x123426184fa84cf 0xab629a883c851b 0x62190c2cf186d 0x4240828391801e)) (q (w 0x21840ff88a28a17 0x120c45f451385a2 0x120e35e86f9192e 0x148e31184630c89) (w 0x1fba29ac0ab0f69 0x174607f80fd01c2 0x1b8e24f82df0251 0x1be62b683290a59))))))) (q (q (q (q (q (q (w 0x20e2154c2a91531 0x1c1e30e85070ada 0x2e4a217c079085d 0xfbc66b474f819a) (w 0x2ac02287b68eaf 0x127c3378cc88eb7 0x22ac3ad87c50f6e 0x1f12337c75b0f8a)) (q (w 0x1d5a3aec0ab1156 0x127c3ae893507d2 0x1f1422d80ab0f8a 0x1f12337c66f0156) (w 0x2f1c26487578eb6 0x1d7617687f28eb7 0x19e43f5866f0e7a 0x116c3ab466f8eb6))) (q (q (w 0xe840aa466f8cde 0x484102813882ab 0x1de2056c0ad020a 0xf42102c787008a) (w 0x185c27e43d18986 0x1d6e66885be8c2f 0x1d6a1e7c18f079d 0x1d6e1298567150a)) (q (w 0xeb61b683ad15bd 0x2d223b2c0870061 0x63c40447678932 0x2e1c21147698ac6) (w 0x42424684708edf 0x1014244875e8ee7 0x76417389ae8913 0x83c39141d983c2)))) (q (q (q (w 0xdf2107c07f0fda 0x19c21bec6330212 0x1152391c63309aa 0x102430e84d306d6) (w 0xc9410647778a0e 0x836308850717ba 0x313a3d0c4291af9 0x11523d2c0e104a6)) (q (w 0x6c38e835310ca 0x61c25485a90f4a 0x277c6068a6519b2 0x7e417689eb137a) (w 0x36c3f4861d0fda 0xc5407087a10f36 0x27ac05987ed0f96 0x50443989f705da))) (q (q (w 0x4c462471d997e 0x18bc4d08343002e 0x11cc32985f50bfe 0x26fc33e885709de) (w 0x1ae436083991362 0x313c0cc801b0d66 0xaac6068a97030e 0x196c26f871d137a)) (q (w 0x1e840fc887f0586 0x21cc4fb831501c2 0x50405982ed13d6 0x11fc320462f8a66) (w 0xb1c54b8859192e 0x27dc31787a58c42 0x21cc0fc82ed10fe 0x1e92317c0b30282))))) (q (q (q (q (w 0x7e4176887f13ee 0xd3c6c4873c8f4b 0x1b041cc8cd704ae 0x66400d86b30e4a) (w 0x303454b8187189e 0x1c744de88ab0556 0x1e543c089df0f4a 0x7e443f8cbf0f8a)) (q (w 0xc5407087a101b6 0xbb44f5887313ee 0xaae31781410166 0x295a1ccc34506e9) (w 0x2b3407f462f8ab6 0x92456c46b381f2 0xe144df830c8493 0xc363a984af0956))) (q (q (w 0x4fc38ec1531801 0x1c9626d8a30827f 0xc0410484e71235 0x6d4112831b060e) (w 0x1c7c3688c210b36 0x1e5c24786e50d7a 0x29041df82530b16 0x269218dc5670792)) (q (w 0x188c10484e78d7a 0x26a448d864702c2 0x1b820b0c58b0ace 0xcfc21f8a851266) (w 0x11940e489f90076 0x159c3cb8c6702a6 0x1e3412983c90b16 0x8943dd851882a7)))) (q (q (q (w 0x258418085dd0c46 0x94c37483bf1556 0x159c2c58ca31482 0x33bc26582e28393) (w 0x11741eb8153111e 0x58463384610f22 0x1ba41df865b0636 0x1e3c6518a4104a6)) (q (w 0x162c3ca878d0e4a 0x54e3cb85670792 0x175c0b0c45b09ed 0x11cc23e8791098e) (w 0x21aa104c4110b1a 0xdbc2d480571516 0x159c34883130dd2 0x116c1a382530b16))) (q (q (w 0x10442c684c70bae 0xc062b383c90412 0x187c2d484db0cd9 0xc0433f891b0dd2) (w 0x54c208858d0412 0x1e5431c85670c32 0x1e420a9c2530792 0x34b423b878d13b6)) (q (w 0x11cc1eb8a4110b2 0x31a40a78ca31a0a 0x19ec3108cff158a 0x159c3cb81530f3a) (w 0x94c1e4858b0c72 0x8260a08a2682a7 0x2eea180c3f105c5 0xe6c36188590dae)))))) (q (q (q (q (q (w 0x162c24789be8637 0xb3c18d8ca28cdb 0x159c31781c9058e 0x1e5c2d785ad0b16) (w 0x159c0a98253150a 0x94c1e486e90792 0x10aa0e4c79302a7 0x364361431b865a)) (q (w 0xca40378376865b 0x1af60a08aa88d23 0x19da368c60b164d 0x19fa2a3c4550a8e) (w 0x11f41e446e98c5a 0x17cc32b472589d6 0x1e563d3872a8be7 0x19023b3c45d0ecd))) (q (q (w 0x13a623f84e9073e 0x178c14f8acf0a7d 0x1a2a29fc5e707ea 0x9418e47a185d6) (w 0x26fc5598b3f004b 0x29c438586c50daa 0x2f9c4d884eb09de 0x11f450181410f4b)) (q (w 0x54c3cb802d0f36 0x54e3ba878d0f22 0x3f2106c56d0419 0x39446c80f9035a) (w 0x1e3c20887970282 0x54c0e48775027e 0x1e3a0d6c7750f22 0x1e440d6803316fa)))) (q (q (q (w 0xb43cd8d5b02a6 0xcc454878e82a7 0x1e6c3ca85710f22 0xcc3c78791005a) (w 0x1444282403382a6 0x3a414a833f0bd2 0xab421f89530522 0x1fc1fb84b10d06)) (q (w 0xcc3c6847d0c42 0x6b6016879b0f22 0x1e6c0a786fd0f25 0xbb44228295805a) (w 0x1e3423e81ad0f1e 0x1e44016879b0066 0x110c1dd8d328067 0x1e440d6c4af01ca))) (q (q (w 0x1a3c0a0801c855b 0x177c1fe84e9070a 0x70c221843f008e 0x3941568797179e) (w 0x10d43b6879b0f22 0x174c51a85e88777 0x157c29c8537043a 0x1460f826b1812)) (q (w 0x1adc298869f07fe 0x148407e80f9003a 0x11fc27184e10dca 0x54c0d3879708fa) (w 0x1db43cd80e5055a 0x1e441dd84ab086a 0xab44278790855b 0x1a74298806287fb))))) (q (q (q (q (w 0x13944df80fd003a 0x12ac1568b2107fa 0x54c0d387970776 0x1c920a9c79101ca) (w 0x2c427542ad8282 0x1e440a082ad0f1a 0x19b2156c1530f1e 0x4fc5f387930d8a)) (q (w 0xb43cd8a03147a 0x1e5c3c680b1109e 0x1e440a081530f1e 0x162c63f870a805b) (w 0x2c5c559814117ce 0xef44d689310186 0x1e5c23e83f30412 0x50415681530066))) (q (q (w 0xb61e48791005a 0x18f2019c1870e0d 0x2c6016878f0006 0xfac05883e519dd) (w 0x126427b40b1805a 0x133c171413f8f1a 0xab626784f682a7 0x1e3c001878d0932)) (q (w 0x1e3422e80b1005a 0x1e74016878f0006 0xeee01685d70163 0x33ba1fec3f10059) (w 0xb941f583e506fa 0x186c01684c70fe6 0xff4398879d0162 0xe3c1b143bb8776)))) (q (q (q (w 0xb422d80b086c7 0xeec016879d110a 0x1dbc5e5872887fb 0x2c4263874d170a) (w 0xc4c271c02d0f3a 0xfd42058409082e 0x13c423983bb0162 0x138a272c02d07fa)) (q (w 0x33ba271c02d091a 0x127424684e30eca 0x13944c380eb0536 0x13c43ce83bb0162) (w 0x13c409f802d07fa 0xb41fe80b1098e 0x2c4671879d0776 0x1e3209fc3bb005a))) (q (q (w 0x333446980f9017a 0x29c402e80590d7e 0x4f407e81d90dde 0xeec058802d0f2e) (w 0x1661e4813f0e62 0x25fa09fc45b0edd 0x1d3422d8bb70ede 0x2c430d802d098e)) (q (w 0x16602c80db0f3a 0x116c2eb8b6d0529 0xb42648059005a 0x1dd410681c88163) (w 0xfac22e831f19ca 0x17dc1e48639005a 0x1e2a0e4c3c90c72 0x175c07786910b2e))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c30e8c6d08b6 0x141c0e4878d0006 0xb42ab8d5b0f56 0xf220e4c0590cb6) (w 0x164106c2ed0bf2 0x163422e8036852b 0x211414880b10952 0xbb433d82950392)) (q (w 0x196c01683c90c72 0xd6c5c0403780b2 0x11741a181d309ee 0x1634016803700b2) (w 0x16414884a90f1e 0x1641768037068e 0x152c20387288163 0x1e3422e85cd0912))) (q (q (w 0xd0c1a5878f0006 0xb46ad87ab068e 0x8341e480b1006e 0xf0429d402d80b2) (w 0x122c24d8aac806f 0x13042658aac80b3 0x72669583748163 0x4a0e9c0dd1601)) (q (w 0x14d20e5c1e90396 0x2df43f141e9808a 0x101415a80b6841b 0x20454081f30e22) (w 0x1d840998087010a 0x62c15b81f2852b 0x21c09880851502 0x4c603c80770ec2)))) (q (q (q (w 0x62e20f84dd1501 0x4e40c58cbf0fc5 0x1cc08d82950262 0xa6e03c811700ee) (w 0xad626184cd1501 0x1f0c15bc0ed160d 0x4e415a87cf0536 0x1e403b82950262)) (q (w 0x45e08b811b00e6 0x46e26c84d31501 0x4c60f48b7d0fc1 0xad43e7811b0f86) (w 0xcc418087ce852b 0x33cc3f182950586 0x1dc3b0811705ca 0x2541ea411780f2))) (q (q (w 0x8c411b8055012b 0x3b4009813b069e 0x247c09187110212 0x46c042811700e6) (w 0xadc09a429b80f2 0x1e408d829b0232 0x83214dc08500e6 0x1f8454087cf011a)) (q (w 0x129424884990232 0x8361f48800811b 0x170411d809707a9 0x1f3c65f80978fc6) (w 0x1240298051041a 0x247c38880130256 0x1cc08b8085011a 0x252095c10900f2))))) (q (q (q (q (w 0xf1c04f4095809a 0x8dc115809500aa 0x4c095813b0462 0x247c09187110212) (w 0x45c0398079011a 0x23614d87c3010a 0x1f3a095c4911251 0x62c15a87e30262)) (q (w 0x1e414d87c3011a 0x33cc26e8138811b 0x1f0c0878aa08263 0x43e083813516fa) (w 0x43c08d8b7d0f85 0x1f843e781310fc6 0x41c09184a50932 0x1dc3b0808d03e6))) (q (q (w 0x4ac540808700e6 0x1f8a046c079022e 0x4cc0c580db174e 0xb408a80790272) (w 0x334388808101aa 0x4d2083c073011a 0x45403c8295191e 0x1c4404080d5005a)) (q (w 0xb94039808d019a 0x1d840838cf30fc6 0x25bc3e1408d80ee 0x1ed425480790236) (w 0x47c4b44107811a 0x1c4431b810b04e2 0x2140408a8103e6 0x1e403b8761010e)))) (q (q (q (w 0x25a087c10700e6 0x1f0c10687cf0dda 0x3b4024805300a2 0x7cc06d8a810e22) (w 0x170c09d8109020a 0x1dc3b0810f0272 0x2343da807300f2 0x35bc3e14053820e)) (q (w 0xfa402a87cf01da 0x8ac04a809f078e 0x1f8c0f982f90462 0xf5204ac76119e6) (w 0x1f3c31083e9133e 0x1f0c0558d6f0fc2 0x7ac02782bb01da 0x33cc3f182e5012a))) (q (q (w 0xc3e7404f8ec2 0x1ed43f180959ade 0x1dc0298cf3011a 0x4d407687c30ec2) (w 0x1e40278a810212 0x14c083808d0f6a 0x2543e1404f80ee 0x1c44082813501d6)) (q (w 0x1cc04687b5009e 0x14c67987e3020e 0x11c2027c76100ee 0xaf415c80b7023a) (w 0x2a040f98711081a 0x21c0428081025a 0x41c029804f025e 0x1d8403b807900e6)))))) (q (q (q (q (q (w 0x2a041f4825e809f 0x1c42029c48d093a 0x274056809b00da 0x2a04043804f07d2) (w 0x1d8424e82b5091a 0x1472029c04f00a6 0x83c3de408d84d6 0x33400c40958f96)) (q (w 0x34c414409781a6 0x2b65c28018813b 0x277205bc4c30ee5 0x3340828a1f0bf6) (w 0x2b6c1c6410781d6 0x6404e8b490bd6 0x1164201884b020e 0x64c6078226820f))) (q (q (w 0x43e179821f0b6e 0x217208ac4291381 0x18cc268810b8216 0x46e0af83b2822f) (w 0xaba08ec49909f1 0x1d44215411f88e6 0x2c92096c4730c7e 0x874697412f8076)) (q (w 0x4c6131881d053e 0x88a099c4991491 0x282c49d4135892a 0x7ae0368cf88317) (w 0x1efa106c5c700fd 0x1d6210fc7cd0006 0x2112111c7550006 0x117409a42278b52)))) (q (q (q (w 0x1f1400187b6826b 0x8c60ff827e8457 0x1f0211bc42308a9 0x7a43e142719496) (w 0xa56162865883d3 0x25e214dc5e11619 0x2e409642af957a 0x4b60af89a90e5a)) (q (w 0x57e5a4874f0031 0x1b12052c0ed0149 0xa6c13d42b5859e 0x47e08f89388537) (w 0xc3215bc8f30515 0x136422a42b98d66 0x26743de42bb869a 0xec401642bd8f6a))) (q (q (w 0xade05c82b685f3 0xd3624e848d001d 0xd3e24984a717a1 0x21621d8c0d1138d) (w 0x1d1c10743b3952a 0x12ac09343bb8156 0x3c1c6831a824f 0x85617382148637)) (q (w 0xdd21e3c2c30f31 0xe9e1b9854f074e 0x330c07480230d19 0x307c13c827b037a) (w 0x3a613188b3053e 0x230406d818715a1 0x23415043c9974e 0x2bc423408d853a))))) (q (q (q (q (w 0x125c0078013002e 0x10140db40af8936 0xd0e1a18d98836f 0x4e2025c04b1309) (w 0x7921fec08505ee 0x4141fe868911e6 0x1dc34441e58196 0x2b72206c3fd0242)) (q (w 0x253c19c44719b2e 0x2fca19cc3eb07ca 0x1441d3400f801e 0x4c1c840498092) (w 0x1274688848d00a3 0x14600b80508723 0x3a1d3c6271061 0x16c464b400f8026))) (q (q (w 0x124c25380508027 0x125e1f580508927 0x190a24dc2cd0b71 0x1afa18bc2d1062e) (w 0x26042dc84c18de2 0x185c0a644cb84c6 0xe7414b414d898e 0x1d3a268c5d50bb6)) (q (w 0x101c19c44e38932 0x12243af83770673 0x253c1cc44e5864a 0xfdc5d9439980a2) (w 0xc460c7831089d3 0xd8a278c2e70f41 0x12245cf43638c36 0x141658e83eb07ca)))) (q (q (q (w 0x64e0c981970659 0x1c3a196c0030ef1 0x1a1c425844d01d6 0x212c387451188b2) (w 0x1d7c19c84f68a3b 0xf0a19cc48908ba 0x3942d5894701ae 0x12dc179848281af)) (q (w 0x20f44228cd90d32 0x6021e1c621187a 0x168424a870f06ce 0xddc29388a10056) (w 0x18441928bdd0a0e 0x155c58e85c70a0a 0x143c47e402b88ba 0x60606285e50bc6))) (q (q (w 0xd9e4558d8d173d 0x12563bc807f0ef5 0x2fa225bc0c51359 0xf844aa450f81a6) (w 0x141c5bd4535937e 0x16242c5877f0c22 0x35606a802c8a97 0xc3bd458d859a)) (q (w 0x27242ff8d168b2f 0x170626c8b9e8b43 0x9bc016446d88da 0x238c6c2827a84df) (w 0x170e18183090432 0x4ec55c80810a15 0x176209bcb33026e 0xc1a2e6c5b3138a))))))) (q (q (q (q (q (q (w 0x1143dc45d79b0e 0x197406b45f78fda 0x3944b98c3f1082 0x1edc2af80ab0f6e) (w 0x17c3ad45f98156 0x11c61187b50ef2 0x15b42b884b504d2 0x6e414e82a113d2)) (q (w 0xbb418a8355102a 0x17e40dcc0e50f72 0x3fa18ac0450156 0x7dc67e45f9803e) (w 0xb2c1cb8309161a 0x1efc18a87b0872f 0x13ec33c845b0c2f 0x18f61f78a888c6f))) (q (q (w 0xeda279c4f300c2 0x127c31b43b78b46 0x132430b44f389e6 0x1b8a279c4f3099e) (w 0x97c64e802d0862 0x127c349805100f2 0x133c3df84c90f62 0x338427984c30c7a)) (q (w 0xb2261c49f09e6 0x5bc01642db85b6 0xa26144802c82df 0xb20bdc17b0059) (w 0xa3c016428b8516 0xa1e143802c851f 0xb2068c0d10059 0x33c01640cb8196)))) (q (q (q (w 0x13ce307802c819f 0xb2307c6150059 0x5d401646138c26 0x9b6136802c82eb) (w 0xb216ac2d50059 0x5f4016417782ee 0x5fe0bf802c82fb 0xb2151c2750545)) (q (w 0x219c01642df85be 0x185e13a88ea8c2b 0xb231bc8f30059 0x25ec01642dd85ba) (w 0x190e4ef802c8c7b 0xb232cca6b0059 0x297c016465d93ca 0x1a4651b802c8d07))) (q (q (w 0xb2349c88b0059 0x2cbc01646b793c6 0x1bb64c1802c8dc7 0xb2343c6870059) (w 0x2cdc01646fd980a 0x1c9656a802c8e23 0xb21dac2750769 0x84401646898d12)) (q (w 0x1ca6428802c8423 0xb2292c5250059 0x216c016472d97fa 0x1d1e6a6802c8e63) (w 0xb237fc2750dfd 0x9d413343ab8756 0x1d3613a8b9684cf 0xb2185c30b0059))))) (q (q (q (q (w 0x9d4017432f865e 0x10c6218802c805f 0x9ca237c46f0059 0xec4016427384ea) (w 0xade15b802c84eb 0xb20f2c1e50059 0x144401643b1881a 0xc644418bd8805b)) (q (w 0x106c2f388fc881b 0x1be2288c021003e 0xf1441846f98a0e 0x1d3e31086630522) (w 0x9fa3a8c9c101f5 0x1423adc0c71a46 0x32123afc4910946 0x1d86131829f0942))) (q (q (w 0x1d823b2c0c11b3d 0x5740ac88b305e2 0xa9c4e28ba08ec3 0x218463485d513f2) (w 0x188434c883d108a 0x19dc37486728edb 0x116c0a646e98c32 0xf9424b476f8cf2)) (q (w 0x34b451f885887cb 0x1a2224bc58b162e 0x2ada3b9c6371292 0xb54147477588b6) (w 0x190c05642d584da 0xca430280de8f1b 0x2e1c376817f02f6 0x37e22d86130f1a)))) (q (q (q (w 0x13f41f2894d06c5 0x180c5a94363898e 0xddc02687250616 0x14b2026c3ab06da) (w 0xb1c15a430b8c7a 0x21ac4b88676856b 0x11345a685bb0ae2 0x187422586030bfe)) (q (w 0xff431b43ab868e 0x237c65c43b18762 0x16921fec58b0b26 0x2d2404e838d0682) (w 0x2722392c40308b2 0xe223c7c40308b2 0x33321c4cb49019a 0x16ac58143eb87d6))) (q (q (w 0x116c5a480ac8f23 0x12fc00b40ad819a 0x10ac19380191b6e 0x17ac0e5878b0bda) (w 0xfac20180ad085a 0x53c3ed401788b6 0x5a056c7e90fd6 0x9b408940178932)) (q (w 0x35e2af80d6819b 0x1eda089c72b0785 0x35e31080d70372 0xc467c41b98f62) (w 0x21c1f4817500d6 0x20bc1c8871b04ea 0x190c3f987350022 0x1ee415584450f66)))))) (q (q (q (q (q (w 0x1edc0d382ed0372 0x72e1138cd48063 0x22fc3d984730021 0x1fcc2c582f90e6a) (w 0x18e40188779057a 0x1ed417681b9086a 0xbb40dc87b70396 0x14cc4b988448063)) (q (w 0x83a018c2ed0062 0x44466a41cb8156 0x89e20480b6841f 0x216215ec6cd0e2d) (w 0x31d43e5432794f6 0x1bd21e1c2c3059a 0x1d2c5f043eb89e2 0x111623e88db059a))) (q (q (w 0x22ca25fc31319f1 0x34da110c221044a 0x2fac32386250b16 0x101400744f18c8a) (w 0x266c295400f880e 0x1acc6c08584880b 0xcdc49f843c880f 0x210219bc4af0b5a)) (q (w 0xf9c028443d8962 0x8160e582048b0b 0xc4c4b183250efd 0x163432e842b02ae) (w 0x4f444988c70586 0xc943754625840a 0x1140158b1d0a0a 0xae2ab80170ef6)))) (q (q (q (w 0x1dfc21689750c1d 0x10ac5c8800f0626 0xab2216c449026a 0x1e02156c1330892) (w 0x13d42a584a912ee 0xab43c4867b10c2 0x10b42c68449008a 0x1dec10281330056)) (q (w 0x1f2431242ad802e 0x112415683f10e5e 0x5c3bd802b0266 0x6b43be402b88ba) (w 0x10434741338056 0x394221801d01fa 0x13ac6258477070a 0x50410287830386))) (q (q (w 0x106099802b0efa 0x6fa0d6c17d051d 0x24441cb80bb1602 0xab637781d904c6) (w 0x216434d858300c5 0x1b3a1c2c1411986 0xe141908a3d08fe 0x14c40ec86ef0a42)) (q (w 0x10443c1801d01fa 0x12ac0998141040a 0x394015877d0082 0x4ce15a824c8083) (w 0x2d4c05183d30efd 0x36c287870f003a 0x1c9450f8b6f0f02 0x116420187831462))))) (q (q (q (q (w 0x1d4a0ecc0410ef6 0xb9c36281d90952 0x2f241848219072e 0x1e2430d82cd0282) (w 0x1dec015877d0f06 0x29fc19341d98082 0xc2423f847703f6 0x209458681411a06)) (q (w 0x764102c621059a 0xae3c1802b0efa 0x17020ecc2210cc5 0x128c576421989a6) (w 0xf54043872e849b 0x1dec25186b6864f 0x108c01643858082 0x1dec3a483850432))) (q (q (w 0x1ada016c02b0082 0x1043bd802d0922 0x12943c3402b8056 0x212c5f4402d8056) (w 0xb44f680350432 0x1e1c30684591402 0x1043bd84030056 0xb61f284f48057)) (q (w 0x16ac32d80930ccd 0x9e40ff85d4806b 0x11ba020c2cb049e 0x2e416f803b054a) (w 0x3e400e87f900c6 0xac3bc80db01fa 0x10e439842198282 0x9e63c182a517ce)))) (q (q (q (w 0x8b6039806d0459 0x106a13cc2790e1d 0x135c010823707ea 0x306c07f8b9f00c6) (w 0x1d2401d83490fde 0x1a7430d802b0ef2 0xb7c06285c2870b 0x167c11643d38586)) (q (w 0xe141e9894104f2 0x182c6c6869d0432 0xf5c1ec8787137e 0x13b4554872f08ea) (w 0x50446789b109d6 0x1de43c1820d0ef6 0xd43c485330056 0x131c1c9420d89be))) (q (q (w 0x10ec30586790c36 0x58210cc02b0e92 0x224c39783f1098e 0x5861f88160845b) (w 0x8b416682a501bd 0x1e2410c8787098e 0x165c106877d006a 0xac3bc820d0efa)) (q (w 0x836319822681bf 0x4a2113c2ef18c9 0x1de2116c07301a2 0x228a13cc02b0d7a) (w 0x9e43be438583ee 0x1de43bd81cb0006 0x43444043d58056 0x167c5cf81f30812)))))))) (q (q (q (q (q (q (w 0x19f44a08b4d0cd2 0x208428386090c16 0x33541198749116a 0x1e042b683d50e0e) (w 0x12c0d1410d81be 0x141c4a6845b07ca 0x68e1a3861d0ada 0x1df413c810d0f0d)) (q (w 0x37c3c083d50346 0xd1c2b6877681bf 0x1d2433e8820821b 0x141c3048b9f122e) (w 0x1c1c66a82330ada 0x31ea086c10d0346 0x115430383f5056e 0x185c309836b054a))) (q (q (w 0x1df4086878708fa 0x1c1c1a381a30466 0x12a43a4856d19aa 0x1de430e850701be) (w 0xb94374410d8056 0x32520d1c4df1772 0x30b4229427987f6 0xc0a15bc5ab0b9a)) (q (w 0xd6c3a342bf857e 0x3ac225870f100a 0x102405b808f0bea 0x2e1c6718b9f0a16) (w 0xf0429d8501170a 0x338401587790772 0x16ac06f84a908b6 0x18fc418810d0f02)))) (q (q (q (w 0x118c3be85ab0eda 0x37c3c1847d0902 0x1e040158779086a 0x64c20c408f821a) (w 0xf042a0853b0bc6 0x338c1f284610972 0x1c0c0158779086a 0x2af43be87830d76)) (q (w 0x2e2415382f30d86 0x8043c185ab0d32 0x23c45f86210c8a 0x23e086878101be) (w 0x51436d8af908a5 0x64e54f86bb0cc6 0x85e4e2821708a5 0x64a1adcce30ef9))) (q (q (w 0x196c21a87830126 0x336433a436b8b56 0xdac1bc83bd0ba6 0x30ac3f3436b8b56) (w 0x9420c4379877a 0x109c36a85e3082e 0x962d584e1157e 0x7ec41a83d706b6)) (q (w 0xde421a87830b2a 0x7ee01587790b56 0x338c3be83db0049 0xde40fd85d307ae) (w 0xac3bc84350f06 0xbcc33140258b56 0x2ca41cf89e108d6 0xdac15b8217077a))))) (q (q (q (q (w 0x37c28485ab004a 0x171c047810d0f02 0x262c1834025821a 0x1f243be8143106a) (w 0xf5c50383e50e5e 0x1674017832e811f 0xbc5d1867e805f 0x180c1a0842315ce)) (q (w 0x17c43a4808f0652 0x1e2430d85ff0812 0x12a40868781004a 0x3684397402f81be) (w 0xdbc06d805700da 0xca4047802f089a 0x1e2430d80df0952 0x1e0401284090bfe))) (q (q (w 0x212c187402f821a 0x12a43a4840b005e 0xd7c185402f81be 0x184c0bf86e30072) (w 0x1f421140398652 0x2dbc3a488f90072 0x37c254802f0896 0xe601287890c36)) (q (w 0xac3bc878716e6 0x2dbc075870f054a 0x1e2401788230c36 0x1f601280df0952) (w 0x1df40a087f90071 0x36c152807d0432 0x3ac387802b0ef2 0x12a40178b6f1046)))) (q (q (q (w 0x943c4861b01be 0xe61dc8366805f 0x171c601872f1262 0x11d423d87870c5a) (w 0x10d43c184ef0412 0x43401587790f12 0x116c3be80250282 0x7aa03ec0df005e)) (q (w 0x12dc397817f0dc6 0xef427089b107c2 0x1e0c004832900fa 0x1df40a0802b0ef2) (w 0x2606f802f08b6 0x2f4061812f0e1d 0x24c44d686431566 0xac3bc8783096e))) (q (q (w 0x13841ed807d886a 0x1df401281410a12 0x2d406f802f08b6 0x50421a80df0f06) (w 0x1de4012845b0efa 0x26004802f0056 0xe42e387c90fcd 0x1de41de82090f0e)) (q (w 0x116c3be810d0056 0x1e1a012c0df005e 0x24309860b0c92 0xbc22d877d004a) (w 0x1252004c02b0ef2 0x2f52012c02b0abe 0x16240728c830506 0x1e0428386190a4e)))))) (q (q (q (w 0x11141898613004a 0x1df4492847d09d2 0x37c24a80030aae 0x1de4004877b0396) (w 0xac19640098056 0x22cc021881c804b 0xe60458054805f 0x105c20c839b19cd)) (q (w 0x10741cd89ac80ab 0x2441ee872e8117 0xa7411e8043103e 0x190c04988731122) (w 0x179c04580c50826 0x1dec1eb84b300aa 0x270c27789f309d6 0x2423985090f06))) (q (q (w 0xac3bc81410cb6 0x14bc16f8b408087 0x5fc0bd82870c7a 0x15600486130652) (w 0xec1bd87ef1561 0x190c02a870f00fa 0x2423984eb0a12 0xac3bc80b90ef6)) (w 0x36bc27583bd0116 0x11cc3c182a50282 0xac3bc80430012 0x10e0048473109e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15100207189),(2,1324114371378741267),(3,220453289377796),(4,125908846706728),(5,1040455223477985427),(6,163),(7,117112150016204),(8,123709823836305),(9,38388006958742391746936878),(11,15101255893),(12,9798992004),(14,2147663877),(18,123706333126696),(20,2150150837689940076354300782198788),(21,14295564328),(22,9445746397716005208280),(23,4161183751),(24,116556756394068),(25,127008962699303),(26,756674563299590184),(27,4058752127208774164559),(28,7637843850511506276487),(32,495453137172578349),(33,1031416680154562600),(34,16980287575),(36,70126220915314025257164935),(37,74357498236005668710121607),(38,574473397201542205998965735476),(39,125354057506916),(40,14631420108),(41,1026944424930844772),(44,9335065932723589333078),(48,1153060607929049172),(61,7231902889799566033029),(63,6980034645),(69,32039928803547739469381652),(70,3910988990995329368068),(74,138552828133500),(75,14295408774),(76,792729751416569992),(78,1098997070630109317),(82,1040450275608510599),(83,2515281265576933626858387838238766),(85,16979255381),(86,9372081023009688436828),(87,1139534415615705294),(88,9408852910117939150934),(89,8523620412),(91,137454054760658),(100,139649050722388),(101,10000425012),(102,9224358429639392583732),(103,117107988783156),(104,10000310324),(106,14295408692),(107,954832948380229716),(108,222656809050118),(113,5839167541),(115,125908847075475),(116,3911164655021572136998),(119,76775866388575340004491462),(120,34088887181333),(129,113811265822856),(131,14899929301),(133,619037123143232548330211131524),(135,572014334193319983),(136,1144045712361316558),(137,38388006954237143791886420),(138,218256615145495),(139,77077138554231571340345476),(141,4612163455516783484950),(142,1153045214564909269),(143,534854476883333206077973372969),(147,53332421566486),(149,120410818969748),(150,4381527874628413211676686955225129),(152,262474420308416722501153996804),(153,123617277219021112790482961),(154,123709353992340),(155,8302034751046582190225),(159,8302034752147771941026),(162,572014334193483838),(163,123706870472837),(164,9445881521099732934719),(165,16913375373),(166,77380661434351023715713239),(167,69827377799260),(168,8523849788),(169,140202833780944),(170,68727664648261),(175,1098999269854716038),(176,1013431976714756241),(178,3984965149814423920645),(179,3837377684773577949189),(180,10773132750418941878276),(181,10773348923201055662084),(182,10773348927599370608649),(183,95119098552372),(184,69825901346857),(186,92919806599220),(187,125905424130100),(189,101166680678452),(190,125905692565556),(192,55531981676597),(193,1026915284316102788),(194,69825095983126),(197,32040260898990309553471508),(200,572017632795746391),(201,21103725760616665366321801553984733228),(202,97318457409577),(204,10847144907794660253702),(209,9408911461311677472785),(210,144297005627761395100104789517003166908453),(212,34088887427113),(214,73752924452052736723288116),(215,2109625644956748708408587375001619),(217,722988418703555085364703068164),(219,1098998720098902164),(220,963886877013680212),(221,5839044670),(222,55528894382125),(223,262474118076930293647676858374),(224,2515281265576933626857288125284398),(225,6308945939),(226,1148555359436914863),(227,468429893160902701),(228,70125667422898376785379432),(229,8322211925),(233,262474420308403212803259949060),(236,572024227046531119),(241,1148557008503054549),(242,9408839365779455615028),(243,9408979012007419863202),(244,139103523487844),(246,69825901084731),(247,1148557008301678808),(248,1135033014608027745),(249,102266259734690),(257,76171329691790631067328708),(258,572025879267123253),(259,309517049934625063849637019680),(260,68725986992208),(261,68726255165485),(262,140202833830103),(263,1144041314314805454),(264,9408979013656686788660),(266,8389091360),(267,4685968447862754123823),(271,1144038014773264510),(272,7449518127),(273,123709421158563),(275,8523595823),(277,1035951623716372582),(278,990895281846394932),(280,490925348289355796),(282,8154397711225463095432),(283,609133602755144512689226924182),(284,16040902799),(287,1819512527600820256),(288,572025879132758064),(289,53330475081745),(291,1139535514053419196),(292,68722496970784),(293,68723436593188),(294,959379433189441681),(296,216057591799814),(298,57177356419089),(302,1342316552),(303,114358941220999),(306,32989308690452),(307,68727664894005),(310,12550823988),(311,12013690932),(312,139103255052384),(313,619044377583625476291825983541),(314,954845043612090420),(315,3210111805280430899204),(316,67076786659347),(320,8523825255),(322,468430992873742368),(323,846777896022474804),(324,9002857885867223318580),(325,9002857885867223187508),(326,140752589643984),(327,9002857882567748780084),(328,69827377741886),(330,5704736821),(331,4095641104608263618604),(333,563009331076177940),(337,1515573),(340,4094124054),(341,572015433638223912),(342,2535563659764530297158702467170308),(343,38387305919409498479829024),(345,68723033874473),(346,1842040974185308206),(348,37782843009597783496982548),(349,9076838533990616522902),(350,2990397),(351,4161118240),(352,8523161632),(362,1098981124422664244),(363,1026879545892315177),(364,307041169856085833996399394848),(365,12684992564),(366,9445872477611964604468),(367,16980090932),(369,123709958037712),(372,68723637919785),(378,14905541226987331616800),(380,1026874047126208553),(384,123709958037649),(386,9372080965826292457557),(390,15053106172381041975328),(391,950348591616016516),(392,6912548900),(394,16979583063),(395,563017027187785773),(397,8043753310768690528389),(400,8388976657),(403,589326561757607511420144254992),(405,1144032512986611838),(408,6510067772),(409,1026937276964839556),(411,468430992605634639),(412,8449622217735689380002),(413,6912925703),(417,140203236384913),(422,123709890871429),(423,1139532215988371540),(424,8389042212),(426,127558852010071),(430,936845489248239751),(432,8117540287063730061449),(433,1153061707440652503),(434,3910989000341715157014),(436,623991905946860888497117528197),(446,9408947489558941622462),(449,9076843046387409731671),(450,32988906004525),(452,66498890031623878579757190),(453,68726724976693),(454,121510330744965),(456,15101305038),(457,633902378470275654318923940002),(458,4161241129),(459,68723033874464),(460,70125999554385141145075847),(465,4021840605965778468868),(467,314473948358581881094726598732),(469,9408879931166081867983),(470,70126110248360382821957830),(472,77077212084469148891095092),(473,2535563670948754556267826742935596),(474,1008859098793811989),(475,76472675594879163092541580),(477,53332153114644),(481,77379960331966627763953717),(483,222114033254432),(484,70126220933327874010636341),(486,13429788191944442740780),(487,69825968529449),(488,1153045214363582677),(489,626454785534494324654829305888),(498,15101280465),(501,32040223852353383504846852),(505,563003285440143392),(510,309517956960900548364993863684),(512,990388907281769675807300927506),(514,70126147029229946415054908),(515,1842020079907446816),(518,454910295165534213),(519,53332153114677),(527,17114554581),(528,8560329696077518348423),(529,981902929958592674),(530,2576175538225186111841110199746604),(532,3557031941),(533,990910679573102740),(535,13758505095),(536,10000318516),(537,9261364524272049627284),(539,77379554490082911488811068),(542,572017632325853206),(546,8560320643241886785589),(547,8523395679932774629508),(550,999917878962077846),(552,3763487110844574400551),(553,554003234286264358),(555,8523833382),(563,1837537925454864445),(566,8228243270603300470824),(567,8449455563653923258420),(568,8560302679978654875781),(577,21104029996758301810114578389641150510),(579,12819161110),(580,125909182669013),(583,68726725288027),(585,16980353230),(586,963886879764971560),(587,2535563675180585238743786069540908),(589,8389042196),(592,69822545518633),(603,32039928803546090067894304),(607,6051198668645304672325),(608,32038674280816295408902165),(609,1139534415011127380),(613,37782842842948655171092521),(616,267426484357400283168182239276),(625,1099002018633785491),(626,574473397533615128922316619912),(627,32039855012066195602448388),(628,563003285574426692),(632,20771337597356400662571190830609244164),(633,16980549684),(639,563017030140862524),(645,113263389139078),(648,382835106726879237),(649,69827377405997),(654,67103352950418050382856232),(655,311992930013231858695757504588),(656,47834393460768),(657,68725852823612),(658,139102516609076),(661,1062977070777794724),(664,5838544903),(666,262472608100405019864473845764),(671,74357129228999522687541286),(673,9261373532570748764310),(674,1787975784867209222),(675,42374213577181429352227435052864430230),(676,1842030525804879918),(679,1071984270166769830),(681,794671),(686,486445391383175204),(699,10847144909993683369990),(704,2150175607069896729350563697115180),(705,563003284902903825),(706,119860794851473),(707,57181517570055),(716,68727664525357),(717,13503584176538181550126),(720,9408947481861890367663),(722,1103503968993730758),(723,138554371571884),(732,4026966036),(735,32038674240281149647765508),(738,98531513050719486512644174),(740,139654017433774),(744,224855832395784),(747,4685941421315644063776),(761,9335178530961013309619),(763,68176902283348),(764,20343112761349),(772,1139538264443338957),(775,16443416628),(777,16443547700),(778,1153060609606778932),(779,6198669009303070220328),(789,15053110685878018850874),(791,59380540940356),(794,1148555905367113890),(795,103915527094324),(797,68726389776452),(801,14429610036),(805,9408979015306290307234),(807,468430992672440327),(810,1153060608667254972),(812,134698496589876),(814,846769099929452596),(818,9335043388883439091857),(822,15053106172381310492753),(823,139103657795686),(825,1153061708313116862),(826,37480722248663321169739820),(832,213856219611140),(833,77380587498732847335899188),(834,216055242866692),(835,118211795263540),(836,1148513574035144756),(837,1751958533056086060),(838,222652312633348),(839,224851335888900),(840,1139542110049198132),(841,1153060609606819892),(843,3252489),(844,563017031013433421),(846,3350793),(847,3099287203109908037636),(848,60480052314153),(849,88255274419400942389723140),(851,4949492321115697447272464794386473),(853,3252517),(855,3350821),(856,3186983),(858,3252519),(860,3350823),(863,1783483730447679532),(864,1769972933713313868),(865,1819512527466643500),(866,1842030525603495980),(867,8191286722713437462673),(868,3219773),(872,9335178527112722612397),(873,55528894341140),(874,3252549),(875,3318085),(876,9408979022451773505684),(878,3252551),(879,3318087),(882,1824016129241759820),(883,1783483732595425356),(884,9408911461311812714686),(885,1044953874766004359),(886,1031425481684066356),(887,3154378774),(888,119989798567733490413281301),(891,418881500093194260),(892,1099005318040682629),(894,140754468692020),(895,139103723774005),(896,3318111),(899,127008962699430),(900,69825900912662),(901,1783494178089844768),(904,140754468642868),(905,3285357),(906,1643868844672458756),(908,262472608100405039658971807788),(910,1031442526463115316),(912,463926293533294599),(913,1153061708849963198),(915,1008926177124515936),(916,1112492474402766900),(917,572025879535558743),(918,9335097462319832473652),(920,139100570148916),(921,138553901154409),(928,468418345805676589),(931,1044961022799028276),(934,1134975281522974741),(935,314474552821491685660534865982),(936,218254400356356),(939,139103657705574),(941,46733271146501),(942,1040401),(943,14832804046),(944,4685950405422537293861),(945,1153060607592603709),(946,29140413915141),(947,15101239429),(948,56629546786838),(949,9335115478367811158180),(950,4686036005156035575912),(951,1148557008637272279),(952,15906668685),(953,77077138351540447627845684),(954,8560329705424642769032),(962,50583239294995),(966,123709487611956),(967,140202162692303),(968,8523669526),(972,222108462841888),(975,262461424171356899302904479748),(977,5132068671379934140420398895186082),(978,309517050045350570886915637280),(980,4161011729),(983,138553766936681),(996,11275468849),(1011,57180980633648),(1015,224855832305670),(1017,507921),(1020,46732801212438),(1022,563009333223923780),(1023,69825297276990),(1026,5704745013),(1030,5838733332),(1031,69827176489022),(1035,936828446482432135),(1037,125358553505876),(1038,4161183766),(1039,7674638260566366494760),(1043,123709488226454),(1046,495453140528439366),(1048,32040076422541273759072332),(1049,140752589611215),(1050,60480052396080),(1051,7932847631706153353351),(1054,69827377872990),(1055,3557064724),(1057,9003002018649834406093),(1058,69827377872958),(1060,1148557008301646014),(1061,122060287959175),(1066,5132068673494926748087891515539488),(1068,32039854985043497118449708),(1070,968383332164452484),(1072,69827377856572),(1076,633901773675207329297907171490),(1078,1153060607593439420),(1079,1108004270019068039),(1080,118761551667347),(1081,8523218976),(1083,1148557009174143191),(1084,468430992873914404),(1085,47832111587335),(1091,69825901346878),(1092,1044961022799683748),(1095,118761551667348),(1096,8523235366),(1097,491537),(1098,9224322400842373619866),(1099,8560320698775009263749),(1100,1652879343401680972),(1102,32039670540121858879045636),(1103,56631627259945),(1104,76171329691790631067287748),(1105,4026966052),(1106,53881573187643),(1107,2751725575),(1109,16980336855),(1112,76473634987712128386293907),(1113,4161183782),(1114,139100905914530),(1115,1148541614467727558),(1118,55528894308390),(1119,69827377856604),(1120,8523259942),(1121,54431530385428),(1123,68723033899040),(1124,69825498636358),(1125,8389607469),(1127,6510329873),(1129,218254266122244),(1132,53332152754193),(1134,30226281806164425760096260),(1136,81919790981188),(1137,29140078297108),(1138,5704687652),(1140,68725651447861),(1142,495453140528119846),(1143,563009333223923732),(1146,563000536661000252),(1148,140202498285778),(1150,46732801359908),(1151,8707709976289488437393),(1152,1153061709319823535),(1153,9408965512754617868478),(1156,108308070047826),(1158,77078245480481431733387414),(1160,3557081110),(1162,5570347030),(1165,68727664844892),(1169,486445941138726917),(1171,68726255427661),(1174,441403896880578610),(1175,68727664451629),(1176,38085074455495893823635532),(1184,9335151509363517784252),(1186,936845491261546632),(1187,69827176489054),(1190,127008694296791),(1195,1153045214162231501),(1196,1153060607929024717),(1197,1153045214162247888),(1198,1153045214162190541),(1199,1153045214363582679),(1200,68727664844860),(1212,1819524075560017952),(1215,9408852906269715513494),(1216,562979093835259945),(1223,56631627399206),(1224,97318457376933),(1225,1071978770998018193),(1226,1139534415213011092),(1228,77380661402821424854696098),(1230,68726255165481),(1232,9261305965378909757502),(1235,123315045764145496264917068),(1237,53332488593440),(1238,32039928803546090067722260),(1240,53332018831392),(1241,382843355748802580),(1242,563000534983155732),(1243,9445881522749001416894),(1244,131398888128560),(1246,37480611392548597437677612),(1247,1837526928593731665),(1248,26642407428),(1253,495453140394188877),(1254,8389115949),(1255,1515561),(1256,8560329690578685386887),(1257,3837206520499141869576),(1259,4026867744),(1260,7181500464),(1264,37480722248671019093557292),(1267,8389484636),(1268,5838979091),(1269,507923),(1271,81919321194564),(1272,53332421550148),(1273,572010485097603104),(1274,999917878962077875),(1275,8523227183),(1277,130307430523052),(1278,68725584339004),(1281,8389361723),(1283,981899629007347752),(1284,468430992672604201),(1289,114361021636741),(1290,130299510718544),(1292,70126220825214540153864254),(1293,7181500496),(1294,10773132750418941878293),(1296,572025878931578965),(1297,68726255534148),(1299,563003285440167968),(1301,69827377799228),(1302,9408965508355497582782),(1303,4612154448320481894436),(1304,127008492937429),(1308,37782842978067640652111918),(1309,9003074085041038844068),(1310,68725651120160),(1312,563007134804615245),(1315,46731995906053),(1316,123709823844559),(1317,139103254085719),(1318,3837386691975785865248),(1321,1135029716073300092),(1322,12818202662),(1324,468429892825489444),(1328,8523702366),(1330,8523595835),(1332,31435797989182994966487072),(1335,114905475432480),(1338,5922721126019523290836145675747332),(1342,468396903785209861),(1345,77078319285472674971369662),(1347,127008023158934),(1352,972895727079120967),(1353,743153319124181060),(1354,68725181653069),(1358,58830852235332),(1362,55528894308372),(1364,563003286044188704),(1367,9408843900169905340502),(1373,633902378211985201893505482950),(1375,14610393321811267543116),(1376,12913288357382778961998),(1377,1004420928631717972),(1378,8389492795),(1379,563007134804607024),(1380,30225949706237499448532996),(1381,876585),(1384,70126220933327874010955926),(1385,4612154448320481894468),(1389,1108004270019068111),(1390,1044953874766020741),(1395,77380661420849021262217422),(1399,792713258406576263),(1401,6510051376),(1405,15053020599040051159118),(1406,6912622639),(1408,262474420308403212803259908100),(1409,8523726870),(1410,1148538315999994054),(1412,55531511914501),(1413,139102651064468),(1417,10134478958),(1418,140752589619407),(1419,68726725238869),(1420,68726859538473),(1421,563007134804508732),(1422,15302197353),(1423,59380608016401),(1424,6510313489),(1425,1044942874816946247),(1428,69826236964912),(1432,29139809861637),(1436,77078356151939224693342370),(1438,59380540940324),(1439,52232909922324),(1441,5839142982),(1442,6509740052),(1443,67076786634805),(1444,120960776315013),(1445,572024230133956655),(1446,1148545463832297679),(1447,1071984270166999255),(1453,8523825262),(1454,468400752277233669),(1455,70125593703468927250366550),(1456,1062977070777933988),(1458,6510329948),(1459,9445881521099733852350),(1464,130307430326444),(1465,8389304373),(1467,9076798001593970114695),(1471,139102651064525),(1472,1044962115666501694),(1473,77078245480481431263625366),(1474,15101255815),(1475,123709958062285),(1477,10847144907794660253705),(1480,1031448024491663508),(1482,9445872501804106219668),(1485,8523317296),(1486,1040491),(1487,981897982156013608),(1490,8523235350),(1491,8523259926),(1492,138554371571901),(1493,60480119504937),(1494,68723033915428),(1498,9076870068535266394247),(1500,6510067729),(1502,9335065929974743187652),(1504,468430992874070095),(1505,9335178535360133562461),(1508,68725986803765),(1510,7181320242),(1511,51682885287958),(1513,262474420013228281626552745988),(1516,454892702778163205),(1518,127008962683044),(1519,57179973722149),(1523,385056),(1525,563000534513369133),(1526,47834259144711),(1530,8523849831),(1532,9408979023553500029150),(1535,56628405936150),(1536,125908511531156),(1537,9335178535351274446865),(1540,5839044627),(1542,4094124070),(1544,5838635016),(1545,3099395315890183536646),(1546,55529364168745),(1547,4021845121114304888878),(1548,38085074460002242498510924),(1551,5838782483),(1555,9408884439712303276198),(1559,119989724974409230571421702),(1563,4026900497),(1565,257522057164271571864060805156),(1567,69826370846742),(1569,382851053470777349),(1570,314468810017979606455237853228),(1571,1013429776952729733),(1572,1022438075987951764),(1574,2150190451166549817764247190544388),(1575,30829305680793252013326340),(1577,1475820599486753849348),(1578,29140078370836),(1581,572017631654699070),(1582,46732801286149),(1584,495453140527947798),(1585,454892702778335252),(1587,32040076413534074370113612),(1588,572024230133956687),(1589,7305658333200229924999),(1592,262474420308416725801299705877),(1593,5838979125),(1596,4095636590559383044100),(1602,3910970977696532848644),(1603,32040297760945562395926534),(1605,56629010014249),(1606,56628070391816),(1607,10133946421),(1608,46732801130504),(1611,4612176960270029504558),(1614,8523538485),(1616,68723436593172),(1617,59380607877161),(1619,12027628455864977121286),(1621,9408979022453518639266),(1623,77380661294670157846200361),(1626,495453140528185385),(1627,16912310364),(1631,8523620439),(1632,38085074460002242498494535),(1633,222108462866476),(1634,6510067760),(1635,3837138962656239214599),(1639,68725584339012),(1642,130857387729111),(1644,8523726907),(1645,572025879468318782),(1647,32040076413534074370138190),(1648,1013431976714764433),(1649,123709823836368),(1653,47834259169287),(1657,140200551743650),(1658,1842020081048010756),(1659,139103590605013),(1660,7231862348606625349765),(1661,68726725247029),(1664,69827176153135),(1667,10773348945741916471300),(1668,722987208043732520057752944644),(1670,463924093772226582),(1671,57181517660207),(1673,59380607868976),(1674,382851049645481989),(1675,1148555360443424943),(1676,30829305680793252013350916),(1677,1139542110183596194),(1678,1148557008704381135),(1679,69826236973103),(1682,1112516666678870180),(1686,309517049787042102961060036652),(1688,495453140125351953),(1694,626473226745094283685457043540),(1698,131407143362710),(1701,75564874335436931207626914),(1707,125359358812256),(1711,122105418945713875579994118),(1712,6912925781),(1713,1071984270166843558),(1714,247613700556247612757293187076),(1715,5839167529),(1718,6778708053),(1719,69825498636373),(1720,15436906601),(1722,113809185407112),(1723,53332622827552),(1725,2751627281),(1726,32038784961280735921094660),(1727,113811064496264),(1728,47831507533831),(1734,139103590523025),(1736,1148557008570163388),(1737,4685972933314735030276),(1738,495453137709432877),(1741,37480611392548597437677605),(1747,56630687735849),(1748,459414994304696340),(1751,53332488675413),(1754,1153060608063275196),(1760,1824005679048892420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc1de80c50115 0x2423987830282 0x2d94021802b0ef2 0xa3a021c00908e6) (w 0x943be405591c2 0x12345cf40258086 0x10c3be8009093a 0x116c075851c80fb)) (q (w 0x10c3be80250ef6 0x209c26289f50dda 0x1274246807d0846 0x116c0048749054a) (w 0x10c3be80250ef6 0x127c30b8786804b 0x24239802b0ef2 0x2601280430efa))) (q (q (w 0xeb2012ca210f0d 0xe4421183ab0aea 0xac3a4849d091a 0x13dc263845b0012) (w 0x2b1a021c4c708b6 0x7bc3c087870ab2 0xfc41f287c9129a 0x1dfc22d804307ae)) (q (w 0xa9c60b40438012 0x176c2ec87e7044a 0x5042768cc50612 0x1f244558a0680fb) (w 0x11f423a878700fa 0x243bf8b1d09de 0x1de4021877d0282 0x2cf2047c3d70056)))) (q (q (q (w 0x1b840ab85c50b96 0x12dc05c87ef0cba 0x26c43c184ef135a 0xac3bc85030e42) (w 0x2460a080090efe 0xfd415f88a51379 0x263c11b82990f32 0x3e46af833d01b6)) (q (w 0x1b0437287ef0db6 0x1c84048847515f6 0x1d243c18503050a 0x26c421a80090efe) (w 0x18e40a0802b0ef2 0x2461dc838f070e 0x1e042dd81a3064d 0x2c74047861b0122))) (q (q (w 0xd04021877d0012 0xf4c23a84b68127 0x1e0c1dc809305be 0x50401587791362) (w 0xb7a049c0430efa 0x314a05ac2c3100a 0x1f2412b881f0146 0x11d429a807d047a)) (q (w 0x59c07f818b007a 0x1e0c06281810ff2 0xac3bc80090efe 0xf14360407d8282) (w 0x14d434a84ed0ba6 0xf4491847500c6 0x26c407c80ff0316 0x28c05c82108147))))) (q (q (q (q (w 0x13cc60186570b12 0x18b40498493016a 0x1de40a0877f0f06 0x2458e807d0056) (w 0x24e021877d011e 0x824554848f0a3d 0x37e0a089b10b16 0x2e420a8a930cb9)) (q (w 0x124c32b85890146 0x12a426b8c0309d6 0x18b405a809309e6 0x2c7403e80df0f0e) (w 0x10c3be8141011e 0x243bf87830cb6 0x10e21a802b0ef2 0x264423684230d8d))) (q (q (w 0x207c32e84a70926 0x281c32182df172a 0x28c39780b9018a 0x2c743bf8749163e) (w 0x22ac26f867d0012 0x1e0c01587790086 0x11b404882aa811f 0x194425384930bea)) (q (w 0x2c7416f84f30caa 0x1e2426f867d0012 0x29ba048c7830086 0x26c43c1807d055e) (w 0x24203ec02b0ef2 0x2c7403e808f0b12 0x9402187890012 0x243bf802b0ef2)))) (q (q (q (w 0x960a080430f12 0x11cc24f814f0f0d 0x338a03ec0090efe 0x1e044a6808f87ca) (w 0x24e264877c8123 0x1b942d88b1d0ed9 0x1dfc2c5878305ea 0x2458e40a38012)) (q (w 0x1f2409e80a2816b 0x12040498ce10e5e 0x1de40a788cb162e 0x943be845b0056) (w 0x1884004877f0b16 0x1f43c380430f12 0x943be80430f12 0xf5c09e85d680fb))) (q (q (w 0x338427b872f0f92 0xd404840938952 0x2d403e849f0126 0x1e24012877d08b6) (w 0x346c32a40258086 0x127c33c88771092 0x10e063840c806b 0x240128b1d0929)) (q (w 0x7bc01640098056 0x9622d84c70cf2 0x2392015c48b015d 0x130c39a402d8ec2) (w 0x1d5c173813080fb 0x1bfc0728c730176 0x24605586390bee 0x194a049c2c50b7d)))))) (q (q (q (q (q (w 0x762051c65113f6 0x11c29d40af85e6 0x1afc2ee84530a8a 0xb345018645136a) (w 0x3740708680816b 0x324401f857681bf 0x1aa435880df1222 0x2ac3e6403f9a0e)) (q (w 0xd1c45b410d8f7e 0xfe131803e825f 0x59e39a80ab0e6d 0x5fe4818aaf0ced) (w 0x220c0c5650f85 0x181414541a383aa 0x5dc00441d58bde 0x76627481ca82ef))) (q (q (w 0x7ae2f686010515 0x32120e8c1d10011 0xa3a0fdc2eb05ce 0x134c393421981a2) (w 0x384629428389b2 0xa2e07c80ff01ba 0xa96662839f074d 0xade23c84810e9d)) (q (w 0x4a2179c45d09c5 0xc39a41298862 0x50439c42f58e6e 0x41406581228617) (w 0xbec66d88be8197 0xf5c27d843708e6 0x48e252834e820b 0x9d2193c1cb0bed)))) (q (q (q (w 0x131c058427581aa 0xa0e26482828163 0x2f02185c13d0615 0x15fc133432d8ab2) (w 0x34e069831a84cf 0xd8a18dc45d12ad 0x3419c432f88b6 0xd0630d85a08673)) (q (w 0x7921a7c00d09c9 0x86c10b4015802a 0x4e2d9801283cb 0xff210bc2cd0535) (w 0x13541be421b8af2 0xd7e30c854686b7 0x1c821b1c0c30a21 0x4b408f43678a06))) (q (q (w 0x4b612d8008823f 0x220b7c16f0011 0x15cc004425b8ade 0xdbe2b8800886d7) (w 0x2212cc2590011 0x1ac004407180e2 0x196032800880d7 0x22034c0690011)) (q (w 0x66c004417582ea 0x6760ce80088337 0x220cfc19f0011 0x5e4004417382e6) (w 0x1be037800882f3 0x220e6c1cd0011 0x69c0c14009839e 0x44e03f81128307))))) (q (q (q (q (w 0x69e18383650605 0x73e30981770a59 0xd9624788bf1261 0xd9c14288d30e15) (w 0x6e43de4379817a 0x3ec00f827c8373 0x179c6b240fb8182 0x106c1d0831c86f7)) (q (w 0xe3e18580fe86fb 0x1d4096806b0141 0xbdc2de86e880eb 0xe8668b86888723) (w 0xe9e06c87850d19 0xd5e22a8357089d 0xda21d5c47d19f5 0x1ec2194c1790652))) (q (q (w 0x14dc48843698992 0xeb62f180e51686 0xf4e21a86ff0ead 0x47a1eac02302d5) (w 0x2b7400c411f8b16 0x141c08883cb0096 0xd1c30e8cd50ada 0x4461c68b488097)) (q (w 0x4445828491022d 0x15a408f41178f1e 0x56c2d68496871b 0x140c2c5855d0a7a) (w 0xb9c1758561031e 0x31460087b282b7 0x295451643cb8172 0x32d450485a90bca)))) (q (q (q (w 0x67c2a743dd831e 0x5e444b43fd8696 0x512206c25b0a0e 0x1f5a0a2c8871522) (w 0xe7460c44139496 0x11041e0843e873b 0x105e0328aee882b 0x142213c18f11d9)) (q (w 0x4721e8c3d1099a 0x4b4109411d88ba 0x14a2216c17300ee 0x5ce305859f02e6) (w 0xa3a21bc1f90e81 0x10c400c826102ea 0x190c06d80ed053a 0x19c430f84fe853b))) (q (q (w 0x333a21cc2e505f6 0x20b2061c0c3063a 0x1ac04d431d8782 0x176400c83d700e6) (w 0x24342d4823901da 0x186c17282fd0cee 0x99c3f6406b89b6 0xbf647181d28137)) (q (w 0x1fa221dc4651259 0x164414b44418cde 0x18b434940b5816a 0x112604a82978cf2) (w 0x27c03c808300a1 0x311c03a408386ba 0x19e40a64075891a 0xd760158392829b))))))) (q (q (q (q (q (q (w 0x34c21c9c5a91459 0x36c486445384ae 0x11b65f386be88cb 0x15e458f448b91c6) (w 0x3e414589c10916 0x5040628429052a 0xc1c3f28cc28917 0x68c351823d0ab6)) (q (w 0x37402b86a90d1a 0x3fc06f815701c2 0x10a447287f911c6 0x122c2ab8141018a) (w 0x5aa245c2a304c6 0x1aa457d83c5063a 0x37c3478b21119e 0x10a401e80dd0516))) (q (q (w 0x7f406280ff01f2 0x7320b5c80511ca 0x33cc459812d030e 0x3e20e6c00d05ca) (w 0x7342324115822a 0xc2c17d8071103a 0x18b426d86bf022a 0xa543eb82cb02ae)) (q (w 0x2bf45b9880511ca 0x122c3e987d1076a 0xc7630d82630546 0x2b22197c679065d) (w 0x26cc24081ff0a2a 0x23a410b875b04fe 0x323a0ffc0c5059a 0x4fc08a897f05f6)))) (q (q (q (w 0xb2c57e820d0d7e 0x2dcc40282950fd2 0xcbc04d8263018a 0xc7422d84c7001a) (w 0xb9c1278c4c8137 0x98c1988af30b72 0x85e0a0842917ce 0x2c0435f80bb0229)) (q (w 0x10a410b82cb058a 0x85e0a0826317ce 0x26c3d987b70f72 0x280c5f58130849f) (w 0x73409b847301b6 0x30405d815702c2 0xa8c13185b91146 0x224c3de873500e2))) (q (q (w 0x116c26387b9029a 0x4c604d87b7049e 0x4c4166832f0f79 0x5aa04dc24f0136) (w 0x1f043e287c70282 0x11143f4413180fe 0x35c42af87d10eae 0x1f5a098c1310aae)) (q (w 0x4c209bc27103fe 0x364404a41318136 0x201416182cd029b 0x2d1a0b0c0030f86) (w 0x2c041d3846707f6 0x193c6878d5f0a92 0xa543698263100a 0x5840218503018a))))) (q (q (q (q (w 0xc3e3822b0cb6 0x26c098822b0abe 0x5862cf842c8263 0x2ec1658c3718a5) (w 0x203421480fd0122 0x1ec43db80e50b0e 0x10a415640918282 0x1ef4072849b0b0e)) (q (w 0x1ee43d981410122 0x26c09887b10f6e 0x5ae1f284fa8123 0x19e424f84cf00c2) (w 0x10fc20a84ba80c3 0x1c0c18b85df0c46 0xb9c05d82511602 0x126c57e858701f6))) (q (q (w 0x1ef4072826318e6 0x1edc3dc865b00c2 0x137c04d81310f62 0xdac19440618122) (w 0x1edc2af80608123 0x345c02840618262 0x36340b088ab0d12 0x26e316861b05be)) (q (w 0x4e41f383ed0a15 0x243411c80ed013e 0xc24172823d145a 0x2dda098c61b0606) (w 0x181c21881398692 0x1b0a0e6c289050e 0x227406c8799114a 0x2cf418c858f0516)))) (q (q (q (w 0xd9c5f3850310f2 0x3fc00f828a849f 0x1154085823684a3 0x84239841b07ea) (w 0x3fc14589ad0036 0x42c2ce89408217 0x3e44d680db08e6 0x3b400c410b801a)) (q (w 0x181c3a38609046e 0x230c526427f8c0a 0x3fc145810b0042 0x5dc13f828f0172) (w 0xb7c279800d06d6 0x10c2085c8ab0c86 0x35d402886d9085e 0x13cc39d804f00e2))) (q (q (w 0x26c4085404f85be 0x136c455804f0282 0x13cc3168c030c36 0x6407683568217) (w 0x9bc13fc1cf0e8e 0xab61b586050c0e 0x1ab43cc81c71439 0xd9c127825101b2)) (q (w 0xc664d881c7949a 0x227422a801b10b9 0x229414e864f07ea 0x4c40e082e704d2) (w 0x3430d89b1149a 0x140c68784f30c5a 0x1c432182df09b6 0xc762d180508037)))))) (q (q (q (q (q (w 0x4b403b82131aea 0xa744868cf302de 0x1c400d806b80d6 0x13cc316800d0c36) (w 0x22ac32182df09b6 0x140c18583188037 0x18b4601810b0036 0xcc200dc06109e6)) (q (w 0x1fbc07c829905a6 0x65c36d86e10d92 0x15f429e85c50282 0xe040f081db0af6) (w 0x11d44f0410b80fe 0x2c8444985ad0402 0x33ca0cbc453163e 0x343388ae71afe))) (q (q (w 0x17f42ff827e83b7 0x1d0c03881e183b6 0x186c3f0836b032e 0x29c3f941978c86) (w 0xf1c14740a79126 0x2e406c85ed0c02 0x1c40ab825103b6 0x29340538743049e)) (q (w 0x294c0cb850306ce 0x19fc0a08be71362 0x18432d810b0036 0x80433a401b8c36) (w 0x16a441a85d507be 0x2f9c17282e7145a 0x4f444987f304ae 0x42c04d87388217)))) (q (q (q (w 0x1f5c316800d0f9e 0x343c053410b89b6 0x1e41db40a78a06 0x8dc6798359094e) (w 0x243422a844f06ae 0xb9c452829d07ea 0xb7c45581310382 0x13cc316800d0c36)) (q (w 0x1f5c03cc07109b6 0x65e39c85030fa6 0x5416f88ab00d5 0x29c39c8071032e) (w 0x136c08585031a1e 0x1f4c3eb862d09e6 0x3430d80610036 0x3fc68a828a8037))) (q (q (w 0x4646ba849280d7 0x1ac05c83b10422 0x26c02780790bc6 0x2f9c26d80711156) (w 0x13cc60181410e7a 0x1f443f287e90c5a 0x6e00680610036 0x280c31c8cb70f49)) (q (w 0x29e0a0806b88fa 0x42e28181a51445 0x5043558be70e15 0x2b4c01382cf02d2) (w 0x29c517858b0c8e 0x3b409d40a788fa 0xa3c33984310472 0x224c3f982c305ca))))) (q (q (q (q (w 0x190c0f0411989b6 0x1c426d836b0c36 0xab408c87390277 0x186c0bb861309b6) (w 0x46631c867f014e 0x1ce426d807103b5 0x42c4b0861f1126 0x1f3c2c58ac5167a)) (q (w 0x29c3e987d10232 0x18400d86390cfe 0xfd446e401b8c36 0x3b406e805d08aa) (w 0xf1450a894080bb 0x29e23984751262 0x5fc21885fb051d 0x96400482330336))) (q (q (w 0x36340b08cf30d12 0x18b43ac836b02ee 0x46603882df09e6 0x4643e18503038d) (w 0x18b42798c030e6e 0x1fc3e381411362 0xf642c583648233 0x11f41048aa900d6)) (q (w 0x5044d88119012a 0x1f043e387c500c2 0x4fa00dc01b00fe 0x1c46708375091a) (w 0x46622d800d07e2 0x1e34218806f0651 0x18fc2684197970a 0xecc2ed419b88f2)))) (q (q (q (w 0x1520d2cb171a26 0x14ac29483130c0a 0xdac0cb40558c26 0x7062c48054832f) (w 0xb0c163819b034a 0x2f9c44982570642 0xd0431b828e8337 0x1440ba85a513ea)) (q (w 0x8343c68431027e 0x342638b87170a 0x6c03081c788b6 0x27c12c868883b7) (w 0x1c412f808100ee 0x846194801883c3 0x1c400a81e10862 0x4f40cd421386d6))) (q (q (w 0xbd41f882128337 0x88c1b581770336 0x25403f87c7099e 0x10c467c80188337) (w 0xfc4038801503c2 0x55c085889305ea 0x18ec59e8ac50626 0x133c0cd87c30b16)) (q (w 0x1f1c1118297012a 0x6c0ed87c500fe 0x17200dc06100fe 0x2d1407f885d0076) (w 0x1cf405c80d10862 0x3416f809b051e 0x190c0a0861302ee 0x17626d861b055a)))))))) (q (q (q (q (q (q (q (w 0x11f409d8b210e79 0x159402e87330cfe 0x1842af87d11ae2 0x65c6b8405d8036) (w 0x1743b7801b00c2 0x65e2af875680bb 0x1f443e2847d1b5d 0xc4c202419b8abe)) (q (w 0x66c04a41db91ea 0x65e02e801b032e 0x1740cb855f0455 0x26c39a401b8036) (w 0x184c3aa862d1806 0x2c8431f889280bb 0x19fc09d8735163e 0x157c030805d0f7a))) (q (q (w 0x17600d87b30f6e 0x300c0a080790e69 0x18431c862d09e6 0x157c2818d0f0f72) (w 0x4c203cc01b0f6e 0x50456189610c3e 0x2b1439a80710216 0x1ef42c58b1f167a)) (q (w 0x196c02e87b500f2 0x1edc2af87b900c2 0x1840e3801b0f66 0x14e40e4800880bb) (w 0x307c6048187066a 0x7407e869f00ae 0x157c0728587101a 0x70a03cc17706d6)))) (q (q (q (w 0x7434f83ff035e 0x26e1b380e5101a 0x50419b80790f6a 0x1ec403087b308be) (w 0x6c3db855f00ba 0x162451d828e80f3 0x8f418485d50586 0x30240c385390012)) (q (w 0x2e434f8057183e 0x5dc406801d01fa 0x157c2c380e50c26 0x9d400a82108217) (w 0x1c426181e1099e 0x1d5409e873507e2 0x42e1b5810b06d6 0x645118175097d))) (q (q (w 0x78400a87bd04ea 0x133c1f880710986 0x1d5404d813d0e6a 0x1ed42af832d0a06) (w 0x1ec403080790216 0x6e00d87b700ba 0x1f0202ec3ed0b09 0x68a030c7d11ac2)) (q (w 0xb0c0e0407980e2 0x42e23f89aa8137 0x26c427680a709dd 0x640bc86f8814f) (w 0x1440f984091162 0xdbc304860b02e6 0x1c1c0ce819f0a0e 0xfc0a085f88263))))) (q (q (q (q (w 0x7fc06287d7107e 0x14242838b4d0262 0x4ee1b786190a66 0x36d432b866b0f45) (w 0x15442a785ef0c0a 0x5e645a862d0c32 0x17c430387a30cad 0x244417280db06be)) (q (w 0x1440bc81871166 0x22d426d862d0926 0x1c41c741799156 0x276435f419780ae) (w 0x22cc17582fb022a 0x7440d18187047a 0x20fc0fe8157032e 0x3141b78295100a))) (q (q (w 0xd8c2b2803e832f 0x65c6ab814101fe 0x14cc09d82a3018a 0x352a01fc01b001a) (w 0xe446798607116a 0x124c02888f909aa 0x25431681730c12 0x342838445169a)) (q (w 0xfc09b801b06de 0x2fc06383a28277 0xeec0ec83ab19d6 0x15943e181cb07ee) (w 0x45608a86be832f 0x50414a81bd17ce 0x1f1c3e18263018a 0x4dc09d819700fe)))) (q (q (q (w 0x124187403f807e 0x4bc4bf84710816 0x4de22d894d068e 0x133c0f380b702d5) (w 0x19e43168d1d0056 0xdbc09b81ff012a 0xfe01f800d0036 0x4ee006836f026d)) (q (w 0x18642838b4d0261 0x10c43b9413186de 0x15442de8493033e 0xdbc30c8b4f169a) (w 0xc4c3fe416b868e 0x184c294852d0b12 0x166a0cbc50702ee 0x22ac027419b9132))) (q (q (w 0xfb44558050809f 0x55c10c41af87ce 0xc4c123851b0666 0x181428081af06e2) (w 0xd1c1b7807102d6 0x3400d813109e6 0x620b5c03f05be 0x3032034c06900de)) (q (w 0x1ae42e887991716 0x27c44df86e510b2 0x7d403483710626 0x136c32183910d12) (w 0x26c405383d707b2 0xb7c0b5830b17ce 0xdbc21a85330cb6 0x18b4601804f068e)))))) (q (q (q (q (q (w 0x3400d813109e6 0x1c41b841af807e 0x2a7439f83d70626 0x300c02781af1436) (w 0x13cc316834706de 0x3400d8131007e 0x1442d18688835f 0x22ac1c889410772)) (q (w 0x11cc23a84a91262 0x2c8446789b10586 0x1f7402781411126 0x10d432d81af0aca) (w 0x6c098803f09e6 0x4b4050404f801a 0xb9c4de40a180ee 0x7d444987f317ce))) (q (q (w 0x5ac34487390616 0x136c1c887cf007e 0x1f4c00681311aae 0x62027c01b009e) (w 0x184c37c816b833e 0x162447f41af8e0e 0x8f412b85d30e86 0x11d449887e7078a)) (q (w 0x26c43f684ef09da 0xf8405087428383 0x6bc3d781c107ae 0x18dc4cc806902de) (w 0x50452983910c86 0x196c027867f0fae 0xfc00d8619001a 0x96c0cb404f886a)))) (q (q (q (w 0x1b5433680c2832f 0x1c2c362808b10b2 0x2f9c1f98a3d07b2 0x32dc50181410412) (w 0x13c061c63908fa 0x71e32181ae8383 0x1ce20e4c6191575 0x17541eb82570142)) (q (w 0x1a40e485a90ba6 0x1f3c6ab858b0c86 0xe444cc816f038e 0x7041b7834709b6) (w 0x3402786390cfe 0x13e01f801b0c32 0x33cc34485bd02fd 0x186428381730c12))) (q (q (w 0x25020b9c36f0c5a 0x2841bb849316e2 0x1cdc1eb80710686 0x1f0c2b28c03014e) (w 0x117c0a082df02e6 0x1f1c31684f306de 0x3432d81cb012a 0x30c027803f0036)) (q (w 0x2d0c6608382814f 0x141c0cb84790902 0x1fc1fb85571aae 0x1f4c3e082710fae) (w 0x6c30c865b014e 0xd72027c04f007e 0x186433c84f31a3a 0x3b463540a7898e))))) (q (q (q (q (w 0x1961a9819f00ca 0x692061c1c50d11 0x95c190813d17ce 0x4ec00d4173958a) (w 0x2ce20e3c04f0383 0x342798d1d00b2 0x13c001803f0036 0x7665a6805080b3)) (q (w 0x65c23981250212 0x14b40a583af1752 0x96c0bb86130a52 0x25401f801b0a0e) (w 0x9640a3410980b2 0x78405080190d12 0x133c00a83f100e2 0xfc006817305ea))) (q (q (w 0x1f0c2c585650f8e 0x71c02c80950212 0x4c2027c04f0006 0x13c3de801b001a) (w 0xd0c2f78d3c80b3 0x2b0c1c88179169a 0x3432d836f068e 0x1ef431687b30036)) (q (w 0x16602780591036 0x224c11e80790e69 0x55c1b782a315e6 0x6c02c82cd06a2) (w 0x1ec202cc04f0f66 0x6c02780590dfe 0x32842c583d480f3 0x1abc3628ac50496)))) (q (q (q (w 0x2bcc1868397048a 0x254084c2cd0282 0x1ee402c87b100f2 0x234a02cc04f0f66) (w 0x2662002c6b5000a 0xd44558901063a 0x34741e987b106d2 0x1864299800d0cf2)) (q (w 0xd602780590036 0xe2c2ef8ceb037d 0x162c105896101d2 0x70402c4079859a) (w 0x2eb403c83ea80b3 0x33ac2ef831704c6 0x244410e8079989e 0x36a407280c10176))) (q (q (w 0x1ef402c87b118e6 0x6c2998263006a 0x199201ac04f0f72 0xd0c03284310246) (w 0x300c56187350722 0x18b427981311036 0xd400d800d0cb6 0x174a02cc04f0f66)) (q (w 0x272c2478ac50e32 0x1ed440d85a90b16 0xdbc1a381af0392 0x190c34481f502de) (w 0x1ef45f38ac30722 0x196c0a080590cfe 0xd43dc801b001a 0xff202cc04f0f66))))))) (q (q (q (q (q (q (w 0x2e400c86650b7a 0x50407c822d0196 0xb7c1a1812301ca 0x18b40068c030e6a) (w 0xdbc027803509e6 0x3340f940e98036 0x135439181c50c9a 0x14a4396805119e6)) (q (w 0x141c0bb8609169a 0x341b780e91036 0xd4279862d0c32 0x1ecc02c87b10036) (w 0x96411d40cd809e 0x16f40ce82f7010a 0x1bbc15a830c810b 0xf5c0728141040e))) (q (q (w 0x21434481f50142 0x1ee400d800d00e2 0x28e2074c04f006a 0x13b418484af0956) (w 0x95c1f0858317ce 0x1ee407487350286 0x1ef402c87b10f66 0x4ec02cc04f019a)) (q (w 0x13cc65540cd8036 0x16401a801b001a 0x4a403a801881d3 0x18dc0968077082e) (w 0x21426780150d12 0x14c400240758e6a 0x85407e801d0d7e 0x39409e832117ce)))) (q (q (q (w 0x3a43de8075000b 0x1ee400d8533001a 0x3343d88059006a 0x3154236401b809e) (w 0x5043fc8a471382 0x6c56580c5052a 0xb9406d8b82806b 0x9c46458bff0c36)) (q (w 0x6c31680350fa2 0xcd42a18670809f 0x2ffc65782e501b6 0x275a02cc61b1916) (w 0x1fa416682e90872 0x19fc30d84db00b2 0x16600d856b009e 0xeac57e8a030169))) (q (q (w 0x11f4166898113fa 0x359c02c80950f8a 0x6c56582630ad6 0xed424d4059809e) (w 0x13c02c80758fae 0x17fc19a83dc809f 0x16630d844f089a 0x131c5ff80db08b6)) (q (w 0x2d600d8563009e 0x13c05a8b730881 0xe542c483c2816b 0x26dc2d482e50baa) (w 0x33633c825317f2 0x1e7c24d82c30299 0xf400f815917a6 0x2bf464683110f86))))) (q (q (q (q (w 0x98c0c78bff113e 0x2d411587c704a6 0x13e00d804f0006 0x20fa05ac5450f3d) (w 0x2fc04940e98356 0x305402188bd037a 0x142021c263154a 0x22ac1a180939b1a)) (q (w 0x2a943e78d7b0e72 0x6c01a83b500ea 0x15b409b4035809e 0xe543b185d480eb) (w 0xac012412384a6 0x9601a804f1a3a 0x1d3455280750fc1 0xd4027800d004a))) (q (q (w 0x331c48840258036 0x330c2df868d0057 0x2b2c3ad80bf05ce 0x94c166849b05d2) (w 0x15ac13180251302 0x15b430440258036 0x22540f940358a0e 0x14436888f919e6)) (q (w 0x22d41a180350926 0x300c0b3800d0722 0x1f0400d856b0c16 0xd402840758c5a) (w 0x9cc03a84dd09aa 0x10c3e185070c16 0x1f1c02786190c5a 0x10e00d8d67004a)))) (q (q (q (w 0x26743e1856d0889 0x1f040278043012a 0x10e00d8d67004a 0x15ac30c84cf0199) (w 0x2d203ac01b1ace 0xbac2df86bf0056 0x31c15981a905ce 0x25416685b9017e)) (q (w 0x1f1c2b5804f00ea 0x946b3804304a6 0xb941c940258036 0xae0c782a118c2) (w 0x8041e682bd05a5 0xa9c51685a90baa 0x275c4d8830705ca 0x55c188404384a6))) (q (q (w 0x142417c404f839a 0x15ac21a81410086 0x10e31680250036 0x13a03ac7130799) (w 0x6c30d82df139e 0x10c3e8802509e6 0x1c544f8404389b6 0xf6410089e1079a)) (q (w 0x19ca027c8350baa 0xb9402785a914a6 0x331452385091362 0x19fc17c814115e6) (w 0x94c02187d70fd2 0x15ac21a80250cb6 0x1b400c40438036 0x6442e8b76809f)))))) (q (q (q (q (q (w 0xa7c13588dc80db 0x17c02d80f501ee 0x195a02dc18f191a 0x16ec2ea85890926) (w 0xb0c17286e90b52 0x94c02189d7060e 0x94279801b0ad6 0xd0c02840b58c5a)) (q (w 0x5ec00c80bf885e 0xe4432188ab0d12 0x3405a830b139e 0x136c02180250036) (w 0x2a0c0fa8634816b 0xa9c5298391137a 0x33145798be705ca 0x3432d82530282))) (q (q (w 0x1fb43eb80250086 0x1aa021c01b016a 0x12a4338861f1236 0x186c18384eb05ca) (w 0x692035c47d04a6 0x16bc00f80b58436 0x94c2138311191a 0x1aa063c56b139a)) (q (w 0x10c31c867f0282 0xb1c05a406b8036 0x15ac4eb8be7059e 0xb1c06340b584a6) (w 0x2d418840c7872a 0x1b6006806c819b 0x1f443e98a470199 0x1ac021801b004a)))) (q (q (q (w 0x31c0ad805a819b 0x63c29f80cd04a6 0x15ac30d80250fa2 0x1ac3e980430036) (w 0x69431f83a6819b 0xc1c16782c71986 0x229c1298be713ae 0x10c07bc56b148e)) (q (w 0x1ae035801b0fa6 0x1b400c8409017d 0x190c1c8899902f6 0x3433f89cf0616) (w 0x18e430d80250036 0x28b42438554817f 0x49630185ff0c36 0x10c06680bf00d5))) (q (q (w 0x17fc45b404389b6 0x131c3b4802b066a 0xae263805901b6 0x16630982db0359) (w 0x17fc319813f116d 0x5ec1d0406b898e 0x273c106878d00a2 0x116c5c3806b0c36)) (q (w 0x131c00d8025001a 0x10c423740438086 0x7ac0bd80c280d7 0x14205fc4310032) (w 0x86c32340c3970e 0x31c50182fb05d6 0x323400f847d016a 0x366a05ac31104a6))))) (q (q (q (q (w 0x5045798be7181a 0x941298311016a 0x359c02187c10f8e 0x245205ac01b031e) (w 0x63c646805b01ea 0x10c05a87c480b7 0x309a05ac01b1ace 0x1a242b6834b0342)) (q (w 0xa9c03589bd03ea 0x273c5f380f70586 0xbe40a08af3198a 0x1f1c012800d04a6) (w 0x6c6b380430f82 0x9bc02c40b5816a 0xd2c34484310032 0x18642a685510b7a))) (q (q (w 0x336283856d0e8e 0x141c066856d0d4d 0x6d40b681b0819b 0x69437381890d56) (w 0x13f207acb171a26 0x7bc4ac83e50162 0x56c02d40b18cf2 0x66a02dc0f704a6)) (q (w 0x328c68985d5152a 0x184c066412984a6 0x3362c4858b0f86 0xbac02d87c50252) (w 0x3432d839513fa 0x943e3844904a6 0x2d400d856b1ace 0x30bc07a405b8086)))) (q (q (q (w 0x328c6898a950dce 0xec0668253162e 0x31c4f587c5017e 0xb0c17d82cf058e) (w 0x4f417a801500b6 0x273c267844901ee 0x359c3e380b504a6 0x9400d800d0ad6)) (q (w 0x1bc407c40158086 0x1afc28489c105f2 0x2eac10083db0cea 0x19dc02f85a90baa) (w 0xb9417382eb13a6 0x50457983071586 0x1ee432d87bd0c5a 0x1ecc30d84350ad6))) (q (q (w 0x9600d801504a6 0x19c403585ff0271 0x231c16182e505f2 0x273c0a08af3198a) (w 0x9431c867f1586 0x186c21a865b04a6 0x9600a87b30036 0x37c07986a90365)) (q (w 0x127c091404394fa 0x21dc42485a905ca 0x6c2b580250cf2 0x36c08d87b480b7) (w 0xd1c09b897f0ada 0x3422d802b0f6e 0x6c2b580250f72 0x16e00a805b0f7a))))))))) (q (q (q (q (q (q (q (q (w 0x16a417284270f6d 0x1ef443b8849014e 0x6c00a856b001a 0x26e202dc05b004a) (w 0x1ed4092858b04a6 0x4bc4bf856d01b6 0xac3db8347026e 0x131c2b5800d08b6)) (q (w 0x6c00a805b004a 0x504203830c804b 0x1ee46d383d30f7a 0x543d987b10036) (w 0x1d42ea402b804a 0xb4c11282850d96 0x1ed202dc2a7137a 0x1a2459e8d170126))) (q (q (w 0x16c0fa820103fa 0xb94006853306b6 0x1ee46018735198a 0x2bcc161885507b6) (w 0x1ef4316802b0cb2 0x6c12981410ad6 0x321a02dc0150f66 0x302402d83d907b6)) (q (w 0x2e434f872910aa 0x273c453801d0586 0x94c0a08af3168a 0x18b401586590f72) (w 0x15ac07281270f7a 0x943d887b30036 0x2c6453a405b802a 0xad45ae8225043a)))) (q (q (q (w 0xc3415c82cf0d5e 0x94c662814115e6 0x321c67a40758ad6 0x24e1ec83db137e) (w 0x1ecc015807500b5 0x943d8801b0f72 0x369c1e9402b802a 0x5400d80250f62)) (q (w 0x5401587bd052e 0x191c1ce843e80b7 0x177c3118ca31a26 0x94c16788cb0b26) (w 0x17c5ae8c10814f 0x30243f3833e80bf 0x63c0c685bf0386 0x330c36f82e704a6))) (q (q (w 0x6d205ac0e5014e 0x330c05a8c1f1b82 0x94c02f80e5014e 0x29c02f808d0ad6) (w 0x236072856b04a6 0x16c26f87b90cb6 0x5401287b10056 0x3745a240158036)) (q (w 0x1afa00dc68d01b2 0xb3426540258ea2 0x2d12015c2eb05ce 0x5041318afd05fa) (w 0x50421485b9058a 0x2174438842280b7 0x1e3c22c8111022e 0x29e22c844b001a))))) (q (q (q (q (w 0x29a05ac9c11221 0x29e00a84030c36 0x1492015c02b05d1 0x136c05340bf939e) (w 0xea41c48360814f 0x2a1c1b9836d0092 0x3418f8459068e 0x6a40178d7c8093)) (q (w 0x17ca063c4a105da 0x134c02840cd8c02 0x37e170816081b3 0x3ce1f483ef00a1) (w 0x1efa04cc2590131 0x16cc21240f5860a 0xb2416886be81ef 0x24208bc9c10223))) (q (q (w 0x340f9409180de 0x49600688b48247 0x21a2094c00d0c6d 0x34211412f801a) (w 0x4de00686888263 0x199209cc00d0c95 0x34223413b801a 0x51e0068cf2827f)) (q (w 0x2c02006c00d0099 0x13613189eb052a 0xf92016c18f0059 0x17b4219414b92be) (w 0x54e1f28152829b 0x16fa01cc3450071 0x5665e781c314ca 0x358a0adc4a50275)))) (q (q (q (w 0x49409741618b76 0x103c3ec412f84b2 0x6fc05a416d8f7e 0xbc0df40b58d7e) (w 0x2e7443989f702df 0x5ce0a082ed1182 0x1a92078c0f104f5 0x12b440e81011382)) (q (w 0x18a453282f10562 0x9ec05d88a30046 0x7e46ca402384c6 0x5e62c785188203) (w 0x620bdc0230995 0x1d5c3f440d381a6 0x15ec5ad87f0831b 0x37406341978afe))) (q (q (w 0x328401240c7974e 0x3144ca87be804b 0x1143fa419b8172 0x1fac05387c48343) (w 0x1fd405387ca8353 0x6be22087d0835b 0x6c62bd872b0fa5 0x6ce3e080a70fb1)) (q (w 0x31c20dac2c90045 0xb1413241c184c6 0xbc6be80f0838b 0x98c08782ed174a) (w 0x74a078c0bb0182 0x1fc20e3c26315fa 0x66a0e4c7c7014e 0x8c414d419b814e)))))) (q (q (q (q (q (w 0x7f441f41cd85a2 0xe145cd41d38b72 0xbc62741e18596 0x2c2c3df41e79166) (w 0x102c03441ef8f9a 0xf94264844b06ea 0xdbc30e845b129a 0x5bc46041f3868e)) (q (w 0x7fe0e281f585da 0x30405d82ed03cd 0x71408a41e783fe 0x1cdc042813a822b) (w 0x183409dcc03094a 0x7bc00a80a70c5a 0x50408a80b9018a 0xbec0b788b283ff))) (q (q (w 0x4560e285b9022a 0x5405381390f81 0x45405c80c503de 0x1f0a08ac1a903fe) (w 0x620b7c7e3014e 0x1f020e2c40d01ce 0x4540d6413b8276 0xa94680411583ce)) (q (w 0x89c17785d90fce 0x79e1228d1f0b66 0xf8c1bf862b0801 0x270434780070de6) (w 0xe7c1318bd90a1a 0x96c283876a800f 0x1bec1fc848483ff 0x1c4e0841b083a)))) (q (q (q (w 0x7fc0b78bd90a2a 0x17640ab8589073e 0x27ac41f87f30baa 0xbac110881d005e) (w 0x154c12281dd04c6 0x183409d4007835a 0x54053862d0272 0x1c05c80c503de)) (q (w 0x4540f381a9035a 0x134c4478050800f 0x90c629402f89b2 0x3ec68c411585d6) (w 0x36c13c89111922 0x12a451884550f72 0x18742f483f50cc2 0x1f1c0e48263068e))) (q (q (w 0x77c2bd857d0fca 0x35da003c0070afe 0x27cc4d886e5055e 0x25e46b88cf70f6e) (w 0x1c3f481af0282 0x134c02480508277 0x8a024ca3109b2 0x2862011c173058a)) (q (w 0x23041e481870952 0x4ec1a3817385da 0x29c0cb80070aae 0x2d408a80fe8277) (w 0x31414a80e101ba 0x1243df87f90852 0x50405381c90352 0x2d609d80070aae))))) (q (q (q (q (w 0x15c038825d0e89 0x66c4a683e50eea 0x6a40d680b50fb2 0x1c2ab80a70276) (w 0x1a41a78180816b 0x155c22e860d05e6 0x4f439b40dd893e 0x27dc0e8830700e2)) (q (w 0x7d4151818702ae 0x1f1c17688c111ca 0x155c06e87b1052a 0x1f2c00380230f82) (w 0xd40ec4023816a 0x107c2b2816f0a0e 0x8c3e680150aae 0x1c05a87c50f96))) (q (q (w 0x1d0c1808412800f 0x110c09e81410952 0x313c298804701fa 0x30405d891105d6) (w 0x2546d480e518e6 0x107c0a94023886a 0x8a05ac413006b 0x1eda003c00707a6)) (q (w 0x8e05c80c51616 0x12206ec7e903a6 0x5cc0f7411586de 0x10d40e980b9018a) (w 0x4ee1a3836f014e 0x37203ec13d00f9 0x1ef209dc0070276 0xdbc0e980c50092)))) (q (q (q (w 0x12600380dd0276 0x6f4451815716bd 0x74c06287b10596 0x63437f836f000e) (w 0x5e206ec2630092 0x7143f081630f5e 0xec5f6875f0bc6 0x24440c38c4f02c2)) (q (w 0x36a407280c10176 0x2541b781d704c6 0x1f2c0c68c9d0fea 0x1e003804901ba) (w 0x8c41f815d018d 0x8e21a87e50352 0xee1318765018d 0xec2ab856d05ad))) (q (q (w 0x1c011834702e6 0x183404e832a8093 0x2762018a8708b2 0x1be4077832b1a89) (w 0x141c3058cd50ada 0x2394552815702de 0x12404e87bf018a 0x1c011861d068e)) (q (w 0x7ba011c0a7086a 0x34a024c0b9018a 0x29456d80eb09a6 0x100c5438a3108b2) (w 0xcc3f0409d8c3a 0x3144728aa50ec2 0x6b43f6809d0f7a 0x8c00387e9086a))))))) (q (q (q (q (q (q (w 0x1f0c0ab8bdc8047 0x1a019caa5107e 0x63437f87c70076 0x35f44eb403b8046) (w 0x1f040a088a717ce 0xcc06080bb0272 0x1bfc3e680150f8e 0x8c0c680070076)) (q (w 0x1d9463c843c8067 0x98c43d80e51192 0x1f2c00384b10386 0x304201dc0330046) (w 0x276072891101d2 0xb0c524812b00a1 0x2ec09a80290932 0x1d94178809d0172))) (q (q (w 0x1fb41318c730942 0x2543e5841308ba 0xcc011803b000e 0x55c5ee87e08053) (w 0x16fa01dc8a3182a 0x244417380bb0596 0x3946398b450076 0x2540a08b310fda)) (q (w 0x1c0c680330f96 0xa43fa80b50046 0x8c01987cb012a 0xc0c16281c6800f) (w 0x2e741768ba703c2 0x724024805a8047 0x10d40a084290046 0x1f1a011c007014e)))) (q (q (q (w 0x9644a24029864e 0x1c420f815b00ba 0xa601482168067 0xa201dc0150219) (w 0x23f2011c0070046 0xa6062837b1a12 0x1b5c1d380a906f9 0xa435486ad0d02)) (q (w 0x177401b4029818a 0x2e745ad81930cce 0x1262d5803785da 0x10d413181e1021e) (w 0x2961e587ce80b7 0x1c1202dc05b000d 0xf042e284b90dba 0x199c2ee86270a76))) (q (q (w 0x2a62db82ef0cc6 0x106c1fc84b90ffd 0x1b0c01385b50e02 0x784472804d006e) (w 0x3140548b9d05da 0x7840244037852a 0x11403e4049993a 0x79417780a9060e)) (q (w 0xda024c2710092 0x16c13880490006 0xa2024c0070046 0x3e407f8363007a) (w 0x157c0244029818a 0x22ac047403d800e 0x5c3df4049893e 0x1f32026c0a70fb2))))) (q (q (q (q (w 0x9c4022845d0162 0x1f62026c04d0076 0x104401f810d0092 0x443a2403f809a) (w 0x4346bd87d9093e 0x1044062803f002a 0x46011803d009a 0x4400387ed042d)) (q (w 0x47418d83d08047 0x1f5c32d867b08ba 0xf600880230f7a 0x4f43a184c90231) (w 0xdc2ab855b0052 0x104404a81cb0fae 0x1c011803d005a 0x1f5a003c0110fda))) (q (q (w 0x540118029806a 0x1e00880070fea 0x284c00c80670105 0x15e41d587b88023) (w 0xb626c80d88047 0xbe22c802f020d 0xde00382670409 0x2f2421481fb01f9)) (q (w 0x8f40fb81a300ae 0xd441518af302ae 0xdbc0a08007059a 0xde01b81c90352) (w 0x42201ec0150f7d 0xde003803704ce 0x85a01fc36b16c1 0x11fc4d3404d84ce)))) (q (q (q (w 0x1c026803680af 0x136238813e806f 0x16e3e280170f6d 0x1eca005c00b0095) (w 0x12e3e887c1022a 0xd1c22d83690099 0x142026c017129a 0x29240a6800f016e)) (q (w 0x3e24c845d026a 0x1361b7804d0f62 0x1f9203ec0170149 0xf5c4a68a1b0abe) (w 0x23bc2398ce3011e 0x1f1c00b87b9018a 0x99c03c40838af2 0x337a03cc2eb04c6))) (q (q (w 0x1045ef843b0b5a 0x1e42af83ad0382 0x244407d84f10176 0x38c24d82e705d6) (w 0x98c1a88c7301ca 0x3a020c267059a 0xdc02040798172 0x2e40264041800e)) (q (w 0x13400787b6809b 0x13606280410172 0x1c06280790061 0xc4c2ad8b1a80f3) (w 0x11745c8842b02de 0x13403c803d0932 0x2e40208007059a 0x156c078404d818a)))))) (q (q (q (q (q (w 0x1f040d980a50096 0xdc062804d0fa6 0x126c00340378082 0x15b43e24037806e) (w 0x57c25486eb128e 0x18441f2849905c6 0xe343e183250912 0x1c01b845d0c42)) (q (w 0x1c1c3db4041802e 0x1ed43b08187031e 0x98c3dc8c6304fa 0xbc4291874e8097) (w 0x132c32283a514ca 0x442026c62110c2 0x13416480798de2 0x1ec428980af0096))) (q (q (w 0x12e26f86210f72 0x9601281ab0ec1 0x317405788e50106 0x188402580c5039a) (w 0x10600380370082 0x3174250802511c9 0x3052025c0c5039a 0x98c3b2811b022e)) (q (w 0x5ec0da8078809b 0x1284012883e80f3 0x9613187650a26 0x9403c807d0f81) (w 0x13628984a1009a 0xb5c3e981f10f8d 0x13631c856b009a 0x12e3e9804b0f65)))) (q (q (q (w 0x8c35f86f10049 0x1284289804b036a 0x1c0208037009a 0x144c17884c08047) (w 0x96639809d0942 0x12a419c856b05ad 0x944f38a6108e6 0x9400180d6804b)) (q (w 0x9600380370046 0x394089865f02b1 0x6c404e80c118e6 0x94310892f0ad6) (w 0x8e01b80070046 0x8c00381c90055 0xd43f14025806e 0x2e4405c809c8083))) (q (q (w 0x117408f80410932 0xc01e80370ad6 0x1060038023004a 0xda025c01502d9) (w 0x42015c0070056 0x1cfc20f801180ba 0x11cc1f0823d01ce 0x1fc450d89d905ae)) (q (w 0x1c01587d313ce 0x8c01280410096 0x210a003c0370ad6 0x21bc3af80510bd6) (w 0x41c04b84d909a6 0x8e22c8403005e 0x142005c45b0015 0x1c42012c12b049a))))) (q (q (q (q (w 0x1c26f865b0cfa 0x1f2c06a8c008057 0x7b44de402f800e 0x1c17680b30556) (w 0x10665f802e806f 0xb6469285fd0291 0xc941b5888904ee 0x343407c801d024e)) (q (w 0x5043f684110676 0x137c33f80410fea 0x1c0bb802f01ca 0x1045ee818c8083) (w 0x1c017843502ee 0xc4404984368083 0x49c0ab82eb137a 0x3314154801d114e))) (q (q (w 0xb0c07c80b9050e 0x275c2b58253139e 0x5043f680e50082 0xd52020c007005e) (w 0x1e440c6804b84b6 0x13601780e5086a 0x134014c0290fe9 0x11c6c9404d8082)) (q (w 0x2c0c0dd89eb0542 0x94c02f80e505da 0x80c006405f8ad6 0x184c192845d0ada) (w 0xa2006c0070a0e 0xbc020804d00be 0xdac692886e805f 0x100c192871d08b2)))) (q (q (q (w 0x512020c00702ee 0x16ac1768b0301b6 0x1e622e8bbc809b 0x16a429d8b230ba5) (w 0x1cdc0a3807102fe 0x157c01587cd163e 0x140403c87c1008a 0x167c2ce85fd0c06)) (q (w 0x34945af88890b12 0x1424192836b007e 0xbc022804102ee 0x1c05f402b800e) (w 0xae017802b0083 0x48a017c61d0575 0xad43cc407985aa 0x2f3420a830d0dca))) (q (q (w 0x14c434f826b07fe 0x2f9c08580fd003a 0x3940938141168a 0x128c2d3407d800e) (w 0x18e406a80591892 0x222400386050056 0x5dc192836b007e 0x15b45da403f800e)) (q (w 0xc4409b81a90b7a 0x1ca40ab80c902fa 0x354035828703aa 0x104443983090586) (w 0x3a02cc00704a6 0x1c0d9808381aa 0xa0402d87d0811f 0xac208808f0c42)))))))) (q (q (q (q (q (w 0x3401187c080b7 0x50402d802b0c72 0x3601f89cf00b2 0x307c6048415194d) (w 0x39436e88d307fe 0x16456586be80b3 0x85400e8d810492 0x16601580e50dde)) (q (w 0x2b2c02dc05f0119 0x3402c81410056 0x20c3e8400d807e 0x325c651402b800e) (w 0x184c5e18054807f 0x26c45f4055800e 0x1efa02cc00703b6 0x3d2041c015197e))) (q (q (w 0x20c0558daf1ade 0x13640364083802a 0x17d42ce80d100a2 0x18544a0886d0d06) (w 0x184c32188ab05be 0x137c33e806d800e 0x543df80310f7a 0x2360038177001a)) (q (w 0x40c11a822f00f1 0x4c402e8993010e 0x22ac24984a701be 0x1c03881770c26) (w 0x13ac39a84a900f3 0x50404684731772 0x1efc01887bd05da 0x1efc160800d002a)))) (q (q (q (w 0x50400680150f62 0x1ad42d58198810f 0x299466c8c0d157e 0x7e423e847b137a) (w 0x1fbc4df408d800e 0x13ac27784b30116 0xc0c4fb80e1011a 0x2e7443989f3034e)) (q (w 0x3d2046c14105da 0x19f4006847300da 0x964008408f89be 0x28423082d50246) (w 0x1d1449880b900d2 0x2c841eb83d90116 0x190c04784eb09de 0x2343e687f11362))) (q (q (w 0x50400a861302ee 0x22e003800d010e 0x166a047c1410581 0x10dc0fe83bf0622) (w 0x94c6628cc30202 0x8fc0478be70ad6 0x291c565801b0e3e 0x504043808b114e)) (q (w 0x4200dc00d0106 0x20e00388ab0c86 0x13a043c313199d 0x1c144404f80ce) (w 0x23e003828e8117 0x33a049c00701a9 0x1c0b44097800e 0x27600384f28137))))) (q (q (q (q (w 0x184a052c0070c1d 0x1c13640a9800e 0x2be00382de8157 0xb72058c0070251) (w 0x1c32140b3800e 0x2de00389bc816b 0x1a4205dc0070d3d 0x1c17c40bf800e)) (q (w 0x31600386868183 0x4da063c0070df9 0x1c39440c9800e 0x34e003872c819f) (w 0x10c206ac0070e61 0x1c06840d7800e 0x366003822c81a3 0x73a06ec0070f19))) (q (q (w 0x1c0bb40df800e 0x39e00381ea81c7 0x32a074c00702e9 0x1c50e40cb800e) (w 0x1ae003806a81d7 0x1d2021c0070085 0x1bdc20c4007800e 0x15ec15b805880eb)) (q (w 0x6c0068031108a 0x2c54028405985da 0x3c6043883081df 0x1e2077c28d01dd) (w 0x6c0368d8d0506 0x19f43ae873901c6 0x3352036c01b0cb6 0x1f4439380ed1a8a)))) (q (q (q (w 0x2bc0638d8d00d6 0x273c3f98739079e 0x6c32d856b0cfa 0x6c3eb806d05da) (w 0x178c03a883080db 0x1a8429e8b3f0782 0x10c2b585ab02e2 0x162021c18f0e12)) (q (w 0xdac071806d086a 0x20f434c80f080eb 0x16a41c383b91142 0x2a466a820f0ada) (w 0x141c31086390cb6 0x15ac03680430fa2 0x1ecc3e9843500ea 0x10e00d8509001a))) (q (q (w 0x1f043d9804b00c1 0x359c00d800d0086 0x343d980430f82 0x157c02640438036) (w 0x6c021845b035e 0x38c21a80590097 0x1fbc621404d86d6 0x12e4381870d0d0a)) (q (w 0x189c29d83c11062 0x221c07085dd0bbe 0x16ac61f866313d6 0x48c055808e80c3) (w 0x36c0bf033a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15100207189),(2,4612163456068820992017),(3,563008234047856681),(4,8560081975006121230376),(5,1144041314314887383),(6,1876181),(7,15101239444),(8,119858579783825),(9,4686036005705858367546),(10,2089172),(11,15101255893),(12,9798992004),(13,1876065),(14,2147663877),(17,1761493),(18,959379982945255569),(20,1135024212542455904),(21,126458132217952),(22,14967038156),(23,1040449725517127830),(24,116556756394068),(25,9408979005405517717544),(26,17114603733),(27,38387970042729646168309800),(28,932336392398241927),(29,139102583947390),(30,14228111444),(31,309516445213429313206078521385),(32,16980287529),(33,15369764991),(34,16980287575),(36,16980386007),(37,1035953822806040700),(38,1035953822806040616),(39,9799082121),(40,14631420108),(41,1026944424930844772),(42,626473226450036497233533501525),(43,15053106172381042024526),(44,8560320664684377120854),(45,563008233980747817),(46,14631444625),(47,8523538473),(48,314468810350093068373043355710),(50,1040449721154461736),(52,9799016488),(53,125906699354246),(54,5132053816704884775279908485234728),(55,9195003944),(56,9731907624),(61,7231902889799566033029),(62,68725987008596),(63,6980034645),(65,139102650761361),(66,1148544910317723688),(67,108310284689493),(69,1098981675520901284),(70,69825498619944),(71,1098981675118133396),(72,1135033010111946792),(73,1745045),(74,138552828133500),(75,14295408787),(76,788209658779205672),(77,1315075283132653572),(78,2072821),(80,936843839980765224),(81,77380587633871626777886892),(82,2007253),(83,2089175),(84,2007269),(85,1532083),(86,9372081023009688436828),(87,2072765),(88,1548462),(89,1153060605177241773),(90,1761427),(91,4575269945379467411500),(93,378313914779222020),(96,125350835830825),(97,1013431976580546766),(98,14430150789),(100,17114185900),(101,14765490323),(102,1139540462862303411),(103,135802304004244),(104,1220741),(105,1139538264443338925),(106,16980050067),(107,1220742),(108,120958896709765),(110,15101255812),(111,1044961022799544360),(113,15369281576),(115,138001327259796),(116,11074052136),(117,1315075283132653589),(119,1153045214162190540),(121,123709689569425),(123,314474553006004164043104272428),(130,77379554490038381133307937),(133,68725986926624),(145,12483674284),(146,16980091054),(147,53332421566486),(150,97318390079528),(151,77380587606836831451226152),(153,123617277219021112790482961),(165,1153045214162247889),(167,69827377799260),(168,8523849788),(170,68727664648261),(178,3984965149814423920645),(179,1139528367697166352),(181,1040423332942479400),(183,125352782102614),(193,1026915284114505769),(194,69825095983126),(197,32040260898990309553471508),(198,126458199507046),(200,572017632795746391),(202,97318457409577),(206,127005338427432),(207,127004801294376),(208,1144031411797196887),(210,2535568627545315970525646723334188),(211,58278277283862),(212,126452293746774),(214,138546921832534),(217,123153758814294),(219,1098998720098902164),(220,1135024768069656660),(221,5839044670),(223,262474118076930293647676858374),(228,8456593494),(229,8322211925),(241,1148557008503054549),(244,139103523487844),(249,127008694263848),(266,8389091360),(271,1144038014773264510),(288,572025879132758064),(289,53330475081745),(298,57177356419089),(300,97318524297256),(312,139103255052384),(322,468430992873742368),(328,69827377741886),(340,4094124054),(341,572015433638223912),(346,1842040974185308206),(351,4161118240),(377,134155519828115),(394,16979583063),(403,8322375767),(405,1144032512986611838),(406,56631627538511),(409,1026937276964839556),(413,6912925703),(422,123709890871429),(435,56631627087879),(437,15638241320),(439,15638257704),(444,2535558723118196673848073116622852),(458,4161241129),(460,70125999554385141145075847),(487,69825968529449),(510,1071984270166253608),(521,123153624596567),(522,47834259382294),(527,17114554581),(528,8560329696077518348423),(533,990910679573102740),(535,13758505095),(552,3763487110844574400551),(555,8523833382),(577,21104029996758301810114578389641150510),(583,68726725288027),(587,2535563675180585238743786069540908),(627,32039855012066195602448388),(645,113263389139078),(656,47834393460768),(664,5838544903),(704,2150175607069896729350563697115180),(705,563003284902903825),(716,68727664525357),(738,98531513050719486512644174),(740,139654017433774),(791,59380540940356),(797,68726389776452),(834,216055242866692),(837,1751958533056086060),(843,3252489),(846,3350793),(864,1769972933713313868),(901,1783494178089844768),(942,1040401),(947,15101239429),(952,15906668685),(980,4161011729),(1017,507921),(1031,69827176489022),(1035,936828446482432135),(1049,140752589611215),(1051,7932847631706153353351),(1058,69827377872958),(1061,122060287959175),(1068,32039854985043497118449708),(1072,69827377856572),(1081,8523218976),(1095,118761551667348),(1096,8523235366),(1097,491537),(1109,16980336855),(1119,69827377856604),(1125,8389607469),(1127,6510329873),(1132,53332152754193),(1156,108308070047826),(1171,68726255427661),(1176,38085074455495893823635532),(1197,1153045214162247888),(1198,1153045214162190541),(1223,56631627399206),(1232,9261305965378909757502),(1254,8389115949),(1255,1515561),(1256,8560329690578685386887),(1268,5838979091),(1271,81919321194564),(1297,68726255534148),(1299,563003285440167968),(1301,69827377799228),(1310,68725651120160),(1312,563007134804615245),(1318,3837386691975785865248),(1324,468429892825489444),(1332,31435797989182994966487072),(1347,127008023158934),(1364,563003286044188704),(1376,12913288357382778961998),(1378,8389492795),(1381,876585),(1384,70126220933327874010955926),(1401,6510051376),(1409,8523726870),(1412,55531511914501),(1413,139102651064468),(1417,10134478958),(1423,59380608016401),(1428,69826236964912),(1438,59380540940324),(1442,6509740052),(1445,572024230133956655),(1447,1071984270166999255),(1459,9445881521099733852350),(1471,139102651064525),(1472,1044962115666501694),(1474,15101255815),(1486,1040491),(1490,8523235350),(1510,7181320242),(1519,57179973722149),(1523,385056),(1530,8523849831),(1537,9335178535351274446865),(1540,5839044627),(1545,3099395315890183536646),(1547,4021845121114304888878),(1551,5838782483),(1565,257522057164271571864060805156),(1570,314468810017979606455237853228),(1575,30829305680793252013326340),(1581,572017631654699070),(1587,32040076413534074370113612),(1588,572024230133956687),(1589,7305658333200229924999),(1611,4612176960270029504558),(1617,59380607877161),(1631,8523620439),(1634,6510067760),(1647,32040076413534074370138190),(1660,7231862348606625349765),(1664,69827176153135),(1671,57181517660207),(1686,309517049787042102961060036652),(1707,125359358812256),(1718,6778708053),(1722,113809185407112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10c32d800b0099 0x10c32d800a809b 0x115c680404b8096 0x30a03ac2ed0312) (w 0x12a433d845b1066 0x414651801308c2 0x12a41ca8307058e 0x15ac422867b0522)) (q (w 0xbb431c80430cb6 0x4e025804d04a6 0x343d883150371 0x31ac2d48b128097) (w 0x2ca43e2834b07fa 0x23c02a80d70b12 0x48c09280ab0c62 0x2411e8259025a))) (q (q (w 0x1c41b580e30152 0x34001875d02ce 0xc4c4f7808e8013 0x141c0ce80df024a) (w 0x17842f3880f0f8a 0x240c3889104c2 0xbb41b58059012a 0x34054804b0006)) (q (w 0x2607180130086 0x652025c0130095 0x2041a5809f13a2 0x59c1f8806b00ce) (w 0x25406989cf0fe6 0x141c17683950586 0x15ac1e787c50ada 0x12c001800d0012)))) (q (q (q (w 0x2422026c0130086 0x162464b852707f2 0x273416380f70c82 0x13431088450482) (w 0xe543e285070ada 0xbb412983cf00ea 0x15ac02580030f8e 0x2400980430152)) (q (w 0x4e02481ac8013 0x18e406e80d10121 0x6c0d980090026 0x543e640438012) (w 0x2400680430097 0x5400187d88087 0x2401e801b0086 0x2c40904003801a))) (q (q (w 0x13600a821e8087 0x256a02ac0150fb1 0x9543a283f10cf6 0x116c31c81a9031e) (w 0x542b580130016 0x6c00480550006 0x1540268435001a 0xe004801b001a)) (q (w 0x252004c95d01dd 0x212c00c400b8076 0x25c01680c508b2 0x1eca006cb0b16fe) (w 0xaaa00dc7c10046 0xafc5f3803717ea 0xb617680c10282 0x8e00180230f72))))) (q (q (q (q (w 0xc01187c70059 0x8a44d0401b8036 0xd1c05980a3032a 0xc057809d0022) (w 0x8e23d8a688023 0xc016c0c10119 0xc8c2858042806f 0x1cc67c8d750132)) (q (w 0x2d400c80d701d2 0x1d7439c806500e2 0x22ac008403b8fa2 0xb1c0d24011816a) (w 0x443eb858b139a 0x94c03a89cf072a 0x1f3c32d867d0076 0x1d7439c82ed1aae))) (q (q (w 0xbb403080030fa2 0x6c5ce80371aae 0xb43e040118006 0x4600180110036) (w 0x7a43f0401b997e 0x104c008402d8006 0x17945d240378036 0xaa424181551446)) (q (w 0x1f4c20880e5030a 0x162c5a58a2b18d2 0x6c3e785650022 0xde00180370c42) (w 0x1f3c01b8d6d0f65 0x4600180110036 0x22a00dc093001d 0x12400840378306)))) (q (q (q (w 0x116c1f880088077 0x196c33d87f30e86 0x2601d82ed0022 0xb1c69681f30159) (w 0x16cc2d8859902a2 0x5c01888450af6 0x188431c80110cb6 0x240018bf505da)) (q (w 0x3cc02984fa802f 0x12e42c584610e76 0xad4082870d1946 0x15ec2d9839510e6) (w 0x21143f982410952 0x5c2b582530522 0x19ec00884df05da 0xc32d80090c72))) (q (q (w 0x10bc19984208013 0x127c06580d90032 0x1843e2836f015e 0x1cdc1f8801b0f62) (w 0x137c3e585650fe6 0x243e387c30022 0x3fa00bc00305da 0x26c00f80eb05fe)) (q (w 0x290452c86a90bb6 0xb1c16788590d16 0x218423185b30b62 0x15941488845117e) (w 0x5c2c582ed0f8e 0x5e00180090f86 0x1dc403b80cd006d 0x13c06c8019102e)))))) (q (q (q (q (q (w 0x27424f80d507e2 0x337a00fc0030022 0xb1c6518463092e 0xa4412089cd029e) (w 0xb0c00f87cb0b16 0x273c39b8075072a 0x5c12985670fe6 0x1f0c00884df05da)) (q (w 0x2600180090f8e 0x5e34586a90135 0x16ac2b281910011 0x7e0048435005a) (w 0xc600485b118b5 0x6fc6278c1702c9 0x11c2d985e504d2 0x6145818ba50542))) (q (q (w 0x7c19380e50376 0xb42b2803113d2 0x17c1768009086a 0x6fc448401f8012) (w 0x145c00b85e50002 0x16cc622815514b2 0xa4416382cf0af6 0x159445f8861108a)) (q (w 0x2fd431080090b16 0x2e02000c2ed003e 0x2400087db06de 0xc176801f17ea) (w 0xb1c082803e8003 0x12a425a8395060e 0x211414882410b66 0xbb4000856b04a6)))) (q (q (q (w 0x18e433d80090022 0x1f3a000c65b003e 0x1044016807d006a 0x1f8c0b78015014e) (w 0xca004c0010006 0x29460187370126 0x9c43e6862d0ab6 0x1f340f18001001a)) (q (w 0x400181ad001a 0x2f7c1cd84e6801b 0x30ec60b80170c5e 0x29340d3801d05ce) (w 0x140c0a08127050a 0x3942ad83270822 0x3400080450052 0x2f4342400d8012))) (q (q (w 0x1b0423a818b1612 0x11cc09780828023 0x27446784eb0e8a 0x173c662401f8002) (w 0x2b042f484ef0526 0x7c25e846b08d2 0x171419e898f0cfa 0x293400886db0e06)) (q (w 0x6cc0a0802306ce 0x1fc4004855b0a06 0x72c00580130002 0x3400a87f5007a) (w 0x84273400b8002 0x288c085848f1826 0xd9c0e484110b16 0x156c2818141149a))))) (q (q (q (q (w 0x2c241bc400d8002 0x5042ad847d0316 0x44006803c8023 0x400481c90016) (w 0x10ac189863a801b 0x4622e84990126 0x116c33d814b12b5 0x18e400880150096)) (q (w 0x340d980090016 0xbac121400d8002 0x15c09988588023 0x28f42c0401388ee) (w 0x29342c1801309d6 0x156c2818215050a 0x15c38540138286 0x4c031869d0d2e))) (q (q (w 0x2ec13583ff179a 0x2d1414280fd003a 0x1fc2818141149a 0x4e2ad833b01ca) (w 0x191c3118a4118cd 0x5c16788cb17be 0x1f4a00bc58b158a 0x343c0138017001e)) (q (w 0x162c5118b3d065a 0x156c03f80930a06 0x156c03f803d0026 0x400680090016) (w 0xe404485c88013 0x1a40cf883707fa 0xcac1b780b50032 0x243f580010f9a)))) (q (q (q (w 0xbc028400b8002 0x1ec14f832301b6 0x2d3c2a8806d030e 0x23c13086050c0e) (w 0xd1c05788ab01a2 0x27430e806f06de 0x243f5800b01d2 0x2a1a005c0010f9a)) (q (w 0x243f580c50656 0x2b42006c0010f9a 0x2aa425480b502d6 0x7cc1a381b30282) (w 0x1fac195800106de 0x3401e87cd0012 0x21c498400f8002 0x289c1eb83bd06e2))) (q (q (w 0xd1c0d981411552 0x1fc4037836f03e6 0x43e680090fd6 0xf2007c927001e) (w 0x1fd2006c001001a 0x343f1800b001e 0x1f8a005c0030002 0x3600180011ada)) (q (w 0x3400d807d0fb1 0xf400080450fea 0x2e000800b001a 0x1d9c03483990031) (w 0x24c17981b7111e 0x21405080c8801b 0x2da007c07100ba 0x224c2c5820105ce))))))) (q (q (q (q (w 0x442b28b1f0f52 0x5420f800f0e6e 0x5bc0e48141014e 0x240d480030002) (w 0x29400640118002 0x6cc22e836f001b 0x6a400580150022 0xaa008c0010012)) (q (w 0x1044053818d00fa 0x10542284013802a 0x2ec1ff8c09183e 0x3f400e85210a62) (w 0x5e0728141168a 0x1420f800f0e71 0x1600a84130fa6 0x5c002845d0019))) (q (q (w 0x54208801306de 0x1600580110012 0x4060807d0341 0x43ec8003000a) (w 0x39c0678b668013 0xb943a180b9004a 0x236407c867f0586 0x1c5798cc501ca)) (q (w 0x94c06081410082 0x140018acb139e 0x6cc02d8412800f 0x40028acb000e) (w 0xc06081b2800f 0x22005c001000a 0x401e801b000e 0x2a004c411000f)))) (q (q (w 0x1c3f1856900fe 0x2e00180050002 0x64419834d09f1 0x116c5c280490cf6) (w 0x12c05a800b0992 0x43f1856900fe 0x240018005000e 0x9002a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h14 h15 h27 h28 h32 h33 h44 h56 h58 h59 h60 h64 h78 h79 h80 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),(R Z2086 u33 33),(R u121 Z2941 121)⟩,⟨(R u79 Z331 79),Z1317,Z2346,Z3317⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2488,Z3750⟩,⟨Z930,(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),Z4027⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1142 21),Z2155,(R u57 Z3106 57)⟩,⟨(R Z405 u80 80),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2372,Z3418⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1750 100),Z2579,Z3854⟩,⟨Z981,(R u37 Z1910 37),Z2798,Z4084⟩⟩,⟨⟨(R u1 Z92 1),(R u56 Z1189 56),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z473 12),Z1496,Z2411,Z3522⟩,⟨(R u32 (R u12 Z796 12) 32),(R u100 Z1796 100),(R (R Z2619 u59 59) u179 179),Z3913⟩,⟨Z1028,(R u37 Z1969 37),Z2852,Z4124⟩⟩,⟨⟨(R u12 Z158 12),Z1235,Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u78 Z1546 78),Z2437,Z3651⟩,⟨Z899,(R u100 Z1857 100),(R u56 Z2654 56),Z4002⟩,⟨(R u21 Z1057 21),(R u56 Z2031 56),(R u57 Z2925 57),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),(R u121 Z2102 121),(R u121 Z2945 121)⟩,⟨(R u79 Z343 79),Z1336,Z2356,Z3322⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2541,Z3755⟩,⟨(R u27 Z941 27),(R u101 Z1890 101),Z2753,Z4033⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1156 85),Z2164,(R u57 Z3118 57)⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2382,Z3488⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1754 100),Z2589,Z3872⟩,⟨Z990,(R u101 Z1933 101),Z2806,Z4093⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1193 32),Z2207,Z3196⟩,⟨(R Z484 u14 14),Z1507,(R u79 Z2415 79),Z3599⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1800 100),Z2640,Z3982⟩,⟨Z1033,(R u101 Z1986 101),(R Z2856 u120 120),Z4128⟩⟩,⟨⟨(R u100 Z177 100),(R u57 (R u27 Z1248 27) 57),(R u37 Z2287 37),Z3245⟩,⟨(R u27 Z532 27),(R u32 Z1557 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3666⟩,⟨Z904,(R u100 Z1862 100),(R u60 Z2662 60),Z4007⟩,⟨(R u85 Z1065 85),Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1112 85),Z2117,(R u121 Z2980 121)⟩,⟨Z353,Z1340,(R u78 Z2362 78),Z3328⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1704 65) 101),Z2553,Z3774⟩,⟨Z946,(R u101 Z1896 101),(R u56 Z2767 56),Z4041⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),Z2168,(R u121 Z3138 121)⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),Z2388,Z3498⟩,⟨(R u79 Z768 79),Z1758,Z2593,Z3901⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1938 101),(R u56 Z2814 56),Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1198 56),Z2220,Z3206⟩,⟨(R u78 Z502 78),Z1518,Z2420,Z3632⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2644,Z3992⟩,⟨Z1039,(R u101 Z1998 101),(R u56 Z2875 56),Z4134⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1280 121),Z2325,Z3260⟩,⟨(R u12 Z566 12),(R u27 Z1566 27),Z2473,Z3690⟩,⟨Z921,(R u100 Z1867 100),(R u100 Z2683 100),Z4015⟩,⟨(R u85 Z1073 85),(R u100 Z2055 100),(R u121 Z2933 121),Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R Z400 u80 80),(R u27 Z1358 27),(R u78 Z2368 78),Z3355⟩,⟨(R u78 Z706 78),Z1732,(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨Z959,Z1905,Z2771,Z4045⟩⟩,⟨⟨Z87,(R u85 Z1171 85),Z2183,Z3158⟩,⟨Z459,(R u85 Z1484 85),(R Z2404 u15 15),Z3506⟩,⟨(R (R u79 Z774 79) u80 80),Z1784,Z2613,Z3909⟩,⟨Z1016,Z1958,Z2832,Z4118⟩⟩,⟨⟨(R u12 Z146 12),Z1214,(R u100 Z2251 100),Z3210⟩,⟨(R Z509 u76 76),(R u78 Z1536 78),(R u79 Z2426 79),Z3641⟩,⟨Z894,(R u100 Z1849 100),(R u56 Z2648 56),Z3998⟩,⟨(R u21 Z1046 21),(R u56 Z2019 56),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4140⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2335,Z3293⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1601 u91 91) u96 96),(R Z2484 u80 80),Z3742⟩,⟨Z925,(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37),Z4023⟩,⟨(R u21 Z1078 21),(R u57 Z2070 57),(R u121 Z2937 121),(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨Z333,Z1322,(R Z2351 u14 14),Z3318⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3752⟩,⟨Z932,(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z4028⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1143 21),Z2156,(R u57 Z3111 57)⟩,⟨Z406,(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R u78 Z2373 78),Z3441⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1751 100),Z2580,Z3866⟩,⟨(R Z983 u91 91),(R u37 Z1911 37),Z2799,Z4086⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1190 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z474 12),Z1500,(R u79 Z2412 79),Z3524⟩,⟨(R u32 Z797 32),(R u100 Z1797 100),Z2626,Z3916⟩,⟨Z1029,(R u37 Z1970 37),(R Z2853 u120 120),Z4125⟩⟩,⟨⟨(R Z164 u36 36),(R u57 (R u27 Z1239 27) 57),(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z521 12),(R Z1548 u96 96),Z2439,Z3661⟩,⟨Z901,(R u100 Z1858 100),(R u60 Z2656 60),Z4003⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2033 u36 36),(R u57 Z2926 57),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),(R u121 Z2106 121),(R u121 Z2977 121)⟩,⟨(R u79 Z344 79),Z1337,Z2358,Z3323⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1692 65) 101),Z2547,Z3756⟩,⟨Z943,(R u101 Z1892 101),(R u56 Z2764 56),Z4037⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1157 85),Z2165,Z3129⟩,⟨(R Z429 u137 137),(R u21 Z1456 21),Z2383,Z3491⟩,⟨(R u79 Z762 79),Z1755,Z2590,Z3898⟩,⟨Z992,(R u101 Z1934 101),(R u56 Z2811 56),Z4094⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1195 56),Z2217,Z3198⟩,⟨(R u78 Z491 78),(R u32 Z1511 32),Z2416,Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1801 100),Z2641,Z3983⟩,⟨Z1035,(R u101 Z1987 101),(R u56 Z2862 56),Z4131⟩⟩,⟨⟨Z179,(R u57 (R u27 Z1251 27) 57),(R u37 Z2290 37),Z3246⟩,⟨(R u79 Z551 79),(R u32 (R u27 Z1558 27) 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3668⟩,⟨Z906,(R u100 Z1864 100),(R u60 (R u56 Z2665 56) 60),Z4008⟩,⟨(R u85 Z1066 85),(R u100 Z2048 100),(R u121 Z2930 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1128,Z2126,(R u121 Z2981 121)⟩,⟨Z371,(R u27 Z1352 27),(R u78 Z2365 78),Z3351⟩,⟨(R u79 Z660 79),Z1712,Z2557,Z3814⟩,⟨(R u27 Z954 27),(R u101 Z1898 101),(R u56 Z2768 56),Z4042⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),Z2169,(R u121 Z3143 121)⟩,⟨(R u65 Z446 65),(R u85 Z1475 85),Z2390,Z3500⟩,⟨(R (R u79 Z771 79) u80 80),Z1763,Z2594,Z3905⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1939 101),(R u56 Z2815 56),Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R u56 (R u32 Z1200 32) 56),Z2221,Z3207⟩,⟨(R u78 Z503 78),(R Z1525 u14 14),(R u79 Z2421 79),Z3633⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2645,Z3995⟩,⟨Z1040,(R u101 Z2000 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4135⟩⟩,⟨⟨(R u78 Z284 78),(R Z1282 u91 91),Z2329,Z3261⟩,⟨(R u12 Z567 12),(R u27 Z1571 27),Z2478,Z3691⟩,⟨Z922,(R u100 Z1868 100),(R u100 Z2689 100),Z4016⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2061 u120 120),(R u121 Z2934 121),Z4161⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R Z401 u80 80),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2369,Z3357⟩,⟨(R u78 Z714 78),(R (R Z1734 u33 33) u36 36),(R (R Z2565 u58 58) u178 178),Z3822⟩,⟨Z968,(R u37 Z1906 37),Z2778,Z4048⟩⟩,⟨⟨Z88,Z1180,Z2188,Z3167⟩,⟨(R u12 Z462 12),(R u85 Z1487 85),(R Z2406 u15 15),Z3517⟩,⟨(R (R u79 Z775 79) u80 80),Z1785,(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨Z1020,(R u37 Z1959 37),Z2849,Z4119⟩⟩,⟨⟨(R u12 Z149 12),Z1220,(R u100 Z2254 100),Z3211⟩,⟨Z512,(R u78 Z1543 78),(R u79 Z2427 79),Z3644⟩,⟨Z896,(R u100 Z1850 100),(R u60 Z2649 60),Z3999⟩,⟨(R u21 Z1048 21),(R u56 Z2025 56),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4141⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1609 32),(R Z2485 u80 80),Z3745⟩,⟨Z926,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),Z4024⟩,⟨(R u21 Z1080 21),(R u57 Z2074 57),(R u121 Z2938 121),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1104 85),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨(R u79 Z334 79),Z1331,(R Z2353 u14 14),Z3319⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R Z2511 u33 33),Z3753⟩,⟨Z934,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 (R u85 Z2745 85) 101),Z4029⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1144 21),Z2159,(R u57 Z3112 57)⟩,⟨(R u1 Z408 1),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R u78 Z2374 78),Z3445⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1752 100),Z2586,Z3868⟩,⟨(R Z988 u91 91),(R u37 Z1913 37),(R Z2802 u120 120),Z4088⟩⟩,⟨⟨(R u1 Z103 1),(R u56 (R u32 Z1191 32) 56),Z2198,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z475 12),(R u32 Z1501 32),Z2413,Z3525⟩,⟨Z830,(R u100 Z1798 100),Z2632,Z3917⟩,⟨Z1030,(R u37 Z1972 37),(R Z2854 u120 120),Z4126⟩⟩,⟨⟨Z173,(R u57 Z1242 57),(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1553,Z2444,Z3663⟩,⟨Z902,(R u100 Z1859 100),(R u60 (R u56 Z2658 56) 60),Z4004⟩,⟨(R u85 Z1061 85),(R u100 Z2042 100),(R u57 Z2927 57),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1109 85),(R u121 Z2109 121),(R u121 Z2978 121)⟩,⟨(R u79 Z346 79),Z1338,(R u78 Z2359 78),Z3325⟩,⟨(R u78 Z654 78),(R u101 (R u65 Z1698 65) 101),Z2548,Z3757⟩,⟨(R u27 Z944 27),(R u101 Z1894 101),(R u56 Z2765 56),Z4039⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1158 85),Z2166,(R u121 Z3132 121)⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),Z2385,Z3495⟩,⟨(R u79 Z764 79),Z1756,Z2591,Z3899⟩,⟨Z995,(R u101 Z1936 101),(R u56 Z2812 56),Z4100⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1196 32),Z2218,Z3199⟩,⟨(R u78 Z492 78),(R u32 Z1513 32),(R u79 Z2417 79),Z3604⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,Z2642,Z3984⟩,⟨Z1036,(R u101 Z1996 101),(R u56 Z2863 56),Z4132⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1268 121),(R u101 Z2304 101),Z3258⟩,⟨(R u79 Z556 79),(R u32 (R u27 Z1560 27) 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3670⟩,⟨Z908,(R u100 Z1865 100),(R u100 Z2676 100),Z4013⟩,⟨(R u85 Z1068 85),(R u100 Z2050 100),(R u121 Z2931 121),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,Z2135,(R u121 Z2982 121)⟩,⟨Z392,(R u27 Z1353 27),Z2366,Z3352⟩,⟨(R u78 Z702 78),Z1729,Z2560,Z3816⟩,⟨Z955,(R u101 Z1901 101),(R u56 Z2769 56),Z4043⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),Z2170,(R u121 Z3144 121)⟩,⟨(R u65 Z449 65),(R u85 Z1478 85),Z2394,Z3501⟩,⟨(R (R u79 Z772 79) u80 80),Z1765,Z2600,Z3907⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1941 101),Z2823,Z4116⟩⟩,⟨⟨Z139,(R u56 Z1201 56),Z2222,Z3208⟩,⟨(R u78 Z504 78),(R u78 Z1532 78),(R u79 Z2424 79),Z3635⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,Z2646,Z3996⟩,⟨Z1041,Z2009,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4136⟩⟩,⟨⟨Z285,Z1288,Z2330,Z3262⟩,⟨(R u12 Z570 12),(R u79 Z1595 79),Z2482,Z3696⟩,⟨Z923,(R u100 Z1869 100),(R (R Z2695 u120 120) u124 124),Z4017⟩,⟨Z1076,Z2064,(R u121 Z2935 121),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R Z403 u80 80),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u78 Z2370 78),Z3359⟩,⟨(R u78 Z715 78),(R (R Z1735 u33 33) u36 36),(R (R Z2566 u58 58) u178 178),Z3823⟩,⟨Z969,(R u37 Z1907 37),Z2796,Z4049⟩⟩,⟨⟨(R u1 Z90 1),Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3168⟩,⟨(R u12 Z463 12),(R u85 Z1488 85),(R Z2408 u15 15),Z3519⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R Z1787 u33 33) u36 36),(R (R Z2616 u59 59) u179 179),Z3911⟩,⟨Z1022,(R u37 Z1960 37),Z2850,Z4122⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1230 u96 96) u120 120),(R u100 Z2260 100),Z3227⟩,⟨(R u27 (R u12 Z515 12) 27),Z1544,(R u79 Z2428 79),Z3645⟩,⟨Z897,(R u100 Z1852 100),Z2651,Z4000⟩,⟨(R u21 Z1050 21),Z2026,(R u57 Z2923 57),Z4142⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2341,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1614 32),(R Z2486 u80 80),Z3746⟩,⟨Z927,(R u37 Z1876 37),(R u37 (R u21 Z2719 21) 37),Z4025⟩,⟨(R u21 Z1081 21),(R u57 Z2076 57),(R u121 Z2939 121),(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1106 85),(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨(R u79 Z335 79),Z1335,(R Z2354 u14 14),Z3321⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3754⟩,⟨Z936,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z4032⟩⟩,⟨⟨(R u1 Z45 1),(R Z1154 u151 151),Z2162,(R u57 Z3117 57)⟩,⟨(R u1 Z414 1),(R u21 Z1449 21),(R u78 Z2375 78),Z3449⟩,⟨(R u78 Z722 78),(R u100 Z1753 100),Z2588,Z3870⟩,⟨Z989,(R u101 Z1932 101),(R Z2803 u120 120),Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R u56 Z1192 56),Z2203,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z479,(R u32 Z1504 32),Z2414,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1799 100),Z2639,Z3981⟩,⟨Z1032,(R u101 Z1985 101),(R Z2855 u120 120),Z4127⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1245 57),(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z528 27),(R u32 (R u27 Z1554 27) 32),Z2450,Z3665⟩,⟨Z903,(R u100 Z1861 100),(R u56 Z2660 56),Z4006⟩,⟨(R u85 Z1064 85),(R u100 Z2044 100),(R u57 Z2928 57),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1111 85),Z2112,(R u121 Z2979 121)⟩,⟨(R Z349 u69 69),Z1339,Z2361,Z3327⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1703 65) 101),Z2551,Z3773⟩,⟨(R u27 Z945 27),(R u101 Z1895 101),(R u56 Z2766 56),Z4040⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),Z2167,(R u121 Z3137 121)⟩,⟨(R u65 Z437 65),(R u21 Z1462 21),Z2387,Z3496⟩,⟨(R u79 Z767 79),Z1757,Z2592,Z3900⟩,⟨Z1001,(R u101 Z1937 101),(R u56 Z2813 56),Z4102⟩⟩,⟨⟨(R u65 Z127 65),(R u56 (R u32 Z1197 32) 56),Z2219,Z3205⟩,⟨Z495,(R u32 Z1515 32),(R u79 Z2418 79),Z3613⟩,⟨(R u85 (R u65 Z862 65) 85),Z1809,Z2643,Z3990⟩,⟨Z1038,(R u101 Z1997 101),(R u56 Z2869 56),Z4133⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1271 121),(R u101 Z2311 101),Z3259⟩,⟨(R (R Z562 u76 76) u91 91),(R u32 Z1562 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3689⟩,⟨Z920,(R u100 Z1866 100),Z2677,Z4014⟩,⟨(R u85 Z1069 85),Z2052,(R u121 Z2932 121),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2998 u124 124)⟩,⟨Z395,(R u27 Z1355 27),Z2367,Z3353⟩,⟨(R u78 Z705 78),Z1730,(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨(R u27 Z956 27),(R u101 (R Z1904 u69 69) 101),Z2770,Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),Z2181,(R u121 Z3150 121)⟩,⟨Z455,(R u85 Z1482 85),Z2399,Z3505⟩,⟨(R (R u79 Z773 79) u80 80),Z1782,Z2610,Z3908⟩,⟨(R (R Z1015 u28 28) u148 148),Z1957,Z2824,Z4117⟩⟩,⟨⟨Z141,(R u56 (R u32 Z1202 32) 56),Z2250,Z3209⟩,⟨Z505,Z1533,Z2425,Z3639⟩,⟨Z883,(R u100 Z1846 100),Z2647,Z3997⟩,⟨(R u21 Z1044 21),Z2011,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4139⟩⟩,⟨⟨(R u78 Z287 78),Z1305,Z2332,Z3263⟩,⟨(R u12 Z576 12),(R u79 Z1599 79),(R Z2483 u80 80),Z3703⟩,⟨Z924,(R u100 Z1870 100),Z2700,Z4021⟩,⟨(R u21 Z1077 21),(R u57 Z2067 57),(R u121 Z2936 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1141 21),Z2152,Z3105⟩,⟨(R Z404 u80 80),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u78 Z2371 78),Z3412⟩,⟨(R u78 Z717 78),(R u100 Z1749 100),(R (R Z2567 u58 58) u178 178),Z3824⟩,⟨Z972,(R u37 Z1908 37),Z2797,Z4082⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1187 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178⟩,⟨Z469,(R u85 Z1490 85),Z2409,Z3521⟩,⟨(R u12 Z795 12),(R (R Z1788 u33 33) u36 36),(R (R Z2618 u59 59) u179 179),Z3912⟩,⟨Z1026,(R u37 Z1961 37),Z2851,Z4123⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1232 u96 96) u120 120),(R (R Z2272 u76 76) u124 124),Z3231⟩,⟨(R u12 Z516 12),(R u78 Z1545 78),Z2435,Z3649⟩,⟨Z898,(R u100 Z1854 100),(R u60 (R u56 Z2652 56) 60),Z4001⟩,⟨(R u21 Z1052 21),(R u56 Z2027 56),(R u57 Z2924 57),Z4143⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2343,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1620 32),(R Z2487 u80 80),Z3747⟩,⟨Z929,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z4026⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u121 Z2940 121),(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
