import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s2719864 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148048020) (lf 59380406698052) (lf 139650191573046)) (node (lf 7674638256168252833928) (lf 106115691421873) (lf 62129789599792) (lf 7674638256168252833928)) (node (lf 279240770828025870) (lf 15906480325) (lf 3195179) (lf 279240770828025870)) (node (lf 1532077) (lf 6376087635) (lf 105563585773596) (lf 1532077))) (node (node (lf 1089541) (lf 1548349) (lf 56631426072614) (lf 15302418532)) (node (lf 12147925139) (lf 6778560517) (lf 2089143) (lf 12147925139)) (node (lf 6510092321) (lf 14966989007) (lf 3227975) (lf 6510092321)) (node (lf 15906218149) (lf 14832853149) (lf 548899) (lf 15906218149))) (node (node (lf 4764917767) (lf 106115557138605) (lf 1941613) (lf 139652339056726)) (node (lf 47832446984211) (lf 1035941177349128326) (lf 2089087) (lf 47832446984211)) (node (lf 10773348923200854310916) (lf 7583965201) (lf 3318163) (lf 10773348923200854310916)) (node (lf 62125695688721) (lf 6376087639) (lf 1376323) (lf 62125695688721))) (node (node (lf 92918464454789) (lf 4228309039) (lf 69826438291535) (lf 16107044971)) (node (lf 1269787) (lf 1925325) (lf 3227907) (lf 1269787)) (node (lf 100616656707719) (lf 14497120404) (lf 100065222246416) (lf 100616656707719)) (node (lf 132504104607889) (lf 53332488618016) (lf 125356405981236) (lf 132504104607889)))) (node (node (node (lf 548883) (lf 34638307581975) (lf 128108474179749) (lf 123158187999296)) (node (lf 5570207763) (lf 9445602264933595480224) (lf 8892402629997261095088) (lf 5570207763)) (node (lf 270365) (lf 15906480269) (lf 3178801) (lf 270365)) (node (lf 1417261) (lf 14967070875) (lf 123155772080156) (lf 1417261))) (node (node (lf 2483200005) (lf 4094124061) (lf 128108608659625) (lf 1925187)) (node (lf 810733704834072708) (lf 15369543813) (lf 1040507) (lf 810733704834072708)) (node (lf 123708011454609) (lf 16040845519) (lf 3195211) (lf 123708011454609)) (node (lf 1433647) (lf 14832738461) (lf 14362632278) (lf 1433647))) (node (node (lf 13355786375) (lf 35738356244535) (lf 7584194605) (lf 15772418144)) (node (lf 47832446984199) (lf 5436383241) (lf 69827176415294) (lf 47832446984199)) (node (lf 125906229469349) (lf 123709085573265) (lf 3309933) (lf 125906229469349)) (node (lf 11216124826914795126800) (lf 8523604055) (lf 15302197348) (lf 11216124826914795126800))) (node (node (lf 112710479126669) (lf 106115691405495) (lf 110621361574202983892762670) (lf 139654083887216)) (node (lf 119857237680274) (lf 1925339) (lf 3326211) (lf 119857237680274)) (node (lf 128104984289445) (lf 52232641470535) (lf 117657408552976) (lf 128104984289445)) (node (lf 3959873587) (lf 123709890961617) (lf 131953475846196) (lf 3959873587)))) (node (node (node (lf 1335429) (lf 34088551759894) (lf 127558718357668) (lf 15772155968)) (node (lf 1220629) (lf 565315) (lf 1007699) (lf 1220629)) (node (lf 794657) (lf 7449747535) (lf 3227955) (lf 794657)) (node (lf 4094009381) (lf 53332555816989) (lf 15771861020) (lf 4094009381))) (node (node (lf 13221601413) (lf 4362575917) (lf 131957033582760) (lf 17046683715)) (node (lf 5838659603) (lf 6912860231) (lf 8523833403) (lf 5838659603)) (node (lf 417827) (lf 7583965263) (lf 3342667) (lf 417827)) (node (lf 4228243495) (lf 6510338139) (lf 15436374118) (lf 4228243495))) (node (node (lf 13356032135) (lf 4362592311) (lf 1080994218401956012) (lf 15301697636)) (node (lf 2214780949) (lf 5369266184) (lf 141304358904001) (lf 2214780949)) (node (lf 1368103) (lf 132506252353681) (lf 3342703) (lf 1368103)) (node (lf 132504104607919) (lf 123710025162959) (lf 16107503728) (lf 132504104607919))) (node (node (lf 9961593105863934074886) (lf 140200686117039) (lf 140203773452495) (lf 9961593105863934074886)) (node (lf 33537319477275) (lf 6241787981) (lf 3178789) (lf 33537319477275)) (node (lf 1044928033423917192) (lf 47834259308566) (lf 9664552976) (lf 1044928033423917192)) (node (lf 33538661720085) (lf 9445746397716005191840) (lf 13087719478) (lf 33538661720085)))) (node (node (node (lf 1597575) (lf 8254890043) (lf 56631493189671) (lf 14362894422)) (node (lf 3557007381) (lf 1614019) (lf 679987) (lf 3557007381)) (node (lf 4362346525) (lf 7449862223) (lf 3178821) (lf 4362346525)) (node (lf 12685025453) (lf 6510321693) (lf 12080930868) (lf 12685025453))) (node (node (lf 1105927) (lf 4094009373) (lf 876643) (lf 126458199326806)) (node (lf 3691175943) (lf 56630687948871) (lf 8188166204) (lf 3691175943)) (node (lf 1351717) (lf 62128917192781) (lf 3178845) (lf 1351717)) (node (lf 12819226791) (lf 69825498701903) (lf 17046986878) (lf 12819226791))) (node (node (lf 1140924421) (lf 8523358271) (lf 62129856897103) (lf 15435915366)) (node (lf 2147663892) (lf 12175328519692063703106) (lf 141304291655872) (lf 2147663892)) (node (lf 10847144907794593103878) (lf 12470404365078690807826) (lf 85771570872336) (lf 10847144907794593103878)) (node (lf 132504104607917) (lf 53332555735073) (lf 12080144436) (lf 132504104607917))) (node (node (lf 6493974569610265067656) (lf 35738289143856) (lf 62129856946225) (lf 6493974569610265067656)) (node (lf 4228128791) (lf 7315628109) (lf 3227943) (lf 4228128791)) (node (lf 483373) (lf 15034163414) (lf 10940022812) (lf 483373)) (node (lf 32988905898004) (lf 6913040483) (lf 126456051843126) (lf 32988905898004))))) (node (node (node (node (lf 548869) (lf 103366241058964) (lf 59380406698020) (lf 12885450816)) (node (lf 1204243) (lf 869299194305052832) (lf 62129655382064) (lf 1204243)) (node (lf 423355958903881742) (lf 13758931085) (lf 3244331) (lf 423355958903881742)) (node (lf 1925295) (lf 4501428942933745877018) (lf 10469531676) (lf 1925295))) (node (node (lf 1409359877) (lf 35738222026805) (lf 60480052314150) (lf 15435874371)) (node (lf 10537312389) (lf 11953940561512599404548) (lf 1892567) (lf 10537312389)) (node (lf 106113677893777) (lf 16040730831) (lf 3293511) (lf 106113677893777)) (node (lf 12684992653) (lf 15101305037) (lf 1335363) (lf 12684992653))) (node (node (lf 4765048839) (lf 106115557138589) (lf 7584194661) (lf 125359358771296)) (node (lf 3691175943) (lf 5436399685) (lf 69826438225983) (lf 3691175943)) (node (lf 99517413531813) (lf 62128917192721) (lf 3228003) (lf 99517413531813)) (node (lf 62126769446957) (lf 8523604059) (lf 1597608) (lf 62126769446957))) (node (node (lf 79174032212100) (lf 69823216672815) (lf 69826438291503) (lf 16108052592)) (node (lf 6107144219) (lf 1695939) (lf 3252619) (lf 6107144219)) (node (lf 127005875314855) (lf 14765555860) (lf 105562780467216) (lf 127005875314855)) (node (lf 3691421747) (lf 123710025212113) (lf 126455917625396) (lf 3691421747)))) (node (node (node (lf 9518817198302440767492) (lf 34088551858214) (lf 130307497435301) (lf 125357211287616)) (node (lf 5570224147) (lf 1153027620231053472) (lf 9445818464107209818288) (lf 5570224147)) (node (lf 4362346525) (lf 1695823) (lf 3211569) (lf 4362346525)) (node (lf 3288703013) (lf 122060556427418) (lf 125354795368476) (lf 3288703013))) (node (node (lf 4630683653) (lf 35738221977645) (lf 132506789404841) (lf 1597547)) (node (lf 1237015) (lf 1026932878448541828) (lf 1007707) (lf 1237015)) (node (lf 105563922071696) (lf 16040714383) (lf 3244363) (lf 105563922071696)) (node (lf 3288719399) (lf 1826911) (lf 15033720928) (lf 3288719399))) (node (node (lf 10134610055) (lf 4362592315) (lf 7315693645) (lf 131956428636256)) (node (lf 118209782145171) (lf 5369282628) (lf 69826371108926) (lf 118209782145171)) (node (lf 125906229436549) (lf 132506252353741) (lf 3211631) (lf 125906229436549)) (node (lf 106114751783081) (lf 8523604047) (lf 15436415078) (lf 106114751783081))) (node (node (lf 918828891648401540) (lf 140200686117051) (lf 140203907735783) (lf 918828891648401540)) (node (lf 119859250954395) (lf 1053962173398220994) (lf 3350935) (lf 119859250954395)) (node (lf 792726454291169416) (lf 52232641470487) (lf 123154966773776) (lf 792726454291169416)) (node (lf 3691405331) (lf 141302345441489) (lf 139650057355316) (lf 3691405331)))) (node (node (node (lf 1597573) (lf 104465886920854) (lf 129757741613220) (lf 131954281152576)) (node (lf 1946329107) (lf 581699) (lf 1007667) (lf 1946329107)) (node (lf 4362346513) (lf 6375989319) (lf 3277107) (lf 4362346513)) (node (lf 7315234853) (lf 6241869853) (lf 131951865233436) (lf 7315234853))) (node (node (lf 11074183301) (lf 4362575901) (lf 1925227) (lf 17047249022)) (node (lf 188423) (lf 6912925767) (lf 8255283293) (lf 188423)) (node (lf 811043) (lf 62128917192783) (lf 3178833) (lf 811043)) (node (lf 7449468967) (lf 53332690001999) (lf 1335403) (lf 7449468967))) (node (node (lf 1122313) (lf 69823350956087) (lf 1067481769849749676) (lf 15772450916)) (node (lf 1543675913) (lf 630851) (lf 141304358772929) (lf 1543675913)) (node (lf 56628540203047) (lf 1008921229322190992) (lf 3252619) (lf 56628540203047)) (node (lf 132503030849681) (lf 140202833862871) (lf 17047027838) (lf 132503030849681))) (node (node (lf 113809185431687) (lf 1144019321196298414) (lf 9372022478413690945710) (lf 113809185431687)) (node (lf 51131384602653) (lf 7315529805) (lf 3227941) (lf 51131384602653)) (node (lf 1044931881915957384) (lf 51682885550102) (lf 15771762704) (lf 1044931881915957384)) (node (lf 32988906012708) (lf 9445746397716005126304) (lf 117659958689846) (lf 32988906012708)))) (node (node (node (lf 1335443) (lf 12819341499) (lf 61029808136231) (lf 15033172035)) (node (lf 3556941829) (lf 1630403) (lf 67076786634802) (lf 3556941829)) (node (lf 6509830173) (lf 7449731087) (lf 3227973) (lf 6509830173)) (node (lf 15906250925) (lf 6241755165) (lf 12214255651) (lf 15906250925))) (node (node (lf 2617319431) (lf 95507501207548606221221916) (lf 1007723) (lf 14362173526)) (node (lf 5838659591) (lf 56630687883271) (lf 8188035132) (lf 5838659591)) (node (lf 55528894341157) (lf 53331750395921) (lf 3244381) (lf 55528894341157)) (node (lf 16040452239) (lf 6510338127) (lf 12080971828) (lf 16040452239))) (node (node (lf 73733) (lf 4228341815) (lf 62129856897071) (lf 15772467302)) (node (lf 1476558856) (lf 1695949) (lf 3162371) (lf 1476558856)) (node (lf 100617059377319) (lf 14832836805) (lf 10939924496) (lf 100617059377319)) (node (lf 106114751733905) (lf 53332622934096) (lf 13087703092) (lf 106114751733905))) (node (node (lf 7674566190327676371080) (lf 35738289143840) (lf 62129856716849) (lf 7674566190327676371080)) (node (lf 6375612439) (lf 14027432133) (lf 3309863) (lf 6375612439)) (node (lf 10994736881380318609442) (lf 1794139) (lf 11275567132) (lf 10994736881380318609442)) (node (lf 103366241058964) (lf 106993846205060452603936802) (lf 12214689846) (lf 103366241058964))))) (node (node (node (node (lf 155655) (lf 1499191) (lf 55531914428452) (lf 13087801408)) (node (lf 1543675923) (lf 1153027620231151792) (lf 9445818464107210014928) (lf 1543675923)) (node (lf 423372451980984342) (lf 15906611405) (lf 3309867) (lf 423372451980984342)) (node (lf 1925307) (lf 14967087323) (lf 13087506460) (lf 1925307))) (node (node (lf 2483101701) (lf 4362575931) (lf 1071984270166769830) (lf 15436636262)) (node (lf 12147990677) (lf 15369609413) (lf 1892535) (lf 12147990677)) (node (lf 123705863938193) (lf 14027448463) (lf 3342663) (lf 123705863938193)) (node (lf 15906349229) (lf 15101304989) (lf 1597603) (lf 15906349229))) (node (node (lf 10134560903) (lf 106115557073053) (lf 62129722662989) (lf 126458870415456)) (node (lf 5838659591) (lf 4765294601) (lf 69827176546398) (lf 5838659591)) (node (lf 125905692598437) (lf 101553901350691461298487312) (lf 3178861) (lf 125905692598437)) (node (lf 62126769446929) (lf 69825364418639) (lf 14362673238) (lf 62126769446929))) (node (node (lf 86321394720901) (lf 8523341879) (lf 110620845065368920025317422) (lf 17046683755)) (node (lf 120409073885339) (lf 1925327) (lf 3260675) (lf 120409073885339)) (node (lf 8486322024707295297670) (lf 120960776175764) (lf 9664225296) (lf 8486322024707295297670)) (node (lf 3959857203) (lf 123710025179345) (lf 12080472116) (lf 3959857203)))) (node (node (node (lf 1106053) (lf 34088551858198) (lf 129757943210180) (lf 126456722931776)) (node (lf 10134659219) (lf 1153027620096835744) (lf 9445818464106941382832) (lf 10134659219)) (node (lf 270353) (lf 5436465223) (lf 3244337) (lf 270353)) (node (lf 4094042157) (lf 1810525) (lf 126454307012636) (lf 4094042157))) (node (node (lf 4630814725) (lf 35738221977629) (lf 132506789388457) (lf 16107044931)) (node (lf 188435) (lf 1630279) (lf 1007675) (lf 188435)) (node (lf 303139) (lf 1712209) (lf 3260747) (lf 303139)) (node (lf 4228259887) (lf 53332690034775) (lf 15302156388) (lf 4228259887))) (node (node (lf 11208351879) (lf 69823350956091) (lf 7315693613) (lf 139653010145376)) (node (lf 118209782145159) (lf 4698177544) (lf 1153061708313116862) (lf 118209782145159)) (node (lf 6641602578041397330052) (lf 123709085556881) (lf 3244399) (lf 6641602578041397330052)) (node (lf 132503030849705) (lf 123710025195735) (lf 1376363) (lf 132503030849705))) (node (node (lf 918828892453707908) (lf 106115691372719) (lf 140203907735759) (lf 918828892453707908)) (node (lf 119859250946194) (lf 1679437) (lf 3211535) (lf 119859250946194)) (node (lf 1044931881915957412) (lf 51682885648454) (lf 125353990062096) (lf 1044931881915957412)) (node (lf 92484965266054652776169490) (lf 9445746397716005191888) (lf 105565330604086) (lf 92484965266054652776169490)))) (node (node (node (lf 1204359) (lf 4228358203) (lf 1892455) (lf 139650862661696)) (node (lf 3556941843) (lf 680003) (lf 811091) (lf 3556941843)) (node (lf 6510092321) (lf 7449731143) (lf 3178813) (lf 6510092321)) (node (lf 7315365933) (lf 6510321741) (lf 139648446742556) (lf 7315365933))) (node (node (lf 13221666949) (lf 4094074925) (lf 893035) (lf 123159664394326)) (node (lf 450583) (lf 5839052807) (lf 7315628093) (lf 450583)) (node (lf 1351843) (lf 6510223437) (lf 3293521) (lf 1351843)) (node (lf 7449600047) (lf 69825498701911) (lf 1925283) (lf 7449600047))) (node (node (lf 1140924423) (lf 4362592303) (lf 1957999) (lf 131956697071716)) (node (lf 2214764553) (lf 647235) (lf 141303419248833) (lf 2214764553)) (node (lf 56628540137479) (lf 6107619411) (lf 3187075) (lf 56628540137479)) (node (lf 106114751766697) (lf 140202833862863) (lf 100067638165556) (lf 106114751766697))) (node (node (lf 113261375774854) (lf 1581121) (lf 1974385) (lf 113261375774854)) (node (lf 6936696433977169445004) (lf 6241755205) (lf 3309861) (lf 6936696433977169445004)) (node (lf 1044931881915941000) (lf 999917878962077846) (lf 131951059927056) (lf 1044931881915941000)) (node (lf 32988906012692) (lf 9445746397715736690848) (lf 123157516910646) (lf 32988906012692)))) (node (node (node (lf 1597587) (lf 12685107355) (lf 60480052543558) (lf 15033983072)) (node (lf 10182836931262867980292) (lf 1613893) (lf 2089191) (lf 10182836931262867980292)) (node (lf 4362346513) (lf 4058707078566841466894) (lf 3293509) (lf 4362346513)) (node (lf 12684992677) (lf 12839366271999406604316) (lf 12215148598) (lf 12684992677))) (node (node (lf 4764803079) (lf 106115557187765) (lf 1941739) (lf 15772336214)) (node (lf 5838921751) (lf 98531217821735768159698950) (lf 67077457805372) (lf 5838921751)) (node (lf 55528894275589) (lf 7584096337) (lf 3277149) (lf 55528894275589)) (node (lf 1450033) (lf 8523620447) (lf 12215189558) (lf 1450033))) (node (node (lf 139273) (lf 69823216705591) (lf 69826572574799) (lf 131956831289446)) (node (lf 2147663880) (lf 1679555) (lf 3187075) (lf 2147663880)) (node (lf 96218610196615) (lf 14765719748) (lf 11275468816) (lf 96218610196615)) (node (lf 132504104607913) (lf 53332622934048) (lf 117659824472116) (lf 132504104607913))) (node (node (lf 7674638247921714299016) (lf 35738289045536) (lf 62129789829200) (lf 7674638247921714299016)) (node (lf 6375858209) (lf 14832771277) (lf 3326247) (lf 6375858209)) (node (lf 1433773) (lf 6376104027) (lf 98966515908636) (lf 1433773)) (node (lf 12617949348) (lf 1876069) (lf 15772074038) (lf 12617949348))))) (node (node (node (node (lf 548871) (lf 34638307680279) (lf 59380406452260) (lf 117660629778496)) (node (lf 1812111379) (lf 1153027620231151776) (lf 9445818464107210014896) (lf 1812111379)) (node (lf 1318945) (lf 14832738445) (lf 3326251) (lf 1318945)) (node (lf 1053944579064430754) (lf 14832853147) (lf 117658213859356) (lf 1053944579064430754))) (node (node (lf 4630585349) (lf 4094124085) (lf 132506789404901) (lf 876611)) (node (lf 12147925125) (lf 13758931077) (lf 1761463) (lf 12147925125)) (node (lf 123708011454621) (lf 16040714439) (lf 3162443) (lf 123708011454621)) (node (lf 15906218125) (lf 123709890863261) (lf 14362001443) (lf 15906218125))) (node (node (lf 11208302727) (lf 1564735) (lf 7584194637) (lf 15033262176)) (node (lf 5838921751) (lf 5436399625) (lf 69827176546366) (lf 5838921751)) (node (lf 99517145063557) (lf 132506252353743) (lf 3244397) (lf 99517145063557)) (node (lf 11215908654132681342992) (lf 6376054863) (lf 15033761888) (lf 11215908654132681342992))) (node (node (lf 95118293082253) (lf 8523341871) (lf 110621361578709332567638062) (lf 17047576702)) (node (lf 102265051635858) (lf 1794243) (lf 3293443) (lf 102265051635858)) (node (lf 97318121824421) (lf 1761367) (lf 13087408144) (lf 97318121824421)) (node (lf 3557187603) (lf 141302345490641) (lf 15772057652) (lf 3557187603)))) (node (node (node (lf 1204357) (lf 30239925518358) (lf 129757943210148) (lf 12885778496)) (node (lf 10403111059) (lf 1597507) (lf 1007715) (lf 10403111059)) (node (lf 532513) (lf 6376005711) (lf 3326257) (lf 532513)) (node (lf 7315267629) (lf 6510321755) (lf 10469859356) (lf 7315267629))) (node (node (lf 13221568645) (lf 4362575925) (lf 131957033582820) (lf 16107724912)) (node (lf 3691175955) (lf 5839118407) (lf 8523833435) (lf 3691175955)) (node (lf 319523) (lf 6510223439) (lf 3293515) (lf 319523)) (node (lf 7449485359) (lf 69825498701915) (lf 15435874339) (lf 7449485359))) (node (node (lf 11208417415) (lf 35738356211759) (lf 110016382146554406048989228) (lf 126459138850916)) (node (lf 117657878806662) (lf 5369282568) (lf 141304358904033) (lf 117657878806662)) (node (lf 8412526040113556504708) (lf 132505178579089) (lf 3285391) (lf 8412526040113556504708)) (node (lf 106114751783057) (lf 140202833862875) (lf 1925288) (lf 106114751783057))) (node (node (lf 1171471) (lf 140200686117047) (lf 140203907735727) (lf 1171471)) (node (lf 1286173) (lf 5436448837) (lf 3277077) (lf 1286173)) (node (lf 8560081976655523119240) (lf 51682885648406) (lf 126453501706256) (lf 8560081976655523119240)) (node (lf 1482805) (lf 8302034753247350751392) (lf 12214362166) (lf 1482805)))) (node (node (node (lf 1335431) (lf 4094124083) (lf 61029808365639) (lf 14362001475)) (node (lf 1946329093) (lf 811075) (lf 811059) (lf 1946329093)) (node (lf 2214830097) (lf 5302181903) (lf 3350935) (lf 2214830097)) (node (lf 11879686309) (lf 53332555702301) (lf 1376419) (lf 11879686309))) (node (node (lf 13221798021) (lf 4094074909) (lf 909419) (lf 125358687682646)) (node (lf 712727) (lf 6912794631) (lf 8188166236) (lf 712727)) (node (lf 1368227) (lf 7583965261) (lf 3277139) (lf 1368227)) (node (lf 12819243183) (lf 6510338135) (lf 16107462768) (lf 12819243183))) (node (node (lf 73735) (lf 69823350956079) (lf 69826572574823) (lf 139653278580836)) (node (lf 17593662603272) (lf 745539) (lf 141304291786976) (lf 17593662603272)) (node (lf 10846928735012479320070) (lf 5839151123) (lf 3219847) (lf 10846928735012479320070)) (node (lf 106114751766673) (lf 1843297) (lf 105565196386356) (lf 106114751766673))) (node (node (lf 26939175854089) (lf 35738356260897) (lf 62129856946257) (lf 26939175854089)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 3211559) (lf 8117414157133615890572)) (node (lf 385069) (lf 15101272279) (lf 139647641436176) (lf 385069)) (node (lf 29140413874196) (lf 9445746396616225063072) (lf 125356540198966) (lf 29140413874196)))) (node (node (node (lf 873787397950718084) (lf 12819325083) (lf 60480052543526) (lf 15301640259)) (node (lf 10537312403) (lf 6778626117) (lf 2089175) (lf 10537312403)) (node (lf 6509830161) (lf 14027448519) (lf 3342661) (lf 6509830161)) (node (lf 11611185293) (lf 15101305051) (lf 12886237248) (lf 11611185293))) (node (node (lf 2617434119) (lf 106115557187741) (lf 1958123) (lf 131955757547606)) (node (lf 5838659603) (lf 118211393151111) (lf 7248511036) (lf 5838659603)) (node (lf 10773132750418740527108) (lf 6510223377) (lf 3293533) (lf 10773132750418740527108)) (node (lf 62126769446959) (lf 69825364451415) (lf 12886278208) (lf 62126769446959))) (node (node (lf 92918464454791) (lf 8523341883) (lf 69826572574767) (lf 139653412798566)) (node (lf 2147647496) (lf 1794253) (lf 3195139) (lf 2147647496)) (node (lf 127005338443943) (lf 14765719700) (lf 98965710602256) (lf 127005338443943)) (node (lf 132503030800529) (lf 53332622835744) (lf 123157382692916) (lf 132503030800529))) (node (node (lf 7674638256168252850312) (lf 35738154827808) (lf 62129789829168) (lf 7674638256168252850312)) (node (lf 6375858199) (lf 14832738501) (lf 3162411) (lf 6375858199)) (node (lf 1417379) (lf 6241869907) (lf 100066027552796) (lf 1417379)) (node (lf 12617949332) (lf 59930162520101) (lf 131953610063926) (lf 12617949332))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ae085825104f5 0x1322336c2b306d9 0x19c6132866f8952 0x19ce0ce819f01e9) (w 0x9ae1358271030d 0xfda33ac4910991 0xc0c035467789a6 0x19e61db837280d7)) (q (w 0x19ee2108497041d 0xf7233ec3bd0ce1 0x13c40a0467f872a 0x1a0600584db09ba) (w 0x131a341c0bd01b1 0x124c106468588ae 0xdba344c4c90d0f 0x78c106468b8932))) (q (q (w 0x12ea347c0c70d1b 0x31c1b846918952 0x19e605b86788d27 0x14a234ac3f90839) (w 0x12541b646978aae 0x1a6e25484c48d33 0xdb434ec4910989 0x1a8625484c68d3f)) (q (w 0x50c0a48653030d 0x94c26446a3826a 0x7540c346a58952 0x1aa60f181f68d4f) (w 0x14ba355c1dd0519 0x5ec16c85050a82 0x1abe05081fe8d5b 0xc5e18b831b0d3d)))) (q (q (q (w 0x141a18dc1dd0509 0x1012283c17b09d6 0x115c265469f892e 0x1ace0cb81868d63) (w 0x132235ac15b0425 0x14140bd46b7895e 0x1ae60ee828a8a0b 0x167235dc67506dd)) (q (w 0x8dc25d46bd894e 0xe3425d46bf8732 0xb6434b854a8d83 0xb2a361c4650d2f) (w 0x96413e46c5853a 0x140c2a984e08d8f 0x68422846c98016 0xd8a0d0c40d0822))) (q (q (w 0x78c0f946cb871a 0x1b3e24784028d9b 0x9f2368c3b506d9 0x78c10546d384a6) (w 0x1b5e034807a8dab 0x12da274c4eb09d1 0x9a414344eb8952 0x1b6e11082888db3)) (q (w 0x37236ec33d07c1 0xd0c1ef46df8156 0x138c270800a8687 0x138e283855089c3) (w 0xf82370c2f7096d 0x76c04046e38222 0x1b9e0ed82828dcb 0xb2a364c6c902f5))))) (q (q (q (q (w 0x140c0bd46e9867a 0x1bae24784008a07 0x61a295c52b05b1 0x2d406c46ed847a) (w 0x1bc602e855c8ddf 0x1322379c0b50421 0x136c00546f58926 0x99437944db89ba)) (q (w 0x1bde08d83dc89bb 0x36237cc0b5041d 0x93427146fb8122 0x131426481b508ca) (w 0x1bf602d80de89c7 0x190237fc1e3041d 0x12641074701876e 0xaa4208470386e2))) (q (q (w 0x1c1e04d80de8e0b 0x7d4384c4930975 0x1c3604883628e17 0x12e2387c443096d) (w 0x1602388c449046a 0x9043764713846e 0x1c561de83dc8ddb 0x9fa38bc22f04fd)) (q (w 0x132238cc2330232 0xdca38dc3c904b2 0x107238ec2b30792 0x1bb238fc371092a) (w 0x1c861458287039e 0xa1c14681d704d5 0x1c961a082ce8e47 0x33a393c4570989)))) (q (q (q (w 0x61a007c00f001a 0x7ea067c23f048a 0x118c356423f8272 0x1254210472988c2) (w 0x1cb61e486708e57 0xa2c146826d019d 0x61c06786d88e5f 0x1b6639781d903a2)) (q (w 0x1cc61a383d107e9 0x19ba399c4430971 0x7640c34735848e 0xa1c146826904da) (w 0x1ce615983728e6f 0x101239dc269030d 0xf24337473d853a 0x1ace0db86b28e7f))) (q (q (w 0x2a3a0c34105a1 0xf4c1ba44e989d2 0x7460e886ec8e87 0x91c135873f0c01) (w 0xa2c13686ec8e8b 0xacc2114747851a 0x1d2e0a582008e93 0x11fa3a6c3f9083d)) (q (w 0x88411f474f88ae 0x1d461a08482847f 0x10823a9c3510101 0x1d5e159875587f2) (w 0x15fa38dc4a90e35 0x74439b47598466 0x76414641d18e8e 0xc403541d98482)))))) (q (q (q (q (q (w 0x11ce21f847280d7 0xaaa14dc29b0581 0x4dc0b242ab8532 0xb0621e845082cb) (w 0x532228c43d08a5 0x4d40a7414d826a 0x114e09a86b2829f 0x55a227c435089d)) (q (w 0x4bc0ac4157825e 0x7b609881ec82b3 0xa8a1acc29506b1 0xa4c15e42a38522) (w 0x4fe096813e857b 0x11a2233c43708cd 0x10dc2324469886e 0xfee21c83fa88cb))) (q (q (w 0x1c720a0c12d0281 0xf1418b46b3816e 0x1c7621b8728862f 0x1a02394c5fd0e89) (w 0x139c005412d825a 0x137e26f800a89cf 0x5ea005c4e50015 0x14040bd44e589fe)) (q (w 0x13fe28881ec82f7 0xb620f6c51303d9 0x14a416c45018a4e 0x144e29682d88a23) (w 0xb62293c52f05b1 0x14dc1ac42d98a62 0xfee2a183fa86b3 0x1402272c55509c9)))) (q (q (q (w 0x155c26f45018aaa 0x5ee2ab817a89bf 0x13ca288c5570a21 0x154c27c44f38aa6) (w 0x146e2a9851a89f3 0x13fa290c5530a41 0x154c1fd44ff8aa6 0x2e2a7800a87f7)) (q (w 0x1472289c54f0a25 0x1504291451d8a82 0x14a62a085348a47 0x139a296c5410a7d) (w 0x150429344e78a82 0x13f628b84fc8a4f 0x7a287c5170a1d 0xa6400f42e385c6))) (q (q (w 0x145e315801e8533 0x7a147c28f003d 0xb9c00f42dd85ba 0x14be2e1801e85cf) (w 0x7a298c621003d 0x18cc00f45358c0a 0x14fe317801e8a6f 0x7a2a0c619003d)) (q (w 0x189400f45438be2 0x154e30e801e8a9f 0x7a2aac5db003d 0x161400f45578ace) (w 0x7600e82ea803f 0xbaa2b3c5a505d5 0x6417540138026 0xbae2da85668033))))) (q (q (q (q (w 0xa3a28bc5b30a2d 0x4cc1fd428f8b46 0x14be2cb852e87f7 0x14d2298c5ad0a61) (w 0x16e429b45358b3e 0x14fe2db853e8a6f 0x150a2a0c5a90a81 0x16c42a745438b3a)) (q (w 0x154e2d585528a9f 0x155a2aac5990aa9 0x15e400f45578ab6 0x156e2ce8728803f) (w 0x1b22209c4410825 0x8322b3c1e703ca 0x7d22c2c251018e 0x96413d45a583c6))) (q (q (w 0x16d622187508b5b 0x178a2e1c22d0b59 0x11ac24345db8566 0xad4270446b8856) (w 0x17c61b7837306ae 0x18161e383c10a4d 0x18662f484570bc5 0x187612c82510c01)) (q (w 0x15f2310c1e30b09 0x19aa312c22f0466 0x75c39d462b8466 0x18be1468287039e) (w 0x12da319c1210db9 0xb42335c403091e 0x4e42024681867a 0x75c0e781868e53)))) (q (q (q (w 0x1cde05784e083af 0xb6235bc3af0d6d 0xf7239dc3330672 0x7a436447458762) (w 0x1584091857e8d93 0x1d6e0f5820c8e8f 0xebc1ee475d815e 0x1d8624c820c8ebf)) (q (w 0x1d7a3b1c00b09dd 0x29c147475f8722 0x24c27347658142 0x1da622b841c8ecf) (w 0x4c00c801d0a69 0x4c00c85368ed7 0xce41f0476d8cce 0x1dc612f84c88edf))) (q (q (w 0x195a3b9c0b301b9 0x10dc23e47758806 0x2e439b4777886a 0x1de605a820c8e6f) (w 0xa5c30f84430801 0x10ec25c477b8522 0x12a4399477d886a 0x8ee28a823a8eff)) (q (w 0x135a10cc21909ca 0x1456146828304de 0x8623c0c09106bd 0x86625f84b70876) (w 0xd8c18180310555 0x12da3c1c0a501ee 0x7a424d47858876 0x1e2625684ba8f0f))))))) (q (q (q (q (q (q (w 0x6bc263478b8452 0x6bc265478d835a 0x1394284478f835a 0x14ce28085328f23) (w 0x1e4e0d681ab0421 0x12fa3c2c4350f09 0x8943c44795831a 0xbbc37584b68f2f)) (q (w 0x1d8c04e47998896 0x10602084208ec7 0x1d360d781ab0e99 0x10723cdc3f90805) (w 0x1023cec3130632 0x2d406e4041807e 0x1436270850c8f3f 0x14aa3d0c3f90801))) (q (q (w 0xbe420347a3865e 0x10dc26247a585ea 0xfe402047a78876 0xf7c18884c48f53) (w 0x63425c47ab8772 0x93413d47ad889a 0x12cc1ff849a8f5f 0x12ce37584b887ff)) (q (w 0xa62375c0850ec5 0x92c13d47b1806e 0xcfc16847b3844a 0x113436787ac8f6b) (w 0x7400c85308f5b 0x63c3ca47b78026 0x1ee61de866e8f2b 0x1ec23ddc0a506c5)))) (q (q (q (w 0xeac1ba47b1826a 0x1daa3dfc0ab0f7b 0xab43de476b8c22 0x1f062a684648f7b) (w 0x1f0e2bb81e10cd1 0x113a3e2c4b1098d 0x11922a4c5270a92 0x8943d747c78aa2)) (q (w 0x4c00c85408f5f 0x1c23e4c63d003a 0xa84166407189da 0x1f2e05281fe89db) (w 0xc3c1ee47cd8486 0x1f4600c87b08f9f 0x1f4e1dc83af0a4d 0x1f561dc83af0a55))) (q (q (w 0x1db6333801d0ed9 0xf823ebc4430905 0xe641ee433b8676 0x1f6e19f83de8fb3) (w 0x126a3eec13503f9 0x29c00f4207840e 0x90c0fd47df814a 0x1f8e0f0828c8fc3)) (q (w 0x15e62bc82430fb9 0x1f7a3f2c4ab096d 0x1743da47df8142 0x1f9e18983de8f6b) (w 0x9443f4c79304f9 0xa7c22584008fd7 0x2d4128820c8fdb 0x1fc618082aa8fdf))))) (q (q (q (q (w 0xb4416580570579 0x1fd63ce83de8fe7 0x7223e7c7cf07c1 0x54c10547918f22) (w 0x55410747f7849e 0x141428184e70e6e 0xc44186841c8ff3 0xb2a3fac7f50ff7)) (q (w 0x152c23347fd855a 0x200611084b28fff 0x200e14982910595 0x1362402c3bb07bd) (w 0x4fa403c3d7093e 0x124425d48098326 0x203611784b89017 0x84a3edc11f0fb5))) (q (q (w 0x12c03a480f8156 0x12ce22184b29023 0x1b0225ec44b0979 0x8bc25946c18442) (w 0x204e19e83de8967 0x116440ac2b10839 0x544395866c902f 0x1ce412380ab0426)) (q (w 0x14ba395c2b30cde 0xf7240cc0a70142 0x1174262481b8222 0x2c405d84e8903b) (w 0x207e29582d90be2 0xabc18bc3170639 0xef42e9431d88ba 0x208e1bb835e9043)))) (q (q (q (w 0x1c923a0c05d0e81 0x1e5413f472580ba 0x54c36447958462 0x1b26108820d0eba) (w 0x209606e805d0ac9 0x1a4a413c107024a 0x114a414c2950526 0x114e1468287043e)) (q (w 0xfc426984a90c61 0x20b608d83e09057 0x9f2417c09901b1 0x20ac24d483184a2) (w 0x185a415c297052a 0x20d61bb88339052 0x20de1c3876506be 0x49c2c180b5105d))) (q (q (w 0x20d40f1882b020e 0xe1c1c488370bb2 0xa4c37448378bde 0x127c31846e98522) (w 0x126c41dc4a91073 0xa540f188290c2e 0x19f441c483d852e 0x186c2f788290c2e)) (q (w 0xa442004837906e 0xcb4401483f852e 0x210e1a883f29083 0x1c2422c443107d) (w 0x404118817b00ee 0x9ec3d9879301ba 0x189c2d082d504fa 0x2d40878251000e)))))) (q (q (q (q (q (w 0x180c03bc0e100e3 0x20de2f788370203 0x18c2423c14903f5 0x160a424c4a907a6) (w 0xa4c1b8484b8c56 0xf54266484d852a 0xa3a236c46d109f 0x21461a3801d0026)) (q (w 0x126a425c3a51095 0xd2c42848538952 0x114e22981fa90a3 0x114c10e824301d5) (w 0x5242e044538c52 0x1354422862c90ab 0x49c10e80ea908b 0x3ae422845303fe))) (q (q (w 0x185c229c83b0975 0x3ac30d83991052 0x7fc11082430b06 0x17bc41b88550c3e) (w 0x832075c7650402 0x50241bc0b5048e 0x8dc0fa484589e6 0x20f42ec48558132)) (q (w 0x17bc08085ef01d6 0x4060f187ee81d7 0x1de241ec34907e9 0xbfc1b0485783c6) (w 0x19f431842ff86be 0x216e117827a90b3 0xa2a428c62910a1 0x99442b485d848e)))) (q (q (q (w 0x2186338863090bf 0x1c9a431c05d01b9 0x1ba40e448658952 0x6340f484e50a12) (w 0x9f413d820d0f26 0x168406e805d04a2 0x142609085ef0c4e 0x21623c9c11f0685)) (q (w 0x180c374862d09a2 0x17bc05a85ef0a12 0xa540f1849a8a13 0x87c1424859852e) (w 0x2162073c0e7043a 0xcfc2b2421d9076 0x18b435588030246 0x87e12186e90b82))) (q (q (w 0x170431681dd01cd 0x8742ec821f0dd2 0x180a073c833002a 0x142407580e700e2) (w 0xfba038c5ef01c2 0x1dc2f740e18696 0x39e22b86a080ef 0xe1c1c4884107dd)) (q (w 0x8740948824843b 0x3a62c180e90212 0xfbc33b83ab10c1 0x3a40938841074a) (w 0x1dc3018015016a 0x17bc07580710c36 0x17bc038861b106a 0x1de05a882680e3))))) (q (q (q (q (w 0x944074c10f04f5 0x87641a85ee81d7 0x1de31580770b05 0x5b410fc04700c5) (w 0x180c0ee812902ea 0x17040a4870500ee 0x1a9431840778bde 0xeac26a84cf0c06)) (q (w 0x21421c4c3ef07ee 0x21041c445098032 0x1de10e85ef00ee 0x1de03b842d0b81) (w 0xd1233bc3d307d9 0xb5427a852900ba 0x64c09f83d705a6 0x10142008803059a))) (q (q (w 0xc14980770c3e 0x11d40f782970522 0x1de31586028007 0x4fe2f7884b0005) (w 0x159405a810710c5 0x17bc09f86030252 0xd1c3148508827f 0x9ac348863085a7)) (q (w 0x1aac0ec828b0442 0x170431485a303ba 0x4fc425860309aa 0xe001838d0bde) (w 0x211a09fc1a70581 0xd7c1c684530442 0x20a43bd86170b82 0xc316821d0bde)))) (q (q (q (w 0xa4414982cc834f 0x5ac026807e83b3 0x210403b812903b6 0x1742e085650292) (w 0x160c3bd81d900a6 0x18b40d38765014a 0xe22001c5ef0006 0x9e2026c34b074e)) (q (w 0x212430b407784a6 0x20ac1d5885906da 0xe940f182950526 0x69c0808602834f) (w 0xc2ec85ef043a 0x180c0e288308203 0x41c09281270aca 0x180a080c5ef0202))) (q (q (w 0x185a0d3c1270fde 0xe2c1d583cd06da 0xb4c03882950526 0x69c02683a50712) (w 0x87400185d903c6 0x136080862d0bde 0x1c619083230999 0x160c080c1e310a9)) (q (w 0x17bc00185d9009a 0xa5c14a88528007 0x69e1a08480809b 0x206a0d2c1a50581) (w 0x8bc0f9421d8756 0x1a603480808523 0x20e430b42d3869e 0x19f42f788290647)))))))) (q (q (q (q (q (q (q (w 0xe2f780030c36 0xe2631385a10f21 0x9ea1d3c3b707b9 0x6cc2334453822a) (w 0x15960a884208a13 0x170a2d0c26f0425 0xa4c3b445c38216 0x14a427d45ef852e)) (q (w 0xa5405b83708a53 0xa355c6170526 0x1aae3558765894e 0x83a3b4c1490401) (w 0x5240fe47918d16 0x1a9e0e586a69007 0x57e0af81cd02e5 0x73617c837d05b1))) (q (q (w 0x209612e82630d59 0x107421081b302ad 0x12dc17a82ca904f 0x832415c447066e) (w 0x20ce05e88318d16 0x7d2417c109105d 0x12a435f45678ace 0x20d611a84ba8d7f)) (q (w 0x12fa41cc8450a05 0x20ee11a81f30326 0x4cc09782b30841 0x42e08580d88267) (w 0x16bc25381330b4d 0x8cc13d4133894a 0x16be13686b48b4f 0x83a34ec69d06dd)))) (q (q (q (w 0x4be05a8131025e 0xd62098c2f70595 0xab43a142f78a26 0x21061d584cc8e87) (w 0xed4262484588aa 0x4bc2cd48478952 0x8f4401412f8266 0x8f608b80de8267)) (q (w 0xe9a2cdc26f0d71 0x4441ef43a78222 0x212619083f68d73 0x208a425c35107e9) (w 0xe941af4851874a 0xfee14b83fa90a7 0x57a09fc309027d 0x10d40e6415f8856))) (q (q (w 0xc260c587ac839b 0x1e6218ec3c50639 0xcc418e479985e2 0x4bc04b8766863b) (w 0x1eb600e87d08ecf 0x210a3e8c13d03ed 0x2c41b84843899e 0x1fe242cc2b306ae)) (q (w 0x83c1068153042a 0xe242864861825e 0xaaa1c4c12f0392 0x143617f80370812) (w 0xfe4433c2b30839 0x21ae05e80da90d3 0xdba3dbc6530f6d 0x1354326486d8162))))) (q (q (q (q (w 0x21c6159837090df 0x125414f84450801 0x3040f5820e888b 0x1c061de870090e7) (w 0x15d243ac49506dd 0x1e6a43bc33d067e 0x16d433148798886 0x110c367873290f7)) (q (w 0x1f663ec85868d9f 0x64009801d0aad 0x21241f8487d8ae6 0xdfc1c083da9093) (w 0x6ac0d9848090ff 0x2076248881c9103 0xdd21c0c38106b1 0xdd2027c04f00a2))) (q (q (w 0x1312024c0450092 0x1a72028c4af077e 0xdba441c0b70792 0x131a442c0b70782) (w 0xf1435648878d0e 0x372444c12f077e 0x138a445c0b7021e 0x4bc38e44e3825e)) (q (w 0x136e09784da8e3b 0x137a005c12f0015 0x4bc27444df825e 0x138609784e089d3) (w 0x1412273c12f09cd 0x4bc2834505825e 0x140e09785028a0f 0x5ea272c12f09c9)))) (q (q (q (w 0x4bc2f8417b825e 0x86609782188be3 0x1d8a356c12f0d59 0x4bc3754763825e) (w 0x1cde09787368dd7 0x1b223fcc12f0ff1 0x4bc40f46c9825e 0x20960978824903f)) (q (w 0x20e22b3c12f0acd 0xcbc356412f825e 0x3a612c80e89073 0x2236356829f0801) (w 0x223e27384fb02b1 0x55a448c4e70a09 0x104273889389f6 0x21c0824895810a))) (q (q (w 0x9643374105810a 0x140c27c8156912f 0x226619e848082af 0x7400980190aa5) (w 0x13a416c489b8c92 0xcbc15782ca913b 0x22860918288913f 0x228e0a982630da9)) (q (w 0x229628085390739 0xa6e251829b06e9 0x7cc0fa80290259 0x1314187847c8053) (w 0x62c2b3412d88ba 0x37c0fc80bb004a 0x4ec0f948a781b2 0xecc1d6852a8277)))))) (q (q (q (q (q (w 0x11960d784649153 0xf24455c0b706dd 0x77443d887c915b 0x7742e7487b83b6) (w 0x1ff2458c663115f 0x5442068425053a 0x1d4422186530416 0xd0421e843f03c6)) (q (w 0x1ff625285fc8417 0x16d43db420b8416 0x91c0de820b0852 0xba417281db10fa) (w 0x173c0ee866305c2 0x10940b485ce8417 0x12640a88693055a 0x10fc05e820d0422))) (q (q (w 0x91c251863d03fa 0x1ff410585e70502 0xb840de887a8417 0x1bea43dc2e905ca) (w 0x5a443e81fb021a 0x215c2f385cf03b6 0x17f405a8281048e 0xb8417282e904de)) (q (w 0xa0607388b083f7 0x199c105865b048e 0x112420141fb83f6 0x5c436481390d46) (w 0x43406e805300b2 0x76c0ee887d0cc6 0x125c2e7815102aa 0x215c3bc82110bce)))) (q (q (q (w 0x60c13785fd016a 0x91c3148433030a 0x196c17082e505d2 0x199a02cc1fb0416) (w 0x196c12380590502 0xf0c38e40598416 0x3720fdc4c70cde 0x1124356420b821a)) (q (w 0x1b2606387388503 0x12841d5863d0bfa 0x1bee21f84cd093e 0x218a458c2270b49) (w 0x128431e85fd017a 0x134c44d811f093e 0xb940ed887d0df6 0x1642e782e105d2))) (q (q (w 0x21f40de81a680b3 0xb8417482e503b6 0x173c0ee866308ae 0xfda02cc0590cce) (w 0xab421241a78252 0x22ce05e87908df7 0x544251863d076a 0xdca45ac43f084a)) (q (w 0x54426e48b7817a 0x37402e887c9173 0xb9417081070252 0x21ec3db48bb85d2) (w 0x11fa43dc5cf0852 0x103245ec6630886 0x59c20748bf887a 0xd0416582ad084a))))) (q (q (q (q (w 0x10f421f88bf053a 0x76c43e80590cb6 0x59e17082e905ca 0x6f40ed85b510f9) (w 0x22bc33181670f6e 0x173c17282e105d2 0x226044849a82cf 0x59a2dac0c106dd)) (q (w 0xb9417082e910f6 0x1b1a02cc0590cb6 0xe941f94167821e 0x194c351840e85d3) (w 0x60e21e81850306 0x2f40c2c7610d25 0x199c396863c8d47 0x179a43dc49d0946))) (q (q (w 0x1ff243ec1fd045e 0x1fdc35647fd90f6 0x12bc17981950ff6 0x12043e28493091e) (w 0x10cc22b86850e9e 0x1ff432d81bd0c52 0x1d3e02c861104a6 0x198c0ef811d0ae5)) (q (w 0x94c03b827d0e9e 0x1f1602c8611037a 0x115c342848f10cd 0x196c2b981df0cc6) (w 0x47413e46858ffa 0x1a1402c8611037a 0x1f142fe84a70c7a 0x1a1602c861104b2)))) (q (q (q (w 0x4e439ec73d06c5 0x128412885fc8f8b 0x184434286670fef 0x77c45e487b80b2) (w 0x47410885730836 0x21ec13e86a3017a 0x1ff432d81bd0306 0x12842fe849f0c7a)) (q (w 0x16430886850cce 0x16431086108ffb 0x18f42fe87fd0bce 0x1a14333849f0942) (w 0x1a1612786ac8c43 0x1ff602c871b0c21 0x21ee0c881950805 0x21f2310c6210b9d))) (q (q (w 0x1fdc0de82790442 0x173c0b480590c22 0x77c2e741698c42 0x1d3c08986630ae6) (w 0x94c0de807704fa 0x16430881690cce 0x1de21685ce80b3 0x164089c4a70bf9)) (q (w 0x5a43fe866680b3 0x1ea02cc0590c7a 0x91c407407b80ca 0x18861d5889682d3) (w 0x18f23a7c5070aa1 0x4e40f947f78566 0x203e22d86ac8ffb 0x13ea43ec4a90971))))))) (q (q (q (q (q (q (w 0x1c72457c82709ce 0x90c2c848bd871e 0x41c08d828d1183 0x85435648c380b2) (w 0x231e052835e918b 0x173a464c2590995 0x16421e84d108d6 0x48c121828c88d7)) (q (w 0x230c1f083990b22 0xb94170864906a6 0xb3a461c32d00b2 0x18f42b982b300ba) (w 0xcb4461849f06a2 0x10fc245846b0cb6 0x232e2688059087a 0x17424f87f7059d))) (q (q (w 0xf7a3fbc32d0ae6 0x1de408882471082 0x78c3fb83510c92 0x122c19688cb0bce) (w 0x196c02c843d087e 0x134425085fd08d6 0xa3408b88c088d7 0x210602c88bb01ba)) (q (w 0x10fc243842b0b9d 0x22ee02c843d0cc6 0x1f54167805b0e6d 0x1a8433a820d0836) (w 0x78c31484330daa 0x232e1ba863c9183 0x48c14582470f71 0x230c2f386bf0b22)))) (q (q (q (w 0x11ac333864906a6 0x10f421f848b05ca 0x198c30882e100b2 0x17405a884085cb) (w 0x16424583510ae6 0x13121a9c43d087e 0x106c24d800b0702 0x36c10784a9012a)) (q (w 0x18a41fc82a1016a 0x2e0f182b3056e 0x179c00580770ca5 0x199c16782d106a6) (w 0x196c196848708d6 0x122c1a8857300ba 0x2e02c843d087e 0xacc03bc4a70c79))) (q (q (w 0x17400585fd059e 0x196c17283510ae6 0x10fc245832d1176 0x198c3088059087a) (w 0xb961da88b68017 0x1aa40fa81910a05 0x10cc02d80d30e6e 0x18f21a9c1e30c52)) (q (w 0x22d415682e50946 0xf6a1c0c46b0cce 0x10cc3ea852b071e 0x7ac04448418c52) (w 0xa8439b84e101b6 0x1ca40ba408985a2 0x21040448053058a 0x16431482b70562))))) (q (q (q (q (w 0x7ae1fc87ed0952 0xb3c0a8805302e5 0xcb40c181eb0eaa 0x10f421f80590912) (w 0xe0432d846b0cce 0x4ee11a813a8307 0x4ec356871d1029 0x1fb443f88c104ba)) (q (w 0x18a421983f90936 0x4ee25488a303c6 0x7ae06988b106a5 0xd4e04a823510c1) (w 0x5bc09c86a903e6 0x16c0f5820f02a2 0x22fc14e82d100a6 0x78c451813b0ca6))) (q (q (w 0x18a421981830bce 0x10fc02c8489065a 0x196c2358667087a 0x1caa09dc5cf0702) (w 0x1de03b8183876a 0x4ec2fe84a50cb6 0x1354324846b0cce 0x126a09dc6630c22)) (q (w 0x2540f380db0116 0x22e16882a109c2 0x7ae20288090801 0x13cc044805b058a) (w 0x18a415b82b11082 0x2261fc87ed0952 0x196c03b867d0bf9 0x192423586670856)))) (q (q (q (w 0x25444e407789aa 0x10060f281f28703 0x184409d80770b9d 0x118426240778cc6) (w 0x1dc005413b8772 0xde43c088a68017 0x9ec0d6849f0c7a 0x18a4219822f04fe)) (q (w 0x9d4403863c80ef 0x1ca61bc88c688d7 0xe642c8846b06ce 0x13641c680770bce) (w 0x4841f083d704ea 0x10f421f8489065a 0x1cae005866300b2 0xf5c1f0838d00ed))) (q (q (w 0xeb41ee40778242 0x119c2a58511071e 0x11ac3ab88690366 0x194c1fc87ed0fea) (w 0x198c3148433085a 0xf5c26c84c10242 0x2c39585cf04ea 0x11ac24e865a88d7)) (q (w 0x2c13a83d709b2 0xab415988ca88d7 0x2d42fe472b859e 0x2ac395865b094a) (w 0x15cc02e811d01ba 0xcb41f383eb06a2 0x16421e843f0912 0x3743d4808a87cf)))))) (q (q (q (q (q (w 0x5ec28581c900ba 0x1ebc13f878d0a06 0x11341fc86290866 0x22e254822f0972) (w 0x44a1f5c22f01d1 0x2242395c0dd016a 0x9f43ae84630612 0x18a421982530d42)) (q (w 0x15c08988078f5e 0x209a089c72b00b6 0x15c26f880709ee 0xacc42c82cf00b6) (w 0xfe431481130c7a 0x201a395c10f0227 0xd842fe82ab0042 0x1ea41708377094e))) (q (q (w 0x37c048865301ba 0xd1429488268043 0x17402b82c7100e 0xfe43fd87ed00b6) (w 0x118c150889485c3 0x1d5c43480bd059a 0x37c010863d0566 0x192431482e101ba)) (q (w 0xdb2010c65307f2 0xb861598355077e 0x194c395810f0041 0xf9c215842d0cb6) (w 0x198c32484cf0cce 0xf9e27285448043 0x173a1a2c5330689 0x86005846b0042)))) (q (q (q (w 0x47432483510ae5 0x44c333446b8242 0x11ac19683510fee 0x10b4329842b0cb6) (w 0x164243848b0b9e 0x44e331843d087e 0x17f414e80890595 0x179c31e84a70f76)) (q (w 0xe341ef808b076a 0x2261f083990b22 0x1dc24f87290bcd 0xe642c880890cce) (w 0x44c32483e1071a 0x10ac216865b0ca6 0x122c196846b0b9e 0x10f421f8021090e))) (q (q (w 0x2e005866300b2 0xcd416882f507c1 0x15c26f850a8043 0x84203bc1c900b6) (w 0xdf425b40899102 0x2ec274408b8956 0x89c25c40b18162 0x6343564113895a)) (q (w 0x21942508666887b 0x11ae00584a50cb6 0x10a428884450ca5 0x196c0ac842509ee) (w 0x10cc21f8727103a 0x5442e7800b0c52 0x1ce432d44258922 0xd542128667093a))))) (q (q (q (q (w 0xdbc0d88043055a 0x17f405e879106e6 0x20cc2fe442588d6 0x17f2212c42508d6) (w 0x127c333846b0ce2 0x9e2212c4250c7a 0x199a235c2310386 0x48442d4487893e)) (q (w 0x14ce08888128a53 0x13822a2c3990ded 0xf243334573856a 0x164608485908cc7) (w 0x1ca601e803b0e05 0xedc212472b817a 0x201e05b80d88fef 0x88432981390d9d))) (q (q (w 0x173c0ff87690402 0x5ec27b46538016 0x194c05285909013 0x194c04888068b23) (w 0x164631e85e70b22 0x18f421284a10cc5 0x12dc178847c8bcf 0x1c444124653888e)) (q (w 0xf141df84c30ca6 0x109431484330952 0x1332219c68f0016 0x91c219866709a6) (w 0x18442f385fd0d1e 0x10941d5843f021e 0x18a62c8863d0c92 0x184411787fd02d5)))) (q (q (q (w 0x54402984cd09a6 0x83c06e82470cce 0x78c05e868f0866 0x164431485e70bfa) (w 0x173c02c843f0c7a 0x16632484250756 0x99407384a30cb5 0x16400584a70bfa)) (q (w 0x562005c059090e 0xef421240599012 0x1fdc00544258016 0x2c24f863c8017) (w 0x1412005c4250cce 0x1ab2212c257049a 0x5441084433889a 0x121e1a8848a887f))) (q (q (w 0xcea2c8c3110d59 0x6d420f433b872a 0x43c403441f8362 0x13a415d83708b9f) (w 0xc5434d45e78162 0x184638d85d28bfb 0x12e2314c44d0971 0x11f4330463d895a)) (q (w 0x196e12984c68c93 0x120a331c41b0421 0x128432f41c5838a 0x8c43144667894a) (w 0x105e20b849a8c53 0x126a3fbc2250c79 0x1dc224dc43b0872 0x85426447718962))))))))) (q (q (q (q (q (q (q (q (w 0x89c20047fd8962 0x92c12a85028803 0x205624984b6900f 0x9aa060c0c10eb5) (w 0x2c0c3426b8016 0x68600581a0830f 0x33a376c00b0dd9 0x2c39740cf8016)) (q (w 0x74600581d08e5f 0x4a390c00b0e41 0x2c31740138016 0x1c8e00587228c5f) (w 0x620ebc00b03ad 0x2c00e40198016 0x1b6600586d8803b 0x1eb2353c00b0d4d))) (q (q (w 0x12742d8400b8016 0x1e1a3d6c5b90eb7 0x13540e844ad895a 0x1e1e009855483a3) (w 0x150a40ec24f0a09 0x8fc25f48418942 0x139411d423f8cd6 0x216e12d86ac8477)) (q (w 0x218626984d10c95 0x12fa425c1291095 0x110c11f487f83e2 0x2256120826a847f) (w 0xa1a451c28b051a 0x72c0ea86ed04d6 0x21fc33541d59146 0x7400c878690ff)))) (q (q (q (w 0x228e41d86ac8f0f 0x6c00880171081 0x4c00e852e914f 0xa1c13486a69163) (w 0x1044134287851a 0x22de11784be916b 0x104245dc49303e5 0x8ac28248bf8852)) (q (w 0x8cc2bd42238446 0x230e45d84ba9183 0x802463c2b506e1 0xfe420248cb826a) (w 0x233e22a84cc919b 0x362463c0c9118d 0x52445f48d18212 0x234e04885ce917f))) (q (q (w 0x20ba46ac05501b9 0x2dc468482f816e 0x13dc1fc882691af 0x23662558382904f) (w 0x61a458c0191161 0x6c40ac426984d2 0x21ce43980c111b7 0x53a134c26d04d1)) (q (w 0x53e0b58173085a 0x9e20b9c45f098d 0x1c4421284c708f2 0x2376254822f0972) (w 0x1196263846504f1 0x9e236cc4d50db1 0x117c23f48df8f1a 0x13e627c852a88bf))))) (q (q (q (q (w 0x33a178c2f10595 0xa1e143872f0396 0x23860da81950475 0x1ad22bcc5790b3d) (w 0x48c14148e384d2 0x239e22b884691cb 0xa0222fc78d08bd 0x6cc2634281888e)) (q (w 0x23ae440888e91d3 0xa1a476c03b111d 0x95c46f48ef824e 0x23c602b80da91bf) (w 0x3da342c2490d09 0xf9c227413f827e 0x201e270880687cf 0x21c2479c34b07ed))) (q (q (w 0xae444e48f5816e 0x55444848f78576 0x926124881c91f3 0xb3a40ec02503f1) (w 0x109c207433f867e 0x23ee0df8222884f 0x2212407c459101d 0x49c36c488586aa)) (q (w 0x166e268859a8db3 0x23da140c4350501 0x10dc40748f78526 0x160028872901f) (w 0x37a271c7a709c5 0x23f608e887380ba 0x3da234c74f08d1 0x12742dc406b80d6)))) (q (q (q (w 0x138e3d584e28e9f 0x109413d88fb04f9 0x64c0c5848291f7 0x6de0db81868907) (w 0xe9a212c1c30849 0x109413f48ff871a 0x12bc1c1442584f6 0x1a7a1c1c3bf06aa)) (q (w 0x12be09e87d10542 0x17c41aa84450a55 0xbec155444586de 0x10940bb82228d3f) (w 0x7940fa442591f6 0x115437d86a28fa3 0x2f421f80bd110e 0x1bee1ab888e887f))) (q (q (w 0x13dc1ab849b02f5 0x64410a8159111e 0x16940d880250e56 0x1aa4347820f10d6) (w 0x2f4102800303c6 0x23ee04f85548937 0x1e441b782630df5 0x2f410280031066)) (q (w 0x7e40c5827e8df7 0x10c1b949018456 0x2416064820f1207 0x17b2483c71b0c15) (w 0x7414c49098e36 0xaa415282eb0032 0x764069884c9217 0xa4c14a836c83b3)))))) (q (q (q (q (q (w 0x17c418a87c0921b 0xb423e0c3730d3a 0x1464151490f81aa 0x244617782cc8a33) (w 0x1a741b781b50ce9 0x240c37d46758f82 0x1b4237dc0bd0f22 0x218a368c293052a)) (q (w 0xd541b7411d823a 0x17c21dfc3bf0f83 0x16d2062c4e1018a 0x1d7c3d145b586ae) (w 0x1f1a3d1c67f07be 0x50c0fe47c78a0e 0x5f40c082729207 0x45e08b886284e7))) (q (q (w 0x1c7a381c0bd0e05 0x91c4674845908a 0x233e05e86a30e3e 0x16162c2849910e1) (w 0x2f446783ab06e5 0xe5e1cb83e0919f 0x46c3414913866a 0x1f763ee8598922b)) (q (w 0x9fc13d81c30491 0xce619c8396922f 0x2fe2f880bf0189 0x31622c82b90d29) (w 0x1cea1cbc7a70cc9 0xe461ef83dd0722 0x1112265c2670995 0x21a432c4445855e)))) (q (q (q (w 0x10dc32445f1886e 0x6cc3ff4649886a 0x17c443487570a22 0xb2c01382a28be3) (w 0xacc467473b859e 0x26c04a84e88eaf 0xf7c16383728fff 0x12541b4841c9233)) (q (w 0x94013840686d3 0x136c31384e4804f 0x79c05d814109e2 0x24040fc81ad03ca) (w 0x9fc13d81f501b2 0x37a272c22d0132 0x8b404c84e5103a 0x1396129827a845b))) (q (q (w 0x233a313c0b10a3d 0x1d84438481d8bb6 0x13b602d84ec8ec3 0x22ba436c35710d9) (w 0x18b2457c2b310b2 0x46411645ef8bde 0x2ec15d871e845b 0x1c7c10484229237)) (q (w 0x1c7c26183728413 0x161248ec0bd0d46 0x42406e4585817a 0xdca490c0b7123f) (w 0x1bf42734445888a 0x248e28286fd8ece 0x12c6258825d0991 0x249621d84351019))))) (q (q (q (q (w 0x1926330833d0c91 0x18ea493c11101b1 0x1072494c5fb094e 0x1d2a20ec439086e) (w 0x24943074439814e 0x3f407f80d88e97 0x249639685dc81ff 0x1a663fd830f0d31)) (q (w 0xb6405680b309d1 0x43c08685629257 0x24be1338172925b 0xa6241ec3d11079) (w 0xa2498c0cd0196 0x362499c4490886 0x1c0a49ac0dd0046 0x1fa15dc1550576))) (q (q (w 0xe8c1ae49378252 0x52c38249399216 0xfec103836e9277 0x6d4140850306fe) (w 0x19bc39384b108ba 0x81e22484a90d36 0x7a4256836b0419 0x5cc07383fb0a0a)) (q (w 0xdf4412852b0a4e 0xbe42548207078a 0xe3c16c41738892 0xec01e8420840f) (w 0x208a1b5c7a901ba 0xec448437f814a 0x84449a80dd03d2 0xfee3ae87e9041a)))) (q (q (q (w 0xe341cc87bb003d 0x37437580de88bb 0xdac20282a10592 0xdf41b644ad87f2) (w 0xbd417844b186aa 0x1bae09a840e85e3 0x1ea63fd82b10595 0x1c7a3ddc3130d59)) (q (w 0x5a622b80e702d2 0x1fa6110822f0fb9 0x4d400b87df0401 0x153c47385b89047) (w 0x4400d84a50942 0x209625385a9002e 0x150a473c2af06e5 0x5c008801b104a))) (q (q (w 0x24f61db8532904b 0x24f449fc49f0a81 0x24f600b80110036 0x974131828108f9) (w 0x6c2a784570d42 0x16e42d180170022 0xed41dc85410946 0x6c49e85b9075e)) (q (w 0x209419e80170022 0xe3c3f248258a66 0xf341cf83f08fcb 0xc3c18986c4927b) (w 0xe341c9828106ba 0x12ec25c826304ba 0x16e425480e710ca 0x168c253849f0a86))))))) (q (q (q (q (q (q (w 0x153c1bb8221003e 0x4441285ab0946 0x7a12ec0170036 0x4d4100809111ae) (w 0x5c008825d0b52 0x9760f787dd0036 0x150a1bfc3a506fd 0x3bc41146c581d6)) (q (w 0x8bc362425d84ba 0x1284008801b002e 0x4412e85550a6a 0x16e2362c0170036) (w 0x4429a86c50e36 0x150a362c0170036 0x6c00887dd894a 0xacc0b44941802e))) (q (q (w 0x5cc2a189410a9e 0x4dc39984bb0972 0x16e425485b30b46 0x5ce00b801b0022) (w 0x1bec44484c30ca5 0x1a3c24d82630136 0x16cc2d184a50a86 0x89c11a85b90952)) (q (w 0x5c12e855502e6 0x16c62d880110036 0x194c44481b10e91 0x1bee22b80e710ca) (w 0x5cc11a82270b62 0x16cc2d185b90952 0x6c008825d0aaa 0x233c4534173802e)))) (q (q (q (w 0x5cc26985a38566 0x1d6c41285ab0d8a 0xe7c175417382e6 0x20bc00f45ab8746) (w 0x440b9893e8b63 0x16e22d9c0170036 0x9742aa85b310be 0x97600b801b0022)) (q (w 0x9742d9c4a70a85 0x6c00b81730a82 0x1efc44341738022 0x150a12ec4570d62) (w 0xd82358c4a704ca 0xef434d46c586ee 0x104e20987b68eb7 0x39c3dbc4a30a9d))) (q (q (w 0xef429946b18d62 0x1efe24f85368a67 0xe941ae46b18d62 0xde447f835c904b) (w 0x1ac43e482991136 0x5cc17382dd05c6 0x8dc04c870a86f3 0xe341d2801f110f)) (q (w 0x150c3ab849a9113 0x229e29784d311de 0x4e439984131019 0x8bc0fa81f90926) (w 0x12e409c841291ff 0x1f72209c1f90e66 0x1ac43e4854f0936 0x5cc17382dd05c6))))) (q (q (q (q (w 0x1c4420982270df6 0x1dac45385370952 0xd8c04880a911fe 0xa3c28b81ef1112) (w 0xb8c35887c90532 0xde40b982e705ba 0x91c10985428827 0x39c48e80ab02a2)) (q (w 0x1c9c1b488710846 0x1f2425482b308ae 0xb9c16e82e30d62 0x117c356436982e6) (w 0xe6c1c982290472 0xe341b187df0df7 0x14c438784430e66 0xc741b4854f117e))) (q (q (w 0xa6414785170952 0xb7417186b10f92 0x21021b4c17305ce 0x2443ef80f30d06) (w 0x1c3c399838d06c6 0xb7417186b10f92 0x14c41b4853705ce 0x1f760b98299117e)) (q (w 0x56615784f902b1 0x231c349820f0362 0x1fb42a180bd0d0e 0x123c24884ab0942) (w 0x22fc29887dd0926 0xa6414785170a9e 0xb7417186b10f92 0xda429b817305ce)))) (q (q (q (w 0x134c3b544f98a5e 0x21041598585119e 0x15541b4853709f2 0x1ac43e4852f0826) (w 0x5cc17382dd05c6 0x22c1b6436986f2 0x12441b8437986aa 0xa0411c84b88827)) (q (w 0xd440d344f98a0e 0x1bec39941a789aa 0x110c25484eb025a 0x1bee04a84de8d63) (w 0xc060868f0ec5 0x15c457476b840a 0xe541f047dd80b6 0x14341b047df866a))) (q (q (w 0x20419280788a1b 0x73c06743258246 0x21060f18290839f 0x1aa2444c261111d) (w 0x1b3c32b48a78132 0x5242e948af8cd2 0x180247fc5eb117f 0x2506354893f894e)) (q (w 0x24409c88bf0bd6 0x138404a85ea917f 0xec42e9852b0292 0xf841ee8057066a) (w 0x199406c80dd126a 0x2ac1af838d0c62 0x23fa4a1c8bf0222 0x4e41d28595114e)))))) (q (q (q (q (q (w 0x1f3c4a148a786be 0x229c3268111071a 0xd7c2dc89310c02 0x1f3e45f8361006e) (w 0x122424287c309b1 0xca41ba44d988ea 0x1ef41ed4327864e 0x12403e47bd8596)) (q (w 0x74c0dd829b00da 0x11cc1d0838502fa 0x19a426c83270016 0x15dc3de832d067a) (w 0xa7417f83d70f6a 0x128c286838d0816 0xd841af80370f9e 0x40447f400b917e))) (q (q (w 0xe942ca84a70c02 0x22fc1af800b0c9a 0x1b3406983528017 0x5242f581e30d52) (w 0x18c4332805b0ba6 0x1f9201bc65f0272 0x13842a3852b089e 0x1b3404a809b046a)) (q (w 0xcd415b88ff0d52 0x1a0416882cd065e 0x19942538601006e 0xa741fe81390c62) (w 0xddc32684a30cbe 0x8dc47f40378016 0x138402b877280fb 0xf8419a852b03a7)))) (q (q (q (w 0xc2c31886650222 0x17ac0fb80950136 0xe843b685d30292 0x12fc255807d0b2a) (w 0x4e422084b7102a 0xdc45f8363071a 0x1f600583770c9a 0xd4e02b803f01b9)) (q (w 0x1f601b807d0819 0xd8c03e83050819 0x193201bc037117e 0x1f600583770222) (w 0x174c21686dd0cd1 0xe3400583770c9a 0x22fc01b840906c6 0x233432f400b80fa))) (q (q (w 0xfe4251865e806f 0x195c14e8139080a 0xdc32b407d8016 0xc1643c8668806f) (w 0x1bca1d0c0911281 0x23420a9c153083e 0xa840a985030e6e 0xfe43188665080a)) (q (w 0x113430084a30cbe 0x165433584a70f16 0x17ac1ae80a5071a 0x1f409c80910742) (w 0x1f41b0800b0cae 0xe861d188f282a7 0x187424b887b07f5 0x19943f780b501d6))))) (q (q (q (q (w 0x9fa204c6010c62 0x10220c7c195031e 0x54c1bb864d0242 0x1026253800b0cae) (w 0x102e02b80b901b9 0x101416486cb07c1 0x13dc12d817a889f 0xfe410781b111b6)) (q (w 0x374048844f092e 0x2d4205866501b2 0xddc32681390cae 0x1f40a984a70c02) (w 0x2d430044738016 0x24422744d9894e 0x83406c80dd092e 0x193409c847309b2))) (q (q (w 0x1f432b815306ee 0x11ce25386010016 0x17ac2ca824311c9 0x91c44780950126) (w 0xfe40ed820d041e 0x1742278577092e 0x24d406c80dd0122 0x5dc05a840b0c62)) (q (w 0xddc326813908e6 0x174c03e865702a6 0x185425386010016 0xddc32681110812) (w 0x58429b400b82a6 0x1f7406e407d8d5e 0x129432f810907f2 0x81431881490cae)))) (q (q (q (w 0x174c3e685950156 0x3d20a9c00b0c82 0x7e2046c08d011e 0x2042047c099046e) (w 0x65c0cf8079064a 0x1b9c0a6407982fa 0x4342bb807904d2 0x36c0838053001e)) (q (w 0x165405585b901b2 0x1e609c85eb011e 0x135c1d2806b06c5 0xa1c14181db03ba) (w 0x23dc33c406b84d2 0x48c32685770676 0x197c0358107024e 0x19942dc814d094a))) (q (q (w 0x221409c808f0b2a 0xc3429540f58bd6 0xcec33c84e107be 0x19342bb80550e02) (w 0x41c093812301ba 0x190444286310cca 0x3dc1c380ec80ab 0x67c02a8673011a)) (q (w 0x165405580f50302 0x24409c8641011e 0x17ac03c809b012a 0x73425c400f801e) (w 0xdc42f383131186 0x12640f3868b0136 0x197c0f981f90926 0x17ac0078221094a)))))))) (q (q (q (q (q (q (q (w 0x4e431880ab02a6 0x372007c00b0c82 0x2dc1db81111232 0x16e436c864d00ab) (w 0xd0c2bb40798c82 0xa1c08381230e02 0x19a42dc83d709ae 0x3dc0cf806a811b)) (q (w 0x514182865680d7 0x584109866704d2 0x1ac019809f0a6e 0x23432683a5024e) (w 0x23c2ca85b900f2 0x33a019c1390bd6 0x16e4019819d11c6 0x4e42f5808f0b2a))) (q (q (w 0x1bb403e40338ba6 0x51c13486b50426 0x3c01985d30286 0x1652007c00b0b72) (w 0x1ae46b80338f96 0x1904035809103fd 0x1e9425e406b8016 0x13a410682d90926)) (q (w 0xf0404b8093007a 0x235c06e86a3078e 0x199412381091062 0x88432b80bd0c62) (w 0xdcc18c846680f3 0xdc1fc82c510ce 0x137c0af854b0cbe 0x24d404980530e56)))) (q (q (q (w 0x4e431880d901ba 0x19040d48657017a 0xa2a03ec4750016 0x1f4083811110de) (w 0x165403c8221115e 0x16e437681cb0486 0x3c300814900d6 0x1ae09c800b0c82)) (q (w 0x37403cc0fd06e5 0x1fe4447872b0086 0x25404d8235044e 0x83c35486cd0362) (w 0x1ac2f581e30d1e 0x2f409c86310cca 0x3c300800b0c82 0x8e422484be801f))) (q (q (w 0x3e00785d280d7 0x1dd203ec4b501d5 0x12e42f5848f0292 0x1fba046c1390d9a) (w 0x52432b8403092e 0x1f4046822f0bd6 0x17aa03ec5d30272 0x19ac45b86570292)) (q (w 0x1d8c435408d8272 0x3041088043058a 0x1204fc0bd0d46 0x102c27384f710b2) (w 0x93c13b824902f6 0x236a002c2a1013e 0x83c463824f1012 0x105424b8495041a))))) (q (q (q (q (w 0x195c3328037080a 0x161198004806f 0x12ac34382af0d09 0x1440584bb06e2) (w 0x195c226844b006e 0x18c433281ef0292 0x2343cb80bd0272 0x3c30a85d300fa)) (q (w 0x21042f5800b0c82 0x1609c800f0c2a 0x12ec1c684970e79 0x17ac46981ff0442) (w 0x4e432086150926 0x2ec46a81c8806f 0x14140bd84e70a16 0x1f613f827b035a))) (q (q (w 0x7940fc809b021e 0x199401b822f03ce 0x185432081390c62 0x3c0058443089a) (w 0x2ec302868a806f 0x9ec0d6850509ce 0xbe4087818f04fe 0x7940fc88c30136)) (q (w 0x5242f5822f03ce 0x199401b86570ba6 0x2c32081390c62 0x17aa01bc00f0c2a) (w 0xce11082330066 0x124c01b84b9101a 0xca01bc00f0c2a 0x185409c80370522)))) (q (q (q (w 0x43c13f4033801e 0xce00786150066 0x12b43ee82b3059d 0x129432b865f07f2) (w 0x180431885d30292 0xdc14885eb000a 0x190400786150272 0x185408780ef0016)) (q (w 0xc2403e4005801e 0x52432b88af08ea 0x174c09c86310cca 0x1ecc2e789350126) (w 0x16541198119016e 0xa442f58033000a 0x4e40078615006e 0xa8a002c00b0c82))) (q (q (w 0x7740b6400b85de 0xc8417e8786801f 0xe7c3c34033870a 0xd341a48786806f) (w 0x1d60dd807480fb 0x1f8a046c33108f9 0x5440b4409f8246 0xe7425b40ed8846)) (q (w 0x99c12f84f90502 0x3d616c85130a7a 0xadc16640f78952 0xed405e86ba828b) (w 0x54e22a869a829b 0x57e39781cf0c5d 0x1e1a0b4c1dd0b75 0x1e3c35641779272)))))) (q (q (q (q (q (w 0x1d6195807482f7 0x16c0bec05709c1 0x83427b88da832f 0x1b8c2ef419d841e) (w 0xdd20cfc38d065a 0x2dc06e41bb8dbe 0x17408681bb0bba 0xcc18f83490abe)) (q (w 0x67c01b819f07d2 0x994350403385fa 0x67e28d873a806f 0x206a0ddc3bd1191) (w 0xef435c41c9877a 0x7ce0f088a0839f 0x9261dc832f07b5 0x85425b88e10d35))) (q (q (w 0x93e254866f0d22 0xfc2036c1a300d9 0x22720d1c3f50066 0x1cd42f542778762) (w 0x1392141c5a10426 0x1adc0bd42878242 0x9f4229818d0ee2 0x5ee1de811104b2)) (q (w 0x12a434d84170579 0x7b4274802b059a 0x37c06e808506b2 0x14ac290851305b2) (w 0x16ec0b0814e810b 0x17540c4808500a6 0x19bc13382650d5a 0x342f485e50bb2)))) (q (q (q (w 0x4441c787710072 0x5ec2eb81e1077a 0x17a42ec85e5065e 0x44433f83dd067a) (w 0x73c1de87db0abe 0x1354243400d86ce 0x225c2eb403983c2 0xf4c26981a2810b)) (q (w 0x5ee05188fa829f 0xe341d486f70af9 0x7b61c6821c8347 0x177c1e883a30f0d) (w 0x101a0f6c38503da 0x7b41af421d8322 0x122422a875a83db 0xaf62ef81df085a))) (q (q (w 0x111c1d781ad1189 0x1864432889901ce 0x11040ca82bd0bd2 0x16ec2af869109d6) (w 0x128c2f187b50492 0xe3414e85e50bb2 0x1c52124c5df0066 0x77c2dd42bd820e)) (q (w 0xbc01882bd0102 0xa743da82ab0abe 0x1784254870f0bd2 0x177c1c680330492) (w 0x46c127402f86be 0xd941c681c88063 0x1a82017c5df005e 0xb2c13282f30e3a))))) (q (q (q (q (w 0xdd425382ad0baa 0x6cc28242498bb2 0x36426e86a10ece 0x24c42ea82650816) (w 0xa7415482490156 0x16642f285d90d8a 0x131a0f6c10903da 0x1c743568249883e)) (q (w 0x7b42f083f90896 0x7b625485e50bb2 0x186426a81690915 0x7b41e1869b08aa) (w 0x8e42eb84eb0882 0x15f434886250452 0x1e1c25185e30616 0xe3401983a5073e))) (q (q (w 0xbe17f835f005e 0xe8c2ef83bd0345 0xf7409080308067 0x5a625385d48063) (w 0x7b62ef81a38cfa 0x1742af81290dc9 0x37c02985bb010a 0x5414d83ab0212)) (q (w 0xd417d83030152 0xd7407782db0122 0x560f68033005e 0x1f4092862107dd) (w 0xcc04888fd0abe 0x542be82df03da 0x38430c4035805e 0x21633786a10756)))) (q (q (q (w 0x3da070c4d50741 0x2194387881706fa 0x49c04280e10bd2 0x17942ec80350bae) (w 0xfe41eb803305da 0x12a42f084a30bc6 0xb7c16d81ed02ee 0x1b5a00ac0150afa)) (q (w 0x41c086855f00fa 0x5ec022804b01b2 0xce05582df0122 0x175c08c82330b59) (w 0x176435885e901c2 0xcc2be85e10bca 0x5416f82db02ee 0x41c06c4033805e))) (q (q (w 0x5405580910066 0xe640184033805e 0xcc49385de8063 0xbc04880150156) (w 0xf341e88786802b 0xd605a81688067 0x244084804b81b2 0x41c025407d805e)) (q (w 0x972042c3a507de 0x157c1a885e904ca 0xb44165805d055a 0x175414e8085065a) (w 0x128c253835d0bc6 0xcc03e857d074a 0x24400a81a30bbe 0x4440254015805e))))))) (q (q (q (q (q (q (w 0xbe00a83770bbe 0x9f2019c17d0a55 0x94c1fd8287031a 0x47c431404b8242) (w 0xcb4037807a80fb 0x340e781030aaa 0x20c2be8053077a 0x15c2ec8763010e)) (q (w 0x157c088893501ba 0x541bb85df00fa 0x964082400d805e 0x3409185d7077a) (w 0x24d42ec857d0ec6 0x157c08880dd00ae 0xddc2ef802f00fa 0x1f543d1400d802a))) (q (q (w 0x34049891309c2 0x44449a80dd00ae 0x177c01785e50bb2 0x3601a801506ee) (w 0x56006849f0bd5 0xfea017c19701b9 0x4941f74035831a 0x1ee197880480df)) (q (w 0xdac44840858a56 0x1bea043c3f90e9a 0xc3434c41038136 0x86c0cc81b6820b) (w 0x26c01286a882d3 0x36a0bdc70702ef 0x2642c3417d8de2 0x157a0d1c5dd0333)))) (q (q (q (w 0x17c20dbc099022e 0x125445a41ed882a 0x201a10dc37306da 0xa6212ec0ad0166) (w 0x14fa143c4110e0a 0xa1c0a5829b86d2 0x5ce0b985b68297 0x1032143c22f0e25)) (q (w 0xdf436142ad9216 0x131c0d784790632 0xbe43be82790992 0x8bc34884a9101a) (w 0xe7c1d188b084f3 0xb6e094883c857b 0x1a5a11ec0990479 0x1a4425c846505f2))) (q (q (w 0x12a425d837d0952 0xb7e350866f0632 0x232c2bc809111a1 0x2d413a868d0b32) (w 0x9bc135859d048e 0x1d54284869485df 0x24d4021876a85f7 0x2f435186830422)) (q (w 0xf7c1c7883885fb 0x83a17fc67f07ba 0x4c2181c20d11b6 0x4c617884eb05e6) (w 0xc1633781b50d35 0x1f1a186c2411205 0x243405f431f886e 0x82e02e820a817f))))) (q (q (q (q (w 0xfea190c90d0889 0x21f2192c10f0462 0x4c14d432b8882 0x13e41ce84ea8687) (w 0x14e416c84a90502 0xdf425d42818a02 0x70c1fd43598956 0xc7a1aec2530da6)) (q (w 0x1c740da84770622 0xdae337869b07b6 0x85e10b82150419 0x140a1b6c4a70bf1) (w 0xc4c2fe4371832e 0xc44187869a8627 0x3642da8762861f 0x44406e8729126a))) (q (q (w 0x108a188c399076e 0xb321c2c1b1036a 0x5b2005c2cf0016 0x10b40a481330d4e) (w 0x13a445483908267 0x1a221c3c76309c2 0x2bc06c439184ca 0x2d402540af8ece)) (q (w 0x1de2025c2050006 0x21ec43e43a984ca 0x3c412743e9889a 0xe3c1c183dd0d22) (w 0xed418240f1876a 0xe0e1598678849f 0x14440cb8911059d 0x1016233854b0a9a)))) (q (q (q (w 0x175c06382830ba9 0x203c43342838156 0x12fc24784ab088e 0xde444e44078976) (w 0xa7c3cc82d08813 0xa9e1538364881b 0x21d220bc00d0bd5 0x1772222c0b70792)) (q (w 0xd441f7444f801a 0x114e1cc882c87df 0xcbc1ef4465867a 0x3438d85dc88e7) (w 0x122600a85dc890f 0x9f40d581af0845 0x12842f541ab870a 0x2dc1b94423890e))) (q (q (w 0xf6c17984b6890f 0x159414143db872a 0xf243368739092a 0x178c2ed84a10bd6) (w 0x108c25385dd094a 0xc441d385de8507 0xa0c2ea85d9017a 0xc92188c4890bbe)) (q (w 0x592075c0eb016a 0x16142f14165808e 0x127c14185dd0baa 0x105e20b83258bae) (w 0x2f435086630d45 0x105c14185d50bba 0x178c19285eb04a6 0xc9614185d70baa)))))) (q (q (q (q (q (w 0x1754129843f089d 0xc9421582830bae 0x12742f544178b76 0x1752192c325082e) (w 0x105e2f18283103a 0x4a406c81b70af9 0x53c05a8107024e 0xa0c2ea831106ee)) (q (w 0x135420b414f8bd6 0x177424e8311064a 0x53e2f58325029e 0x23c2006c00d1249) (w 0x340a740b98172 0x1ba006c2830baa 0x127420b406f874a 0x43c23583fa829f))) (q (q (w 0x17a42ee80bd04a2 0x176414185d5001a 0x134c0a7400d8bca 0xc442ee800d0bae) (w 0x362f5849f0bd6 0x17520a7c10f06b9 0x177400682830e5a 0x85c281400d802a)) (q (w 0x563ae819701a6 0x16420a7c0b5029d 0x1dc433f83df031a 0x16b40dd878f0d6e) (w 0x45612c811504fa 0x320c6c59b0b89 0x2d410541b78dda 0xa0e17a86e08377)))) (q (q (q (w 0x33c00681a30b49 0x33e11085a90dda 0x68e1e783d50f91 0x1522188c3771279) (w 0x23b2192c6ad037e 0xe8c153435d84c2 0x49c1d283f0854f 0x83c0d888f887f7)) (q (w 0x1c2220bc1e30d1a 0x108e42a82370732 0x171221fc3b70a89 0x114109444f91de) (w 0x78449b4045808e 0x12263e6800c88d7 0x21f40c9c19303f1 0xf6c1b544ad846a))) (q (q (w 0x8e411480f109d6 0x3c61cc84a90d22 0xe021b5c3951179 0x25401443818136) (w 0x124c406402983ea 0x13263e98424897b 0x141a26cc34d07ed 0x12f40fa44df8462)) (q (w 0xc5618a831e897b 0x1f02272c0a10405 0x2943f043ad875a 0x239c40f44f7801a) (w 0x32415a837289f3 0x110c22383248193 0xc960e184bf0f2e 0x2232238c471109d))))) (q (q (q (q (w 0x2254390450990f6 0x31c190450b8e46 0x23042df4511876e 0x181c11985868a43) (w 0x7400c83428a73 0x136609284d88687 0x3229ec6cf0c85 0x41c37740a5814a)) (q (w 0x140628085188a7f 0x21241a1c3cf0685 0xd0a26cc4d907e2 0x4a41fb83f1069a) (w 0x146608785be8687 0x32121c2430019 0x784034450b8a16 0x127c2e940698246))) (q (q (w 0x1704364815883c3 0x9841ed81598b9a 0xdcc3c8820d0922 0x1a2c482836f075a) (w 0x7842e283b7018e 0xeb625085bc86df 0xeb22a3c4a70b79 0x36a1b7c5d306de)) (q (w 0x174a2a5c05b0136 0x134c17445558942 0xdbc2e381270ba6 0xdcc064815885d3) (w 0x20cc4598261110a 0x22c42e282ed018e 0xeac1e783d507a6 0xdbc2e385d305d2)))) (q (q (q (w 0x15720acc5550b7a 0x136406382e98416 0xf4c1f283e30b8a 0x171c09385d309a6) (w 0x220402c43e386de 0x1d840c481e9056a 0x9ac3bc86a30422 0x3940eb828b048e)) (q (w 0xd341a488b10716 0x171405e820b0aba 0x17341d283fb06ee 0x49c2e984d30b2e) (w 0xf8c196836f0b8e 0x11d42aa85bd02b2 0xf4c1bb83f481cb 0x174c1b785c709a6))) (q (w 0x110c0d085c882b3 0xd6c238847f0862 0xfd41f983a3057a 0x24d427c41a188ea) (w 0x42444280b705da 0xeac1e783d51162 0x171c2e985cd0b82 0x1d786de)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,17047003262),(5,1459221259547115524),(6,1474612),(7,8892375584755768672420),(9,119860593524869),(10,2150098844812863689661711319736329),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(16,53331481591816),(19,59380405968901),(20,30225580730828577084637190),(23,1787965338097467410),(24,4685950429615349989405),(25,262470492037476332790507184132),(26,2150098845719594974887376522051606),(27,8523726903),(28,8892402629996791210129),(32,56631425687559),(34,104465886683271),(36,999917878961578119),(37,572015433302417463),(38,8523374642),(39,999917878961823879),(40,69826371084375),(42,794711),(44,32040297616812779986280454),(52,72845455400660107969831048),(53,62128581353501),(54,918838238302544004),(55,8302034751047790207121),(56,1153061706366836926),(58,16040190086),(59,277318517883936931955645480969),(60,391851654716334102),(61,6510207008),(62,6509740049),(66,119687567288490561699856416),(67,17614360282423148789742580150055354372),(68,4169324482717100138518),(69,7248535643),(70,62129789829199),(71,3557064733),(79,9445818439364976550033),(82,10537312308),(87,122406174453914507237548038),(88,1842020080779714564),(92,3691151367),(95,218259367059460),(96,47832917008403),(98,508963389520404559),(100,51682885427207),(103,7896075762191297069111),(112,8892344072205176938656),(114,869287097596362865),(115,69826572509246),(116,8523358268),(117,477417848747573303),(118,55313042229331244914237510),(120,2576128492272010149849650170331165),(122,21103969166863673941035617451690704959),(123,2576145826152717039800105996664895),(127,6375858196),(128,3691421725),(129,1769950940997263366),(130,56630687965263),(133,35736074240020),(137,7248240693),(138,4685950429615350104129),(139,1946337297),(142,4362256401),(150,572024230469533775),(151,32040223829836485148057604),(152,8523456582),(153,72846230109861411978264738),(157,572024229798355023),(159,72544293924463971663061140),(160,1315106069726666756),(162,56629412298759),(165,72544109497551783057309830),(166,572010484828979255),(167,4685981959758664966199),(169,16040058974),(171,32038674285319895036256262),(172,7933036806531747938430),(175,77378373722796522057474193),(178,1035927981531652233),(179,8523358256),(180,105016045478050),(185,1966243),(187,30240126607365),(189,30240126795781),(190,92368640589844),(193,824228557710172247),(194,391851654649405462),(195,102266259734690),(198,77077913294952573302997078),(199,59927746158624),(201,490925348289355796),(203,218257487446025),(204,963856087936049173),(206,14462706751190205644806),(207,1787984033016807494),(208,348491517433498499850166100491796462026800),(209,9408852910117939150934),(210,131957301805245),(211,8892344074404938391697),(213,463909248888594464),(219,869298643609600052),(221,450577),(226,508966136890007569),(228,8523620444),(230,15053034108739421585474),(231,8523620432),(232,72846082535909922618753184),(233,1787965338097434628),(234,77380661164108104280064160),(235,1004395084336783389),(236,5839020053),(240,14429782142),(245,10773353456489376153604),(246,2555860939762476901350322098241602),(249,77380144655278989489971345),(253,314473646016356425058098823212),(259,123314344747336098625716290),(260,4058747614811174461495),(261,180241),(267,33539064520726),(268,32644391618763516815966236),(269,10847149437785721061430),(270,486444289657118765),(271,91818885718148),(273,14905446628856040955950),(278,450407795855368221),(285,262462633392378466706752110620),(286,29139004432392),(287,815232903998644316),(289,106115556941876),(292,4686022494356817854511),(295,69825498636335),(302,32038969482774016138862596),(308,869299743725289634),(309,1148524020670759074),(313,139650796011693),(315,2150175607069564678944537427623940),(316,4685932398172464201781),(320,21103786607843057990042468324678778926),(321,8187912261),(323,105563585749045),(327,80273342496835),(328,35737685082148),(332,887298196832829572),(333,131951194325124),(337,1459221259950268420),(339,1013428677172691077),(341,125358017388676),(342,1062977070777974990),(349,56630687752199),(350,123709890871464),(352,131957301805228),(361,72845344589573134576918664),(364,15053020595190753755202),(365,77379554463065167384551569),(366,923326993851793540),(367,314470623812604946517932359740),(368,69825901322327),(369,932334193106534532),(370,572010484829044791),(371,986377388634980484),(372,11275468822),(373,119860593524899),(375,140200686117036),(376,6241755206),(379,262470492332655769768214151186),(381,110621361578704934185582662),(382,391847256132943900),(383,262472608247911428357827690528),(385,10847144912743133528070),(386,8523595823),(388,6778396717),(390,106115020202153),(391,8523489359),(392,1153045214363574432),(393,8523472967),(394,33854018585800178959499308),(395,38387453479846891496267846),(397,9445818439365111021737),(398,69826572378191),(399,33854018585804027250196524),(400,34156065568772145859969028),(401,8456421443),(402,2292174756309581874911115928371249),(403,1076479072627450006),(405,15905841212),(412,508960089374457885),(413,53331481591825),(415,53331011706888),(417,5192928280498714375092293766488209),(418,2271892347914856037619194541916176),(425,2617507847),(428,6376087612),(430,252559717614778690169397649412),(436,80273342496881),(437,314470321470447075263718572076),(438,126458266435638),(439,11275321441),(440,32038969451239472898392073),(444,59379735519302),(447,123709488013469),(448,262470492037476332792856092678),(449,6913007703),(450,56629546967087),(451,1260136399559208892119734373530681077569470468),(452,2271773491464582780496249394085892),(456,69825297047574),(459,17046528094),(464,9445818456959042035872),(467,6510313559),(468,8523276338),(470,17114136630),(479,69825095983126),(493,67076719624269),(499,277331515939669825596911108140),(500,69825767161901),(501,8523358261),(503,72846082666534655126405265),(511,4021845122763840700453),(512,3959857188),(514,20937612838342762561661904518285475858),(515,279805582112943777846500212780),(516,17946728093939495054625374286634860548),(517,3691249671),(518,6778626056),(521,67625804152854),(523,17614360195764928077464281604348329988),(526,7181492294),(527,56631426015279),(529,6509994013),(530,122106193763037305243082784),(531,1085497268072390820),(537,2211045120615058287353740191547438),(540,15369412741),(542,2150158270771006118243477641109550),(543,6510272541),(546,8523636823),(551,633893310087543782531386286166),(552,130307430383788),(553,6510215197),(558,59244043540070734152605789),(559,572024230469533743),(562,7584096285),(563,13503584177088541343790),(564,311994441502579288907440308268),(565,72846082603469412171366536),(566,9445881516150522241214),(568,9445881510652964102334),(569,53332622827552),(577,62127776047141),(579,6308945990),(580,12953296948),(589,459414994439020564),(598,69822545502228),(599,55528894136325),(600,51133398310982),(601,508962287794004021),(606,486424497910882324),(612,21103786607843360405955800022187941920),(613,69826371108911),(621,1751936540138848260),(622,8523276326),(623,15089914069593136513070),(624,1787965337157812228),(625,2576168110887034298529875203817504),(626,103366241058963),(627,1823994134176776196),(628,1842008532686258180),(629,8523710556),(630,6778568709),(633,3252517),(635,106113879220276),(638,3350823),(639,14646976032994075500562),(640,262473514794756239832709087236),(641,1783483730447679532),(642,1819512527466643500),(643,1842030525603495980),(644,17946728128607861300258957993456386094),(645,77380661164097658315481140),(646,128107601502356),(647,3350833),(648,34156065568773795127681028),(649,14794766178158820032578),(650,72543814187520866819375264),(651,80273342496875),(652,12886278177),(653,3252549),(654,3318085),(656,105564391833661),(657,3318087),(659,14942340130748496445506),(660,53330676531253),(661,14610298737421724516418),(662,3318109),(663,92368775725188),(664,1026900988382969956),(665,8523751521),(666,864771401797632064),(667,1143994578694602878),(668,963875883843239997),(670,8412724166056936439844),(671,10804977684),(672,963850593599782998),(673,819735405523927094),(674,6510329885),(675,14429782070),(676,2271899778577775274351287710793772),(677,3556950021),(679,1035908187637710950),(681,1008886589873487968),(683,657604719426961424),(685,7121303500047816253494),(691,2150098844208105591415719610859524),(697,14647106646730057334788),(706,56630687834167),(721,1153061703278977111),(722,32989040254996),(723,35738288914461),(725,123709890871459),(726,69823350931488),(727,869295345141883030),(728,5756041750219114340405),(729,968354193227153462),(730,51682885427219),(737,69823350874141),(743,5839003668),(755,123616465476733269268643844),(759,131949919002691),(770,14942340133497879494722),(776,139649251729473),(782,139650191073343),(787,1463717712080592900),(788,67076987822125),(789,4362526749),(793,62128917282881),(798,7248248891),(804,16107004001),(809,67077793497165),(813,572024230267854903),(819,12281954406),(823,8523595838),(824,8523595831),(826,314470623664994976676175855620),(827,77380661308244735987212496),(828,6510272582),(829,463909248217432086),(830,8523620407),(831,53332622811168),(832,62128917086216),(833,47832447057940),(835,67624126308374),(837,51682885394454),(839,47832917008437),(840,8523579452),(841,47834259308599),(842,60480052568134),(845,8523726942),(846,572017632124526614),(847,125358352932996),(848,8523726910),(849,47833453936695),(850,69825297129527),(852,30240126828564),(853,67),(854,262470492037476332793191841836),(855,12617949331),(856,4685981959761013784605),(857,8523669591),(860,6510329936),(862,14429741110),(863,69825498357789),(864,14832607354),(865,2271904730338006202848682145497134),(866,123709488136340),(867,69823350833184),(870,32989040255012),(872,69825498636355),(874,34088551882790),(876,8892344059559316570269),(877,9445602264932790042685),(878,62128917282848),(884,7584096323),(885,129757943210147),(887,3691249684),(888,11275468809),(890,69825297104947),(892,3691397158),(894,14942159954874275610630),(895,30240126844950),(896,139652338819167),(897,47833453879334),(899,29139205685253),(901,50581561843732),(902,14765555733),(904,67077793030189),(907,35737685065760),(908,4362469405),(909,8523538497),(910,314470321470415540720478142508),(911,495452589698629654),(913,77380661164111952100982929),(914,7583875089),(915,572024230469492830),(917,47832446869511),(918,8523538487),(920,77380144799408473029337248),(921,67077793423420),(923,1787965339640979460),(924,56631157776406),(925,1459221260218761286),(927,8523538494),(928,7583858705),(929,9408852906269715120199),(930,53332488708128),(931,7121262956098378498064),(932,60480052453414),(933,12885778485),(935,15503483006),(936,62129655119889),(937,72846082459336082153635976),(939,1153061699252314167),(940,819740898450972726),(942,4161200147),(943,572010485097168925),(944,463918594536169494),(946,1761347),(947,1823994134915096582),(948,125906229469332),(951,508960090381459488),(952,8523595835),(955,7584178256),(956,4161200178),(957,15301746755),(958,876604),(959,69826572492860),(960,14765719573),(961,8412706192895818072221),(962,876636),(964,6174507067),(965,6174498845),(966,69827176046639),(969,62128917299217),(970,50581897322528),(971,6174548027),(973,59380540940324),(974,56631426277455),(975,3691249672),(976,59380540940356),(979,8523702366),(980,56631426146372),(981,572024229395554336),(982,10939777126),(983,69823350923296),(984,108312969494662),(985,4362559520),(986,6510116881),(987,968354193227153510),(988,8523620414),(989,2150170653798176453410861072367660),(991,968354193227153534),(994,990882637663740002),(1000,32989308690452),(1003,62129185620016),(1004,7895909078422180773920),(1005,6510329873),(1006,3800470679780835377161),(1007,6510190624),(1010,7248552027),(1011,436893149622231072),(1012,10939277373),(1013,292764215503224854),(1014,6778798157),(1015,4362526770),(1016,130307430326404),(1017,12027736550504988786756),(1018,463924644199129120),(1019,7248289851),(1021,56631426162767),(1022,69825297096763),(1023,1842008535035191302),(1024,103911097409604),(1025,125906699329705),(1026,53331683303456),(1029,6174695484),(1030,67077457584181),(1033,62128917299232),(1035,62129319985231),(1036,99517077823622),(1039,262471701406067351385574752260),(1040,139649251811423),(1041,12148039708),(1042,123709555245213),(1043,14462711280079942893574),(1044,5839020087),(1045,67077793226822),(1047,5838905373),(1049,51682885484599),(1050,67076383744045),(1051,12818243634),(1053,50581092057133),(1055,7248584771),(1057,77077913344508114605703313),(1058,633902376145341804362129260566),(1059,69826371133527),(1061,77380144799411771631214737),(1062,5839020054),(1064,123709487816852),(1065,123709554925716),(1066,3557179421),(1067,4161200181),(1068,6912925715),(1069,2150158270771006118244576951386156),(1070,1153027619291398207),(1071,8523276341),(1072,1157565304919687264),(1074,69826572509278),(1075,60480052543575),(1076,60480052568151),(1077,47832446959624),(1078,6308945939),(1080,56630687973398),(1081,2147647505),(1083,131951059804241),(1086,8523710524),(1087,486444291267665941),(1088,62127776063527),(1089,8523726935),(1090,745559),(1091,6174449693),(1092,252559717614778690169397624836),(1093,5839003656),(1095,30830043577577798159613956),(1096,262463237744553761983627837444),(1097,1819483939358957574),(1101,1008926177124515936),(1102,262470492037476332790507159556),(1103,53332153065540),(1105,17614137148686455198707750115234693166),(1106,262472305979671133941301526556),(1109,6308946002),(1110,8523538514),(1112,119860593524904),(1113,51682885427238),(1114,10847149439983603335191),(1115,59379802447925),(1116,11208220727),(1117,67623992074276),(1127,9445881440274957778999),(1131,5838708756),(1132,423388948615282714),(1134,14905541230839514800181),(1135,572024227247915055),(1138,7121298999746992775313),(1140,572024227046481959),(1141,279805279438672425981776543748),(1146,6912925778),(1152,292763115857379348),(1155,1026926276680384599),(1156,864791192536801334),(1159,43985028784149),(1162,436896996301971476),(1163,122105677222655503660146720),(1165,60480052453383),(1166,572013783363928119),(1167,1946337288),(1168,5838708744),(1169,2150098843603384418177577369354246),(1171,6509740052),(1172,7181353014),(1173,32039854985043497655132164),(1174,12886081569),(1175,69827176570927),(1177,279807394542320903619929587718),(1178,2147663877),(1181,127558718234757),(1183,139652406165558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719864,get4 s2719864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172c0de86db080d 0x1ac3c584710342 0x13341c682bd08aa 0x134c2e081d707e6) (w 0x1714072857b0ba6 0x1ae1b785c702b2 0xfdc0acc3d50579 0x20cc2e241a187ea)) (q (w 0x171c2e983ab07a6 0x22400a41d786de 0x1a0c35184bb058e 0x31c084868701ba) (w 0xfcc1bb838d0b8a 0x17342e081d707ea 0x15ec1b785c709a6 0x9ac0c4824701ca))) (q (q (w 0x1ac13785bd0b2e 0x6f414540158ba6 0x134c26684550902 0x541f2832d0ba6) (w 0x23aa035c36f0b8e 0x8443b080c10816 0x2dc2de8109126a 0x1714035824704de)) (q (w 0x171c2e985c106ee 0xcb4072857b06de 0x1d9c282406b802a 0x8440f488810076) (w 0x2d43bc86ef01ba 0x9bc0c485bd0212 0x17342e0824704d6 0x2dc10540898b2e)))) (q (q (q (w 0x1574063c5c50183 0xfc41a183d30313 0x134c0448071057a 0x15ec23a836f0b8e) (w 0x1ac00a832d01ca 0x1d0c2e240158ba6 0x45c49082cf0156 0x15ec2e986f10682)) (q (w 0x54094855d01ca 0x31a035c36f0b8e 0x1574035807186ee 0xdbc2e380150252) (w 0x157403885c6802b 0x12742e9406b86de 0xfcc1d5848680e3 0x16f4137846d057a))) (q (q (w 0x1c42e582b3119e 0x171403583510252 0xdbc2e384d306ee 0x1ae00a85d10ba6) (w 0x4a40d3815907e9 0xdbc2e384d306a2 0x5600a85d10ba6 0xaf445883cf07e1)) (q (w 0x1c61d081a1068e 0x127c03580150311 0x39c2e540158ba6 0x452035c5d1002a) (w 0xacc10d4089877a 0x3961bf800c818f 0x1c1a075c25101d5 0xecc2394115832e))))) (q (q (q (q (w 0x6261c783dc82b3 0x16fc1e985cf0b89 0x1304267801507da 0x1574378823c8343) (w 0xd4409541d7834e 0x174c26781a100e2 0x26415e82750b86 0x75c2df40718af6)) (q (w 0x1c615e857b00e2 0x89c0f2877f0051 0x2472014c4a90e22 0x62c45d412b8566) (w 0x8ac0c7827f101a 0xa0c19b82d08317 0x50e0a1800c8343 0x320ebc1fd0019))) (q (q (w 0x7fc00641fd8402 0x806120800c83ff 0x2a2101c2030019 0x28400640a983de) (w 0x29e053800c8143 0x320a3c1470019 0x1e0c00641498292 0x86e40c800c83df)) (q (w 0x32115c7690019 0x200c006423f847e 0x7560ea800c8483 0x320e8c1d10019) (w 0x24ec006426b861a 0xd0e22e800c861b 0x321a4c8230019 0x52c006434d8d5e)))) (q (q (q (w 0xd6e21c800c8297 0x321b7c4e50019 0x1bbc2f9400d8266 0x48c3f786068267) (w 0x13542d4844e86ff 0x17411e438b8c7e 0xece1a88569047b 0x68c01c81530c81)) (q (w 0x4a41f984410756 0x124c2b4838d0972 0x66442a823d0e16 0x161c11b84d50766) (w 0x1a6c0c6864082a7 0xfcc01c83ab08aa 0x15a425c81290882 0x135442a823d0926))) (q (q (w 0xe8c1a58587046e 0x54e31f838b02a6 0x2441fc87c503f9 0x2ac00680d70c6e) (w 0x1a442d7815b071a 0x9a418d8221036e 0x129413586410c72 0x15a402e85c50942)) (q (w 0x54c0e881070252 0x35e31f84d50b52 0x15a42c380b5022d 0x35c2f98129024e) (w 0xbe4219863682a7 0x341e583c303d2 0x21f433887790976 0x6e432084a910be)))))) (q (q (q (q (q (w 0x88406781a904e2 0x54c145828d048e 0x135430b85a90c76 0x18fc0ee80d70be6) (w 0x1e3421e400d8b8a 0x4b423f808b042a 0x194c34d86a110fa 0xf2c07b408b8952)) (q (w 0x3de32980d78786 0xb6a0a9c22509bd 0x12a40fd415b89aa 0x2d403e418d83d2) (w 0x14fc0cc837f0ad2 0xa220ccc5f303c6 0x78c41b8199019e 0x9ac17740cf8be6))) (q (q (w 0x18d406781b7050a 0x77426885a9001a 0x18fc23786070c7e 0x6660dd8568819f) (w 0xc6c1d582430fb1 0x75408382ef099a 0x4ca0d1c5a909a2 0x50c10082030122)) (q (w 0x41c00686350346 0x18fc2d484d103aa 0x68e19686b88267 0x6a626683ab091a) (w 0x15320d1c3ab0345 0xb2417d80dd0e6e 0x1e6c01687f50586 0x130430b83f90f42)))) (q (q (q (w 0x68c24584410be6 0x13341d583df0c7e 0x68c21686368347 0x6a421586390222) (w 0x18d409981e3106e 0x13440ee80cf001a 0x17142f9863f0c0e 0x124c25c40cf8942)) (q (w 0x2d42f9413383ea 0x106c36141a3816e 0xb943d3869d0626 0x98c1ca838f1166) (w 0x814001814d09d6 0x33a0a6c0bd076a 0x7f20d4c64101d6 0xedc33f41b98142))) (q (q (w 0x3c61da80f083ab 0x3640be810707dd 0xddc100c78103f7 0x28c03842158156) (w 0x32c29782a7014e 0x22c41c885bd019a 0xeac1e983d10ba6 0x16fa038c0ab06ee)) (q (w 0xaf42bd815b0216 0x5f40fd835100de 0x6b41b840a386ee 0x169c38c879501ba) (w 0x16fc1c681190f2e 0x24c2ae815b06be 0x2442e085cd022e 0x1bc17440cb86ee))))) (q (q (q (q (w 0x28c1a380cb0af6 0x852037c3770156 0x1be038806f057a 0x1bc1cf83cd0401) (w 0x7ea037c3770156 0x1c61af8091016a 0x80c26a850d0909 0x110411085210436)) (q (w 0x15ec27586910202 0xe941a38327057e 0x16f4038838d057a 0x174c1bb8375094e) (w 0x16f2037c06f093e 0xeac038c4a70ce2 0x1be24f85d300de 0x1aa051c0b50a8d))) (q (q (w 0x28c06c85190946 0x244037807101fe 0xaf41af807183c2 0x3dc43240a386ee) (w 0x5403584a908ae 0x17441eb85c10b9a 0x12ac192406b8b96 0x16fc29087190976)) (q (w 0x1ac2bd85c10b9a 0x17441af838d074a 0x28c251830b00de 0x45a035c07106ee) (w 0x16141d6406f816e 0x17142df849d0b96 0x17142df861100d6 0x424491407180d6)))) (q (q (q (w 0x152c44840a38472 0x28c2bd8489046a 0x97c1ab8487056a 0x2dc45683c904ce) (w 0x17142e085cd0e7e 0x28e038801500d6 0x121c15782810d85 0x220c1e4826704be)) (q (w 0x32e39f88850d66 0x21f425484bb05f2 0x17041eb80150146 0x1ac2e280710b9a) (w 0x1ac29985c680d7 0x1c444286c280e3 0x211c2e085cd0566 0xed425483db049e))) (q (q (w 0x19e403585c70626 0x562038c06b0b8e 0x1c400a85bf0242 0x13a2051c06b0b8e) (w 0x24d406e803d807a 0xe3c16c80b706e6 0x173443683dd0cfe 0x542df81210b82)) (q (w 0x28c03585c700e2 0x1c603585c7076e 0x203425d807b0399 0x141c09082ff045e) (w 0x21c0a040a3835a 0x127404d80950b96 0x28c249829103ea 0x17042e6850309e6))))))) (q (q (q (q (q (q (w 0x8bc13f81ad0ba6 0x171c090818b0a52 0x16fa043c0150b7e 0x16fc09080870f66) (w 0x21e03585c7002a 0xb6428382670f71 0x12a43d583950147 0x3362e6838f0b82)) (q (w 0x12b404d809503a5 0xe541c7852b019a 0x1eac2e685c10976 0x21c03585c70952) (w 0x17042e680a2819b 0x1ac2e384a90f56 0xebc0c440a3846a 0x3dc3ef80a281ef))) (q (q (w 0x1ac2e38087019a 0x28e03585c70222 0x171c04383bd0ee1 0x1512043c0a300d6) (w 0x5600a84c11042 0x171c00a84890af5 0x171200ac08700d6 0x3ac2de8071094e)) (q (w 0x17342e080150b7e 0x1ae13386a0802b 0x1c61e183cb05b1 0x52043c1950439) (w 0x23a436a40a38396 0x8ac00a40cd84c6 0x14ac1a2819e81ef 0x11841e2831681ff)))) (q (q (q (w 0x10b400a415b861e 0x67e120801482fb 0xf20b1c1630029 0x8e16882cb0046) (w 0xb3201ec3410389 0x10ac00a41c58086 0x51e0a380148397 0x520bac1750029)) (q (w 0x52400a41438286 0x73633e85368293 0x17d20b5c16b0029 0x5c400a41d38e5a) (w 0x186c32380ea82e3 0xc6418f41e18c12 0x124c37a865b03f7 0x5860b080148403))) (q (q (w 0x15843a382450e45 0x9cc105857f09a6 0x156c2ce80b7105e 0xf4417542158be6) (w 0xca42d5421b879a 0x135401c884b034e 0xcb402e82d08073 0x13540d383ed0aae)) (q (w 0x21f41c687e90a6a 0xddc3758441096e 0x12a414c829d0436 0x127c29b82a50536) (w 0x1af20d3c29b02fa 0x41c2ab805d0f3e 0xddc14d80e10072 0x38626786768073))))) (q (q (q (q (w 0xe42cf87e901d1 0x38429b87f10532 0x1a7c1bb82ab0746 0x150a01cc29b034e) (w 0xf5c06540e18e5a 0x1504176828f0a2e 0x12842dc40cb8072 0x153a0d3c2990196)) (q (w 0x69c2a1849d0eae 0x16e426780390a82 0x32e14d82990196 0x1ec4155842d001d) (w 0xa6409b80150196 0x5bc00a41a78536 0x8760be829a8437 0x1baa065c0cb0555))) (q (q (w 0x167c3f4821d0656 0x32e06581a70532 0x16e43d684cf0b45 0x150414c829b0196) (w 0xd640c440398072 0x127c0e685428197 0x150401c8553094e 0x221449a881e8313)) (q (w 0x69e08880b7076e 0xbb444f828f0a2e 0xaac01c8553053a 0x5342a041898312) (w 0x110425284a30a86 0xda414d84270e9e 0x154c0c482990f62 0x514274414d8072)))) (q (q (q (w 0x80c04a809b032e 0xe3c11082d90a56 0x4ec275887d072a 0x7ca0a2c0910952) (w 0x1fa429a84d105de 0xa640bf829b0442 0xf6402080dc82ff 0x14ac01184e9032e)) (q (w 0x1ea41ca838f05b2 0x5fc25c848f097e 0x25404c809b003e 0x5142dc87b50aae) (w 0x154c0a6854f0882 0xa3c14e87b10072 0x24407b82990a2e 0x5f437540238312))) (q (q (w 0x62414d80230083 0x110402040238532 0x1c2c0bf853709d6 0xa643da85570536) (w 0x108c00f829d0312 0xb42020c0390aa6 0x5bc02980df07b2 0x10400a842d03be)) (q (w 0x155c09b87b10536 0xa740c482990f6a 0xd22020c0390aa6 0x1fa425f41458732) (w 0x3c207859f0882 0x51400a8137085a 0xa643d8829b0082 0x8c01c85530312)))))) (q (q (q (q (q (w 0x8e08886ee801f 0x1a201cc35108d5 0x48c0af4041869e 0x48e21b846880d3) (w 0xd0a09bc43507cd 0x5cc0a54145801e 0x53621b86c28297 0x12f20afc4350a91)) (q (w 0x108c018416f845e 0x5ce25488de8063 0x56a0bfc11103a9 0x76c00a415b8572) (w 0x7360ee80148313 0x520eac4290029 0x18400a41db83be 0x17e02f801480c3))) (q (q (w 0x520aec15d0029 0x10dc202401582da 0x59c01a80e882db 0x77612980b5021e) (w 0xd613e803504f5 0x1b141bb88250151 0x77e1c787448153 0x154a0f9c1490821)) (q (w 0x12a426283bd0152 0x8ae007821d03e6 0x13ac44d823506d5 0xab422080a910fa) (w 0xb9c16e828f04be 0x3c10e81f305c6 0x150a115c22b0f6e 0x7cc11584a710ae)))) (q (q (q (w 0x65a10ec00f043a 0x8743df422b815a 0x8de2318248843b 0x7ca11cc17d0821) (w 0x58c109424182fa 0x145c147892a8427 0xcbc3f382ce848b 0x840f880cb048a)) (q (w 0x8609e80df01ba 0x7c40cb80cb0109 0x21628b828f012a 0x912065c3b10489) (w 0x36406583dd071e 0x4f4042807b0197 0x12d420140218042 0x2160fb81f9092e))) (q (q (w 0x3c1f0838d0e1a 0x37209ec7df0042 0x26c04a8197048a 0xe3c04281f18a56) (w 0x1f7c0108517051e 0x7c2010c13d065e 0x32a042c517051e 0xf741d88085095e)) (q (w 0x1f7c09e832f0042 0x8e409a821c8043 0x3c14d80210a62 0x3c05440218222) (w 0x1c2a010c0210aa6 0x173c2a04085845e 0x5f422840a98042 0x1d4033848d0916))))) (q (q (q (q (w 0x7341a880390102 0x43402985570082 0x36406d801f020e 0x14d426a80b7105e) (w 0x842a0829b0152 0x24400783628073 0xe942d840398072 0xe601085410072)) (q (w 0x154c01083a70a81 0x44403d40418072 0x1041ca8067834e 0x842a08517051e) (w 0x16ca010c0390aa6 0x3ac2a140398f3e 0x145c1478535094e 0xc1c121806c8083))) (q (q (w 0x4a41f9828d0102 0x14c010804109aa 0x1742ab81db06a2 0x16ca01cc29b0072) (w 0xeac1e985370ce2 0x90c04f40398072 0x424086801f0aae 0x135401c80210536)) (q (w 0x6cc100401f8536 0x106106821103d2 0xe400f810f0a69 0x5140e487be803f) (w 0x7e010801f0aa6 0x38201cc49d0a6d 0x7c2a08039094a 0xd543ce81ec8073)))) (q (q (q (w 0x61434983730986 0xfe443382b3017a 0xd542f3855080db 0x216415981ed05f6) (w 0x36c08b809c80eb 0x144c16c84ef0162 0x1d40c182e1068a 0x150c3ee82cf0ff6)) (q (w 0x21643f684ed00da 0xda428b828f0566 0xe42a783f90042 0x10200fc01f0a82) (w 0x12a4129865b0c52 0x90400f85308073 0x3e14d800f0042 0x1940ed81250ea5))) (q (q (w 0xacc2a5888e803f 0x940fb40218086 0x2a012c09b01b6 0x116404640418a3e) (w 0x147c198873a8087 0x15c0cb84e90a56 0x106437f406580b6 0x1b624a80bd0d26)) (q (w 0x2fa040c1d5081d 0x140c05b868b004a 0xe5c2548711060a 0x961e487710982) (w 0x35a046c25904f1 0x219432982651252 0x276254845701ce 0x7da04fc4a30c19)))))))) (q (q (q (q (q (q (q (w 0xa2a054c09503ce 0xaa41b040b184de 0xd7c36081fe817f 0x13f41e480c68197) (w 0xacc170813105b2 0x8140ad86470c36 0x129432240d783a6 0x1aa206bc1d301ae)) (q (w 0x1f42015c02d0056 0x20ac42d40e1844e 0x4f619b88a4826b 0x51612b84630d41) (w 0x1eea0c2c859032d 0x131c34a869b083e 0x74e25483f90e3a 0x11c0c3814302e9))) (q (q (w 0x41403a414382ba 0x1f743f684ed059e 0x142a03ac3f90566 0x82c2b741058252) (w 0x18e0ae8062830f 0x3a0a1c1430029 0x4e00e80190026 0xddc39883110742)) (q (w 0x76022816a8033 0x5761fe842f0435 0xc12880b50069 0x97201ac10f040a) (w 0x37c06c81c300b6 0x7b6087827b04fe 0x26c12e802f0a05 0x92c12a818b012a)))) (q (q (q (w 0x1422017c10f03da 0xfe4221845b06f2 0x7b61598869018a 0x5b20f8c1b302ad) (w 0x221438f81ab078e 0xacc05b810f090e 0x55433d41ab90b2 0x1a02061c2b70186)) (q (w 0x9da015c02b02ee 0x204c03d87df012a 0xac08880230186 0x55619988048057) (w 0x4ba0bbc18911c9 0x169435480e1046a 0x80608d8338825f 0x17d2108c1890ad1))) (q (q (w 0x16d4447421b806a 0xedc45982610192 0x2541ae40c98d1e 0x2d437c893501ba) (w 0x78c088802310ae 0x43c017827a843b 0xc040d2402f845e 0x8e61ca876e834b)) (q (w 0x12da033c17f00cd 0x1e220bfc4bb032a 0x17403b4195844e 0x17c030829a80ef) (w 0x186323821a80bf 0x16c27382230acd 0x36406f80b3015a 0x5c00740b39202))))) (q (q (q (q (w 0xcfa008c01b0022 0x254019401780ba 0x77c0aa80dd0472 0x6e2a58111124e) (w 0x77c03d87df1139 0x8c088854b012a 0x14f2011c0b50186 0x7f411081390292)) (q (w 0x228a019c0a1069a 0x65c166407b914a 0x6f4029816a8437 0x87420e8022837b) (w 0x88e39b86fe8047 0x44a057c0af0df9 0x3720bcc17902be 0x26c04a825d00ee))) (q (q (w 0x9ec0d680b30316 0x1de087822f0e2e 0x247a057c40b015d 0xb1c01140b3816a) (w 0x2d408880dd07be 0x10dc32d89288047 0x132c35641ad8876 0xadc1c042398e3a)) (q (w 0xb415142418562 0xb643ff80d8848b 0x4436c4249816a 0x95e09380188497) (w 0x97611382350a05 0x6da12fc3b10481 0x440e841b78022 0x1a6008806883a3)))) (q (q (q (w 0x142a0b4c01102d1 0x440a142638022 0x4600881048287 0x5d2082c18902d5) (w 0x3b20b2c01502ca 0x86a076c2b308ae 0x215404781e7048a 0x23e1cd852b0a36)) (q (w 0x52133c4410101 0xa74208426982c6 0xf0407188d884d7 0x4841da83de81c7) (w 0x6cc2104271867a 0x9de42f864c84e7 0x9dc10280030439 0x140c02c8222843b))) (q (q (w 0x19a202cc2050006 0x814001885f0056 0xae10e82770c92 0x87631c84a50be5) (w 0x164c0348877039d 0x184c2ff86bf09ae 0x9de01582238a66 0x148c13cc2f50fe5)) (q (w 0x204c21284c90772 0x1ba419e863304e2 0x18b404442718242 0x9c613b864904e2) (w 0xac30084a50cbd 0xbc30a427184e2 0xadc02b82ce84ef 0x17bc044822284fb)))))) (q (q (q (q (q (w 0x97c43942238c92 0x1e4c08f833b002e 0x135c2ca80690aee 0x18c433486490846) (w 0x19a4318860104ee 0xac13886490446 0x1a625285f4802f 0x5c32280170056)) (q (w 0x186c076809c823f 0x17d4326811f0c96 0x6a00bc02b002e 0x127c32486e90346) (w 0x9bc109402b802e 0xbc00d86070156 0x1924374849f0c72 0x1924374801700ce))) (q (q (w 0x26c064402b8056 0x5640d340ab8936 0x18fc330862d0fbe 0xac0888017093e) (w 0x14ac08a84e88057 0x6c0aa80ad05b2 0x192436e838f0fbe 0x185c088833d04fa)) (q (w 0x5c24f83830c7e 0x40c0ce401b8056 0x78c24d80bd0816 0x18d430d80690057) (w 0x1e2034c645093e 0x25437f81b10042 0x1e624d80bd0d1e 0x1e4056c4a10be9)))) (q (q (q (w 0x127c31a861b00d2 0xb62034c01b002e 0x104c40b83551056 0x1a0c03686930ffe) (w 0x2b4159840b017a 0x127c31a861b0c8e 0x1c4409a40ad8c96 0x104c20f881706aa)) (q (w 0x2f4347806d0d26 0x126447a40c98566 0xb3c23b84b8822b 0x34406a871f0826) (w 0x1454110811503ea 0x1c942b586090312 0x18d406485f50566 0x192c323861b093e))) (q (q (w 0x211439c40d1820e 0x43c06841158566 0x6c00b8069015a 0x221c1c9808e802f) (w 0x1a6251836c8037 0x5ec066802900b1 0xa625487110816 0x140a047c10100d1)) (q (w 0x38406f80d90456 0x214c253857e815b 0x24bc38880ad0122 0xddc04784a90052) (w 0x1be404a88888053 0x102c0bd86ef10ae 0xa6014893f03c6 0xa400184a50c45))))) (q (q (q (q (w 0x2e411a80588053 0xa740e240598b4a 0x25406a8365111e 0x96c1d280590122) (w 0x1be42ca854b04c2 0x78c42f80b510ae 0xa41bb80690212 0x217c10e40298eca)) (q (w 0xa600b80290c82 0x166494885f0cc9 0x17bc04e40298052 0x23e377893e80d3) (w 0x24404c88510b29 0x1a4320808f0173 0x574097408f87ae 0x4e4130815100a6))) (q (q (w 0x215c37c854b01b6 0x10540f180b50d52 0x15dc0c4893f019b 0x23c087810d0c2a) (w 0xf5c03486410172 0xa602c8029002e 0xa424f849d0c71 0x6ec10880cc80b3)) (q (w 0x185c31d802f0c0e 0x23e25085f280d3 0x164014849f00d2 0x10c255813c80d3) (w 0x24cc388883b0906 0x96c12e85030d9a 0x30c42b84e104c2 0x18ec1eb808f03c6)))) (q (q (q (w 0x26404a849f0c2e 0xa402c80690136 0x58c0824029802e 0x180430a857700a6) (w 0x82c06d80050cbe 0x10e24d80b7004a 0x1440cb847705a1 0x140c122839d05ae)) (q (w 0x23740b9851d0a5a 0x112413a874b045e 0x195a028c4470886 0x8b4028865f0102) (w 0x110422181e70272 0x5bc04281f503f2 0x3841eb8043045e 0x2f442680c88087))) (q (q (w 0x1f72028c2b3083a 0x21c406d8059892a 0x14435980b70c62 0x10e01480170086) (w 0xb32020c0d30081 0x1a6280852b0ae6 0x1e4015408f8342 0xabc19882ce8057)) (q (w 0x180203cc40d114a 0x197c0ec802b094a 0xdf41904025804a 0x10c01280288173) (w 0x1e40cb853a804b 0xa7c45b84ab073a 0x8bc25984430e66 0x12543ee808e8187))))))) (q (q (q (q (q (q (w 0x121c4388413078e 0x23e159841d016e 0x2292064c051110a 0x3143f6887f06f2) (w 0xacc20e83f90886 0x346313800a819b 0x76401280cd0191 0x10c04d8099012a)) (q (w 0x96014801707ae 0x10e445805910e1 0x1662bf823d0ac1 0x1284064c49d0bf1) (w 0x356014849b004a 0x3662fc80810bed 0x4163bb83410ae1 0xac25080c10ac1))) (q (q (w 0x2c401580c88183 0x134c06081290312 0x1d2c017860c8057 0x3540ec849d0056) (w 0xae0148025002e 0x452017c4a10ac1 0x62405880b7042a 0xd9c269802f0252)) (q (w 0x1c9400b8051004a 0x96014802b0566 0x125c017c8171149 0x2140fa84470962) (w 0x8bc159841d02de 0x116441588a4810b 0x1c7c20983591016 0xacc20e873910e2)))) (q (q (q (w 0x30606980d08163 0x205c11686030035 0x215409984970886 0x6e159841d0132) (w 0x2143ff809b0081 0x2c42c080bb0186 0x2164143801b0b06 0xba00dc2b3083a)) (q (w 0x1c2c24b84b105e2 0xbe159841d03ea 0x2dc2a581ed011d 0x2164070802f110a) (w 0xf5c159841d00a2 0x89c03d402f81de 0xd5422c845b1056 0x1c7c20980b10932))) (q (q (w 0x106159841d10e2 0xbc04d80cd0181 0x3bc15983d70082 0xf5c012801b0d56) (w 0x6e0158029002e 0x1972012c4a70bfd 0x19ba014c01b0946 0x17fa015c0f901f6)) (q (w 0x197424d802f894a 0xdcc07e83528083 0x1bfc0d88021111e 0x26c31680bd0d1e) (w 0x19740178041012a 0xa600d80290c7e 0xbe24f885f0cd1 0xae06f802b01b5))))) (q (q (q (q (w 0x6c31f802f0049 0x1ab41c286a0805f 0xb8409884ad0e3a 0x10607082b302b6) (w 0x134c3ab84a10bfd 0x65441d81d280a3 0x179c45280690932 0xb6404d8099030a)) (q (w 0xb8409880410a56 0x10642c82b302b6 0x19a402881ab0c25 0x5c1eb802f0082) (w 0xa400d86610c5a 0x6e04485ec802f 0x1802014c0cf0c81 0x19d2017c5f3093e))) (q (q (w 0x6d40a640418a96 0x1a6c337838f061e 0xef40e481cf07b6 0xbdc1ff40518952) (w 0x8d4226887c80d3 0x217c02885f480f7 0x21600b84750006 0x185a028c47500a1)) (q (w 0x146028808f894e 0x144058c4a70c69 0x181a028c017010a 0x5c23a8085801a) (w 0x49c09480588187 0x33626a801900b3 0x17cc066808d0bd9 0x14400b800310be)))) (q (q (q (w 0x14425380c2811b 0x102028c3eb011a 0x1832020c0b70792 0x211c323408d894a) (w 0xa5402040cd886e 0x5c23a8051115a 0x146368861a8083 0x33e30a849f0c0d)) (q (w 0x34625084a70c81 0xeec3ef83530491 0x1be401181110762 0x11d4014849f0cca) (w 0x34401781e30006 0x193426a82568047 0xbc08085950046 0xa424f80cf01a2))) (q (q (w 0x10400b84750047 0x18d424f864c81a3 0x18ec30b807681a7 0x199403b40d588ea) (w 0x11d406a849f0c62 0x346020801701a2 0x2ac300800504d1 0x1a3a055c6310cbe)) (q (w 0x92c093860110ba 0x734055864d09aa 0x197c30a85950396 0x188c03386448157) (w 0x82033c49d0cb2 0x1be4436837304c2 0x17e41d581e30d1e 0x92c09383a51086)))))) (q (q (q (q (q (w 0x188c306858d030e 0x20bc0558067016e 0x127400b80d10082 0x10400b882f0156) (w 0x9541c4402181a2 0x9ec13f818b012a 0x152c08e80570f66 0x2dc445810f0b9e)) (q (w 0x5c23a8021045e 0x1f7c11c402181a2 0x4ec08883bd03be 0x217c49480418952) (w 0x19e01084ad01c2 0xa5c210823702ad 0x12b40338293000e 0x217c49484a901c2))) (q (q (w 0xa0c48740678042 0x5e2055c3350fbe 0x44c0ca838f00d2 0x86a034c1e50802) (w 0xe3c120852b0a02 0x26c09d807b106a 0x10425480ab012a 0x25409d892900d2)) (q (w 0xa034c4a90156 0x217c0338069011e 0x19e00b84750042 0x17d2035c46300d5) (w 0x217c0338635094e 0x64253805880cf 0x19c06184d510be 0x180c0204059802e)))) (q (q (q (w 0x10625680e10c1e 0x1fb4009837b03a5 0x3c0a0807307f2 0x20c05482d300fe) (w 0x16040ed8351003e 0x42449684f3032e 0x140c029805b020e 0x1824035802b015a)) (q (w 0x183c07084ad0082 0x214430440138c06 0x24404c80690b02 0x181c301885f0026) (w 0x8400b847500b2 0x4e00b84750046 0x127c332401f87d6 0xc8c03b40238c76))) (q (q (w 0x11d4009801f0046 0x15c0054013802e 0x13c427a84db0a3a 0x21c401f81f08017) (w 0x125c24c88670842 0xacc20e814103ee 0x152c0c88416803f 0x216405e86a90b4a)) (q (w 0xfe07082b3083a 0x125c43381f10841 0xb40fc81f7046a 0x1074000805b059a) (w 0x4ca000c0e10566 0x2c00f82350326 0x38401f80750002 0x1acc23a88590566))))) (q (q (q (q (w 0xd543ce816c8003 0x1a4c39c871f070a 0xacc05e868f00da 0x9cc0b6400b90b2) (w 0x1c7c24a83550632 0x2164159873910e2 0x3040818826803f 0x26c005801f0176)) (q (w 0xacc23a86b30002 0x154425684668003 0x3840d984fd02ae 0x7644338421116a) (w 0x1c14b8829109a 0xacc20e800105aa 0x8400b84750026 0x18fc24f86688003))) (q (q (w 0x165424f8586800f 0x4e1ca82068017 0x1e8200bc0850c69 0x1c7200fc2830896) (w 0xd2010c86905c2 0x8c01a402d835a 0x10605380be807f 0x5940ba812900c5)) (q (w 0x135400c830d002a 0x524251817d039a 0x69420840578002 0x40a481d50102) (w 0x5ac05181b680b3 0x4024804f03ae 0xd541c980e28093 0x16e13587b4809f)))) (q (q (q (w 0x52030c0610c11 0x5f40f081cd1172 0x40a4867d0c96 0x19e07580ce80c7) (w 0x18c01182050006 0x2c02980b280d3 0x76c03484f702ea 0x34c24f805b0aee)) (q (w 0x524031800702fa 0x81400181a90002 0x1832003c0630046 0x16e000858d09ee) (w 0x18e10280030139 0x19f403184a30c89 0x161c27b860680d3 0x18d419e84530096))) (q (q (w 0x1c0a480690c76 0x427b404b8002 0x114c005806700d3 0x12c01180d3067a) (w 0x5241028003000e 0x2440fe40078002 0x5d4029886b0097 0x40a4817d039a)) (q (w 0x19e02a800680a7 0x182424e85850c89 0x19c326864b00a6 0xe1a035c0070e5a) (w 0x3743c280930e56 0xe641008915012e 0x2f410280030236 0x19c0f0406d8002))))))))) (q (q (q (q (q (q (q (w 0x1914159870280e7 0x5d40b581d502a2 0x45c2b5818900be 0x1cc03480330b12) (w 0x2f4035847500ce 0x1e0008149000e 0x3fa016c02d007d 0xf2c1e1841b0262)) (q (w 0x19c401b84dd0376 0x27c019c2050006 0xb406780170c1e 0xb600383d707fa) (w 0x1972020c0010081 0x19a433084a30066 0xb4006849f00ae 0x1c1eb820507fa))) (q (q (w 0x43c12882fc801b 0x160202fc62b005b 0x244052868301e6 0x13ac43e82210406) (w 0x4ac30680810882 0x1832033c0010292 0x185424e84cf0eae 0x14e029805f00ce)) (q (w 0x19e02986610069 0x1972035c00103ad 0x524095887d04ce 0x218413140738002) (w 0x1ac11080730cd2 0x164c08b85750252 0x14c033861300d2 0xf5c0a4800d017a)))) (q (q (q (w 0x53a006c001000e 0x14e1028003035a 0xfa033c0af122d 0x1a4303403f80a6) (w 0x18a029c00101ca 0x128c2c3406387ae 0x102c44740738b1a 0x137449789350eba)) (q (w 0xc05a82650212 0x18c0398077840a 0x52401f80530952 0x12c37740638002) (w 0x2c025c0010212 0x52401f805300c6 0x16409f403f8002 0x405281490102))) (q (q (w 0x18e016803e80a7 0x8cc08c877d00cd 0x18e102800300c6 0x5fa033c72d007d) (w 0xd5422c885b114a 0x824209882b070a 0xacc3b08871083a 0x50a039c2050006)) (q (w 0xb040a581810336 0x1640f9830106de 0x11d40a481d50102 0x1cc02d40598002) (w 0xd5403280b280b7 0x21c420e84131056 0x81400182b310b2 0x134c0084065817a))))) (q (q (q (q (w 0x197c306856f0023 0x16402d811700ca 0xfc05e806300ce 0xff400383d7001a) (w 0x6e2003c0010292 0xbcc0af400d8002 0x114c3af84eb02fe 0xfe25487ab0732)) (q (w 0x16e223839b09d5 0x532008c0010021 0x4c1c784fd018e 0xf740ac824f019a) (w 0xf5c1da884707b6 0x1a400d40638952 0x5242fa85fb0006 0x6e0008007005e))) (q (q (w 0xe6408d86dd007d 0xff4017801b0afe 0x6e00385f50006 0xfe1da881300c5) (w 0x1c2fa80550035 0xe6c0c781368037 0x1963d7869110fa 0x17b40a281190eb2)) (q (w 0x17fc25180570bf2 0x17cc072857f07fa 0x3a202bc001005e 0x122033c5ed0eb2) (w 0x17e400787270756 0x15c03384a3001a 0x10407284a90292 0xbc00d85f306ee)))) (q (q (q (w 0x2422020c001000e 0x126000814900d2 0xc24e81ab0bf1 0x18040a480690bda) (w 0x68c02140578002 0x1582021c3670006 0x14c2208125007a 0x11d402185f901b2)) (q (w 0x1a42f6804900ae 0x40a483fd074a 0x1d643c68064807b 0x12a42bf87190232) (w 0xc34023800e8093 0x7340068175002a 0x11d40be80490bda 0x11e000814907fa))) (q (q (w 0xe1448d88930e91 0xacc07384570a4e 0x16c02c85f905c2 0xc02385ff063a) (w 0x17e2023c57f0bf6 0x11c300849d0086 0xc3410f4049807a 0x7340088175002a)) (q (w 0x5240be80490bda 0x401e80470c02 0xe6c30288aa8093 0x12e425f85050922) (w 0x10c06c84410fee 0x1c643ac81c3037e 0x14e2bf85fb0006 0x4405b81170ac1)))))) (q (q (q (q (q (w 0x1242ff80530bda 0xf42bf80470c02 0x104000814907fa 0x112003c01b000e) (w 0x58400a817102d2 0x6e30b809c802b 0x119400d84a10c81 0x129431c85870c7e)) (q (w 0x3c0cf801502fa 0x2941ad8149001a 0x6e00084a701ee 0x165201ec8d70b25) (w 0x1062c680ed0942 0x43c38c81bd01bd 0xf446b8040808b 0x3dc05280910036))) (q (q (w 0x3c00a817d094a 0x5240cf835b001a 0x13c07a40158002 0x6e02d84a90e7e) (w 0x7f2003c015000d 0x40ff40158002 0x10600080a4807b 0x29a023c0010141)) (q (w 0x40db40498002 0x15e00084fe80a7 0x8fa02cc00103dd 0x40e8405b8002) (w 0x19e000823a80cb 0x862039c00101c9 0x40f5407b8002 0x20600080f080ff)))) (q (q (q (w 0x90a041c0010911 0x40a340858002 0x600080ca811f 0x1a84112823103f5) (w 0x3aa04ac2df0cde 0x10dc0ee40978006 0x26612980030d42 0x2600480570099)) (q (w 0x136260861d0f71 0x184026867d0bd9 0x11c024800e809b 0x1240478014808f) (w 0x15e253804c8093 0x24a402b86170111 0x134058804d040a 0x15c253860680af))) (q (q (w 0x1f6c2b0404d809a 0x2143dc824702ee 0x129c33e857f077a 0x17ec1de803080af) (w 0x13425380570cfa 0x1863f6852a80af 0x42401d893509c2 0x125c04185890166)) (q (w 0x13743ae83cb0786 0x2d413286710752 0x1c32186470c36 0x13402b84a70bea) (w 0x130438080308077 0x18d404185870c76 0x1cb4018c03b009a 0xfa41ed80208077))))) (q (q (q (q (w 0xed41fc866f049a 0x18a427140218952 0x17b42fb81210042 0x1c25483b50006) (w 0x484028803e8043 0x60c046403f8062 0xec010803f0062 0x10fc2bf40218062)) (q (w 0x15142c18062807f 0x20c0888031076a 0x241a010c0210076 0x11141f4403b800e) (w 0x1f943fe83db0d5a 0x1a6c0da84370efe 0xed43bd812d0cde 0x13600384430952))) (q (q (w 0xee01080310076 0x194404180810b15 0x13400382750c3e 0x8601d80210062) (w 0x8601080d70061 0x194401083d70065 0x128c3274031800e 0xc600386370062)) (q (w 0x1c2fb84a70c6d 0xce38d80318062 0x15b201dc72d0061 0x20c094858b00de) (w 0x182c01d85f700ca 0xc401086550066 0x7c3564031800e 0xc641e180950067)))) (q (q (q (w 0x1b1c350866f0f1a 0x12a431487af04b2 0x7c0c6403b8062 0xec07d8039041a) (w 0x1a9412984a90c52 0xc35084370062 0x140a01cc253040a 0x1ecc01d878d0012)) (q (w 0x12a4314810f02ce 0xe449480098062 0xfa4019831e8073 0xf0c0d9849703d2) (w 0x13741d484370796 0x81400180370ce2 0x2ba019c4a90062 0x17b201dc2050006))) (q (q (w 0x244000404d894e 0x4a42b0805d0056 0x12a41bb8019094e 0xe4026802109aa) (w 0x18ec01a40018066 0x6600086070002 0x6400bc275002d 0x66000802107ae)) (q (w 0x181c00c863b0011 0xf5c00080170002 0xcc01240018042 0x8e2000c0010c7e) (w 0x41e488850ee2 0x5e14a88ac8013 0x2200cc4371105 0xfe400f815b07d2))))))) (q (q (q (q (q (q (w 0xc400c80170952 0xc1418a40098002 0xf2444184870ee2 0x12541f440178002) (w 0x400488ad002e 0x10401e40018062 0x1ac4039857e8013 0x401089290bee)) (q (w 0x5e04c80070006 0x1494038827909d5 0x54c1e5847b08f2 0x24bc073866f0d42) (w 0x1dec12c85ad0d8e 0x43c00380010952 0x5e00b82051252 0x21f411080090a71))) (q (q (w 0x18dc000844304ea 0x17da004c007002e 0x1c0008457006e 0x88409c806a802f) (w 0x5c221877f0f36 0x1dc2c540178002 0x1c000802100e6 0x1c00b85f70952)) (q (w 0x1ac4039858c803f 0x128c00080210cb2 0x129c0018017003e 0x1ac40418586802f) (w 0x24303863b0c2e 0x1c00080170c6e 0x17da00bc71b0013 0x7e00380090e5a)))) (q (q (q (w 0xa040338283010d 0x4b401083d70d62 0x422184a908be 0x6600c8008804b) (w 0x2f41df82170049 0x4221887d002e 0x20c2bf40258012 0x6435880250bda)) (q (w 0xc00b8001003e 0x162c18e801a803f 0x187c328860b0106 0x24010800107ae) (w 0x1632004c007002e 0x115c01e8041094a 0x88400c86b10116 0x24221883f10fa))) (q (q (w 0xba000c01f0002 0x260008023012e 0x5e004805f0085 0x11c2ca81610089) (w 0x1400a80910082 0x5600b84a10002 0xc300866501d5 0xa7440040178002)) (q (w 0x1c020836300b2 0x6e01680088033 0xb1403f849d0c9d 0x83c24b84990d26) (w 0x1cac3b3888f09ea 0x3743f589350126 0x2f400d81190216 0x5c0048003002a))))) (q (q (q (q (w 0x540644009800e 0x199a004c009002e 0x260008009002a 0x14034804b0b29) (w 0x400486150c02 0x28c136801c802b 0x34007805302c2 0x1854002804900d6)) (q (w 0x1600080150012 0x127c00480550051 0x1a02006c001000a 0x1444007c2a1004e) (w 0x17b4305860f0886 0x1c004849f0c0e 0x2a00ac005001a 0x4a005c00108a6))) (q (q (w 0xc640e3807b0a1e 0x11f40d783090642 0x110c03e87d7001e 0x2f4036858b0b1e) (w 0x54041800b007e 0x3419e80030012 0x1274306400b800e 0x133c00485ed0eae)) (q (w 0x127c01486090c26 0x360008009000a 0x17d424e87570c89 0x17dc3ab864e801f) (w 0x1d5c0c34013800e 0x5403a85f8802b 0x4424e81a30026 0x127c0148003001e)))) (q (q (q (w 0x400288610012 0x1022006c00b001a 0xaec15987ed0542 0xfe406288590f42) (w 0x125c030400f8886 0x13ec1908303078e 0xec49a8093032e 0x235c02780b30816)) (q (w 0x3e00780bd0212 0x17415080b900f1 0x49400c40138e82 0xe9402d80130ac6) (w 0x110c30780ef0082 0x1824305849f0c0e 0x160200ac0070012 0x183c05e8015001e))) (q (q (w 0x2430385ed0c16 0x1424f800b0006 0x66200ac007001a 0x127c01786350022) (w 0x45c2b640178002 0x190c2c580bd0022 0x18f2003c0070bee 0x70403d40198452)) (q (w 0x15643a880130612 0x110c2c4858f0022 0x6e323800e8027 0x6c0088105001d) (w 0x2600480bd0026 0x70415982af0245 0x1d44392847d0612 0x6400885610682)))))) (q (w 0x110c004857f0bea 0x540418017000e 0x340058003000a 0x284a10002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h20 h28 h36 h44 h52 h58 h59 h60 h62 h64 h76 h79 h92 h106 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2719864 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4064⟩,⟨Z405,Z1634,(R (R (R Z2884 u52 52) u64 64) u184 184),Z405⟩,⟨(R (R u15 Z745 15) u143 143),(R u101 Z1937 101),Z3519,(R (R u15 Z745 15) u143 143)⟩,⟨(R u85 Z1062 85),(R u37 Z2287 37),Z3946,(R u85 Z1062 85)⟩⟩,⟨⟨Z35,Z1500,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4088⟩,⟨(R u106 Z495 106),(R u36 Z1728 36),(R u123 (R u121 Z3038 121) 123),(R u106 Z495 106)⟩,⟨(R u12 Z796 12),(R u101 Z1986 101),Z3645,(R u12 Z796 12)⟩,⟨(R u85 Z1109 85),(R u106 Z2362 106),Z3989,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1537,Z2753,Z4132⟩,⟨Z528,(R Z1814 u100 100),Z3211,Z528⟩,⟨(R Z906 u20 20),(R u36 Z2030 36),Z3756,(R Z906 u20 20)⟩,⟨Z1192,(R u15 Z2395 15),(R Z4020 u20 20),Z1192⟩⟩,⟨⟨Z179,(R u15 Z1570 15),Z2823,Z4154⟩,⟨Z618,(R u101 Z1892 101),Z3321,Z618⟩,⟨Z970,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3902,Z970⟩,⟨Z1228,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4042,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1358,Z2583,Z4070⟩,⟨(R u1 Z415 1),Z1656,Z2908,(R u1 Z415 1)⟩,⟨(R u15 (R u12 Z778 12) 15),(R u101 Z1941 101),Z3545,(R u15 (R u12 Z778 12) 15)⟩,⟨Z1076,(R u101 Z2317 101),Z3952,Z1076⟩⟩,⟨⟨(R u1 Z43 1),(R u62 Z1510 62),Z2677,Z4092⟩,⟨(R Z506 u76 76),(R u106 Z1758 106),(R u62 (R u57 Z3106 57) 62),(R Z506 u76 76)⟩,⟨Z823,(R u101 Z1998 101),Z3663,Z823⟩,⟨Z1129,(R u106 Z2373 106),Z3998,Z1129⟩⟩,⟨⟨(R u65 Z118 65),Z1554,(R u62 Z2768 62),Z4136⟩,⟨Z532,(R u36 Z1831 36),(R (R (R Z3234 u59 59) u64 64) u191 191),Z532⟩,⟨Z924,Z2046,Z3816,Z924⟩,⟨(R Z1205 u20 20),(R u15 Z2401 15),(R Z4026 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨Z288,Z1580,Z2832,Z4164⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1901 101),Z3327,(R (R Z666 u69 69) u79 79)⟩,⟨Z1028,Z2181,Z3908,Z1028⟩,⟨(R u57 Z1248 57),Z2472,Z4046,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2591 u113 113) u122 122),Z4074⟩,⟨Z459,(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),Z459⟩,⟨(R u15 (R u12 Z784 12) 15),(R u37 Z1961 37),Z3557,(R u15 (R u12 Z784 12) 15)⟩,⟨(R u21 Z1081 21),Z2333,Z3956,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u62 Z1515 62),(R (R Z2698 u100 100) u124 124),Z4101⟩,⟨(R u12 Z516 12),(R u36 Z1771 36),(R u57 Z3118 57),(R u12 Z516 12)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2017 36),Z3670,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1140 21),(R u15 Z2386 15),Z4004,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u15 Z1559 15),(R Z2803 u126 126),Z4142⟩,⟨(R u12 Z566 12),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3299,(R u12 Z566 12)⟩,⟨Z936,Z2057,Z3825,Z936⟩,⟨Z1217,Z2413,(R Z4030 u20 20),Z1217⟩⟩,⟨⟨(R Z323 u5 5),Z1588,Z2849,(R Z323 u5 5)⟩,⟨Z674,(R u37 Z1907 37),Z3488,Z674⟩,⟨(R Z1039 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3912,(R Z1039 u92 92)⟩,⟨Z1305,Z2484,Z4052,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1456 21),Z2610,Z4084⟩,⟨(R u12 Z471 12),(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),(R u12 Z471 12)⟩,⟨(R u12 Z789 12),(R u37 Z1972 37),Z3632,(R u12 Z789 12)⟩,⟨(R u85 Z1104 85),(R u62 Z2345 62),Z3984,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R u62 Z1520 62),(R u37 (R u21 Z2719 21) 37),Z4126⟩,⟨(R u12 Z520 12),Z1782,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u12 Z520 12)⟩,⟨Z883,Z2025,Z3742,Z883⟩,⟨(R u85 Z1166 85),Z2390,Z4016,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u15 Z1563 15),Z2812,Z4148⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),(R (R Z3313 u124 124) u126 126),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z959 u20 20),(R Z2086 u42 42),Z3896,(R Z959 u20 20)⟩,⟨Z1223,Z2450,Z4036,Z1223⟩⟩,⟨⟨Z400,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2863,Z400⟩,⟨(R u15 Z730 15),(R u37 Z1913 37),Z3501,(R u15 Z730 15)⟩,⟨(R u21 Z1046 21),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3942,(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z4058,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1339 u89 89) u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4065⟩,⟨Z406,(R Z1653 u92 92),(R (R (R Z2885 u52 52) u64 64) u184 184),Z406⟩,⟨(R (R u15 Z746 15) u143 143),(R u101 Z1938 101),Z3521,(R (R u15 Z746 15) u143 143)⟩,⟨(R u85 Z1068 85),(R Z2299 u173 173),Z3947,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z37 1),Z1501,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4089⟩,⟨(R u106 Z503 106),(R Z1737 u42 42),(R u123 (R u121 Z3039 121) 123),(R u106 Z503 106)⟩,⟨Z817,(R u101 Z1987 101),Z3649,Z817⟩,⟨(R u85 Z1110 85),(R u106 Z2366 106),Z3991,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1538,(R u62 Z2764 62),Z4133⟩,⟨(R u15 Z529 15),(R u36 Z1819 36),Z3231,(R u15 Z529 15)⟩,⟨Z920,Z2031,Z3769,Z920⟩,⟨Z1197,(R u15 Z2398 15),(R Z4021 u20 20),Z1197⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1571,Z2824,Z4155⟩,⟨(R u15 Z622 15),(R u101 Z1894 101),Z3322,(R u15 Z622 15)⟩,⟨Z971,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3903,Z971⟩,⟨(R u57 Z1239 57),Z2463,Z4043,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2586,Z4071⟩,⟨(R u1 Z421 1),(R Z1657 u92 92),Z2909,(R u1 Z421 1)⟩,⟨(R u15 Z780 15),Z1958,Z3546,(R u15 Z780 15)⟩,⟨(R u21 Z1077 21),(R (R Z2325 u105 105) u125 125),Z3953,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z44 1),Z1511,Z2680,Z4093⟩,⟨Z512,(R Z1761 u100 100),(R u62 (R u57 Z3111 57) 62),Z512⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z2000 101),Z3665,(R (R Z824 u76 76) u79 79)⟩,⟨(R u21 Z1130 21),Z2382,Z4000,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u15 Z1556 15),(R u62 Z2770 62),Z4137⟩,⟨Z554,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R Z3236 u59 59) u64 64) u191 191),Z554⟩,⟨Z929,Z2051,Z3820,Z929⟩,⟨Z1213,(R u15 Z2402 15),(R Z4027 u20 20),Z1213⟩⟩,⟨⟨(R Z296 u69 69),Z1583,Z2837,(R Z296 u69 69)⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 (R Z1904 u69 69) 101),Z3328,(R (R Z668 u69 69) u79 79)⟩,⟨(R Z1036 u92 92),Z2183,Z3909,(R Z1036 u92 92)⟩,⟨(R u57 Z1251 57),Z2478,Z4049,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1388 u89 89) u92 92),(R (R Z2592 u113 113) u122 122),Z4075⟩,⟨(R u12 Z460 12),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),(R u12 Z460 12)⟩,⟨(R u15 Z785 15),(R u37 Z1969 37),Z3559,(R u15 Z785 15)⟩,⟨(R u21 Z1083 21),(R u62 Z2339 62),Z3957,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u62 Z1516 62),Z2700,Z4102⟩,⟨(R u15 (R u12 Z517 12) 15),(R u36 Z1773 36),(R u62 Z3166 62),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2019,Z3689,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1142 21),Z2387,Z4007,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1560,(R Z2804 u126 126),Z4143⟩,⟨(R u12 Z567 12),(R u37 Z1874 37),Z3300,(R u12 Z567 12)⟩,⟨Z954,(R Z2059 u100 100),Z3854,Z954⟩,⟨Z1218,Z2414,(R Z4033 u20 20),Z1218⟩⟩,⟨⟨Z333,(R Z1605 u79 79),Z2858,Z333⟩,⟨Z687,(R u37 Z1908 37),Z3491,Z687⟩,⟨(R Z1040 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3913,(R Z1040 u92 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2485,Z4055,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1475 85),Z2613,Z4085⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1698 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z473 12)⟩,⟨(R u12 Z790 12),(R u37 Z1974 37),Z3635,(R u12 Z790 12)⟩,⟨(R u85 Z1106 85),(R u62 Z2349 62),Z3985,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1521,(R u37 (R u21 Z2720 21) 37),Z4127⟩,⟨(R u12 Z521 12),Z1785,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u12 Z521 12)⟩,⟨Z901,Z2026,Z3745,Z901⟩,⟨(R u85 Z1171 85),(R u15 Z2391 15),(R Z4017 u20 20),(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u15 Z1565 15),Z2813,Z4149⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1889 101),Z3317,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z967,(R u106 Z2154 106),Z3899,Z967⟩,⟨Z1225,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4037,Z1225⟩⟩,⟨⟨Z401,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2869,Z401⟩,⟨(R u15 Z731 15),(R u101 Z1932 101),Z3505,(R u15 Z731 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2276,(R Z3943 u20 20),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1335 u89 89) u92 92),Z2511,Z4059,(R (R Z1335 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1341,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4066⟩,⟨(R u1 Z408 1),(R Z1654 u92 92),Z2906,(R u1 Z408 1)⟩,⟨(R (R u15 Z747 15) u143 143),(R u101 Z1939 101),Z3524,(R (R u15 Z747 15) u143 143)⟩,⟨(R u85 Z1073 85),(R u101 Z2304 101),Z3948,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z38 1),(R u62 Z1504 62),(R Z2643 u113 113),Z4090⟩,⟨(R u106 Z504 106),(R u106 Z1755 106),(R u123 (R u121 Z3040 121) 123),(R u106 Z504 106)⟩,⟨Z818,(R u101 Z1988 101),Z3651,Z818⟩,⟨(R u85 Z1111 85),(R u106 Z2368 106),Z3992,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1540,Z2765,Z4134⟩,⟨(R u15 Z530 15),(R u36 Z1822 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u15 Z530 15)⟩,⟨Z922,Z2035,Z3810,Z922⟩,⟨Z1202,Z2399,(R Z4024 u20 20),Z1202⟩⟩,⟨⟨Z284,(R u15 Z1572 15),Z2829,Z4160⟩,⟨Z654,(R u101 Z1896 101),Z3323,Z654⟩,⟨Z988,(R (R u106 Z2169 106) u122 122),Z3904,Z988⟩,⟨(R u57 Z1242 57),Z2466,Z4044,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2588 u113 113) u122 122),Z4072⟩,⟨(R u65 Z434 65),(R Z1658 u92 92),Z2910,(R u65 Z434 65)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u37 Z1959 37),Z3547,(R u15 (R u12 Z782 12) 15)⟩,⟨(R u21 Z1078 21),Z2329,Z3954,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1512,Z2686,Z4095⟩,⟨(R u15 (R u12 Z513 12) 15),Z1765,(R u62 (R u57 Z3112 57) 62),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2011,Z3666,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1131 21),Z2383,Z4002,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1557,(R u62 Z2771 62),Z4140⟩,⟨Z558,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z3261 u125 125),Z558⟩,⟨Z930,Z2052,Z3821,Z930⟩,⟨Z1215,Z2409,(R Z4028 u20 20),Z1215⟩⟩,⟨⟨(R Z298 u69 69),Z1584,Z2840,(R Z298 u69 69)⟩,⟨(R (R Z670 u69 69) u79 79),Z1905,Z3384,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z1037 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3910,(R Z1037 u92 92)⟩,⟨Z1256,Z2482,Z4050,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1449 21),Z2594,Z4078⟩,⟨(R u12 Z462 12),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),(R u12 Z462 12)⟩,⟨(R u15 Z787 15),(R u37 Z1970 37),Z3598,(R u15 Z787 15)⟩,⟨(R u21 Z1085 21),(R u62 Z2343 62),Z3960,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u62 Z1518 62),(R u37 (R u21 Z2710 21) 37),Z4124⟩,⟨(R u15 (R u12 Z518 12) 15),(R u36 Z1774 36),(R u62 Z3178 62),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2022 36),Z3694,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1144 21),Z2388,Z4008,(R u21 Z1144 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u15 Z1561 15),Z2806,Z4144⟩,⟨(R u12 Z576 12),(R u37 Z1878 37),Z3310,(R u12 Z576 12)⟩,⟨Z956,(R u57 Z2076 57),Z3866,Z956⟩,⟨Z1219,Z2416,Z4034,Z1219⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1606,Z2859,(R (R Z352 u69 69) u79 79)⟩,⟨Z718,(R u37 Z1910 37),Z3495,Z718⟩,⟨(R Z1041 u92 92),(R Z2218 u105 105),Z3914,(R Z1041 u92 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2486,Z4056,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1481 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4086⟩,⟨(R Z484 u42 42),Z1712,(R u123 (R u121 Z3036 121) 123),(R Z484 u42 42)⟩,⟨(R u12 Z794 12),(R Z1983 u167 167),Z3639,(R u12 Z794 12)⟩,⟨(R u85 Z1107 85),(R Z2351 u42 42),Z3986,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1527,(R u101 (R u85 Z2736 85) 101),Z4128⟩,⟨(R u12 Z522 12),Z1791,(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u12 Z522 12)⟩,⟨Z903,(R u36 Z2028 36),Z3746,Z903⟩,⟨Z1182,(R u15 Z2392 15),(R Z4018 u20 20),Z1182⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1566,Z2814,Z4150⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1890 101),Z3318,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z968,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z3900 u20 20),Z968⟩,⟨Z1226,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4040,Z1226⟩⟩,⟨⟨Z402,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),Z402⟩,⟨(R u15 Z734 15),(R u101 Z1933 101),Z3506,(R u15 Z734 15)⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3944,(R u85 Z1060 85)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2541,Z4060,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1353,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4069⟩,⟨(R u1 Z411 1),(R Z1655 u92 92),Z2907,(R u1 Z411 1)⟩,⟨Z777,(R u101 Z1940 101),Z3525,Z777⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2311 101),Z3951,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u62 Z1507 62),Z2674,Z4091⟩,⟨(R u106 Z505 106),(R u106 Z1756 106),(R u123 (R u121 Z3041 121) 123),(R u106 Z505 106)⟩,⟨Z819,(R u101 Z1996 101),Z3661,Z819⟩,⟨(R u85 Z1112 85),Z2370,Z3997,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1553,(R u62 Z2767 62),Z4135⟩,⟨(R u15 Z531 15),(R u36 Z1825 36),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u15 Z531 15)⟩,⟨Z923,Z2045,Z3813,Z923⟩,⟨(R Z1203 u20 20),(R u15 Z2400 15),(R Z4025 u20 20),(R Z1203 u20 20)⟩⟩,⟨⟨Z287,(R u15 Z1573 15),Z2830,Z4161⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1898 101),Z3325,(R (R Z665 u69 69) u79 79)⟩,⟨Z1016,Z2170,Z3905,Z1016⟩,⟨(R u57 Z1245 57),Z2469,Z4045,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2589 u113 113) u122 122),Z4073⟩,⟨(R u65 Z443 65),Z1659,(R u57 Z2923 57),(R u65 Z443 65)⟩,⟨(R u15 (R u12 Z783 12) 15),(R u37 Z1960 37),Z3551,(R u15 (R u12 Z783 12) 15)⟩,⟨(R u21 Z1080 21),(R u62 Z2332 62),Z3955,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u62 Z1513 62),(R (R Z2694 u100 100) u124 124),Z4096⟩,⟨(R u12 Z515 12),(R u36 Z1770 36),(R u57 Z3117 57),(R u12 Z515 12)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2016 36),Z3668,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1133 21),Z2385,Z4003,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1558,Z2776,Z4141⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3298,(R (R Z560 u76 76) u79 79)⟩,⟨Z934,Z2053,Z3823,Z934⟩,⟨Z1216,Z2411,(R Z4029 u20 20),Z1216⟩⟩,⟨⟨Z300,Z1586,Z2841,Z300⟩,⟨Z671,(R u37 Z1906 37),Z3417,Z671⟩,⟨Z1038,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3911,Z1038⟩,⟨Z1288,Z2483,Z4051,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1452 21),Z2606,Z4083⟩,⟨(R u12 Z470 12),(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),(R u12 Z470 12)⟩,⟨(R u12 Z788 12),(R u37 Z1971 37),Z3613,(R u12 Z788 12)⟩,⟨(R u85 Z1103 85),Z2344,(R Z3982 u20 20),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u62 Z1519 62),(R u37 (R u21 Z2716 21) 37),Z4125⟩,⟨(R u15 (R u12 Z519 12) 15),(R u36 Z1775 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2023 36),Z3703,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),(R u15 Z2389 15),Z4010,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1562,Z2811,Z4147⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u37 Z1882 37),(R (R Z3311 u124 124) u126 126),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,⟨(R Z957 u20 20),(R u57 Z2080 57),Z3868,(R Z957 u20 20)⟩,⟨Z1222,Z2435,Z4035,Z1222⟩⟩,⟨⟨Z359,Z1609,Z2862,Z359⟩,⟨Z723,(R u37 Z1911 37),Z3500,Z723⟩,⟨(R u21 Z1044 21),(R u106 Z2250 106),Z3917,(R u21 Z1044 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2487,Z4057,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1487 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4087⟩,⟨(R u106 Z492 106),(R u36 Z1724 36),(R u123 (R u121 Z3037 121) 123),(R u106 Z492 106)⟩,⟨(R u12 Z795 12),(R u101 Z1985 101),Z3641,(R u12 Z795 12)⟩,⟨(R u85 Z1108 85),(R u106 Z2356 106),Z3988,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1529,(R u101 (R u85 Z2742 85) 101),Z4129⟩,⟨(R u15 Z525 15),Z1809,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u15 Z525 15)⟩,⟨(R Z904 u20 20),(R u36 Z2029 36),Z3747,(R Z904 u20 20)⟩,⟨Z1191,Z2394,(R Z4019 u20 20),Z1191⟩⟩,⟨⟨Z173,(R u15 Z1569 15),Z2815,Z4153⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 Z1891 101),Z3319,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z969,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3901,Z969⟩,⟨Z1227,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4041,Z1227⟩⟩,⟨⟨Z404,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),Z404⟩,⟨(R u15 Z743 15),(R u101 Z1936 101),Z3517,(R u15 Z743 15)⟩,⟨(R u85 Z1061 85),(R u37 Z2281 37),Z3945,(R u85 Z1061 85)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2548,Z4061,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
