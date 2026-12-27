import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (lf 57349) (lf 16711606453) (lf 53332555735073) (lf 3260721)) (node (lf 11745222791) (lf 98531217821735768159698950) (lf 1117024664621465768) (lf 138548129792016)) (node (lf 86321998758028) (lf 8781650092566125265038) (lf 67076786634802) (lf 138550545711156)) (node (lf 1433773) (lf 123709622509781) (lf 69826371108926) (lf 15301697636))) (node (node (lf 2483101701) (lf 12550824091) (lf 59930162274341) (lf 3342661)) (node (lf 10134659219) (lf 57179973910536) (lf 68727060930605) (lf 138548935098396)) (node (lf 6509830161) (lf 123709085556881) (lf 16980582645) (lf 14228676692)) (node (lf 15906218149) (lf 16846119067) (lf 2072817) (lf 16912449643))) (node (node (lf 2617434119) (lf 1597507) (lf 495453140528414758) (lf 3277149)) (node (lf 5838659603) (lf 1679437) (lf 62129856897103) (lf 1925283)) (node (lf 125905424130181) (lf 14430134419) (lf 16577781943) (lf 16912449603)) (node (lf 130853629116558) (lf 105180088500219139439820828) (lf 3350935) (lf 130853629116558))) (node (node (lf 1140924421) (lf 55531042086981) (lf 7047274597) (lf 3342703)) (node (lf 262166) (lf 7449747535) (lf 9372026984762365821102) (lf 16107503728)) (node (lf 127005875364007) (lf 52232641470487) (lf 2072701) (lf 126458199326806)) (node (lf 32988906012708) (lf 123710025162959) (lf 3326245) (lf 32988906012708)))) (node (node (node (lf 9518817198302440767492) (lf 1482921) (lf 53332488618016) (lf 3277117)) (node (lf 26940249612297) (lf 127008023044231) (lf 909419) (lf 98966515908636)) (node (lf 10537304204) (lf 62128917192783) (lf 2007251) (lf 116560447045686)) (node (lf 1532079) (lf 136354476007638) (lf 17114833145) (lf 138553766936676))) (node (node (lf 10000343173) (lf 68723570860085) (lf 486445941139210276) (lf 3342663)) (node (lf 7748434236364146507923) (lf 876623) (lf 110016382146554406048989228) (lf 12080021539)) (node (lf 811043) (lf 1728595) (lf 16980549845) (lf 15033983072)) (node (lf 3288719399) (lf 53332555816989) (lf 2040033) (lf 136355548954736))) (node (node (lf 13355786375) (lf 811075) (lf 128108608413863) (lf 3318163)) (node (lf 47832446984211) (lf 6241755205) (lf 69826438291535) (lf 17046986878)) (node (lf 8412490009117514285188) (lf 6174711890) (lf 8523849851) (lf 117661971955796)) (node (lf 3959857203) (lf 53332690034775) (lf 3293463) (lf 3959857203))) (node (node (lf 92918464454789) (lf 125907840311429) (lf 66528037642341) (lf 10939924496)) (node (lf 1270046982634954770) (lf 7449862223) (lf 508967238281003088) (lf 100067638165556)) (node (lf 8486322024707295297670) (lf 47834259308566) (lf 68727664902236) (lf 136353804124246)) (node (lf 1098977826827436180) (lf 140202699612375) (lf 3260711) (lf 1098977826827436180)))) (node (node (node (lf 1597573) (lf 136351657132200) (lf 1859683) (lf 3244351)) (node (lf 936828446616682632) (lf 7047012421) (lf 1958123) (lf 117658213859356)) (node (lf 10335993998) (lf 62128917192781) (lf 2023635) (lf 126456051843126)) (node (lf 1053944579064430754) (lf 6241869907) (lf 2089209) (lf 131956831289446))) (node (node (lf 13221601413) (lf 68723570810909) (lf 9003056068993060733092) (lf 3260747)) (node (lf 99516339626117) (lf 1679555) (lf 132507057823949) (lf 1335363)) (node (lf 1859747) (lf 6107619411) (lf 16443416757) (lf 15436636262)) (node (lf 3154436111) (lf 68725987057749) (lf 3187075) (lf 139654620758136))) (node (node (lf 13355901063) (lf 1859779) (lf 9076870068535266394278) (lf 3309923)) (node (lf 14429642899) (lf 15906513101) (lf 110621361574202983892762670) (lf 1597608)) (node (lf 56628540137479) (lf 1098997070630109380) (lf 8523833403) (lf 14227955796)) (node (lf 12282405043) (lf 69825498701903) (lf 3178785) (lf 12282405043))) (node (node (lf 112710479126669) (lf 1630279) (lf 132506789404901) (lf 13087408144)) (node (lf 14698127515) (lf 14966989007) (lf 16175145169) (lf 117659824472116)) (node (lf 15637749897) (lf 119311441649815) (lf 139105000128748) (lf 126458870415456)) (node (lf 34088551858214) (lf 14967038159) (lf 3195179) (lf 34088551858214)))) (node (node (node (lf 1335443) (lf 4094124059) (lf 1876069) (lf 3350935)) (node (lf 1204243) (lf 57179973926980) (lf 68727060930661) (lf 10469859356)) (node (lf 14899396750) (lf 62128917192721) (lf 2056371) (lf 136351656640566)) (node (lf 4094009381) (lf 6376087579) (lf 16980582641) (lf 16107044971))) (node (node (lf 1105927) (lf 69823216705591) (lf 61029808365639) (lf 3227987)) (node (lf 810733704834072708) (lf 1794255) (lf 8855504637150434525356) (lf 15033720928)) (node (lf 10773132750418740527108) (lf 14430150867) (lf 17114783975) (lf 16107044931)) (node (lf 4058562945784431820814) (lf 68725987057693) (lf 3260675) (lf 4058562945784431820814))) (node (node (lf 1140924423) (lf 5167947781) (lf 9076870067985174806694) (lf 3342701)) (node (lf 14429905047) (lf 15906480269) (lf 140203773452495) (lf 15302197348)) (node (lf 127005338443943) (lf 1098995421161226388) (lf 17114816731) (lf 138552693194836)) (node (lf 12550824083) (lf 12913288357932669026382) (lf 3178789) (lf 12550824083))) (node (node (lf 96216999387271) (lf 5839052807) (lf 132506789404841) (lf 9664552976)) (node (lf 14698373275) (lf 16040714439) (lf 1007667) (lf 12080472116)) (node (lf 876589) (lf 9076798002144061571222) (lf 69826438225983) (lf 136354475212896)) (node (lf 12282388647) (lf 1843297) (lf 3326251) (lf 12282388647))))) (node (node (node (node (lf 155653) (lf 1499305) (lf 53332622934096) (lf 3309873)) (node (lf 13892706439) (lf 127008023109831) (lf 1117024664621449384) (lf 139647641436176)) (node (lf 86321998758028) (lf 1712209) (lf 2023669) (lf 139650057355316)) (node (lf 1417379) (lf 136903762043093) (lf 17114816735) (lf 15772450916))) (node (node (lf 4630585349) (lf 16845856923) (lf 486445941139456068) (lf 3162439)) (node (lf 10403094675) (lf 647245) (lf 62129722466349) (lf 139648446742556)) (node (lf 1297089471455658000) (lf 132505178579089) (lf 16712114405) (lf 14362001475)) (node (lf 15906218125) (lf 1126021967331868826) (lf 2072801) (lf 16913358972))) (node (node (lf 4764917767) (lf 565315) (lf 468430992672604198) (lf 3211615)) (node (lf 3691175943) (lf 5436448837) (lf 62129856897071) (lf 16107462768)) (node (lf 125905692565637) (lf 1744981) (lf 16577650871) (lf 16913031292)) (node (lf 1369121227842879504) (lf 105181121531399715726917660) (lf 3162391) (lf 1369121227842879504))) (node (node (lf 73733) (lf 97926681115943859833552900) (lf 66528037642343) (lf 3252619)) (node (lf 180232) (lf 6375989319) (lf 9372022478413690945710) (lf 16644374648)) (node (lf 127005875298439) (lf 52232641372183) (lf 68727732019293) (lf 14362173526)) (node (lf 4026966066) (lf 140202833862871) (lf 3162407) (lf 4026966066)))) (node (node (node (lf 1106053) (lf 2039989) (lf 15101321433) (lf 3309885)) (node (lf 44532435656713) (lf 963883583311200390) (lf 876643) (lf 100066027552796)) (node (lf 10403111055) (lf 6510223437) (lf 2007219) (lf 117659958689846)) (node (lf 1925295) (lf 136354476007636) (lf 17114833121) (lf 139653278580836))) (node (node (lf 13221568645) (lf 68723570860061) (lf 9003074085041039229124) (lf 3162443)) (node (lf 99516339626131) (lf 876635) (lf 110016824881924623630434348) (lf 12080930868)) (node (lf 1351843) (lf 5839167571) (lf 16980549813) (lf 15301640259)) (node (lf 4228259887) (lf 68725718605909) (lf 1974497) (lf 138554572243056))) (node (node (lf 11208351879) (lf 1614019) (lf 127008828350631) (lf 3162467)) (node (lf 47832446984199) (lf 7315497029) (lf 69826438291503) (lf 12080971828)) (node (lf 8412526037914533249156) (lf 5704925252) (lf 8389615707) (lf 123159530176596)) (node (lf 3557187603) (lf 69825498701915) (lf 3195163) (lf 3557187603))) (node (node (lf 92368171745412) (lf 125908377182341) (lf 7584161893) (lf 11275468816)) (node (lf 1270064576834273307) (lf 7449731087) (lf 508967238281003056) (lf 12080144436)) (node (lf 11342766245) (lf 51682885550102) (lf 68727664902204) (lf 138552827412566)) (node (lf 1499191) (lf 14967070935) (lf 3309863) (lf 1499191)))) (node (node (node (lf 1204359) (lf 1531963) (lf 6913040483) (lf 3277119)) (node (lf 114358941237388) (lf 4765294601) (lf 1925347) (lf 123155772080156)) (node (lf 122056126677134) (lf 7584096337) (lf 2023603) (lf 12214689846)) (node (lf 3288703013) (lf 8255152219) (lf 17114734817) (lf 136354877866086))) (node (node (lf 11074183301) (lf 68723570745373) (lf 9003074083391570215076) (lf 3293515)) (node (lf 117108525670533) (lf 1794253) (lf 132507057823917) (lf 1597603)) (node (lf 1351717) (lf 5839151123) (lf 17114800375) (lf 1925187)) (node (lf 7449468967) (lf 53332555767837) (lf 3195139) (lf 139654889193596))) (node (node (lf 13356032135) (lf 1613893) (lf 8781695141208057757862) (lf 3342691)) (node (lf 118209782145171) (lf 14027432077) (lf 140203907735783) (lf 14228455508)) (node (lf 10846928735012479320070) (lf 972894631594852500) (lf 17114833147) (lf 15772319828)) (node (lf 12148170899) (lf 69825364451415) (lf 3211553) (lf 12148170899))) (node (node (lf 112710479093893) (lf 5839118407) (lf 136904835916005) (lf 116557896908816)) (node (lf 120409073885339) (lf 16040730831) (lf 1085498367919587536) (lf 123157382692916)) (node (lf 1044928033423917192) (lf 135804250415255) (lf 2089087) (lf 15033262176)) (node (lf 34088551858198) (lf 17114587351) (lf 3244331) (lf 34088551858198)))) (node (node (node (lf 1597587) (lf 8254890043) (lf 59930162520101) (lf 3178821)) (node (lf 3422740499) (lf 43985163288584) (lf 62129722662989) (lf 15771861020)) (node (lf 122056126677134) (lf 123709085573265) (lf 1859763) (lf 138550679928886)) (node (lf 7315234853) (lf 4501428942933745877018) (lf 16980582625) (lf 16108052592))) (node (node (lf 1543577607) (lf 69823216672815) (lf 56631493189671) (lf 3277139)) (node (lf 954862087049461892) (lf 1925327) (lf 9298240007368015970476) (lf 15302156388)) (node (lf 10773348923200854310916) (lf 14698586323) (lf 17114783959) (lf 16107724912)) (node (lf 11745419407) (lf 68725718556749) (lf 3293443) (lf 11745419407))) (node (node (lf 1140924423) (lf 6778691653) (lf 1908841) (lf 3211631)) (node (lf 118209782145159) (lf 1695823) (lf 140203773452463) (lf 15436415078)) (node (lf 127005875314855) (lf 1098997070629994644) (lf 17114816699) (lf 139652204838996)) (node (lf 6863008549520194945170) (lf 12913288357382577635406) (lf 3195173) (lf 6863008549520194945170))) (node (node (lf 113809185431687) (lf 6912794631) (lf 136904835915945) (lf 15771762704)) (node (lf 1286173) (lf 13893165199) (lf 811091) (lf 15772057652)) (node (lf 483375) (lf 9076770979996205891734) (lf 69827176546398) (lf 138553498501216)) (node (lf 1107986125593821334) (lf 53332690051153) (lf 3178801) (lf 1107986125593821334))))) (node (node (node (node (lf 155655) (lf 2039991) (lf 53332622934048) (lf 3326257)) (node (lf 927837190414786694) (lf 118211393151111) (lf 1925227) (lf 10940022812)) (node (lf 10537353364) (lf 6510223439) (lf 2056437) (lf 12214362166)) (node (lf 1925293) (lf 136904298930389) (lf 17114718431) (lf 131956697071716))) (node (node (lf 4630814725) (lf 137451504287898) (lf 486445941139456036) (lf 3211591)) (node (lf 12013707411) (lf 647235) (lf 68726792429645) (lf 1376291)) (node (lf 303139) (lf 1080987069898670284) (lf 16712114389) (lf 14362894422)) (node (lf 129753983254668) (lf 53332555817045) (lf 16712081633) (lf 17046683755))) (node (node (lf 4765048839) (lf 581699) (lf 495453140528185382) (lf 3277151)) (node (lf 5838659591) (lf 6241787981) (lf 69826572574799) (lf 16644333688)) (node (lf 125906229436549) (lf 51132995625029) (lf 2039929) (lf 17046683715)) (node (lf 1466419) (lf 105181121517887267174711324) (lf 3227927) (lf 1466419))) (node (node (lf 139273) (lf 125908377247941) (lf 7584161895) (lf 3187075)) (node (lf 2147663880) (lf 7449731143) (lf 1974385) (lf 16912810108)) (node (lf 6715398561535624495238) (lf 51682885648454) (lf 68727732019261) (lf 15772336214)) (node (lf 3557179428) (lf 15101321431) (lf 3211559) (lf 3557179428)))) (node (node (node (lf 1204357) (lf 16711590057) (lf 15101272273) (lf 3326269)) (node (lf 79724123619464) (lf 1035941177349128326) (lf 1007723) (lf 13087506460)) (node (lf 14966546583) (lf 7583965261) (lf 2056439) (lf 123157516910646)) (node (lf 1532067) (lf 1794139) (lf 2089213) (lf 15435915366))) (node (node (lf 10000375941) (lf 33538661785629) (lf 9003074085041039229092) (lf 3195211)) (node (lf 117108525670547) (lf 12175328519692063703106) (lf 110016824868412175078228012) (lf 12214255651)) (node (lf 1368227) (lf 6107603027) (lf 16443547861) (lf 15302418532)) (node (lf 7449485359) (lf 68725718605853) (lf 1144052860462170336) (lf 139654083887216))) (node (node (lf 13355835527) (lf 1630403) (lf 131407143297191) (lf 3195235)) (node (lf 10256777044238822162438) (lf 7315628109) (lf 110620845065368920025317422) (lf 12215189558)) (node (lf 1368103) (lf 6174711876) (lf 8389615675) (lf 125358553464916)) (node (lf 3959873587) (lf 53332690001999) (lf 3277083) (lf 3959873587))) (node (node (lf 86321394720901) (lf 954875284410613892) (lf 8121032805) (lf 98965710602256)) (node (lf 10537361555) (lf 4058707078566841466894) (lf 508967238012370992) (lf 13087703092)) (node (lf 15637749927) (lf 122610110881991) (lf 68727664771132) (lf 139652339056726)) (node (lf 34638307680279) (lf 17114587355) (lf 3326247) (lf 34638307680279)))) (node (node (node (lf 1335431) (lf 4228358203) (lf 106993846205060452603936802) (lf 3309887)) (node (lf 114358941237384) (lf 5436399625) (lf 2056427) (lf 125354795368476)) (node (lf 14899429526) (lf 6510223377) (lf 2056419) (lf 15772074038)) (node (lf 4094042157) (lf 6376087635) (lf 2089201) (lf 138553901154406))) (node (node (lf 13221666949) (lf 11658617006051033448476) (lf 9003074085041038983332) (lf 3342667)) (node (lf 117110136348821) (lf 1925325) (lf 139104127590605) (lf 14228414548)) (node (lf 55528894341157) (lf 6107586579) (lf 16712130791) (lf 1597547)) (node (lf 4228243471) (lf 68725987057741) (lf 3227907) (lf 4228243471))) (node (node (lf 7305658333200028598407) (lf 5704884293) (lf 9076843046387410583718) (lf 3178861)) (node (lf 12282159239) (lf 15906480325) (lf 132507192058063) (lf 14362673238)) (node (lf 10847144907794593103878) (lf 1098997070630109332) (lf 16980599003) (lf 131955623329876)) (node (lf 12550856883) (lf 69825364418639) (lf 3293473) (lf 12550856883))) (node (node (lf 918828892453707908) (lf 6912860231) (lf 128108608659625) (lf 117657408552976)) (node (lf 12550627475) (lf 14027448463) (lf 1007715) (lf 125356405981236)) (node (lf 385069) (lf 9076798002144061571270) (lf 69827243663455) (lf 15772418144)) (node (lf 30239925518358) (lf 17114587343) (lf 3260715) (lf 30239925518358)))) (node (node (node (lf 873787397950718084) (lf 4228341811) (lf 55531981545509) (lf 3227973)) (node (lf 5570224147) (lf 57179302821896) (lf 62129722662957) (lf 131951865233436)) (node (lf 2214830097) (lf 132505178595473) (lf 1728691) (lf 139650191573046)) (node (lf 7315365933) (lf 16846151899) (lf 2072825) (lf 16643981419))) (node (node (lf 2617319431) (lf 1432179320012849198) (lf 61029808136231) (lf 3342675)) (node (lf 1237015) (lf 1794243) (lf 1957999) (lf 15436374118)) (node (lf 125905692598437) (lf 14295916691) (lf 17114783927) (lf 16643981379)) (node (lf 16040452263) (lf 68725718556701) (lf 3318163) (lf 16040452263))) (node (node (lf 73735) (lf 5704818693) (lf 62129454243941) (lf 3244399)) (node (lf 963870385950048390) (lf 5436465223) (lf 131407143362735) (lf 1376363)) (node (lf 127004935774343) (lf 1761367) (lf 16846119099) (lf 123159664394326)) (node (lf 1482805) (lf 123710025195735) (lf 3227941) (lf 1482805))) (node (node (lf 11745239183) (lf 56630687948871) (lf 132506789388457) (lf 131951059927056)) (node (lf 33537319477275) (lf 16040845519) (lf 811059) (lf 131953475846196)) (node (lf 876591) (lf 9076798002144061472918) (lf 69827176546366) (lf 139653010145376)) (node (lf 1499317) (lf 53332690051105) (lf 3211569) (lf 1499317))))) (node (node (node (node (lf 548871) (lf 16711606441) (lf 53332622835744) (lf 3178813)) (node (lf 1187857) (lf 127007486173319) (lf 893035) (lf 11275567132)) (node (lf 10537353356) (lf 7583965263) (lf 2007267) (lf 13087719478)) (node (lf 1433763) (lf 136354006221012) (lf 1148555360443678942) (lf 136354743648356))) (node (node (lf 9463472261) (lf 33539064504349) (lf 468429893160960036) (lf 3227975)) (node (lf 12013756563) (lf 745551) (lf 68726792429613) (lf 1376419)) (node (lf 319523) (lf 1080978823360118928) (lf 16980549861) (lf 15033172035)) (node (lf 1433647) (lf 68725987057755) (lf 2040049) (lf 17047576702))) (node (node (lf 11208302727) (lf 680003) (lf 131407277777095) (lf 3293535)) (node (lf 5838921751) (lf 7315529805) (lf 69826572574767) (lf 16912769148)) (node (lf 6641602578041397330052) (lf 50583239802948) (lf 2056315) (lf 17047249022)) (node (lf 3691421747) (lf 1826911) (lf 3277079) (lf 3691421747))) (node (node (lf 92918464454791) (lf 117111747289221) (lf 8121032807) (lf 3219847)) (node (lf 262152) (lf 5302181903) (lf 62129856946257) (lf 17047027838)) (node (lf 8486285992611741450374) (lf 51682885648406) (lf 68726792364093) (lf 131955757547606)) (node (lf 4026966052) (lf 15101321423) (lf 3227943) (lf 4026966052)))) (node (node (node (lf 1335429) (lf 2039977) (lf 123709958062288) (lf 3211583)) (node (lf 936828446616682632) (lf 5436399685) (lf 1941739) (lf 116558702215196)) (node (lf 14966546575) (lf 5436448785) (lf 2023651) (lf 125356540198966)) (node (lf 1925307) (lf 6376104027) (lf 17114800369) (lf 15772467302))) (node (node (lf 11074117765) (lf 68723570810925) (lf 8707908163813707907236) (lf 3244363)) (node (lf 117110136283283) (lf 1695949) (lf 139104396091621) (lf 12215148598)) (node (lf 1466531) (lf 5704933395) (lf 16443547829) (lf 15435874371)) (node (lf 4228243495) (lf 53332555767885) (lf 3162371) (lf 138555109113976))) (node (node (lf 11208417415) (lf 1728707) (lf 9076870068535266394310) (lf 3228003)) (node (lf 12282159251) (lf 14027432133) (lf 110621361578709332567638062) (lf 1376323)) (node (lf 56628540203047) (lf 119311307415701) (lf 8523833435) (lf 126458065109076)) (node (lf 3691405331) (lf 69825498701911) (lf 3293467) (lf 3691405331))) (node (node (lf 95118293082253) (lf 1026932878448541828) (lf 8121098345) (lf 100065222246416)) (node (lf 12550643867) (lf 14027448519) (lf 508966138500743216) (lf 116560312827956)) (node (lf 11342749833) (lf 122610110881943) (lf 68726725247036) (lf 125359358771296)) (node (lf 34638307581975) (lf 140202699579599) (lf 3162411) (lf 34638307581975)))) (node (node (node (lf 1597575) (lf 4094124083) (lf 15504023779) (lf 3326271)) (node (lf 114358941221000) (lf 5436383241) (lf 1941613) (lf 126454307012636)) (node (lf 14899429518) (lf 7583965201) (lf 2056403) (lf 131953610063926)) (node (lf 7315267629) (lf 8255168603) (lf 2089185) (lf 139653412798566))) (node (node (lf 13221798021) (lf 11658900734477227884572) (lf 1892455) (lf 3162451)) (node (lf 117110136283269) (lf 1695939) (lf 139104127590573) (lf 14362632278)) (node (lf 55528894275589) (lf 102157552558725185994768402) (lf 16712130775) (lf 1925315)) (node (lf 7449600047) (lf 53332555702301) (lf 3252619) (lf 7449600047))) (node (node (lf 1122313) (lf 6778626117) (lf 9076870068535266164902) (lf 3309933)) (node (lf 14429642887) (lf 13758931085) (lf 132507192058031) (lf 15033761888)) (node (lf 96218610196615) (lf 9002984002601856041108) (lf 16980598971) (lf 136353669906516)) (node (lf 12282388627) (lf 12913153249393756520526) (lf 3326241) (lf 12282388627))) (node (node (lf 9731956871) (lf 6912925767) (lf 136905372803303) (lf 123154966773776)) (node (lf 14698111123) (lf 14966972615) (lf 1007699) (lf 126455917625396)) (node (lf 483373) (lf 8191327264458147414166) (lf 69827243532351) (lf 131956428636256)) (node (lf 34088551759894) (lf 9371954918371161194702) (lf 3309867) (lf 34088551759894)))) (node (node (node (lf 1089541) (lf 8254906427) (lf 57731139018789) (lf 3293509)) (node (lf 369322658980085779) (lf 57179973926920) (lf 68727060930637) (lf 136349911810076)) (node (lf 6509830173) (lf 132506252353741) (lf 9224480056518695862450) (lf 14227767363)) (node (lf 11611185293) (lf 14967070875) (lf 16980517089) (lf 16644923512))) (node (node (lf 4764803079) (lf 1432213954964701230) (lf 495453140528414790) (lf 3178845)) (node (lf 3691175955) (lf 1053962173398220994) (lf 69826572574823) (lf 1335403)) (node (lf 125906229469349) (lf 14698602707) (lf 16577781975) (lf 16644595832)) (node (lf 16040452239) (lf 68725718491165) (lf 3326211) (lf 16040452239))) (node (node (lf 1140924421) (lf 6778560517) (lf 66527500755045) (lf 3285391)) (node (lf 2214780937) (lf 6376005711) (lf 8855513644349823500462) (lf 1925288)) (node (lf 100617059360903) (lf 52232641470535) (lf 9372081034554964132026) (lf 125358687682646)) (node (lf 33538661834789) (lf 15101321435) (lf 3309861) (lf 33538661834789))) (node (node (lf 13892722831) (lf 56630687883271) (lf 1117024664621465828) (lf 136349106503696)) (node (lf 51131384602653) (lf 16040714383) (lf 679987) (lf 136351522422836)) (node (lf 10994736881380318609442) (lf 9076798001593970114710) (lf 69827176415294) (lf 126459138850916)) (node (lf 12282405033) (lf 53332689952801) (lf 3244337) (lf 12282405033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15fa3dac27706c9 0xcac1b347b78a92 0x15a427b83468f73 0x1ef627b857e8f77) (w 0x10d23dfc1c703c5 0x4ea217c42f0a0e 0x242d785b10bb2 0x141e0df8084886b)) (q (w 0x1f06289851b08a1 0x15f23e1c0c701c1 0x19407247c5897e 0x1f2627c81f28f8f) (w 0x1f2e1f383df057d 0x723e6c4ff06cd 0xd441aa8035015a 0xd6c28483528f9f))) (q (q (w 0xd6e0e381f286a7 0xde23e8c32b0691 0x14441be47d38a76 0x197c2f4437786ee) (w 0x1c0425786f486fb 0x104c21f45e98dfa 0x16442ce87b28fab 0x1f66333862c8faf)) (q (w 0xd923edc46309d9 0x16343d847dd89f6 0x1f863eb87af0fbf 0x15ea3f1c4fb084d) (w 0xf941bc47e58a92 0x1fa627b857a8fcf 0xcac1a547eb86ca 0x1fbe2a4857c8fdb)))) (q (q (q (w 0x7922e5c6670b95 0x6c40f847f1838e 0x16f42e441b1836a 0x16f625f87da836b) (w 0xab42fb86490c65 0xbac3f545c982fe 0x17042fc42e785ce 0x13f421342eb82fe)) (q (w 0x171633185c48bf3 0xd523f5c4bf0b01 0x1cfc00e47f38a52 0x3b400e473f8d8a) (w 0x1fde07680a88feb 0xd2a3fcc54f0afd 0x17dc0bf47fb89fe 0x5940c481da8bef))) (q (q (w 0x1ff6096820f0416 0x1ffe1dc82310ad9 0x157a400c06d0119 0x62c0c4839d0b06) (w 0x200e2a4856c8b07 0x44417b839f07ed 0x157428f439f8232 0x201611881e087ef)) (q (w 0x101a403c4ff03c5 0x28400e48098626 0xd441aa8379006a 0xd52405c339073a) (w 0x14940fc87fd014a 0x6242af480d8672 0x203e09681650b22 0x133415687d90cb5))))) (q (q (q (q (w 0xa2c19c87ce9023 0x204e029812d049a 0x7c240ac2530531 0x198c2da4817838e) (w 0x206e00485f31033 0x10ac21881a10975 0x2440c862e8343 0x71c0f04819855a)) (q (w 0x207e27a8424903b 0xcac410c3cf06c9 0x209612983469047 0x10b2413c0f10745) (w 0x13f40f84829896a 0x16fe2e085be9057 0xd1c2e0c4fb0845 0x20be24b8568905b))) (q (q (w 0x75428f48318a92 0x15a20eac33f0aba 0xc4c20148338a92 0x20de2aa851e906b) (w 0xa2a41cc3b30691 0x83c366483b849a 0x20fe10786d4907b 0x642420c3130811)) (q (w 0x31c1b548438ab6 0x71c0fa4845879e 0x212610786d2908f 0xd3218cc319080d) (w 0xc0c204484b84b6 0x213e417842c909b 0x22428c3b11095 0x213a2dac5b70b6a)))) (q (q (q (w 0x148c21545b78a46 0x214e10786e6909f 0x21560f284ff0691 0x15a242bc1210811) (w 0x3bc08a48598932 0xfde19f83f690b7 0x13ca42ec25b0de9 0x96c387485f892e)) (q (w 0x218e165856890c3 0x5fa432c1590321 0xec41a6481b9036 0x21a610786d890cf) (w 0x20bc427486b90a2 0x5940c08147006e 0x16dc0b5812d040a 0x83c36545b78a92))) (q (q (w 0x14c2db886a905f 0x16de1d8844b0892 0x157c0c4820102c9 0xd040e982b30a3e) (w 0x10b401b801d04da 0x14c096824d109e 0x34408d486b8a46 0x6ec2c1855f0742)) (q (w 0x158409681650312 0x74c28f82010ae6 0x10c40a2801d0682 0x160e291812d0a6a) (w 0x5940c085a70975 0x8342c182d50402 0x14c096824d091e 0x16dc2b0844b0892)))))) (q (q (q (q (q (w 0x9b415a886a8403 0x213c2168037027e 0x9342b985b70402 0xd0c22584490a6a) (w 0x1b82100c5230ac2 0xc4c42b45838626 0x21ae2c886e690af 0x156e2ad81d90a3d)) (q (w 0x804436c20f10d5 0x21be425878a8403 0x21ba438c3130531 0xec40ee85b70b22) (w 0x17cc0bf42018402 0x21be1d888408be7 0x21ce1a484f70ad1 0xab243ac4f50845))) (q (q (w 0x82c2db462f8c5e 0x836106886a8b6f 0x16dc10685910e05 0x11ac14c42018402) (w 0xfb4413420d84b6 0x15c07345b78ab2 0x21e610786e490ef 0x1ff628f82050ff9)) (q (w 0x892053c0a703b5 0x194335487b81de 0x10b243fc0e710fb 0x13e42bf4881896e) (w 0x22161d783469107 0x16be2d885af0011 0x21e22d8c0ed0229 0x80610088878b3a)))) (q (q (q (w 0x1012444c3b30809 0x31c1b4488b823e 0x223e1d887d0911b 0x2162448c0bd06d5) (w 0xcac44648938a92 0x210e24a8842912b 0x21e4100888f107d 0xa5c20342018b3a)) (q (w 0x226607882be912f 0x39a44dc3b30d15 0x13fc0fa489d80c6 0x10c244fc0c706d2) (w 0x80442448a184d6 0x83c3e786868403 0x1494029812d049a 0x1f3c3ff88788f9f))) (q (q (w 0x147c405880e8f9f 0x1f3a405c20f101a 0x147a3e7c3390706 0xce43e78547101a) (w 0x112c02985350706 0x1f3e10085250b3a 0x20363b588450e35 0x412407c0531075)) (q (w 0x211441f48a381da 0x147a452c2710f9e 0x46c077855f014e 0x203c15c82fb05ee) (w 0xca405e87ff0d16 0x1c2c1e7882106d6 0x20342a488a50e2a 0x14d413885730f9e))))) (q (q (q (q (w 0x82c2ce844b025a 0x15b208dc2010a4a 0x1f3e0f182f789f2 0x203640783831025) (w 0x204e08d85910e39 0x1db2406c5251019 0x1b43fa48a5913e 0x1fd61a78109020a)) (q (w 0x71c453c23103c5 0x203414188a49153 0x53413888a90d46 0x204c2c887d70402) (w 0x1f5e102811b8236 0x1b9a406c26b06a5 0x1fda409c6d5079e 0x1f5c36548a5815a))) (q (q (w 0x227c37448ab8416 0x22ac0ad811b0de2 0xa0c1058271029a 0x202c10386ca8237) (w 0xce41c187d70df6 0x112c126812d0516 0x46c292820b0b3a 0x46e29a80530402)) (q (w 0x25404682d30649 0x81e07881048403 0x147a145c33906f1 0x15aa111c2230442) (w 0x190a225c4a1045e 0xf6c3ebc2ad0fb2 0x2160dd80848fb3 0x2262405c3b10811)))) (q (q (q (w 0x1f2c08c811505f6 0x16a43be47cb849a 0xb5421648998236 0xbbc207489f8862) (w 0x22662c888989157 0xda4456c4fb087d 0x22c618b829e915f 0xd22459c4bf0af5)) (q (w 0x136c0c848b5877a 0x22e61f08374916f 0x138245dc2530865 0x132c2e448bd85f2) (w 0x13ec22148bf8992 0x230e20b84509183 0x15aa462c4f5087d 0x23041b448c78932))) (q (q (w 0x232e13b836a9193 0x1d3a145c3810515 0xda2466c755097e 0x12422a48cf84ee) (w 0x234e20b845891a3 0x116246ac3170541 0xb6403a48d78a7e 0x16fe2df800880eb)) (q (w 0x111246cc53908a1 0x1f408c48db84ee 0x237e03b809491bb 0x13aa470c4130881) (w 0xc5c27748e3897e 0x239e209844291cb 0x151c2b848e984ee 0x12c04648eb892e))))))) (q (q (q (q (q (q (w 0x105c22748ed808e 0x23c628a843291df 0x522479c25b0f11 0x141a0a4c02f033e) (w 0x12c042450785fe 0x5260958148810b 0x157a0edc12f03b5 0x1244271455f892a)) (q (w 0x137e24884de89c7 0x9b2146c24d0519 0x92c137426d8496 0x596096816484df) (w 0x59a0b4c12d02d1 0x12442704167825a 0x12e624784b889c3 0x51a25dc48f0975))) (q (q (w 0x4ac0a541478256 0x29e11080a68297 0x12b2110c4911179 0x121c25544ad890e) (w 0x12a624384a88957 0x5520a9c12702a5 0x91c19b4127824e 0x98e121826282ab)) (q (w 0x4e2140c2450501 0x12242674139824a 0x133e24484d0866f 0x1052266c4890999) (w 0x49409d44158916 0x134629388288277 0x2282414c5271101 0x118447448818a5a)))) (q (q (q (w 0xb9e1ea82e69143 0x1fd245ec489117d 0x49421a47f58496 0x16ee2dd8008886b) (w 0x222d9c5b30011 0x17bc0bf40098b72 0x17be2f8817e8b73 0xab20bfc5f502fd)) (q (w 0x18b415645f18c56 0x18ae31882ac8beb 0xab2316c6330559 0x18e40aa42ad8c6a) (w 0x18ce31d81548c63 0x55231ac63d02a9 0x193c20a41558c6e 0x18e632984148c6f))) (q (q (w 0x105231dc64d0829 0x192c20a463d8ca2 0x170e33285c2882b 0x188a2f1c6650bc5) (w 0x19942dc46238cca 0x17c633285f08b73 0x10520aac66502a9 0x199c2ed44158cca)) (q (w 0x16ce33385b28bb7 0x17d22f7c6670bdd 0x199c31d45f58cce 0x177633185dc8c77) (w 0x18722f3c6630bcd 0x198c313461d8cc6 0x18c633186308c4f 0x180231bc6630c6d))))) (q (q (q (q (w 0x197c00446018cbe 0x5fe32f817e8013 0x173a315c65f0c55 0x19242ea45cf8c92) (w 0x187e324861e8bab 0x16ea323c6490c8d 0x192431645bb8c92 0x185e30c86168c5b)) (q (w 0x17b22f0c6190bc1 0x186430645ed8c32 0x175e30c85d68c1b 0x72302c6190c09) (w 0xadc00e46198e6e 0x93e127801c856f 0x72125c24b0039 0x90400e46498e6a))) (q (q (w 0x936126801c8483 0x72128c2510039 0xaf400e42b18562 0x192e368801c857b) (w 0x72326c72d0039 0x1d0c00e464f8e42 0x194e3a3801c8ca3 0x7232fc73b0039)) (q (w 0x1c1c00e46638e4a 0x199e398801c8ccb 0x72368c7290039 0x19c400e46ed8dda) (w 0x76346801c8ce3 0xafa00dc01b057d 0x4415f468d8d66 0x5e00b82be8023)))) (q (q (q (w 0x186215fc6c10d19 0x4bc05346198d82 0x192635f8648814f 0x942120c6b10481) (w 0x4a431c42518262 0x18f6094863c8c73 0x18ea20ac1290829 0x4a431b463b8252)) (q (w 0x18de353864a8253 0x193a325c6bb0c99 0x1b1c328464d8d6a 0x194636486528c9f) (w 0x198a329c6c30cbd 0x1abc332465f8d6e 0x199635e86668cc7 0x1bb2333c6b90da1))) (q (q (w 0x19a4338468d8d56 0x76342801c8cd3 0x206a338c4970865 0x1cfa359c1cb0392) (w 0x1e7c00880170036 0x56c2a084548da3 0xccc13c85b48ddb 0x1bda383c36706d6)) (q (w 0x1e2a390c6fd097e 0x11b43c5472584b6 0x1cb6236870e8e53 0x1bd2398c46d0e99) (w 0x11bc472473588da 0x1cee0ad84508e6f 0x1d0e197832d1031 0xd323a3c3130541)))))) (q (q (q (q (q (w 0x1fec0f1474d8766 0x206605f85b48ff7 0xab23fcc3cb0ff1 0x13a240dc3090622) (w 0x145c1bd48bf8936 0x121c24484ea91cb 0xfac19f882691d3 0x34405448f58aaa)) (q (w 0x3b40e988f78682 0x242e341d38156 0x195c2564009819a 0xb2c1a645c78c5a) (w 0x23ee196834891f3 0x2fc47ec1cf03e5 0x24061d2834691ff 0xd32481c3cb0809))) (q (q (w 0x10742804905804a 0x242627f81f2920f 0x240a485c0770231 0x2d41aa49038752) (w 0xfac368490d8a56 0x12fc21f490f87e2 0x13ba489c4131223 0x23ac2bd49158842)) (q (w 0x1b404b48eb89d2 0x246627c81f0922f 0x1e9c00880170ca1 0x247624b84e89237) (w 0x23248fc0d71215 0x1022490c07700de 0x122427449238622 0x30c40c4925890e)))) (q (q (q (w 0x249e25f84e89033 0x1d04494c4990845 0x1cae12182490e56 0x8d2495c549118d) (w 0x24be2f8892d8c0e 0x85411f817f0c25 0xb5c018826e9263 0x2d408483591267)) (q (w 0x12342b449358a62 0x24e60e68500926f 0x1cfa49dc54d0ad9 0x15f249ec0d101ae) (w 0x160249fc1ab035a 0x12aa4a0c1ab035a 0x12ae24385f10caa 0x24fa4a1c271053d))) (q (q (w 0x24660d581a91232 0x7da4a2c6050559 0x14024a3c1ab0352 0x121c49b4949842e) (w 0x252e0ca856e926f 0x10fa4a6c0430885 0x25324a7c2e305d2 0xfcc3d9494d8082)) (q (w 0x254e209842292a3 0x1c5a4aac3050c5d 0x10a24abc71b0b42 0x1ce24acc2c9059a) (w 0x15ea4adc7410b42 0x1eb24aec48d0912 0x1eca4afc58d0b42 0x257e4af87ab0b2a))))) (q (q (q (q (w 0xd624b0c2cd0845 0xb842bd49638672 0x15aa4b2c3d1080e 0x14024b3c4a7032a) (w 0x15aa2b1c5630836 0xdc125496990ea 0x25b618a82a092d7 0x207e253881f12cd)) (q (w 0x192a4b3c09d0691 0x25be008801b002e 0xd624a5c1971295 0x25aa4b8c339016a) (w 0x3640fd496b8256 0x25d632e84cc92e7 0x25de243848b0845 0x24a4bcc5510af9))) (q (q (w 0xc024bdc07f063a 0x1fc18e84d50506 0xb1c3dd497d87e2 0x195c254497f8586) (w 0x260e0ce89818c5a 0x18ba4c2c6610999 0x197a4c3c2810c4e 0x1d9400d8011002e)) (q (w 0x262e19c837e9313 0x15c24c6c32d068d 0x243c1bb498f8aae 0x97c14e4991927a) (w 0x265613883769327 0xa724cbc2df0809 0x44137499984a6 0xf441e5862c9337)))) (q (q (q (w 0xf441e5862e933b 0x24061968900933f 0x246e3d3801b1235 0x13ba4d0c3f30eb5) (w 0xbbc19249a38932 0x269e1d88404934b 0xdfa4d4c315080d 0x1c6a4d5c0bd04e2)) (q (w 0x7b428049ad8762 0xec424c882c83db 0x2d405b801c935f 0x26ce057824c9363) (w 0x26c24dac54b0ad1 0x20dc15f40af815e 0x26c6128824d025e 0x115422781bd02c9))) (q (q (w 0x26e62a487c4936f 0x24a4ddc341049d 0x1dc04649bd80fa 0x52428e81e8937f) (w 0x270617984e08293 0x101a4b6c06512d9 0x270e182829905c6 0x108a4e2c0b503d1)) (q (w 0x161a4e3c257094a 0x17414049c987e6 0xb8c14c49cb8532 0x273e13a8298939b) (w 0x272c15049d1860a 0x129413087ba9397 0x265e4cb840893a7 0x20644eac15103e9)))))))) (q (q (q (q (q (q (q (w 0x275e2fb85f30b76 0x276617082dd087d 0xcda4edc2710531 0x9ec0a949dd8cb6) (w 0x254013809293bf 0x4e60cd8138804f 0x15cc227889908a1 0xbe414645338a66)) (q (w 0x4844d44899888e 0x278e12d829c93c3 0x23424f2c497085d 0x125c2114047808e) (w 0x6f4226816691a3 0xec4372416780a6 0x279e13a843e889b 0x119c36d49e98982))) (q (q (w 0x230646087b493d7 0x11424f6c46f0dc1 0x10b208dc44f0236 0x35431b49ef882e) (w 0xce41bd49f1819e 0x11cc20b811a93e7 0x31c1b3411b8a6a 0x27de262857a93eb)) (q (w 0x1c1c06080c50b7d 0xbb24fcc62f055a 0x131413982e785ce 0x27ee2ee862e85db) (w 0x23524a2c9450385 0x96c1a549fd80ca 0x280603288b093ff 0xd2a4f9c0db13e5)))) (q (q (q (w 0x117421245c18b82 0xe541a44a038826 0x9144464a05871e 0x91c1a54a07848e) (w 0x8243674a098486 0x1d02506c6eb1417 0x165c2d187450a92 0x284620b851e941f)) (q (w 0xd52509c5490a01 0x149450ac351006a 0x286610786ce942f 0x102250dc11f01c1) (w 0x71c2804a1d823e 0x28861248247143f 0x9241238a0f0a01 0xde42818354941f))) (q (q (w 0x91423788709447 0x289639c88718486 0x22aa513c21b1271 0x9141b448ab87c2) (w 0x14fc1bd4a29848e 0x28b629485709457 0x39a517c5dd0275 0x282438f4a3180ca)) (q (w 0x28d62a488b29467 0x28de1ba805106f1 0x28e629b83390706 0xdfa51dc05702e5) (w 0x12bc2164a3d81ae 0x13e027837a947f 0xdfa18cc1210631 0x145c51b4a41850a))))) (q (q (q (q (w 0xcf41aa4a438a1a 0x291e0d184ba948b 0x283a524c4170861 0x282c3758705038e) (w 0x9241238a129417 0x91c1228364941f 0x292e03880969427 0x13944ad4a4d8646)) (q (w 0x293e2ca874492b7 0x293c2a48a211419 0x1c9c512870512b6 0x1c1650c873d1416) (w 0xdd24adc133085d 0x5942284a0b851a 0x286605e81f4941b 0xcda512c33f06f1))) (q (q (w 0x14f42c34a4f8366 0x294e294835094a3 0x244612482451221 0x10fa0cfc19f028d) (w 0x3d41124a5588ce 0x1c1410186ce844b 0x29663e681f494af 0xddc1bc82891375)) (q (w 0x1c408149bb8a7e 0x297629c844e94b7 0x1144229853f1075 0xb341c782ac94bf) (w 0x134c29c845694c3 0x8e411d85c894c7 0x51e01b814694cb 0x10fc22181b302a5)))) (q (q (q (w 0x29a620b86ec94cf 0xc342b482c90531 0x37c2034a6b893e 0x11944f44a6d853e) (w 0x263e4c7819093d3 0x29be233846f0f21 0x29c606387cd03e5 0x1ffa359c6b303c5)) (q (w 0x11d453447ff8a92 0x28be51785f294d3 0x137a539c19b0add 0x78226fc1bf05fe) (w 0xda2539c22f14e6 0x29d606581f5008a 0xd9a461c1611185 0x82435247e98fd2))) (q (q (w 0x29e6165829894ef 0xdfa53dc2d504d9 0xde253ec5870a2e 0xf3c2bd4a7f8a2e) (w 0xcb42804a818a92 0xbe617c883a9507 0x12f42744a8588a2 0x1bb654286ec950f)) (q (w 0x12e2544c2d10855 0x248a25cc2d90346 0x145c1ac4923875e 0x230e2a088c29517) (w 0x9b2546c61d133d 0x14b44994a8f806e 0x24ce1aa810906a6 0x80c35681250fe1)))))) (q (q (q (q (q (w 0x4963528a770d52 0x4a231ec2490c79 0x92431c41298492 0x105612484148c73) (w 0x291a31dc2490c75 0x14c44b842d985b2 0x1aa622f88e68d4b 0x2982356c54313e5)) (q (w 0x117448948e7890e 0x244e1dd89d288bb 0x207a2e3c4870b8d 0xf54176481f8326) (w 0x114c287845685db 0x115e1dd897e88a7 0xab2176c30705d9 0x792287c3a5075e))) (q (q (w 0x3041b44971826e 0x274e13b897f8666 0x27ce10a821703e1 0x6b40d5882b0881) (w 0x291e13b843e9057 0x31c0714a618826 0x25be3c1896e94ef 0xd22548c53d0a3d)) (q (w 0x3041b34a9389f6 0x17d432183d8952b 0x95c24d8422952f 0x2dc4d94a9989f6) (w 0x3240e781f4816f 0xeec43183469367 0x11bc23687849537 0x116424888b6953b)))) (q (q (q (w 0x18c07148b78a72 0x2a861d88402953f 0xd241a6825d0e85 0x2a8e0928567093e) (w 0x2a961c883950805 0x2a9e0d481b309d9 0x294a4fbc4f713ed 0x65c2e34aa98702)) (q (w 0x18ca555c4e909da 0x3444dd4395872a 0x2ab600c800d07ca 0x2abe2a783d30af5) (w 0x1722558c7c90af9 0x2ace09283d307aa 0x78a55ac46d0531 0xb142024ab78392))) (q (q (w 0x49445e4ab9880e 0x16be09285ae917b 0x1d0a2d9c1250b65 0x4942df4743824a) (w 0x16d609285b48b7f 0x17da2ddc1250b75 0x49417545f7824a 0x17ce09285f285d7)) (q (w 0x17ba2dcc1250b71 0x4940bf45ef824a 0x1c1e092870682ff 0x1722004c1250011) (w 0x49449845c9824a 0x206609288189263 0x27e24ebc12513ad 0x49453249f9824a))))) (q (q (q (q (w 0x1ace09286b294cb 0x18da092c125145d 0x95c2114a2f815a 0x17ac0934abb8b92) (w 0x18ac3204abd8b76 0x2b062dd85f6957f 0x105c0ad847508a1 0x17cc2f381529587)) (q (w 0x2b1e18984ec958b 0x6c00880170ccd 0x16fc1564ac98eea 0x53c11d88169597) (w 0x2b3e0d18108959b 0xf02432c12d10c9 0xdda568c5f10c7e 0x205a569c9bb051a))) (q (q (w 0x29942e487ef0366 0x8bc11483bb0756 0x15ec16f84e895ab 0x4d40f04ad7898a) (w 0x574144845495b3 0xf243174adb8a7e 0xef43e74add879a 0x2b8612a8aca95bf)) (q (w 0x2b8e0e380c703e5 0x10b2572c15b08b1 0x276a547c42b151e 0x150439d49db84a6) (w 0x2b9e23884508e77 0x2ba62288053089d 0xdfa51ec2891479 0xce45054aeb8a12)))) (q (q (q (w 0x1722505c5371472 0x15e40fb4a398942 0x2bbe11487be95db 0xa624e4c53b1391) (w 0x9c42294af184ee 0x2bd60638a5895e7 0x53429f8765079e 0x124c2488453089e)) (q (w 0x7ec138889095ef 0x10b40a3842a9123 0x2be62bb8500828f 0x93257dc0c906cd) (w 0x283257ec0350146 0xb7c5654a0d8512 0x124c248873a95ff 0x2c0644181f08e77))) (q (q (w 0x242606389091119 0x2852554c3391551 0x2b92581c5290672 0x2b9624984910a82) (w 0x161a582c277115d 0xf8e248849507c6 0x1092583c33106c9 0x1ed2584c199033a)) (q (w 0xb40824b0b8f7a 0x14b4216402d820e 0x230613b88c0961b 0x232613f80cb1191) (w 0x2c3e2a583ab0ad1 0x1982027c053009d 0x130c2e44b1185d6 0x2c5610786de9627))))))) (q (q (q (q (q (q (w 0x13a258bc5490ad5 0x29b41b54b198626 0x2c6e189827708ca 0x2c7653385bb0bd5) (w 0x100a58fc3a71179 0x1722590c313079e 0xa32591c49d0936 0x31c4654b25809a)) (q (w 0x2ca60318818964f 0x7cc21e899f053e 0x121440b87ef0f7a 0x1c52595c1c70e66) (w 0x2cbe36f8b2d8406 0x1fc2598c2090dbd 0x123c2178b338266 0x78c0cc85f2966b))) (q (q (w 0x121403188190fe2 0x1e0a59bc1c70e66 0xa6c2368253166a 0x8ec11c8b37053e) (w 0x297c0a6881703ea 0x82437d81c715b6 0xc0c24982bb0922 0x28341388b150f3e)) (q (w 0x9c442287650a7e 0x13cc249818b15ee 0x1e9c0f5848f0922 0xf3c593418b8b2a) (w 0x2bde05f80e0941b 0x279a56cc22f15b1 0x8e456c85c9117a 0x14044e38aa51656)))) (q (q (q (w 0x71c39984850826 0x1e7c2338549159a 0x2bbc59b49e7962a 0x5345998172964f) (w 0xa8402b8b2703ea 0x279c3c18b3504a6 0x1bec0e38acd08ce 0x124427983030412)) (q (w 0x1e3c2ca87a7091e 0x1b7c58a879f0316 0x2cae10186de8317 0x16ac3ba818b165d) (w 0x62e3cd85a10f46 0x275a31ac5bf0c69 0xf1c3db823912e2 0x26406880ed022a))) (q (q (w 0x25403680770c32 0x2b6433d8171012e 0x71c5668765062a 0x1a6c5968a0d13ce) (w 0x1e9c39984850ffe 0x4e4211467b8f1e 0x82437d4139884e 0x11e423e87830cf6)) (q (w 0x16542d087a309e2 0x78233dc5ab0eea 0x19ec36f49e78392 0x15ea0c5c79b0316) (w 0x1fea33dc3d10992 0xe04207479b84b6 0xf4c5654a0d87ca 0x26361d5898c95b3))))) (q (q (q (q (w 0xf4c1b24b2f84b6 0x195259ac2770662 0x72c0044b378b72 0x75c06788a49673) (w 0xb2420440cf867a 0x3820ebc30b0542 0x259c00448a59032 0x123c24a8a2c92cf)) (q (w 0x2cf606387b89677 0x15a21f1c53b07c5 0x16fa59fc54b071e 0x147a5a0c0c1018a) (w 0x15aa5a1c6fb0a62 0x1e3a5a2c54d0452 0x1cee22d84630e76 0x2d1e3d185a30ee9))) (q (q (w 0x62c58a873b0f3d 0x6542e4473b8dbe 0x17d454c87829693 0x114c2f2845b08ea) (w 0x22cc4fb878f024e 0x62c39984850922 0x2d2e27b814d0dbe 0x1e9c45b88cb0f1d)) (q (w 0x11413883311696 0xdac1b3814d035e 0x2cac38a80c714b2 0x124c0c786c1030a) (w 0x2cac5388714830b 0x12845324185830a 0x200c2b583bb0756 0x63e2a48733090a)))) (q (q (q (w 0xbac196849f0559 0x2b5411783490ad2 0x12140c782090df6 0x15240c586df0e66) (w 0x28520c7c2390476 0x152446387830a5a 0x1a6c05989328d83 0x1b0410486fb0462)) (q (w 0xe045568a370c32 0x1b7c0c787530672 0x131429f83e50316 0x1524459857b0f1e) (w 0x62c0c287650eea 0x1e9c5958715168e 0x6143b2877507c6 0x7140e38b4287c7))) (q (q (w 0xce414580bd03e6 0x1e9a30cc493092a 0x1dd43db869b8b2e 0x29b21f1c3e3168e) (w 0x9c41b586c18626 0xf8c39d86df15ca 0x2cec3a9473b8316 0x1e0c189820d116f)) (q (w 0x12445728ac304e2 0x2b960c583e30dbe 0x2cee276819709d1 0x31c3d187b9116d) (w 0x1e7c237818a9687 0x27dc2e44b4b962a 0x1e6c3f8834b0332 0x14ac3c186fb04b6)))))) (q (q (q (q (q (w 0xebc1d285710a4e 0x8ec11c83130806 0x121424a858d0f4e 0x62c1f18733091e) (w 0x2d3e1d785c8969b 0x1e8c5958b4d0e29 0x1e9a5a6c7a3116e 0x1e3c3f58b518b1a)) (q (w 0x1d945a187150e76 0x1cee0c58b4d0f46 0x62c3f58ae50f1d 0x16343d38b4d0f46) (w 0x2b9639d87a30a86 0x14fc22c82710d81 0x1fac3e4814d0f1e 0x124c248857f1602))) (q (q (w 0x1c545a8818b07c6 0x2d343d1873b15ca 0x15cc2d646c19696 0x15841fc84e50e77) (w 0x2c540c583e30d82 0xf8c4e487a687c7 0x6143b28491092a 0xf8e1dc888a830b)) (q (w 0x1022360c2570531 0x20640f9488b875e 0x1ccc242899f14ca 0x10ca4e4c18507a2) (w 0x123e249848f0a4e 0x272427482e90fb1 0x123c3c182610842 0x4cc0cc8253004a)))) (q (q (q (w 0x1fc40e38a05069a 0x1f4459886fb0f7e 0x1ccc24283ff07fa 0x2cac38a818b030a) (w 0x2d42130c7a3168e 0x39c0cc80211392 0x1efc3f881c7140a 0x9844918b310df6)) (q (w 0x1e8c0c28b2b0e2a 0x1e8c45b818b168e 0x62c58a879f08de 0x123e59886fa84c3) (w 0x13a23c1c5ef0bc9 0x1e8e24f8569058a 0x15e43d1844b14c9 0x12142a483d507a6))) (q (q (w 0x62c13081850e66 0x2cac38a869b15c6 0x123e3ba8765091e 0x26e430c853f0f1d) (w 0x22de16f89cc8c33 0x4ea4e4c0d90515 0x176424c8567120a 0x8ec0c785b915ae)) (q (w 0x9842a4818b090a 0x1e0e3c18126831f 0x26e40f98041098e 0x8a40c788170afa) (w 0x12143df87f1045e 0x71c0c582610a92 0x21e0438326831f 0x1bec595818f0e29))))) (q (q (q (q (w 0x150c4e4418f9662 0x1dd40c283c71393 0x21c0e149cd8ea6 0x15e42dc84ed0bf6) (w 0x121415d82b50476 0xc0c0c5818509ca 0x78c114840f0c32 0x112c4e68715038e)) (q (w 0x15240c787530702 0x62c1308185078e 0x2cc437d848f0eea 0x2cb2043c7750d36) (w 0x15e422587a314ca 0x12142a483cb07a2 0x9840c286df0e66 0x24c43df418f8316))) (q (q (w 0x7d40d784850896 0x14ec3b280c7038e 0xf1c2c3853d0e2a 0x1e9c2488495030a) (w 0x98459886fb031e 0x29ca15ac0870316 0x183c2fa85ef076a 0x6bc15a854d047e)) (q (w 0x31c1e683c903ea 0x14ec38a8765038e 0x63c3d385870a7a 0x1ccc2428491092a) (w 0x9840438185078e 0x11620c7cb310df6 0x7cc0a68b271286 0x80c38a81c7102e)))) (q (q (q (w 0x131c3c7853f0626 0xf3c2be89b90eca 0x1b7c24984910a92 0x2cc437d818f030a) (w 0x21e043818b04c2 0x986248849514a1 0x2b8c3b2853b0b0d 0x21c3d382610e2a)) (q (w 0x125459886fb031e 0x11bc0c283c70922 0x21e58a879f0316 0x1f120c2c32b1535) (w 0x2cc406418b8aa2 0x9860a681f6831f 0x110215ac0310211 0x12fc45982bb89ea))) (q (q (w 0x123e0db84ec890b 0x2322248c0cb0b69 0x6dc220449382a2 0x9741a64495835e) (w 0x1a6e0ce84ee8c33 0x13b236fc25b0fc5 0x17da37dc2e905be 0x9fc1b447158332)) (q (w 0x1402399cb410b7e 0xb943f243938726 0x1d961ea83650ea7 0xf0e31586410785) (w 0x143a320c54b0ad9 0xff41e680e11682 0x8fa3bac32b0692 0x7f4366478f8c1e))))))))) (q (q (q (q (q (q (q (q (w 0x15c42a3857a8f3f 0x1f1627487988f4f 0x1c723f1c19509dd 0x232638d880d8b1a) (w 0x27361b4829301c5 0x1dd41fe802301cd 0x1dd6195834b0692 0xd2a3cfc0c70f3d)) (q (w 0x1e7c4e6c32b139a 0x8d40ba823e8f3f 0x16cc2dd860f0c16 0x182e2b381e682eb) (w 0x294611b817f0c11 0xab254dc0ff03cd 0x6141564ae584e6 0x2c061e983d50a92))) (q (q (w 0x2b961228b4115c9 0xeac58ac5a30dc9 0x1b5c16486dd15ca 0xd2c3dc836504ba) (w 0x7ea593c32b0692 0x3b42a086370096 0x3fc53386870db6 0x7940f381c509fa)) (q (w 0x7c011802501ce 0x2f436785ed1682 0x12e06386cd018a 0xab41ea85970dcd) (w 0xd8c08a81190096 0xf1c50289cd017a 0x1b7436786d7164e 0x1b2c1a4834b0592)))) (q (q (q (w 0x8f2025c79f0656 0xb940db82ad0c2e 0x1634373857b1106 0x940f284f90392) (w 0xd9437280c715ca 0x1dd41d283b10f72 0xd241a582c90096 0x1e7c36586cf0dba)) (q (w 0x178431c404b8656 0x9741398aca8f3f 0x1234245850095cb 0xb7417284e8964f) (w 0x2cb62a782ac9657 0x2cc62c0857f05ca 0x15fa5a1c07700a9 0x18f25a3c551042a))) (q (q (w 0x18f42804b4b8c5a 0xeec1d5862e969b 0x279e11489e696a3 0x1df45a9c58d0ef5) (w 0x2d5e2c6870296ab 0x2b9612a827915c9 0x67a5acc2cb09dd 0x2d64156419f805e)) (q (w 0x168c3be481b9036 0x32404f4b598b1a 0x2d76293843096b7 0x14e420b84d315cd) (w 0xf341ea8b5495cf 0x15d425f8b4c96ab 0x2d36238842a8aeb 0x2d3247ec0c911f9))))) (q (q (q (q (w 0x1bf42938b4d882e 0x2d7e37a86f70bd2 0x6820c8c0870321 0x21c3e541a1810e) (w 0x4604380108f97 0x6a00bc087002d 0x21c4cd401b810e 0x263e043898e9337)) (q (w 0x1af2043c08710c9 0x1aec36486c315ce 0x153449c4865825a 0x2b9e008868c9273) (w 0x2a5a496c5b91259 0x6c3314b6194ca 0x16543bb4b638022 0x11e45314b658b2e))) (q (q (w 0x2d9e10186e894c7 0x24b25b4c1c714e9 0x5c5734b6b8a9a 0x12cc2164ae78036) (w 0x2dbe23e8b6d827a 0x18da02dc05b053d 0x299a5b8c0110036 0x13e40f04a67929a)) (q (w 0x292623a8a4883c3 0x2dce065827906d1 0x29225bac413084d 0x2a5a5bbc52f027e) (w 0x1f441c783b10776 0x23244ac89505c6 0x80c3654b7980fa 0x2df6101870c96f7)))) (q (q (q (w 0xec436b8727112a 0x28243ba48958fa2 0x2dfe06389cc8eeb 0xb243938b55152d) (w 0xe3c19587750696 0x6423bac8950fa2 0x414037889581de 0x165c3ba4b558212)) (q (w 0x80c2c5871a8eeb 0x2e06101871c8b17 0x1dd63ba8b838dce 0x1b9a5c2ca690f2d) (w 0x2dfc3ba4b878406 0x2e261048b668eeb 0x28241a58ae506c9 0x1f441d287b90182))) (q (q (w 0x21ea5c5c7750656 0x20402a4b8d8a16 0x304572405582ae 0x55e2a5839a8103) (w 0x96c3b88a690edd 0xd2c1b2827104ee 0x1dd41958b3d0e1a 0x2025c5cb8b0dae)) (q (w 0xd2c1a482450756 0x162c19587750f72 0xcac1b28b8b0096 0x2063ba8b3d0eea) (w 0x2d8a2c5c01716e1 0xecc3514b63802e 0x9dc5c2872496e3 0x1c741b2834b04e2)))))) (q (q (q (q (q (w 0x1b9c3ba832b167a 0x6bc09340818102 0x2c065a08b008eeb 0x2e225c2c0a10d19) (w 0xd2a025c04b16fe 0x9745704b8b84ba 0x2e3e2f6812695c3 0xd2c570c24315c1)) (q (w 0x2e4e16282989723 0x2b0a5cac4c70af9 0x29a62a08a690442 0x13aa42dc85b0321) (w 0x2e2c5804ac3898e 0x90c040832b139a 0x2a6c0734b018fda 0x27345a08023004a))) (q (q (w 0xf4c16482ad0096 0xf0c121808107aa 0xf541e983cf0592 0x2c043f682430102) (w 0x2c0619583491537 0x2e2e2f7860f0479 0x8f25cbc5e70c5d 0x184428081b70392)) (q (w 0x153c5578b310c72 0x2b9413b8b410b6a 0x90c195825d04b6 0xb2404080c50182) (w 0x12c1b287b90fda 0x2063e88b010656 0x202308c1990275 0xcac1a48a9b167a)))) (q (q (q (w 0x1f4612d84228103 0x14040e382030e25 0x12c36e848b0656 0x2c9a025c081091a) (w 0x2a1422a4081838e 0x8842284a8588f6 0x2b960ce892c9537 0x137c08b4b01836e)) (q (w 0x20a609e88289733 0x11425cdc0650cfd 0xc8436844d789ae 0xf9c3684b9d8636) (w 0x2e3e5c7850e973f 0x2312490c0671241 0x11f421648c5897e 0x29ec2164ba1895e))) (q (q (w 0x2e9649f8ac29747 0x15f403184c71579 0x10b401a8a7a974f 0xec41a44a7b8862) (w 0x130c0a784409753 0x28e624f8a388987 0x2eae0ac84e1089d 0x6825d6caa71579)) (q (w 0x21c26b4baf84da 0x21d44634bb18322 0x38a43ac49904b6 0x12f42294bb380ba) (w 0x279612989e4976b 0x2ede08c84df0b0d 0x2c125dcc14d03e9 0xeac2e44b05897e))))) (q (q (q (q (w 0x10741a54bbb8776 0x2efe0d78930977b 0x2f0e5718bc183ea 0x12a25e2c2030e31) (w 0x56c0fd4b37966e 0x2f260788102978f 0x24c2542c5351509 0x1fc40fa81af0332)) (q (w 0x5445604bcb8f7e 0x2ed61388bb4979b 0xd2c1a482550785 0x2f4603e8190979f) (w 0x1f842d183cf0ef1 0x15045e34bd38ac2 0x2f560cc8a50978f 0xc5414f4bd7842a))) (q (q (w 0x2f6e076810697b3 0x2d8a1e1c30d0785 0x20ea5b1c3ed07ea 0xbe44db4bdd809a) (w 0x2f7e10286cc85f3 0x1ea25f0c8390d11 0x28fa5f1c78708d6 0x136c2284a3f8a4e)) (q (w 0x2f9e54d845497cb 0x1efa59ecb3d1789 0x1c5a5e2c7f10c22 0x2cf43714be98406) (w 0x255a59ec59d17a6 0x11bc5bf86e10406 0x15842d08b3d0096 0x6440438be4967b)))) (q (q (q (w 0x5345da4b7f8a72 0x27be23889ee97a7 0x2c0a589c4c11625 0x11ac54c4b038702) (w 0x2e862938ba09533 0x238a3a1c2470e85 0xe0c50548e388c6 0x2d7e2b08b5e9417)) (q (w 0x28e25adc1cf16b5 0x121c5914a39890e 0x2c4e2448b129647 0x25e2415c14f1055) (w 0x9145984be58472 0x90e121881a9663 0x29820bac21502e9 0xccc5ad481b88c2))) (q (q (w 0x2b7e1188ade94c3 0x90a598c95d1661 0x121c551424391d2 0x2d6e177844e9547) (w 0x7ea5f5c0ff0699 0x2e7a5f6c50d0a32 0x6742754b9f87be 0x237646e885a97df)) (q (w 0x133a38ac5bb0e29 0x6244c74b119622 0x11cc26c853297e3 0x11b436c4bf3882e) (w 0x2fde167826c97eb 0x1dfa07cc0f90745 0x146c0fd477f88ce 0xd9c13880bd08aa))))))) (q (q (q (q (q (q (w 0x146e1e785411042 0x1bda5fcc4670ee1 0x119c3884bfb88ce 0x1aec22f86bc97fb) (w 0x1dfe236877e97ff 0x4c436484d311b1 0x11b435d44d3825a 0x1b0c23486ba91b3)) (q (w 0x1bf423186f69803 0x301623787169807 0x1b8a603c46f0df9 0x72c0f24c098b32) (w 0x2b419e87f69817 0x15040fd81630c6e 0xc6c20747f793e2 0x2b419e87f2981b))) (q (q (w 0x303e1e78b56867b 0x1b8a608c58d1025 0xcc44104c1397be 0x18c182829513f2) (w 0x101c2c686e7182b 0x1b7460880e71572 0x1fda60bc35d0d9e 0xd4c1a880b30a3a)) (q (w 0x11bc1c482a104a6 0xd741fc80df0626 0x1a1c59e86d30a52 0x1fde2a286e1023e) (w 0x1c5610a80210e29 0x1ef40f281e3098e 0x1f343f4803f0666 0x1fdc071836706d6)))) (q (q (q (w 0x16842c686e10dce 0x1b3c36e86cb1822 0x1b3460b8c1306ba 0x1b405981088fef) (w 0x304e03f81189823 0x1fc08c82f10129 0x12d413284329833 0x1fdc36b4c1b8a52)) (q (w 0x66c0c984ee8fef 0x1fde2d187f6983b 0x1bb60ad85410dd9 0x1c6260fc30d09d1) (w 0x30863fb8203041e 0x308e20b81411101 0x12f422987c11121 0xf3c28d84f70af6))) (q (q (w 0x153c1cd451b8a82 0x307a1cdc3d30662 0x1f0655782ad0936 0x2246113822d0bed) (w 0x4dc4b8825f0bf1 0x1acc26387c08bf3 0x79c0e581350b7e 0x2a6431746b383c6)) (q (w 0x307e1b387070662 0x9ba612c3cf05da 0xedc5654c27859e 0x30406283cd0792) (w 0x1fda614c8091082 0x30944064c2b8406 0x2cc2612c7130e0a 0x2d1c3a3823d04ae))))) (q (q (q (q (w 0x29b435984c701be 0xf3c17687c11012 0x16cc3078b410626 0x1ace06285f90182) (w 0x168c3868c25101a 0x11d438b870f0bf2 0x1c4c382845b08f2 0x101c55c8c149663)) (q (w 0x309608e8a30982b 0x78c0f281b70e29 0x1fa419987bd007e 0xf3c1b3836b0f9a) (w 0x1c14071858d0e3a 0x11c5a147158e26 0x198c20b851102ba 0xcf4138870f06a2))) (q (q (w 0xe2414f86b304a6 0xd74189846f0e8e 0x14a438987050a8a 0x1c2405e870d1662) (w 0x1634608871d167a 0x47c06f866f0d16 0x1c5459e87090242 0x168438b85a30e1a)) (q (w 0xcf460a80e6867b 0x168c386880d079e 0x30ac38286e90e26 0x3aa19ec7f71842) (w 0x2d0a1ccc3990b96 0x2e9c53b451180ce 0x242413c81f711fa 0x31c3e481eb0e0a)))) (q (q (q (w 0x12f457989088b97 0x31c13080c71562 0x172c37e847904c3 0xd9c07e83988b97) (w 0x49c1998a610bca 0x1740318215157a 0x29dc07087bf035e 0x1c140e38ae303ea)) (q (w 0x172c1ccc0c703d6 0xccc55e45cb886e 0x303c52c83670d67 0x172c11d85a30de6) (w 0x1c1453b805d00c6 0xcf41cc80c703d6 0x10dc1cc8b57086e 0x2f4c3f445cb867a))) (q (q (w 0x1fde4228a590e2b 0x1b2a406c0ad0d19 0xcf421b85cb0732 0x172e05688a2867b) (w 0x29641b3823b0d65 0x31c0f5870514e2 0xf3c06387f68d67 0x70444a81168fef)) (q (w 0xbc619282f305e2 0xa72451c04506d5 0x11bc27448fd84e2 0x5c00d824a94c3) (w 0x2bce1358265057e 0x266c00d824f06b1 0x266e15f80170022 0x25d228dc15b0a35)))))) (q (q (q (q (q (w 0xdac3f4870705ca 0x2cc610186d292eb 0x80c36b4ba78e12 0x80c3434bd38e1a) (w 0x3b43264c0f8d16 0x3056082810900da 0x308638c82030dc5 0x1ef2615c2c30539)) (q (w 0x25d43f48367036e 0x296445186b292eb 0x83c36b46b3818e 0x16e18b805a9147) (w 0xf4c616c33106cd 0x2bee1998afa985f 0x2ae4203890312a9 0x30c603b808e92ab))) (q (q (w 0x30ce16782f3002d 0x294a4c2c2eb1309 0x125c45d4a5384de 0x30d629389ee9177) (w 0x1b82116c22d1261 0x1b0261bc7170406 0xcc415646c18616 0x30ee0328bd89873)) (q (w 0x294a61ec51706a1 0x2b02529c529142a 0x8243814ac1839a 0x310605080b8987f) (w 0x462048c0910cd5 0x8e42fb4c43809a 0x311e0ee833c988b 0x1022624c1b30b91)))) (q (q (q (w 0x31361858c4b876e 0x8f2627c11f0d09 0x31463f588b3043e 0x314e45984f70f69) (w 0x422625c3111895 0xf120a4c9350292 0x25743d243c5957e 0x31561998368957f)) (q (w 0x12143f581af18a1 0x15ec0db84cc98a3 0x315e27b87bd099b 0x1b824fac32913e9) (w 0x27d43664c598b42 0x1b6c19e81fd121a 0x204c08f8b1b0d0e 0x305c2c68c5906ba))) (q (q (w 0xfe41ae85450712 0x13ec533836a93eb 0x1efa60bc7b504ee 0x19ec3174c5b81fe) (w 0x305c27b83310bce 0x307a3dac95d0f6a 0x3242484c1784e6 0x122440d878c8193)) (q (w 0x121c24487c48923 0x17d40d989dc8f8b 0x1246248881b1142 0xa7c14c802304c5) (w 0x228430e8adc9143 0x277620482990592 0x2b742da80c918a9 0x124c14c825f04ae))))) (q (q (q (q (w 0x145422c40c984ee 0x2af40318a76983f 0x1140f5870504ee 0x1c1406489dc94ef) (w 0x29da4eec27703d6 0x296457d836b035e 0xbc253bc0c714e2 0x25404685a105a6)) (q (w 0x19c4908077029a 0x30440e3865103ea 0x1a8c3418c3f0b96 0x48453b83cf0d92) (w 0xfe43e180c7023e 0x257a178c58d13ea 0x284c17885610f6a 0x2abc2fa47b59572))) (q (q (w 0x2e0462884bf0c1e 0x101c55c87b50612 0xbc44fa8a13157e 0x80c4fa43098b1a) (w 0xcf417887110f6b 0x16345c043098612 0xc241e782f113ea 0x23aa184c9f50412)) (q (w 0x255c19e8711097e 0x1dc04a83030412 0x1c7433183cf00ce 0x19bc2c68c110b96) (w 0x27d429485610d16 0xc24090811f05e2 0xc2623382f18f6a 0x1bda3dac46f0f59)))) (q (q (q (w 0xcf418487110732 0xbc653782f08613 0x29de16882cf0855 0x8244fa4ab9864a) (w 0x82419e43098612 0x2bee2368694957b 0xcf25c0c46f0d39 0x119c3cb4c5183fe)) (q (w 0x31442d082f098ab 0x1b5c178c9f50612 0x16da4fac5a30613 0x8243554c518676) (w 0x264e031899298bb 0x317e062827f06d5 0x2c72199c3331529 0x1ce254ac27713a6))) (q (q (w 0x9fc45749119222 0x7bc222427f818a 0xd7c57c4b1d915e 0x12fc58e87e90876) (w 0x71c0fa858d0efa 0x2df417880c715c6 0x2be617885a10eee 0xbc457c82090de5)) (q (w 0xbc45ac4af988ce 0x232c2bc88ae85e3 0x9dc0638ae3163b 0xc34031829e96b3) (w 0x54c2f285f50b66 0x13d4245857d035e 0x9fc5578a47088a 0x2d645f484bf05da)))))))) (q (q (q (q (q (q (q (w 0x9dc4e982f11222 0x24220a9caf90b3e 0x2e2458ec0c7163a 0x27d4178815304ee) (w 0x27d457c859f14de 0x964031829c82a7 0xf6454b86430b66 0xdac198848905d2)) (q (w 0x124c4468705115e 0x274c13b81eb018e 0xe64101871084b3 0xbc410486f685e3) (w 0xc220a9c15313ea 0x11420a9c153157a 0xdaa178c44f101e 0x168c0a94309982e))) (q (q (w 0xf6644e85ba82a7 0x1b9a249c1530dc5 0x1b6c40986e118a6 0x203e2c4835d0dae) (w 0x30222cdc59b0dc5 0x203c249489d82a6 0x166e0a9859b113a 0x166c249820b0679)) (q (w 0x154411c857e867b 0x11ac12d89ae8927 0x1e6418987c48b37 0x203e1d8856c8f8b) (w 0x227638982030db9 0x26be19c838106e9 0x23ba4fac25b12ed 0x14241ba44d589aa)))) (q (q (q (w 0x2af6194837e952f 0x2956245848914a9 0xddc1bf83390715 0x201e403834895f3) (w 0x30325acc3df081d 0xb7c3ee43e787ce 0x14145c647dd93b2 0x113c02981649713)) (q (w 0x144c43d405388a2 0x11844a945138a1a 0x26ac14f487b84b6 0x71c59c49ab81ca) (w 0x39c0f1803b00c6 0x80c36a4b3981c2 0x1bd25f4c70b171b 0x147a604c85d0b82))) (q (q (w 0x1bc2606c12f0262 0x1b4a60bc6ef167a 0x1943394c6182a6 0x54c59e864c98c7) (w 0x2c0c05c87f298cb 0x254a581c3390702 0x7f43654c6784b6 0x5c1464c698406)) (q (w 0x140c54b4c6b85de 0x239628688e4952f 0x31b61e884c50b01 0x2972578c46515e1) (w 0xd9252ec4d90506 0x1f625dac7e5176a 0x155c1124c6f871e 0x31c65798350844b))))) (q (q (q (q (w 0xe4409481ed06cd 0x13140db8a390be6 0x1f943db88b30926 0x7ca0f6c4a10a92) (w 0x17dc0e6893906c2 0x18b45ca89b90252 0xf541c78a650c5e 0x1284166854903da)) (q (w 0xd860cc85c883db 0xd2401d80230e85 0x31ce07080e7069a 0x31d6126824f06e9) (w 0x15a263bc20f0c6d 0x12b25b5c56f16d6 0x22fa256c2eb0cb2 0xf3c62943118622))) (q (q (w 0x15342a58a38917f 0x31ee58984e898f3 0x31f659e81530e95 0x31fe096813108a9) (w 0xfa61f783e915cd 0x305e3788153182d 0x235e098812d11ad 0x303261ac4af1869)) (q (w 0x1aea640c3390a52 0x166c274829913ca 0x18da4f2c12b0626 0xe3c1b24c8388ea) (w 0xb245c94c858662 0x154e2a98c809727 0x2c323ebc7d707ad 0x232a586c1310256)))) (q (q (q (w 0x94c1a94c8183de 0x273e4ec89ce990f 0xafa2a9c53b0aa5 0xb8c2e442bf867e) (w 0xbec17f8a7c93b3 0x111217fc1190a76 0xd2253ec15104f6 0x12542e44c89865e)) (q (w 0x1afc35884fb065a 0x143c30682369917 0x322c41c83490762 0x1efc0f282150332) (w 0x322e0e386bf0d62 0x227a646c2ef0519 0x10b425d81310256 0x38459480e6913f))) (q (q (w 0xa0c15f89b09653 0x54007801908b2 0x18da15fc131025a 0x247421949b18406) (w 0x6400789b0923b 0x9cc1b54c8f802a 0x6464786629923 0xc22649c015001e)) (q (w 0x1a9a184c6bf0d62 0x325e3628c95841e 0x319419e8a850d89 0x4b400a800f0032) (w 0x1b1a19ec35d0262 0x97c35e833d1252 0xc2427d864d04ee 0x11ac1b387b906d6)))))) (q (q (q (q (q (w 0xc2600a800f0032 0x4c40958183113d 0x232c35e8c83067b 0x193429684e50ac2) (w 0x325439f846f0096 0x1aec00a8019001e 0x319436343098612 0x6464a873f0612)) (q (w 0x324c0638015001e 0x24c411c85b88613 0x7d40f985d9035e 0x1d1c03180df0276) (w 0x4ea3dcc19908de 0x9413186210bc2 0x1fc40cc87b90592 0x71c20c86bf0f7e))) (q (q (w 0x271435546219926 0x202462784030c42 0x4ac097864d0a5a 0x5400c800f0626) (w 0x9c440a84328c43 0x235c40ac4b50f73 0x12f435e853f057e 0x163436488eb097e)) (q (w 0x100c1d886c70a4e 0xc4c098812b0c42 0x6400783090cbe 0x1af2310c46f002a) (w 0x23ac25f84bd11ae 0x205a44fc58d0d92 0x1164332843d1916 0x3c00c84bd05ca)))) (q (q (q (w 0x9c4098812d002a 0x17bc2fe81c291af 0x1b2424989191253 0x2b1c24e80890b1a) (w 0x14ac34688d709d2 0x1b1c138889f0a06 0x166c10683af0e8e 0xc2432f86bf04b6)) (q (w 0x188432584031012 0x11bc00a800f0032 0x70a44fc3131926 0x271614f88d78112) (w 0x17242f782e50bfa 0x13a440f81ad168a 0xed41d3849909de 0x14a429886c70d1a))) (q (q (w 0x192c18986bf0d62 0x2a1600a800f0032 0x13bc27481ad1251 0x2942645c4990452) (w 0x1b2424988eb098e 0x4d464586c70aa6 0x23ae35f87bf0fe2 0x47c47589350d55)) (q (w 0xce45428c4f0242 0x2024201889f0c9a 0xc4c23786210c96 0x3c184865f1926) (w 0xc2664b80150032 0x17d42a383b510b1 0x133c29c865b0b0e 0x1afc35880c90d7a))))) (q (q (q (q (w 0x12f459f83c71926 0x13a40d6830905d2 0x1264189846b09de 0x18140e140c98ae6) (w 0xed44d582ad00ca 0xf1c35f86b107fa 0x13d44e387d8899f 0xce429d84cf10b2)) (q (w 0x642b980c90cbe 0x1afc3588015001e 0xc24174881f167e 0x11ac27784e9035a) (w 0x133a064c4990626 0x197c35e83390a7e 0x1b241e78833097e 0x5400780190192))) (q (q (w 0xc24174881f167e 0x11ac27784e9035a 0x6432584990626 0x3263638015001e) (w 0x2d1435580af03d1 0x15a41dc83b50b92 0x1ac40958015025e 0x127c3ec44cf8d7e)) (q (w 0x133a310c6bf0d62 0xc4c310856b0fc6 0x139419e845b0612 0x197c19c8c0d0a8e) (w 0x14b400a8019001e 0x2472267c6c70192 0x4ac16d82e915e6 0x7ca44fc52d0262)))) (q (q (q (w 0x17406f88ff1582 0x10cc12982a100c6 0x15b424b84a11262 0x133c1d38b3f0812) (w 0x1afc35881310256 0x324c44f85470ae6 0x14ec19c8c0d0ab2 0x5400c800f0cbe)) (q (w 0x1394296833d08b6 0xc4c18486c70192 0x71c0e78174899f 0x47c06f81f503ee) (w 0x94c150806300ba 0x10242b684970866 0x4c409583a7167e 0x30342a385730d62))) (q (q (w 0x5d6296853b0672 0x188427781ad09d1 0x227c2678aa702ea 0x1b1c1848c930626) (w 0x15cc272833d08b6 0x14ec19c8c0d0ab2 0x5400c800f0cbe 0x10ca0bac0c90a5a)) (q (w 0x125c03f84cf95e6 0x48408c85690cd2 0x54007801907fa 0x14b41e381310256) (w 0x151c2ac87c30c43 0x133a44fc52d181a 0x1af427484d9092e 0xcec2c388cf097a))))))) (q (q (q (q (q (q (w 0x31c44f85170652 0x4ac00a801901ba 0xf1c0f583130262 0x324296833d08b6) (w 0x5d4184835d09ca 0x1882267c6c71926 0x313c06e84f718a2 0x199413b89dd111a)) (q (w 0x3c00c84cf0a72 0x7ac18986bf002a 0xcf422d86c70686 0xd7427280c90a5a) (w 0x37618481751926 0x282c60682b90abd 0x5d619c818d0a6e 0x8e411d8a3914c1))) (q (q (w 0x12fc0ba873f0fde 0x5400780190cca 0x5d636486c70d62 0x138425d87b908b1) (w 0x30342af82b90566 0x197c19c81750a7e 0x1b241e583cf07a2 0x14b419e845b01ba)) (q (w 0x640c184e50192 0x4b40958015001e 0xc4c0c681870262 0x32618483c71926) (w 0xafc1108c8318fd 0x14a40c384e50a7e 0x324098812b1836 0xc2436483cf0cbe)))) (q (q (q (w 0x37600a8019001e 0x2ac42fe82150bdd 0x37c0e18c5d0f7e 0x215c58682a10902) (w 0x128c24b82cb1082 0x2aac530882b059a 0x1ac427285450fb6 0x158464983130d7e)) (q (w 0xf441e584190192 0x199425f84650612 0x54007801901ba 0x167436240dd8d92) (w 0x1b1206ec0c901ba 0x154c35b81530b12 0x29845f28b2282eb 0x12fc2ce873f0986))) (q (q (w 0xc4c35886650826 0x1b241e883cb1926 0x5d406e864b08d6 0x3c00c83090192) (w 0x8ec5914183802a 0x6362be8a610472 0x17ac40b803d024d 0x120c4ce829f18ba)) (q (w 0x116422882c104e2 0x12f42638579057e 0x4c40968545031a 0x324c18986bf0d62) (w 0x192c23583d10796 0x30342a3843701ba 0x197c19c81830a7e 0x13940ba86c9079e))))) (q (q (q (q (w 0x5400c800f0612 0x32664b80c90a52 0x3c00c884b0c95 0x37606486b5002a) (w 0xebc31780631149 0x22dc15080dd07fa 0x192c235825b1202 0x1ac400a800f0032)) (q (w 0xc2464983130d7e 0xafa06ec0c90d6a 0x14fc0bac459102a 0x2aac25e84bf0d7a) (w 0xf4464a873f08de 0x149c32f858d0d92 0xebc1d886c7167a 0x540078019071e))) (q (q (w 0x1ac4098812d0256 0x32435a83090626 0x5d20c1c0dd0832 0x149c098812d0256) (w 0x199425f83da82eb 0x17d425e864302ea 0xc4c35f86b11556 0x197c06e84190612)) (q (w 0x1b1c00a8019001e 0x63612a834c82eb 0x11bc0c1804b02ea 0x1b220bac0c90d6a) (w 0xafe1e882218b1a 0x5d2110c3cb0441 0xc243638221057e 0x13a447c8aaa82eb)))) (q (q (q (w 0x199436483d1097e 0x8840ba853f0a76 0x106418486b10d8e 0x197c189818301ba) (w 0x5400c800f0096 0x5d606486b508de 0x20cc11c823b1471 0x1b244dc83cb07a2)) (q (w 0x6429f853b0cca 0x8863588015001e 0x1af425e8c8308a1 0x127c53289b90afa) (w 0x6441985490942 0x4c40968015001e 0x1a3215fc6bf0d62 0x127c3dd43db86b6))) (q (q (w 0xafc3ec44a384aa 0x128c02586bf0d62 0xe2c1ba42bf88de 0x141428485871132) (w 0x1b2412984970866 0xf4445b84e913ca 0x4c409582e905c6 0xc241e3831307f2)) (q (w 0x11bc025865f01ba 0x3c39f80c90d6a 0xafa25dc0150032 0x5d411084bb140a) (w 0x1cfc237804b0cbe 0x324c00a800f0032 0x37406486b50612 0x198a064cc950306)))))) (q (q (q (q (q (w 0x82431b40dd83fe 0x5400c800f02eb 0x116c19e8c008307 0x3254237873e83ff) (w 0x88600a8019001e 0x1af42818a9b18fd 0x139422d846303fe 0x1cfc0c38131025a)) (q (w 0x5400c800f192a 0x1394534863683ff 0x640078663030e 0x80c24042bf802a) (w 0x2c340f68663057e 0x15b42b586bb092e 0x1afc35884e5118e 0x193436386c90a92))) (q (q (w 0x1cfc63281ff0096 0x5400c800f192a 0x323c1cc8662857f 0x6400a81830d1a) (w 0x6bc46d4309801e 0x26e451a87a31566 0x8a4184833d897e 0x15240ff82bf045e)) (q (w 0x1a3435f86b10d92 0x1cfc63286c70306 0x5400c800f192a 0x7fe06486b90b2e) (w 0xafe06485970d71 0x2b52184c4fb13fd 0x126442c84bb95ae 0x60c34686bf0d62)))) (q (q (q (w 0x5400c800f0442 0x133e15f86c90a92 0x1afc35885670975 0x3c11081830d1a) (w 0x1b242a480150032 0xf407144bb857e 0x9421a80c303ea 0x12ec1a4834d065e)) (q (w 0x1ac43df87f1099e 0x1b242a4844b038e 0x3c15f81830d1a 0x209a25dc0150032) (w 0xc6c4d78af30a1a 0x27f414c866904e2 0x884296835104a6 0xc0c19c838107ca))) (q (q (w 0x3c0ff865f141a 0x32435c80150032 0x19464588c6899f 0x14fc22c8271053e) (w 0x126427484bf0d7a 0x4c409684cf0c96 0xc0c2a4844b0d7e 0x12ec3268a0d1382)) (q (w 0x32435c88a90d0a 0x8840c1868d0d92 0x6400781ff0cbe 0xafc2728187002a) (w 0x60e061835a8263 0x1ae409885a30d8d 0xb6408440c98192 0x8862a189728263))))) (q (q (q (q (w 0x4b409780c90cc6 0x6400781ff0cbe 0x36446e40c9802a 0x53422c8664825f) (w 0x2ac40fb84bd097e 0xdfc05e80d90cc6 0x324127824d04a2 0xafe29f866483ff)) (q (w 0x31e42e483ab0ad9 0x127c2b442d98942 0x128e1dd84a28977 0x87c0cb89e90b91) (w 0x22cc27481af09ea 0x11bc25f84850fb6 0x239c42b81c2843f 0x65c2f782eb0bfa))) (q (q (w 0x19241898ac709d2 0x199423184bf0482 0x8e4267c3d10e7e 0x14fc2a186630476) (w 0x1940e145538a6e 0xb8c2fe829f0b13 0xb340cb8b610bde 0x8ec11c84e90fb6)) (q (w 0x18861c78463097e 0x1a1618683070fad 0x1f5a310c38f0c42 0xc3418386b1940a) (w 0x1ad61ae82410c92 0x281454989e907ad 0x1f6c0cb85f70c8e 0x193431086b509d2)))) (q (q (q (w 0x19242a98ac90702 0xaf415b835d0482 0x8ec11c80c90562 0x12fc29b873f08c6) (w 0x150c331853f0cca 0x38c149843e8aa7 0x1932149c34d1526 0x133c310829306a2)) (q (w 0x93c12582410c92 0x8ec11c850306ba 0x12fc29b873f08c6 0x150c331853f0cca) (w 0x9342a98377017a 0x2f3a267c3c70192 0xa4c3df80e101fe 0x2aa4104864d0d1a))) (q (q (w 0xaf412086491592 0x193c15882b70496 0x87c16684028aa7 0x27a42a9831309d2) (w 0x18dc27a84f70a9e 0x121451a88b303de 0x199423184bf099e 0x14dc29f86630e7e)) (q (w 0x32412086490a86 0x215c1e888e6843f 0xbac2fe81c313c2 0x2b1c27481970bde) (w 0x191e25f84cf8626 0x13dc2a789e90aa5 0x188451a88b309ea 0x193405e86370526)))))))))) (q (q (q (w 0x2b241f289af06fe 0x90432484bf0c8e 0xadc1ae824f049a 0x87c06482b1057a) (w 0x1152149c23b0472 0xd8421445539756 0x2cbc12d891315ae 0x11d4325849910ea)) (q (w 0x168c32785530a92 0x904324825109ca 0x15cc06482b7049a 0xf944d7864d0c6e) (w 0xaf415b824d1592 0x8e410f80c90562 0xf941bf43618476 0x113c0de84e08aa7))) (q (q (w 0x56431b41bd88aa 0x6f40b681648c43 0x93415b8573043e 0x188427282510192) (w 0x18860ad863682db 0x133c1b0416d82da 0x69c25e82410c92 0x8e40b6845909c2)) (q (w 0x15cc10f81bd08b6 0x944064824d056e 0x5b64d8866309ca 0x118c4d882930cc5) (w 0x1b420b6c16d0cca 0xaf415b816d18ee 0xb6c0c90562 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,25994340335139282386731012),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,114358941237381),(22,10537353349),(35,9076843046387410083975),(37,6980034645),(39,9076770979996205637767),(41,609138438975003871658447847592),(42,7305698876042572267655),(45,508963937195270151),(58,1067447680156934276),(64,58829375463477),(66,113260906021007),(67,1040433780048076967),(72,7674602217475293642768),(83,100067639189659),(87,959366236432547868),(91,7859209291242790887558),(100,1335409),(103,117110270566547),(110,6678482543293225795638),(124,1126021967331868859),(141,1121527164602982497),(146,32040223829836485148057604),(147,1324114368627269638),(148,218259904036963),(151,67103315912816914985099409),(152,1135039063398785172),(156,88255422209552704338296836),(157,1315106069726666756),(163,604186074354943536044875022504),(164,73752887671156228920418452),(165,1026919682362613892),(169,139102516093015),(170,14351972260597132320786),(171,4612109407376003186714),(178,819750800968704134),(179,131404995559591),(180,1035927981531652230),(182,64985149857110767688359999),(186,99515601305732),(191,1806001728584532012),(193,34088551882759),(194,563017029469773901),(197,572019281995743291),(198,6174711885),(199,1031443076219117701),(200,102266259734690),(207,98967322140813),(208,623995533130310267332200071364),(216,30239925592079),(218,3318039),(222,628947897750361596845895565510),(233,118209647976595),(234,74357940935341591244529847),(235,468427692728123400),(237,837769598330101906),(240,67623992074276),(246,21104030014093391959391525982865735735),(255,4990022472860903490243846715875390),(256,8855446074956545376392),(259,14698127508),(262,508962288934977606),(272,118209782366374),(273,9076897086833086128283),(274,139100771729555),(278,38085074311364760614322205),(288,80273342496835),(289,1010193228048634083570570797104),(293,887298196832829572),(294,896305396087570564),(295,950348591616016516),(296,124804368744580),(300,4649047937567345532983),(304,8560329651539981877303),(305,11953940565911115702276),(310,116561924366468),(311,125358017388676),(319,495453140528324615),(320,12027736550504854511622),(325,9076811516241478590614),(326,126457663250566),(342,15053020595190753755202),(344,923326993851793540),(346,108312432640133),(347,932334193106534532),(349,554003234286264358),(350,986377388634980484),(351,9113659926605745651814),(364,170159961016954809447304348015367813546030),(371,38387453479846891496267846),(373,1842030525603495980),(374,69826572378191),(376,74357719601440902302318798),(379,68725651243059),(380,4990064567963310287404147288637574),(383,1148539965200261270),(388,6778806357),(392,4169459613798752854093),(396,62128917299217),(409,6308945939),(411,13503584177088541343790),(414,172884214058004656884662316697946511851564),(425,118761551593620),(429,34088551882774),(443,999917878962077846),(446,3285287),(457,441403896880578610),(458,14757823148216879308818),(460,56080931938357),(461,572007736318550042),(463,9371954913422083276942),(481,20605326109423714648438051064443846684),(482,2515281262251981731506388558430236),(492,1823994135116398598),(493,54407048935482758047129622),(497,68725987065885),(499,123709555335313),(500,9408843898519966613556),(507,74357940935341591244529842),(522,213861857525859),(535,1062977070777794724),(538,30225580658762184805892100),(549,563017031214342189),(550,1134999471584419925),(553,1071984270166769830),(555,68725181653069),(558,572019281996062790),(578,4685981958661636603942),(583,4169432579004298559535),(584,38217860739756093822885803305158148162),(585,69825297080375),(586,468430992672546863),(593,68727060734029),(596,13429734148748914294828),(597,307042983687519092713074475052),(598,307042076882518952194490089516),(604,131957302001805),(605,563017031214661709),(609,4169432591651031146543),(614,906210496653181138927253831743),(616,9335097462319832735908),(617,1085495069048594558),(618,74357830281905344760897734),(619,74357830281905344559308966),(623,131957436235919),(624,1144046262788145326),(625,1144045712428351662),(643,131401304367238),(647,123314344747336099095494722),(648,7305671852795540676743),(649,16577421469),(653,70126220757662195010773079),(665,9408961004756541432034),(681,9076811512392852226198),(685,77078097897519442973646995),(687,1144052860663316666),(689,37782953708079925550268453),(698,1000293939306824141793743487026),(705,131952670416977),(708,1369121227842879497),(709,119860593524904),(717,563012082607071317),(727,1751936540138848260),(728,122056328003731),(729,1769950938648330244),(730,1787965337157812228),(731,140202431103133),(732,1751958533056086060),(733,1823994134176776196),(734,4686017992406457778224),(735,1842008532686258180),(736,486445941139349572),(737,3186967),(738,3252503),(739,307042076661112988414421516332),(740,262470492037476332793191841836),(741,14295474323),(743,3318043),(746,3318049),(747,3350817),(749,3219749),(750,3252517),(752,3350821),(753,3186983),(755,3252519),(756,8744567407048492089396),(758,3350823),(759,1769972931565568044),(760,14352044320389790793794),(761,1783483730447679532),(762,14499618272979467206722),(763,1819512527466643500),(764,57181383073797),(768,3285297),(770,3350833),(773,563009883046584356),(774,3350845),(776,1315106070867517444),(779,3350847),(780,6174711813),(782,3252549),(783,3318085),(784,8523220012604641558660),(785,3187015),(787,3252551),(789,14794766178158820032578),(790,14942340130748496445506),(791,14610298737421724516418),(792,14647120165776485146642),(793,14757800630218742456338),(794,222855202075917003446466691076),(795,92368775725188),(796,224307217989731),(797,216060880781411),(798,222108194734179),(800,68725651497020),(803,2576145826153012246262525194616878),(804,80273342496875),(805,1026900988382969956),(806,954843394345042004),(807,1134987379439861884),(808,1143994578694602878),(809,1080944183911415920),(815,963850593599782998),(817,819735405523927094),(818,1035908187637710950),(819,1008886589873487968),(820,657604719426961424),(824,9003042556542897651821),(829,572024229798355023),(834,279806488954918483400961171522),(838,810728206269186100),(845,4169432579004164341805),(850,968391031027835037),(852,544992186539229222),(854,7969961830873688367239),(856,262472306053440099686055247938),(857,4685932413567103328260),(864,468429893093924934),(872,1117012568181407864),(879,468429892288667684),(886,70126220951341721758015622),(893,508963938873499696),(898,1491011),(899,14647138180723541983236),(906,574473998380395573308752715798),(912,8855473082259450224692),(914,1144039658134085701),(916,1144039658134380649),(917,1135032458007085123),(918,1026920778719633462),(920,1026937271394050132),(921,123616465476733269268643844),(922,1026919679208005684),(923,544997684566949905),(925,1135043461647171711),(927,1116972980930379896),(929,32039670540121858879045636),(931,508963939007627272),(934,53332018757661),(937,572025878461669447),(946,572025877991931983),(954,1324114369768120326),(959,126459139006569),(961,32040297616812779986280454),(967,1765480327390117934),(973,55531041947701),(975,161085299392611),(977,4612235519711716900941),(979,9335151509357007323230),(986,1144046255204147305),(987,69827377741886),(990,69825297276990),(991,4026982453),(992,67793203930858071529951519323565178946),(993,5838921760),(994,131948576833633),(995,2147663889),(996,67624126308374),(997,1013422079700344982),(998,51682885394454),(999,68725651243061),(1000,486445941139456085),(1001,9408839395470833500310),(1002,495453140528439366),(1003,262472306053458114634320543810),(1004,311992929939422362203222278210),(1005,4464621033075656753200),(1006,3837386685927398170694),(1007,139104864944248),(1008,8456732792),(1009,4169450606598088532013),(1010,69827377872990),(1011,9076811512942943682710),(1012,572017632124526614),(1013,572019281996005438),(1014,5839167556),(1015,69827377872958),(1016,3691421732),(1017,1139529467276443796),(1018,65592084914367230567915654),(1019,8560329651540653170743),(1020,69825498669118),(1021,46733808074805),(1022,5071218969410422660700352806011014),(1023,572025878662783005),(1024,707144865620754565),(1025,69827377725500),(1026,562979093835186205),(1027,50583239622709),(1028,62128917299232),(1029,563003285440167968),(1030,64381941429492603098791988),(1031,563017030140862524),(1032,2271904730338006202848682145497134),(1033,1144031964371361887),(1035,34088551882790),(1036,1787965339640979460),(1037,60480052568151),(1038,32989040255012),(1039,563007134804353069),(1040,572010484829143110),(1041,572010484829167686),(1042,108308070047826),(1043,1126021967331868829),(1044,9335097462319832473769),(1045,468430989786751023),(1046,3984965149814021595204),(1047,16711581748),(1048,130300651741276),(1049,69827377856604),(1050,62128917299292),(1051,76473634987712128990462130),(1052,53332018872349),(1053,117661570228358),(1054,16711598134),(1055,16711860310),(1056,62128917282848),(1057,1148555905367113890),(1058,572010484829044791),(1059,30240126844950),(1060,16711843924),(1061,6778749013),(1062,114905475416096),(1063,9187541525778134745284),(1064,68726255525973),(1065,17047691390),(1066,50583239565348),(1067,62128917282833),(1068,563017031214735452),(1069,8191138089631076294806),(1070,1026919676791791668),(1071,1085498367650955373),(1072,1026920776303419446),(1073,563017029805252677),(1074,734156016010969188),(1075,68725986992196),(1076,16711975012),(1077,16711483518),(1078,2039934),(1079,563012082338537504),(1080,66528037576771),(1081,68726725247061),(1083,1122336),(1084,16913473660),(1085,59380540940373),(1086,11275468809),(1087,11275468832),(1088,8560320698775009263749),(1089,69825297104947),(1090,436895898602676292),(1091,2039932),(1092,436900846605959197),(1093,436895898468458528),(1094,47834259308599),(1095,68725987008597),(1096,14905446626656480772125),(1097,572025879736918108),(1098,783720904035377307),(1099,436900845532217353),(1101,6715317457704702353462),(1102,876598),(1104,97926828761958442332684358),(1105,16711942240),(1107,68723033915421),(1108,68723168157725),(1109,1013428677844263111),(1110,495453140528291910),(1111,4058752127208035762198),(1112,508963937195270152),(1113,572024230469492830),(1114,68725181661213),(1115,57180980633668),(1116,74357239914028594649227462),(1117,9003042556540749717573),(1118,314470321470415540720478142508),(1119,572019281996030039),(1120,468430992404308006),(1121,8781695141208258961583),(1122,4686026999605779816518),(1123,563017031214735420),(1124,100064014860342),(1125,56631157776406),(1126,8855473099851636269140),(1127,56630687973398),(1128,1067410293070250052),(1129,9076870067985376133286),(1130,508963937061052424),(1131,11215841098488869036041),(1132,125355265302633),(1133,495453140528324646),(1135,114358941188231),(1136,495453140528439334),(1137,4686017992406793510960),(1138,1130522268155822230),(1139,15053034108739421585474),(1140,62129588469808),(1142,91818952851591),(1143,9076870068535266418886),(1144,9261364533069014925476),(1145,1135032458745126981),(1146,139102919516317),(1147,968371786755506323),(1148,59929558425677),(1149,6174761045),(1150,109408386842632),(1151,4161200147),(1152,53332421550148),(1153,572010485097168925),(1154,50583239434245),(1155,4501460462632102674469),(1156,47833453936695),(1157,122055858200711),(1158,9335025395928627847325),(1159,1117015317564457080),(1160,1080933736537448515),(1162,34155991781788153232621605),(1163,936835043887743109),(1164,69822679752751),(1165,1144034165945630846),(1167,122060220276871),(1168,779215654804922503),(1169,508960089911697440),(1170,62129588469840),(1171,4685981960860727042128),(1172,3910970979345934680080),(1173,572025879736918076),(1174,32038784983802034472189980),(1175,17614096554156082120650568836170743836),(1176,4649056922774018572332),(1177,972894631594533012),(1179,8389484636),(1180,563003834994483255),(1181,68725651243067),(1182,1117010915222388856),(1183,69827176046639),(1184,69825296998447),(1185,109408386940936),(1186,2150158270771006118236879765995536),(1187,30239858483222),(1188,549493036112388155),(1189,68725651152941),(1190,468430992672219143),(1191,468430992672809039),(1192,1135029716073300092),(1193,486445941273698372),(1194,980486898419940586668159139869),(1195,100063880544310),(1196,468429892825489444),(1197,1062977070777794597),(1198,8523702366),(1199,8456732784),(1200,3837377684776262672452),(1201,1098996520874180756),(1202,572024229395554336),(1203,227806962269875444903082770436),(1204,4612172464368527114300),(1205,108312969494662),(1206,57181114761233),(1207,1026940575633997924),(1208,55528894382085),(1210,314470623664994976676175855620),(1211,58830852235332),(1212,69826370846779),(1213,132505043869836),(1214,1085494518219399313),(1215,5839044627),(1216,2271899778577775274351287710793772),(1217,2271899778577775274351287710793789),(1218,277332120402588641210264829996),(1219,2150187984959095415146879673450502),(1220,981902380337037398),(1221,9076798001594171441302),(1222,68725584339012),(1223,9335151509360161947810),(1224,74961370777932934717407352),(1225,57181383213061),(1226,999917878961684551),(1227,53332488609824),(1228,108308875231240),(1229,73752887693691821793837204),(1230,122408425186410819356295234),(1231,119688342092277903713206338),(1232,1004420928631717972),(1233,4612194982366664065072),(1234,1080987069898653895),(1235,563003286044188704),(1236,53332622442513),(1237,609133602644441471966393925640),(1238,9297978721614351212598),(1239,9076811516241478590662),(1241,47832447107091),(1242,68726725247067),(1243,609136625549358428175966994566),(1244,572025879736934462),(1245,69823657410009289765077124),(1246,114360954527884),(1247,79723989368967),(1249,468427692862636064),(1250,752698978908615518205776330785),(1251,563007134804754509),(1252,1013431976379195575),(1253,98531291680774055686422596),(1254,5839167510),(1255,468430992672677956),(1256,468430992605569092),(1257,6912925715),(1258,463901001544548359),(1259,17614360195764928077450771906454241284),(1260,2150170653798176453410861072367660),(1261,109414628261968),(1263,10847149425139122552871),(1264,6510329873),(1265,468429892288561160),(1267,68723436593188),(1268,62129319985231),(1269,126455112474729),(1270,131952670613609),(1271,9003096605238333579428),(1272,100616589467780),(1273,33539064520742),(1274,58830852235349),(1275,572019281391935567),(1276,262471701406067351385574752260),(1277,10810269458237556883522),(1278,62129386848273),(1279,6778691666),(1280,62129386864657),(1281,508966138433806372),(1282,6376087637),(1283,5839020087),(1284,696387),(1286,123709488275664),(1287,69827377520690),(1288,75566940623003906559590578),(1289,6308945987),(1290,1098997070630109317),(1291,1121515068766961797),(1292,83016819294246),(1293,6509797398),(1294,53332488618013),(1295,549493036112338997),(1296,67074706038837),(1297,67103352950442793689596052),(1298,9076798003793396162710),(1299,441397847553171511),(1300,5839020054),(1301,8523368657784919343254),(1302,139105000063189),(1303,7859069666459330330756),(1304,262161),(1305,1736771),(1306,572025879736934494),(1307,9076798002144061571207),(1308,309519165997544756919495245870),(1309,1044928033423917065),(1310,9076838537839242788999),(1311,9335137996365948010660),(1312,74357129229057803783684231),(1313,1130525566757953671),(1314,1098997070629601427),(1315,495453140528414807),(1316,9003051565391419875492),(1317,936861432972189832),(1318,1085480220675416200),(1319,13503584177088541343783),(1320,37480611392548597035008028),(1321,9335079440773625299148),(1322,66527634972742),(1323,67),(1324,423386197419933718),(1325,923324245609709713),(1326,9408884439714182652111),(1327,71939646596776409689276550),(1328,544997684701659216),(1329,9408924972108949561510),(1330,2576128490155799620174094440783916),(1331,88859885128367218314625047),(1333,4612235519711314026566),(1334,3837359668177857462295),(1335,131956831363177),(1336,51682885484599),(1337,563000534513369133),(1338,391858251249369095),(1339,9003056068993060839629),(1340,490949539357368390),(1341,73753035317191154599231637),(1342,495453140528062471),(1343,9261373532570816012438),(1344,572025879535558743),(1345,549493036716564530),(1347,1076422440597127248),(1348,73753035317191154398240964),(1349,1130537661184376980),(1350,98229908794118235862171714),(1351,73753182904656193365115084),(1352,77078245471472032650027186),(1353,6644531285),(1354,257522661627167861782427516932),(1355,1103503968993730758),(1356,62129185644621),(1358,131956697145449),(1359,180229),(1360,563003286044188752),(1361,309519165997522238921358417926),(1362,53332421533776),(1363,508963937866604583),(1364,1139534415213011140),(1365,20605326119329653072614739004164243522),(1366,1040455223477985427),(1367,69826371084375),(1369,2576128491667288936085707345477676),(1370,544991085618315332),(1371,4027015221),(1372,604187283280763150677002821838),(1373,147019596890410258641206522568857549652012),(1374,9076798001593164415059),(1375,17046528094),(1377,4685981960860726591535),(1378,32038674285319895036256262),(1379,508967238012510256),(1380,1008926177124515936),(1381,262470492037476332790507159556),(1382,572013781216305199),(1383,130303739011220),(1384,2150173130585465956269840052797468),(1385,549710667369995814319500083332),(1386,21104029996757394931255398484823957557),(1387,4686022496006420889679),(1388,21103644603738431038246131261432184836),(1389,8560329705974398263431),(1390,119687567288493311217205314),(1391,68725181423645),(1392,32039855016569794759639046),(1393,47832917008437),(1394,32947139568993738032529436),(1395,981897982156111924),(1396,9076870068535266394247),(1397,9076901588234025877654),(1398,4685972946511357853718),(1399,68723436609589),(1400,508963388580823108),(1401,1031444175731146949),(1402,51682885427238),(1403,3691249683),(1404,74962477623119650682880150),(1405,1026906485068472348),(1406,7342691439533838475398),(1407,2150170653798360943369593620054020),(1408,274855635860932423614562992156),(1409,76472860093849494552281234),(1410,4685981958661636546582),(1411,51683154124870),(1412,468429893160902701),(1413,572013783833829438),(1414,1062977070777933987),(1415,68726725238869),(1416,311994441502579288907440308268),(1417,279808000370424893023302664236),(1418,15100870780),(1419,69827377856572),(1420,508967238281003105),(1421,508963389252026455),(1422,4685941425714160517175),(1423,21104030009139818081447655068085469228),(1424,572019281593335895),(1425,279807395833728110513388732462),(1426,126457663250575),(1427,7181320242),(1428,218257487749152),(1429,508966138500735047),(1430,123315119627687931564097602),(1432,14228578388),(1433,11073413173),(1434,69825901322327),(1435,277331515939669825596911108140),(1436,387345855864545312),(1437,508967238012370989),(1438,16979255381),(1439,68726725271643),(1440,1842020080779714564),(1441,7305658333200229924999),(1442,68726724976693),(1443,69825297096763),(1444,2150158270771006118243477641109550),(1445,262474119626695511910847709250),(1446,9003096605238333579460),(1447,17614238568165740802326436309092384812),(1448,119688268305299409180672066),(1449,140202765942880),(1450,783715406141620369),(1451,139100301541428),(1452,123709756735696),(1453,74357719601440902302277839),(1454,9335097462319832662180),(1455,76471790025011701868167220),(1456,17614218290707897049534109230584750124),(1457,1148540514217672758),(1458,17113677920),(1459,98967388340276),(1460,391858251249393671),(1461,309517654729598767095030841372),(1462,73753367372096930460311721),(1463,9003096601389706879145),(1464,9371648620262064889941),(1465,47834259185671),(1466,468430992873914404),(1467,1040457421158785193),(1468,96216999362696),(1469,12282396724),(1470,123156644495414),(1471,631419546256495266526410383522),(1472,1080949680596918300),(1473,17046683702),(1474,6641507992001781465140),(1475,17047150718),(1476,16443203741),(1477,3910993502292410744876),(1478,14362796118),(1479,17614339990118186069326309215617474566),(1480,32039855016571994386874374),(1481,57180846399558),(1482,572024230469156911),(1483,10884056434532395089986),(1484,1080995317645295770),(1485,136349106503689),(1486,9150598490336890331256),(1487,1117016417612955768),(1488,9335137994716478775460),(1489,604184865318429938479120285828),(1490,4686022496006420889647),(1491,14227767350),(1492,68725986992210),(1494,2292169807571370293487072987627524),(1495,5111771407403501709985383521550468),(1496,4990069519723467428909853051265186),(1497,180231),(1498,574473999819390250738065793106),(1499,77078245480486929828659350),(1500,91812912316438),(1501,2535563671855448907461402672087084),(1502,454917993894920229),(1503,4649056922774018555943),(1504,311992928758700120052307689494),(1505,2555846079644826301157929310846998),(1506,1315106070464995332),(1507,1040432131183288470),(1508,120407060545676),(1509,38085074311361462079471638),(1510,17614360195764928077432756408097587204),(1512,837764099563724943),(1513,15033172022),(1514,37480611392548597034950684),(1515,37480611401557445557133340),(1516,468427692258238472),(1517,10537296012),(1518,117661570228367),(1519,16711483446),(1520,6641530481409327251508),(1521,1117024664285020265),(1522,69826370822199),(1523,628947897750361596845895303334),(1524,14362001462),(1525,382843355815747613),(1526,138000991568022),(1527,4169459613796068098093),(1528,9335151509361034363042),(1529,1148554809681158351),(1530,125355600846953),(1531,116562259910788),(1532,1035951067718557792),(1533,1035926878462746676),(1534,1035927977974374454),(1535,1035953269560516713),(1537,8855473082259047522356),(1538,1080963974248079414),(1539,1080962874736451636),(1540,8412526004925090144308),(1541,3557064723),(1543,10469425180),(1544,117108525637765),(1545,122059683446929),(1546,7822126633767939391572),(1547,1139528365549494324),(1548,113809520992392),(1550,508963937866588197),(1551,9261373541367915528358),(1552,16643981366),(1553,8560329707623531487365),(1554,237585),(1555,125358352932996),(1556,2292174757820628414903070497103876),(1557,468418896635412488),(1558,51683154124822),(1559,69825095983126),(1560,936828446482432135),(1561,1076480171736342663),(1562,1139543212379906212),(1563,16107044918),(1564,123314344702294604793872450),(1565,57181114777617),(1566,1130537661385842884),(1567,139649319157812),(1568,810733704968315012),(1569,122059146576007),(1570,122106193731488467680346156),(1571,139103723774005),(1572,2251609936497372893390938084573223),(1573,508960089374457885),(1574,53331481591837),(1576,140202431127709),(1577,572019281996005463),(1578,1144040757646008425),(1579,110621398472192531379150926),(1580,16979918960),(1581,418865005472260125),(1583,56631157776391),(1584,1139503072822354004),(1585,116557896908809),(1586,9334710100518767632471),(1587,486445941273698389),(1588,1499188),(1589,1035947775090065607),(1590,572019281593229374),(1591,311992929939435873002104389698),(1592,73752924587181618950193358),(1593,3911124121526622322720),(1594,609133602681357510002217107588),(1595,136898996650116),(1596,37783470270965980770877486),(1597,18777536198221792417160497933645725740),(1598,1139533859148005463),(1600,3800452665382124576807),(1602,51133398310982),(1603,118761551200325),(1604,6174711827),(1606,126457864577158),(1608,51682885623830),(1609,1335350),(1611,1335416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff210fc67112dd 0x193c2a384590a42 0x1edc2bf8665097a 0x93412887eb0b02) (w 0x14dc0b680c9049e 0x2f410583da8527 0x198c14983c706fe 0x93c1268537040a)) (q (w 0xd42149c16d0192 0x6f433243618702 0x944272845b08c6 0xafc06482b7049a) (w 0xa4c39f857308c6 0xe043238ac88527 0x130c4bc82410c92 0x7cc05e837709ea))) (q (q (w 0x150c331857d09f2 0x12fc3f583c7049a 0xaf415b82b10526 0x5b429f86650192) (w 0xf6e1c58376857f 0x2e42267c199169d 0xb8c15f864d11fe 0x153c40b843f02a2)) (q (w 0x15f434684f509ee 0x199425f81750fd6 0x19242a1853f0cc6 0x154a0a8c29302da) (w 0xa4e0e381f3017a 0x12f4332862108b1 0x168c32787ef1372 0x93412882930cc6)))) (q (q (q (w 0x5440b680c9049e 0x7fa149c1750d1a 0x78a15fc15102da 0xd2426381e5099e) (w 0x1ef42c088830aa2 0x192415f83c70afe 0x31b40ba868d0482 0xadc1498ac90ff2)) (q (w 0x5b406482bd0562 0x205c0fc86628527 0x12f428f8459029a 0x160434685470cca) (w 0x14a40ba857f0fd6 0x9441e387b70c9e 0xa4c326824f049a 0x7fc064816d02a2))) (q (q (w 0x19420a8c16d02a2 0x3820b6c15107e6 0x7fe1bf81f9817a 0x1a340e38bcb06b5) (w 0x192406c866302ea 0x9340b6837f017a 0x194429d80c9049e 0x4d40f0415182a2)) (q (w 0x2a420b6c44b045e 0xe241a8417583a2 0x12c326824f0496 0xadc0a8898908de) (w 0x1cfc06482bd0562 0x8c43e741d198ee 0x15ac099821e83c3 0x291a10fc1e7118e))))) (q (q (q (q (w 0x80c3314293897e 0x262431b8399057f 0xaf415882b702a2 0x87c114833d0192) (w 0x165c32885490896 0x92c120864904a2 0x2624632864f08de 0xaf415882b702a2)) (q (w 0x74463b873f0192 0x9dc58e80dc843f 0x262463b873f08de 0xaf415882b702a2) (w 0x2e942e4433d8192 0xefc1d6822b0466 0x231c1ac80af0457 0x2ddc32588590932))) (q (q (w 0x1524176833d0cca 0x93c12582410c92 0x193c237804b0c9a 0xadc0a8898918ca) (w 0x1cfc06482bd0562 0x1f0c15f433d98ee 0x231c1ac80af01fe 0x12c326824f10b2)) (q (w 0x2624632864f08de 0xaf415882b702a2 0x2ddc3258c770e7e 0x49a057c0c90496) (w 0x7d40d78273172e 0x31c3e48b73111a 0x152c0ba89c70cc6 0x13e42a384f509ee)))) (q (q (q (w 0x19945bb864b015e 0x92c120864904a2 0x3194327846f049e 0xac415b81511312) (w 0x31dc39f80c9057a 0x2be31b833d0ca2 0x2bc06e83f904b1 0x18dc10f868d067a)) (q (w 0xadc0a8898908de 0x1cfc06482bd0562 0x2da2057c1d118ee 0x49c18683071872) (w 0x199422c84bd09d2 0x934120864904a2 0x1264298868d0a06 0x12c326852d0c96))) (q (q (w 0x1cfc632864f08de 0xadc0a8898918ee 0x53406482bd0562 0x274c4c989d681bb) (w 0xbac2f380dd04ee 0x2b8c0fa81af0be6 0x90432480c7038e 0x192c24c8b4502da)) (q (w 0x2bc298868d0a5a 0x193c237804b0c9a 0xadc0a8898918ca 0x1cfc06482bd0562) (w 0x2cfc62f40dd98ee 0x264c12b8a951626 0x9dc4a9881b0826 0xd920bac499168a)))))) (q (q (q (q (q (w 0x120a0e8c331167e 0x199431084550406 0x5b406e866302ea 0x14c4296868d0c96) (w 0x94427280af0a06 0x12c326824d0482 0x2624632864f08de 0xaf415882b702a2)) (q (w 0x2be63b873f0192 0x2daa06ec231118d 0x13a4277894b035a 0xf7451b41518aca) (w 0x87e27b836882eb 0x1f9212bca890341 0x15aa12cc6fb098a 0xac61758a390466))) (q (q (w 0x20cc56b822b118d 0x261a115c4990a92 0x8343a38b2b007e 0x96c1d783a50626) (w 0xc6c190891a856f 0xafe1d887b2857b 0x2a5219ec6df068d 0x10221a3c06300ba)) (q (w 0x135221fc30b076a 0xbd404644cf8506 0xbf41ba42f5812e 0x2a226ac53f089e) (w 0xa0c45c40a98a32 0xf7451145218a7e 0x140c3f345378672 0x17406180e48aa7)))) (q (q (q (w 0x4cc3f88c3e8acb 0x18863738b870e3a 0x7ca35ac23103cd 0xb0c13146b79782) (w 0xf0e18383c28d73 0x2bca35dc3dd1449 0x14341d146bf87d6 0x14dc35d83dd0146)) (q (w 0x64c0f345378672 0x29412646c9832a 0xf9456946df8066 0x310429b80b88f73) (w 0x14b41c08355142a 0xc6c5734537867e 0x13145dd47bb8642 0x35c0688c748f9f))) (q (q (w 0x2c05c47e79376 0x238c0c98a028ffb 0x20bc37f4193893a 0x206e0788116902b) (w 0x1eda43ac0f115cd 0xe842af4899879e 0x31c2111c2230a3e 0x2841aa455f8a5a)) (q (w 0x308c346855f0d76 0x148429686cb15b6 0x2fec39a853f082e 0x227e22d83390702) (w 0x2941bc839d0a3d 0x14b419c83550142 0x133a052c4170a7e 0x12c45a644cf8a7e))))) (q (q (q (q (w 0x133c57388a595e6 0x2b6c611868d014a 0x11bc20b86cb0dfa 0x1cd4296845b17f6) (w 0x3dc05483a29173 0xce41a78af307d6 0xd6405686888153 0x125c2a485690772)) (q (w 0x14b45af842b0e02 0x11b419c80a901ef 0x1a3406884cf08ce 0x1b2c22d8adb1846) (w 0x2fec20b846f0dfa 0x2dfa45cc8b90e6a 0x22e4381455b8ab6 0x308c3468b6d0ab6))) (q (q (w 0x14b436586fd15b6 0x1cd4237853f082e 0x116c19c86ab17f6 0x22e444f86f29173) (w 0xd5450a8b84913f 0x14842af86bb02ea 0x22e629f852d0672 0x147c270818903b5)) (q (w 0xe741f484590d5a 0xce40278a370512 0x1b2a027c2b30a7e 0x9ac1ab80331492) (w 0xce4052804f0d1a 0x1b2a027c4170a5a 0x13c638418988ea 0x1352027c52d0672)))) (q (q (q (w 0xce402782830312 0xfcc270404f882e 0x1154227815905fa 0x11d420b853f06da) (w 0xb041fb8ae683b7 0x186c04388a103b2 0x17425e85af08a2 0x1bac14f8a6100c6)) (q (w 0xc4c20c889f0686 0x4f413880990dfa 0x2a421584971492 0xce429f837f0506) (w 0xe0437981db01a2 0x13c56d8c230d1a 0x1b2c23a852d082e 0x3dc06880a8809f))) (q (q (w 0x10dc20c83810de6 0x156c38184cf09ca 0x308c34683390a7e 0x14b42388b6d15b6) (w 0x2a63558417009e 0x2943798af301ed 0x10dc20c80a91172 0x156c38184cf09ca)) (q (w 0x308c34683390a7e 0x14b42388b6d15b6 0x1b2c3558417009e 0x3642a1837e809f) (w 0x18c02e85b4814b 0x3de06c81148153 0x161a0edc38b1449 0x17c07342fd9732))))))) (q (q (q (q (q (q (w 0xdb64a689d480bf 0x2b9a1cec0f10d11 0x1a321f4c3eb07e2 0x131c2fb43f781a2) (w 0x135612a888488b3 0x15fa267c471099d 0xb9414c44cd899a 0x156e1e883050af6)) (q (w 0x186e1e883050805 0x8542b48b010fc9 0x1ab62a487b71006 0x2b6a442c069122d) (w 0x1d0a45cc41708ea 0x165427148dd8ab6 0x242c33644e389e6 0x39c0708065017a))) (q (q (w 0xc0c46f48eb878e 0x23ac4f084070cda 0x28c433648df80ce 0x168438048df91be) (w 0xc445f285c891d7 0x12fc20981930986 0x19b41f9891e8327 0xa2451544c38242)) (q (w 0x30c403386ca9227 0xd4433682d7059e 0xf1c1f4850313c2 0xce406b837706f6) (w 0x246e0388108922f 0x2fec39a88b90d95 0x4c05d8108923b 0x1bbc5f080710016)))) (q (q (q (w 0x278433683290672 0x35c1bb83e9078e 0x1bf419180948177 0x19c288814d090a) (w 0x1bdc4f0866d00ee 0xddc48983c707d2 0x247436580bb01ae 0x47c1ce81128177)) (q (w 0xc8c2038ae707d2 0x278433680950606 0x1341e38118873b 0x134142839d00a2) (w 0x191a1cec0510092 0x1ba42228be5154e 0x1bf439083130406 0x247437c86eb073a))) (q (q (w 0x1b2c14486f704e2 0x12161dc88ea873b 0x140c12988fd06f5 0x144619c835506a6) (w 0x244a406c0b31019 0x35c1fb48fd81ae 0x3d607a88f687ef 0xfdc2888057012d)) (q (w 0xb5c133896d0cda 0x1bcc1a98253059e 0x6642144511913e 0xf9428883e891ef) (w 0x25a288c82f0dfe 0x9bc336802b0062 0xa64181825312da 0xd542968a9704e2))))) (q (q (q (q (w 0x1bcc44f833904a6 0x247641786ff0a22 0x24d6202811f0d59 0x7cc0fb81cd1891) (w 0x24d41e58a650fde 0x247648e835292df 0x103a4b9c4950af9 0x9c44c4c2990606)) (q (w 0xd541a98a9704a6 0x1bfc44f8339123a 0xfda48ec511105e 0x140c1bc835304ce) (w 0xce448e83550a22 0x12a420989388a23 0x18cc37b84bf117a 0x195c05f853f0fde))) (q (q (w 0x25bc1bc862b14ca 0x6741e383cb133a 0x1be43758833126a 0x18ce19c834306ba) (w 0x1a24406839d0175 0x20bc37f85110772 0x2ec31988028177 0x6dc5a3823c8177)) (q (w 0x18542a4857f0fca 0xe7440646338c5a 0xf1c49a83b90d12 0x1ba42a1837906f6) (w 0x144419c86f90176 0x20bc37f86f30582 0x1a24489880c8177 0x259433d811f0dee)))) (q (q (q (w 0x144419c85490176 0x12461840bb8de6 0xdee288880d122e 0x1a2408f8877012d) (w 0xb5c4b6866d06f6 0x14a41a88253059e 0xce437980bb0e02 0x2ee41786ff113e)) (q (w 0xd405c80130f71 0xd607d82af0d56 0x144401a855306a1 0x283201ac3390176) (w 0x2e605d8aa9059e 0x21644f4838f0fad 0x1bac2d586fd146a 0xfe4160835d0df2))) (q (q (w 0x1bd448986f70826 0x157c05c87010a92 0xacc19c82af0176 0x144401a8689101a) (w 0x2e606b880c806b 0x8ac37e831f1419 0x1bd444f86f90dd6 0x2e458187010d12)) (q (w 0xacc19c82af0abe 0x1bfc28880350142 0x2e434440bb905e 0x2ec37980e1023e) (w 0xd62888035017a 0x290c142882715cd 0x20341f480d706ee 0x2e601a85110672)))))) (q (q (q (q (q (w 0x18ba009c0130ff9 0x313403180bb9032 0x1be43758ae705b6 0x2bf41d1431f823e) (w 0x1ba418f837b86a2 0xde4281850d0a86 0xd419c86ab06ee 0x38405e80e71206)) (q (w 0x2e40098689023e 0x2e601a83e90a22 0xc7e1ee83e115cd 0x47433687bb1419) (w 0xbec08c439d81c2 0xe7405e83770aa7 0x2e4379831f15ce 0x16ac37e439d806a))) (q (q (w 0x1bd452987010456 0x1bac07d839d0a6e 0x1bfc44f83390df2 0xd405c86f3105e) (w 0x9c406b8376873b 0x283418185378532 0x28dc281835104a6 0xc7c1ce8689101a)) (q (w 0x144401a80b90de6 0xce441786ff113e 0x15444a8112806b 0x15606b80771242) (w 0xdfc28187f512c5 0x203419c80350d56 0x42e085808c8173 0x2e41fb806d0206)))) (q (q (q (w 0x1563558055101a 0xa8402b896d0cda 0x1bcc365829904e2 0xe0c37f889f0702) (w 0x270c05d40b9806a 0x47c48180e1189a 0x29437480b90d12 0xa8414c806304e2)) (q (w 0x227c19c86f90dd6 0xe0437983830dfe 0x56c0b940b9806a 0x20645b340bb88f2) (w 0x101c365899f00c6 0x47c0708c4d01ce 0xe0437986f90dd6 0xbbc02a431f806a))) (q (q (w 0x2f24573807f011e 0x1a24032866d00ae 0xa1402a439d863e 0x1fc08980ed0d1a) (w 0x19b403683f700ae 0x14141d1451180ca 0x144457380f112c6 0x2e41298339073a)) (q (w 0x44a05cc31f0d12 0x35c03b828510ea 0x19b405c880d00aa 0xc7c344805700ca) (w 0x209c6098ae680ab 0x9c4336837f0a1a 0x38c14f8121017a 0x227c19c805501ce))))) (q (q (q (q (w 0xe0437983830dfe 0x1b2c18f8689006a 0x1fc1b9811880ab 0x1b402b808e8173) (w 0x23e05e83f701c6 0x3b414280270d19 0x2e4047811306fe 0x2e601a833900fe)) (q (w 0x2f22047c08f0225 0x1f4406819100de 0x209c2ae808f00ee 0x1aac05c8ae701e2) (w 0xc5433683030672 0xd41c086f300aa 0xa3401780ba811f 0x25403b807f0d1a))) (q (q (w 0x26437480a5012e 0x15c03185b51032 0x39c31786cb0076 0x1a2408f890301c2) (w 0xce437c86eb011e 0x1bf4182830b0606 0x15418a866d0626 0xbe01a83810de6)) (q (w 0x21d202ac1210f8d 0x1a2408c811500fe 0x267c4aa408f823e 0x2ee05480e68173) (w 0x1bcc37c86eb133e 0xbc16080350702 0xc7c0548954863f 0x47c07386f90dd6)))) (q (q (q (w 0xc7e01a83810de6 0xc7c07080bf16cd 0xe04379811f0d96 0x203448d431f806a) (w 0x31b40c98aaa86e7 0x1bf439083131372 0x1fe437b86f90dd6 0x1a2448f83728327)) (q (w 0x28c2017c02f063e 0xbc336831f8242 0xbe01a83810de6 0xdcc1cec0770125) (w 0x1214344807106e7 0xf1c4f0866d0dfa 0xc4c181802f07d2 0x121601a83810de6))) (q (q (w 0x1bf4242893511d5 0xe0437986f90626 0x121601783c7006a 0xdce038832306e5) (w 0x1dc087880d0209 0x16b45f68a2c8a23 0x203403388ed0422 0xb44288808d0212)) (q (w 0x1c41b985110126 0x1214203811f0d12 0xdbc4f0866d07d2 0xe04379802f078e) (w 0xbe2b980350706 0x1c0a01ac80d0211 0xd21b7c02f0b2e 0x1bcc01787030986)))))))) (q (q (q (q (q (q (q (w 0xfdc047403586de 0xfcc01a807100da 0xbc381836f0de6 0x484336811f0d12) (w 0x1c0201ac36f0de6 0xbc38183b90b1a 0x2a1c2c3408f8d12 0xb6c57343738932)) (q (w 0x1bac62888090fb2 0x258a1f4c7030df2 0xfa2135c52d04d6 0x1bf21f4c02f06ba) (w 0xd41f484858b2a 0xbc381836f0de6 0x144646f86ca87d3 0x6b440f82e91289))) (q (q (w 0xa7c27784e900ca 0x1bf418984991012 0x1c0c37c86eb0b2a 0x1bcc01a889f005e) (w 0x205402786f506de 0x7fc1578271051a 0x14ec19c83e90a22 0x1c0c2c68701006a)) (q (w 0xfcc1b786f3005e 0x163438083b5074e 0x1c0c1b786f3011e 0x35c520404f805e) (w 0x7fe054862e811f 0xdbe20b84751051 0xfa601882d704d9 0x144637a84991811)))) (q (q (q (w 0x1ee612d84990b81 0x1fc216ec2dd0fb9 0x1f1e07387bb8042 0x12423eec87d01c5) (w 0x13fc0f24491886e 0x54c38f47fd8696 0x5840fd480d8e82 0x2bc32941fb8a82)) (q (w 0x1b0e06486c28ca7 0x15a240ac33f106d 0x20a63728687077a 0x2ae05580b10ca5) (w 0x10aa41bc3e90865 0x229c343487595e6 0x27b4371489f8dca 0x1b5402586d291bf))) (q (q (w 0x1bbc02586f09227 0x21d62968874922f 0x55a416c25b1059 0x2b920abc32d0756) (w 0x15a42b6891d842a 0x2bd41b381af09ee 0x1b4a490c0c714e2 0x293c3ea49358412)) (q (w 0x14b450846a98d52 0x7cc3ba81f49273 0x16bc19789fe928b 0x255602e80630bb2) (w 0x2e4c41982c714f1 0x26c60db87e492df 0x3bc08b49bb8f6e 0x32606488649383))))) (q (q (q (q (w 0x2722269c4d30d85 0x4ac36f46c387ca 0x3d60ec80f48257 0x278a0bac33f02e9) (w 0xfd417f46df88da 0x12b624384ac85ff 0xa4a3f3c53f0fcd 0x121c48e429388ca)) (q (w 0x2476244898490cb 0x1c1a19ec25b0679 0x119458247079426 0x52605a8148930b) (w 0x1f02115c4690455 0x257431947c188d6 0x54649281508c67 0x1a5a4e4c4670f29))) (q (q (w 0x11bc3d549d588ce 0x11bc1fc8b6493bb 0x20945bb49e38096 0x151446f8adf180e) (w 0x20961de8a6f153a 0x3b44f2c0110ca5 0x2ac0f44a0381e2 0x71c603852f027e)) (q (w 0x2a742a288df038a 0x2d44074839a83d3 0x18f409485cf0c5a 0x2c9c0f885010472) (w 0xcac0a689b303d2 0x2e042a484370832 0xd743768c050e0a 0x105c22d854511be)))) (q (q (q (w 0x2cf44ee8a6f153a 0x2d2c28040e98096 0xf4c0f4863d964e 0x1c1460280e9176a) (w 0x237c22d835d0dda 0x10dc54e84170832 0x15144128b8114de 0x27743b28549030a)) (q (w 0x3a6195804b167a 0x14bc5bb813f1745 0x3545e341e9882e 0x18f40e281c7180a) (w 0xf4c0f48c071412 0x3a4005815d176a 0x10dc2a481850eca 0x29bc4ee87b50832))) (q (q (w 0x2cf41a188df153a 0x12c22d832b0a8a 0xab41e984cc81d3 0x16ac07441858cc2) (w 0x2cb40c241e993c6 0x2c5c0cd881c830b 0xf04419432b845e 0xab42a48a390562)) (q (w 0x2b42158c5f10c7e 0xf064198b170466 0x152e2a5838f0ad9 0x16fa31ec30b1115) (w 0x39c031805d15ee 0x85c10a81f28c7f 0x20960568a448ecb 0x222e59e81530e9d)))))) (q (q (q (q (q (w 0x103a4d9c5430e21 0x1d4a4f1c31b07c2 0xb7c3f2475385c6 0x127c4974a0b85c2) (w 0x15b42b48765033a 0x284663086e4925f 0x284e0d781b70889 0x1ae614f86b90539)) (q (w 0x20ba511c6c30e35 0x10f43f4420b8416 0x21e40f487ae8fd3 0x12c2ca89dc9457) (w 0xa444114a418f5e 0x28ac3bd804b0fda 0x1b92148ca410f66 0x2c5d747ed8406))) (q (q (w 0x105c0de89b7055e 0x156407882fc9047 0x1b94107829085fb 0xcb41978ae08523) (w 0x254a4dbc34d0692 0xb343a14a2b88be 0x290612d834d13fe 0x129e2538b09162d)) (q (w 0x101440180fd0d59 0xe6e1e783a70736 0x1212356c3cf1375 0xd401787031082) (w 0x168437e4035809e 0x2a4615829e809f 0xcdc32d865d0bea 0x13dc2ad8b56890b)))) (q (q (q (w 0x96c37c89ff1482 0x7460e88aca8cbb 0x10ba522c26706a5 0xc142034a4f85a2) (w 0xab42548b0e94a7 0x21942b64a698cb2 0x27ba432c5491066 0x2d1c48e49ef8a5a)) (q (w 0x287248ec61b1006 0x4e250ec3130772 0x6b4222413992aa 0xb1c2b449558352) (w 0x1ba2163c3b50806 0x55a53ccb7b0fee 0x8ec43285c901fa 0x1f943db840305c2))) (q (q (w 0x1be420282c70926 0xec4419819d0dd6 0x2dec3748549101e 0x1be447c8a6481fb) (w 0xec4419819d0dd6 0x2dec3748549101e 0x3f607e83d10796 0x105c22789db0855)) (q (w 0x55e25e87210a7e 0x2aac2be84f709a9 0x1bac20c852702ae 0x1c043fc802f0dde) (w 0x1bba170c6fd0626 0x1044db48f98692 0x23e427f81f103e6 0xbc30d86ef0df2))))) (q (q (q (q (w 0x23e65bd86e90de6 0x9542fe88d70e8d 0x65c59184ad0bde 0xf2c2bc8ac714c2) (w 0x186c18984090806 0x13e027870091af 0x1bfc37586f911ae 0x1ba411d8239105e)) (q (w 0x235e37980fd16f6 0x3f446b846f009d 0xbc37786f311f2 0x28e2027c82f0dfe) (w 0x2fc45d840fd8796 0x149c29f841706de 0x11b439a8bfb0bd2 0x1aac22d8c0708de))) (q (q (w 0x17a6380882f0dfe 0x13c37783b111d5 0x197239ac02f0de6 0xd7415b870100c6) (w 0x1d1c01f86f90dd6 0x1cd437e8313041a 0x1b2c02783b10bd2 0xade01786ef0de6)) (q (w 0x1bd423f885d086e 0x1cd4417802f0dde 0x8ec0cb84ac88ff 0x64c3ed8be514c2) (w 0x11d437b865d8e42 0x17a41d7847f0832 0x1b2c02786ef0762 0x1bfc0178b7b0dd2)))) (q (q (q (w 0x1cd437e8313105e 0x10dc32e447f8de6 0x20bc37f8b7b0dd2 0x2b1a32ec6fd0626) (w 0x125c2568157032e 0x149c20c86fd0626 0x1ba411d82390e02 0xa0c57347db96f6)) (q (w 0x12f40ab844f096a 0xc4c47a87db14c2 0x14fc38085270dfa 0x106432e86f7082e) (w 0x4120abc82f0dfe 0x20540798a490256 0x21c14c8ae704a6 0x113c22882710506))) (q (q (w 0xb8455584b5097a 0x105c1b7815718da 0x197437b853f1172 0xebc37584190a4e) (w 0x1a242f48701074a 0x13c37783b10766 0x1bf4189802f0d96 0x21e23f86f30e6a)) (q (w 0x64c6368437130d 0x20bc37f86eb0df2 0x3ce37e8b7b0dd2 0x8e411d8647056d) (w 0x8343a3803f01e6 0xc4c04386f510ba 0xe942f487350dfa 0x1bbc02783b1075e))))))) (q (q (q (q (q (q (w 0x1bac37c835d005e 0x1bcc3658b7b0dd2 0x29943f18b16809f 0x8ec17682c71472) (w 0xc4c3db839b0472 0x1bac37c86fd180e 0x2dec3748549079e 0x2302043c82f0dfe)) (q (w 0x11e453c40f39902 0x21c07986cb0dee 0x1c045bd86e90f6e 0x13c37883cf182e) (w 0x21e41786ff0de6 0x21c22d8a7917f5 0x1bfc379804f0de2 0x31c648404f905e))) (q (q (w 0x1bcc5bd86e9079a 0x10040e184ec810f 0x47c11f892102ee 0x384231843d0242) (w 0x17ec2f586150eea 0xcc416385f10c5a 0xd9c0d7804509ee 0x1be452c8a7106d6)) (q (w 0x31c043804f0dd6 0x1c045bd86e90de6 0x20bc37f835d182e 0x3ce1fe87c2808b) (w 0x1bcc0228b7b0dd2 0xdf423189448257 0x8fc2b7861302a2 0x29d40fa81af18f2)))) (q (q (q (w 0x13e427b854d0f92 0x1be4204811f125e 0x31c043804f0dd6 0x305c3808b7b0dd2) (w 0xf2441786ff06ba 0xc4c09586f3008a 0x165438140458de6 0x114043c6fd009e)) (q (w 0x4ae2d8868c808b 0x4aa0abc04f16ad 0x1a24442812b87ee 0x47c26183030cda) (w 0x269c1f984030242 0x1bbc0ab87010762 0x1c0c36586f3006a 0x5de02286f1009e))) (q (q (w 0x1bbc0ab886f0e01 0x11437886f3006a 0x15bc60381508327 0x55c38083b10ad2) (w 0x11437880350dde 0x47c272882f0dfe 0x1bcc0bb819307fe 0x11409586f082a3)) (q (w 0x41a095c177078e 0x23403e81a5112a 0x4ac034814100da 0x54424b84990dea) (w 0x64c08f84c30d12 0x1b2c35588570cda 0x1c041d8804f0e06 0x1bc401a86ef02ae))))) (q (q (q (q (w 0xd604386f3008a 0x8344ff82711579 0x13e0d18074808b 0xd203ac0630541) (w 0x206407140878b56 0x5460618bb28257 0x165c01a4157936e 0x1bfc0438c0682ef)) (q (w 0x5dc3814193905e 0x13b40cb892882ef 0x168c01a41a389d2 0x11d428842b78e02) (w 0x1bd2170c0870dfa 0x1b2c3dc82e111de 0x12f415b80870dfa 0x5dc01786ef0a7e))) (q (q (w 0x62422942e18326 0x2bb457a4189897a 0x31c0c4814d06df 0x2dec37482e10de2) (w 0x31c1b7418982ee 0x10a4147888c86df 0x207c0cc84fb09de 0x31c3b2892d094e)) (q (w 0x1bac11584991256 0x21c37e81770df2 0x20bc37f8b7b0dd2 0x131c15b81890dea) (w 0x1bc404386fd02ee 0x20bc37f8c0705c2 0x1ee437e4189810e 0xb6c358422b810e)))) (q (q (q (w 0x105c3658475037a 0x245c29f822b0dea 0x1bac37c834303d2 0x15243d1857307f2) (w 0x1bf40c987e5006a 0x62415b8177010e 0xf02115c82f0dfe 0x2acc55783d50942)) (q (w 0xa3e377802f0de2 0x8e411d87e50456 0x6240c987ef0f46 0x2dec37486eb0df2) (w 0x21c37e803507f2 0x6260bb82b70a92 0xfe437586f9051d 0x15243d1822b806a))) (q (q (w 0x1f943f7823b0472 0x21c39086fd1806 0x1bfc5bd86e902ee 0x224070428f905e) (w 0x17bc2fe81c301c6 0x1bec22284a103de 0x28143eb875315ae 0x8ec3f2828f03d2)) (q (w 0x300c3f787a30472 0x1be40c486f70e42 0xfe45bd86e90dd6 0x1bfc04386fd006a) (w 0x5dc15b8549105e 0x9c448486f08313 0xa3e5bd86e90312 0xfe437586f90d61)))))) (q (q (q (q (q (w 0x21c37e84c5006a 0x1bbc4b7835d0f6e 0x6241388177005e 0x2eec47d428f851e) (w 0x1bac37c84a11472 0x1bf40bb84c5098e 0x48c31f42e1810e 0x175c0ca873706fb)) (q (w 0x20cc15685c9077a 0x1be41708b17161e 0x131426383f90dd6 0x21c37e8b7b0dd2) (w 0x20bc37f896f006a 0xb860c4827102ee 0xac40178b070de1 0x1be44b782e10dde))) (q (q (w 0x9c401a83f90dd6 0x5dc26284c70312 0x15e411c80870dfa 0x5dc5bd86e9051e) (w 0x21c41786ff180e 0x1bf411587e4805f 0x1f92115c177010e 0x8e411d822b140a)) (q (w 0x64c2a487a30fde 0x1bf40bb8b7b0dd2 0x1622147c02f010e 0xa7c25085ef0bfa) (w 0x1f5c5058ad70df6 0x1f9411581e9051e 0x1fbc3d182390476 0x1bac37c8549005e)))) (q (q (q (w 0xd41fc8b7b0dd2 0x1bf441786ff02ee 0x64c0c48271010e 0x1d0c1a5402f856e) (w 0x21e17d8b24806b 0x218a0bbc209005d 0xbec5ee41898592 0x8261d987588327)) (q (w 0x2602115c1890b91 0x15f417485c9172a 0x27dc532428f8f6e 0x231445942b78f7a) (w 0x1dac148875885c3 0x2cc056865285f7 0xfde1ef88268737 0xcac3db82c714c9))) (q (q (w 0x20ac0dc44298a92 0x8ec0d884cb029e 0x130e3e3881888ff 0x1d520dcc9190371) (w 0x8fa288c153167a 0xb1c316861515de 0xdac27b833104fa 0x7d40a78ae306ce)) (q (w 0x24ea11fc1c7018e 0xca45d4454d8452 0x1d940d78bd48b13 0x161a2f4c1f503e6) (w 0x6bc5e645f1983e 0x18560e3835b03ea 0x8c16180c315fd 0x1024073832f065a))))) (q (q (q (q (w 0x20e43a6888901c2 0xbda161c11f0766 0xbde45382310772 0x194a323c4ff114d) (w 0x2c5a069c0db01a6 0x7a43ad40db8462 0x94c4ad465d8eda 0x1722344c4970cdb)) (q (w 0x14b44b1468d968a 0x57c03c81c08d57 0x57e0cd81e680f3 0x1a3a365c22f162e) (w 0x1d82374c3b10772 0x31f43ae46eb9116 0x1bc61da8b1e8ddf 0x1bce2d3859109c1))) (q (q (w 0x1bca37ac0510231 0xdc0c0826d055e 0x51e291884f028e 0x20f2136c2f30649) (w 0x9a40084205840a 0x30442e580ae84d3 0xb4e169826c8de7 0x27e237bc8fd0cc5)) (q (w 0x223c14846f985da 0x2f44a246fd967a 0x1c061e48c2c8dff 0xdaa381ca450021) (w 0x1f9a065c0cb04f2 0x112c346472187e6 0x2a0426384c50d1b 0xc4c20183a7076a)))) (q (q (q (w 0x152410281eb0e0a 0x1ee239ac499079e 0x321c4b447b988d6 0xbe429947bd8932) (w 0xbe610281eb0a6a 0xf12299c25b0da5 0x27923edc407071e 0xc9a3f1c01b002e)) (q (w 0x2c501810300da 0x207e2a787d68207 0x39a413c4c51471 0x20be43e866b0242) (w 0x92a41ec3eb1591 0xd4450a83a30146 0x82c4548204909f 0x285a42ec59d10f2))) (q (q (w 0xd6a431c3390706 0x2216532886f9032 0x23f432980ad0d0d 0xce41c1852506aa) (w 0xe0e10785a710c6 0x1b64369853310cd 0x14961078383110e 0x82c0ee81470859)) (q (w 0x20c423984170a46 0x83c1d8811b10a6 0x14941c188870b22 0x46e42e83831092) (w 0x83c0a3c5a90dad 0x46e41f811b0707 0x46a292c23b1729 0x2522c8c2050f86))))))))) (q (q (q (q (q (q (q (q (w 0x19ac02380771572 0x214c10782f917e6 0x148c20b84730fee 0xfe4272835d0a6a) (w 0x1644090811b040a 0x21b2023c38310d2 0x11c08d820b0e6a 0x21e410781470dba)) (q (w 0x11ec37040478b3a 0x1b820a3c04708ee 0x51c3fb420b841e 0x228a08dc11b040a) (w 0x82c429811b0b4a 0x11c105411b808e 0x2c4a023c11b0b1e 0x46e27584ef058a))) (q (q (w 0x162a0a3c2e30fad 0xdec1aa420580e2 0x2f62105c5550a52 0x3e2162c66b10fa) (w 0x2c6207cc33f07d6 0xcd42da42f9897e 0x29945ef437b8a02 0x28d41e883cb1372)) (q (w 0xc4c49384a1093e 0x1b6c36e86cf08ca 0x1b842d486d7008e 0x24fc27643838b4e) (w 0xe0c2ce86e488e7 0x126424f88a08707 0x11ee2c686e488ef 0x148e2dd85df1789)))) (q (q (q (w 0x1b821c1c38310d5 0x1b8229ac595143a 0x14d423d458f8b2a 0x3442d845358dce) (w 0xdcc36c459187e6 0x99c4b1826b0a0a 0x14ec1d886d30166 0x424055821086e7)) (q (w 0x18dc03981eb0157 0x163c34384e50b22 0x16761c186e70a6a 0x35c08c804d15f1) (w 0xfe41c1859d07e6 0xe2a2cec6e70a76 0x141428b837512c6 0xac17989a50b0e))) (q (q (w 0x1b417a80930052 0xe0c02a866b00fe 0x2f41f7853b07f2 0xbfc06b85910c6e) (w 0x1a1c2c7858b09ca 0xfbc19f85b687df 0x1b9c29a86870b3a 0x1676497858e87df)) (q (w 0x1b7436787c307fa 0xd6c3e483c9079a 0x16722d2c58d0dca 0x24c40d781f5038e) (w 0x1b3c2b68569033a 0x123a0fac6e70dba 0x252c498448f928e 0x7d463c856f09de))))) (q (q (q (q (w 0xc4c06385a5091e 0x1b7436786e113da 0xe0c371858d0dca 0xf241e685350dce) (w 0x1b9c2ca83ef0daa 0x100c189858e83eb 0x19aa0fac6e703ea 0x9cc5cb453593c2)) (q (w 0x2c6c1b587cd128a 0x32c2ca86e1018e 0xfbc36a86dd0d9e 0x1b940fa83b5074e) (w 0x7d407986e70b1a 0x19aa0fac3ef0daa 0x27c408c807700be 0x38202fc01f0c6e))) (q (q (w 0xab4067805f1682 0xff436e86cf079a 0xee434383b5071e 0x163437283b10da6) (w 0x18da02fc6cd078e 0x27b42c5804d06e6 0x29417f81190dc2 0x3642c8859518a2)) (q (w 0xee434383830dc6 0x1b941d886d30672 0x165446f404d8b1a 0x17c02686d486e7) (w 0x17e36683c707f6 0x46404983f50409 0x314437980d500ee 0x124469814a840b)))) (q (q (q (w 0x2340d288ed0db6 0x1c416881911636 0x1614077858b00f2 0x1dc08c811107ea) (w 0x1a9c3798c1101aa 0x81462881fd0a7a 0xee434385950dc2 0x163437283b10da6)) (q (w 0x17c29a86cd00be 0x16542c1804c80bf 0x1b3402f86d507e6 0xe2c2c487d2809b) (w 0x1dc31b8c110da6 0x46437088570cd6 0xfcc06c85950b22 0x13436683f90706))) (q (q (w 0xbdc634405f88f6 0x1a1c03cc58d0dca 0x1b3202fc6cd00be 0xdcc025407980f2) (w 0x35602f83830daa 0x52e03888ed0de5 0x242a1b9c3f51825 0xd4c059863713e2)) (q (w 0xf1c10282cf0712 0xe0c1fc83130806 0x145c1ab4205819e 0x9b401585870a0a) (w 0x1b4013808d0712 0x1fc1b989f10166 0x19ac102858b07ea 0x31442ca86e110ae)))))) (q (q (q (q (q (w 0x1e434380d50da6 0x1b3429e804d00be 0x1b9c1c183f903ea 0xac2cb86d68057) (w 0x1414545402b8dce 0x17e2728c58809b 0x108430488550469 0x6740c489810c56)) (q (w 0x2d1c2e44079869a 0x1b5440986ad058e 0x6742b986dd0d9e 0xac2a485690ada) (w 0x1edc532863281ab 0xf5411d82b083eb 0x1f943f78be50f46 0x792102c549155e))) (q (q (w 0x9b627e84fb177a 0x1fe409a8b231575 0x168c0fe86d7005e 0x131426386dd0d9e) (w 0xb242e442cf8056 0x1264253838f0846 0x1b3c16786e51126 0x15e426284c70dba)) (q (w 0x78c01742cf8056 0x15fc10e835383fa 0x1b340158551168e 0x100c1d28b2314ca) (w 0x15ec26384c509ce 0xac36e86cf0afe 0x78a1abc49d0936 0xfbe1ab837389f2)))) (q (q (q (w 0xfd6263894109d9 0x127436e83ef14a2 0xd5c27b88390aa2 0xe0c371802b08d2) (w 0x168c36b43578626 0xd5e372835707df 0x12f425f8ae90db5 0x28b43d3850d0a2a)) (q (w 0x47c33586870de6 0x11a6294802b0632 0x120c2d186d71012 0x139420c83570da6) (w 0x126437284970706 0x108416784e886af 0x2ce40f28227083a 0x2a414c88a10396))) (q (q (w 0x2944d5802f04e2 0x2ca4366854303fa 0x47c625899f0c3a 0x27b41a186dd0d9e) (w 0xe0c371831309ca 0x204c19c83cf078e 0x2aaa167c02b0ae6 0xf1c1e280450aea)) (q (w 0x794017447b88de 0x2284129841d0d4a 0xce405282710532 0x15241d885010da6) (w 0x11bc189840908f6 0xf2c1e880fb078e 0x27405e861d133a 0x1b342a180a90136))))) (q (q (q (q (w 0x267c07380631032 0x204c07086cf0dba 0x2cc5e4409b8ae6 0x1dc2c5863703b6) (w 0x25ec04b808d0646 0x4bc037809b0dc2 0x206404c86cd0a86 0x18c054887d017a)) (q (w 0x1a9c07380e100ae 0x204c2a283c707f2 0x1b74367899f0ae6 0x27ac2678bf48137) (w 0x3642a980a4825f 0x1aa0edc33907e2 0xbbc013c095004e 0x31aa035c087050a))) (q (q (w 0x46404a83eb0646 0x1ac146804900a2 0x1ae1388087058a 0x204c02583e31421) (w 0x1a1c03585730daa 0x1ae1c186e30056 0x9e0438c8d004d 0xc8c63580f10221)) (q (w 0x9c0248051012a 0x9c404382c500d6 0x464028802680d7 0xb841e382c5010e) (w 0x1b6c03586e104e2 0xcc31b40278056 0x10cc08481070146 0x149c2c584b500e2)))) (q (q (q (w 0xec434386e511ea 0xc4c4048403023e 0x1a1c1fe809a80d7 0xf443a188390692) (w 0x17436c841700d6 0x834129825504ba 0xb141898299053e 0xac36e804b0daa)) (q (w 0x20ca035c3830dc6 0xec44b7880f1306 0x28e1e883cb0a92 0x1b3c05185a10dc9) (w 0x446370802b0dba 0x96c14c83fb0699 0x1d0c4ff41118222 0x174182830b041b))) (q (q (w 0x96c4c986df0532 0x17e02f844c850b 0x1f9441984bd10bd 0x100c18185a10dca) (w 0xa1436c847100be 0xa2403586e10222 0x1b7402586d50506 0x1b8c138802b004e)) (q (w 0xe3443a405f8706 0x1b644c08471082e 0x1b8424b86dd0d9e 0x1f940db891c80d7) (w 0x18da088c3cb0ff2 0x1a1c067c0cf1822 0x1b340fe802f05ee 0xac36e86cf14ca))))))) (q (q (q (q (q (q (w 0x205c06786cc850b 0x7da067c687046a 0xbc0fe86cd1032 0x5ec0d980cf05ee) (w 0xa2414287ef1022 0xab4306862f058a 0x1b3c36e84370222 0x200c0ce806b1326)) (q (w 0x1b4c30d896f1066 0x9c138802b00be 0x10dc08880d50506 0x200c0ce80270c36) (w 0x100a035c02b1066 0x1ac1898477151a 0x1b74367896f1066 0x1ae02f802b04e2))) (q (q (w 0x47c067c6f30d0d 0x1b541448c591082 0xb1403586e51422 0xe0c3718271004e) (w 0x1b92035c05f0da6 0xb3c20340d598b2 0xc4c0678111823e 0x284436a828901aa)) (q (w 0x1b8c1388027058a 0x33e02f86d30706 0x1be20fbc2890de5 0x18c0fb86d51026) (w 0x1b743678313053e 0x17c36982c50ae6 0x9c01582711726 0x33c1dc8687074e)))) (q (q (q (w 0x282c53641f780d6 0x2a04356836b1022 0x1b7436786d51026 0x196c26642358ae6) (w 0xa1618283fb0bea 0xb3e60885cb0c6d 0x1a1c0fb82350512 0x2e4c06783b9074e)) (q (w 0xb1402f86d300d6 0x9c40158027086e 0x99c5e4899a804f 0x1ae036896304d6) (w 0x742067c0b3145d 0x18c02e829512fe 0x2d605a802e83a3 0x162a0fbc9d303fd))) (q (q (w 0xfc42c5423587d6 0xb861d38404858b 0x18da20ec9d30151 0x246c05980ad073a) (w 0x1414478444d80e2 0x11ee29688a488ef 0x116224ec5ab0dc1 0x112c46387c10452)) (q (w 0x1e8c15644598a92 0x17dc4dd84c707a6 0x177c22c813b13ce 0x3140608b410b76) (w 0x48a060c5490896 0xc5c01285d30d6a 0x1e8c276829d0bea 0x131c49f83d306c6))))) (q (q (q (q (w 0x18c2a482ed1376 0xd8c4b78ab2818b 0x5fc309823d0f6e 0x129e1148ab688b3) (w 0x18c07380c508b2 0xbb4237844b0182 0x7f401780c70a92 0x1b7436780c70d9a)) (q (w 0x3061c186e30056 0x25bc1b5897f15b1 0x7f62638472818b 0x72c04f88a701d5) (w 0x16d42e783d306be 0x129c2f985f70e0e 0x112c062829503fa 0xbb4514805d0a92))) (q (q (w 0x54c3a840c588de 0x119c58e435f8f42 0x66c471445984ee 0x133649a802e88e7) (w 0x139e0c4830d0541 0xba058c0b1005d 0x14c4017452b8a56 0x14be297802e8a63)) (q (w 0xba09fc13f005d 0x7741084145828a 0x29e0ee80a68423 0xba29ac90d005d) (w 0x1a9401741d383a6 0x2de05b802e8a7b 0xba2a9cb77005d 0x774620402f8292)))) (q (q (q (w 0x67e0ee819e8293 0x1ff2009c1dd0025 0x1d3a0eec0230042 0x20122b7c757008e) (w 0x10ac217852f0266 0x282c2628a608aeb 0x1e0a2bfcad50ace 0x205c5ca89b90186)) (q (w 0x25122c1c54906b6 0x164044808b0b7a 0x16607080e30246 0x2064012857f0699) (w 0x17cc2e885e700b2 0x1d9c2c1823b0b72 0x1c8c3b183f90b56 0x8bc11481c715be))) (q (q (w 0x1fc42d182fb0f7e 0x197202cc7490e16 0x1f5a02cc0590b2e 0x15f43db808b85d2) (w 0x1640bb457f8a92 0x2b5c34640598daa 0x1622c1c549161e 0x1fc4004059971a)) (q (w 0x85449f8b488b0b 0x2c5c56b84eb167e 0x15243d187e50fde 0x15bc59e87608b13) (w 0xe0419c855e8adf 0x163e29d898a8abf 0x167652c871506d5 0x1daa2d2c5a318f9)))))) (q (q (q (q (q (w 0x169e3ac877b1446 0x169438d82031421 0xa4659e82908b4b 0x2df22d4c7ed0e35) (w 0x16c62d483ef0b46 0x16de28c850b0ae1 0x38a2d8c23b0b61 0xc1c0ff45bd817a)) (q (w 0xa7414c83ab065e 0x1d720ffc34d0696 0x1661a183b100b2 0x186c20181fd01f9) (w 0x11bc40182291066 0x205a07ec5490626 0x1d9a2e7c1b3036e 0x13e42b546098b2a))) (q (q (w 0xff43e388848c1b 0x7ac38283d1133e 0x21143f486b28d4b 0x1b7e1e780c715ea) (w 0x130413e88ad06c9 0x152c5b04365879a 0x11c42ce826107aa 0x11640f686db0dc2)) (q (w 0xb3463486cd018e 0xac58b85490ada 0xd0c50886cf0dba 0xa4450841ed8db2) (w 0x150420b82f084c3 0x11ec2c5454197ea 0x4be4f58bf5025e 0x28541aa80a118e9)))) (q (q (q (w 0x14b435d817507ba 0x27b45fa812f0a7e 0xe0419c86a713d6 0xd4412989888143) (w 0xddc1bc82710a06 0x213c129853682eb 0xce4281850d06a2 0x82c0e3889e8a07)) (q (w 0x26bc51b80b7019e 0xc0c19087e30a06 0xce435387dd141a 0x1b0c36683e50702) (w 0x2dc05e8174816f 0x2841c0833907ca 0x24cc34340b78b56 0x14b436c87bd0462))) (q (q (w 0x1fcc1aa86e50a62 0x2841c08339016e 0x1a1a050c5ab0dc2 0x2f408e83770f96) (w 0x278c33587dd10fe 0x2841c083e1055e 0xc340e880e48143 0x175439b84ef0246)) (q (w 0x17ac0ca84a10466 0x131c1b781270f06 0x1d9422c82ed040a 0x1b3c36e849d018e) (w 0x1b3413083f90686 0x2de01580a10daa 0xf02067c5ab13d9 0xf4c1ea8a65033a))))) (q (q (q (q (w 0x9e4065896f1212 0x1b7436680cf016e 0x9841fc83430d9e 0x2de01580a10daa) (w 0x1b7424e80c501c5 0x3161308a9f0056 0x31a406280c10939 0x28436a826107f2)) (q (w 0x31c11e40b7816e 0x614198861706ce 0x30b415840c59022 0xac3f280c50182) (w 0x9cc36e86cf04c2 0xac424e40cb84ee 0x15b416680cb0a96 0xac05b8b170a92))) (q (q (w 0x1b3c1a183f904c2 0x28436a82730dba 0x8741a986cc8197 0xac05b8239019f) (w 0x7f414a80e281cb 0x15244dd836308de 0x28436a82610056 0x32e07280cb093a)) (q (w 0xda4568864703d9 0x304176892b0942 0xfe41a186cf0dba 0x15b46428b17059a) (w 0x9840158549016e 0x32c24e80a10daa 0x7b425385f68183 0x1b8449584a1098e)))) (q (q (q (w 0x152c1ea85ab0c5a 0xb3406087b70afa 0x152405b8b170ada 0x28436a82610056) (w 0x28636786dd07f2 0x1b3411e89e718d1 0x1dd43a38af5004a 0x27e42f380a90c1e)) (q (w 0x2c841d3862f0bea 0x1ab436786dd08de 0x152416387b70666 0x98405086d7079e) (w 0x2194114856c816f 0x2dc40883a7018a 0x1b3c36e827704f2 0xb1c3db86ad1502))) (q (q (w 0x1d4c1e783e30a92 0x2de05086d704c2 0x1502060c63303c5 0x19ec53686db08b6) (w 0x31a406082db060a 0xdac36684ff0662 0xb1c05b88451042 0x2a042a483cf097a)) (q (w 0x1b5c130835d0d9e 0x113205bc02b0142 0x26c3f240c18646 0x292062c3b5036e) (w 0x1a9423686cd004e 0x3143db828f078e 0x25941da82ad05d6 0x1b741d386cf0a92)))))))) (q (q (q (q (q (w 0xce458b856d0d96 0x1ffc34380b70daa 0xac05086d70a92 0x31404d87b68197) (w 0x31404d8404818b 0x259436786dd0b92 0x8bc05086d70a92 0x3161e582e08137)) (q (w 0x32c062843f0135 0x1b5c01587ff0d0e 0x67c083409b8142 0x27ac09789ef01e2) (w 0x842062c0b70daa 0x1b640628027014a 0x3f424b84a50dc2 0xb1c1da83c71066))) (q (q (w 0x2dc36a83390a8a 0xac3ff86870a92 0x31605086d70d9e 0x16e44ce89b10ff1) (w 0x186c32a86571302 0x462065c5670952 0x35c03b82db046a 0xe9c1fe82cf03ea)) (q (w 0x28436b86cf0dba 0x162a072c0b70daa 0x7d41c6821103b6 0x1b542a286cf0dba) (w 0x1b5c30d822f016e 0x173c2be411d8142 0x17243668a6502eb 0x4741e383cb014a)))) (q (q (q (w 0x1b7406080e50c36 0x2dc36a83390d9e 0x8bc090866b0a92 0x47605086d7004e) (w 0xe9c2b38ad70b91 0x1b8407e831303fa 0x1b5c36786dd023a 0x47611785490142)) (q (w 0x30406580e51065 0x4744f6846d08de 0x1ffc343822f018a 0x19ac36e86cf0056) (w 0x28436b809b0242 0x3961f582c4818b 0x1fc18e80270601 0x28436b858b025e))) (q (q (w 0x47605b86d501ca 0x47407880f70421 0x209c37080c101ca 0x1f943db84bd036e) (w 0x2c5c2b683a707fa 0x26c090866b018a 0x152405b86d50a8a 0x1b5c01587ff0d0e)) (q (w 0x26e25386cf0142 0x1b3453288ff0175 0x186c634899f033a 0x240c62688330ada) (w 0x1b741dc811f07c6 0x2ee01585490d9e 0x30606b80830231 0xb5c579863701ca))))) (q (q (q (q (w 0x42429e802f0062 0x1a1c05a81d3040e 0x1b5405086d70176 0xc604d8531016e) (w 0x94c4b68c110cd5 0x2cc135835917ea 0x28436b85290672 0x2dc36a80310dca)) (q (w 0x1fd4072891e8137 0x27f4017866b04ca 0x168462c825313da 0xce435385350a7a) (w 0x1b9405b86d50a52 0x884108402f8062 0x3940a584b50b6e 0x1b942a280770232))) (q (q (w 0x2dc36a80d70062 0x11a41688092816b 0xf1c072880900e2 0x1dc05a84830232) (w 0x172c31b80d7105e 0x28436b854509ca 0x1b9404d80b70daa 0x1b9462c802f0062)) (q (w 0xc4c088402f8062 0x1a1c01886e518b2 0xbe05086d7005e 0xbc018c3830dc5) (w 0x26e23182f8805f 0x1b5c04d84970ae1 0x1b8c45985470b46 0x28d437285270706)))) (q (q (q (w 0x32a050c49d0137 0x20cc1638215033a 0x15243db880f0762 0x28436b80d5016b) (w 0x1b4c36786dd0136 0x26e0158419005e 0x2862e48bbb0c81 0x28205bc5730055)) (q (w 0x23ec41340a1956e 0x160c0508b470ace 0x128c36584c7098a 0x1b746348b150fca) (w 0x28601786d30d9e 0x20cc27781951775 0x3162b381568177 0xab418b85d706f9))) (q (q (w 0x20cc58780bb077a 0x128c11d84c5018a 0x168c37287b70fca 0x124c1fc86cf0dba) (w 0x2c5205dc02f0da6 0x152458a40c58f6e 0x35616c8b168197 0x13142d186e50946)) (q (w 0x31411d80cb0af6 0x28436684930176 0x1b3c36e80b70dce 0xbc36986e111be) (w 0x28604d86db008e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,25994340335139282386731012),(8,119860593524869),(9,85771907293237),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,109412682104929),(21,1376382),(22,10537353349),(23,1745064),(24,1376376),(26,32039670517602760693694468),(34,609133602644171260937963741264),(35,2040039),(37,6980034645),(38,138003005079700),(39,130302598029444),(41,609138438975003871658447847592),(42,6509740049),(44,7895769480027804713045),(45,508963937195270151),(47,896308691803578453),(53,604179726793310663714016469125),(58,57179973910533),(60,11419342039569402678664148703043545189478358794268),(64,58829375463477),(66,113260906021007),(67,15436669071),(69,274854728797776962301364633666),(71,9076798001593970188423),(72,7674602217475293642768),(77,125905356513374),(80,1080989819751170142),(81,172884213855163229082985106357522704941122),(82,999917328870719671),(83,100067571884085),(84,218257487446025),(85,74962256073009891111960710),(87,80273342496881),(88,86321663090740),(90,2576175538527417598276564371021890),(91,2089128),(92,980486898419940576772554489885),(96,122060220784775),(100,89618654216292),(103,756639376041533494),(105,1080982120351064196),(106,172884213875445632943427382281201384898606),(109,572025879400980509),(110,4612235519711112503325),(114,122609976574120),(116,1144046254868324437),(121,436901396899094583),(122,118210050556051),(123,122060220588186),(124,137453652074683),(126,314474553374970572914179981365),(129,72543260843754245036605573),(133,698140965102256264),(141,18777536198221792527885992874081648684),(146,32040223829836485148057604),(147,1324114368627269638),(148,218259904036963),(149,1787965339640856580),(152,1135039063398785172),(156,2109620692289528204238051195559940),(157,1315106069726666756),(159,125905424130100),(162,125905155432500),(163,262472306053458114634186285122),(164,702644564997996597),(168,450567),(169,139102516093015),(170,14351972260597132320786),(175,59927410679853),(178,819750800968704134),(179,131404995559591),(180,1035927981531652230),(182,563012082606710829),(186,4686022467965317193775),(187,1384500),(191,1806001728584532012),(193,34088551882759),(196,68727664648261),(197,572019281995743291),(198,6174711885),(199,1031443076219117701),(200,102266259734690),(201,14362927247),(208,623995533130310267332200071364),(209,279807698249713506401535770640),(216,30239925592079),(218,3318039),(220,38387453335714109019439118),(222,628947897750361596845895565510),(233,118208037281844),(234,74357940935341591244529847),(235,468427692728123400),(238,46732801024005),(240,68725651185693),(244,123703179010133),(251,262474421489161484301217841161),(252,1237024),(253,1040432131183337622),(254,4686022496006152257583),(255,2535581006945708824338292795801666),(256,8855446074956545376392),(260,9298113844446847803421),(262,32040260844939416839438340),(264,136351657033781),(271,67625804152854),(272,118209782366374),(273,628949711360505988119847649435),(274,139100771729555),(277,20771662150581448055358514477337526316),(278,38085074311364760614322205),(287,20937876497287303204485386083500482613),(288,80273342496835),(289,1010193228048634083570570797104),(293,887298196832829572),(294,896305396087570564),(295,950348591616016516),(296,124804368744580),(299,623995533130310267332200112324),(300,4686036006805034360880),(305,11953940565911115702276),(308,1031444175261311109),(309,1031442526463230085),(310,55531981676597),(311,125358017388676),(319,495453140528324615),(320,12027736550504854511622),(322,172883715394664809134959159140970698211394),(325,9076811516241478590614),(326,126457663250566),(328,8322211925),(329,572019281996038231),(342,15053020595190753755202),(346,108312432640133),(347,21103786607842453527155179008228253740),(349,554003234286264358),(350,9371959419221404950654),(351,9372080965826292457557),(353,3911146639523953696797),(361,1080995317242536077),(366,468430991934496847),(371,38387453479846891496267846),(373,1842030525603495980),(374,69826572378191),(376,74357719601440902302318798),(378,113809185407112),(379,68725986730013),(381,138552828133500),(382,77078097879507244292989085),(383,140202162643094),(388,6778806357),(392,4169459613798752854093),(396,62128917299217),(399,794641),(405,572025875844210733),(411,13503584177088541343790),(414,468429892758446116),(419,31435871780660139377737737),(427,6198614975454464688181),(429,34088551882774),(431,558512881428783188),(432,9003024536098215444676),(434,4169432591650964299855),(438,3837386691972967055367),(441,8254881845),(443,999917878962077846),(445,982961267046061886760135213060),(449,2039976),(457,441403896880578610),(458,14757823148216879308818),(460,56080931938357),(461,1080981019094589574),(462,114358941220999),(463,9371954913422083276942),(481,2515298597341762042045660530229276),(482,2515281262251981731506388558430236),(492,1823994135116398598),(493,74961665957369359715844246),(499,123709555335313),(500,14228693133),(503,16979918944),(506,4685981958661032509487),(507,1126023616599310493),(522,213861857525859),(526,1787985682753929225),(532,21104029996758604189170456233704349749),(535,1062977070777794724),(538,30225580658762184805892100),(543,68725986926624),(549,563017031214342189),(553,1071984270166769830),(555,68725181653069),(556,572023680042459191),(558,572019281996062790),(569,38387859393793699971702821),(571,1130533264211607716),(573,72846304058987637320040653),(575,4685941425712012869679),(578,171520924371703915136817448353763143565330),(583,34155991687203214269472790),(584,2555860939762476901350322098241602),(585,69825297080375),(586,468430992672546863),(590,15100870768),(593,68727060734029),(595,8389091381),(596,13429734148748914294828),(597,307042983687519092713074475052),(598,37480722248663321169739820),(604,131957302001805),(605,563017031214661709),(609,14647012062340917231639),(614,14227767348),(615,1085494519158989007),(616,9335097462319832735908),(617,127558852305022),(618,53332018872397),(619,74357830281905344559308966),(623,131957436235919),(624,1144046262788145326),(625,72846488539945770031890606),(627,4612235519711314026504),(643,131401304367238),(647,123314344747336099095494722),(648,1139542655241158743),(649,16577421469),(653,70126220757662195010773079),(656,8523409190731657134287),(657,30225580708310576799989764),(658,572024230469099567),(661,16980549684),(663,16443547700),(665,116559507660869),(678,68725651234869),(681,1040457421158686772),(685,4686022491057880162372),(687,8449622215536330580174),(689,37782953708079925550268453),(690,3691249671),(695,9335088446873300566118),(698,584377824689863845279808503837),(703,2576175536713659888931101622157374),(705,172884213875450591051404348008831652372526),(706,932331444260372613),(708,314474553079809162984198832194),(709,119860593524904),(711,9408839394920943370390),(712,140202162233491),(717,563012082607071317),(718,70126220505419381507285014),(722,4575337518617277923382),(723,9297717512285738139702),(724,16912449590),(727,1751936540138848260),(728,572025328839942191),(729,1769950938648330244),(730,1787965337157812228),(732,1751958533056086060),(733,1823994134176776196),(734,1237000),(735,1842008532686258180),(736,486445941139349572),(737,3186967),(738,3252503),(739,307042076661112988414421516332),(740,262470492037476332793191841836),(741,14295474323),(743,61026586763311),(746,3318049),(747,3350817),(749,3219749),(750,3252517),(752,3350821),(753,3186983),(756,307041168527744598310457147414),(758,3350823),(759,1769972931565568044),(760,77078097870500594793889958),(761,1783483730447679532),(762,14499618272979467206722),(763,1819512527466643500),(764,57181383073797),(768,3285297),(770,3350833),(772,140202094755926),(773,563009883046584356),(774,68726724984883),(776,1315106070867517444),(778,17614360195764928077464281604348329988),(779,3350847),(780,6174711813),(781,69825498677327),(782,3252549),(783,3318085),(784,17047003262),(785,3187015),(787,3252551),(789,14794766178158820032578),(790,14942340130748496445506),(791,14610298737421724516418),(792,14647120165776485146642),(794,222855202075917003446466691076),(795,92368775725188),(796,224307217989731),(797,216060880781411),(798,53332018831392),(799,224854557515808),(804,80273342496875),(805,1026900988382969956),(806,954843394345042004),(807,1134987379439861884),(808,1143994578694602878),(809,131951194325124),(814,9371959417022582866041),(815,963850593599782998),(817,819735405523927094),(818,1035908187637710950),(819,1008886589873487968),(820,657604719426961424),(822,1062977070776754213),(824,9003042556542897651821),(829,572024229798355023),(834,279806488954918483400961171522),(836,1044961014946766885),(838,170161456479584663999728471862468642512942),(845,4169432579004164341805),(852,7423673912400549873440004898406470),(853,1031442526463623316),(856,262472306053440099686055247938),(857,4685932413567103328260),(858,68723033800733),(859,38085074302354262623354902),(860,97926828761958441661038596),(861,9076811514592278274198),(863,8449613206687674122437),(864,468429893093924934),(865,123709488275639),(868,3557171245),(869,69827377405997),(872,1117012568181407864),(879,572010484828921860),(884,954848891298914397),(885,1139537163924217958),(886,70126220951341721758015622),(887,1139533865389334624),(888,2576175538225075449395465035399212),(889,959353042024579185),(890,122059146510471),(891,571993588077150684661041627190),(893,508963938873499696),(894,6510272597),(895,10847365614963733708806),(896,53332421566486),(897,8043753310768690528389),(898,1491011),(912,9408879927867479441540),(914,1144039658134085701),(916,1144039658134380649),(917,1135032458007085123),(918,1026920778719633462),(920,1026937271394050132),(921,123616465476733269268643844),(925,1135043461647171711),(927,1116972980930379896),(929,32039670540121858879045636),(931,508963939007627272),(934,53332018757661),(937,69827377619015),(946,33539064520726),(959,126459139006569),(961,32040297616812779986280454),(967,1765480327390117934),(973,55531041947701),(975,161085299392611),(977,4612235519711716900941),(986,1144046255204147305),(987,69827377741886),(988,68727060865109),(989,30240126607365),(991,4026982453),(994,131948576833633),(995,30240126795781),(999,172884213875458018691234231915361341915180),(1000,486445941139456085),(1002,495453140528439366),(1003,262472306053458114634320543810),(1004,311992929939422362203222278210),(1005,168797668231353641805062934865283362586652),(1007,139104864944248),(1008,8456732792),(1009,131956026753228),(1010,69827377872990),(1011,8523395679932774629508),(1013,572019281996005438),(1015,69827377872958),(1016,3691421732),(1019,8560329651540653170743),(1020,69825498669118),(1021,46733808074805),(1022,46733808017444),(1023,572025878662783005),(1025,69827377725500),(1027,50583239622709),(1028,62128917299232),(1029,563003285440167968),(1030,558512880086581315),(1031,563017030140862524),(1034,76473634987712128990503090),(1035,34088551882790),(1036,1787965339640979460),(1037,122060488810638),(1038,32989040255012),(1039,2576170584953502769928000296812610),(1040,572010484829143110),(1041,2832537685717955817557006479553526740265910440),(1042,1098997070629675155),(1043,2576175538829833561149505236582446),(1044,9297915703657107390549),(1045,468430989786751023),(1046,486445941139406933),(1049,69827377856604),(1050,62128917299292),(1051,73753182891143744275644557),(1053,117661570228358),(1054,8265145765950108827744),(1056,62128917282848),(1057,1148555905367113890),(1059,30240126844950),(1061,6778749013),(1062,114905475416096),(1064,68726255525973),(1066,50583239565348),(1067,62128917282833),(1068,563017031214735452),(1069,8191138089631076294806),(1072,1026920776303419446),(1075,68725986992196),(1079,14647012066189342318596),(1080,66528037576771),(1081,68726725247061),(1083,1122336),(1085,59380540940373),(1088,8560320698775009263749),(1089,69825297104947),(1092,436900846605959197),(1094,47834259308599),(1095,68725987008597),(1096,14905446626656480772125),(1097,572025879736918108),(1099,436900845532217353),(1100,572025878663061566),(1101,6715317457704702353462),(1102,876598),(1107,68723033915421),(1108,68723168157725),(1109,1013428677844263111),(1111,4058752127208035762198),(1112,508963937195270152),(1113,572024230469492830),(1114,68725181661213),(1115,57180980633668),(1117,9003042556540749717573),(1118,314470321470415540720478142508),(1119,572019281996030039),(1120,468430992404308006),(1121,8781695141208258961583),(1124,100064014860342),(1125,56631157776406),(1126,8855473099851636269140),(1127,56630687973398),(1128,1067410293070250052),(1130,508963937061052424),(1132,125355265302633),(1133,495453140528324646),(1134,172883715272965398241291953656438368288772),(1135,136355549347945),(1136,495453140528439334),(1138,1130522268155822230),(1139,15053034108739421585474),(1140,62129588469808),(1145,1135032458745126981),(1146,139102919516317),(1147,3984965149812410785837),(1150,1040450275608510599),(1151,4161200147),(1152,53332421550148),(1154,50583239434245),(1155,4501460462632102674469),(1156,47833453936695),(1159,1117015317564457080),(1160,1080933736537448515),(1161,117661972627560),(1162,34155991781788153232621605),(1164,69822679752751),(1169,508960089911697440),(1170,62129588469840),(1171,4685981960860727042128),(1172,3910970979345934680080),(1173,572025879736918076),(1174,32038784983802034472189980),(1176,4649056922774018572332),(1179,8389484636),(1180,75566940564456010818404530),(1182,1117010915222388856),(1183,69827176046639),(1185,109408386940936),(1186,10847144912743133528070),(1188,549493036112388155),(1190,468430992672219143),(1191,468430992672809039),(1192,1135029716073300092),(1193,486445941273698372),(1194,468430990793383983),(1195,100063880544310),(1196,468429892825489444),(1198,8523702366),(1199,8456732784),(1200,3837377684776262672452),(1201,1098996520874180756),(1203,227806962269875444903082770436),(1205,108312969494662),(1206,57181114761233),(1207,572025879132741702),(1208,55528894382085),(1209,38387896273771601955930159),(1210,314470623664994976676175855620),(1211,58830852235332),(1212,69826370846779),(1214,1085494518219399313),(1215,5839044627),(1216,2271899778577775274351287710793772),(1218,572019281995948054),(1222,68725584339012),(1223,9335151509360161947810),(1224,74961370777932934717407352),(1225,57181383213061),(1226,999917878961684551),(1227,53332488609824),(1228,108308875231240),(1230,122408425186410819356295234),(1231,119688342092277903713206338),(1232,1004420928631717972),(1233,4612194982366664065072),(1234,1080987069898653895),(1236,53332622442513),(1237,609133602644441471966393925640),(1238,9297978721614351212598),(1239,9076811516241478590662),(1241,1112515566226948150),(1242,68726725247067),(1243,477432143741042694),(1244,572025879736934462),(1245,69827377741871),(1246,114360954527884),(1247,79723989368967),(1248,122058341326990),(1249,468427692862636064),(1250,752698978908615518205776330785),(1251,563007134804754509),(1252,1135033558257049705),(1253,98531291680774055686422596),(1254,5839167510),(1255,468430992672677956),(1256,468430992605569092),(1257,6912925715),(1258,1035913684323213340),(1259,17614360195764928077450771906454241284),(1260,2150170653798176453410861072367660),(1262,1135039055815188585),(1263,10847149425139122552871),(1264,6510329873),(1268,62129319985231),(1273,33539064520742),(1274,58830852235349),(1277,10810269458237556883522),(1278,62129386848273),(1280,62129386864657),(1282,6376087637),(1283,5839020087),(1284,696387),(1285,69827377635407),(1286,123709488275664),(1287,69827377520690),(1289,468430990793498671),(1290,1098997070630109317),(1292,83016819294246),(1293,6509797398),(1295,549493036112338997),(1296,67074706038837),(1298,9076798003793396162710),(1299,441397847553171511),(1300,5839020054),(1301,544994935452770372),(1304,262161),(1305,1736771),(1306,572025879736934494),(1307,9076798002144061571207),(1308,309519165997544756919495245870),(1309,1044928033423917065),(1310,9076838537839242788999),(1311,9335137996365948010660),(1312,32947139749152568278827012),(1313,1130525566757953671),(1314,972894631258914949),(1315,495453140528414807),(1317,936861432972189832),(1318,1085480220675416200),(1319,8560320689428623818916),(1320,37480611392548597035008028),(1321,53332622827552),(1322,66527634972742),(1323,67),(1325,923324245609709713),(1326,9408884439714182652111),(1327,71939646596776409689276550),(1328,544997684701659216),(1329,9408924972108949561510),(1330,2576128490155799620174094440783916),(1331,88859885128367218314625047),(1332,67793163363561775000773786327532978220),(1333,4612235519711314026566),(1335,131956831363177),(1337,563000534513369133),(1339,9003056068993060839629),(1341,73753035317191154599231637),(1342,495453140528062471),(1343,9261373532570816012438),(1344,572025879535558743),(1345,549493036716564530),(1351,73753182904656193365115084),(1353,6644531285),(1355,1103503968993730758),(1356,62129185644621),(1358,131956697145449),(1359,180229),(1360,563003286044188752),(1361,309519165997522238921358417926),(1362,53332421533776),(1363,508963937866604583),(1365,20605326119329653072614739004164243522),(1366,1040455223477985427),(1370,544991085618315332),(1371,4027015221),(1375,17046528094),(1377,4685981960860726591535),(1378,32038674285319895036256262),(1379,508967238012510256),(1382,572013781216305199),(1383,130303739011220),(1384,2150173130585465956269840052797468),(1385,549710667369995814319500083332),(1387,4686022496006420889679),(1390,119687567288493311217205314),(1391,68725181423645),(1392,32039855016569794759639046),(1393,47832917008437),(1396,9076870068535266394247),(1397,9076901588234025877654),(1399,68723436609589),(1400,508963388580823108),(1401,1031444175731146949),(1403,3691249683),(1405,1026906485068472348),(1410,4685981958661636546582),(1413,572013783833829438),(1414,1062977070777933987),(1415,68726725238869),(1416,311994441502579288907440308268),(1419,69827377856572),(1421,508963389252026455),(1429,508966138500735047),(1432,14228578388),(1433,11073413173),(1434,69825901322327),(1435,277331515939669825596911108140),(1436,387345855864545312),(1437,508967238012370989),(1439,68726725271643),(1441,7305658333200229924999),(1442,68726724976693),(1443,69825297096763),(1448,119688268305299409180672066),(1449,140202765942880),(1450,783715406141620369),(1452,123709756735696),(1453,74357719601440902302277839),(1454,9335097462319832662180),(1456,17614218290707897049534109230584750124),(1457,1148540514217672758),(1463,9003096601389706879145),(1464,9371648620262064889941),(1466,468430992873914404),(1468,96216999362696),(1472,1080949680596918300),(1473,17046683702),(1476,16443203741),(1477,3910993502292410744876),(1479,17614339990118186069326309215617474566),(1481,57180846399558),(1482,572024230469156911),(1485,136349106503689),(1486,9150598490336890331256),(1487,1117016417612955768),(1488,9335137994716478775460),(1491,14227767350),(1494,2292169807571370293487072987627524),(1495,5111771407403501709985383521550468),(1499,77078245480486929828659350),(1500,91812912316438),(1501,2535563671855448907461402672087084),(1503,4649056922774018555943),(1505,2555846079644826301157929310846998),(1506,1315106070464995332),(1512,837764099563724943),(1513,15033172022),(1514,37480611392548597034950684),(1515,37480611401557445557133340),(1516,468427692258238472),(1517,10537296012),(1521,1117024664285020265),(1522,69826370822199),(1523,628947897750361596845895303334),(1524,14362001462),(1525,382843355815747613),(1527,4169459613796068098093),(1530,125355600846953),(1531,116562259910788),(1532,1035951067718557792),(1534,1035927977974374454),(1535,1035953269560516713),(1538,1080963974248079414),(1541,3557064723),(1543,10469425180),(1544,117108525637765),(1546,7822126633767939391572),(1548,113809520992392),(1550,508963937866588197),(1552,16643981366),(1554,237585),(1555,125358352932996),(1556,2292174757820628414903070497103876),(1559,69825095983126),(1561,1076480171736342663),(1562,1139543212379906212),(1563,16107044918),(1565,57181114777617),(1566,1130537661385842884),(1569,122059146576007),(1570,122106193731488467680346156),(1571,139103723774005),(1573,508960089374457885),(1574,53331481591837),(1576,140202431127709),(1577,572019281996005463),(1578,1144040757646008425),(1579,110621398472192531379150926),(1580,16979918960),(1581,418865005472260125),(1585,116557896908809),(1587,486445941273698389),(1588,1499188),(1589,1035947775090065607),(1591,311992929939435873002104389698),(1593,3911124121526622322720),(1595,136898996650116),(1597,18777536198221792417160497933645725740),(1604,6174711827),(1606,126457864577158),(1609,1335350),(1611,1335416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c4083810d11c9 0x149c07284b500e2 0x2ae03680aa8177 0xddc3f380d901ae) (w 0x1a1c1d886e50176 0x9c08f84030cd6 0xe2c40483130632 0x237c48980a10dae)) (q (w 0x1b6c02386a70dc2 0x9e01786d30136 0x2d4015409b8b42 0x1b4c20c86cf0dba) (w 0x16ac36b40a1805e 0x26c37284e50142 0xc4c5504027804e 0x13fc50c81188137))) (q (q (w 0x1b344f985c909aa 0x1b740d388c30376 0x1524407819d0d9e 0x1b4c01583b11066) (w 0x1e2050c14d005e 0x31a456f80fd0452 0xec441986cf0dba 0x1b8c0158549101e)) (q (w 0x1e601786d3008e 0x105c22880a100a5 0x634532405380f2 0x1b3402984bd0fde) (w 0x20cc407819d00f2 0xac2a483cb07a2 0x1b3c36e86e50762 0x1b4c29f8027078e)))) (q (q (q (w 0xb045474053805e 0xc4c5308aab092e 0xf2c1e886e111be 0x1064367802b0b42) (w 0x158401786e3004e 0xc4c53040798a4e 0x2d61c587e68143 0x11c20b84bd00f1)) (q (w 0xdc05a407980a6 0xf1c353842b085a 0x14c01384170a4e 0x2d6017804707f2) (w 0x15e446181f10d99 0x3e405081c50322 0x162c37088150aaa 0x125c25b84b5095e))) (q (q (w 0xa0c0a6802b016a 0x149c03c844f08a2 0x105c01386a700a6 0x14e02386e30a7e) (w 0x25bc2c48b0f0115 0x1b3c36e85a30dca 0x125c36b835d004e 0xbc36986e111be)) (q (w 0x160a03cc02b008e 0x22e4b78589098e 0x1e205ac30709d1 0x105c227827100a6) (w 0x7540c840798a7e 0x2ee29f84171186 0x45a062c51907ed 0x6ec062851f0742))))) (q (q (q (q (w 0xef434380bb02ca 0x1b9c2c58833067e 0x164c25984b10dca 0x1a9c24b8079095e) (w 0xbc3698027078e 0xa0c57480530dae 0x14fc20b8451089e 0xc5c02b809080f3)) (q (w 0x1b8446f8299053a 0x11c0b284f30376 0x113c138845115d2 0x2443fe8c688123) (w 0xfa4099803717ee 0x1e4215842d04a6 0x14fc20b802f0da6 0x1e63058854806f))) (q (q (w 0x22c03c868903fd 0x237c25180b70dce 0x11c36786dd0dc2 0x16ac048c02f0da6) (w 0x113c13880530dae 0x149c372853f082e 0xf5a01bc0370a5e 0x16ac196809105c6)) (q (w 0x17bc0948643143e 0x2f94195823b0be6 0x9c20c86dd0d9a 0x14c36b843706ba) (w 0x12f43f785490a5e 0x1b4c29386e5006e 0x59c11040bb805e 0x9c1e380bb014a)))) (q (q (q (w 0xac2858509006e 0x24425181468177 0x281436786dd0dc2 0x16ac01786d3004e) (w 0x24602986d706ba 0x10b412981330ff9 0x1a1427440c58856 0x1b7450280c5092e)) (q (w 0x237c01786d30d9e 0x244372859f0dc2 0x11c20b835d004e 0xdc25e80530dae) (w 0x14c1f740918176 0x133c14188228197 0x3444b540e58a7e 0x125c08c842b085a))) (q (q (w 0x13842c48289037e 0x1b7437088df1046 0x12f429f84170d9e 0x15cc07280470dca) (w 0x9c1e385ab005e 0x2ec01b80530dae 0xac065809118d2 0x147402f80a4806f)) (q (w 0x14e01786d30442 0x1b5c029844907b5 0x116c02383c7005e 0x10cc24b8ad680a7) (w 0xd2c50282530fae 0x216c28483290286 0x58c0b0837f049e 0x1b3c35386dd0892)))))) (q (q (q (q (q (w 0x14fc20b835d078e 0x11c4370802f0da6 0x19c202fc3f908b6 0xa0c045863704d2) (w 0x29409982710512 0x714285851d03ca 0x3b4078805f0442 0xf1c36786dd01ee)) (q (w 0x11c437084a3082e 0x2b7c343854908b6 0x1b4c63485a30dca 0x9c06c8053005e) (w 0x19aa029c02b006e 0xb0c02a86870156 0x1b3c36e85a30dae 0xbc369803708e2))) (q (q (w 0x17e02986cd008e 0x2c40848131106d 0xd32045c1450a5e 0x1a1c41483bd1176) (w 0x1b4c29781450116 0x1e0a045c6e5005e 0xcac11d823902a2 0x1524045835b108e)) (q (w 0x35c31b805f0dca 0x105c21b86dd01a2 0x1b34015803708e2 0x15fa02fc0bd00a6) (w 0x128458788330762 0xd7436786dd125a 0x1b4c2a48b950946 0x35407d81cd005e)))) (q (q (q (w 0xba402986cd039a 0x15245ca80270fde 0x11c4370802b0946 0x1b3c01786d3006e) (w 0x22d434340918dba 0xbc36984ff0122 0x18ec54185f48123 0x7cc02081270bca)) (q (w 0x71c04840ab83e2 0x1fbc5ca82e90156 0x1b3c36e84a30a92 0x1b8421b80270832) (w 0xbc369803708e2 0x24602986cd0056 0x9c0178a050da5 0xd2c0a88ae08157))) (q (q (w 0x73c2be82e90156 0x9c36e84f909fe 0x1b34015802f0da6 0x2e3c4db40b180a6) (w 0xfbc18983d1154e 0x10dc01386cf0dba 0x24437284710dc2 0x2c40f881f30082)) (q (w 0x116c02986cd0056 0x24601786d3006e 0x9c412c805b0385 0xca4196837f1472) (w 0x22c127405b8942 0x14040e282230682 0x105c353803900b6 0x4542b9802f0da6))))) (q (q (q (q (w 0x844297805f078e 0x17bc2fe853f0aee 0x162425085f30252 0x15e422d86cf008e) (w 0x11c437086e5004e 0x8e411d86dd006e 0xac02986cd0122 0x299201cc4370832)) (q (w 0x140202dc8b7131a 0x9742da832f039e 0x17cc094803900b6 0x1b9425185890942) (w 0x10dc20c86cf0dba 0xdc22d84710dc2 0x15dc2bc802f0da6 0x24411c823b004e))) (q (q (w 0x168c01580530d9a 0x16e31289ca8073 0x65c55585ef04aa 0xf440508ac71472) (w 0xe436b83130796 0x2442bc823b0472 0x1b8401580530d9a 0x1b8c01b845b08e2)) (q (w 0x1b3c36e8047086e 0x9c20c802f0da6 0xebc0c6403786ba 0x1b8c0508a391556) (w 0xc4c1e583d10706 0x119401786d30d9e 0x17ba01cc6db097e 0x190c27684e9032e)))) (q (q (q (w 0x1b743eb83d7061a 0x12fc232835d0d9e 0x10640138039140a 0xbc36980370db6) (w 0x7bc075809e8073 0x2b142da85cd0aea 0x125c0bf85f3095a 0x13a40cb803d0afa)) (q (w 0x13f427a84fb0822 0x111414f825304ba 0x22dc4a783070df6 0xe415182a705c6) (w 0x1b4c36786dd0902 0x13940138419005e 0xdc36d84bf08ca 0x62c36d40398706))) (q (q (w 0x8e410a80ce80a7 0x2a9c15d405380a6 0x1194189805f83fa 0x17a045c6db097e) (w 0x2ac3eb405f897e 0x1b7402f82df061a 0x1b6c232835d0d9e 0xdc02980390116)) (q (w 0x14e62c8039804e 0x26da045c0390939 0xf441d880a304f6 0x22c36b409188ce) (w 0x1b8c02986e50122 0x1b3c36e80390706 0x9c20c802f0da6 0xaea01bc0370db6))))))) (q (q (q (q (q (q (w 0xaa01cc93f0352 0xf3c0154037806e 0x1b5401381e90dae 0xc401786d3006e) (w 0xc60438118804f 0x4ec196825513f5 0x21541a4834d004a 0x14e2fa805a806f)) (q (w 0x170202dc3130785 0x11ac01786d30a66 0x2902045c0270db2 0x1b74010835707a2) (w 0x9c36c802f0da6 0x28e2ad862e8123 0x1d1c01f80910ff9 0x11ac29983130532))) (q (q (w 0xbc36980270db2 0x14cc18484268123 0xbc36980270db2 0x106c01081388157) (w 0x1b5c3a380910156 0x22c24c86e50b46 0xbc36985330d9e 0xac01386d908d6)) (q (w 0x14cc43386e48057 0xbc36980270db2 0x13d446885708117 0x67447b40918a8e) (w 0x156c25584228157 0xebc1a584f709f6 0x24042b080ab1096 0x13d414289ca8157)))) (q (q (q (w 0x17d463384230c4a 0x1b4a058c3af0956 0x156a05dc02f0ff6 0x15841a680b10122) (w 0x14a048c52b1202 0xebc058c55b050a 0x319c211882d09ea 0x66c04840cb9202)) (q (w 0x256427a80b08123 0x2442138b75067a 0x240405580bb0196 0xd7436786dd17ea) (w 0xac01386d90a66 0x1b9c045802f0da6 0x16643704091816e 0x244371808b0056))) (q (q (w 0x2462b3834c8117 0x22c36b802b0939 0x1b8c5fa89128057 0xbc013802b0706) (w 0xae4658768804f 0x19fa017c20f004d 0x2584106408b93fa 0x9b409b884b12ee)) (q (w 0x5dc01340ab84b6 0x2de1798b5a8163 0x96c3f889cf0155 0x2ae0e3841306da) (w 0x5d205dc4b9020d 0x2cc03540cb8476 0xae4159832680d7 0x13241ea82e6819f))))) (q (q (q (q (w 0x4f401340d59416 0x9a072c1a501b3 0x3ae20b852d16de 0x9a07bc47d004d) (w 0xec4439410d82b6 0x2fc06185ae8223 0x38c01e8944822f 0x17642f18117108e)) (q (w 0xcac622411d978a 0x26b4384412f8476 0x1ba410486a08263 0x4f644d87088273) (w 0x1c3438481e90e15 0x51e0e3811c8287 0x313403188190171 0x9a05cc0e701c2))) (q (q (w 0x574013414b88f2 0x56e09f802682af 0x1d6c3aa88cd158d 0x5660ac802682bb) (w 0x1dea0b0c203004d 0x8544bc41639152 0x59e1f8883c82cb 0x2e520bac06d0211)) (q (w 0x126449341858b62 0x249a0c5c4650626 0x11bc3c9418d893e 0x624515419788ca) (w 0x934052419b894a 0xdd42238586814b 0xf1c38e8477085e 0x100c07e832904a6)))) (q (q (q (w 0x125c0998349069a 0x1c3c058887310aa 0xc4c382853f0b36 0x1c24237804b0e16) (w 0x38a07ec5610262 0x18bc4db80a9129a 0x28144f4832f04aa 0x11bc5498349069a)) (q (w 0x1c4c3828403033f 0x16f41bc41a98626 0xd244db832900ba 0x100c38e83c70c36) (w 0x1c2c29f87130b1a 0x3f438d87090096 0x11bc18981a90e22 0x72452840fd8e12))) (q (q (w 0x4cc0f381e5033a 0x15c42a3847703fa 0x1c4c12988610a4e 0x18c46e419d892e) (w 0xd2c3a384f700ba 0x86c4a441a988de 0x18bc2e48129156e 0x131425f84c70d92)) (q (w 0xd140ce80a109de 0x163438e81a904b6 0xec418987130e0a 0x11bc1d983a5075e) (w 0x21842a98026833b 0x1c4431389cb04a6 0x28426284bf0c5e 0x12c18987130e0a)))))) (q (q (q (q (q (w 0x6de1d283af08de 0x4fc0a286f70901 0x94c43084770856 0x14ac2b885170a2a) (w 0x4fc24b81b6827f 0x11bc025870b09ca 0x23240e981a90e32 0xec41d78131033a)) (q (w 0x1c4c1c580fd027a 0x11bc025870b07f2 0x194a07ec7090e32 0x5cc013413d8b56) (w 0x51607b8652827f 0x1b1c0cec5a10ca5 0x28ec14e41a98496 0x94422a8271004e))) (q (q (w 0x92c096896b04a6 0x197c329853f0296 0x292a0dbc24b11b2 0x5dc17b801d02e2) (w 0x9bc613813d0cce 0x199c129896d0cd2 0xabc2718027027a 0x61c329826f184e)) (q (w 0x94c4a984970496 0x23640db864b0cca 0x1b1200ec24b0352 0x76125801d18ee) (w 0x1bb432887f70cc5 0x9dc35e8a6308f2 0x94404b8057053a 0x194c013824b025a)))) (q (q (q (w 0x25b433482d7184e 0x20ec09e866704a6 0x741ae826f055e 0x61e230866482ef) (w 0x6de22d864b09a6 0x5dc3258047030d 0x1fdc28d86ae808f 0x11c39f8bff004e)) (q (w 0x740bb845b036e 0x7609e86670496 0x32c14d87530b91 0x8bc0b9866300ae) (w 0xa140588203168a 0x20cc1da83a7162e 0x19240578467004e 0x199c09682530482))) (q (q (w 0x28fc3278549027a 0x125c329825112d6 0x116c00e824b161a 0x1932023c24b192e) (w 0x199c129804710ce 0x116c51f864f027a 0x194c128896b003a 0x106423380c8808f)) (q (w 0x325c1258047003a 0x2e8401340478496 0x219c0d440af8d8e 0x4f433382530c9a) (w 0x5de2ca86528193 0x20cc24b80f71619 0x32432981770ca2 0xa82064c01d0496))))) (q (q (q (q (w 0x5cc02b80e70802 0x194c064802708fa 0x74125812d12d6 0x4f43338253008e) (w 0x25ac1288653015e 0x21ea00ec01d0496 0x67432740479482 0x326148880c815f)) (q (w 0x892096c29106bd 0x157407c417383b2 0x61e375856e81f3 0x1c0a0b3c3e502cd) (w 0xabc23d419d8166 0x6de2448b108353 0x26020ddc487166d 0x6b401c41cd890e))) (q (q (w 0x73e26388268073 0xbf20e8c45f0d51 0x9f406a41d387da 0x75612382b681ab) (w 0x9a0ecc475004d 0x19c013406980d2 0x5c60b8802680cf 0x9a0a0c141004d)) (q (w 0x5bc013416b82d6 0x5be2448484804f 0x76e297815b0861 0x20cc0f4c5950ca1) (w 0x7d6099885483db 0x7d4217849703d9 0x740ed86530762 0x198a0f6c0af04a2)))) (q (q (q (w 0x7fe3f881f582c2 0x76c29684310266 0x9440f6864d003a 0x16ac3334145828a) (w 0x516329814503b7 0x8f20f6c4cb12e5 0x1404307833513ae 0x200c11481df0bde)) (q (w 0x267431687b7074e 0x10c20efc54903da 0x192a101c0f70a5a 0x2443cd420588da) (w 0x1fea103c25b10f6 0x1f4403c84210122 0x192c057820504da 0xbc39f4079828a))) (q (q (w 0x7d2104c0790123 0x1924120862f1032 0x101c1e881e88417 0x292107c653060a) (w 0x29605f86631926 0x294054899f03d1 0x194c3248241078e 0x10141d3820a814b)) (q (w 0x29605780e1014a 0x8243268339041e 0x10920f4c0e7026e 0x7940f384fd0ace) (w 0x11b421f81e90812 0x7a60578c770e7e 0xc1407385f90149 0xce4236843f03d2)))))))) (q (q (q (q (q (q (q (w 0x1cfc05782090c9a 0x51432540a598ee 0x77a052c0a5028b 0x1e0c0cd84130cf6) (w 0xf411485f70a92 0x211c3df81af177e 0x37c0b0866306b6 0x4d409b86490482)) (q (w 0x1cfc10280af03fe 0x514052841918ee 0x194409787ee807b 0x8a42f985950b9e) (w 0x2fc3df88190b76 0x194c32482410186 0x38c0ff8135026e 0x7d40578145007a))) (q (q (w 0x7d201ec65303b6 0x80c32581370dbe 0x1944128801d0ca6 0x199c01e865f02ee) (w 0x760ff8133027a 0x24400e80790c99 0x1ccc330401d8162 0x9dc24881d10662)) (q (w 0x840f2407993a6 0x36409f40a581c6 0x10bc1f481a48187 0x11e13a8046825f) (w 0x3842f480ff1911 0x4de0a881170b5e 0x102420383d10a1d 0xfec0fe85c8827b)))) (q (q (q (w 0x5162a483b507a2 0x5de2588265085d 0x30120cdc33906c1 0x1fc438c41d182c2) (w 0x10c40ad813302c2 0x19fc5cd88b082b7 0x77e0638c2083b7 0x165c3d88793130a)) (q (w 0x66c3b485ab0f52 0x7a61c282650a5a 0x56a05ac4c10169 0xe14132852d03b2) (w 0x211a0adc1e9082e 0x13ec063888d0876 0x7d61f2811483d3 0xd746238153030d))) (q (q (w 0x7fe1d38428830f 0x38a102c4a70bdd 0x220201fc03f0086 0x10e0ec84170282) (w 0x1fc20a4ca150291 0x17bc3c74209804a 0x12640b68b450417 0x8465358b60841f)) (q (w 0x1bc10dc067137d 0x1f9424a89d8843b 0x104c45e857d0faa 0x97421a42218a92) (w 0x52c0ac84d68447 0x5c00d801c844b 0xb7403c40118022 0xd1c4e38993053e))))) (q (q (q (q (w 0x5e209846704ee 0x6e3ca88a90d2d 0x137c04a82d30119 0x8ce06c842c80f3) (w 0x1c5a11ac527096e 0x3f62a2870d01fa 0x906384804b0e15 0xa82123c1950d35)) (q (w 0xd2c010832d00b6 0x1c1410487f1069a 0x4dc2ec402183d6 0x14ec5db405b978a) (w 0xe441c9413787e6 0x2f44ca8bd88497 0x278402a8065078e 0x444344834c849b))) (q (q (w 0x159c549424f90aa 0x1f8a05ac9e9016a 0xe7404a807100f6 0xc8418d87e280f7) (w 0x2c3c08d425180f6 0x54405a8aa3136e 0x4208dc1eb0e0a 0x5400e426180fe)) (q (w 0x2b12007c019001e 0x58407e40158366 0x254401883768033 0x17a405e858d0ae6) (w 0x7ac38287c50586 0x71c3df87f114de 0xe2c00c8b530162 0x67c04d40fd8a8a)))) (q (q (q (w 0xc144a784028137 0x214453980371526 0x7ac38287c50762 0x20ac5dd426d838e) (w 0x8bc08dc9b70236 0x1efc2538151016a 0x1c1413687730eee 0xd32136c0b103d6)) (q (w 0x2c40a382738412 0x1dc43c883b10b36 0x640f5870504da 0x3f62ca8a6f01fa) (w 0x71c0f5870500b5 0xd3202dc7f10f7e 0x18446a426d98b6 0x3f62cb80fc80c3))) (q (q (w 0x9e610487bb0e8d 0x9f63ac88a90d1d 0xe9c1da856718f5 0x14ec53f8136850b) (w 0x323428b8374826f 0x1b403c80970b0e 0x4dc06b803d00d2 0x93433989a10b22)) (q (w 0x584384858d04fa 0x14ec2b985450716 0x3f43a784670e96 0xf62cb80b10b2a) (w 0x1663b180590135 0x90413c80ab00b6 0x1d9c3b0876302c2 0x2824537804b0eba)))))) (q (q (q (q (q (w 0x1bf45fc4079807a 0x1e427286090096 0x1b240e14079807a 0x16fc2ff824312aa) (w 0x19420e805d0792 0xa7c0118b1b12fe 0x1c7c189836515e2 0x8e23382770e96)) (q (w 0x1d2401185950ea9 0x165c01e80790e9e 0xa7c0c481f68047 0x9dc189836515e2) (w 0x8e01180b0807b 0x1c1403cc4c301c1 0x4c4127409b83d6 0x8bc09240ab8e36))) (q (q (w 0x3f63df87f1094e 0xbd40d282d10649 0x1c82098c06f012e 0xc4c5d64137803e) (w 0x6960f5870504f2 0x9c4194895106e9 0x1e244798ab50696 0x16343d541f78626)) (q (w 0x7dc20c805a8483 0x11bc13c87c50b1a 0x6401185390ae6 0x7de12085450716) (w 0x21440f28905028d 0x7ac38281c7086e 0x7dc00c80230762 0xe2c09b814683ef)))) (q (q (q (w 0x1ddc2c6877b0f72 0x640f5870503ee 0x8c21b800f0a8a 0x1264104811c826f) (w 0x71c1d88111069a 0x4dc2c682fa8223 0x1c140888766823b 0x7de447811183d6)) (q (w 0x640fb83990eb9 0x8c21b8137023a 0x1bfc022411d8b2a 0x1d0c2d983070bca) (w 0xd2c4b8832f1532 0x1e840e388f30f12 0x8413687c6808b 0x11420c805b004a))) (q (q (w 0x1eac3d089dd02a2 0x165c08e40218fe2 0x47647a87e2808b 0x55c03380d71685) (w 0x11405841378512 0x13a40d681c2808b 0x98c24c89a302da 0x187431386031396)) (q (w 0x5b6189862f0c5a 0x6b621f8add1011 0xcc07781310321 0x23403e8c15020e) (w 0x4dc390806d00d2 0x15141c5824d0ce6 0xbdc3478023001e 0x1143a5858d0eb2))))) (q (q (q (q (w 0x236022875508de 0x1c2404683990e91 0x114011843702c2 0x702011c5970b2a) (w 0x23626d815900fa 0x8e02280230999 0x1160f2866d0699 0x17ca0fbc2471261)) (q (w 0x282464485b50a9a 0x2cac56885688483 0x4ae09585f2849f 0x9b603380690ca5) (w 0x7413ec0710435 0xa12035c06b0022 0x1a02142c7bf094e 0xa7c02480650402))) (q (q (w 0xc4c1388087051a 0x1bca024ca6f0ef6 0x1a84340828f81ae 0xdfc05e8a1b00aa) (w 0x8c19c877b0092 0xc2024c53b0b1a 0x1a2a018c28d00a2 0x19ba028c70d05ee)) (q (w 0x2f43868055051e 0x1cc084428d8046 0x1ce32987e30166 0xdfc06880d718a2) (w 0x14ec01183390062 0xa4610780fc851f 0xd6c4238699029e 0xa3c02888a90036)))) (q (q (q (w 0xc41bf80bd153e 0x8c19c85730092 0x19f200dc53b0b1a 0x35c02a86531822) (w 0x1644018837f017a 0x1ddc3d582f70d3a 0xce429d858d0036 0x9b42c2401b8046)) (q (w 0x2f402a86810093 0x2be2c882ff015e 0x312c4048c6f1081 0x23c05786a1023e) (w 0x15cc1ae877b0f42 0xb6c38283390a76 0x2be011801b0b1a 0x2f402a80490cdd))) (q (q (w 0x23c2c882ff0ca6 0xce429d870d00a2 0x123c148428f8046 0x9e4189857306b6) (w 0xa4405e82fe8523 0x1dba148ca6f0f8a 0x211c0d7820f04d6 0x194c05e80b306b6)) (q (w 0x1dcc349859105fe 0xa3c454808f0522 0xce429d8573015e 0x19f2057c0230036) (w 0x194c05e80550092 0x1a742c8808f05fe 0x2bc3bb87ab05ee 0x6c2c683390a76))))))) (q (q (q (q (q (q (w 0x2c40b085970046 0x205c0c181a48037 0x1bcc337404991fe 0x9c4144829f00ca) (w 0xc4c028828d06fe 0xce429d87170e36 0x23e011801b0b1a 0x7645798b330861)) (q (w 0x17f44e28808815f 0x6dc2f782e91656 0x268c5a284e90b9e 0x17c20d2c3130932) (w 0xdfc05e8847029a 0xce429d84d90506 0x7dc3df41b78046 0x161c25e84ed0356))) (q (q (w 0xa3629d820f8ae6 0x7405982670099 0x6ac37d404d8b22 0x1efc1d487d9045a) (w 0x8b608f88411012 0x28f4116804d0d41 0xa342ac87e30582 0x15cc1ae83130092)) (q (w 0x1f142c683390a76 0x6c21b81b70046 0x124189820e845b 0x14ec51e804c841f) (w 0x1f8c00d80230672 0x2bc34a404d8ab2 0x156422581a5009a 0x83c28285150a8e)))) (q (q (q (w 0x8c3e2853b0ae6 0xbdc00d8437036e 0x1644039404d845a 0x28f434e807398a2) (w 0x6dc02687ab05ee 0x1c1419c853b011e 0x136011801b0b1a 0xce429d8a3d00e5)) (q (w 0x16343bd88a90d26 0x1c3400d81b70046 0x29c49c404d809a 0x14ec05785590746) (w 0x105c011852d0672 0x116c20b8a5d180a 0x165c00d804d153a 0x136054829c8037))) (q (q (w 0x6a039c7db0811 0x6e2ca80b102c2 0xf62047c819108d 0x2cc13540a795ee) (w 0x6de57986aa815f 0x202200dc3f30035 0x23d43d9422d933a 0xa365b8875a84cf)) (q (w 0x1174030827b008d 0x2cec55581c304b6 0x181425f805f158e 0x18f41d9850f0d2e) (w 0x2f944ef40478626 0x17242f6845d11c2 0x2cec1db88e70b8e 0x233434780390142))))) (q (q (q (q (w 0xf44023815d0e9e 0xc4c4048409051a 0xa3442040478f8a 0xb6c08e428f8f5a) (w 0x202c1d287d90f66 0xc4c42088091246 0xd743d687450eb6 0x302a08ec7c50036)) (q (w 0x91c054820d0276 0x267c2f081dd00ba 0x248c09e80e71672 0x20241e888710626) (w 0x112c2538144827b 0x21c447a87590a92 0x4f44208809071e 0x9340e1414586ba))) (q (q (w 0x28459d88e70c0a 0x5743a788cd0072 0x210443883130036 0xd7409e880907a2) (w 0xa0c0fc83768073 0xf1c0a280110072 0xfe42a2838b1012 0x302a0a2c11d0f8a)) (q (w 0x8342ee80a90c22 0x1740ee83d1133e 0xc1414b803482bb 0x1740ae8035880e) (w 0x7760738b3903ba 0x5143aa87390c7a 0x4763e2835d023a 0x14fc1418a250fc5)))) (q (q (q (w 0xf1c1c7804706ee 0x21c442088090dd2 0x11e07080bd0036 0x18f4444815d1671) (w 0x11c3aa87390d3a 0x1f1408e80e7051e 0x6c1ae85450716 0x105c11a404787f2)) (q (w 0x1f4043898f03b2 0x1c941008527096a 0x1941bb89c30d06 0x2f43ec87b300ae) (w 0x1d6c070880b01ce 0xb04157801b06ba 0xfe42a2838b008e 0xf1c43883130f8a))) (q (q (w 0x3c4048841071e 0x93400f816c823b 0xf4421b80730fce 0xe3c08e8039027a) (w 0x21c44048841078e 0x11c160835d0626 0xfe42a2838b01f6 0x1eb201cc00f0f8a)) (q (w 0xe43aa873903ba 0xb0400d835d0f8a 0x26c00c4039808e 0xb044388809133e) (w 0xa3c3e283f9008e 0x259a00cc01b0072 0x1ce434e82c30766 0x1743e280190eaa)))))) (q (q (q (q (q (w 0xd7407080e700c6 0x2f543df40198072 0x98404a40398fe2 0x444058266808f) (w 0x225a08ec2db060a 0x1d0c1d2834b0fb2 0x1a0c526811d18e6 0x282400d835d0f4a)) (q (w 0x19403180570c7a 0x27d40a3411d80ba 0x9c40ae8a55113a 0xd741e383771672) (w 0x38405e863d1412 0xd20a2c0e700c6 0x47401ac145157e 0x18f4073806300ba))) (q (q (w 0xc7404a411d8036 0x4402b8c6300fe 0xf1447a82c103ae 0x1c7c3a880fb0eb2) (w 0x58404d8708812b 0x1c7c3a8843f133e 0x51608e801b0eb6 0x21dc023ca4d008d)) (q (w 0x102418183150ce6 0x5143ac809511ea 0x4743ad83d10796 0x641fc85450716) (w 0x7fc3ac40958036 0xc140b087090b42 0x1c7c04a8407080a 0xe2c08e875b0ea2)))) (q (q (q (w 0x641fc801b0a8a 0xa344cb89b68033 0x17431e80350f4a 0x15141c580e700c6) (w 0xd600c83f90036 0x1c7c34780b9174d 0x6c01a875b0ea2 0xc7400840198032)) (q (w 0x160201aca4d008e 0x2ada023c23b0b9e 0x220c0f14095968e 0x185c2e4823d048e) (w 0xebc1d28a090a1e 0x68c26283f5012a 0xda04ac09507ea 0x2154403884b0332))) (q (q (w 0x5844ab411d8c36 0x10041fe83b1012a 0x640908b83113a 0x22745c1811d0036) (w 0x16a04aca090036 0x37c150825d04b6 0x71c20083b10bd2 0x88a02dc7f10f7e)) (q (w 0x2824644834d1096 0xff455f805a823b 0x1fc40a88199023a 0x6400d80950f7e) (w 0x3ec01c409581f6 0x5160b087090ea2 0xa7c40c805d1289 0x156c17285e50412))))) (q (q (q (q (w 0x1bc421485ef0be6 0x15241d3832b0fca 0xff42498047028a 0x1d6c38f87510802) (w 0x58438481c70036 0x57625f8048828b 0x5720ebcbe50472 0x24640d1415d8af2)) (q (w 0x5760eb815d09da 0x1294150806301f9 0xcac06585c90312 0x1d642a488330a9a) (w 0xf2c0ae87550b42 0x1c2438f875107fe 0x51430d812102c2 0xd20aec01b0eb6))) (q (q (w 0x12f41c684f302e2 0x20cc3f28429092e 0xc4c3aa85a10eb2 0x186c0ae84030606) (w 0x19cc0b08709028a 0x1d6c3a8871f0242 0x25600c801b012a 0x25400c811f181d)) (q (w 0x5440cc811c828b 0x1efc0f2869900b6 0x640a281c7023e 0x47c347405b812a) (w 0x6600c809500b6 0x16e25980d9025d 0x12bc11a8225131d 0x1c6c29f84170a4e)))) (q (q (q (w 0x116c3968c0517fa 0x15840554095801e 0x6422d872d012a 0xafc08e409582c2) (w 0x1ed43948151186a 0x7940cc813318aa 0x2942055c7bf038e 0x13dc55f84930196)) (q (w 0xd341a583fd0762 0x7940cc82090f8e 0x51a097c7bf038e 0x11b40f5870508ce) (w 0x6c07d80ab025e 0x2d72055c0950032 0x1fc44ee82530266 0x105c1d98adf069a))) (q (q (w 0x116c5378a9d1702 0x11425789c8825f 0x1dfc4ea83b315be 0x107c3c0404588b6) (w 0x1c1457d82c30e9a 0x4e4139414583d6 0x51420c8c35028e 0x11421b81e50266)) (q (w 0x71c38280ab025e 0x11600c809503d6 0x3bc5998a7b0209 0x89402d81911712) (w 0x1d3c29f8755082e 0x16843ac4095801e 0x1c2404a868f0ffe 0x11bc23387551662))))))))) (q (q (q (q (q (q (q (q (w 0x116c022875b0e62 0x294200cc01b0032 0x175c156404582ca 0x78c5eb81e4812b) (w 0xf4431f850e8157 0x4e64a680cc825f 0x71c07089711031 0x5764d4867e828b)) (q (w 0x2420b8c3f10d7d 0xcc098418981da 0x86c076826d003a 0x1bc0c08b55020e) (w 0x1b40484181801e 0x77613682f504a2 0x77404b80710021 0xfda0eec26d173a))) (q (q (w 0x7fe19f86bb0a1a 0xd52106c6c30e31 0x7ec5f341498292 0x86e232829e83f7) (w 0x1efc253822f0b91 0xf2c1da8acd0447 0x9ac00e424d87a2 0x306403542678736)) (q (w 0x172c47a852904da 0xb0406086d080d7 0xf1c1e583d1078a 0x3061a1873d0f3a) (w 0x19fc060812102b9 0x15843bc80d700d6 0x258a060c8f501f6 0x5761cd801d056a)))) (q (q (q (w 0x168429485cb0182 0x98e01282628183 0x47c39e879d0171 0x30434f8c2104d7) (w 0x15843f0802f0ef2 0x1e7409784068183 0x4be3d483130e7a 0x9ce25f80ab0b01)) (q (w 0x1e4c139823b0fd5 0x1342139c1c70f3a 0x137410086d1004e 0x7640ac807d0382) (w 0x5ac53d4027882e 0x105c0138b5517ce 0x19fc139853f03b2 0x158409783fd0242))) (q (q (w 0x23d429385730f52 0x3043ab83b30d3e 0x3084007802f0ef2 0x2ec2b84027805e) (w 0x2ee2ab80ef1712 0x1e741fe8145133d 0x4be3c383af0e7a 0xebc1d28a650b01)) (q (w 0x80402b821a828b 0x12fc0a282db04ea 0x9b40388bda828b 0x70426e82010da2) (w 0x1f40a2879302b2 0x79405d81350322 0x1e1c39e879d0302 0x1a7c3d48313038e))))) (q (q (q (q (w 0x3c33f87790766 0x4bc18984070242 0x1ea41d9869f11ea 0x9c3ab8c210ef2) (w 0x1f7c2d0802f0182 0x172c1334027805e 0x2ee19c853f147a 0x1e1c24c85250d19)) (q (w 0xe9c12687930176 0xed41e887a90a92 0xec43ab879d0e7a 0x30841e383b90d3e) (w 0xfac1cd81b68183 0x2ee05d813707e2 0x1d5c05d8a350f25 0x19fc1dc869f0762))) (q (q (w 0x1bca05dc7a90632 0x62c3c9412f826e 0x19fc05d8787025e 0x1a7c1d887570632) (w 0x1ebc06087a90772 0x2ee0178779004e 0x14fc51e80430039 0x26c38c40c18672)) (q (w 0x1e741fe899f02c2 0x18ba097c3b50e7a 0x206a0a2ca530136 0x19c5268035121e) (w 0x30442e5801d00ee 0x51401ac1210cfe 0x1d5c610873d0f3a 0xe9c1da812f0ef2)))) (q (q (q (w 0x1ebc1d883b90d3e 0x14fc51e412f8ef2 0x9c09780ba828b 0x2f8c0ed40bb805e) (w 0xd7460887d905c6 0x2bc3d4873d0f3a 0x19fc0908406825f 0x1ea41898c11025e)) (q (w 0x1a7c05d83a7076a 0x1ebc1d887570772 0x4be0178779004e 0x24f400e8c430b1d) (w 0x7920acc3f30b22 0x4bc0ac416b84c6 0xee434f80bb0f62 0x9c3d783b10eae))) (q (q (w 0x2e6a013c02f0ef2 0x9a097c057149a 0xbc05d87b10b2a 0xddc4558ad2804f) (w 0x28541aa81490026 0xef43ab83810672 0x9c2d187af0d3e 0x3743c34013801e)) (q (w 0x1d5c2a480130a5a 0x168c3d7869f077a 0xf842af4013804e 0xf9400940bb87ba) (w 0x31aa009c7a9004e 0x290c29f899107ee 0x66c1cd8265146e 0xce429680af06aa)))))) (q (q (q (q (q (w 0x131427440af8702 0x1f9a06ec49915a2 0x22cc3c98521033a 0xe0419c838d071e) (w 0x22ac54b4149801e 0xce40598a150206 0x31aa059c381081e 0x1f9c49e899103fe)) (q (w 0x52406e82c10166 0x152439e879d07f2 0x103c181834301f6 0x1ea42d187af0702) (w 0x2bc3c38be3001e 0x2ce1f28381081e 0x12fc27485670f7d 0x168c3d787a901bb))) (q (q (w 0x115440c8bb88293 0x71c16d828316a2 0x1f3c274418b8a7e 0x15ac2928229045e) (w 0x3c4134842f092e 0x105c0ec818b005a 0x7c0a081490f26 0x1ea42a4873d0f3a)) (q (w 0x2cc3ab85a30f5e 0x21c1bf41498f62 0xfdc078850d0226 0x2bac5d74087867e) (w 0x105c29f82af0506 0x24407681f48227 0x24608981bd0512 0x1e4c29f841703b2)))) (q (q (q (w 0x1ebc0a4893d01ba 0x1ec405987a90b46 0x45400f818881bb 0x38409b80bd1032) (w 0x175c51a81230f26 0x19fc5a882ad0fae 0xd7406e8317060e 0x1ea439e879d07f2)) (q (w 0x1d5c1dd83ab01f6 0x168c3d787b10166 0x21452f40dd9842 0x46407881dd0a0e) (w 0x342078371005a 0x9a4527400b8016 0x41a006c0cf064e 0x345ce806d01e2))) (q (q (w 0x62c0de800b0282 0x1d5c3d7873d0f3a 0x14fc22d87b10166 0x1ea42d18197082e) (w 0x242005c01f01ba 0x58438c800b127a 0x168c0cb853f082e 0x37422d80b30f52)) (q (w 0x2e01387b10026 0x1e1c006c7b90ead 0x2c2d187af0f52 0x9c3d880130166) (w 0x1d2005c02707ca 0x165c005401384ba 0x2bc207400b804e 0x16ac01340758702))))) (q (q (q (q (w 0x19fa005c02f0016 0x2a9c0dc402790ae 0x2102042c23b0362 0x1ea408f80918016) (w 0x1ea2057c7790d3e 0x1ac01340918122 0x2c2e5815d01ae 0x9e3bc85290f52)) (q (w 0x24f4036806905e9 0x42a03fc07f0232 0x424083893d0052 0x1b44018807106ee) (w 0xf1c201402980fe 0x1024090867f0052 0x1ea4189800b11ea 0x2bc013838b0ef2))) (q (q (w 0x8040778bd08167 0x1f9c03f802d00d2 0x19fc0c0802d801e 0x2cc1c588410242) (w 0x1ea41898403078e 0x2c3bc80af004e 0x2ce2e5801c804f 0x9c39d40dd9822)) (q (w 0x19fc6088158804f 0x42e04881098242 0xfcc0e9838b0051 0x42c04881210cfe) (w 0x1ec429d8779015e 0x4c40164029804e 0x740ba80330716 0xfcc2c8813704da)))) (q (q (q (w 0x24409081090cfe 0x2bc01387b10052 0x9ac34f40278ef2 0x229c3d740298fbe) (w 0x30840e3869f0052 0x168401340298ef2 0x101421f899c805b 0x1efc114822f0bee)) (q (w 0x2be5cd80e68123 0xd601a873d00f1 0x24203cc12f01cd 0x2c3c98acd0e7a) (w 0x2462ca87b10f3a 0x25c01984f1027d 0x1a403e810102d2 0x206c07880d700da))) (q (q (w 0xc400883771322 0x72018c90f00fe 0x1c4033806917b6 0x48433f8031149a) (w 0x7ac01a838b0122 0x1e4c566822f0be6 0x16543d887bf0452 0x1ebc3bc80270052)) (q (w 0x25a016c79d005a 0x1f9c0368069109a 0xe2c03c800f121e 0x2c3bc8029015e) (w 0x4dc06e802d004e 0xc60168029015e 0x2f40198bb9027d 0x289403680690202))))))) (q (q (q (q (q (q (w 0x243c00887e701e2 0x3c4be814b0a7e 0x1f9c08781068067 0x2934038809300d2) (w 0x3741c580330646 0xc4090867f026e 0xb43bc8029038e 0x17ca013c00f004e)) (q (w 0x3082014c229045e 0x9540e64027804e 0xd241a68569065a 0x8c43df820c805b) (w 0x1a7c01385a30f5e 0x1ebc56f869e8063 0xc43ab80270b46 0xce05d80748063))) (q (q (w 0x9c01988930f0d 0x168c3d7800b0f52 0x1ec2019c031004e 0xce01380330b2e) (w 0x2f1409185d50bbd 0xd60e380a501c2 0x19e05f86190a45 0x38a01ac151006a)) (q (w 0xfe401a806500ce 0x168c3d7889302a2 0x1d5c005873d004e 0x3ec3d487b11842) (w 0x9c2cb80330062 0xc600781908017 0x1f9a019c00f1085 0x16ac013400f801e)))) (q (q (q (w 0x8a451c400b8016 0x2e017800a804f 0x22fc3c98c470b59 0x1da43d887a907f2) (w 0x65c58240358016 0x2c3b480c70f26 0x6fc37a883a80cf 0x2dc17881bd09c2)) (q (w 0xc4567823280d3 0xa1c041830109ba 0x3bc07886530da2 0xd3c206810501da) (w 0x14b40ad81a1173e 0x168c20b804303b2 0x2b441e986b280db 0x22a404582c904be))) (q (q (w 0x1cf43ce800b0ed2 0x1da41768067086e 0x1dc40d40718016 0x1ea42e586f303ba) (w 0x1e1c5f180710816 0xe1c1a1806700da 0x168c3d788a90d3e 0x1ea43d880350ef2)) (q (w 0xbbc229406d8016 0x29dc06783271866 0x167203ac41704ae 0x31c03a840f078e) (w 0x63c29688250ca6 0xfdc286806880eb 0x7741ef8b590676 0x764329815700ea))))) (q (q (q (q (w 0x63c0338825082e 0x1ebc454869f0a5a 0x1ea43d887790b46 0x1d5a033c00b0ed2) (w 0x1da40638067139a 0x3b452d40678016 0x1a60ee86d1015a 0xfdc137850506a1)) (q (w 0xf9c03482b30676 0x1a7c1a180711822 0x1de42d187af1152 0x345f187870f52) (w 0x1ea403680670f0e 0xd43bc85a30f5e 0x98c026400d8f62 0x187445386b50396))) (q (q (w 0x308201ac3bf0c5e 0x22fc3bc400d801a 0x1da462385a30f26 0x1ec43d487af0016) (w 0x1efc253823c809b 0x18ac30989bb0f6e 0x1a61b180e280cf 0x58438c80c70b39)) (q (w 0x1b63d8876903b2 0x1342a4800d0ad9 0x299457140718f62 0x1b403ac22f07aa) (w 0x1e7439e81610e32 0x2c3c987b10ed2 0x2164038804d0f0e 0x1ec42a487a9001a)))) (q (q (q (w 0x1ea400684bb009a 0x1b602687b10a92 0x2e2a038c0c7185d 0x1e61e987b71376) (w 0x1b43d880711841 0x249a036c00b0ed2 0x2b3403a8a39061a 0x308411483d507a6)) (q (w 0x1cf462981971006 0x10dc00587690f3a 0x1ec4026800d00da 0x15cc3f0400d8f52) (w 0x1efc38c404d801a 0x31c0e38bc280db 0x1e7403ac22f00e3 0x1c6400685730ed2))) (q (q (w 0x584026806d0016 0x13603a87be801b 0x1da43c983cf0055 0x16ac006402b8016) (w 0x1ec4015806d8ef2 0xac2ca800c8057 0xf3c0a5859c8057 0x1d42ca87b080eb)) (q (w 0x2c3b4800d0e32 0x77c036802b02c2 0xe7a005c00b0ed2 0x224494400d8326) (w 0x108427484ef098e 0xbc005402b826a 0x1ec16981c08017 0x1dc4e0803116f2)))))) (q (q (q (q (q (w 0x9c3df402f843a 0x6341e583d10d1a 0x1524566831308ca 0x1bf43be4027946a) (w 0x8ec092406d8eb6 0x108431880a280eb 0x15241da83a70ac6 0x1c140e38803162e)) (q (w 0x1d203dc81d03d6 0x1d6024827903ae 0x1f608c807d0061 0x30433e80d102e6) (w 0x8d4129817112da 0x1d9c0ec84170862 0x14b43e280750f22 0x47c05c407f8266))) (q (q (w 0x3042e5869d0107 0x1d9c20b843102e2 0x116c2378a6f0f32 0x794099819900fe) (w 0x14b40f58705038e 0x1d40f2407f8016 0x13ba03ac313048e 0x10b40fb84970356)) (q (w 0xc4c02481d9082e 0x1eb43cb87a50c42 0x16b2044c00b0f6a 0x14b4044839900fe) (w 0x1d203fc00b0a8a 0x2a743c2878b0f02 0x1d600581c700fe 0x58c4de82350061)))) (q (q (q (w 0x3d4349804f134a 0x3441a785cb06fe 0x27f4060800f0cee 0x10c416a825302e2) (w 0x4cc19c853f085a 0x71c1cc81e50eba 0x10c0ec877708de 0x2c2968771082e)) (q (w 0x20a027c0750ede 0x27ca03ac1eb0e0a 0x8dc2f2817b024e 0x45c05f86070b66) (w 0x6640f587050bd2 0x20e3c1808e80ff 0x152411480cb0052 0x25c40cc807500fe))) (q (q (w 0x1c140e3815103ca 0x11b43e2808983d6 0x2b1a045c00b009e 0x1240fb85cf0356) (w 0x1f1404587ad0626 0x22e005804f08da 0x7ac38280830be5 0x2b0c24d87d68107)) (q (w 0x11c48c83970df6 0x1fc1138083030a 0x6640f58705038e 0x8a40658082808f) (w 0x25c40cc80470a92 0x71c1cc815103ca 0x1dcc023c00b08da 0x13c04587770efa))))) (q (q (q (q (w 0x22e626822c809f 0x2160e385cf0109 0x2aa027c04f0f7d 0x12408882c3010a) (w 0x1d8c3a4846f0626 0x1c140e383990ece 0x126005801903d6 0x64024806d0ed9)) (q (w 0x752024c04f0016 0xd2c18683c7065a 0x7c1048013001e 0x11c3ae8199028e) (w 0x11bc07487bf03ca 0x1d2c3be87710ee6 0x1c140e380490eee 0x1514027838b03d6))) (q (q (w 0x309452840478016 0x75c25f82470346 0x7ac38280270626 0x2c0e3846708fe) (w 0x2f542b085ac804f 0x1d43df847f0a8a 0x71c0f284670f8a 0xc7c33e40498016)) (q (w 0x1d943d580bd00d6 0x11643b380490452 0x1efc01380750d3a 0x9e00584670f8a) (w 0x75c0f2805917a9 0x9c00c87670e92 0x11fc22c87bf00ea 0x1f140f58705038e)))) (q (q (q (w 0x2b1a013c00b08ce 0x2c23385cf1056 0x1ac18f86828093 0x6444887b30d46) (w 0x20643b685bb0052 0x1c40c188ff017a 0x1efc12389310d6e 0x1eb418982790092)) (q (w 0x7ac38281c7004e 0x9e00584670f8a 0x25c4209854f06f5 0xc3427584ad0b92) (w 0x30940d181c3060e 0x29f40f587050072 0x11fc2dc85fb0be6 0x12fc5f281c708ce))) (q (q (w 0x67c0b5404f8016 0x1e8c24c856713fa 0x152451a85890246 0x1c1404d804f1152) (w 0x17cc30e87bf03d6 0x12fc5f285f70baa 0x2c0e3846708fe 0x1660ca8bee809f)) (q (w 0x1dcc25f87bf009e 0x119c01387770efa 0x332013c00b008e 0xf3c071829f007e) (w 0x78c0e588830152 0x1714005831310e2 0x1ae0e18242808f 0x11e2f98b8b008d)))))))) (q (q (q (q (q (w 0x108402a81c309dd 0x17f418989cb0012 0x16a2036c5b30c4a 0x552038c00b030e) (w 0x176420a8501154a 0x2adc02340858276 0x11c1b981fc808f 0x30740f3408f8626)) (q (w 0x22a047c313011e 0x21c42fb8a51023e 0xa0431185d88117 0x1cc0318b930276) (w 0xc4c43880e71082 0x18c01287468123 0x48403589ca8127 0x177404886230bfe))) (q (q (w 0x4ec00285d90bc2 0x2fa400c8343010a 0x24c26284c70626 0x18a2002c00b03ca) (w 0x13bc14081c30c0a 0x28c4039849b0d82 0xc4c0058871027a 0x241a035c4c5098e)) (q (w 0x2160718747013a 0x189c0e189151395 0x2a64316862f0c06 0x48404280df013e) (w 0xc4c438806d00d6 0x79404984c5098e 0xfc14f406b8016 0x1ac002403f80ba)))) (q (q (q (w 0x89c10b82190ff2 0x1c40458551042a 0xc4c01f808f048e 0x272a002c4c70016) (w 0x189c3fc88990456 0x152411480291716 0x21c426384c5000a 0x2c189808f048e)) (q (w 0x176431189ca800b 0x1ae2e3813b0596 0x1ac188842100a5 0xf4427c81e50126) (w 0x22c1fa81fd0796 0xc4c123887100e2 0x14e00581650142 0x15243f781fd1715))) (q (q (w 0x91c002816500a6 0x9c61b8313011e 0x2c01381d10f8a 0x27841e389aa800b) (w 0x140138b8280a7 0x9ec02e829e800b 0x2cec02f804680d7 0x2c2338313097e)) (q (w 0x22c5c589b8808f 0x17c59d804702ca 0x2c2338313097e 0x2c23387c5186e) (w 0x1601380051706 0x16002802717a5 0x1daa013cbeb0ff5 0x6c2c6871b0732))))) (q (q (q (w 0x30a2023c1610016 0x21c450d80e700c6 0x11c002406d8016 0x94c2828c3c808f) (w 0x1f6429c88b7041e 0x8c2b987610e16 0x11bc3e288710036 0xe9c40483c7087e)) (q (w 0x2022038c00b1082 0x30ea042c84101e6 0xba02ac05506c6 0x172c379826d02ae) (w 0x314402a866f005f 0x1c404280510e22 0x11c23783890046 0xf1c002801b0a8a))) (q (w 0x39202ac00b1012 0x15a4037875f092e 0x29cc2a38033034a 0x15cc1e383fd041e) (w 0x71c3b0853908de 0xbdc34881210cea 0x19c00b0036 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139654084689973),(4,25994340335139282386731012),(5,983093),(6,1144037465017344150),(7,1040453574210543748),(8,14631420108),(9,57180309553157),(10,33551602465288054177587206),(11,2555893131644070396427414712893494),(12,968390476238168117),(13,17114521721),(14,9798992004),(16,2810228772745251820112733378608785952285843509),(17,17114497145),(19,382843355278876701),(20,14610384314609596538926),(21,1416251145350923398509987643286292380673908745),(22,2535603291679657148182740796457004),(23,4868350300882587982124131820904561),(24,12483674284),(25,2843581870111511032615017257366360828477349921),(26,1393940871913730840702813615092344101762670621),(27,262473514868574742424249081900),(28,37480611379036149355233308),(30,20771662167917445268016128107429421122),(31,6979977223),(33,127008962683013),(34,314474250737655754643588087836),(35,1080987064193564725),(36,4169428084749983195183),(37,6980034645),(38,4649142514808183513141),(39,314470926044064370266856661036),(40,8264961085924356571189),(41,4990005140187646527237740166258696),(42,594278925418004756855135838240),(44,508967238012215341),(45,1085495068914778285),(47,4685981958661636489263),(48,508963937061052421),(51,21104029996757697347177748377106874421),(52,52232641372168),(53,57181517512711),(54,34156065550753896778170397),(57,20605184110269941122480002736415047708),(58,572015433302335517),(60,314474552821469166011251343404),(61,1416267478904535603561372447307207225475768338),(62,999901383401586833),(63,20605184122642389269407695449580683268),(64,58829375463477),(65,2150187975286545047490791112491012),(67,69521536662593875073015958),(68,314468810276297085427028254773),(70,140203236122769),(74,10662695505647880470594),(77,218256749535264),(83,1823994136660017158),(84,218257487446025),(85,37480611401553047779131420),(88,52),(89,117108525547652),(90,37783101295548811868495933),(96,8523427208428701524114),(97,1044961019242528904),(98,73753182904656193364074549),(100,68177841807427),(101,572024226576769071),(105,1080982120351064196),(106,572025879065714767),(108,15369347237),(109,572025879400980509),(110,117108525637766),(117,1085494519158972589),(123,16175145189),(124,14698602683),(126,37782843023090990998470660),(129,72543260843754245036605573),(134,15503646887),(139,1751936542622015492),(141,11419241678048401656395559497786244534105526337542),(142,414377897915359238),(146,32040223829836485148057604),(148,218259904036963),(149,262463237744594295481530646532),(150,68177841971287),(155,127008022601863),(156,688326097714452092432729432082),(157,1315106069726666756),(161,7896161326732369723446),(162,1040453574143393927),(163,3763586187287060717572),(165,16175145191),(168,450567),(169,139102516093015),(171,15503515783),(175,59927410679853),(176,183),(178,69826370838587),(179,122609976574048),(182,766332336755281970817288950289208702918775842616945803268),(183,20937612838342158098752097203698122770),(184,1031446924644491461),(187,8892375604549931081892),(191,1806001728584532012),(194,4686031508153813434415),(195,1139477233024032821),(209,279807698249713506401535770640),(212,8892371100950639321293),(214,980486294215325730432828850208),(218,3318039),(221,33853944789819433645621292),(231,314474553079813667132507963450),(236,15638257893),(240,68725651185693),(244,463925193283657781),(246,4686022491058282971183),(252,1237024),(253,42207978933214922353554021818289143958),(254,4686022496006152257583),(256,8855446074956545376392),(257,8892362092101781455012),(258,14499703850166802300972),(259,563006585048834101),(260,37936842579973),(261,4649056922773817245740),(264,93547249999298835622253109557636209435323921796096044),(271,67625804152854),(272,172884213733463819398723349341585698930732),(273,2535563670948496279326199401324590),(274,1108018014988288175),(287,20937876497287303204485386083500482613),(288,2535563671553217339956758638018564),(293,53882311630898),(295,11419342040930365992878141816929003659697326669852),(296,72543851193581959942045831),(300,4686036006805034360880),(304,119860458823823),(310,131951194415241),(316,4169432588349610565637),(318,112710479126663),(319,495453140528324615),(322,170159960915535337416141162794479146934316),(325,9076811516241478590614),(329,572019281996038231),(350,9371959419221404950654),(373,1842030525603495980),(374,69826572378191),(379,68725986730013),(399,794641),(405,572025875844210733),(411,13503584177088541343790),(419,31435871780660139377737737),(429,34088551882774),(434,4169432591650964299855),(438,3837386691972967055367),(443,999917878962077846),(458,14757823148216879308818),(460,56080931938357),(461,1080981019094589574),(526,1787985682753929225),(535,1062977070777794724),(549,563017031214342189),(553,1071984270166769830),(555,68725181653069),(556,572023680042459191),(569,38387859393793699971702821),(575,4685941425712012869679),(585,69825297080375),(586,468430992672546863),(593,68727060734029),(595,8389091381),(596,13429734148748914294828),(615,1085494519158989007),(627,4612235519711314026504),(648,1139542655241158743),(649,16577421469),(656,8523409190731657134287),(678,68725651234869),(690,3691249671),(703,2576175536713659888931101622157374),(708,314474553079809162984198832194),(722,4575337518617277923382),(723,9297717512285738139702),(724,16912449590),(727,1751936540138848260),(728,572025328839942191),(737,3186967),(740,262470492037476332793191841836),(741,14295474323),(743,61026586763311),(746,3318049),(749,3219749),(750,3252517),(758,3350823),(761,1783483730447679532),(763,1819512527466643500),(764,57181383073797),(768,3285297),(772,140202094755926),(774,68726724984883),(778,17614360195764928077464281604348329988),(783,3318085),(790,14942340130748496445506),(791,14610298737421724516418),(792,14647120165776485146642),(794,222855202075917003446466691076),(796,224307217989731),(804,80273342496875),(814,9371959417022582866041),(829,572024229798355023),(856,262472306053440099686055247938),(859,38085074302354262623354902),(860,97926828761958441661038596),(868,3557171245),(869,69827377405997),(887,1139533865389334624),(888,2576175538225075449395465035399212),(889,959353042024579185),(893,508963938873499696),(894,6510272597),(896,53332421566486),(898,1491011),(916,1144039658134380649),(917,1135032458007085123),(918,1026920778719633462),(937,69827377619015),(975,161085299392611),(987,69827377741886),(988,68727060865109),(991,4026982453),(994,131948576833633),(995,30240126795781),(1003,262472306053458114634320543810),(1010,69827377872990),(1013,572019281996005438),(1015,69827377872958),(1016,3691421732),(1020,69825498669118),(1025,69827377725500),(1036,1787965339640979460),(1037,122060488810638),(1039,2576170584953502769928000296812610),(1040,572010484829143110),(1049,69827377856604),(1050,62128917299292),(1056,62128917282848),(1079,14647012066189342318596),(1080,66528037576771),(1094,47834259308599),(1096,14905446626656480772125),(1102,876598),(1108,68723168157725),(1111,4058752127208035762198),(1118,314470321470415540720478142508),(1120,468430992404308006),(1125,56631157776406),(1127,56630687973398),(1133,495453140528324646),(1136,495453140528439334),(1140,62129588469808),(1150,1040450275608510599),(1151,4161200147),(1156,47833453936695),(1160,1080933736537448515),(1170,62129588469840),(1173,572025879736918076),(1179,8389484636),(1183,69827176046639),(1185,109408386940936),(1198,8523702366),(1199,8456732784),(1207,572025879132741702),(1208,55528894382085),(1210,314470623664994976676175855620),(1222,68725584339012),(1228,108308875231240),(1230,122408425186410819356295234),(1239,9076811516241478590662),(1241,1112515566226948150),(1242,68726725247067),(1244,572025879736934462),(1248,122058341326990),(1251,563007134804754509),(1256,468430992605569092),(1257,6912925715),(1259,17614360195764928077450771906454241284),(1264,6510329873),(1268,62129319985231),(1280,62129386864657),(1283,5839020087),(1286,123709488275664),(1287,69827377520690),(1289,468430990793498671),(1296,67074706038837),(1299,441397847553171511),(1300,5839020054),(1304,262161),(1305,1736771),(1308,309519165997544756919495245870),(1310,9076838537839242788999),(1314,972894631258914949),(1315,495453140528414807),(1322,66527634972742),(1323,67),(1331,88859885128367218314625047),(1332,67793163363561775000773786327532978220),(1337,563000534513369133),(1344,572025879535558743),(1359,180229),(1366,1040455223477985427),(1370,544991085618315332),(1371,4027015221),(1378,32038674285319895036256262),(1384,2150173130585465956269840052797468),(1391,68725181423645),(1393,47832917008437),(1399,68723436609589),(1413,572013783833829438),(1419,69827377856572),(1421,508963389252026455),(1432,14228578388),(1434,69825901322327),(1436,387345855864545312),(1439,68726725271643),(1442,68726724976693),(1457,1148540514217672758),(1473,17046683702),(1476,16443203741),(1477,3910993502292410744876),(1481,57180846399558),(1491,14227767350),(1501,2535563671855448907461402672087084),(1513,15033172022),(1522,69826370822199),(1524,14362001462),(1541,3557064723),(1544,117108525637765),(1550,508963937866588197),(1554,237585),(1562,1139543212379906212),(1563,16107044918),(1576,140202431127709),(1579,110621398472192531379150926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9b403b82db0401 0xe9c2e586f302da 0x2340198835076a 0x1c2c348867504f2) (w 0x8c1a1801b0ec2 0xbdc23787c510e2 0xba019c1210016 0x9f45b1402f98a2)) (q (w 0x1c44337802f0de6 0x15cc019804d00a2 0x11c23787c50046 0x154090800b000a) (w 0xe6461b402f82c2 0x6c01780338ece 0x1daa017c00b000a 0x11e005801b0b1a))) (q (q (w 0xd940368b9300e5 0xc4c438846704ee 0xd0c023800b1082 0x119c3e280050046) (w 0x2aa026c00b005e 0x1c6c4848a13038e 0x119c023815304ee 0x13408f81610016)) (q (w 0x119c3e280050046 0x1eaa023c00b005e 0x8c023876702a6 0x8e00580050036) (w 0x29cc2f9820b10dd 0xa12023c1c70a9a 0x9e402387f1183a 0xc4c0b0870b0092)))) (q (q (q (w 0x119c3e287670e46 0x37c10f40478016 0xf2420e803d035a 0x21c41898b1b053e) (w 0xf613b800b08ce 0x22bc24a83cd02dd 0x2b8c11f81e90e02 0x1ce40b08717018e)) (q (w 0x11c13b89d3007a 0x1400d85730046 0x2c01784670f8a 0xc0668a9e8047) (w 0x1d741cc8bd2805f 0x8c002800b0036 0xcc42258210807b 0x2234465821f13d2))) (q (q (w 0x11bc0638ae303d2 0x2f4c023c2770016 0x6c3ae86ef0ef6 0x2c3bb87730e4e) (w 0x160118005007a 0x8e1f281f90515 0xf62d187950a7e 0x2832024c53f1365)) (q (w 0xac3f8404d8606 0x2ad40f9829f0472 0x26bc3c480bd04e2 0x2ab41f280c10516) (w 0x168c3d987950a7e 0xe04005846f038e 0xfe42d185a68057 0x13401540558686))))) (q (q (q (q (w 0x1401e800500aa 0x14fc1f280208057 0x142d187950eb2 0x168c2d440218016) (w 0x8601580050042 0x1401085a30e81 0x842d1876a8043 0x168c3d04021800a)) (q (w 0x2ce2010c0050042 0x129c041402b8462 0x112c2b287c70196 0xf1c207403d8a92) (w 0x131c0fe87e50606 0x124011404d8a92 0x29140814023807a 0x23f4506800f0736))) (q (q (w 0x1e5c351852107ca 0xe04015802300db 0x48a011ca570672 0x20c2ea820900c2) (w 0x11bc25381510bee 0x1524065832b1152 0x22a4036806f8016 0x1b619c838107f2)) (q (w 0x1f9449f86fb0fad 0xeb42bf81cf1716 0x36c0f084a7093e 0x9c44d740718a92) (w 0x1edc09183c71402 0xfe42fb8b8b0baa 0x1c402684a708de 0x2c23785490896)))) (q (q (q (w 0xfe4011806d0092 0x8c0368b830702 0x54411780828047 0x34c0fd40498f7e) (w 0x10c20b81d9038a 0x1cac2a1810d141e 0x8c382872f0e8a 0x8e2b0800b08de)) (q (w 0x8c3b6803d17d1 0x1db40378be8809b 0x8e1fc8023009a 0xcbc09d879f0a01) (w 0x18c00481cb1816 0x1ee407080e700ba 0xf45d385490896 0x28cc01080050046))) (q (q (w 0xf600280210046 0x39c03181471705 0x28cc01e875b0f72 0xf600280210046) (w 0xfc3a98bbb0481 0xc5c500801303fa 0x129c2a4844b08de 0x1ac43f2403f8016)) (q (w 0x81449f84c704b2 0x128c01f81230ba6 0x2c2a4844b08de 0x1bc2378071174e) (w 0x2c2a4844b1466 0x141fc803d0046 0xc1c04a403f8042 0x184009898d0246)))))) (q (q (q (q (q (w 0x58438e81470412 0x1d6c2518adf0f72 0x11bc1fc803d007e 0x1401080231466) (w 0x129c09540138016 0x191430081c28047 0x23a43f2831707ae 0xaac24487a5124a)) (q (w 0x4c154817902fa 0x11bc00283f90042 0x11459c40138016 0x207c3f54021897e) (w 0x16c40c28307061a 0x1d6201ec46f00be 0xa54222403f8b46 0x224405381a3158a))) (q (q (w 0x28c425f8021044e 0x39c02e846f1672 0xf459c80590016 0x12fc005846f07f2) (w 0x1b2423981e68043 0x12026c0590016 0x2c23789110042 0x4940f340218026)) (q (w 0xc1c0d14059956e 0x16407f8165006e 0xfc013825d04b6 0x11bc612804f00aa) (w 0x2c1fc803d097e 0x7245c5857c804f 0x13c02281e309f2 0xfe401e8027097e)))) (q (q (q (w 0x2c237804d0016 0x11bc4888005097e 0x8601080130016 0x1401085a30f65) (w 0x17c14a8a128043 0x129c073804f1716 0x152422589b908de 0xbc09d40278016)) (q (w 0x17442ed85c3005f 0x9ec09181e50ba6 0x1254509831709fa 0x13c5c5807100be) (w 0x12642a4844b1372 0x11bc01384bf0b12 0x11bc488800b094e 0x1ee409d40278016))) (q (q (w 0x45c50685d90eb6 0x21c5c182bd0fe2 0x1a0c03180bd045e 0x28c407380e11672) (w 0xac351876d07ca 0x10dc1fc80270e8a 0xddc18189428057 0xde1f28381141a)) (q (w 0xdc3ad80b50235 0x8bc35b80bd01be 0x11bc0e387bf02a2 0x2e0c00584a70e8a) (w 0x84013876d0056 0x86009800507f2 0x38a013c4bf0099 0x15f4220829503de))))) (q (q (q (q (w 0x22743d2892514aa 0x8424684890916 0x4e005846f0026 0x4e00985970009) (w 0x860c383990b51 0x1eca015c00b0026 0x1eca01ec5a308b2 0xfe1ae865d02a6)) (q (w 0x78c0c281651589 0x236c13f84fd09ea 0xfc25f8293004e 0xfe4096802b007a) (w 0x2c009846f000a 0xd40548068804f 0x72c568862f00ce 0x2c5c49581e3093e))) (q (q (w 0xbb4237804b1006 0x28e4127402b8016 0x19450081fd09ce 0x1524005846f062e) (w 0x9441ef881a806b 0x19bc379826d00ee 0xd40b0868b0b96 0x1b2c03c802b0462)) (q (w 0x11bc02583f905da 0x2e0c52b800b094e 0x2cc40a1402b8732 0x12c1ae83f90056) (w 0x2274005839908de 0x28a4023402b8732 0x2c13b8a55018e 0x1b2c5098b8a806b)))) (q (q (q (w 0x29545c184a71372 0xd4005846f04ee 0x1401383f90056 0x18340f140138026) (w 0x142cb8012804f 0x142d187aa8027 0x22a461b402b8026 0x3b40a2801c806b)) (q (w 0x2f428081150652 0x7c54f89710c72 0x32c04182eb07ca 0x1e443cc81c702a2) (w 0x129c005801b0f5a 0xcac01a869d0a92 0x2c00d87ad186e 0xcc00980050056))) (q (q (w 0x115c534402b8026 0xa74150875504ea 0x2f41048971006e 0x48c03280e30046) (w 0x17dc175809b0baa 0x71c454847f0be6 0x119c3cc873907f2 0x168c3d586cb094e)) (q (w 0x30dc005801b0f5a 0xac00980050ece 0x172450987ee8047 0x2cd44b786cb117a) (w 0x129c13b846701aa 0x165c3d640338016 0x8c28887ab0066 0x4c3cc8739000a))))))) (q (q (q (q (q (q (w 0x1e52002c00b0056 0x30d43b740138b42 0x1fc09089710ef6 0x71c0328c2501ce) (w 0x1fc409981510f7e 0xae2d086808047 0x1fc350801f0165 0x1dec3b58075026e)) (q (w 0x544011802b0b42 0x8e0e387bf0fe2 0xae090831500a5 0x4e00280230025) (w 0x2c3b880190ec1 0x1d2c00c87488047 0x30d43af40358016 0x2c00c80890ed6))) (q (q (w 0xf62d0877a806f 0x4cc0118005006e 0x4e00987bf0fe2 0x1400985a10e35) (w 0x12009c0050b56 0x6c3b040378b56 0x16843d9403f8f2e 0x1db2022c00b0036)) (q (w 0x139402280478c12 0x1c2c00d871c808b 0x140098044809b 0x16843d0401382c2) (w 0x4e0028013008b 0xc407c81a90021 0x133c20b80eb044a 0x13e2d0876a8023)))) (q (q (q (w 0x4e00580210025 0x315a010ca9f12e9 0x14e3188395054e 0x140402980030091) (w 0x8a4014817f0252 0x71c102865b0f7e 0xe2a480cb0656 0x11b405f808900f5)) (q (w 0x8e402440298016 0xa60148a9f06b6 0x1c441a180cb0006 0x15243c687710046) (w 0xf1c51e80b28047 0x1a6429f83390086 0xc3b1878112ba 0x19e2001c3431152))) (q (q (w 0x172c18f86491822 0xca429f83c7147a 0x2043b1895d0d32 0xd0c00180291152) (w 0x472001c5490196 0xd43f883b102a2 0xe19580230006 0x15fa008c53f0021)) (q (w 0x8e424984a5071e 0x122014cb450a9a 0x10e005846d0bf2 0x8c008876f0052) (w 0x1dcc2a480cb0e0a 0xa627280030eba 0xc42588b890189 0x105c02d8167044a))))) (q (q (q (q (w 0x10c00f876f001e 0xe2c01a84a70092 0x1d74349853f0052 0x22a406580030ee6) (w 0x52c00585490a8a 0x1427280130046 0x264608801c8007 0x19bc01d81370012)) (q (w 0xc7c07080e70bf2 0x44387872d0e0a 0x26385800b0032 0x19bc007c13701b9) (w 0x1c3400c80090242 0x8c001870b00a2 0x4c005800509ca 0x10ba001c03702c2))) (q (q (w 0x36425980571332 0x55c06e40098186 0x19bc05e800d08a6 0x1c244f08021097a) (w 0x52c37e83cf1502 0xe6438880510e1a 0x15cc009800509ca 0x16ac382800306ba)) (q (w 0x1a0a001c161000a 0x16543b686a3001e 0x34032802a801b 0x14fc19c80110e52) (w 0x139402380190036 0x2c0b0804d1152 0x3e2d5877c801b 0x1394023801b001a)))) (q (q (q (w 0xfc00980050016 0x2e0a006c00b0006 0x165400240118732 0xe00680030022) (w 0x23fc3fc8635144d 0xe405581e30bf2 0x1d40f58705038e 0x1f2006c41306da)) (q (w 0xf1c05e814d0012 0x7cc0f88681087a 0xc7c1098be50926 0x119c23f80390156) (w 0x2c03a8003038e 0x2600280f70b42 0x71c233847f0019 0x243c4400d8016))) (q (q (w 0xd0c00680050b42 0x13c00580030032 0x26002803d000a 0x2400285a10b51) (w 0x2601b8005008a 0x257a006c1610099 0x2600284e50012 0x271c28083350441)) (q (w 0x2a7c30a80fd0826 0x11fc19585491442 0x4600581c708ce 0xc2c20081bb1065) (w 0x37c10489710542 0x17cc04d80111032 0xcac0e3846708fe 0x2c57785491442)))))) (q (q (q (q (q (w 0xff40f780e08027 0x24dc4ae87ef0882 0x119c00984890916 0x10e412540138016) (w 0x6ec59f88330fca 0xa8413a830f0c5a 0x48c1048971053a 0x175404d881901be)) (q (w 0x129c2fb85f30022 0xcac0e3846708fe 0x2c2a48a211152 0xba008c0130ee6) (w 0x20cc18584a500d6 0x1fbc3db86f1133a 0x17cc5c581b50bba 0x129c44e84670bee))) (q (q (w 0x2702009c00b0d96 0x12cc01880f904c2 0x3dc2968177085a 0x104420983c70e1e) (w 0x69c26581ed0fca 0x152423381330026 0x4e005831f0cde 0x6d4054813901c5)) (q (w 0x13f40f685f70be6 0x2c2338c0b03ca 0x4c385401d913a 0x152400e816100a2) (w 0x129c00284e50022 0x4e00480030d96 0xd410383b10059 0x19ec00284e50026)))) (q (q (q (w 0x2400186cb0a92 0x110c0f68ac48027 0x4c12280070492 0x2c23384a70d96) (w 0x24008889d0a92 0x2f4c00284e50006 0x2400184e50022 0x4600285ab000a)) (q (w 0x100411184a91369 0x19644e882a10616 0x1f1c104806312e2 0x129c23389d705d6) (w 0x1efc3f88199038e 0x144c1bf40138016 0x80c25981710062 0x104407b852d085a))) (q (q (w 0x238422082710f16 0x69c0a785cf088a 0x1adc05e80bf0026 0x1d1423380190672) (w 0x22a435181c70f4a 0x4cc27280470036 0x2c3df87f10332 0x1394023801b001e)) (q (w 0x44005800d0016 0x2600180050012 0xd1c055811f01cd 0x2c2c27f84fb035e) (w 0x119c1e788211182 0x9dc52a803308b2 0x12c01985a50016 0x116413b8a5508ce))))) (q (q (q (w 0x17435c400d8016 0x17642ef85af0c3e 0x233c0208014801f 0x13f427f8a470886) (w 0x2954233813b03ca 0x257a008c00b04ee 0x66430a401389ca 0x31c3f887bf153e)) (q (w 0x129c13b8a5513a6 0x5422140198016 0x79411784fd148e 0x18c14e802503ce) (w 0x9dc52a84670002 0x9a000c00b094e 0x3c008822f02be 0x129c00c80170002))) (q (q (w 0x274c233804b04ee 0x3427280130016 0x198436583368003 0x129c0d985ed158a) (w 0x28a4523844314ce 0x1c1248a070192 0x9dc52a8001054a 0x119c00284e50012)) (w 0x58800b0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h96 h100 h110 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z1424 92),Z2450,Z3548⟩,⟨(R u79 Z343 79),Z1791,(R Z2698 u100 100),Z3916⟩,⟨(R (R Z718 u80 80) u94 94),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4048⟩,⟨(R u85 Z1060 85),Z2250,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4142⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1490 85),Z2560,Z3641⟩,⟨(R u65 Z434 65),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2768,Z3959⟩,⟨(R u12 Z795 12),Z2052,(R u121 Z2973 121),Z4082⟩,⟨(R u85 Z1109 85),(R u101 Z2322 101),(R u128 (R u96 Z3305 96) 128),Z4158⟩⟩,⟨⟨(R u1 Z102 1),Z1659,(R (R Z2616 u59 59) u179 179),Z3746⟩,⟨(R u12 Z516 12),Z1905,Z2812,Z4008⟩,⟨Z925,(R u121 Z2106 121),(R u121 Z3040 121),Z4099⟩,⟨(R (R Z1180 u88 88) u95 95),Z2351,Z3328,(R (R Z1180 u88 88) u95 95)⟩⟩,⟨⟨(R u36 Z154 36),Z1729,(R u36 Z2650 36),Z3825⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R u37 Z1961 37),Z2856,(R Z4030 u20 20)⟩,⟨Z980,Z2183,Z3158,Z4126⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,Z3496,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 (R u92 Z1431 92) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3602⟩,⟨Z370,Z1811,(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨(R (R (R Z723 u80 80) u94 94) u110 110),Z2019,(R u121 Z2933 121),Z4054⟩,⟨(R u85 Z1066 85),(R (R Z2274 u76 76) u100 100),(R u128 Z3291 128),Z4146⟩⟩,⟨⟨(R u65 Z63 65),Z1507,(R (R Z2567 u58 58) u178 178),Z3651⟩,⟨Z455,(R u37 Z1880 37),Z2776,Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),Z2064,(R u121 Z2978 121),Z4086⟩,⟨(R u21 Z1130 21),Z2333,(R u128 (R u96 Z3309 96) 128),Z4162⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1678 1) 37),Z2630,Z3756⟩,⟨Z528,(R u37 Z1910 37),Z2823,Z4016⟩,⟨Z932,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3106 57),Z4114⟩,⟨(R u57 Z1242 57),Z2383,Z3428,(R u57 Z1242 57)⟩⟩,⟨⟨Z179,Z1757,Z2658,Z3899⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1972 37),(R (R Z2880 u64 64) u184 184),Z4034⟩,⟨Z988,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4130⟩,⟨(R Z1339 u94 94),Z2420,Z3503,(R Z1339 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 (R Z1444 u76 76) 92),Z2488,Z3609⟩,⟨(R Z402 u88 88),(R u36 Z1821 36),(R u101 (R u85 Z2742 85) 101),Z3951⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2025,(R u121 Z2937 121),Z4058⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2281 37),(R u128 (R u96 Z3297 96) 128),Z4150⟩⟩,⟨⟨(R u65 Z68 65),Z1519,Z2591,Z3666⟩,⟨Z502,(R u101 Z1890 101),Z2791,Z3991⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2076 57),(R u121 Z2982 121),Z4090⟩,⟨(R u21 Z1141 21),Z2341,Z3318,Z4166⟩⟩,⟨⟨(R u65 Z129 65),(R u101 (R u65 Z1704 65) 101),Z2642,Z3773⟩,⟨(R u79 Z551 79),(R u101 Z1934 101),Z2832,(R Z4021 u20 20)⟩,⟨Z956,(R Z2164 u110 110),(R u57 Z3118 57),Z4118⟩,⟨(R u121 Z1265 121),Z2390,Z3469,(R u121 Z1265 121)⟩⟩,⟨⟨Z288,Z1765,Z2674,Z3905⟩,⟨(R u79 Z648 79),(R u101 Z1986 101),(R u128 Z2902 128),Z4040⟩,⟨(R u92 Z1035 92),Z2205,(R (R Z3209 u94 94) u110 110),Z4134⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3519,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1455 21),Z2541,Z3613⟩,⟨Z406,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2764,Z3955⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z2031,(R u121 Z2941 121),Z4062⟩,⟨(R u21 Z1081 21),(R u37 Z2291 37),(R u128 Z3301 128),Z4154⟩⟩,⟨⟨Z88,Z1566,Z2606,Z3701⟩,⟨(R Z506 u76 76),(R u101 Z1895 101),Z2802,Z4000⟩,⟨(R Z904 u20 20),(R u121 Z2093 121),(R u121 Z3036 121),Z4095⟩,⟨(R Z1154 u151 151),Z2345,Z3323,(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z146 12),(R u36 Z1725 36),Z2646,Z3817⟩,⟨(R u79 Z557 79),(R u101 Z1941 101),Z2849,(R Z4026 u20 20)⟩,⟨Z969,(R Z2168 u110 110),(R u121 Z3143 121),Z4122⟩,⟨(R u121 Z1280 121),(R Z2406 u15 15),Z3488,(R u121 Z1280 121)⟩⟩,⟨⟨Z332,(R u36 Z1774 36),Z2680,Z3912⟩,⟨(R u79 Z660 79),(R u101 Z1996 101),(R u57 Z2925 57),Z4044⟩,⟨(R u21 Z1048 21),Z2219,Z3231,Z4138⟩,⟨(R u92 Z1369 92),Z2435,Z3525,(R u92 Z1369 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 (R u92 Z1425 92) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩,⟨(R u79 Z344 79),Z1808,(R Z2699 u100 100),Z3917⟩,⟨(R (R Z719 u80 80) u110 110),Z2011,(R u121 Z2930 121),Z4049⟩,⟨(R u85 Z1061 85),Z2252,(R u128 Z3240 128),Z4143⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1493 85),(R (R Z2562 u58 58) u178 178),Z3642⟩,⟨(R u65 Z437 65),(R u37 Z1873 37),Z2769,Z3960⟩,⟨(R (R Z801 u15 15) u32 32),Z2053,(R u121 Z2974 121),Z4083⟩,⟨(R u85 Z1112 85),(R Z2325 u110 110),(R u128 (R u96 Z3306 96) 128),Z4159⟩⟩,⟨⟨(R u1 Z103 1),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u59 59) u179 179),Z3752⟩,⟨(R u12 Z520 12),(R u37 Z1906 37),Z2813,Z4010⟩,⟨Z928,Z2117,(R u121 Z3041 121),Z4100⟩,⟨(R (R Z1203 u20 20) u32 32),Z2353,Z3422,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1737,Z2652,Z3854⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R u37 Z1969 37),Z2858,(R Z4031 u20 20)⟩,⟨Z982,Z2188,Z3166,Z4127⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2414,Z3498,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1433 92) 96),(R u128 Z2467 128),Z3603⟩,⟨Z371,(R Z1813 u100 100),(R u37 (R u21 Z2719 21) 37),Z3945⟩,⟨(R u79 Z761 79),(R u36 Z2022 36),(R u121 Z2934 121),Z4055⟩,⟨(R u85 Z1068 85),(R (R Z2275 u76 76) u100 100),(R u128 Z3293 128),Z4147⟩⟩,⟨⟨(R u65 Z65 65),Z1510,Z2588,Z3661⟩,⟨Z491,(R u37 Z1885 37),Z2777,Z3984⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2067 57),(R u121 Z2979 121),Z4087⟩,⟨(R u21 Z1131 21),Z2335,(R u128 (R u96 Z3310 96) 128),Z4163⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1692 65) 101),Z2636,Z3765⟩,⟨Z532,(R u37 Z1911 37),Z2824,(R Z4017 u20 20)⟩,⟨Z933,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3111 57),Z4115⟩,⟨(R u57 Z1245 57),Z2385,Z3443,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1758,(R u36 Z2659 36),(R Z3900 u20 20)⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1974 37),(R (R Z2881 u64 64) u184 184),Z4036⟩,⟨(R u92 Z1017 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4131⟩,⟨Z1341,(R u79 Z2421 79),Z3505,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,(R u57 Z2490 57),Z3610⟩,⟨(R (R Z403 u80 80) u88 88),(R u36 Z1822 36),(R u101 (R u85 Z2745 85) 101),Z3952⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z2028 36),(R u121 Z2938 121),Z4059⟩,⟨(R u21 Z1077 21),(R u37 Z2284 37),(R u128 Z3298 128),Z4151⟩⟩,⟨⟨(R u65 Z69 65),Z1520,Z2592,Z3668⟩,⟨Z503,(R u101 Z1891 101),Z2792,Z3992⟩,⟨Z883,(R u57 Z2080 57),(R u121 Z3026 121),Z4092⟩,⟨(R u21 Z1142 21),Z2342,Z3319,Z4167⟩⟩,⟨⟨(R u65 Z130 65),Z1712,Z2643,Z3774⟩,⟨Z554,(R u101 Z1935 101),Z2837,(R Z4023 u20 20)⟩,⟨(R Z957 u20 20),(R Z2165 u110 110),(R u121 Z3132 121),Z4119⟩,⟨(R u121 Z1271 121),Z2394,Z3470,(R u121 Z1271 121)⟩⟩,⟨⟨Z291,(R u36 Z1770 36),Z2675,Z3907⟩,⟨Z654,(R u101 Z1987 101),(R Z2908 u88 88),Z4041⟩,⟨(R Z1038 u88 88),Z2206,Z3211,Z4135⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z3521,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1456 21),Z2548,Z3632⟩,⟨(R u1 Z420 1),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2765,Z3956⟩,⟨(R (R u79 Z776 79) u95 95),Z2046,(R u121 Z2943 121),Z4063⟩,⟨(R u21 Z1083 21),(R Z2299 u173 173),(R u128 Z3302 128),Z4155⟩⟩,⟨⟨(R u1 Z90 1),Z1571,Z2610,Z3703⟩,⟨(R Z509 u76 76),(R u101 Z1896 101),Z2803,Z4002⟩,⟨(R Z906 u20 20),(R u121 Z2096 121),(R u121 Z3037 121),Z4096⟩,⟨(R u85 Z1167 85),Z2346,Z3325,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z148 36),(R u36 Z1726 36),Z2647,Z3820⟩,⟨Z558,Z1958,Z2850,(R Z4027 u20 20)⟩,⟨Z971,(R Z2169 u110 110),(R u121 Z3144 121),Z4123⟩,⟨Z1282,(R Z2408 u15 15),Z3489,Z1282⟩⟩,⟨⟨Z333,(R u36 Z1775 36),Z2682,Z3913⟩,⟨Z671,(R u101 Z1997 101),(R u57 Z2926 57),Z4045⟩,⟨(R u21 Z1050 21),Z2220,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4139⟩,⟨(R Z1393 u95 95),Z2437,Z3545,(R Z1393 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 (R u92 Z1427 92) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩,⟨(R Z349 u69 69),Z1809,Z2700,Z3942⟩,⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R u36 Z2016 36),(R u121 Z2931 121),Z4051⟩,⟨(R u85 Z1064 85),Z2261,(R u128 Z3245 128),Z4144⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1496 u94 94) u95 95),(R (R Z2563 u58 58) u178 178),Z3644⟩,⟨(R u65 Z440 65),(R u37 Z1878 37),Z2770,(R Z3981 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2058 u100 100),(R u121 Z2975 121),Z4084⟩,⟨(R (R Z1128 u88 88) u94 94),Z2330,(R u128 Z3307 128),Z4160⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u59 59) u179 179),Z3754⟩,⟨(R u12 Z521 12),(R u37 Z1907 37),Z2814,Z4012⟩,⟨Z929,Z2122,Z3052,Z4101⟩,⟨Z1235,Z2354,Z3425,Z1235⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1755,(R u36 Z2653 36),Z3866⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1970 37),Z2859,(R Z4032 u20 20)⟩,⟨Z983,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3167,Z4128⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3500,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u92 Z1435 92),(R u128 Z2478 128),Z3604⟩,⟨(R (R Z400 u80 80) u88 88),(R Z1814 u100 100),(R u37 (R u21 Z2720 21) 37),Z3948⟩,⟨(R u79 Z763 79),(R u36 Z2023 36),(R u121 Z2935 121),Z4056⟩,⟨(R u85 Z1069 85),Z2276,(R u128 (R u96 Z3294 96) 128),Z4148⟩⟩,⟨⟨(R u65 Z66 65),Z1517,Z2589,Z3663⟩,⟨Z492,(R u37 (R Z1888 u5 5) 37),Z2778,Z3985⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2070 57),(R u121 Z2980 121),Z4088⟩,⟨(R u21 Z1133 21),Z2339,(R u128 Z3311 128),Z4164⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1698 65) 101),Z2639,Z3767⟩,⟨(R Z538 u15 15),(R u37 Z1913 37),Z2829,(R Z4018 u20 20)⟩,⟨Z936,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4116⟩,⟨(R u57 Z1248 57),Z2387,Z3446,(R u57 Z1248 57)⟩⟩,⟨⟨Z284,(R Z1760 u100 100),(R u36 Z2661 36),Z3901⟩,⟨(R u79 Z645 79),(R Z1983 u167 167),(R (R Z2884 u64 64) u184 184),Z4037⟩,⟨(R u92 Z1024 92),Z2201,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4132⟩,⟨Z1353,(R u79 Z2424 79),Z3506,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1449 21),Z2511,Z3611⟩,⟨(R (R Z404 u80 80) u88 88),(R u36 Z1825 36),(R u101 (R u85 Z2746 85) 101),Z3953⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u36 Z2029 36),(R u121 Z2939 121),Z4060⟩,⟨(R u21 Z1078 21),(R u37 Z2287 37),(R u128 (R u96 Z3299 96) 128),Z4152⟩⟩,⟨⟨(R u65 Z70 65),(R Z1521 u32 32),Z2593,Z3670⟩,⟨Z504,(R u101 Z1892 101),Z2796,Z3996⟩,⟨Z901,(R u57 Z2083 57),(R u121 Z3027 121),Z4093⟩,⟨(R u21 Z1143 21),Z2343,Z3321,(R u21 Z1143 21)⟩⟩,⟨⟨Z139,(R u36 Z1723 36),Z2644,Z3810⟩,⟨(R u79 Z555 79),(R u101 Z1937 101),Z2838,(R Z4024 u20 20)⟩,⟨(R Z959 u20 20),(R Z2166 u110 110),(R u121 Z3137 121),Z4120⟩,⟨(R u121 Z1274 121),Z2399,Z3473,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z298 u69 69),(R u36 Z1771 36),Z2677,Z3908⟩,⟨(R u79 Z656 79),(R u101 Z1988 101),(R u57 Z2923 57),Z4042⟩,⟨(R u21 Z1044 21),Z2217,Z3225,Z4136⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2428 79),Z3522,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1458 21),Z2551,Z3635⟩,⟨(R u1 Z421 1),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2766,Z3957⟩,⟨(R u12 Z788 12),Z2047,(R u121 Z2944 121),Z4064⟩,⟨(R u21 Z1085 21),(R u101 Z2316 101),(R u128 (R u96 Z3303 96) 128),Z4156⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1574 u15 15) u32 32),Z2613,Z3706⟩,⟨Z512,(R u101 Z1898 101),Z2806,Z4004⟩,⟨Z922,(R u121 Z2100 121),(R u121 Z3038 121),Z4097⟩,⟨(R u85 Z1168 85),Z2348,Z3326,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u36 Z1727 36),Z2648,Z3821⟩,⟨(R Z562 u76 76),(R u37 Z1959 37),Z2851,(R Z4028 u20 20)⟩,⟨Z972,Z2170,(R u121 Z3150 121),Z4124⟩,⟨Z1288,Z2409,Z3491,Z1288⟩⟩,⟨⟨(R u79 Z334 79),Z1782,Z2686,Z3914⟩,⟨Z674,(R u101 Z1998 101),(R u57 Z2927 57),Z4046⟩,⟨(R u21 Z1052 21),Z2221,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4140⟩,⟨(R u96 (R u92 Z1421 92) 96),Z2439,Z3546,(R u96 (R u92 Z1421 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u92 Z1429 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3598⟩,⟨Z353,Z1810,(R u37 (R u21 Z2710 21) 37),(R Z3943 u20 20)⟩,⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R u36 Z2017 36),(R u121 Z2932 121),Z4052⟩,⟨(R u85 Z1065 85),(R (R Z2273 u76 76) u100 100),(R Z3263 u95 95),Z4145⟩⟩,⟨⟨(R u65 Z62 65),Z1506,(R (R Z2565 u58 58) u178 178),Z3645⟩,⟨(R u65 Z449 65),(R u37 Z1879 37),Z2771,(R Z3982 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2060 u100 100),(R u121 Z2977 121),Z4085⟩,⟨Z1129,Z2332,(R u128 (R u96 Z3308 96) 128),Z4161⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1677 1) 37),Z2626,Z3755⟩,⟨(R u12 Z522 12),(R u37 Z1908 37),Z2815,Z4014⟩,⟨Z930,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105,Z4102⟩,⟨(R u57 Z1239 57),Z2382,Z3427,(R u57 Z1239 57)⟩⟩,⟨⟨Z173,Z1756,(R u36 Z2655 36),Z3868⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R u37 Z1971 37),Z2862,(R Z4033 u20 20)⟩,⟨Z985,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178,Z4129⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3501,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 (R u92 Z1438 92) 96),(R (R Z2483 u80 80) u110 110),Z3608⟩,⟨(R Z401 u80 80),(R u36 Z1819 36),(R u101 (R u85 Z2736 85) 101),Z3950⟩,⟨(R u79 Z765 79),(R u36 Z2024 36),(R u121 Z2936 121),Z4057⟩,⟨(R u85 Z1073 85),(R u37 Z2278 37),(R u128 Z3295 128),Z4149⟩⟩,⟨⟨(R u65 Z67 65),Z1518,Z2590,Z3665⟩,⟨Z495,(R u101 Z1889 101),Z2790,Z3986⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2074 57),(R u121 Z2981 121),Z4089⟩,⟨(R u21 Z1140 21),Z2340,Z3317,Z4165⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R u65 Z1703 65) 101),Z2641,Z3769⟩,⟨(R u79 Z550 79),(R u101 Z1932 101),Z2830,(R Z4020 u20 20)⟩,⟨Z954,Z2158,(R u57 Z3117 57),Z4117⟩,⟨(R u57 Z1251 57),Z2388,Z3447,(R u57 Z1251 57)⟩⟩,⟨⟨Z287,(R Z1761 u100 100),(R u36 Z2664 36),Z3902⟩,⟨(R u79 Z647 79),(R u101 Z1985 101),(R (R Z2885 u64 64) u184 184),Z4039⟩,⟨(R u92 Z1029 92),Z2203,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4133⟩,⟨Z1358,Z2425,Z3517,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1452 21),(R u121 Z2516 121),Z3612⟩,⟨(R (R Z405 u80 80) u88 88),(R u36 Z1831 36),Z2753,Z3954⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u36 Z2030 36),(R u121 Z2940 121),Z4061⟩,⟨(R u21 Z1080 21),(R u37 Z2290 37),(R u128 (R u96 Z3300 96) 128),Z4153⟩⟩,⟨⟨(R u65 Z71 65),(R Z1524 u32 32),Z2594,Z3697⟩,⟨Z505,(R u101 Z1894 101),Z2797,Z3998⟩,⟨Z903,Z2086,(R u121 Z3028 121),Z4094⟩,⟨(R u21 Z1144 21),Z2344,Z3322,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,(R u36 Z1724 36),Z2645,Z3816⟩,⟨(R u79 Z556 79),(R u101 Z1938 101),Z2839,(R Z4025 u20 20)⟩,⟨Z968,Z2167,(R u121 Z3138 121),Z4121⟩,⟨(R u121 Z1277 121),(R Z2404 u15 15),Z3475,(R u121 Z1277 121)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1773 36),Z2678,Z3909⟩,⟨(R u79 Z657 79),(R u101 Z1995 101),(R u57 Z2924 57),Z4043⟩,⟨(R u21 Z1046 21),Z2218,Z3227,Z4137⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2429,Z3524,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1462 21),Z2557,Z3639⟩,⟨(R (R Z429 u10 10) u137 137),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2767,Z3958⟩,⟨(R u12 Z790 12),Z2051,(R u121 Z2945 121),Z4081⟩,⟨(R u85 Z1108 85),(R u101 Z2317 101),(R u128 Z3304 128),Z4157⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1577 u15 15) u32 32),(R (R Z2615 u59 59) u179 179),Z3742⟩,⟨(R u12 Z515 12),(R u101 (R Z1904 u69 69) 101),Z2811,Z4007⟩,⟨Z924,(R u121 Z2102 121),(R u121 Z3039 121),Z4098⟩,⟨(R u85 Z1171 85),Z2349,Z3327,(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u36 Z1728 36),Z2649,Z3823⟩,⟨(R u12 Z570 12),(R u37 Z1960 37),Z2855,(R Z4029 u20 20)⟩,⟨Z979,Z2181,Z3155,Z4125⟩,⟨Z1293,(R u79 Z2412 79),Z3495,Z1293⟩⟩,⟨⟨(R u79 Z335 79),Z1785,(R Z2694 u100 100),Z3915⟩,⟨Z687,(R u101 Z2000 101),(R u57 Z2928 57),Z4047⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2222,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4141⟩,⟨(R u92 Z1422 92),Z2444,Z3547,(R u92 Z1422 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
