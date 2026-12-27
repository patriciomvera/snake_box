import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2742806 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 15504023779) (lf 3514795)) (node (lf 86321394720901) (lf 35738222026781) (lf 132507057627309) (lf 125354526933016)) (node (lf 13745439023113) (lf 180325276237832) (lf 1139548160517701820) (lf 138549740404776)) (node (lf 99517145063557) (lf 1728659) (lf 3162411) (lf 16644833376))) (node (node (lf 4630585349) (lf 62125695639569) (lf 1612349146651181126) (lf 3211631)) (node (lf 7674638256168252850316) (lf 139100905971869) (lf 1080995317913796814) (lf 123155772080156)) (node (lf 119857237680274) (lf 7315497029) (lf 3187075) (lf 1597494)) (node (lf 56628540137479) (lf 1843415) (lf 3424567) (lf 2031851))) (node (node (lf 2617434119) (lf 98968060313746) (lf 132506789404841) (lf 3219847)) (node (lf 29139004465171) (lf 1614019) (lf 1007667) (lf 1335363)) (node (lf 1319063) (lf 14027448463) (lf 3358995) (lf 876608)) (node (lf 101716168335497) (lf 1810525) (lf 3227973) (lf 101716168335497))) (node (node (lf 22541666164741) (lf 170427993702422) (lf 1941613) (lf 117657408552976)) (node (lf 10537312389) (lf 5839052807) (lf 2056315) (lf 2031779)) (node (lf 1466531) (lf 132506252353743) (lf 3490077) (lf 2031811)) (node (lf 4094042157) (lf 16980353229) (lf 3408215) (lf 4094042157)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 1603340847750594628) (lf 3391845)) (node (lf 112710479126669) (lf 35738221977645) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 153933305790472) (lf 1679555) (lf 17181917422) (lf 13087703092)) (node (lf 125906229502117) (lf 1810643) (lf 3309867) (lf 15772450916))) (node (node (lf 9463472261) (lf 132503030833321) (lf 128108608413863) (lf 3375473)) (node (lf 1543675923) (lf 138551150149788) (lf 13577312605488510795824) (lf 15771861020)) (node (lf 10478164998020038606868) (lf 14027432077) (lf 3252619) (lf 15435874358)) (node (lf 127004935774343) (lf 16711868569) (lf 3359035) (lf 138554572243056))) (node (node (lf 11208302727) (lf 1387141674136125460) (lf 136904835899561) (lf 3441021)) (node (lf 29139004465157) (lf 1613893) (lf 1666398938913718322) (lf 15033172003)) (node (lf 10805813393) (lf 1712209) (lf 3293461) (lf 16912449600)) (node (lf 8560118005452542083208) (lf 68725987057741) (lf 3424585) (lf 8560118005452542083208))) (node (node (lf 2751602697) (lf 101716973658265) (lf 68727060930637) (lf 138548129792016)) (node (lf 30238247673875) (lf 127008023109831) (lf 16980599003) (lf 11274731560)) (node (lf 55528357437477) (lf 123709085556881) (lf 3309861) (lf 125358687682646)) (node (lf 7315234853) (lf 9298167940976811278492) (lf 3539287) (lf 7315234853)))) (node (node (node (lf 1335431) (lf 35737416622097) (lf 130307497435301) (lf 3539301)) (node (lf 918828892453707908) (lf 68723839311917) (lf 62129856897103) (lf 10940022812)) (node (lf 6789122479188201341064) (lf 1794255) (lf 17249018097) (lf 126455917625396)) (node (lf 1368103) (lf 1613973) (lf 3375413) (lf 15435915366))) (node (node (lf 11074117765) (lf 131953275011240) (lf 1071984270166999206) (lf 3482023)) (node (lf 10403094675) (lf 175926223011888) (lf 141303419347121) (lf 11274616867)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 3350935) (lf 2031670)) (node (lf 1384489) (lf 136354475983000) (lf 3375425) (lf 1384489))) (node (node (lf 13356032135) (lf 103916265447589) (lf 893035) (lf 3383707)) (node (lf 99516339626131) (lf 15369609413) (lf 1859795) (lf 15435874339)) (node (lf 88521223381137) (lf 6510223437) (lf 3424537) (lf 15033983072)) (node (lf 876589) (lf 12839492372788972978204) (lf 3162443) (lf 876589))) (node (node (lf 92918464454791) (lf 101716906541208) (lf 68726792233005) (lf 92369177608216)) (node (lf 47832447000599) (lf 1035941177349128326) (lf 68726792364093) (lf 117659019165736)) (node (lf 55528894341157) (lf 1080987069898670224) (lf 3309863) (lf 131955757547606)) (node (lf 12685025453) (lf 192420575363150) (lf 3211615) (lf 12685025453)))) (node (node (node (lf 873787397950718084) (lf 35737416605713) (lf 1062975421309026468) (lf 3457383)) (node (lf 10035389090457605734408) (lf 68723570745373) (lf 16175194343) (lf 10469507100)) (node (lf 1270064576834265106) (lf 1053962173398220994) (lf 141304224686305) (lf 16644472884)) (node (lf 56628540153895) (lf 5839151127) (lf 3506485) (lf 138553901154406))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 132506789404901) (lf 3391859)) (node (lf 7748434236364146507923) (lf 565315) (lf 9445818464106941382832) (lf 442403)) (node (lf 8117414157133615890572) (lf 647239) (lf 3547567) (lf 14362001472)) (node (lf 1333091880732491784) (lf 745499) (lf 3506497) (lf 1333091880732491784))) (node (node (lf 22541666164743) (lf 828761849185206420) (lf 1941739) (lf 98965710602256)) (node (lf 10537345173) (lf 1630279) (lf 17249018089) (lf 1925283)) (node (lf 417827) (lf 7584096337) (lf 3244315) (lf 1597547)) (node (lf 1925293) (lf 15101305037) (lf 3293515) (lf 1925293))) (node (node (lf 92919001325701) (lf 8254873627) (lf 132507057823949) (lf 10201096216)) (node (lf 10268893319) (lf 5436383241) (lf 1711436585126035516) (lf 11275165736)) (node (lf 88255274414891845003001860) (lf 5839151123) (lf 3424553) (lf 126458870415456)) (node (lf 11611185293) (lf 1153045214430625952) (lf 3408225) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 8707709976289488437388) (lf 8634112179769926238370) (lf 3539297)) (node (lf 95117487743109) (lf 68723839311931) (lf 139104127590605) (lf 126454038577176)) (node (lf 1261021641035644936) (lf 180325276221448) (lf 1153060608667254972) (lf 12080037940)) (node (lf 125906229469349) (lf 14698602707) (lf 3195179) (lf 138553498501216))) (node (node (lf 2483200005) (lf 62126769446929) (lf 1612349146651181094) (lf 3285391)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 1974385) (lf 125354795368476)) (node (lf 1286173) (lf 7315628109) (lf 3195139) (lf 14362001462)) (node (lf 88858040197222780681601030) (lf 2040023) (lf 3473719) (lf 16912449643))) (node (node (lf 4764917767) (lf 1482805) (lf 136904835915945) (lf 3375485)) (node (lf 15944596496389) (lf 1630403) (lf 811091) (lf 1597603)) (node (lf 1237135) (lf 16040714439) (lf 3178773) (lf 1925184)) (node (lf 6789194545579406164104) (lf 68725987057755) (lf 3342661) (lf 6789194545579406164104))) (node (node (lf 1677795333) (lf 1396146124410372118) (lf 68727060930661) (lf 123154966773776)) (node (lf 12147990677) (lf 6912794631) (lf 8389615707) (lf 16912449571)) (node (lf 1859747) (lf 123709085573265) (lf 3522845) (lf 16912449603)) (node (lf 3288702989) (lf 14832738461) (lf 3424599) (lf 3288702989)))) (node (node (node (lf 1335429) (lf 1450033) (lf 1603340847750594596) (lf 3424613)) (node (lf 112711552868493) (lf 35738221977629) (lf 9298240007368015970476) (lf 16644243480)) (node (lf 153933305774088) (lf 1794253) (lf 17249050873) (lf 117659824472116)) (node (lf 125906229436549) (lf 1728709) (lf 3326251) (lf 131956697071716))) (node (node (lf 11074084997) (lf 132503030833297) (lf 127008828350631) (lf 3408241)) (node (lf 1812111379) (lf 138551150084252) (lf 13577312605488510795824) (lf 131951865233436)) (node (lf 10478164998020038606860) (lf 15906480325) (lf 3260675) (lf 876598)) (node (lf 92370185240710) (lf 2040033) (lf 3473723) (lf 16913465468))) (node (node (lf 13355786375) (lf 1387137825643986964) (lf 136905372803241) (lf 3473789)) (node (lf 10182728842672787832836) (lf 6778626117) (lf 2056419) (lf 15033720928)) (node (lf 15100813469) (lf 6510223439) (lf 3326229) (lf 14362001475)) (node (lf 8560118009301034123400) (lf 53332555702301) (lf 3457353) (lf 8560118009301034123400))) (node (node (lf 2751668233) (lf 136901614280873) (lf 68727060930605) (lf 85772107743256)) (node (lf 47830433718291) (lf 118211393151111) (lf 2056411) (lf 11274813480)) (node (lf 29139809902597) (lf 132505178579089) (lf 3326245) (lf 126458199326806)) (node (lf 7315365933) (lf 6510305367) (lf 3178845) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 62126769446959) (lf 1062977070778040516) (lf 3359079)) (node (lf 9731956871) (lf 68723839311901) (lf 62129856897071) (lf 92369446043676)) (node (lf 1269787) (lf 1925327) (lf 17249018081) (lf 12080472116)) (node (lf 30239724216359) (lf 120960373522580) (lf 3391797) (lf 15772467302))) (node (node (lf 13221601413) (lf 1466419) (lf 1044962122311188646) (lf 3506545)) (node (lf 12013707411) (lf 21475369008) (lf 141303419314385) (lf 11275624488)) (node (lf 8117288054694580748428) (lf 8707854109071898083468) (lf 3416479) (lf 16912449590)) (node (lf 1333091880732508196) (lf 1794139) (lf 3408193) (lf 1333091880732508196))) (node (node (lf 7305658333200028598407) (lf 101716973625493) (lf 909419) (lf 83572547584016)) (node (lf 10537312403) (lf 13758931077) (lf 1859763) (lf 15436374118)) (node (lf 123705863938193) (lf 7583965261) (lf 3473689) (lf 15302418532)) (node (lf 876591) (lf 16980353243) (lf 3195211) (lf 876591))) (node (node (lf 92919001325703) (lf 136351858458776) (lf 110016382146554406048989228) (lf 98966247473176)) (node (lf 47832446984211) (lf 1035945575395639430) (lf 1711436586065690716) (lf 123156577386536)) (node (lf 55528894275589) (lf 1080987069898653840) (lf 3326247) (lf 16644751446)) (node (lf 11879686285) (lf 1843297) (lf 3293535) (lf 11879686285)))) (node (node (node (lf 872488965) (lf 62126769446957) (lf 1062977070777794724) (lf 3506535)) (node (lf 6493974569610265067656) (lf 95507501207548606221221916) (lf 132507192058063) (lf 10469531676)) (node (lf 10537361555) (lf 1679437) (lf 141303956250849) (lf 138550545711156)) (node (lf 56627600613383) (lf 5839052823) (lf 3522869) (lf 16107044971))) (node (node (lf 1105927) (lf 3959873587) (lf 136904835916005) (lf 3252619)) (node (lf 1220629) (lf 581699) (lf 9445818463007429755056) (lf 1335350)) (node (lf 10805797015) (lf 909391) (lf 3383707) (lf 15033172032)) (node (lf 97318121824421) (lf 8255135771) (lf 3522881) (lf 97318121824421))) (node (node (lf 1677795335) (lf 846776247694688404) (lf 1958123) (lf 9664118800)) (node (lf 10268876933) (lf 5839118407) (lf 17249018041) (lf 16107044899)) (node (lf 811043) (lf 6510223377) (lf 3277083) (lf 16107044931)) (node (lf 15704883362) (lf 16980386013) (lf 3342667) (lf 15704883362))) (node (node (lf 92919001391241) (lf 11585104750433446281242) (lf 132507057823917) (lf 13087473688)) (node (lf 14429642899) (lf 180325276237892) (lf 1153060609606910172) (lf 15771959336)) (node (lf 99517413531813) (lf 12470404365078690807826) (lf 3457321) (lf 15033262176)) (node (lf 15906218149) (lf 1859683) (lf 3440993) (lf 15906218149))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 1876069) (lf 3309923)) (node (lf 112709673787525) (lf 68723570860085) (lf 139104127590573) (lf 10201423896)) (node (lf 153933305790484) (lf 12175328519692063703106) (lf 17249034479) (lf 12080119860)) (node (lf 125905424130181) (lf 14430134419) (lf 3244331) (lf 126459138850916))) (node (node (lf 4630683653) (lf 91880723694654925561987088) (lf 1612345298024710182) (lf 3309935)) (node (lf 7674638256168252833928) (lf 103915929829532) (lf 1657386792662171728) (lf 126454307012636)) (node (lf 51129237020685) (lf 14027432133) (lf 3219847) (lf 15033172022)) (node (lf 88859811084653856798556166) (lf 1761433) (lf 3506487) (lf 16913358972))) (node (node (lf 4765048839) (lf 33538661720085) (lf 136905372803301) (lf 3391869)) (node (lf 29139004497941) (lf 1728707) (lf 811059) (lf 14362001443)) (node (lf 87971266216078) (lf 13893165199) (lf 3227925) (lf 16107044928)) (node (lf 8560118009301034123428) (lf 53332555816989) (lf 3375433) (lf 8560118009301034123428))) (node (node (lf 2751537157) (lf 170427993604118) (lf 62129722662989) (lf 125353990062096)) (node (lf 12147925125) (lf 56630687948871) (lf 8389615675) (lf 16912769148)) (node (lf 1351717) (lf 132505178595473) (lf 3178789) (lf 16913031292)) (node (lf 7315267629) (lf 16980353181) (lf 3473751) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 35737416622121) (lf 1603336999258325028) (lf 3457381)) (node (lf 95118293049477) (lf 68723839311925) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 10268893321) (lf 1925325) (lf 17249050865) (lf 123157382692916)) (node (lf 6641602578041397330052) (lf 1810629) (lf 3391789) (lf 16644866148))) (node (node (lf 13221568645) (lf 132503030800529) (lf 131407143297191) (lf 3441009)) (node (lf 82814444134824463330082835) (lf 175926223011888) (lf 1657386792661942320) (lf 16644276252)) (node (lf 10478164998020038557708) (lf 13758931085) (lf 3293443) (lf 1925174)) (node (lf 126455112851618) (lf 1843353) (lf 3178813) (lf 126455112851618))) (node (node (lf 13355835527) (lf 1387141674136010772) (lf 1117024664621465828) (lf 3506557)) (node (lf 10182836931262867980292) (lf 6778560517) (lf 2056403) (lf 15301640227)) (node (lf 10805780625) (lf 7583965263) (lf 3375385) (lf 14362894422)) (node (lf 8560118009301034107016) (lf 68725987057693) (lf 3490121) (lf 8560118009301034107016))) (node (node (lf 79790579942186610048679940) (lf 136901614280857) (lf 68726792429645) (lf 10200834072)) (node (lf 30238247673863) (lf 127008023044231) (lf 2072701) (lf 11274838056)) (node (lf 55528894308389) (lf 132506252353681) (lf 3211559) (lf 14362173526)) (node (lf 90673421238059478307602444) (lf 6510272591) (lf 3244381) (lf 90673421238059478307602444)))) (node (node (node (lf 1335443) (lf 35737416605737) (lf 1062977070778040484) (lf 3408231)) (node (lf 13892722831) (lf 68723570810925) (lf 13503521126143666798638) (lf 98966515908636)) (node (lf 1270064574820999186) (lf 1794243) (lf 17248952545) (lf 15772057652)) (node (lf 56628003282983) (lf 1761367) (lf 3424565) (lf 131956831289446))) (node (node (lf 11074183301) (lf 3691421747) (lf 1071984270166769830) (lf 3539313)) (node (lf 10403111059) (lf 175926223011888) (lf 9445818464107210014928) (lf 12080021539)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3449251) (lf 548928)) (node (lf 1333088032240467976) (lf 761947) (lf 3440961) (lf 1333088032240467976))) (node (node (lf 1122313) (lf 846777897163571364) (lf 876643) (lf 10939924496)) (node (lf 12147925139) (lf 15369543813) (lf 1728691) (lf 1925155)) (node (lf 303139) (lf 62128917192781) (lf 3490073) (lf 15435874371)) (node (lf 10994736881380318609442) (lf 14832853149) (lf 3244363) (lf 10994736881380318609442))) (node (node (lf 84122371432581) (lf 136351858360472) (lf 110016824868412175078228012) (lf 10200989720)) (node (lf 47832446984199) (lf 5436399685) (lf 1711436586065690684) (lf 125355600674856)) (node (lf 88253503491431971867082756) (lf 1728595) (lf 3375401) (lf 138552827412566)) (node (lf 15906250925) (lf 6510321745) (lf 3318163) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 35737416572945) (lf 1892455) (lf 3539303)) (node (lf 7674566190327676371080) (lf 103915996946589) (lf 16175194319) (lf 13087506460)) (node (lf 14698127515) (lf 5436448837) (lf 1157563659344281824) (lf 524342)) (node (lf 30239724199943) (lf 1540278906820018198) (lf 3359031) (lf 16108052592))) (node (node (lf 2617319431) (lf 3691405331) (lf 128108608659625) (lf 3449251)) (node (lf 15944596496403) (lf 680003) (lf 1007715) (lf 524323)) (node (lf 10805797007) (lf 14027448519) (lf 3211529) (lf 15301640256)) (node (lf 101716168335525) (lf 14832853147) (lf 3547567) (lf 101716168335525))) (node (node (lf 2751537159) (lf 846777897163456660) (lf 1925347) (lf 9664200720)) (node (lf 12147957909) (lf 6912860231) (lf 16712016057) (lf 16107462768)) (node (lf 1351843) (lf 7583965201) (lf 3293467) (lf 16107724912)) (node (lf 1417261) (lf 15101304989) (lf 3342675) (lf 1417261))) (node (node (lf 756688309476966532) (lf 1548349) (lf 139104396091597) (lf 117657945423896)) (node (lf 14429642887) (lf 1477224662940811272) (lf 1153060609606910140) (lf 131952670539816)) (node (lf 95119098552453) (lf 1761491) (lf 3506473) (lf 15772418144)) (node (lf 12684992653) (lf 6913040483) (lf 3473761) (lf 12684992653))))) (node (node (node (node (lf 1106053) (lf 7449485359) (lf 59930162274341) (lf 3375461)) (node (lf 95118293082253) (lf 68723570860061) (lf 130307497500845) (lf 15771828248)) (node (lf 1261021641035644936) (lf 1695949) (lf 2105595) (lf 12080144436)) (node (lf 99517413499013) (lf 14698569875) (lf 3260715) (lf 15301697636))) (node (node (lf 4630814725) (lf 97318390276241) (lf 13208364209366475784230) (lf 3342703)) (node (lf 1204243) (lf 138551150149804) (lf 1657386792662171696) (lf 10469859356)) (node (lf 51131384569877) (lf 15906513101) (lf 3227907) (lf 15301640246)) (node (lf 88859811120685952352403462) (lf 16711950551) (lf 3522871) (lf 16644964464))) (node (node (lf 10134560903) (lf 1387141674136125476) (lf 132506789388457) (lf 3416479)) (node (lf 29138736029701) (lf 1859779) (lf 679987) (lf 14362632278)) (node (lf 10805813401) (lf 1071971074416623758) (lf 3277077) (lf 2031680)) (node (lf 8560081976655523119240) (lf 68725718605853) (lf 3408201) (lf 8560081976655523119240))) (node (node (lf 1677860873) (lf 1396146124410372118) (lf 62129722662957) (lf 16644177936)) (node (lf 1237015) (lf 56630687883271) (lf 2072827) (lf 98967321215016)) (node (lf 29140078370853) (lf 132506252353741) (lf 3227941) (lf 123159664394326)) (node (lf 4094009381) (lf 139103053652125) (lf 3490135) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 62125695688745) (lf 1603340847750348836) (lf 3506533)) (node (lf 112711552966797) (lf 35738221912093) (lf 1957999) (lf 10469269532)) (node (lf 12416393353) (lf 1695939) (lf 17249050849) (lf 125356405981236)) (node (lf 8412490009117514285188) (lf 1810581) (lf 3211569) (lf 138553766936676))) (node (node (lf 10000375941) (lf 97318323159184) (lf 1071984270166999238) (lf 3457393)) (node (lf 10134659219) (lf 21475369020) (lf 1657386792527724592) (lf 138548935098396)) (node (lf 121506572230797) (lf 15906611405) (lf 3326211) (lf 16107044918)) (node (lf 126455045701766) (lf 2039961) (lf 3350935) (lf 126455045701766))) (node (node (lf 11208417415) (lf 101716973740197) (lf 1080992019110461608) (lf 3539325)) (node (lf 10268876947) (lf 11953940561512599404548) (lf 2056371) (lf 15302156388)) (node (lf 15100813457) (lf 62128917192783) (lf 3408153) (lf 15033172035)) (node (lf 385069) (lf 12839366271999406604316) (lf 3539273) (lf 385069))) (node (node (lf 84122371432583) (lf 136901614182553) (lf 68726792429613) (lf 10939990040)) (node (lf 47830433718279) (lf 963883583311200390) (lf 68727732019293) (lf 13087604776)) (node (lf 55528088969221) (lf 1080987069898670284) (lf 3227943) (lf 15772336214)) (node (lf 11879686309) (lf 192420978049102) (lf 3277149) (lf 11879686309)))) (node (node (node (lf 1597587) (lf 62125695672361) (lf 1044961022799544484) (lf 3424615)) (node (lf 13892706439) (lf 68723570810909) (lf 13503516619794991923246) (lf 10469425180)) (node (lf 1270064576834273307) (lf 1925339) (lf 141304224751857) (lf 131953475846196)) (node (lf 30239321546759) (lf 5839151175) (lf 3473717) (lf 16644882534))) (node (node (lf 13221798021) (lf 3959857203) (lf 1071983720075411622) (lf 3359091)) (node (lf 12013756563) (lf 1597507) (lf 9445818464107210014896) (lf 12080930868)) (node (lf 8117414155484147122316) (lf 663631) (lf 3514795) (lf 1597504)) (node (lf 1333091880732508168) (lf 745555) (lf 3473729) (lf 1333091880732508168))) (node (node (lf 1140924423) (lf 846777897163571348) (lf 1007723) (lf 92368640737296)) (node (lf 99516339658901) (lf 1026932878448541828) (lf 137454121795762) (lf 1335403)) (node (lf 319523) (lf 53331750395921) (lf 3522841) (lf 15436636262)) (node (lf 1417379) (lf 139103053766813) (lf 3260747) (lf 1417379))) (node (node (lf 92918464454789) (lf 4094124083) (lf 139104396091621) (lf 10201071640)) (node (lf 10268893331) (lf 4765294601) (lf 1711436586065559612) (lf 126455112319016)) (node (lf 88255274378863047984037892) (lf 6107619411) (lf 3408169) (lf 125359358771296)) (node (lf 12684992677) (lf 193520556802128) (lf 3375457) (lf 12684992677)))) (node (node (node (lf 2483101701) (lf 62126769446953) (lf 61029808136231) (lf 3309933)) (node (lf 7674638247921714299016) (lf 139100905971885) (lf 16040911055) (lf 117658213859356)) (node (lf 120407060603027) (lf 6241755205) (lf 3162371) (lf 548918)) (node (lf 56628540203047) (lf 118211594469526) (lf 3408183) (lf 2031723))) (node (node (lf 4764803079) (lf 12148170899) (lf 136905372803303) (lf 3187075)) (node (lf 29138736029715) (lf 811075) (lf 1007699) (lf 1335360)) (node (lf 1319067) (lf 16040730831) (lf 3457297) (lf 15435874368)) (node (lf 101716705222823) (lf 1126020867820241050) (lf 3178821) (lf 101716705222823))) (node (node (lf 1140924421) (lf 170427993702438) (lf 2056427) (lf 13087408144)) (node (lf 99516339626117) (lf 6912925767) (lf 140754200363192) (lf 2031651)) (node (lf 1368227) (lf 62128917192721) (lf 3391773) (lf 2031683)) (node (lf 3288703013) (lf 123709890863261) (lf 3359063) (lf 3288703013))) (node (node (lf 1155085) (lf 35738222026805) (lf 139104396091565) (lf 123155503644696)) (node (lf 1253401) (lf 180324605132808) (lf 1153060609606779068) (lf 16644374568)) (node (lf 125905692598437) (lf 1794259) (lf 3522857) (lf 131956428636256)) (node (lf 15906349229) (lf 106993846205060452603936802) (lf 3490145) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb607980f50009 0x1ebe2a8863d0bf5 0x1ec606f818104b9 0x18ac3d9c6470c11) (w 0x1ede32885de8f6b 0x15343dcc6510b39 0x1ef608282610f77 0x191c32247bf846a)) (q (w 0x14223e1c5f90f83 0x1edc2a647c5899a 0x1f2611a82608f8f 0x18aa3e5c4e709f5) (w 0x31412447cd8f82 0x1f46263828b0f9f 0x1f4e3a3826f0dd5 0x10823eac50b0f95))) (q (q (w 0x191c2af47d787fa 0x1f6e32385b28fb3 0x142c3a4455f8abe 0x1f7e32085d28fbb) (w 0x17da3f0c4e709fd 0x18dc26447e38ca2 0x9b437f46378a76 0x18f42ca426984d2)) (q (w 0x1f963ee87468b2b 0x1f9e30c86310bc9 0x16e43f4c6010bfd 0x1fb63ed85928fd7) (w 0x9e61dd82790231 0x1c621ddc7d30ced 0x9a613486e704de 0x76a3e9c4e709f9)))) (q (q (q (w 0x5740bd81830f12 0x1fc628787e08fdf 0x1a523f9c7b90b61 0x167412f47f581ba) (w 0xf0423085008fef 0x1fee06e86e68ff3 0x1ff630986510c51 0x140a3ffc0dd0e31)) (q (w 0x1fcc159480188ee 0x158629b85609007 0x1762402c7b5095d 0x75418285890bea) (w 0x35411f8256900f 0x202e06a80189013 0x162e0ea85310b15 0x1fd2406c2a109fd))) (q (q (w 0x7bc0ed47f581b2 0x20463238592901f 0x1d8637087610031 0x137a409c6010b31) (w 0x9ac26f48158a16 0x20663288612902f 0x13a41df481b8c0e 0x16262c481d4903b)) (q (w 0x72a3f8c3db0fe1 0x47c1df481f8352 0xf34096411f870e 0xe1e3f982ae825b) (w 0x208629d859d04c5 0x9242cac5950c91 0x3141e6829709ee 0x209631e86489047))))) (q (q (q (q (w 0x202a413c59509ed 0x1fb4124480b81ca 0x20ae20a87689053 0x20b633a826d0e05) (w 0x20be29d85b1055d 0x118423184150d01 0x1f6e3ed86449063 0x18f42da4833855e)) (q (w 0x6cc15a88358af2 0x20e6195848a906f 0x193a414c8290569 0x209c123483b8a72) (w 0x171416482fa904f 0x178e31e85e2907b 0x17ec41fc63d0b91 0x13d2421c3011083))) (q (q (w 0x97c41885a71076 0x12e414682350d12 0x9ac0df81bd0ce6 0x139c34686750356) (w 0x6440af850909c2 0x211627385089077 0x19da2d0c63d0b41 0x149a41dc4db1076)) (q (w 0x142c288478c76 0x105c0fd848a9093 0x7ec0e6484b8826 0x76a426c48b03ea) (w 0x18f42bc484f853e 0xe4a428c62d0af3 0x211c2ea48538782 0x21561828005108f)))) (q (q (q (w 0x19e433687ad0ce9 0x1674146882e90af 0x135c11f82670ce6 0x20be33a86770322) (w 0x21661fb87c309ed 0x20ba3f1c7e30b39 0x20be26383750a0e 0x9f429d864309e9)) (q (w 0x202c418825d0b3a 0x19d4120818104ce 0x6428384d70356 0xdd40c8815f105e) (w 0xb0c1cc84c7097e 0x19f4215842900a2 0x91a283c6890d1a 0x20f4425482f846a))) (q (q (w 0x5fc0ed48318d0e 0x8d43fb483d8d0e 0x122c0ff825d0ce6 0x6440af883d082a) (w 0xd64418853b0d0e 0xe4433a81ab0d12 0x1440af82d91096 0x20c6343842b0852)) (q (w 0xfac42b88470609 0x20f633c8685073a 0x149429187ad04c9 0x129410984970c42) (w 0x14dc31485a5095e 0x20f42ef85e70a76 0x1a1433682cb059a 0x97a292c3590cf2)))))) (q (q (q (q (q (w 0x16743048409098a 0x17142e3853b0a66 0x118c1ac852505f6 0x182625e840a8a4b) (w 0x1a040c885250ce9 0x19dc34485071062 0x137c28585110d1a 0xc1c19a833d1076)) (q (w 0xb0c1d1867d05de 0x10a4028841d05b2 0xefa283c42b085a 0x97a292c11d07ae) (w 0xa8c0ed47ad846a 0x20c60b6840c8547 0x2e2297c5310a5d 0x12c441c4531847e))) (q (q (w 0x10540e6841703ea 0x179a258c26b0306 0x20e62d285e78c02 0xfda41dc16d0365) (w 0x1fac157483d8f86 0x1c9c231872e908f 0x216e41984f690af 0x92442ec7ed055d)) (q (w 0x21861ac83f690bf 0x12dc19e84810631 0x12d2431c2c30972 0x20aa25cc4b903ea) (w 0x191427a846108c6 0xa3415785b30a66 0x1ce413581bd0e16 0x137c28484e10356)))) (q (q (q (w 0x20ae028815f0746 0x118420a87ad10ad 0x14cc2ce864509ea 0xabc2d885b30a76) (w 0x21c04f4857851a 0xa4c32c869510cb 0x16c408482af00ce 0x9942ce853b0a9a)) (q (w 0x219e42b870301e2 0x42403388650cb9 0x167434c853b0a9a 0x3c411a82651046) (w 0x70443387050e3a 0x6ac13581bd037e 0xcf428484e103b6 0xb0c1778313068a))) (q (q (w 0x128c028819102be 0x10ac26f882b072a 0x1232415c429085a 0x1c5a246c4b50972) (w 0x6fc431874510ae 0x76c26f826b037a 0x64422f84e109d6 0x1424028815f0356)) (q (w 0x6fe0df81aa90af 0x10ac216842910ad 0x13d2415c5071056 0x20e413148578fb6) (w 0x21a610582b490cf 0x15f4435c6010b99 0x21b60db83010afb 0x155a437c21f06b2))))) (q (q (q (q (w 0x149c00245578a72 0x14ec3fb48718a52 0x21ce035886e8fef 0x13ca43ac06b05fd) (w 0x14e42bf43218642 0x169e29c85a68aff 0x1ec443bc23f0031 0xd64180487984ae)) (q (w 0x166a43ec06b10f7 0x21240ea459b8a72 0x21fe42083f69093 0x10222c2c58503a9) (w 0x17541824881897a 0x221614e81da9107 0x21da43cc26b10f2 0x21de12e82570302))) (q (q (w 0x18ba443c7db09f1 0x22262fe862f8c62 0x21ea445c3f7095e 0xbea446c35910fe) (w 0x1ea2420c3f71082 0xefa447c50b0a22 0x42a448c4eb023a 0x191c2a7489380aa)) (q (w 0x1ecc2e348958b26 0x20ee10f883a912f 0x16ec25785390c69 0xae015807c8a73) (w 0x172a03ec1f704ad 0x22662a985cb8c62 0x42a05bc0b70481 0x21cc374489b9132)))) (q (q (q (w 0x16d4159489d8e3a 0x1ac0338656913f 0x1ac44d887a9143 0x228e3d783f69137) (w 0x121420a48a58216 0x1eee3dd8108914f 0x147e290851f0009 0x154c290c6310af5)) (q (w 0x219e433839c8af7 0x76a454c0f1046a 0x21e40d548ab88be 0x3b4084487982be) (w 0x22be31e8550915b 0x22ce08288b18b6a 0xbba0dfc15f037d 0x22de1d188b58586))) (q (q (w 0x42c45cc8950495 0x22f6031810a9177 0x10b442248bf818e 0x230e0a481389183) (w 0xe8c39148c5810e 0x230628588c0918f 0x8fc1c9802d0031 0x7c412c81cd09aa)) (q (w 0x76c405887702f6 0xc44189887907d2 0x9ac1d182ef060e 0x57c028880b0852) (w 0x131c13142ef8586 0xb5420b480b873a 0x21e6263839c90ef 0x16762ce85df1015))))))) (q (q (q (q (q (q (w 0x422405c06b0211 0x232e15a88c99162 0xbbc0d548cd80d6 0x2304028815f07e6) (w 0x2346078859c919f 0x6d2469c0c70215 0xe1c3d648d582da 0x236602888b491af)) (q (w 0x1246dc11b0269 0x17542948527117e 0x17fc1fb83c9060a 0x16e429a85370aa2) (w 0x3ac07782af0b6a 0xa3439586b90e3e 0x149e39783590e66 0x52404382270149))) (q (q (w 0x42402a80670cb6 0x76c2da85350aa2 0xfac293872d055e 0x149e3918733051a) (w 0x13da294c0870141 0x164c32282490982 0x14d62fc85338a66 0x1a5c06283cd07ee)) (q (w 0xba41ac889d0a4e 0x57c16c8335067a 0x1c74146872f0322 0xe8c46c45278e66) (w 0x141c28885270a6f 0xa3446b45279182 0x149c2c9c1910aa3 0x155440982488bab)))) (q (q (q (w 0x20420a82d68bff 0xe4c051809d0376 0x136c1e08149109a 0x19c1fb87010cd2) (w 0xd1419e835910e6 0x1543578537060e 0x41408487d10176 0x14ec2a685910bee)) (q (w 0x22a407883750b3a 0x223c25183a30eea 0xb6416185d50f4a 0x141c21584290322) (w 0x21520ddc5271182 0xfdc063805b0792 0x17dc1ac81050212 0xfb42ce853b0a9a))) (q (q (w 0x22a407883eb06f2 0x1af4283819105b2 0x23043a487410e6a 0x14ec1d187388a77) (w 0x149c0dd85110e8a 0x149e44c81088377 0x2e229dc06b11a9 0x21c0ed45d58236)) (q (w 0xf3434a8149013a 0x196438b835907ee 0x42402a80670a22 0x1674328854d0bee) (w 0x1c2c38d870301e2 0xb640af81910376 0xc4c46788c10a0e 0x6ee1748345067a))))) (q (q (q (q (w 0x1abc03388650cd1 0x7043a487d10212 0x76c0d5854d0b22 0x3c4454859d0ca2) (w 0x57c0c88733037e 0x20ac26f871b0eea 0xcf41a282e90376 0x10a402882d90626)) (q (w 0x22dc46788c10a0e 0xfda0ddc3af00a2 0x141e15981c18fd6 0x4d2322c6510ae9) (w 0x2c40a24135823a 0x196642e82468163 0x13d2409c46309e5 0x17c2415c46b052a))) (q (q (w 0x1f7e1f883050fbe 0x1a62426c21d0569 0x9bc0d54855852e 0x2196028815f09be) (w 0x1440d5c15f0355 0x118c20a877690e7 0x194432184f508c2 0x1cec078828d0b3a)) (q (w 0x19fc39287670e1a 0x22de16c83ab113b 0x1e0a45fc3ab0efd 0x22fc45b88c18756) (w 0x13ac27388ab10c6 0x57c0c8845f09c2 0xacc3f9826489c3 0x6fc27085088fe7)))) (q (q (q (w 0x21cc0de881700a2 0x10a4215842d0376 0x219421484df0746 0xcac20a41bd8852) (w 0x19444688724837f 0x1d9c03581b70aea 0x87c16c819105d2 0x19fc39d85110efe)) (q (w 0x6ec0de8513075e 0x138645982b4885b 0xad2216c42d0a6d 0x59444e45378526) (w 0x8d44548247097e 0x164439d870d051a 0x19fc078859d0ca2 0xebc17787250ece))) (q (q (w 0x10ac21482d90322 0x142c3c185110efe 0x6f4289842d0de6 0x181a0dec3a30376) (w 0x131420542ef8ca2 0x42a215c24b0853 0x10b603581b70af6 0x10822cec06b036d)) (q (w 0xc023c1c39d0986 0x1004219486586ba 0x209430548738876 0xc0444c8102904b) (w 0x226644b82fe8207 0x18b244ec4c30849 0x185c25388a98c7a 0x18f430546178846)))))) (q (q (q (q (q (w 0x18f6300860e8c17 0x1862459c46109f9 0x191430946198c62 0x191623184f48c27) (w 0x103a45bc2d9086d 0x18c430648cf85f2 0x234606e82568c1b 0x12bc2e4c8a90b91)) (q (w 0x1a41ae88a98606 0x227644e839c91af 0x1dc227ec47709f9 0xbbc2ef48d985be) (w 0x18042e6830085df 0x177e26982548b9b 0xc0a46ec2c90605 0x134c12c48df86ba))) (q (q (w 0x14be297800491c3 0x962471c3fd0845 0x16f42dd407d80fa 0x23961ae84ae8b77) (w 0x1092473c0310271 0xd1a474c2df07fa 0x18f42aa48eb812a 0x23b6200842e8c7b)) (q (w 0x118c158c8870561 0x23be2dd82b2910f 0x57401881f9031d 0x6b60af81ac8063) (w 0x1282120c1610481 0xb0c17844a188b6 0x100e163840285e3 0x6ba16bc2c105ad)))) (q (q (q (w 0xb0c17941af82be 0x122622c848885e7 0x63a245c4590915 0x5740c6418f82ba) (w 0x203e0ae880e831b 0x11ca23ac45108e9 0x55c0d1447388a2 0x69e0ab81a68347)) (q (w 0xdea0d2c1570349 0xae4167437b857a 0x5d60aa8174859f 0x125a24ac4530929) (w 0x11541ff449788a6 0x5de0aa817687ff 0x218a0bcc15502f1 0x88446b486383b2))) (q (q (w 0x14b629680048443 0x12291c5230009 0x150405640058a56 0x14ae2c081d4815b) (w 0x7522a0c58303a9 0x16340f641d58b0e 0x16062d4827a83db 0xc1213dc5ab04f5)) (q (w 0x174c18245838ba2 0x16362eb83048b0f 0xc122d4c5d90609 0x17741bd43058bb6) (w 0xffe30283fe86f7 0x2b2264c6390991 0x19442c040ad8ca2 0x7b632381ec8b03))))) (q (q (q (q (w 0x14fa264c6470991 0x18042aa453f8c62 0x158e2de85628aab 0x160a295c63f0a55) (w 0x190429145838c7e 0x150632085408a47 0x15122c3c6410b0d 0x18ec2b345458c76)) (q (w 0x15be31d856e8acf 0x122d5c63b0b81 0x188c0ea40058c46 0x1636311858c83ab) (w 0x15722a4c5f50a91 0x17d42f9455d8bea 0x14b62fa852c8b7b 0x15aa2d4c5f50b51))) (q (q (w 0x16bc2b9456b8b5e 0x152e2d7854a8ae7 0x62187c30f0031 0xb0400c42c5858a) (w 0x16be3ac80188583 0x6215bc2b70031 0xb1c00c42c38586 0xc261848018858f)) (q (w 0x6218ac3150031 0x1d4c00c45c18dde 0x174e39b80188ba3 0x622ebc7650031) (w 0x1d3400c45d98eba 0x177639080188bb7 0x622f9c7570031 0x1d4400c45f58cf6)))) (q (q (q (w 0x181638480188c03 0x62311c65f0031 0x5c18c40198d3a 0x18c63618318802f) (w 0xc62006c00d0631 0x1b6431840138026 0x100e0b184028633 0x16ba05bc161016d)) (q (w 0x1b0415b45af8dae 0xb1e0b182c6856f 0x17021ffc15b07fd 0x1b3c2e845c18d66) (w 0x174e35f85d28ba3 0x17622ebc6e50bad 0x1b1c2ed45d98dba 0x177635d85dc8bb7))) (q (q (w 0x17d22f9c6d30be5 0x1b2c30045f58cde 0x181635b86048c03 0x62311c6550c45) (w 0x112425840198d22 0x10ae0b6842a8963 0x1274009800d0589 0x2122318c3810f8a)) (q (w 0x1d8231cc239046e 0x1e840068013002e 0x182c21482468c77 0x13d432786490b36) (w 0x13fa305c16d08c6 0x1906244863f83fe 0x191e111846311c9 0x1a52328c2df0e21)))))))) (q (q (q (q (q (q (q (w 0x13ea32ac28d0526 0x183420546418c82 0x182c12384bd0b2e 0x182c260846302da) (w 0x18bc1ac84ae8c17 0x87c23182b50b6e 0x19ee01881388cbf 0x1f0420584bd09e5)) (q (w 0xd64181469d8f66 0x1b6643f83028d87 0x180c203857f0371 0x87c43086d91116) (w 0x2122377c35900d6 0x63a384c1950336 0x95412b803503f6 0xd628184ff099e))) (q (q (w 0xc12390c0e910e1 0x12921a7c34f06aa 0x30c085473788ca 0x1d460cc88e28e9b) (w 0x1d4e1fb87f9095d 0xad23abc48f0a11 0x114c2534759843e 0x5540d944a788a2)) (q (w 0xe0c292475d82ae 0x155c31a438389d2 0xe1407d80b88a4b 0x2e6068811b047e) (w 0x3462d4861f08e9 0x3a41c2c23d04c1 0x1d96263826088eb 0x1a623e2c0050a8d)))) (q (q (q (w 0x4123fcc65d0292 0x1092424c0e9017a 0xcbc27f487f8332 0x17262e48302865f) (w 0x1d4a46bc8ef0e8d 0xd6446b86030c6a 0x2f429648d789ce 0x4c00b85d291cb)) (q (w 0x101c25748f1801a 0x1ac1ac83030372 0x20fc317878d11e7 0xad42da85b70af2) (w 0x235e46b827d0e8e 0x26a47ac19704c5 0x3b439048f7810e 0x23e610f87468e43))) (q (q (w 0x13d43d148d791ae 0xa6a47dc45108ae 0xcc16b429b8b5a 0x38c09c8393065a) (w 0x13dc27187de8067 0x23f627284f68b5b 0x1d8247fc3591115 0x23fa480c0fb01fa)) (q (w 0x235c3d5878d08c6 0xd6445448ff91f2 0x38c1c982c900d6 0xf041e686ad06fa) (w 0x1eac23188f911fe 0x22a646b878d0ee6 0x103a46bc27504b9 0x1434422440f804a))))) (q (q (q (q (w 0x23fe012810a91f3 0x240e15d82b910e9 0x992482c4550815 0x5540da4907840a) (w 0x78427c490982ae 0x23f614188fc9217 0x11b418e888109e5 0x1f163e280cc921b)) (q (w 0x238a487c0430849 0x1082488c207040a 0x23fa489c3390676 0x10448748ff80c2) (w 0x245603581b4921f 0xf42207c16f081d 0x163443885ef017a 0x133c27f49179106))) (q (q (w 0xed43ef491984b6 0x24761be83929237 0xc0248fc27d055d 0x1144482492180d6) (w 0x11bc0f084f4920b 0x249644084f49247 0xb02493c0a90f89 0x13c41574929806e)) (q (w 0x11bc30489229257 0x22b602c88ac88df 0x3400b80130ba1 0x242e0f2890a9247) (w 0x24b60b780610371 0x4240858041124d 0x6e2497c75d036e 0xe4a498c10b0af6)))) (q (q (q (w 0x235a499c37d01c6 0x574494467b8cf6 0x15fc496892e9253 0x1d0c478492d8aae) (w 0x24be23f87d291e3 0x8ac0ed429f853e 0x51409780a0926b 0x3f4049801306ca)) (q (w 0x2541b280a0825f 0x24e628687e0926f 0x24ee2d4861f08e5 0x24e249ec7af0211) (w 0x8542c4493f909e 0x143414f4941841a 0x3400985da9287 0x3324a2c76f002e))) (q (q (w 0x42408588ff0152 0x90c091806b0db2 0x25042a486030aae 0xfdc2fc87c111fa) (w 0xaba2a4c6df0f3e 0x251e35688ff8526 0x25261598835036d 0x42c493892b081d)) (q (w 0x155c3d988ad0212 0xc0c2e785c70b76 0x1ab449982c900d6 0x90c1e083cd07ea) (w 0x4a2207c75f0dbe 0x157429681190186 0x23f427b894109c6 0x158c3e088ad1092)))))) (q (q (q (q (q (w 0xa4c30185f90aae 0xfdc2a486ad0233 0x15263af879f0dbe 0x2922b1c5bb055d) (w 0xf8c09780310056 0x524071867b11ae 0x9f414986ad0057 0x1f7c1d984e310b6)) (q (w 0x15241a4833706a2 0x1e7c105821d0cce 0x22a43d3875f0f42 0x1cc420780ff0362) (w 0xc63c687730e8e 0x1ecc3e0890d0b59 0x4be19b82b50b66 0xaa2a4c8ef0c05))) (q (q (w 0x1ab43ef83b3126a 0x4bc333827d0526 0xd2419b835106b6 0x1b8420780310a0e) (w 0x1dcc3af87a10f3e 0x1d1c3c688a90f4e 0xae07f81b10e62 0xe7a018c2930d59)) (q (w 0x210c1fb412f86fa 0xa7e14f81da8767 0x103e3d086e10a1a 0x16d415745ad8f56) (w 0x16b43d3467b915e 0x42a015c02b1152 0xf5c31d45ad9162 0x1fa41fb43d787ce)))) (q (q (q (w 0x210e30981b687cf 0x21262a985cb0605 0x18ea454c2cd05fd 0x1eec13248ad87c2) (w 0x22c61d1802a8f77 0xbfa31ec63d0215 0x3416b48d78592 0x14242658430921b)) (q (w 0x24ae21f85110932 0x252e28484cb085d 0x10fc49584990376 0x169c30e492b8a22) (w 0x8cc471825f129b 0x238e28484d7091e 0x253e1e6829310b5 0xfc242bc857055d))) (q (q (w 0x1fdc2ba43f1876a 0x664421842492a3 0x142c3e9484387fa 0x15ee2bd810892a7) (w 0x118c2574955836e 0x20fc31788f292af 0x23ce2da85b70af2 0xfda4acc33d06dd)) (q (w 0x57412a435786ae 0x39400c425582c2 0xa4c32f495b81c6 0x5c00985d88cbf) (w 0x1ee4130495d8f3a 0xabc260895f8b62 0x258e27184f292c3 0xac6148846b0561))))) (q (q (q (q (w 0x10ca4adc0d512b5 0x22bc44f49658356 0x100e22e840292cf 0x22ca197c32f12a5) (w 0x127424648b384fa 0xf8c1ea894506ca 0x2214019448d8ede 0x22409c49698292)) (q (w 0x524442863112d7 0x12344b4837f01c6 0x23ba246c6c70ede 0x1f7a08cc6030232) (w 0x4641fb834b06a2 0xa4c1e6885b09c6 0x18c61e187de8233 0x210c28382dd0792))) (q (q (w 0x1234330835b043a 0x1b143ba81190d3e 0x1c8c035876d0e96 0x22c43b4802b0a22) (w 0x238c1c4893e891b 0xf843e5438989ce 0xe24246447d88fa 0x24ac3b584030332)) (q (w 0x1b1c3b785110e46 0x22c401587690e72 0x87c47982b28713 0x1ce41c4848d8ee2) (w 0x12321c4c8b10ed2 0x1354471448d8a22 0x38c4428257099e 0x664363876f09ba)))) (q (q (q (w 0x46434f843f0ed6 0x1d2c36287750e46 0x100c39c848d0eda 0x1da41c4802b087e) (w 0x1b1c3b7829f1162 0x22c43b48739091a 0x24b431a41198056 0x1ac231865f095e)) (q (w 0x1dd214fc21f06b2 0xad413e829f0fc2 0x87c37788f30782 0x90c24681190ee2) (w 0x1da439c874b0056 0x24c04d402b9162 0xa7e02d81088233 0xe26165846d0811))) (q (q (w 0xbea246c32b05ad 0x97a32fc2bb0572 0x68413146ef833e 0x16242c2852d0e42) (w 0x125631084948fc3 0x216e05180290141 0x5d210cc2190569 0x6f4218417583d2)) (q (w 0x13d2458c42f037b 0x10441c948e3851a 0x28c014809091e7 0x146427d40298142) (w 0x24fe23b84fa925b 0x17261ae85c90c8d 0x25a614684631249 0x222a4b6c35f095d))))))) (q (q (q (q (q (q (w 0x10824b7c22306be 0xfda4b8c49105ba 0x13e2444c4ad1112 0x20f427c4825904a) (w 0x25ce04380a4907b 0xe4a4bac4850a01 0x62420a497786fe 0x6ec218497988f6)) (q (w 0x100420a41bb885e 0x25f622284de92f7 0x1004209497f8a22 0x260e23089818876) (w 0x6ea4bec51712f9 0x137a4c2c43b0802 0x1f9c21249878876 0x1edc40c87829313))) (q (q (w 0x262e1fe840a8f07 0x11a443087c309f1 0x242c15a498d8792 0x55c0ac825e9217) (w 0x2646078839c931f 0x182a4c9c40109ad 0x8fc4944995851a 0x4124cbc25d04ae)) (q (w 0x265c1c94999818a 0x266e1198260932f 0x112c3aa887f0dd9 0xbec1ac875b087e) (w 0x172c15f82b90576 0xebc33c42b98c32 0x267e1b683f8933b 0x14024d0c4990a11)))) (q (q (q (w 0xe8c3a549a387ca 0xe743e38104934b 0x269e1d7875e8f8f 0xbfa4afc95f055d) (w 0xcac24449a98b96 0x26b607e839e9357 0x6324d7c4770829 0x94420a49b1890e)) (q (w 0x26d603381089367 0x26424dbc4a10a11 0x267415dc2bd0576 0x267611a8248857b) (w 0x122a4dcc2eb073d 0x100420b49bb8402 0x26fe0ff848a937b 0x1d7a4e0c83f0b69))) (q (q (w 0x1edc15e49c38756 0x1c7c1ac865f0b8a 0x12b215ec9c30e9e 0xaf44d2465f843e) (w 0x271631784aa857b 0x2924e3c28d048d 0x1c1a4e4c36b0112 0x1d6c28888170f92)) (q (w 0x17a42d380f1057a 0x19e415d85e50572 0x1c7c4e1874f075e 0xae448186ec8573) (w 0x1c7c15d85e50b96 0x1d7c4d283af0cf2 0xaee0c1897a8573 0x139c23b850d09f5))))) (q (q (q (q (w 0x1c7e28b84de857b 0x1c7a481c50f0f95 0xe4420b471f887e 0x270e14682ae934b) (w 0x272e19183b50609 0x7dc0c6c0370319 0x13ec26584150826 0x7de28b84771002)) (q (w 0x108421282090345 0x4c00b85f48347 0x14c24e6c687001a 0x2c2298c38101aa) (w 0x7fc0ed40b1815e 0x25724e7c4ff09f6 0x9224aec79d001a 0x4840a246398c72))) (q (q (w 0x3d447a81768243 0x16242c2852d0ace 0x91c0f484f88acf 0x27463e08811052a) (w 0x4424e9c4630815 0x5644e349d5829a 0x19ec08249c782aa 0x27661d186c493af)) (q (w 0x10924edc3af0cd9 0x27760ad815705be 0x1b4421d89d30d99 0x87c3ae49d393ba) (w 0x277e26a82588ebb 0x99a4f0c0f104c5 0x99e474861d0b4e 0x55c26f84430da2)))) (q (q (q (w 0x112426f49e382b2 0x1ae407889e30d9a 0x278e4ed89d904d6 0x229a4f2c0f113b5) (w 0x148448a48a78312 0x55c07882630b46 0x278c358815502b2 0x263a48ac9db0d72)) (q (w 0x1ac48485750f72 0x1ac435c83a90cda 0x1b7c48a86c513c6 0xea428586de8753) (w 0x242628884de8753 0x245607382d9073d 0x274a4c7c51309bd 0x167c2d187b30c32))) (q (q (w 0x98a4e9c15b02aa 0x1ae40ac815713ca 0x274c4edc3a30d8a 0xe8c36283a90dc6) (w 0x276e2d389da93a7 0x10fc36889dd0c3a 0xe8c36289d30db6 0x102c4ed861093a7)) (q (w 0x1b8c0aa815b08c6 0x55c4f0415b8752 0x2384258415782b2 0x42405d805509be) (w 0x55c2d28555020a 0x9ac4e983a90daa 0xe8c36280f10306 0x1b341d7866d0d72)))))) (q (q (q (q (q (w 0xd6425643a982b6 0x1d742bf86350963 0xea435886bd043e 0x277236ac3ab0d92) (w 0x1af43ae85751032 0xe8c36283a90d62 0x26140ad86cc8753 0x1b5424783a90da2)) (q (w 0x205a0adc3ab0d92 0x42403586b10a22 0x3c40ab85a50aaa 0x56c36d83af0cda) (w 0x1ae41d186c513a6 0xea61e683f682b7 0xfda0adc15b0dbd 0xd0c45a46b186b6))) (q (q (w 0x1ad2364c4310d8b 0x204435e815b138e 0x1b4621f89088d9b 0x56c35a89c30d79) (w 0x22c235ec6cd0b66 0x166c12346cd8932 0xcc410084888dab 0x13fc13e82468db7)) (q (w 0x31434783e509ce 0x16944088555020a 0x5640ab80f10b3e 0x1b8c0ad86b502aa) (w 0xebc33686b90d7a 0x1b7c35e86e30a16 0x55e21f86cc82ab 0x55636f815513b1)))) (q (q (q (w 0xffa0acc9a70cf1 0xcc44dd415b857e 0xffe22889ca857f 0x342197c4e7065d) (w 0x77c23740d188a2 0xac610d82b088df 0xdc61b9830706e1 0x7da197c50b065d)) (q (w 0xff441841f7888a 0x55406188e486e7 0x246426688f28cdb 0xa841f284ff0a06) (w 0xdc246467981c6 0x246428184cd0726 0xf9407182a1101a 0x6642d387ac806f))) (q (q (w 0x24444a881b28d1f 0x2a429646b58332 0x10341318025121e 0x20443d987b90496) (w 0xae411a85770aea 0x5540cc816d07fa 0x184417b840c8d73 0x1ae4347c1b50d1e)) (q (w 0xff40cc84250b12 0x114c0b682350d6a 0x109235ac1550ea2 0x1a3e1fe81990d1e) (w 0x267a35cc1730495 0x100c26b46bd8a2a 0xf841e988f08d9b 0xde4075839c8dbf))))) (q (q (q (q (w 0x118c41e46e385be 0xb7c210475186b2 0x41a406c3fd0ebb 0x1e24491483181e2) (w 0x218434e85f891cb 0x17c41f748f188c6 0xb7c1ce43ef8b0e 0x3cc11e82628be3)) (q (w 0x23ce1048496847b 0x1912488c50509ad 0xebc3c046098c12 0x2096412898a9233) (w 0xfe2491c50b1089 0x12b21efc36707be 0x10aa4a8c2050412 0x794068442b8f66))) (q (q (w 0xe4a4cfc4a5095a 0x55438444d189a2 0x147e0aa851e8e13 0x148a002c1550009) (w 0x554297452382aa 0x21c60aa88708a5f 0x1622296c1550a59 0x5542c5458982aa)) (q (w 0x16160aa85848b17 0x1502295c1550a55 0x5540ea454182aa 0x201e0aa880683ab) (w 0x245a4a0c1551281 0x5543e2491782aa 0x249e0aa89268f8b 0x1f82390c1550e41)))) (q (q (q (w 0x55431c47e182aa 0x5560aa85668c73 0x159e34583a50ee5 0x269e1d183af0cf9) (w 0xb2c20449bb8ace 0xebc34449c7900e 0x14b42b881a49397 0x16362c685ee93a7)) (q (w 0x15a22f7c52d0b11 0x1cca0bbc1770a5a 0x4c30049d99246 0x18063be8017001a) (w 0x27324edc52f0609 0x7fc09c49dd87a6 0x226420442018402 0x160c2f583ce9133))) (q (q (w 0x92401181768bd7 0xcdc2524177848e 0xfb41f5888293c3 0x22de0c888b693c7) (w 0x279611a80f104c1 0x6e24f3c285100d 0x10e421849e98afa 0x10c4028842e93d7)) (q (w 0x26b24f6c45d08b6 0x66413349ad85da 0x27c60cc87ac93df 0x1e824f9c3a31289) (w 0x11ac40349f589b2 0x27e61d5877c93ef 0x27ca4fdc4c50eb9 0xc5e1868313062e))))))))) (q (q (q (q (q (q (q (q (w 0xbea4f9c06b0371 0xb243b789fd85be 0x116422484130746 0x1ac46e49ff88ba) (w 0x98c263899091bb 0x10540c684129403 0x63622e845903b2 0x280e04082d50071)) (q (w 0x12d2502c2d50831 0x6ec3be851b06da 0x1e8422e845908b6 0x8be0ec8231045e) (w 0x8c4117843f0f41 0x110c3d0422f83b2 0xdb40dd87a086db 0x1df4117845d08b6))) (q (q (w 0x1e243f7841486db 0x264225ac45d08b2 0xe9c45a451b8eca 0x1e8422189ed085e) (w 0x8bc22e831308b6 0x7ac205422f86da 0xf9415241e783ce 0x254c28584fb102e)) (q (w 0x7ae22c845f03b2 0x1dbc34389e50e59 0x16c43dc83a3075e 0x205c38a828d055a) (w 0x7ac3d287430416 0x135442988f08627 0x101416b836d82ca 0x38c3d8825d04ae)))) (q (q (q (w 0x1c54354826b096a 0xc3413e828d0526 0xe9e3a181eb0f4a 0x118c44383f5095d) (w 0x1e241ac89fe8ecb 0x16dc41f862f0eca 0x82c1d382b50b6a 0x1e943a1822f0f26)) (q (w 0xc4c288879d03d6 0x7ae3d089f90f42 0x8be11b82390e11 0x2272189c06b1291) (w 0x14221d3c2e701ea 0x7ac11887a10a22 0x76622d845f03b2 0x7ae22d845f0a11))) (q (q (w 0x18d20ecc1d913ea 0x1c26258823191de 0x201a3b2c58b0c4d 0x91415a47ef8926) (w 0x117422c841490a7 0x227622d8922910f 0x23c621889ed0355 0x1ad244ec89d0f49)) (q (w 0x1ad60b6898b1036 0x206e22e845b11e1 0x182c14a82850d69 0x1ad60c6878908c6) (w 0xc5c1c3c38713c9 0xa3413786870e5a 0x22743a1826b0e2a 0x1bec35a8714862f))))) (q (q (q (q (w 0x1a1c10f83128d6b 0x1e4c0cc86b504da 0x1d0c18b86fb1036 0x76425b879d113a) (w 0x137c396845908b6 0x9b640c875c83b3 0x17c218bc50b03b1 0x12fc2d886b58f6e)) (q (w 0x1dbc0788857055e 0x116c45887930746 0xebc343874308ba 0x764288879d08c6) (w 0x20da40dc3170f4a 0x1bec0b2821f0332 0x206c3c484b5110e 0x117422d88b10f26))) (q (q (w 0x1d0c0ec85110f3a 0xdb412e48378e5a 0xc3407182d704ae 0x144c3be83170f4a) (w 0x764288879d080a 0x8cc4f786fa861b 0x1dbc12b87b101e2 0x1a1c1d180e3061a)) (q (w 0x116c4588793075e 0xa4c354827d08ba 0x1d0c18b87a5106e 0x27a4490430d8e5a) (w 0x1dbc1ac82df00d6 0x87c1d786870746 0x221c37d81650e86 0x1e4c1868789096a)))) (q (q (q (w 0x1e7422e845b1162 0x764289877d0a22 0xdb640d872c861b 0x135c2e782330da9) (w 0x221c1c589ff02ca 0xdb43c48413031a 0xc3438a828d06b2 0x1e943a1845908be)) (q (w 0x116c4588793062e 0x1e74289877d08ba 0x15c20c6c1d90a22 0x632186c1a30a5a) (w 0x186a0c6c1d909b6 0x1ff43ae41d98b9a 0x102444b82fa862f 0xbd617a84a486db))) (q (q (w 0x6360c684d903d5 0x7ae2338465100d 0xad222cc7830a99 0x5b4123445b8b5a) (w 0xad441a81b888bb 0x119e3f4886088bf 0x1022026c04d05e1 0x276a0bac40d02ea)) (q (w 0x8dc12344b5817e 0x16b611d825e8a27 0x17ba2e6c025124d 0x6e2343c0230152) (w 0xfda354c169042a 0x1b561a88303063e 0x21c237dc06b0605 0x14ba0cbc585032e)))))) (q (q (q (q (q (w 0x13d238ac0eb01de 0xab2396c4e5050a 0x12923a1c2910436 0xb8443841e583ca) (w 0x1dbe16582fa8ebb 0x3c401f803d1401 0x15062a0856c807f 0xb2419b833905f5)) (q (w 0x15062a081a48efb 0x19120c6c18d0f41 0x1e260bb858509ca 0xd5a3c9c4bd0845) (w 0x3d443843578792 0x147c2a180ca8f3b 0xe9e0d083a68a87 0x1e8602c80ef020d))) (q (q (w 0x1e9619d83370959 0x69a3d8c4991089 0x69e0da81b9040a 0x1e6a40dc4e509e9) (w 0x88c2574837894a 0xa240b8824c910f 0x2276141881a912f 0x23c600e80230371)) (q (w 0x248622b84550c6d 0x12a2029c09300a5 0x12a610781b70412 0x27a621c849911d9) (w 0x27b610b820f0b09 0x13ca289c2850a25 0xaf438b44f38982 0xe724f7c70f0e36)))) (q (q (q (w 0x12644f549f581e6 0x10e420949eb8802 0xe16079838493f3 0x76a4fcc40113f1) (w 0x63415141db831a 0x22160c688848547 0x203a425c18d1095 0x634427480f831a)) (q (w 0x360c6800c909f 0x5a009c18d0025 0x6344864017831a 0x273e0c689ce921b) (w 0x18da0c6c18d1269 0x83c25746378476 0x18da49ac4a5092e 0x34302463789ca))) (q (q (w 0x280610f84ae93ff 0x122214dc52b0535 0x14ae28083310402 0x1772503c1391272) (w 0x175a504c00d002e 0x14ac09c4a0b802e 0xa842738a068a57 0x28362658508940f)) (q (w 0x27fa14dc4e50535 0x106a4ffc0170026 0x283e223817f08f6 0x284600680170b81) (w 0x482509c94303b5 0x68a04bc0f9012e 0xa3427c4121921e 0x28562608246921f))))) (q (q (q (q (w 0x282a4dec43d1379 0x1622505c00d0026 0x1a4a13fc27f0512 0x57412c42898526) (w 0x213c49c4a1782c2 0x286e14188069433 0x26f250ec627092d 0x8a40ed49bd8306)) (q (w 0x288604381da943f 0x28961518a238272 0x14220d1c3fd0345 0x4c00c4a278686) (w 0x13fa00cc00d002e 0x23cc3d64a29909e 0x28460098a109457 0xfe2504c0131411))) (q (q (w 0x1b24219436186c2 0x17c2516c4430d93 0x110c26f4a2f8fce 0x28ce03386669463) (w 0x28d607b80f90ec1 0xd8e1b183690c75 0x26421b4c7830c51 0x3c408249899312)) (q (w 0x13ec19383f8946f 0xfe6273850f0c82 0x174227dc8811025 0xcac245464181ee) (w 0x221412e4881882a 0x16ec31a40d781ae 0xcbc24489529473 0xd64231836c9477)))) (q (q (q (w 0x28fe2858816947b 0x290612e817b03b5 0x67c2114a43910a 0x11a44fb44238926) (w 0x19c41f88de93ef 0x84c1594a458c5a 0x1f8e3f18860948f 0xc02424c8490211)) (q (w 0x27ec1304a498b96 0x17a42f285a70c32 0x27ee491848f0be2 0x276a525c05b020d) (w 0x1fac15a4a4d85c2 0x412527c3f70fd7 0xb244c14a51912a 0xd7c1fb4983894a))) (q (q (w 0x29560fe813294a7 0xaca52bc11d0265 0x88c4b64a598446 0x1f4e24287d292db) (w 0x13fa00fc01f0499 0x20643474a5b8546 0x102c30886070afe 0x2592205c3fd02da)) (q (w 0x18bc258468f8d8a 0x6e42b789ec8d8b 0x1f4c0ed41a7834e 0x225412647d3909e) (w 0x297e23f81da94bb 0x11fe23f81f1096d 0x4224bdc43912f5 0x1ac22d405980b2))))))) (q (q (q (q (q (q (w 0x129c18b879088b7 0x45a18bc45308aa 0x1ed450041178772 0x1156109827e8773) (w 0x74478857d0d85 0x15f624887ee894f 0x1af23dac167048d 0x285c521414f829e)) (q (w 0x1fbe12a8a408d7b 0x27da04bc00f012d 0x11440f548f188a2 0x15f6229857c83d7) (w 0x10444cb80070919 0x133c28084d50726 0x38c12e83e504ae 0x19e401b44118542))) (q (q (w 0x25e1888096806f 0x171233cc06b1061 0x297c281426d84da 0x19c08545038546) (w 0x1c4438f87169063 0x10964a684248e3f 0x125a4cbc8210a99 0x131443347658eca)) (q (w 0x76a4c4c0f11312 0x142c422849d0632 0x1f4e28587d293ef 0x2962520c6e103b5) (w 0x22c21afc35f0382 0x290e200843b093e 0x42252fc62f0b45 0x1ee43db88af007e)))) (q (q (q (w 0x298e2d885b514c3 0x299610d82130b15 0x284a533c84f0fdd 0x12642184a698d76) (w 0xb1a535c15f02c6 0x29b60098017001a 0x22ee035816d1175 0x8e40758a510495)) (q (w 0x92e1c085d48473 0x225c12681730c71 0x10ae408842a8bab 0x1bca31cc3ab0eed) (w 0xeac33f48978756 0x235e16c88d694a3 0x29be1e983e11421 0xd6424782310959))) (q (q (w 0x2182538c985043e 0xeac39d4a738782 0x29de1d5872494eb 0xec253cc7af0209) (w 0x29f61f98a7b872a 0x18fe273863f0f95 0x1f2e1e983e11399 0x115615784550565)) (q (w 0x29fe04080e10271 0x2a0624182d10831 0x7a60f481df095d 0x2822456c3d31159) (w 0x127c4e783d307c2 0x139c35d84ed13b2 0x154a4ecc7310a16 0x19c1ae8a099492))))) (q (q (q (q (w 0xeac3984a499062 0xf4c1f080189507 0x21da543c3e5150b 0x1622544c401030a) (w 0x273a545c281051e 0xaca546c4e70a1e 0xf6c5464a8f8422 0x236e06988da9523)) (q (w 0x2a32549c3ab0e8d 0xf6c1d58a8d8dc2 0x15343dc89e4952b 0x276454cca37152f) (w 0xb8418f82fc9537 0x15bc1a881a507ee 0xfac1f68585100e 0x16142b781a5007e))) (q (q (w 0xf9452d403f8572 0x15be54b8104834b 0x275c11d81e1007d 0x172c3db826104ca) (w 0x241c2ab86030aa6 0x3c4082854d0f72 0x4142aa85b90566 0x1c4c1d587050e1a)) (q (w 0x10740d88a9b0e32 0x218201fc9d901e2 0x259c08247af8f5e 0x1c14138871f043e) (w 0x1b9c38c80f1083a 0xfe4ec803f1536 0x1f2c4e7471f8d16 0x139c3378923093e)))) (q (q (q (w 0xfc38f87cb8a16 0x4c00b82c0807f 0x1c7e16a82d10632 0x243400b82c50725) (w 0x241e18c8013001a 0xc0c18082cb1499 0x1660778058921b 0x5560b6816702a9)) (q (w 0x6e24b3c57b0371 0x14842dc885390a6 0x1ac08485530aaa 0xb2411049d9843e) (w 0x29361f28a8c8443 0x296e3488a910d41 0x55615c823502a9 0x31452d8a4d0f01))) (q (q (w 0x139c0d24a4d807e 0x47e08f801694b7 0x214a526ca7d1499 0x21f2429c5bb0afe) (w 0x276442985cf0736 0x296a4ecc06b043e 0x76a53ec6a10d96 0x127c4914a8d8c7e)) (q (w 0x1a445428a8c9523 0x27643594691818a 0x58c35f86dd145a 0x1a4452d801102be) (w 0xeac2858a7d072a 0x2a12348ca91018a 0x10fc53589cf14b6 0x139c0628a910d22)))))) (q (q (q (q (q (w 0xfe526803f0a16 0x1c62348c3e113fd 0x1adc54649ff807e 0x1a461e98690949b) (w 0x27fc2858a91149a 0x5642a149ff807e 0x28960a48a248a87 0x129a53ec9ff0d15)) (q (w 0xf2c40344a7804a 0x2a6e38f8680950b 0x27fe4ff87cb14f9 0x27253ec3ad0f01) (w 0x3d447a4a9d8126 0x25ee23b897a91eb 0x267254fc23508b9 0x412550c105112a))) (q (q (w 0x3c42ffc0c50bfe 0xd443b74aa3846a 0x2a961bf84d68edf 0x2a9e0b081630632) (w 0x273c553831113ed 0x2aa623e84e70c7e 0x135a555c49d1245 0xc641628aad8482)) (q (w 0x139c0068013058e 0x2aa41e98aab002e 0x2cc1204aaf88fa 0x42a059c4d70726) (w 0x22cc22e4a099412 0x2352205c2350816 0x42a309c8e90c26 0xa2c06288b394ba)))) (q (q (q (w 0x149e293830094bb 0x17fe11a828b0bfd 0xe3438f84e9127d 0x11dc4c289810936) (w 0x98c261842489d3 0x131c4fd442590ce 0x2ac616f8199084a 0x11f45548aab13b9)) (q (w 0x1acc0ed49dd875e 0x277407889431562 0x2ace49586f69553 0x8cc495837f0d99) (w 0x15343dc826113ee 0x139c559806b0212 0x1b36078894308fa 0x13f4128838d0835))) (q (q (w 0x139c15e8477088a 0x58c0ab86d284a3 0x946128897e857b 0x9444ee8aa90d99) (w 0x250e35d81da84a3 0x1092128c25114d1 0x23a24c4c989098e 0xb3420649f78332)) (q (w 0x3c4550416f82de 0xf4c1f08600881b 0x17be11d85ee94d3 0x6644c4c0f11311) (w 0x66416f89889553 0x25c41bb89da9567 0x15ba55ac5f10dc6 0x19e22b7c0f1018a))))) (q (q (q (q (w 0x5b452e48b99172 0x2ac4548877894bb 0x2ac6379872501e2 0x1c34135838f14cd) (w 0x1a8455886cb0ade 0x26ca534ca6907ca 0x25f440081f70996 0x7de2228477127e)) (q (w 0x102a400c3af0ced 0x146a49fc61d0b36 0x10d43dc87b705b2 0x1eec08481910a9a) (w 0x2a2c157451b81e2 0x26ce1e583f692fb 0x8341594ab186a2 0x16a455bc97d041b))) (q (q (w 0xa255cc3eb1562 0x245a014c0a103fa 0x95435b40a18186 0x9561aa89b283fb) (w 0x26ce1f280e3140d 0x11721e8c58d07a1 0x1bc0884237846e 0x14ae1f2852a8b1b)) (q (w 0x1d32503c0610e29 0xb943eb406180c2 0x9fc11b42e58922 0x280441d895103d6) (w 0xa3c10a82b483d7 0xbec03282ce846f 0x3423a6c35910f6 0xb7c49a8497039e)))) (q (q (q (w 0x161c2df86210e9a 0xd644cf84530b06 0x125e28f85be839f 0x150a2c1c3cb122d) (w 0x291c54545bf8046 0x1f5e2d4874d855e 0x21c23cec0f30f39 0x20343c84917807a)) (q (w 0x114c41b493588a6 0x82424a483788a2 0x24d440688e90b0e 0xbec01082ce8413) (w 0x1b7c31f44958602 0x18fe42281db093e 0x14f4291837913e9 0xbec180802100da))) (q (q (w 0x860ac82df074e 0x2662036c2550fad 0x2fc29743a781e2 0x2ac44f1453d818e) (w 0x69434a46df90e2 0xe5c21046958d6e 0x27fc34144218986 0xc9c1928412908b)) (q (w 0x27dc34048e986de 0x24d633886750d06 0x2a2a43ac2df10e9 0xdfc44849998cda) (w 0x267e07285f49123 0xbfa454c0631151 0x19b44be49f5804a 0x1b8c1864a8b820a)))))))) (q (q (q (q (q (q (q (w 0x11fc152430d85be 0x19b445e42a5893a 0x11fe2b685710a46 0x148e33688bd0a59) (w 0xe4a054c0a90a85 0x62c502454385a2 0x15c649f89f68adb 0x1f9245ec3af0e8d)) (q (w 0xebc398493f89da 0x166c273840a940b 0x1e5c38c89f70c3a 0xebc205c78d0dfe) (w 0x15fc41d87a69577 0x27dc0cc861d0a1a 0x1e3437f87970e32 0x22f455d883b8a16))) (q (q (w 0xee61dc898a9577 0x20442bc862f03d5 0x16cc2da85b70b52 0xd6415a83ed07d6) (w 0x2aec50241eb843e 0x2acc2b88680940b 0x281437584e70e7e 0x2acc3734571927e)) (q (w 0x28142b887110ce6 0x2abc22745718e3a 0x28142058271102a 0xc32205c5711076) (w 0x1cc2373c7b71032 0x276444d483b955e 0x1cc4138881493b3 0x102c502883b089e)))) (q (q (q (w 0x2abe285868a9077 0x2aee1ca85170761 0x142c37f89d90f4d 0x15c416f8aaf1576) (w 0x1e5a2b8c83b140a 0x15c641d85710a16 0x20ec2b8850b0f01 0x1a2a205c40b0e06)) (q (w 0x102c2b8c3ad0756 0x28161d586fe9077 0xeac557cab30e61 0x20ee205883b140a) (w 0x102c41d83ab0f2d 0x20ee1d786708817 0x103c2054abb8dfe 0x2aa4398440f93ba))) (q (q (w 0x277620782df0dfe 0x102a55ec2510de5 0xb7c554872504a2 0x102c4ee840f157a) (w 0x2adc11e852c881f 0x19402e85bb0b4e 0x6644fb88430c3a 0xb7c3a3821f0e62)) (q (w 0x1bfc3c6879f0ebe 0x17601b86ad0f4e 0x24d410f88ef0c39 0xebc55d86890cee) (w 0x10844a68260847b 0x248c4fd848f098e 0x160a210c6e901e2 0xecc25383ed07d6))))) (q (q (q (q (w 0x21bc1ac889b0336 0x1cac3978697043e 0x1ac554871d0e4a 0x17415c823d0842) (w 0x102c2768037081e 0x8f6286805d85be 0x6cc17d84071401 0x20642bf886b0c52)) (q (w 0x6644fb861d0c36 0xd64398821f05be 0x1e043c686ff0f4e 0x142c11e805d127e) (w 0x1b34341405d80ba 0x1de43948797075e 0x103e2dc87d6847b 0xfb41f585550596))) (q (q (w 0x1ca407881091092 0x8f43ca83590e7e 0xebc352868300d6 0x1d543cb840b006e) (w 0x1bdc3c287790f22 0x1743cb850b00ba 0x8f61d6868a80bb 0x1e5c1d68aaf0d15)) (q (w 0xeac02e86ff0817 0x10863d8805d80ba 0x1b3615983c10381 0xd6410f86e1151a) (w 0x1e0421087470f4e 0x87c2a447b18dfe 0x213c11887528a93 0x87c1ac86e10a92)))) (q (q (q (w 0x1e0427687e509ce 0x7aa421c7a70dfe 0x1d7c145854904aa 0xa8c29541eb8f3e) (w 0x1b8406c84e7028e 0x1c643f281eb0d5a 0x13b43d3884313fe 0x1bfc3c6878100ba)) (q (w 0x7ae3d8850d0f62 0x1264295c06b0a35 0x10fc379867f0e4a 0x145c1d789ff04a2) (w 0x6e2128c05d03d6 0x87c3618a01080e 0x18bc2e5852106b2 0x13fc1e9895c880f))) (q (q (w 0x1b74548884f065e 0xfac0e7432f89ce 0xcbc43e84070672 0x172c31786030daa) (w 0x3c408485530aae 0xaca0e7c06b09da 0x1c9c10f84070b6e 0x1ac15c81cf0e5e)) (q (w 0x29ba0e7c9ff0f96 0x73c3598a8d1522 0x73e02e825103d6 0x19fc5468a690e49) (w 0x73e0f581cf0d96 0xa2c15a87ed08b9 0x7ac1d781ce84a3 0xcbe1d789fe839f)))))) (q (q (q (q (q (w 0x73e0f5850b039d 0x73c0f584ed0fb9 0x73c35f863e83d7 0xeac0e7c05d03d6) (w 0x1cc222ec27503d7 0x16d4457810901e2 0x9f427fc21f056a 0x1ac22e80350e8e)) (q (w 0xf6c02e89ff0d16 0x7ac3d386ff039e 0x143c21081cf075a 0xd6441b4035839e) (w 0x238c3a0405d8f36 0x126c47641cf8e26 0x10863d9890483d7 0x65a22ec51709d1))) (q (q (w 0x87c12841978326 0x126e1e6875084a3 0x262c40681710af9 0x17842f287b30c32) (w 0x206c25f84e3073a 0xe2416f846309ea 0x98a274c6430c0e 0x2fc06381970e42)) (q (w 0x28e4255450f846a 0x5840b184d68a93 0x18fe1d587728bc3 0xe843b947b18742) (w 0x1f76035893c8f97 0x2a8a3f2c3d51121 0xba421747ed852e 0x74082481b893e)))) (q (q (q (w 0xb9c4c448378212 0xa4422f42e78342 0x20dc2974215842a 0x16d43dc88af08ea) (w 0x245c084445f8b62 0x155c23a8265106e 0xc141ab86030b4e 0x8442c2858b07da)) (q (w 0xabc15982910506 0x276a108c0f107d6 0x20dc0848357007a 0x1fa423a826507da) (w 0x16d42dc87b9115e 0x3c41f582110b62 0xd5e27385008423 0x210e200843b085d))) (q (q (w 0x22464f4805113d5 0xc123dac2950f69 0x2ec51b48ed8786 0xd561aa873691df) (w 0x13a239bc43b082d 0x1d5c3c144e987fa 0x17c41db82088eaf 0x1ecc3db88190712)) (q (w 0x149c2a7854d066e 0xb7c1fe841d0212 0x1e0e14a89e6876f 0x20443db87d10be1) (w 0x314082854f0a9a 0x241601586f08fa3 0x27da48bc37d0bc1 0x1b8249ac9f1129a))))) (q (q (q (q (w 0xa34156493d875e 0x19be49e866e927f 0x245a49ec21f0b81 0x44364491789ce) (w 0x2a9a364c16302be 0x143427e494d89d6 0xd641d4495d89ce 0xcf619e82f093b7)) (q (w 0x277635b895b04b5 0x8c610f82310cbd 0x203437283c90fbd 0xed413e88191476) (w 0x12c444482b50c52 0x128c36b86c103ae 0x2c00a85d106b2 0xf2450d49e78022))) (q (q (w 0xabc13e8a3b0dca 0x18cc3f48861076a 0x128c36b86c103ae 0x1b9448f895293e3) (w 0x84c4f884a508c6 0x17441ac89e70436 0x4400580150be6 0xd5448d886092a7)) (q (w 0x206431787e9101a 0x254c2d885b70b72 0x128418383350912 0x112422185d10be6) (w 0x44005801503ae 0x1acc25186d70d82 0x8c624783590462 0x54008800b0bb9)))) (q (q (q (w 0x12264e082b286ab 0x176a250c21f10fa 0x2c3b046c1922e 0x1c2236bc011002a) (w 0x27ec2f94917927a 0xdd411880f10d92 0x139c49185e10bba 0x440058015072a)) (q (w 0x5437086c10cde 0x1702118c0110016 0x10dc22182d90942 0x4400580150862) (w 0x58e337816302be 0x2c00a8443122d 0x24f415944a18022 0x44005801504d6))) (q (q (w 0x96407182aa8bc3 0x270c35b85e103fa 0x5840eb86030b76 0x8c437286e102ba) (w 0x5844ad825883af 0xd520fec15d0022 0x270c2d887b913ca 0xd5611886e50cde)) (q (w 0xd542f0c3a30bb5 0x4400a800b0dc2 0x1b1c55985c086ab 0x7f41d185dd04d6) (w 0x21841e683550d6e 0x8c4372866f03ae 0x1b8400880150016 0x12841d186c883af))))))) (q (q (q (q (q (q (w 0x75c3698163091e 0xe8c36b41638dc2 0x7f61d1876083af 0xc2c4a642318bb6) (w 0x58c35f43558622 0x1ecc21486b882c7 0x27720b9c1731022 0x10a613e828d0526)) (q (w 0x1b2a250c80304c1 0x10a20b1c1630756 0x5760ae801102c2 0x1d820b0c2230569) (w 0x4400a800b02c6 0xf601e810682c7 0x41e11a828d12bd 0x11d4130805b0bdd))) (q (q (w 0x22bc2d08109106e 0xa540b88a148853 0x256c1c941719056 0x98a2d0c3c1079a) (w 0x8cc07885a10fc6 0x24442fa85d70c02 0x6441d78815131e 0x110c21784df0bba)) (q (w 0xb0c16082c7145a 0x7f44a2826b058a 0x58c18a8309061e 0x81421485fa89bf) (w 0x262443082b11116 0x3c423185a106b2 0x17d42e885d30c02 0x128c1d7884b131e)))) (q (q (q (w 0xb1416082b7058e 0x17cc16f85af04d6 0xc3c0fe894509be 0x175c0b183150612) (w 0x1edc40c8ab4840b 0x17bc2fb83f68bdf 0xb3416580f105ce 0x118c1fe835906da)) (q (w 0x18022f7c5a105be 0x11242e885ef0756 0x137c2f982b7040a 0x7f44a283af0bea) (w 0x16bc18a8309061e 0x175c0b182c1058a 0x17be224884a840b 0x1b06273850b136d))) (q (q (w 0xc3c26f84a3040a 0x23ba102c5dd02c6 0x12a414d44df8f5e 0x101c40984f902d2) (w 0x1f0434e85210c5e 0x118c1ac854f0aa6 0x241c1f481230212 0xd42eb85a109be)) (q (w 0x2594078843b0ba2 0xb0c2d782c70bba 0x8142e0806b0486 0xb0416283af0bea) (w 0xeac30081fd128a 0x58c18a8309061e 0x137e55485dc8537 0x17d414d85f305be))))) (q (q (q (q (w 0xc3c0fe8945075e 0x17040b183150612 0xbd44b44205840a 0x168c3d987c10c5e) (w 0x3c413188670b3e 0x8d424783af0bea 0x110c2ee8191085e 0x7f44a282c3145a)) (q (w 0x8143028315061e 0x13b42f785d108c6 0xb1c0b182c10612 0x13a214dc5d30946) (w 0x3c42ee42f58d6a 0x13a41d789cc89d3 0xadc14d85f305ea 0xc5418781fd128a))) (q (q (w 0xc2427685ef0ba2 0x128c16381630582 0x81430285d3051a 0xcbc25186c08537) (w 0x7f44a2820505eb 0x58c18a8309061e 0x40a14dc29b0bae 0xde44f1887100b6)) (q (w 0x130c1b682cd0596 0x13a61ac82df08c6 0xe4c02d83c10765 0x13a418280bb0a5e) (w 0xebc2fa839907da 0x16bc1b682cb059a 0xddc1bc84c3056e 0x7f44a282df08c6)))) (q (q (q (w 0x17441d5860106b2 0x175c25182c70bde 0xc3c16082c50536 0xe660b183150612) (w 0xd641318a5f0949 0xeac2fa860101e2 0x64421783af091e 0x17cc51684430bba)) (q (w 0x17bc2e884630732 0xb0416384a30bae 0xc3c0fe89450586 0x131c0b183150612) (w 0x251410282f50536 0xc54184830f03fa 0x107c0d3429b82c6 0x19e446a887b094a))) (q (q (w 0x171c315806b0f42 0x10ac2fa854f0aee 0x25142d780bb01b2 0xeac300835903fa) (w 0x58c18a8309061e 0x1704102860502da 0xb7c50e41a78536 0x21ec252858b05b6)) (q (w 0x15dc2e3862b0952 0xf042fa869d00d6 0x640d38393075e 0x182c14b8295050a) (w 0x251416282c10b5e 0xeac300835903fa 0x58c18a8309061e 0x1704102860502da)))))) (q (q (q (q (q (w 0x17d200cc4630536 0x17cc16f83af09be 0x64472884b0876 0xb0416384a309da) (w 0xa6c2e081fd128a 0x58c18a830f0612 0x175c2738aac8033 0xb1416382050032)) (q (w 0xe7200cc76102c6 0x173408541a7897e 0x13ac55242058212 0xbd61bb86368537) (w 0xae41c289e50f89 0x13e43ed87588733 0x5b411c439d8526 0x22a4186442b817e))) (q (q (w 0x1edc40c886b1322 0xb7c1fe86070c1e 0x3a4291897c861b 0x18c02d86e68953) (w 0x13a6038881e89bf 0xfda2bbc0f112cd 0x17061a885af8792 0x22e20f5c2e903d5)) (q (w 0xd0404d45cd846a 0x87c0d94341814a 0x17be14686588367 0x7061ad81c11099) (w 0x18160cc82df0849 0x16c0d089970211 0x186410384268c6f 0x219c2d184a10986)))) (q (q (q (w 0x109e078819f0dde 0x12862a687b90f91 0x42232cc0bf13a5 0x235233cc05b0082) (w 0x3234ec06b0af6 0x4c235ac3e307aa 0x13e2057c0af016a 0x4e205ac29908d6)) (q (w 0xc7416746c1854e 0x1b262008736863b 0x77e0f081df0499 0x6f620081bd1085) (w 0x10da369c96110ad 0x1b434a4437941a 0x1d5c1f585b10bee 0x19cc16f80f107da))) (q (q (w 0x1c1c1d583af0e1a 0x1c6c28584e70e26 0x1a5419787108d2b 0x119c30d432f8e36) (w 0x123c24e880d0e2e 0x29341e086911246 0xebc38689ff0e22 0xe8c385850b0756)) (q (w 0x1c12233c70f0e36 0x119c20289ef065e 0x13f234ac3a30e16 0xcbc38b8445054a) (w 0x1a541f286910e0a 0x1c2c38d850b09ce 0xa9638184670746 0x1c2a197c7e90c1d))))) (q (q (q (q (w 0x228c41844678746 0x85c25744fd86b6 0x1a4609187f48c1f 0x1a5638f847913f1) (w 0xefa36bca7907ed 0x16c43846e5816e 0x224445a46e780c6 0x3c4381471b93d2)) (q (w 0x16410286fa8e6f 0x127447c420580d6 0x7ae21c81ea8df7 0x29223ec50d08f9) (w 0xf5452b44b38966 0x1ebe169891c8f43 0x26da3e4c0670a4d 0xb5448e47db89d6))) (q (q (w 0x1fd62868a8c8fc7 0x220a406c0fd1371 0x207e05e88138dce 0x20ae3d987c11249) (w 0x210e23184a50c56 0x212e380826f0d19 0x1a7a426c1f103b5 0x1c2c433c67d018a)) (q (w 0x82620e82089147 0xb0245cc0d504b5 0x176246ac41710ee 0x23540c585d98032) (w 0x58e0b186dc91ab 0x4a36ec8c90eb1 0x104a14dc49f0536 0x26c436448c98e3e)))) (q (q (q (w 0x10ec200871f1192 0xcc4196898091df 0xcc606a899e865b 0x1d8229bc21d0a6d) (w 0x21c248bc0cf01b6 0x6f2030c06100b2 0x3e42c641bd8876 0x95c11f80188b1b)) (q (w 0x99248dc25d0316 0x1c8443880cd007a 0xb3417d403d8a8a 0xaf615e81628a8b) (w 0x2a22492ca6b02c5 0x374198493d887a 0x1436286892e8663 0x76a497c0e11405))) (q (q (w 0x2fc11c494d82c6 0x18de07686368473 0x1b0226fc06b09bd 0x73a4a9c2bf0402) (w 0x13ac4d041cf88a2 0xa4410c44518a2a 0x256e00685d88433 0x13da4b0c11d0236)) (q (w 0x1f3a4b4c4e3076a 0x9dc13047cf852e 0x264419c83ee84ef 0xa8c4d1497d8f6e) (w 0x46c42681309303 0x1f7443040b18162 0xc0418e82fe8263 0x259224bc497063b)))))))))) (q (q (q (q (w 0x5ac29747dd916a 0x25961d787aa909b 0x24ca2c6c14d0b19 0x594412498f87ca) (w 0x118c12b825904fa 0x414503810a84af 0xc141a785ae904b 0xe221a7c3ed07d6)) (q (w 0x16be2318353100a 0x8ee141823b12bd 0x20163f4845f069d 0xacc3f985b9033a) (w 0x16e20cec0f10426 0xf2402c0f1100a 0x169c2ab8385106e 0x162c149834f0c06))) (q (q (w 0x8ec3a182af0b0a 0x1c14381819d01e2 0xf63898707054a 0x16c42da8a611009) (w 0xa943838713007a 0x298a01ec70301e2 0x334082499781e2 0x6000800301e2)) (q (w 0x994130804510f1 0x42a687b90f6e 0x84c14981d50a8e 0x265c3a182b3055e) (w 0x982000c0f10476 0x3363dc87b710f2 0x59443988d70d91 0x15e40db89f30322)))) (q (q (q (w 0x278a0eac06b107e 0x202c49380eb00c2 0x1c1c38980590216 0x18603583ab0e1a) (w 0x293a2a3c2930935 0x21fa43cc293079a 0x181426284c7145e 0x1c6e521871a8c0b)) (q (w 0xf61d5803d0e19 0x123c32f81d50c59 0x197e10f8359130a 0x19cc1d1803d0e15) (w 0x24ac38648d7875e 0x235e46b87170756 0x21061a582dd1081 0x17f44cfc8610411))) (q (q (w 0x268e2e285cb1032 0x1b9c0ba83790619 0x21d417f88a900b6 0x1c1c38988831346) (w 0xeac386884107fa 0xd44236836c861b 0xc142b5830c9347 0x1c1c38988411346)) (w 0x1c3415283eb07fa 0x30d8756 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2535581006945081544956248043233287),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(15,11363464594521126412293),(16,59489890207579233004888679977465348112),(20,515044718533180521813973803150),(21,8412530502476195242009),(24,1116978477883990077),(25,68916889231285583149793437),(26,139103523110999),(27,140754468380829),(30,9187289258768529260569),(31,76473081297118850762317849),(38,126457663250575),(41,7305658333200229924999),(44,1261055727171215367),(46,202326246514785),(48,5679691237566903796511430181855236),(54,58492522465415955934092620724578033693),(62,828761849185280148),(75,932333094266151047),(80,168797668150216573936684183444274720972806),(84,1033125767164584837124),(86,124824616366432827151122451),(87,6936696433976968110220),(88,53500944983689484783698060),(89,9224389971330935062708),(90,14020088508101261893661),(91,12081062043),(92,118209647976595),(102,1860034479557894166),(104,307042076661112988414421516332),(107,6789217060828495454361),(129,2951794317512816099336),(131,562985691240636438),(139,155035032059931),(140,6493974569610130817159),(143,9224362942036186472595),(144,886453927976544622506294968343),(150,85838345315539249942134796),(151,14430027926),(152,4169401060402500149270),(154,8117553784115428565140),(167,132506252443793),(170,421967749017621098016838501415330152333316),(171,136905372786914),(172,548888),(173,222108194734179),(174,89618586804285),(176,1441214007528095761),(177,1966243),(183,1603336999258103813),(184,114859316620751259287593005),(185,15385071001762416197637),(186,881501563282706316697627066372),(187,51177306242105847302383458256748167174),(188,10773348927599102173188),(198,132503030743185),(199,1026915284316102788),(203,2150098843603716459575852614696964),(206,20771479608897131142536906531064373273),(209,886453927976558133305177079814),(210,1153060609606303901),(211,1540298698364862486),(213,11275657350),(214,15436415143),(215,15436406918),(217,10920981434130827100196),(221,9187550532977523703905),(222,136905171460325),(223,8560320698774472663204),(224,3579082717203525869585),(231,1711466822836895851),(234,127248630033445839220056089),(235,1761443),(236,197367706468360),(237,1409186),(239,1387137825576951828),(242,13577312605486631493677),(243,1603336999258267693),(244,1657386790648389669),(245,1085494519158989007),(246,126034501461787381667758092),(251,77380587629366377950445736),(254,118207298977924),(256,8744747577974843482260),(258,6653323622716836064944785469964313),(260,7261379967809664439706084396597314),(262,175926222905385),(264,2535563673064448460008581199241233),(266,4611978777144930369544),(268,1441220604597739537),(272,887271256247050257),(279,2150190453584401461496005454520324),(280,80273342496854),(283,1441187617906696221),(284,391842307055493139),(285,562985691509088278),(286,16644841496),(288,12081062034),(293,801727055402270867),(296,34155880939179279707873309),(298,1585329197751574557),(299,3732411555168788437774706762621020),(307,31133566489222998084861974),(308,101715093651496),(310,1481744757457436759),(315,1396149423549374486),(316,155039394127890),(317,15643388446649547636762),(319,14905446628856040955950),(324,6198808639032118452264),(333,8818584123005593862279),(335,153933305790471),(337,139100905816221),(338,136901278269492),(344,563012082002829357),(347,80273342496835),(348,67),(349,8707908164913420738729),(350,16711442534),(351,138554573168781),(352,887298196832829572),(353,896305396087570564),(354,950348591616016516),(355,124804368744580),(359,1459221259950268420),(363,125358017388676),(370,13208377720165559361615),(371,463918594066161671),(375,2924887),(376,126457663250566),(377,126458200121478),(378,124826203002631686776643639),(386,15053020595190753755202),(388,923326993851793540),(390,41375872457580340709133672489947660313),(391,932334193106534532),(393,292760366809923609),(394,986377388634980484),(395,1035890043883544624),(396,119860593524899),(398,12102523333613012975620),(400,14020088513049064480837),(406,1121523316177870989),(407,2924897),(408,99515802632216),(414,126457864577158),(416,7637744768020833730696),(423,1010265462141191375150966825026),(426,1794211),(427,139104060407996),(431,508960090381361169),(432,9445818456959310487712),(433,1117016417277452433),(436,13614192578987347722262),(438,3984951637365066612804),(440,131956429430928),(441,13134545706772720951337),(445,1837518131762454546),(449,139102919516317),(450,170430141227027),(451,3210026235790281318425),(452,1603350193599430733),(460,767549120522780351264928612356),(462,37783101313557161721536541),(467,10330568524685056909337),(468,1585335794821365789),(473,436899746759098376),(475,2535578530158825217404027535540232),(476,279807093676109723846278717476),(477,101709120864280),(488,307041169708493860410606764060),(491,1139547059999326365),(495,9445818456958303469725),(499,235851754471504),(503,3911142138673910874178),(504,192420776689742),(508,9335133490567028900000),(511,1837528577592639554),(513,15436906723),(515,128452537753131901211975688),(517,1117019166525284393),(518,3210003715043230949396),(519,8681151116851648422435048407965725),(520,139100570427549),(528,229255355867172),(529,13208377720165357772847),(530,31133049903827740552118294),(531,255041944812201889348811350041),(532,1042377552047727920139078934550),(533,3726634145196720463891),(534,216195324652494868),(539,1153052361994322086),(552,132506655138011),(554,14906410425567597305909),(556,10367565622014466637846),(557,2398346971950914674708),(558,9335174030110903541857),(559,123624508162558968299962374),(563,136901277958196),(567,14021128846212858257453),(569,13429734148748914294828),(570,170427993497619),(574,16980517069),(575,89168609670513698986409990),(580,22079348784),(581,1135039063399170220),(582,130307430326404),(586,12102523333613684621382),(587,812118891499541243854078394372),(589,4612194980717128024093),(592,154485075124246),(595,4169401036213244305413),(596,435607954788752551008007783661828038647814),(600,1657386792662081584),(601,636374026570292702559656312968),(602,17614096554156082120614521895129235460),(604,9445818464106941382829),(612,1878068121400131634),(616,124809335308436),(623,1022569605905532871670086443017),(624,2398346971949840908308),(628,70126220762169645747806343),(633,1711436585126035507),(637,940942028867029695485570678852),(638,436899743067701265),(639,614052414849978965413492629512),(641,9445872508950931587229),(643,436899746759057456),(646,139104395690157),(647,540419908405385789073630399235132445892629),(649,1387177408666705956),(653,71939646596699983496552456),(655,1751936540138848260),(656,3481897),(657,122414069709916001290829830),(658,3023129),(659,360326454774513672),(660,62870636653085369849487502),(661,71939646596699983496683545),(662,1823994134176776196),(663,1842008532686258180),(664,99516138307731),(665,15385147558008749203476),(666,13023964316573926596628),(667,11806479192864413949969),(668,1445717610041311280),(669,10920927384338228887577),(670,15089733919008555704326),(671,3481873),(672,262474118076930293647676858374),(673,1031445275041439892),(674,1477236208484007941),(675,4612194980717128065053),(676,11843318662559812943920),(677,3350805),(680,562985691240636454),(682,3514649),(683,3547417),(686,3318043),(687,2629917),(688,3514653),(689,29058670652),(691,16643702808),(694,1062975421308903557),(695,391843407708004377),(696,1843224),(697,3350823),(699,26296165934661617118814216),(700,3449129),(701,163279154626568),(702,279808000370424893023302664236),(703,3547433),(704,15237560077027937501210),(705,1382790498151249048521751127997607798269591556),(706,1783483730447679532),(707,14499618272979467206722),(708,1819512527466643500),(709,1842030525603495980),(710,828746454008995975),(713,752169861610135605),(714,3121461),(717,3547445),(718,1333091880732508185),(720,63475837468670134038831197),(723,3547447),(724,14942340130748496445506),(725,3252549),(726,170428262178854),(727,4612194980717195272240),(733,3547457),(734,3318111),(735,1365185175439622160390),(736,193522435891277),(740,37783101282018770190213128),(741,3481929),(742,26296165957179615255666708),(744,1026900988382969956),(745,80273342496832),(746,51177428023221085793878941840464576518),(747,1134987379439861884),(748,131951194325124),(749,963850593599782998),(750,80273342496822),(751,1022420481855627428),(752,1121476580557750358),(753,3449175),(755,3514711),(757,262472305979671133941301526556),(759,562985691106394148),(760,1540287703248683030),(761,1035908187637710950),(762,684627416702812184),(767,2398324456700751585302),(768,1008926177124515936),(770,3800421130838347161622),(772,940942028867029695485570416676),(773,4612194980714644938793),(774,3481957),(775,13577312604387119833129),(777,31133566489221897969254408),(779,34156213174254881468710950),(780,3481959),(785,657604719426961424),(791,3481969),(792,309517049934652088747144347714),(795,463901001544572935),(796,136904499298400),(797,136354073264332),(798,196264503443464),(799,15101247574),(800,8412404431376664789092),(802,14020088513050473963580),(803,13577366650332836798481),(808,1035926876180766772),(810,810733703222796349),(812,16948995716527066676862577939511820292),(815,616563963479319867582147010585),(822,14942159953224739758086),(823,1335320),(828,153934245339143),(829,18858123324),(835,2150098843603384418180325745795078),(839,72241878051680067519840390),(840,86321931657268),(842,8892371100950639263949),(846,3726481016212118773782),(852,10920927390935567114248),(856,193520556802065),(858,121509860581509),(860,11363649242107861958661),(862,828761848581169300),(864,623988277361513036796581281932),(865,1477242806694608904),(866,1914091971422199856),(868,1121523316177797284),(870,995348849332068400),(872,136905372786872),(873,4612172442925298802710),(874,1585447395251560456),(875,3579082725447514112020),(876,436899746759081992),(877,131957302001805),(878,34154552751081375735660552),(879,7139670653093377646224813548683268),(881,1540287703248216083),(882,9224362949183414894771),(883,1787965337627672585),(887,1396172513025081391),(893,16980517071),(900,508967237542486064),(906,15089828501747556081668),(909,1121528813870424278),(911,125908712800453),(912,14647012062339038109700),(918,1711436585125765173),(923,810695765172363287),(929,1441220607819128877),(934,14906410425567597305885),(936,4612194980717128286268),(937,7464798320405253933127126395519024),(939,124831036734132739109339158),(940,1441214007528095785),(942,14647106646730057334788),(944,136349240836228),(946,33551602663459632861003820),(951,1477236209624916038),(958,22013321295),(961,2535563670948496279326199803977774),(964,2427757314625427521131420197290360325654658785941957787654),(969,1612356293946564646),(974,14647106643980540108804),(976,986376289861664908),(978,202317723459632),(982,170427993727014),(983,990910129280024709),(984,1843286),(985,3416421),(986,11363757328498919055401),(987,3383639),(988,3383607),(989,247718871904206856),(990,247725468973973524),(991,247727118241415188),(992,3416445),(993,3121505),(994,19949194611137382822494212),(995,3210102802479491235860),(996,360326454774513681),(997,16644841558),(998,3121521),(999,11363757328498918924313),(1000,31133049881308641494245398),(1001,1139547610291806370),(1002,139104932954332),(1003,6490650879657268016648745269075997),(1004,3416349),(1005,1153053461439013070),(1006,70126220951341723301511302),(1007,3911115114877123395650),(1008,3456759802610970293228846808983953707041439748),(1009,1031445275376517253),(1010,1794205),(1011,2941271),(1012,3514721),(1013,194068164870192),(1014,4612077861835095908377),(1015,846777897163497620),(1016,16980385980),(1017,292764215570382870),(1018,139104395952290),(1019,227052842532902),(1020,88514981232656),(1021,756688860037414952),(1022,3023207),(1023,136349710721076),(1024,16710631448),(1025,20871389232),(1026,53337808911876694850844181255300521990),(1027,262470492037476332793191841836),(1028,103366442524819),(1029,153934379556886),(1030,118211594543239),(1031,1450149),(1032,3416373),(1033,262470492037476332790977019913),(1034,139104932921528),(1035,1153058409375244457),(1036,3383655),(1037,1044962122311327951),(1038,1139531666702352538),(1039,2150158270771006118225883240243209),(1040,1860016886029533206),(1041,37783433305389451108917273),(1042,123622995624126564679229460),(1043,37783433282875301464260644),(1044,2398346974700297912340),(1045,15385147566807593812028),(1046,1121498015665127448),(1047,1387141674270367780),(1048,153933305774097),(1049,25569009724),(1050,2629929),(1051,153933305790469),(1052,2810167),(1053,136900472274968),(1054,4612172460519632535612),(1055,3449161),(1057,37783101322569309785456700),(1058,9334863232799689334808),(1059,23689961532),(1060,360325355262885896),(1061,9298280511169976664088),(1062,123615100264526885496700934),(1063,139100905971874),(1064,3023145),(1065,130868618288730361684992008),(1066,702630265642000437),(1067,563017030878896188),(1068,4612235510914415722556),(1069,7674638256168252850309),(1070,20737171516),(1071,292766964685094932),(1072,193521630584924),(1073,633898146676441616215547707565),(1074,1477242804882251784),(1075,7895909108658213396501),(1076,175933739245628),(1077,3514697),(1078,2951794330158475034632),(1079,34155733387751284634075144),(1080,1787965337157812228),(1081,1121523316177813670),(1082,12101528030948404568089),(1083,1044961022799282309),(1084,4612122911576070422557),(1085,1477242806694625288),(1086,12101573072442370629657),(1087,13208332681418425950249),(1088,623994323909329235073576566948),(1089,14610298737421724516418),(1090,103915996856477),(1091,13577312604387119996945),(1092,4169459609949858037808),(1093,4169450602750603296816),(1094,508960090381402120),(1095,141303955292272),(1096,132506655170695),(1097,153940822007828),(1098,2531609),(1099,136900472733736),(1100,3984951637364395507720),(1101,4169401048307872243732),(1102,1711436585125814331),(1103,28186255408),(1104,92368640614409),(1105,7896017197252722999317),(1106,3579082725447514095624),(1107,9335097462319832539309),(1108,1477236207812550661),(1109,16845734050),(1110,139104865722574),(1111,3449113),(1112,1121527164670107874),(1113,2213847999418284015624),(1114,117661570228358),(1115,1071983720074371111),(1116,846776247694688403),(1117,3726481021160122425364),(1118,1253440),(1119,136905304703072),(1120,138555176222816),(1121,8117414155483744444556),(1122,8117414164280441471121),(1123,16710811702),(1124,8707908163813708087502),(1125,2398346971949840908296),(1126,2398346971950914674710),(1127,13134568224771730079753),(1128,846777897163571353),(1129,1261037034399662085),(1130,594281345004146879235148103814),(1131,136904701280308),(1132,1080981565830127687),(1133,990895282853224595),(1134,1477288985041903641),(1135,1477242804748034056),(1136,1022418282630906004),(1137,14020088513050138124341),(1138,1026940575633997924),(1139,66497856797758229383905413),(1140,72544109497576526230200526),(1141,1071971074416623761),(1142,1010196854899879905402200621122),(1143,5050891988826462662457761843183748),(1144,309519165997544756919495245870),(1145,1648378493358686247),(1146,11437373169107428777991),(1147,53199119357155448965939336),(1148,16980517102),(1149,208924121587772),(1150,1711436584052072507),(1151,175930249584669),(1152,136353871487108),(1153,139104060448988),(1154,68916667739741308687400985),(1155,8412706209390170570900),(1156,136905372795064),(1157,114859759342597481028878381),(1158,446468079719961639672241948649216935002116),(1159,14020088505352482988085),(1160,1157556511042060466),(1161,196819494387791),(1162,118211593429015),(1163,136349710721158),(1164,15033639008),(1165,69217939977471082215030897),(1166,120960709066900),(1167,21476384833),(1168,227056332455986),(1169,16980582638),(1170,15571148963),(1171,19949194611138482535448580),(1172,108312969494662),(1173,136905372786785),(1174,9335178533710866424028),(1175,8449347462419258081413),(1176,1771072098453726330888),(1177,990910128676315293),(1178,3800484190578979282985),(1179,8892262985418631422092),(1180,139104395952316),(1181,2271899778577775274351287710793772),(1182,127008962322565),(1183,1441220604597805104),(1184,14905446628855839596585),(1185,1409078),(1186,981902380337037398),(1187,1441288230670409793),(1188,292760366809923592),(1189,1153052362061701318),(1190,1966252),(1191,563017030140698653),(1192,1657386790648406055),(1193,623994324093756118122775158932),(1194,1771072099553237975048),(1195,13577366650332836921392),(1196,1080987069898653895),(1197,8855419053362740609158),(1198,139104396026044),(1199,292766964819312662),(1200,8855365009064546492550),(1201,1711436585126035547),(1202,16912687228),(1203,1771072098453726347272),(1204,208915598630972),(1205,66498484090639526938181777),(1206,13577312604388260847633),(1207,4169450602750603173905),(1208,1612350795918622799),(1209,62870636653085369849487496),(1210,9335178527112722612397),(1211,120960977502356),(1212,8892375604550803300525),(1213,1139543212379906212),(1214,68623545455525960599561125613449699353),(1215,136905372770488),(1216,1139548160517226653),(1217,911199133069738041490151178309),(1218,1121527164602982497),(1219,1153058409308528824),(1220,3800421130838347137049),(1221,1603340847884836900),(1222,563012082338471996),(1223,1139528916379541661),(1224,12617964804669589348377),(1225,1126026915805282482),(1226,4612194980714980483113),(1227,1445703312832929799),(1228,2150098845719558013830939430526982),(1229,170436315242518),(1230,1387141674270367764),(1231,487342837551936698361863637771161417908290),(1232,140754267545831),(1234,1044961022799282325),(1235,16710811672),(1236,233650919079944),(1237,1080994217999245484),(1238,127008023134343),(1239,9335137996365948010660),(1241,1139536062198317213),(1242,153933305790481),(1243,1153058959668330702),(1245,704536),(1246,1040457421158785193),(1247,1135039063399170237),(1248,2695489),(1249,175930249584693),(1250,15680241429891399680048),(1251,484580037223544979833145699940831188074540),(1252,72845344589573134576918664),(1253,136905304703000),(1254,981897982155882520),(1255,1153060609606779042),(1256,15385147558008279416877),(1257,252559716987521837668862312452),(1258,6789090952341408063624),(1259,292766962805817364),(1260,279803768539670353421751623705),(1261,1585335795895246877),(1263,950360688592978068),(1264,1657386792662171727),(1265,14610298741270619193410),(1266,1396163716932083737),(1269,132506655170726),(1270,14610330271413866733609),(1273,1333091880732491801),(1274,1477219162093846533),(1275,13208332683068834242601),(1278,1477237308465479748),(1279,1139537711398584407),(1280,13577312604387119996969),(1282,15100870696),(1284,360326454774497288),(1285,1135026966690889852),(1287,1085493417432424617),(1288,981897982156013608),(1289,139104395632802),(1291,101167217795220),(1292,1139543211641315490),(1295,132503030800546),(1296,89070979129485),(1297,66497856784247430501793937),(1298,9335043382286033780881),(1299,140754267267271),(1300,9445872513898734067874),(1301,110628149976019908373700661),(1304,1153058409308160169),(1305,136349105725449),(1306,136349710737540),(1307,1261055728110739476),(1308,3023169),(1309,9335174029560946065580),(1310,37783101282035265012547652),(1311,1139547610493132969),(1312,2031788),(1313,136904701681871),(1314,1661890389470289937),(1315,175929444278319),(1316,508945242477723665),(1317,1261021641035644935),(1320,136899398991896),(1321,1585329197751697425),(1322,66497893727275173822021780),(1324,175929444278289),(1325,140754468225181),(1326,30527775260712291088408584),(1330,15089945617330784911409),(1331,9334881263145614327956),(1334,124809201172684),(1335,1139532215585407016),(1336,75264155698159163523211305),(1337,193528878473313),(1338,16710893632),(1339,16710893622),(1341,136354475475031),(1342,16644251744),(1343,8117414157133615865989),(1344,1139536614974398628),(1345,1843254),(1346,17614238568165740544017971682778382365),(1347,139103053660188),(1349,53174799168548895386679158411268112390),(1350,140754468700322),(1351,175926222905361),(1353,1843264),(1354,2072801),(1355,1265559327738339353),(1356,391843407707971604),(1357,8043708265972699529240),(1358,7674566190327542120583),(1359,11363649245956488470569),(1360,2213857015963387609108),(1361,3210003715043230982169),(1364,3800421130838347161625),(1365,139104932995279),(1368,193520556679197),(1369,463918594066292761),(1371,14906410421716554948637),(1372,58492522448082074932014232693490655261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742806,get4 s2742806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267a26fc4df0bed 0x17943db86190bee 0xecc1ac83b68ad7 0x1c542b586e30dce) (w 0xb341f683051106 0x1c4c1f5830d0596 0xeac38682a50e0e 0x1b9c1fa8526861b)) (q (w 0x68a420c7150ad7 0x186403081050732 0x17a42f285a70aae 0x1c5442080030dc6) (w 0xc142b98883079a 0xf0c38387130792 0xa941d5870d061a 0x118c40c82088007))) (q (q (w 0x22a416688990b8a 0xff4383800300c6 0xa9418683c90786 0x19441f683ab0e1a) (w 0xebc33983a30e16 0x1c4438783ab0e1a 0x1f9438f400391ae 0x12dc157849d0caa)) (q (w 0x287c23d8a0f0b62 0x1c0c13881db019a 0x111438282a50d6e 0xf438b851112fe) (w 0x194433987370ce6 0x119c00188d7075e 0xf61c2852e8007 0x292a024c049035d)))) (q (q (q (w 0xc443ed406181da 0x40413b85848347 0x1c62080c4750dce 0xd1402640038006) (w 0xca404b836e809b 0x24c03780a30136 0x9de18f8320812f 0xa96200843912f1)) (q (w 0xc362ef89a504b9 0x1902065c3850195 0xf5409a431181f2 0x21c36781da826b) (w 0x201c109893a8643 0xf8c3f288e48653 0x52404a80d30266 0x5240a2811b0642))) (q (q (w 0x211c43043458236 0x1ee44f280028873 0x4240ed854d053a 0x1c9c3b4809b00aa) (w 0x3ec05786810162 0xd1407383110286 0x2be19081490d9e 0x2c607080d30bb1)) (q (w 0x1b22188c9650d19 0x5fc4a143218722 0x16cc4e143218642 0x1c74146824d1022) (w 0x1b240b282530006 0x1b22129c0bb0722 0x10ec20083459102 0x9ac32f86e888cf))))) (q (q (q (q (w 0x11743978675102a 0xebc1d1872313fe 0x1cba22ec71d0876 0x29da23ac71d0cbe) (w 0x152415a445d88ba 0xe042a1811e8a93 0x88c32d84e90bba 0xf3434b85490416)) (q (w 0x47e49e883d0782 0xe341c586e51221 0x47c23084131192 0x11743998003051a) (w 0x290c190871d091e 0x10ec20081bb0a0a 0x136c368872f06b2 0x7fc233411f94ee))) (q (q (w 0x47c0c187ef082a 0x100426d83210da2 0x12d208fc45d0876 0x5244a94321818e) (w 0xf3411186970cb6 0xd6441e85490782 0x1c74001828d0e5e 0xe2e0ab84610e66)) (q (w 0xe2c20a817f03b5 0x47c4c3881704a6 0x123c22e87330d76 0x10ec2008a770376) (w 0x19d40ab8474823f 0x1ba42008a77075e 0x260c361411f823e 0x10040dd848f06b2)))) (q (q (q (w 0x2fc0bb42538876 0x23bc4e6438b8492 0x11761d7868c8827 0x119e2e5862f04a5) (w 0x1b0223ac3ab0ecd 0x38c35e44b58296 0x1c9c2a386970a87 0x1cbc38e826b023e)) (q (w 0x622b9c7250e66 0x1d422efca7f11b6 0x47c393871d051a 0x1d7442045e58006) (w 0xc144eb80c7017e 0x1c7414683ed1106 0xebc1d186750e46 0xc2f283c30792))) (q (q (w 0x1ccc39582b90ae6 0x1b0a2b9c72f0e4a 0xb3406381730b8e 0x16ec4e1417380c6) (w 0xd3c320c6030bcb 0xe8c39181730e2a 0xc231872b0572 0x9ac2a146518e3a)) (q (w 0xebc33a86510cab 0x47c39385470d2e 0x15cc39987250e5e 0xebc33a45738e3a) (w 0x110c51f89fe8ca3 0xeac2b983af118e 0x18b441f82048ae7 0x151c2038a010aa6)))))) (q (q (q (q (q (w 0x1ac231802b06b2 0x265400182058486 0x1ba439382b90e3a 0xa1c10788068cbf) (w 0x222c16582db0532 0x1b64446883d07d6 0x118c0358359079a 0xd432f8732841f)) (q (w 0xebc33a83a30e46 0x47c39785730e4a 0xa442c5411f8756 0xa6610f845a850f) (w 0x116e4ec839b0db9 0x2654146876900d6 0x27641cd89668ae7 0x1e3c3ba816d00d6))) (q (q (w 0x220a2b9c573043e 0x197e05f86e707da 0x26ea339c2e9073d 0xac00146b7872a) (w 0x87c1ac88788057 0xe72360c73d0d46 0x1a6c102439d879a 0x19aa102c463073a)) (q (w 0x816102839d8a8e 0x1cd43a0820f0d31 0x81636082050cee 0x118c3d987c10c11) (w 0x18261d7867e841f 0x47a360c3a30ecd 0x224a08fca771256 0x8fc45c46cf8176)))) (q (q (q (w 0x1ecc3e084fa8dcb 0x1ac36e44fb88c6 0xe1448647038526 0x15342a987b90b96) (w 0xae41f683eb0212 0x26fc186470581e2 0x100420a86c905a2 0x47c2cf89e48e0f)) (q (w 0x1b240fd81da8e17 0x1004521871f1192 0x1f94221841d057a 0xae432f87bc83f7) (w 0x1c2a386c0f1046a 0x1c341e482cb09f6 0xd6423181730e0a 0x2792385c11f07d6))) (q (q (w 0x1a62387c6030b4e 0x1c3c1fb83cd03f6 0xfc3a4870b0e7a 0x3fc3a0811f0486) (w 0x7ee495874506b2 0x220c130846909e5 0x41408480bd0dce 0x17e42d385570f82)) (q (w 0xfb41e683f70c06 0x19543a4869907d6 0xd640fd8003147e 0x110c15c892b0e8a) (w 0x7ee3a0811f01e2 0x13da279c5430005 0xa341c343ff87fe 0x47c1c381fa8e17))))) (q (q (q (q (w 0x47c40189e48e1f 0x4e409f81368e23 0x23da09fc3e3011e 0x19a40a48713812a) (w 0x282c49587a90446 0xaf43f281db027e 0x42402a820b083a 0x1c444f285a50aaa)) (q (w 0x2ec078870f04fa 0x47c0fd870b0d5e 0x3fc121803f018a 0x1c3e54c811e857b) (w 0x1c3a388c28d1339 0x60c38342bd857a 0x47c07889d68e0f 0xd3c0ce858a8e1f))) (q (q (w 0x1aac35387178572 0x1c3c14982830caa 0x155c301826b0da2 0x1c3e08f80f1020a) (w 0x4b438cc6550d55 0xa44270821b03c6 0x4142a787d90e1e 0x9ac368811f01e2)) (q (w 0x1f042dc890a83c7 0x1386148854f0aaa 0x11c427c87c31561 0x138408486e71106) (w 0xa440e883cd017a 0x1b4415c83ed0e32 0x9ac08f80f107d6 0xf41a744e18006)))) (q (q (q (w 0x743dc87e90e1f 0x232c2d885b9132e 0xa44270821b056a 0x47c07882b903a2) (w 0xae44cb8804803b 0x67408082ae83a3 0x155c08481d10572 0x8ec38b86030b4e)) (q (w 0xb84293410181e2 0xf34149843883a3 0xb8432a86a685c3 0x7408f81010006) (w 0x265c3f486de803b 0x30c05e82af0b72 0x1e6c08f82b90526 0x1b440f1801d0e32))) (q (q (w 0x1fba00ec00304d6 0x155c08280bb123e 0xf20f1c26b0b76 0x265c3dc88af106e) (w 0x1f5c18285b10b6a 0x180c4308ab1078a 0xfb432a86af03c6 0x1b4400e87a30f52)) (q (w 0xaf40018a3f04d6 0x3c422182b903f6 0x24ac4e5401d823e 0x4542728580807b) (w 0x118c2348328822b 0x78e10d84f911fa 0x257c42f80230f39 0xa3411a82b90bde))))))) (q (q (q (q (q (q (w 0xae40f183c913c6 0x78e1f583ed051a 0x12aa065c54b0195 0x189c1828a2b08d2) (w 0x92412380230196 0x16c42d987b91022 0xae420e8123127e 0xfb41ac828d046a)) (q (w 0x193c0f1863507d6 0x19dc22188170006 0x47c00e803d0d0a 0x32c43c866a8197) (w 0x1a1408f864f03c6 0x110c40b80030cee 0x158c00e803d06b2 0x110c40b8003051a))) (q (q (w 0x19da065c01d0cee 0x19aa0fdc01d0bca 0xefc1ea82bd8752 0x60c1bf8993016e) (w 0x290c20a88c90a0a 0x118c3408401037a 0x7401e844308c2 0x210c54d40b78196)) (q (w 0x6f6164848f093e 0x6f44c284090d01 0x78c25541bd8592 0x7ec3018635016e) (w 0x19aa0f1c359023e 0x26f434085470caa 0x17d410584e885c3 0x38406984af0ca6)))) (q (q (q (w 0x22c434084d10c8e 0x136c0de848f130a 0x1f941e084bd03c6 0x2dc15e84f909ea) (w 0x180c30886350c9e 0x1a14221828d03f6 0x2de1ac86770196 0x13e434084610575)) (q (w 0x19ac13e83cd0a8e 0xb841c886bd0fde 0xaf2065c26b0886 0x32c32687e90a86) (w 0xd6405b800304d6 0x2de1d1867d0cee 0xc42065c3ab0cfe 0x32e51880cb0a16))) (q (q (w 0x28c406585110d11 0xf6251803c8197 0x212a069c9ff134d 0xf434480d3016e) (w 0x2944137826b0362 0xebc065403d84de 0xeac304403d807a 0x32e21d8034816f)) (q (w 0x1a1a069c1e7138d 0x91c12482130082 0xab43a187ad04c2 0xae42dd85a70b36) (w 0x23ba0dec28d046a 0x9040f1c29b0616 0x19ac3f2841283cf 0x1f741ac800710f2))))) (q (q (q (q (w 0x200410f8243093e 0x10ec200803d0ce2 0x27320fdc0b7130a 0x62420a84870fca) (w 0x21e4335849f03b6 0x200410f866f06b2 0x10ec200803d0ce2 0x7ec00180b7130a)) (q (w 0x16ec10f82b283f7 0x118c1ac8a010c6a 0x19c405b81fb0d02 0x2da0fdc03d1002) (w 0xebc0fd86891256 0x9be298800283f7 0x17ba0dfc1bf0d91 0xa14dc23502da))) (q (q (w 0xe8c0fd40dd81ba 0xab616484fa83f7 0x205413888a703b5 0x1a0434684010876) (w 0x7ec337803d075e 0xaee2858a8c8567 0x26ea15ec3e50d3d 0xf41d7868d006a)) (q (w 0xf6159840503f6 0x1d220fdc2890e01 0x1bac39c8745040a 0x1bf408087008513) (w 0x195a159c6f90de2 0x1be437587010422 0x14ac3b442e18572 0x7ec37543298dea)))) (q (q (q (w 0x1ce4149869e83f7 0x2740f9809086ff 0x4c4ad40918146 0x10040df41f3802e) (w 0x126428d41bf8876 0x1bcc035843f077f 0xf408f83a30ece 0x10261d5877f0756)) (q (w 0xc204826b0da1 0x227a204c3ab0efe 0x1bcc01a821f03aa 0x1d9c39d800304d6) (w 0x102401e83ab0746 0x59413e830c83ab 0x1ac10f89671196 0x3c437980350196))) (q (q (w 0x102408f83a30ece 0xeac39d800303aa 0x110c51f40cb807a 0xffa065c0030196) (w 0x3343e0885705b6 0x16c42d9845f0982 0xa4c00082af12be 0x1dda0eac0f10572)) (q (w 0xa7c54542db841e 0xa7e15c85b30a9e 0x1dec27981d50d41 0x47c01e83a30ece) (w 0x1cec06588c10812 0x1b7420441d58756 0x3c40ea86f300d6 0xf408f83a30ece)))))) (q (q (q (q (q (w 0x259a1ffc3ab0e76 0xffc13e825d02ca 0x87c38186a101c6 0xc0ea86f300d6) (w 0xe8c3b380f10e76 0x102408f803d0756 0x47a0eac0cb1182 0x87c01e806b0aee)) (q (w 0x180409f81da87ff 0x10cc21883430fca 0x134c2bd859d0322 0x9f41ff816504b6) (w 0x87c03584dd0d96 0x1bcc38186a101c6 0x102439d81d504d6 0xf41d1876701e2))) (q (q (w 0xeac06588c1023e 0x1bcc03586dd0006 0x3c420481d504d6 0xeac1d1873b0ece) (w 0x32e001803d023e 0x75610b816913e5 0x85e3dc82b90e1d 0x16e41ffc7430e2d)) (q (w 0x1742ab86030aaa 0x85a204c5530c5e 0x16c148821b0fd6 0x42441b82b30df2) (w 0xe5420481051016 0x183a10bc0f10476 0xda0eac1d510a2 0xf2159c41109b6)))) (q (q (q (w 0x38c0014409803a 0xc13586bd0827 0xabc30380d28863 0x85c23183eb0476) (w 0x1bf43808805033a 0xfb4035805b0df2 0x3c415c83290a36 0x34c29586ea81a7)) (q (w 0xfec1d182b3120a 0x32c00189850376 0x34e08f803d0862 0x76c3f2813f03e5) (w 0x2214071849f02c6 0x34c071c1630006 0x33416c843681a7 0x202c3dd854d0322))) (q (q (w 0xffa09fc06b01e2 0x85c11d88050bee 0x1be437e87010002 0x2414078813f0dd6) (w 0x136407183a30566 0xc15c80d30876 0x47c01e84310196 0x34e49580ca8003)) (q (w 0xefc08f40018002 0x1ac071c43f007a 0xd4144413f807a 0xfac3eb86ae833b) (w 0x1b5401a8205033a 0xc15c825300ba 0x172c03583ed01fe 0x15542dc85530c5e))))) (q (q (q (q (w 0x440585570c06 0x4fc08f803d01e2 0x2ae4355419d8196 0x4fc0ce87450f36) (w 0x15542ab85b90c06 0x415c880b07da 0x47c01e80f10196 0xae403686fc827f)) (q (w 0x15542dc86f90dd6 0x42407185570c06 0xae43dc83850dce 0x47c01e80f10196) (w 0x1b9a036c0010d26 0x153451b8109017a 0x3c415c888300da 0x1a4c37c811f007a))) (q (q (w 0x29bc546406d8002 0x1bd40fd8a430a16 0x264417b8175055e 0x159413084c5098e) (w 0x20dc05e805b0a3e 0x1ecc3db8a370212 0x17dc2dd85a70aae 0x1b455886030bf2)) (q (w 0x1acc34983ed07d6 0xae4078813f0dd6 0x32c01e8001023e 0x29c438d877080db) (w 0x1b448287390de2 0xe8c0658003007a 0xc135870680db 0x151c3b440bd8886)))) (q (q (q (w 0x1dd434f87390ee2 0x7405e83a301c7 0x1b422180d3147e 0x40658003007a) (w 0x251455587708003 0xf041e983e110c2 0x9242cc87e9139e 0x8d4451869f0516)) (q (w 0x139c28586c7023e 0xfc39c83ab0ece 0xf407f80010486 0x90c01f86c714b6) (w 0x142c01e80ff0002 0x1c49e87dc80db 0x225435c40bd8802 0x1b2065c06311a6))) (q (q (w 0x31c065406d8746 0x156c13c88228197 0x3a4076801b000a 0x42c082812d0252) (w 0xf342cc85550ac2 0x8d415c87cf052e 0xf400080c5023e 0x6e1d586c0800b)) (q (w 0x6c03680050ee9 0x2fc37340058746 0x1b3c4a9401b8212 0x19842aa8149014a) (w 0x91c10582230b32 0xf8c23081650a92 0x251446481bf065a 0x1a7c11a82430fca)))))))) (q (q (q (q (q (q (q (w 0x290c474828d000a 0x1dc41ac84010876 0x1dd44c2848f0e36 0x47c01e800100da) (w 0x1ce41d183ab0ece 0x24ac3b340058746 0x2672069c3a30756 0x2082094c4f50b2a)) (q (w 0x424293854d008a 0x1ce2022c0ed00b6 0x98c3dc85b11386 0x1dd408f8001046a) (w 0x1622096c3a300da 0x1cb425284af040e 0x20443e0862f02e2 0x4fe231859f0b46))) (q (q (w 0x4b4074852d0f5a 0x118c0b9876d0572 0x1da4022806d0eea 0x34c3b88359000a) (w 0x8d41d183ab0ece 0x4b608f803d0002 0x1db408f81bd0e71 0x18ac3e0872d0c6a)) (q (w 0x1da4069877108c6 0xe8c3ba8001000a 0x143c4f6417180da 0x8d415c88bb03aa) (w 0x274c05f81de82eb 0x11415c81750a82 0x19644ce419d846a 0xae40ce8285153e)))) (q (q (q (w 0x67611a804508c6 0x1cb423781750a81 0x165c2cd860d0c9e 0x8d40228463033a) (w 0x11bc19d8764808b 0x167c3d987c10e5a 0x12942578951008a 0x1db420e812d02e2)) (q (w 0x1dd4231817306b2 0x47c002876900da 0x1d9c00080d30ee2 0x161d1803d0756) (w 0x1c12022c6e70211 0xfac11a80cb0e1a 0xf400e86f881a7 0x13ec2fc412d800a))) (q (q (w 0x5c61e482cb10c2 0x408f812d01a5 0xf40b88359000a 0x65c1cb892081a7) (w 0x10ac29382850a9a 0x182c0ea869d1016 0xae41ac80d300d6 0x14065846301e2)) (q (w 0xf4000811f046a 0x65c210854e81a7 0x10ac0848295050a 0x1ac0b6860b0d3a) (w 0x8d406580f10572 0x41468740825b 0x98c33c89d282e3 0x193c05f85a70aae))))) (q (q (q (q (w 0x74c0b888fb0252 0x8d415c841d08ae 0x408f80f100da 0x20aa094c03d000a) (w 0x9842cf813f05f2 0xae4084805b0a5a 0x5c611a80cb08c6 0xb2c25f84e312f9)) (q (w 0x15343e0882b0c8a 0x5ce23182b90a9e 0x5cc08280bf02e1 0x2fc3df417181e2) (w 0x4fc3d988ce82e7 0x91429682610b3e 0x2a5c084810500b6 0x4b4094817102e6))) (q (q (w 0x8d415c80cb01a6 0x47c01e800501e2 0x78a065c4630002 0x1c12088730686) (w 0x1a3c00780010486 0x100400283950876 0x4a6204800481a7 0x41443083c90cbd)) (q (w 0x16942aa87e90212 0x2614069819104c6 0xfac09486f50df2 0x3c400082350572) (w 0xf400280cb023e 0x144f28000825b 0x1cea09fc11f007a 0x5c61d58001051a)))) (q (q (q (w 0x20bc0ee81650689 0x16c05f817102ee 0x20442aa8109020a 0xae409f859f0b4a) (w 0x47c078806d046a 0x110c01e80050946 0x4065812d112e 0x32c09686390802)) (q (w 0xde408b80ac825b 0x15742e6816b02aa 0xae42c285890a1e 0x3c43dc82630326) (w 0xeac3bd40ad846a 0xbd41e7411780ba 0x14bc2f6815b069e 0x11a405f88710a5a))) (q (q (w 0x1cb4550816b09ee 0x2b4142851309ca 0x1f3c3da88f5022e 0x1f043dc862f0c06) (w 0x15342a985571022 0x4b403581090a9e 0x8d415c841d0196 0x47c01e800501e2)) (q (w 0x79a056c0010946 0x290c05e87dd001e 0x98c23385a2817b 0x6c403580d30322) (w 0x47c0788001046a 0x23044c28005007a 0x1c02065c06d015a 0x2b446080cb0252)))))) (q (q (q (q (q (w 0x4a446040cb80da 0x1d22069c06d015a 0x32c06987010ae6 0x1b400080ad1182) (w 0x2b601e8005072a 0x3fc368801d04e1 0x230400280010486 0x1b405687a9007a)) (q (w 0x10fc22186fc80db 0xa6c3a240cb815a 0x10ec065878b01a7 0x2b408f8001087e) (w 0x34c37e40cb80da 0xf408f8001003a 0x1b6056806d000a 0x1e2c20080bd1309))) (q (q (w 0x2b41ca824300da 0xf400e80010196 0x9c4368406d800a 0x90c07f801d00da) (w 0x601e80050002 0x55c28884cb1341 0x60568001117e 0xa002ca27136d)) (q (w 0x6640d9401d84d6 0x1b60c6885a807b 0x2162056c3890411 0x124c11240bd879a) (w 0x1eba065c4a5095e 0x168400140d381c2 0x26c025833c822f 0x13602680870a52)))) (q (q (q (w 0x1f8c16987a1120d 0x52435a8081123a 0x3c40808104823f 0x7ec14684128203) (w 0xa094c6eb09da 0x28dc374412d84ae 0xabc37885b5115e 0x2ec09487fb0ce2)) (q (w 0x3c4374413f8dd6 0x55e0fd82ae82ab 0x76c04788c305c1 0xe8c37886b3110a) (w 0x1c0409f86e907c6 0x1bac0ab83a30006 0x1b8c409408f9076 0xfac08483ed02af))) (q (q (w 0x1edc457883b02aa 0x1bb404785b10b6a 0xe8c378831b0df2 0x13da047c0010dee) (w 0xfb40d388830ad6 0xb7c18d86f90dda 0x9c4d4415b8dc6 0x31c46988b30aa6)) (q (w 0xc1444187150dce 0xa3418d86f90dda 0xa340ad83ed02e3 0x1bdc37182df0dd6) (w 0x1b9c469415b8002 0x11418288830e2a 0x193c2ab83ed1106 0x1be437686e302b6))))) (q (q (q (q (w 0x437b83eb0636 0x41432f8108808b 0x56c075817082b7 0x1142f4855707da) (w 0x1be437682df07d6 0x1bac00086f70636 0x15542dc89c2808b 0x14cc2d982ae82b7)) (q (w 0x20ea0b8c28d079a 0x1bc4380808f008a 0x5c434940458746 0x1bac38087fb01b2) (w 0xe1c374408f8176 0x4a437886eb027e 0x1c0404786710746 0x4a611f8002811f))) (q (q (w 0x17a209fc15b0215 0x1bb437386e30ac6 0x149c37580010dee 0x5ce00086f705be) (w 0x1bdc16f88a10a4d 0x5d61d186f10002 0xfb444183f502e5 0x1bb41d7867102aa)) (q (w 0xf0c1d186f10df2 0x5d20b9c7010792 0x5540ed83f5118a 0x5cc13e83af0ce2) (w 0x23c1d186f10d66 0x1c041e686930782 0x5d63f28a1082e7 0xebc338870b0dd5)))) (q (q (q (w 0x1ba438083a30de2 0x180c2ab8100833b 0xac4374823b0e2e 0x19c40aa86eb0df2) (w 0x1bc43808173075e 0x52449b41018746 0x96c32b81ef03f2 0x76c37484cf0422)) (q (w 0x12742888509110a 0x1bac35986f90dda 0x67400181010dfa 0x1140ba83af0ce2) (w 0x1c0404783a30de2 0xabc06685b0808b 0x1bdc37482df011f 0x1bc40aa86eb0002))) (q (q (w 0xe8c02281fb1076 0x40614e8002808b 0xa0aac1870005 0x964001417382f6) (w 0x5ee12d800282eb 0xa0c3c25d0005 0x35400140df81be 0x396072800281ab)) (q (w 0xa0c0c1810005 0x60c001419d849e 0x6260c480028307 0x9c20c5c18b0005) (w 0x90c13941b38486 0x6f612182a88377 0xa0dfc243054d 0x205c00141d38542))))))) (q (q (q (q (q (q (w 0x77e442800283ab 0xa03ec07d0005 0x238400141e3909e 0x2e605c800283cf) (w 0xa0f7c9330005 0xdc00140338066 0x7ee50c8002806f 0xa102ca130005)) (q (w 0x35c0014207942e 0x846208800281af 0xfa10bc7d30005 0x90c059403f8486) (w 0x89653380028167 0xa11fc2431089 0x15b400142419366 0x91e5148002848b))) (q (q (w 0xa127c24313fd 0x2024001425391a2 0x73e12181ce84af 0xa12cc8d50005) (w 0xcc4001425b92f2 0x98648d800284bb 0xa131c98f0005 0xc34001426b93be)) (q (w 0x9ce372800284e3 0xa121c2430969 0x22dc1804003854a 0xf8c0f94279836e) (w 0x77c511428587aa 0xa560f384168513 0x2a2a143c283050d 0x155c084805b148e)))) (q (q (q (w 0x3c443086030b76 0xa860a583de853b 0x206412f84c510fd 0x8d4145895e84bf) (w 0xa2c15e8774854b 0x3fc4d342a7851a 0x88c38442a98ee6 0xaf64d387728567)) (q (w 0x1ce2125c1290495 0xf3429942a7854e 0xf1454242e1852e 0x29b423b88c885eb) (w 0x62420d42f787d2 0x16429e42f988f6 0x5ea186c34f104a 0x20449b41898312))) (q (q (w 0xf8c4b54329831a 0xcc6073812e865b 0x1bfa19ec77d0725 0x270418043438746) (w 0x19c414e86e8868b 0x29bc24e86fd075e 0x142c4918a8d0782 0x1bac37686b30df2)) (q (w 0x1bcc02283430de2 0xaea14ec6ff140a 0x11414e869307ca 0x281437986ff0d66) (w 0x7de28b81f6808b 0x1e9214ec9510f25 0x7ea0f2c33703ca 0x7ee1ed83ab0dc2))))) (q (q (q (q (w 0x7ec19bc3ab0f4d 0x128c0b181e283f7 0x148a0fdc7f103f6 0x52c1fc434381d2) (w 0x1464281434f87b6 0x3c43e886ad069e 0xeb4127868b0f2e 0x18fc1ed83ab0dc2)) (q (w 0x217a127ca9303f6 0x25a1a7c2350516 0x8d442f4097829a 0x386070811e86f3) (w 0x47e225851703a9 0xf841e98aab1289 0x75436382ba83ab 0x22241e082ba83ab))) (q (q (w 0x1b1c4918359091e 0x7543b88045043e 0x1b142a943858e72 0x226c216810b083e) (w 0x11d21cbc21f00d6 0xf6c4e74385870a 0xefe273850b0d8e 0xefc3b382a70871)) (q (w 0x1dc436389cf0782 0x1ce428584e703aa 0x91c1c7822483ab 0x139c28581d5003a) (w 0x221a0eac3850d8e 0x734022422586ba 0x60e0c18044839b 0xa9e0c6897303b5)))) (q (q (q (w 0x21b2039c0730089 0xb842fc43858332 0x7260e48044877f 0x2a21e7c0010f01) (w 0x104c09c40a98046 0x176c0eb82c087ab 0xf6e1d7876083af 0x1aea1efc66f0581)) (q (w 0xb0400085f31566 0xf863b083df03ae 0x71c11680670c45 0xf7c0af892900aa) (w 0xf8402285d90896 0x175a0afc2c10dc2 0x17743ea80f1076e 0xadc00c838d091a))) (q (q (w 0x17cc1ef81d70ba2 0x57c16086e10002 0x1afc0ae83868033 0xb0433783a30bb6) (w 0x6422289af0bae 0x1aec2ec82c71252 0xe4410340198582 0x26240cc804482bb)) (q (w 0x19bc0ae801d0bba 0x17cc1d185db05be 0x1d8400c82c10002 0xd5455583188033) (w 0x175c2ec86e108fa 0x47e08f85d882bb 0xd40fb844505ed 0x145c01b83ab023e)))))) (q (q (q (q (q (w 0xc2418783150c76 0xd62eb85d902ba 0x17fc54384e70165 0xb1c01a85dd01e2) (w 0x57418782c50032 0xf6c2fa85d30bae 0x439f40198462 0xde07f803e806b)) (q (w 0xd8201fc457039d 0xc1c34a40b38a2a 0x2600480ae823f 0x1b2057c4530ec9) (w 0x58c12c406d8016 0x57e0a485de82bb 0xa220e7c00b0651 0x112c02241d78292))) (q (q (w 0x81e113804483ef 0x112113c2290089 0x5cc022417d82fa 0x8a6224804482e7) (w 0x112118c4470089 0x11040224259887a 0x8b611680448513 0x11203dc07b0089)) (q (w 0x1dc022407980f2 0x1c6038804480ef 0x1120c0c1810089 0x5fc02241a98352) (w 0x6160c2804482ff 0x11200ec01d0089 0x70c02241c5838a 0x72e0e580448387)))) (q (q (q (w 0x6b2022c1c70089 0x6c40d541ad8362 0x63e0d8818e8357 0x113a0e3c1b104e9) (w 0x6c40d942758362 0x6ce0c184168363 0x10ba15bc1af0089 0x176424c89250586)) (q (w 0xb062ec8289058e 0x20f2161c1f71211 0xb161a883c908e2 0xf6c2fa83870bb9) (w 0x176c00c85d3051a 0x74484401983fa 0x642ec81fd83ee 0x17cc1ed85f51566))) (q (q (w 0x17843b085dd0002 0x2433242c78ec2 0x11fc09040098d46 0x81c03b80a48243) (w 0x31455042f78106 0xc26146868b0d5a 0xc3e3cf80010f21 0xc5600083af0d05)) (q (w 0x34a18cc22703b5 0xb1a069c30707ae 0x3600b8013001a 0x4e23c82d10835) (w 0x1554418814f0ccd 0x1d1c146824d0b32 0x219200bc0bb0d16 0x125a0a7c6671466))))) (q (q (q (q (w 0x16740dc819b004e 0xb7c2f185790dc6 0xca641f887500d6 0xeac1d0840b0ee5) (w 0x24b400b87aa86ab 0x132c26881650306 0x11e411888c90836 0xb441d6830b060e)) (q (w 0x5e1aa83ab07b2 0x582126c85d0499 0x586333814f1382 0x93406286ad0112) (w 0x1a2c0b28183051a 0x28dc090424d85be 0x206445786e3020a 0xb7c2d885b50f6e))) (q (q (w 0x354163803b055e 0xa4c05d83fb0ebe 0xec20687308077 0x199c04486ad0526) (w 0x134405d802f1492 0xeb4345824d0832 0x1d1c3b9879705be 0xe8400b87a706aa)) (q (w 0xeac3d583d905a2 0x53c1118488805f 0xba01dc3630cce 0x1e9c01d83331206) (w 0x1e5c16f8747002e 0xe843b983ad0d16 0xc2c1d583d905a2 0x1ab41498832805f)))) (q (q (q (w 0x1d1a01dc7ab0e8e 0x2782090c7ab128e 0x30c18e424d8922 0x220c2d586e70216) (w 0x22bc31786e3049a 0x16d42db87b7107e 0x1e7c20281210b62 0xf1c35682df0ebe)) (q (w 0x1ab4149803b09f2 0x13e201dc7ab0e8e 0x13540bd827d076a 0x238c0c184130726) (w 0x2644398412189c6 0xddc09086430f6e 0x1dcc16f83ad0d16 0xc72090c3ab0742))) (q (q (w 0x16ac373810b13ea 0x18bc371824d1106 0x192c2ab87b7107e 0xb7c32786430c92) (w 0x170c1a68494863b 0x16c373852f1106 0x9f41ea433380c6 0x17ac1b0c4f9121e)) (q (w 0x54c1998301069a 0x1d7c3cf83f3029e 0x54c1b0414f8246 0x89412686670bd6) (w 0x48c3af879f07e6 0x20fc371814e82a7 0x54c314862d0f6e 0x101401d8121063a))))))))) (q (q (q (q (q (q (q (q (w 0xeb4345875f0f3e 0x1d1c1d0877305be 0x120c15f83ab0f56 0x1e5c18d802f08c2) (w 0xeac00b87a706aa 0x90a00bc3d905a2 0x3c420683090176 0x1cc43d5828d0d16)) (q (w 0x6cc24182bf090e 0x1dcc18382591192 0x47c1ec83a10802 0xeac1d680170616) (w 0xa3427f402f85a2 0x1a2c03580370f56 0x104c38186ac806f 0x9f454081870f56))) (q (q (w 0x3c44b388cb02ca 0x87c01b8731038e 0xe843b9802f00d6 0x1e9c20083ad0d16) (w 0xeac1858017023e 0xe4a00bc3ab0e8e 0x1cc163402f84d6 0x3e407b82c6806f)) (q (w 0x10040c288768077 0x89c0e640f784b2 0x144c426830481f3 0x2502090c8f108d2) (w 0x1c408c414f8b5a 0x54e10380870233 0x4ba0c2c6e30dcd 0xf8c48e424385e2)))) (q (q (q (w 0x89c25d426b8e3e 0x22aa178c23108f6 0x1cca184c4990972 0x62185c7991566) (w 0xc7600a800b0022 0x35a199ca650609 0x1340ed434d82e6 0xd564e4800c809b)) (q (w 0xd8611882f903b5 0xd8e0c1826901ad 0x321e3c97111e1 0x4416343d5812a) (w 0x76a005c0150016 0x237a008c269069a 0x9dc0ab401580be 0xd641f689fd0602))) (q (q (w 0x70a02fc7b705be 0x76c3d682070322 0x5cc07c4157863a 0x80c193836e81f3) (w 0x9de04380a50682 0x9da18ec9190cfd 0xd9c0064277840e 0x268426583091036)) (q (w 0x292184c4510a2a 0xc9e0a48087040e 0x218a1a6c2070e25 0x12640ed894b0632) (w 0xd9e28a84510512 0x5ea1ebc32b137d 0x62206fc0df11ce 0x142426781018202))))) (q (q (q (q (w 0x27ac44881aa8313 0xf7e0f1895c87b3 0xd521f0c28d104d 0x57a1aac1cf00ea) (w 0xf941be82a3101a 0x76c10385288547 0x26dc2848095067e 0x1dc2ec433f82c6)) (q (w 0x5cc13b43e980e2 0x58e0b181db03be 0x1fd413bc3d30019 0x621e9c47d0df6) (w 0x1c403b81330236 0x8b44e483e30112 0xb1c04481188033 0xd82099c0e1001a))) (q (q (w 0x8c4022436185aa 0x13c02383e38306 0x4ca023c2eb073e 0x60c16d404f8292) (w 0x95c0ba827d02ca 0x27a099c0d50252 0x2a2a04fc2f7027a 0x81c04d413d8952)) (q (w 0xb041b880770106 0x50c0ed80fb068e 0xe7c24f880d0282 0xc2204dc00b05d2) (w 0x38207dc00b0512 0xe7a0a0c149039e 0xb1c4d680fd009a 0xdf40c681490282)))) (q (q (q (w 0xf6a026c00b0172 0x1c7c48e40db81b6 0x50e0a889c88283 0x28a0a8c28d10a9) (w 0x28e0a489c907aa 0x28c0e7c3650019 0xb0611680a39392 0xb0216dc00b1441)) (q (w 0x199c02a82c18292 0x1fd2174c8310216 0xc261e082eb8016 0x1c24333820b009d) (w 0x2404121800f0566 0x12443f281f301a6 0x3e19a87a70f2e 0x34c241848d1239))) (q (q (w 0x26b40f989810162 0x139c1be800f0fca 0xf041e8800b066a 0x1d7c3cf812309da) (w 0x2914112400f8612 0x1f940f982a30cce 0x2c3d383a50d16 0x3c18d831f0646)) (q (w 0x203c0ab400f8612 0x22412180710232 0x52407081f31202 0xe9439881bb0546) (w 0x2892027c00b0f4e 0x2c1be89ad0162 0xe8c1da800e8113 0x1cc4062834e801f)))))) (q (q (q (q (q (w 0x158c2e740d38d5a 0xe5406989ba81c3 0x1a2a007c3a3001e 0x225417440d3874a) (w 0x13242e341578e22 0xff41b682fb09de 0xd2c16e81410f1a 0x220c1bd82c9066a)) (q (w 0x31c438852f123a 0x1f940ab80bf0176 0xe5439882350c6e 0xf0c1e4875f0f3e) (w 0xf3406987970d5a 0x55e1e0800f0f56 0x71200dc01b13ad 0x8d42f781650b26))) (q (q (w 0x3fc3d587310376 0x34c0ab83190512 0xcca069c00b001e 0x1cb44ab84a50676) (w 0x1e343e0862f08c6 0x270c0a085b30b6e 0xfcc4d680b10136 0xd641be875f0f3e)) (q (w 0x1e2204dc7e50f4e 0x1c840cf88110f82 0x7742d980c7017e 0x270c42f81070aa2) (w 0x26c3cb863703b6 0x1d7c3cf8731046a 0x2c35b87a7051a 0x50612c84148137)))) (q (q (q (w 0xf0c35680d30135 0xf043d583cd0792 0x452007c3a3001e 0x1ee439087e10ab2) (w 0x16c40748023033e 0x41c2f7855110be 0x8e14682351386 0x10c4a880bf0241)) (q (w 0x167408584af0f4a 0x15e4457862f10f6 0x16d42db8811107e 0xd6436e87590b66) (w 0x10e035828d043e 0x26e0f5811f0c75 0x1542069c1670429 0x1e3404d87970332))) (q (q (w 0x1e9c3f287310536 0x1adc3cf875f0086 0xf341e183a30d5a 0x884333409b801e) (w 0x2604512891d08c2 0x1fd427387a70162 0x1e5c005837d135a 0x26c3d5800f0782)) (q (w 0x173c46e41158d5a 0xe5c05d8853123a 0x1fd43d383f5043e 0x1ac04d87ab0782) (w 0x45608a800b001e 0x25ec2dc87590f4d 0x42c0b2878d0aaa 0xa2c03588b314ba))))) (q (q (q (q (w 0xbac3d3411f818a 0x31408f8797072e 0x1eac00783c1022a 0x3e1d186b70136) (w 0x3c04dc3a10f01 0x1c4163400f8746 0x1454150800c822b 0x18f2059c14b0166)) (q (w 0xc8208fc37300d6 0xb1a090c2dd05c6 0x9c1674157901a 0xe8c00787468377) (w 0x14842e58278801f 0x1ada0f9c55303d7 0xa74403421581fe 0x206431789710afa))) (q (q (w 0x12f427184e508d6 0x216441e85f70bfa 0x1e7c1ac8861131a 0xa2c21c42218ebe) (w 0x1152112c7a7001e 0xd7c33342438a5a 0x13a13cc7470f4e 0x9e41f283830112)) (q (w 0x1e9c43086030b4e 0x1eaa027c00f0f02 0x180c2dd804f1386 0x1d1c3d3800f10c2) (w 0x1d1c11286ad0f02 0xa2c157404f8f02 0xf4c0b887aa8113 0x1a2c35680c50e8e)))) (q (q (q (w 0x22b417542258016 0xf4c3d542798df6 0xa76005854f05c2 0x89602782250f01) (w 0xba2150c3e505d5 0xa34299854f0fca 0x3416d89368547 0x8b43f281490032)) (q (w 0x190400786b10cce 0xa843d582a30176 0x8943c08747001e 0x202a027c68b009e) (w 0x180c16c85570662 0x1ac0078861111a 0x1e9c02787810d16 0x1ac14e810a844b))) (q (q (w 0x3143c08225009e 0x1eaa14ec6ad0d16 0x1ac085815b0542 0x894027868b0e8e) (w 0x9ac00642a3853a 0x63414d89370f1a 0x5243f282db0e62 0x1eac14681c10cce)) (q (w 0x1d1c005800f0542 0x1e0414e82a30176 0x3e1d08225009e 0x77a027c00b03b5) (w 0x2c0f141db8016 0x636005818c83bf 0x35a0f1c00b0409 0x2c10b40d78016))))))) (q (q (q (q (q (q (w 0x69600581a4840b 0x2a3210bc00b048d 0x2c4c042258016 0x75e00581d6848f) (w 0xa9a135c00b0575 0x2c1b1429d8016 0x4600580108547 0xd9a153c00b0631)) (q (w 0x2c1ef42b38016 0x2e00583608577 0x7aa007c215001d 0x1ac444485fd091e) (w 0x7ae10f835900d2 0x13a05ec2970179 0xe8c0074215890a 0xa3442383f6801f))) (q (q (w 0x71402481cc852f 0x8bc290853a8093 0x22ec16681e10aa6 0x47c45989310216) (w 0xec208fc06b02da 0x78600781c587e6 0x20fc0dc81bb0605 0x12b431a862d0afe)) (q (w 0x14f437381d08373 0x278c2068305017e 0x1e0c078835907da 0x6ee1f683eb0792) (w 0x201c0e8c1dd009d 0x10040a042cf87da 0x282437389e28283 0x3143e883cb01d6)))) (q (q (q (w 0x412062c2df06b2 0x16c29e815b82b6 0xfac1f68527060a 0x14f409f42e185be) (w 0xfb44f183050dce 0x1c2c3b9413f87d6 0x2a543d58731001e 0x7843c087470d16)) (q (w 0xba629c82b483c3 0x28ca181c5c113c5 0x2ca184c0550582 0x20f2059c3dd0fca) (w 0x254048431988da 0x25c48b81108123 0x33c06d431f80f6 0xa2c1118828819f))) (q (q (w 0x36e3a38731046a 0xbac1e088470d61 0x26402b88708643 0x294c558812513c6) (w 0x16dc2dc853f0fd2 0x36c15a80c10192 0x1d7c19087a70446 0xa2c00787730f3e)) (q (w 0x1ac202bc35b0e8e 0x1eac1e680998c82 0x13a02bc74700ae 0xdba04bc097040e) (w 0x5f41a0803905a6 0x13c10382f70106 0x25c067807b029a 0xfcc09180570cce))))) (q (q (q (q (w 0x22c05240c183c2 0x32400f82fc8117 0x278c1c988710592 0x1fa41fb8ab10782) (w 0x16d42dc8811107e 0xabc07a839b0b66 0x1d84053838112be 0xd6404b80cf0182)) (q (w 0xfcc3cf875f0f4e 0x78411a828b0246 0x1d1c39880570cce 0x143200fc00f0ee6) (w 0xd9404a80298052 0x11f417588ad009e 0x534091801f045a 0x7e0f080570cce))) (q (q (w 0xf3404bc359052d 0x80c230883c814b 0xbdc041817d0692 0x1eac1e6814d009e) (w 0x157c15740c1845a 0x51403f81130256 0x5da03fc0930232 0x20443d989e30712)) (q (w 0x3d42d980c910e2 0xabc0b881dd097a 0x29c027894f12be 0x30451a807f058e) (w 0xf3405287a7045a 0x53400f87ab037a 0x1e7c3af80570cce 0x8d4145812303c2)))) (q (q (q (w 0x3c3b987470e62 0x59c01e8a2a803f 0x2ac42c380d10c42 0x15e431787e90962) (w 0x16e443c82e90f72 0x87c2d885b50b6e 0xa2c1ac875904a2 0x8ac014403d846a)) (q (w 0x5340278365012a 0xc841758667115a 0xa943a3402988fa 0x13940b5819680af) (w 0x253c2f7855103ba 0x1eac02b80f3009e 0xfb401e87a70052 0x7843cf875f07d6))) (q (q (w 0x1cc411a828b0246 0x1d1c00f800f0ee6 0x13c1008246803f 0x51c1f284e701b2) (w 0x78400f86ad0053 0x217c02080a8807b 0xa342a885ef020e 0x78407f803d0f56)) (q (w 0x1d1c3988235003e 0x201c272894e803f 0x7c53e81e0807b 0x15e16f8384803f) (w 0xfdc30185bb0111 0x15341d3407f818a 0xe9c07884588113 0x223425e84de814f)))))) (q (q (q (q (q (w 0x3061d7801e8153 0x82062c56f047d 0x88c3db8819107e 0x19dc2fb85fb043e) (w 0xf0405383f71112 0xd64491826b091e 0x1c72010c0c505be 0x1cac33a872900fe)) (q (w 0xae400083590042 0x1a242b7872e8043 0x3c00f81d50042 0x17dc539826a8043) (w 0xb7c273850b0eae 0x1fc078869680ff 0x4352866b0d56 0x8400f800f03aa))) (q (q (w 0x1d5c04440218182 0xb7c273850b01e2 0x1a8439280010ef2 0x3c0ea8021063a) (w 0xefc1d44021803e 0xaa4433877506b2 0x1e62044c00f0ee2 0x1d22053c6830fda)) (q (w 0x3063f680f10fa2 0x30434680a50ced 0x7c1d78001014e 0x272a052c0210112) (w 0x22405287a90fda 0x2f2052c01f0042 0xb7c1ac83a90152 0x1ca43998651079a)))) (q (q (q (w 0xae404480a50e5e 0x226010801f0002 0xf341d984df0751 0x3ac077813e814b) (w 0x5444c680a785c2 0xd64353869b0d32 0x3c34f80010d4a 0x2a635786ab003e)) (q (w 0x22405483af0cd5 0x1c92044c021003e 0x1a8401088c10fda 0x7c007831d0ece) (w 0xeac00f40218112 0x1dd2010c0210113 0xf9413540a983aa 0x7c0108749017b))) (q (q (w 0x405e8798818b 0x1fe078807e8193 0x33e00f80bd0041 0x3405883250725) (w 0xc9c10383410232 0xcfc266804f010e 0x13a043c1490fca 0xe1a068c14902a6)) (q (w 0x19a4068815f04fa 0x1ccc078852700ce 0x314064835905be 0x2304010800f0152) (w 0x90a06cc01f019e 0x18c2dd87b70dc6 0x223430185f700b6 0xb7c06c83c110c2))))) (q (q (q (q (w 0x33c3b187a31182 0x7c05480210192 0x1172031c0c5001e 0x7c03180c9819e) (w 0x1e6416f89d880c7 0x7c0548001019e 0x3160628063001e 0x43bc8ab30e49)) (q (w 0x31400f800f0152 0x18e00f80c900c6 0x18c01080bd0f51 0x18e00f83ab003e) (w 0x6fa062c00f0e71 0x2c40af811b14aa 0x21e043807107d2 0x34410381bf02bd))) (q (q (w 0xab41c540c98396 0x9f41c9859b13a2 0x57c1c085cf0b8e 0x1c41f483010162) (w 0x136c26c80c900aa 0x13b40108001010e 0x21e00f82b900c6 0x1712058c34d009d)) (q (w 0x2c402a8301019a 0x6ec14280868163 0x19743fc80b10e82 0x10943e48191033e) (w 0xae417382df06b2 0xd4091823501e2 0x314031801f0042 0x8a043c73b0e3a)))) (q (q (q (w 0xf0c3ef849103ca 0x1d2c2f280970c6a 0x1c8c146898d0eda 0x18c04380010ed6) (w 0x7c00780210246 0xabc4cb853c8043 0xc14394828d081a 0x43aa8791131a)) (q (w 0x21c031828d003e 0x8e01083ed07d6 0xfe01f87cd00b9 0x263401f82b9014d) (w 0x8c031828d06b2 0x932010c0870042 0x1c92011c2e50ffa 0x1d9c03180870e16))) (q (q (w 0x1612010c021001e 0x2fc438813f058a 0x18dc213823b018e 0xa3411a80f1081a) (w 0x18c46c87450e5e 0x7c00087950f36 0x1dfc3ad800f0ee2 0x193c4b440218042)) (q (w 0x87c1cb804310a6 0x18c0358739051a 0x43b5876d0e96 0x7a01fc00f003e) (w 0xa3422d4043806a 0x21e031806b0086 0x17f402e82b90619 0x21ac2e585570c66)))))))) (q (q (q (q (q (q (w 0x21c16f887d0b9e 0xfe010803f00c6 0xfbc1a984691401 0x192431689690f4a) (w 0xa3410f89950652 0x1de43bd874f0e76 0x3c01f87670002 0xfe010801f00c6)) (q (w 0x43ca8aa90e5d 0x7c000879511b2 0x8401f800f0ee2 0xfe400801e8043) (w 0x278c2d580e10929 0xfc1468159131a 0xb7c1d7868500c6 0xd6400f82bd062a))) (q (q (w 0x21e0078021063a 0xba419984e510ad 0xa341f683eb02b2 0xd641d78685007e) (w 0x18c51e82cb08c6 0xaf418a83fd05be 0x84007831d003e 0x7c01089cb010e)) (q (w 0xfe19485b48043 0x8600f83ab0041 0x1dc04087a10581 0x2a4146837880c7) (w 0x270a040c00f003e 0x62043c067068a 0x3404386610292 0x48418283350696)))) (q (q (q (w 0x2ec3b683c90786 0x2a407f88670fca 0x1d9c31b80810a7a 0x8d4000876b0756) (w 0x31400f80210e46 0x23aa043c00f0e96 0xbcc006849d06ca 0xb040a480710032)) (q (w 0x1f9404380990cc2 0x1c8c04080bb10ce 0x8406283ab0ece 0x3c054800101fe) (w 0x25fc3b44019803e 0x2a407f829b0362 0x8400f80c50032 0x660078723001e))) (q (q (w 0x1a62040c5170e91 0x139c00c81a51546 0xf942b78698810f 0x9f404340979272) (w 0x2043a4871d012e 0x20600f80210032 0x15403382c10cb9 0x21c2508108810f)) (q (w 0x30434c80f10fca 0x7c000873f09da 0x20438e80210032 0x1de03b81148103) (w 0x24e2031c063058d 0xe1c352827d07ca 0x7c0008799054a 0x21e00c80f10042))))) (q (q (q (q (w 0x69204bca990031 0x9fc1c3409989ce 0x14b415080190d4e 0xb7c11a84270c6e) (w 0x20400c80f10fa2 0xb0433440a78042 0x1532058c05500ce 0x1f940588109019a)) (q (w 0x29c35782df01e2 0x8404b80c7017e 0x3c404387d10572 0x6204bc0810032) (w 0x25e04b80810e16 0x248c112849d04ed 0x8439980a788fa 0x1702058c097003e))) (q (q (w 0x3bc09f83c90a6a 0x306146815b01d6 0x22bc3f4801b0605 0xa344e185b50b72) (w 0x1fa42e0813e8037 0x270c00d85b901de 0xae400c80c1017e 0x1c9405880810e56)) (q (w 0x7c2888089012e 0x2acc53b401b8042 0x2261d587788103 0x640218ab30e39) (w 0xa6c3c240438036 0x84394808712fe 0x10c0d8801f0002 0xf82043c0ff0036)))) (q (q (q (w 0x8bc18284e50792 0x34c1f683eb0b12 0x14bc29680990616 0x31c34b81950336) (w 0x47c52e86130472 0x14444bf872702da 0x840438ab30e56 0x6400f80010572)) (q (w 0x6c02181b100d6 0x4044404381fe 0x7c0218081003e 0xc5400cc01b0032) (w 0x16fc417401b803e 0xb0a021c2350492 0x144405340818776 0xbea043c01f0042))) (q (q (w 0xb241fd848f04da 0xd2420d8415096e 0xb7c178817f08f6 0xd4418c4089844e) (w 0x9ea04bc3cd007a 0x201c10484e50c32 0x10c2ea83890156 0x25c06685910c0e)) (q (w 0x128c133819f0342 0xa3411a868502b2 0xb7c32880870d1a 0x2041d7800f057a) (w 0x8400c831507fa 0x67c2a84099803e 0x2b204bc28d012e 0x16442cb88190c1a)))))) (q (q (q (q (w 0x3cc07a80970086 0x22434083fd0132 0xa3434281590946 0xc5432880870d1a) (w 0x7dc1d7800f057a 0x8400c80810a22 0xfb402781dd003e 0x6400782bd07d6)) (q (w 0x6c44bf86808087 0xaf4010801f126a 0x6433a800f0032 0x6c021801f075e) (w 0x3e00f8019016e 0x55a00cc9ad058d 0x6e1be871f0fc6 0x23b200fc093058d))) (q (q (w 0x201c4b180218792 0x1ec4ea40438b16 0x4d4196800c80f7 0x21e00781de8103) (w 0x3740c18269030e 0x3c15d4089801e 0x2664ba804e812f 0x1b3400784e703be)) (q (w 0x2243d3821f06b2 0x2462044c3af012e 0x259445e8089075a 0x3c001804e8113) (w 0xdf416a80188007 0x25e1d187aa8033 0x85420c838d06ad 0x3c0c1817b09a6)))) (q (w 0x29c1c78098814f 0x25c0ef809709ce 0xaec04b4099801e 0x71c10840a7801e) (w 0x24544aa40ab801e 0x87c035819910de 0xdf43cb8731015b 0x163))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,16175128805),(2,1153058959668330695),(4,1026901535856230416),(5,1085493413203574824),(6,14631420108),(7,53),(8,86321930862632),(9,1085495068914720932),(10,1477242804748034053),(11,15369773261),(12,1040457422433984658),(13,69219120722232881943052434),(14,136901613223976),(15,80274080784516),(16,123315045764145496264917058),(17,4169450606049742217295),(20,16979828889),(21,8412152194057900466201),(23,8117450199125244149812),(24,1116978477883990077),(25,68916889231285581740482612),(26,16710942784),(27,689131016531509288),(29,10268893316),(30,170158797699029966205144363589583417737245),(31,794788638750809877383083270169),(33,517249969098023313576881591726301948264492),(34,8560081975006121230376),(35,4888627756005556645476356460019752),(36,8560325179282409422888),(38,1085485718233554996),(39,172),(41,7305658333200229924999),(43,31133049948863736691630088),(44,1261055727171215367),(46,202326246514785),(47,37729248601662889456968688040139439198548542373913),(48,1261038133911388167),(49,596735461761282129832096874536),(54,8892267480221159112837),(56,79723788034088),(57,84121834545192),(59,80274080735272),(60,84121834528808),(61,6789090952341408063528),(62,828760199582089268),(63,626472919680101514517213011993),(64,7600905323069748445329),(67,2072765),(68,15369183356),(69,62871706577759590912499848),(71,3210048756537532801046),(72,515045625780875495203341926532),(75,16913195132),(76,125908510801960),(77,16644759648),(79,4219177004745136744132275436822568),(80,168797668150216573936684183444274720972806),(81,72845824204919051025260680),(82,170158299258831290346124376510185773178905),(83,132506520838268),(84,136903559970902),(85,1139547055703916585),(86,4361238033757563871141476685914137),(87,4095636594410358423596),(88,614087780652785369311187640345),(89,16175079581),(90,14020088508101261893661),(92,118208037281844),(94,16980582557),(101,61150653938432733937399144193888419856),(102,1860034479557894166),(104,86321394671656),(106,10000425012),(107,828752501926993972),(110,10268876852),(111,66497856856305024539598900),(113,76171182099815391845687382),(114,10000310324),(123,127008962027560),(124,72846340749789057327202344),(125,1085494518890553384),(128,8449410521610939695156),(129,2951794317512816099336),(139,63475837256996001871011892),(148,12013690932),(150,3732404118460760474107254697328692),(151,14430027926),(152,4169401060402500149270),(153,8458319457476358025191853509738536),(158,53174799168548895386719700154031742982),(160,1062976521021718568),(161,72845344589571485041041544),(167,1000349247404609903721594560550),(170,95118829854772),(172,548888),(174,72544109497576520995094580),(176,74958713987345482345054233),(177,594278924606546199637637103656),(183,1603336999258103813),(185,95118829191208),(186,828760198978109492),(188,10773348927599102173188),(189,846774597487591476),(192,90718635196456),(193,125905154768936),(194,119998505633616957727252489),(195,846777896022474804),(196,77380034136934785888714804),(197,125905155432500),(198,16174686353),(199,1026915284114505769),(206,101716839407668),(209,140753596367067),(211,1540298698364862486),(212,127004801294376),(213,11208278057),(214,15436406825),(215,15436406918),(217,8560320698773867495464),(220,6571780519281169461847835686543368),(224,3579082717203525869585),(225,6789194543930004275240),(226,136353804386401),(227,136351858229289),(228,8560118003803140194344),(230,8560118009300698333224),(231,1085487370991141009),(232,45),(233,139100905775156),(234,139104932773974),(235,990878239617589300),(236,197367706468360),(237,12684861492),(239,16980090932),(241,16980516916),(243,1022418281489924148),(244,1657386790648389669),(245,571996606628054973955877183505),(246,126034501461787381667758092),(247,990910128676118580),(249,695794241688064404482488082440),(253,16980385844),(254,136905371320360),(258,139104932896820),(260,7261379967809664439706084396597314),(262,175926222905385),(263,15385147569556372815908),(264,139100570230836),(267,1153060609606778932),(268,1441220604597739537),(272,74958013011088825471696956),(276,136904835899432),(278,132503030603816),(280,132506789388328),(283,1441187617906696221),(285,562985691509088278),(286,16644841496),(288,1139536060789006388),(290,1062975421308510260),(291,139105000063133),(293,707147614802567220),(295,1139536065151549495),(297,846777896962039860),(298,1585329197751574557),(299,103366442246196),(300,128108608659496),(301,8892375604550803234868),(302,81922609283096),(303,124833028320445410427871270),(304,69217939977452939333476404),(305,1139528916379344948),(308,101715093651496),(311,84672462872628),(312,8560320677882342178868),(313,103365100068916),(314,1080992019110461481),(316,16980574449),(323,15089999660526313381934),(324,132506789404712),(330,70126147029240944149037108),(332,4169256927622238248980),(334,8892267480221964443784),(335,125732196242424327087267862),(336,16980517021),(337,1031410636598706216),(339,16174686248),(344,563012082002829357),(345,132506655137832),(347,70126183832646102025289768),(348,67),(350,14362001432),(351,138554573168781),(352,8892312514568165326888),(353,136905372401704),(355,9798992004),(359,262472608100432061257272999982),(363,125358017388676),(365,10537279629),(371,463918594066161671),(372,4169450593402942357552),(375,2924887),(378,2150175606465101724096830399414301),(380,8892375604548789968948),(386,15053020595190753755202),(388,74962293128621569949769737),(389,9298194909239468957721),(391,876646),(392,16912449560),(393,292760366809923609),(395,1035890043883544624),(398,15033171992),(399,337599989369159869582925643482404962312232),(406,7564011834922329342097),(407,2924897),(408,14430027799),(409,2292174755704676234238833057022001),(411,16107970672),(414,1477301638150651983),(417,1002816059063748978364282757126),(426,596752991886696865999472435333),(436,13614192578987347722262),(447,963856090553565245),(452,1603350193599430733),(459,34155954870277359087591444),(460,767549120522780351264928612356),(462,386283236050378982394293657624),(473,436899746759098376),(475,2535578530158825217404027535540232),(476,279807093676109723846278717476),(483,59485488392382837678799481556271841326),(487,15503982688),(491,1135039063399112893),(492,132506655170601),(497,72846230033291969760231464),(499,235851754471504),(500,1080944184649654312),(504,192420776689742),(513,15436906723),(515,128452537753131901211975688),(519,8681151116851648422435048407965725),(521,10537312308),(529,13208377720165357772847),(532,1042377552047727920139078934550),(534,216195324652494868),(569,13429734148748914294828),(581,1135039063399170220),(582,130307430326404),(589,4612194980717128024093),(595,4169401036213244305413),(601,636374026570292702559656312968),(638,436899743067701265),(643,436899746759057456),(656,3481897),(657,122414069709916001290829830),(658,3023129),(659,360326454774513672),(662,1823994134176776196),(663,1842008532686258180),(667,11806479192864413949969),(674,1477236208484007941),(675,4612194980717128065053),(682,3514649),(683,3547417),(689,29058670652),(691,16643702808),(696,1843224),(703,3547433),(705,1382790498151249048521751127997607798269591556),(706,1783483730447679532),(707,14499618272979467206722),(708,1819512527466643500),(709,1842030525603495980),(710,828746454008995975),(723,3547447),(724,14942340130748496445506),(725,3252549),(727,4612194980717195272240),(733,3547457),(734,3318111),(736,193522435891277),(740,37783101282018770190213128),(741,3481929),(755,3514711),(760,1540287703248683030),(770,3800421130838347161622),(779,34156213174254881468710950),(791,3481969),(792,309517049934652088747144347714),(795,463901001544572935),(797,136354073264332),(803,13577366650332836798481),(808,16710549528),(822,14942159953224739758086),(825,1040449725517127830),(829,18858123324),(840,86321931657268),(852,10920927390935567114248),(856,193520556802065),(859,1761304),(864,136904230830166),(865,1477242806694608904),(873,4612172442925298802710),(874,1585447395251560456),(875,3579082725447514112020),(876,436899746759081992),(877,131957302001805),(887,1396172513025081391),(897,37783101119874337782046742),(900,508967237542486064),(906,15089828501747556081668),(912,14647012062339038109700),(934,14906410425567597305885),(937,7464798320405253933127126395519024),(939,124831036734132739109339158),(940,1441214007528095785),(944,136349240836228),(951,1477236209624916038),(974,14647106643980540108804),(984,1843286),(985,3416421),(987,3383639),(988,3383607),(989,247718871904206856),(992,3416445),(994,19949194611137382822494212),(995,3210102802479491235860),(996,360326454774513681),(997,16644841558),(1003,6490650879657268016648745269075997),(1007,3911115114877123395650),(1010,1794205),(1011,2941271),(1012,3514721),(1017,292764215570382870),(1019,227052842532902),(1023,136349710721076),(1024,16710631448),(1027,262470492037476332793191841836),(1029,153934379556886),(1034,139104932921528),(1036,3383655),(1037,1044962122311327951),(1038,1139531666702352538),(1039,2150158270771006118225883240243209),(1046,1121498015665127448),(1050,2629929),(1051,153933305790469),(1052,2810167),(1055,3449161),(1060,360325355262885896),(1072,193521630584924),(1076,175933739245628),(1079,34155733387751284634075144),(1080,1787965337157812228),(1084,4612122911576070422557),(1089,14610298737421724516418),(1093,4169450602750603296816),(1094,508960090381402120),(1095,141303955292272),(1101,4169401048307872243732),(1102,1711436585125814331),(1106,3579082725447514095624),(1114,117661570228358),(1115,1071983720074371111),(1120,138555176222816),(1126,2398346971950914674710),(1132,1080981565830127687),(1145,1648378493358686247),(1148,16980517102),(1151,175930249584669),(1152,136353871487108),(1161,196819494387791),(1164,15033639008),(1171,19949194611138482535448580),(1175,8449347462419258081413),(1187,1441288230670409793),(1188,292760366809923592),(1190,1966252),(1191,563017030140698653),(1194,1771072099553237975048),(1195,13577366650332836921392),(1196,1080987069898653895),(1200,8855365009064546492550),(1203,1771072098453726347272),(1204,208915598630972),(1206,13577312604388260847633),(1207,4169450602750603173905),(1208,1612350795918622799),(1211,120960977502356),(1215,136905372770488),(1220,3800421130838347137049),(1221,1603340847884836900),(1227,1445703312832929799),(1228,2150098845719558013830939430526982),(1229,170436315242518),(1232,140754267545831),(1235,16710811672),(1237,1080994217999245484),(1238,127008023134343),(1242,153933305790481),(1245,704536),(1247,1135039063399170237),(1250,15680241429891399680048),(1253,136905304703000),(1258,6789090952341408063624),(1261,1585335795895246877),(1265,14610298741270619193410),(1275,13208332683068834242601),(1305,136349105725449),(1306,136349710737540),(1307,1261055728110739476),(1308,3023169),(1309,9335174029560946065580),(1310,37783101282035265012547652),(1312,2031788),(1324,175929444278289),(1338,16710893632),(1339,16710893622),(1341,136354475475031),(1342,16644251744),(1345,1843254),(1351,175926222905361),(1358,7674566190327542120583),(1368,193520556679197),(1369,463918594066292761),(1371,14906410421716554948637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x594176833112cd 0x2de007818704c2 0xa3c19c819305e9 0x226c21688a50502) (w 0xd64035821f0532 0x2ec0ef80b6817f 0x2c439881c7017e 0x1e9c10f80ab0d5a)) (q (w 0x1e7c04b8089014e 0x26403587470ebe 0xe8c04d800f0d6e 0x15541e5840e812f) (w 0x2660788a370dae 0x29e04b80890389 0x1eac05381fb0f01 0x1042c140a7801e))) (q (q (w 0x223429383eb0186 0xd6416f839710de 0x722020c06b07da 0x149c055c19100aa) (w 0x1ea41ac82df1312 0x2304000879912fe 0x3c4114801d0306 0x25c0548733001e)) (q (w 0x2c605380890d1a 0x1a3404b830b0151 0x2c405380010112 0x22600780a7040a) (w 0x8c4151825b0555 0x8f418e4097801e 0x2c6007824a814f 0x2fe007818b125d)))) (q (q (q (w 0x9640a083d7082d 0x3c0c1808909da 0x31600780d68183 0x199c51a814d063d) (w 0x7c40ff8223048a 0x31435682ab10f2 0x25c3a387a706b2 0x9a40f381871232)) (q (w 0x2242768183075a 0x73a04bc00f01ba 0xb1c037829d0286 0x6341aa803b0162) (w 0x3c3f2814701ba 0x3c0ed8080818b 0x33445b82648103 0x1a410e8056818f))) (q (q (w 0x1ee412f40c986b6 0x33e0cc82af0b62 0x31435680d38526 0x1d1c16f80c90cce) (w 0x3661ec879681af 0x36e48c808901ae 0xcb4029c95900a5 0xb6c0ed81ad153a)) (q (w 0x28d405882c7001e 0x15c3338055017e 0x51c06e841d0192 0x24641ac88790d5a) (w 0x1d1c3d3821f0112 0x23cc4a44057801e 0x16a42d586250372 0xfb41e483c31106))))) (q (q (q (q (w 0x87c15c806903d6 0x624520406986b2 0x1a43338081093e 0x51c02b87970802) (w 0x87c1ac88790d5a 0x246406d851d0f4e 0x37404484ed080a 0xeb400787470f3e)) (q (w 0x75a02bc0971376 0x1a6007841307ba 0x6202bc0570d15 0x3540ba401984e6) (w 0x640d940818252 0x6620082590182 0x96a02fc1a700bd 0x11c31d409789a6))) (q (q (w 0x2e400587e50ec2 0x4c1be86ad054e 0x4e00781830462 0x11ca023c2930ac5) (w 0x193c2e084f903a2 0x148c30f80470c06 0xae420280e901da 0x4c14983cd00ae)) (q (w 0x6ba06dc0890f4e 0x2c480839f00a2 0xe007800306fa 0x154519822d07c5) (w 0x36c084400b801e 0x15c3d380030016 0x22400982930cf6 0xe3c087470f4e)))) (q (q (q (w 0x1426781011299 0x13b428e80e7025e 0xc20984a30112 0x5240b14005801e) (w 0x128c08480551466 0xc02b86ad000a 0x2e400d4005801e 0x180c43083c103de)) (q (w 0x1e040d180050aae 0x128c04484ed0a3a 0x3c35684130006 0x3c0c18018800b) (w 0xf3414982208017 0x128c0058797000a 0x1d1c3c080030112 0x29ea001c7730742))) (q (q (w 0x15c001800581fe 0x4e00780808017 0x3c40598031011d 0xc04482df0033) (w 0x10ca00dc00b00ae 0x9f413987610352 0x3c400c86d305b2 0x50407b8461001e)) (q (w 0x8c400d87970802 0x15c00181830112 0x61200cc00f0016 0x4142c283991072) (w 0x15341488109106e 0x8ec15c80cd011e 0x212200dc2df01e2 0xb243338a3306ba)))))) (q (q (q (q (q (w 0xafc269841903ae 0x224276813902f6 0xc600784130f4e 0xc413e806902c1) (w 0x60c35683dd0296 0x15c16f800b01e2 0x1e5c00c87a70006 0xf1c27a400b801e)) (q (w 0x12fc26183771032 0xae451b87c70a9a 0xa4c16f80f10476 0x11ac09281ec8063) (w 0x16240bc821b016a 0xc4061866d0ad2 0x2c149829f0f82 0xb9c16f8989033e))) (q (q (w 0x1e7c15c84050f2e 0x22400c823b0f4e 0x3c02b800301e2 0x88c24789c48017) (w 0x199c21a855306ba 0x1541f4804b0212 0x7d40ae81a9008a 0x1184195848b04e6)) (q (w 0x9640a080c10366 0x224276800b0802 0xc02b80f10306 0x1d1c00780190f4e) (w 0x199c10e83128007 0x15c0018199009a 0x1d1c00180d9001e 0x76c05b400b8d5a)))) (q (q (q (w 0x87c0e380ad0f2e 0x104c1be806b01fe 0x2c3d3800300ae 0x3c35683a10f02) (w 0xb64067400b8e8e 0xa4c3dd80e7025e 0x2243a3819900d6 0x6600180570016)) (q (w 0xb642ab83310211 0x1e9c430888d0c06 0xf3400c879707b2 0x15c001806b0112) (w 0x1dcc04d87730016 0xe5407f81c48017 0x36200cc0570016 0xc02b800b1566))) (q (q (w 0x26d424f81f2808b 0x1f94333800d06ba 0x3c4035821f00d2 0x1d1c3d38ab30f2e) (w 0x643c08017008a 0x2c55987970802 0x1d1a00bc00300ae 0x22402287a70e06)) (q (w 0x3c400b86ad0006 0x17a001c0570016 0x17ec3e087b7107e 0xfac4ed85f90bee) (w 0xfc29b400b85be 0x104c0804017843a 0xc3984019801e 0xa01fc9a70007))))) (q (q (q (q (w 0xb8c49340458746 0x21bc43c8955094e 0xa025c359072e 0x1052026c00f03fa) (w 0xa540f382d1137e 0x146007808909da 0x15e43c820b0091 0xd6402884130d3e)) (q (w 0x8a4138804d0ee2 0x40448183003a 0x11400183ab0ece 0x25c00c405f801e) (w 0x13c0078003088a 0x12ec1a486d88033 0x11ec17c822b0592 0x1984040c04f001e))) (q (q (w 0x1a7c1bf83cd0382 0x22422285110032 0x87c02540978006 0x66403580970ee2) (w 0x1dac1d5876700be 0x404480450e46 0x3c01f82b90006 0xfc0228738807f)) (q (w 0x104c02b866a807f 0xb0c344805106b2 0xebc0008089063a 0x74114818304e2) (w 0x11600780030756 0x155402485b910d1 0x13402880bb020a 0x9f401f800101e2)))) (q (q (q (w 0x8a40c18271008a 0x1260078003003a 0x1a5c0d983fb0149 0x1cbc209839106b2) (w 0x1c9416f804d00a2 0xeac02280490e52 0x60c00e822904e2 0x401f82b90112)) (q (w 0x14a022c00f0006 0x416d809d035a 0x1812024c0950292 0x34c335404b85be) (w 0x1a0c04482df0032 0xc1d78001008a 0x1240064053807e 0x2c416389e30636))) (q (q (w 0x2fc3ce84130fca 0x21e402a80650cd6 0x272c10f835910de 0x12c32980e700a6) (w 0xc7416f81990192 0xebc1d586850d06 0x401f82b90112 0x12600780450006)) (q (w 0x14e01f80451566 0x642d48ab70d49 0x155c2dc86030b82 0xfb408483eb0aaa) (w 0x14c187877900d6 0x415c80890756 0x12407880450006 0xa1c1744057807e))))))) (q (q (q (q (q (q (w 0x64c02fc3f50042 0x23341f6895509e2 0xeac3bc806b0262 0x14c1878795043e) (w 0x22402480f100ae 0xc000803f0572 0xc3288049808a 0x5c040865a80a7)) (q (w 0x1c9400c8697079a 0x111403583ab0a22 0xfc15c8089080a 0x40248729008a) (w 0x8200bc0530006 0xecc25385270e2a 0xb7c1cb835907da 0x22400cc21f00d6))) (q (q (w 0x1cac022803f0572 0x14c00180010e52 0x29dc02480170e5e 0xbfa00bc0030092) (w 0x15d403281b5004e 0x5c40040278b8a 0x2acc39f40458006 0xc000804d0093)) (q (w 0x13601f8045002e 0xd644c480ab0205 0x3c400b82df0e8a 0x14405d803f008a) (w 0x8a400e804d04e2 0xd400780030306 0x11201ac0170006 0x1cfc01a803f1566)))) (q (q (q (w 0xd600b80030002 0x5c01a8a750005 0x1fda001c0170e3a 0x253c15785b10982) (w 0x3c0aa40178526 0xfe0078174806b 0x61a022c00f02f5 0x3c209404d801e)) (q (w 0x14e00780d480a3 0x4a202bc00f01c9 0x3c0ce4065801e 0x22600781d28103) (w 0x20b204bc00f0ffd 0x3c0ed409d801e 0x1f6007807c814b 0xca055c00f0171))) (q (q (w 0x3c3e24033801e 0xae007802a815b 0x78a059c00f04dd 0x3c12040b5801e) (w 0x2e60078216816f 0x45a05fc00f04a5 0x3c12b40c1801e 0x33e007825c8187)) (q (w 0x98a069c00f0259 0x3c10840d5801e 0x36e00780dc81b3 0x7206ec00f0d21) (w 0x3c134401d801e 0x396007818081c3 0x42074c00f02e5 0x3c07c4011801e))))) (q (q (q (q (w 0xbe007802e81ef 0x37a07cc00f02c5 0x3c09940df801e 0x40646087aa801f) (w 0xb02081c065058d 0x24c0388145023a 0x144031814901fa 0x15c16340638156)) (q (w 0x1e401b405380a6 0x275433340378222 0x394026407180aa 0x30c06782c70127) (w 0xb1c02b8092819f 0x24e07282c680af 0x170202bc0c300ad 0x1e32061c389065e))) (q (q (w 0x38434540fd8006 0x3de07b804e820f 0x1f40c741118512 0x456074804c8227) (w 0x15340cf8999146d 0x3344c4808f05ce 0x1dca047c0f105be 0x93c39840cd83aa)) (q (w 0x14c03e82aa822f 0x7e40c7405780ae 0x14409c80df008a 0xce01984d50006) (w 0xfe0018113007d 0x1f63548835046d 0x41a030c0610279 0x3a402740df803a)))) (q (q (q (w 0x384083c04d01d3 0x1a2c04b80870227 0x7d415b40978622 0x12344d58007005a) (w 0x36406a82470102 0xfc443040818006 0x25c409e85570c06 0x4663a685bd0846)) (q (w 0x169c2ab86ef00c1 0x1d3433681190c3a 0xf143ef40618c6e 0x1fa44b8886104aa) (w 0x1842d885b91032 0x1e0411980810d5a 0xe8426b87a7089a 0x1074201837d04f2))) (q (q (w 0x25c07e83fd0572 0x1cc43d584e70f3e 0x2da030c0030ee6 0x1ab2040c0030292) (w 0x1f243338081011e 0x1e0405a87a706b2 0xe54078824f05be 0x1e7c39887ab00c2)) (q (w 0x18600182b9012e 0x20635889130c61 0x244a04bc283055d 0x1e7c01082dd03b2) (w 0x155c39089b48043 0x13f436c8603004a 0x162c2c280210d62 0x1e7c1ad8219151e)))))) (q (q (q (q (q (w 0x5240314021812e 0xc2401080258cce 0x1841fe82b90fca 0x26ec07e87730e62) (w 0x20401240638f4e 0x16c42dc88190fd2 0x1dcc3cf82b900c6 0x18407e83fd0186)) (q (w 0x19c01040258f4e 0xfa40a480f88043 0x28e401040638156 0x118c031866712da) (w 0xff415c80250946 0x3f43b9873100c2 0x251c010c9bb07e6 0x244c3ef402580c2))) (q (q (w 0x16cc40c87c112d2 0x1ab401282930b62 0xff415c80c30042 0x26c07e879f00c2) (w 0x2c401b40218ee6 0x1a2a012c14701ba 0x11c30e40118022 0x151c1f580c30412)) (q (w 0x1ea01bc3fd07da 0x1ac40d3866701ce 0x1f042f387e909ee 0x30c10486150c36) (w 0xf341f6854707d6 0x4408986ad04fa 0x37c03083fd0572 0x36c01082df01fa)))) (q (q (q (w 0x11e3458a7d0d16 0x67c173808f0035 0x1cc43cf82df1312 0xae40308021008e) (w 0x44408680248037 0xb1c03280568043 0x96070807900e6 0x134c240881b0019)) (q (w 0x39404680450406 0xb1c02780a5054e 0x1443f280ab135a 0xdf400d87970512) (w 0xd2c3ef40458ee6 0x1fa44b48ab107ee 0x23fc2d985b90f82 0x11435683cd0526))) (q (q (w 0x23e43d5879f0572 0x1dcc07d87810932 0x2582022c01b0f2e 0x4dc003813b0ce6) (w 0x22436d848d0656 0x2dc1f280d5048e 0xdf400d879709ce 0xc022877300a2)) (q (w 0x172416480c0808f 0x18c3338a3312de 0x11c3d58463135a 0x1e341be83a10f02) (w 0x159c3b9801b0f2e 0x11e00180450f4e 0x207404f8a590ccd 0x7d4016800d06de))))) (q (q (q (q (w 0x26ac246832b066a 0x14041c987d70db6 0x139c1e083cb078a 0xdf44d68053010e) (w 0x1ab43d583a10f02 0x1e7c02287a7008e 0x1dcc00d87970572 0x16c336402d8006)) (q (w 0xd0a02bc6d70212 0x180c2ab805701da 0xae43a6802d10c2 0x11c35687310f3e) (w 0xe843c083590ace 0xb602287a70ee6 0xf041e2833d0fbd 0x20fc3f48ab110c2))) (q (q (w 0x14c01685b50b72 0xdf41d08781135a 0x6c3cb879f0572 0x11402386ad0f4e) (w 0x126c3c6402d8ee6 0x26c00186ad0526 0x1143d38047005a 0x37c010402d8ee6)) (q (w 0x8600d87970d16 0x37c05a802501ed 0x6c3cb82890d16 0xfb43eb40218042) (w 0x14ba012c3c50796 0xfb4182839b0a8a 0xf1401285b5107e 0x3cc07a83590796)))) (q (q (q (w 0x1b0c00a8070804b 0x20fc3a6852d059a 0xfdc30185fb0b76 0x39c07a80f3004a) (w 0xc3cf878d06b2 0x21c4cd80be802b 0x1163eb85b10f72 0x199c043858d019d)) (q (w 0x1e341e5846512de 0xc34580db01be 0xfb41f58044808f 0x1e7c3988047002a) (w 0x1e342a387ab0572 0x1ab406f868b01b6 0x843d3802d0022 0x265c05040118006))) (q (q (w 0xfd41f687d70132 0x10a200ac3eb0796 0x118c158888b0426 0x8643085fb06b2) (w 0x3fc1f98a7b0059 0x11605380118022 0x1e0400d82b30f2d 0x14944da401b8022)) (q (w 0x1a433340478c8e 0x93c3d5804700a7 0x1e9c0088781072a 0xb439880f10036) (w 0x15e001878d008a 0x15c35682930da5 0x1eac231804501e2 0x1e040168395049e)))))))) (q (q (q (q (q (q (q (w 0x6c3d387310022 0xebc008c0030f1a 0xb0c08a8a3a8037 0x2e41c78003003a) (w 0xb6273850b010e 0x7408340458022 0x19ac02dc0a500af 0x11418886810a8e)) (q (w 0xb0c00d86890cfe 0x1860018011003a 0x19fc03080510739 0xb0c34480450622) (w 0x6c3408011003a 0x6e00883ab0006 0x734022c1f1009d 0x18600e80e9009a))) (q (q (w 0x5607880150dad 0x4202fc33300bd 0x1dbc40f40638746 0x15342e281050212) (w 0x3c43ab83ed07d6 0x1dfc35581d511b2 0xeac27380d90746 0x1e543cd87a9111e)) (q (w 0xae4000878b0e5e 0x1140e140698006 0x3a4022c01d009a 0x26240c8852700aa) (w 0x3c4000879905be 0xd6439983a30152 0x4400e82c300d2 0x54357404d8036)))) (q (q (q (w 0x2a402680bb00a2 0xae439987a30746 0x6c161806906b2 0x440168011003a) (w 0x1dec04786a0802b 0x2f43b387250ef2 0x5446083a30756 0x4400d82b90002)) (q (w 0xb60288056802b 0x220c10487e70309 0x3c41f583ed076e 0xff406183a30ee2) (w 0x43c587950f36 0x42026c0030572 0x38c052805100ae 0x74161801509da))) (q (q (w 0x15e00180630022 0x15402280d10125 0x149c0c880090cca 0x1e1416f89890f92) (w 0x48c07883590002 0x17c01040098006 0x17202fc4630476 0x67c02f845306d2)) (q (w 0xff416f80c31312 0x4400e82c30572 0x5407883eb07da 0xccc174405d8036) (w 0x8401683c904fa 0x24231805d0f22 0xb0c02683590002 0xfb415c8011003a))))) (q (q (q (q (w 0x15c078823b07d6 0x1a8a004c01b002a 0xc3c387850016 0x151c02e86a48043) (w 0xae400880010042 0x8600d80f1002a 0x15c01080510011 0x74161801b009a)) (q (w 0x16a004c0150022 0x151c34b802180a2 0xb0c00487270e5e 0xc00a8011003a) (w 0x59405d80448013 0x3c107803100ee 0x1a84149829f0f82 0x198c0c8819f0042))) (q (q (w 0x3c416f80471312 0x1ddc3bd83a30ece 0xeac3bf87250ef2 0xb0c00d80010012) (w 0xc00a8011003a 0x19da007c7470013 0xe8c1d780cd00fe 0x1d14000873f0e92)) (q (w 0x24007801d0586 0x561d1800e8023 0x262a00dc3af001d 0xdd40b285f105de) (w 0x1cfc39e8393005e 0x24007801d0002 0x19c44640218006 0x262c0f480ca805b)))) (q (q (q (w 0x13643ab86070c52 0xb432e83e900c2 0xf0406984cf00ca 0x1e7400d86770042) (w 0xb342c388830b1e 0xfac51e82c90596 0x5439c82df0046 0xff43a0873500a2)) (q (w 0x118c1ac80010e7e 0x1cec38e80110e7a 0x3c00e82c30e8a 0x19da010c0030012) (w 0x220c3ce801b0016 0xfac51e82cb059a 0x5439c82df0046 0x4423180210d32))) (q (q (w 0x1cf41fe87410e6a 0x1d14000873f0e3a 0x1cec007801d0586 0x3c1d580030012) (w 0x240c980168013 0x24001802a8017 0x5240c680a2801f 0x83400440118fca)) (q (w 0x1bc00982c6802b 0xfa009c10f00ea 0x43c03a806f0206 0xdac04540178012) (w 0x7c0a2401b8456 0x344bb83bd0166 0x36c027801b05ae 0x24200dc0030076)))))) (q (q (q (q (q (w 0x6e00d830706ca 0x21401c40138026 0x12cc21a401d85a6 0x13c0c681ab0106) (w 0x22d400684eb1342 0x1e00480070932 0x1c1b2809500d9 0x36c0098075003a)) (q (w 0x36c00b801a800f 0x3401a804e801b 0xc0194007800e 0xd6c283400d8012) (w 0x32009c009043a 0x1e0400983c1014a 0x3140a383af0cce 0x1540a781b6801b))) (q (q (w 0x169c2bf80270a5a 0x206407a80f30022 0xb7c02586530c3a 0x6644dd80c913ee) (w 0x19d434580010d06 0x3434086850cfe 0x36001800902b2 0x1e5c333814d000d)) (q (w 0xf3414980d70382 0x1e0439886ad057a 0x2d418883af074a 0xdc15e40078012) (w 0x1a2c00086830746 0x1c340867f0cd6 0x56405a8311001a 0x5440340078006)))) (q (q (q (w 0x16e430186a90daa 0x15542ab85210b96 0xfac18787850aa6 0x2acc40583ed0476) (w 0x24015806b01e2 0x1ecc0b7400d8006 0x220c10488710c2a 0x30c1f580eb01de)) (q (w 0x1ca41fe83b707da 0xc2c006872b0e4e 0xac1ca83b10002 0xa8415c806b01fe) (w 0x1b02008c0030012 0x4009c7791566 0x4400bc7250f02 0x1702008c009000e))) (q (q (w 0x202c01e85570c06 0x1f400583eb07da 0x1cc43d586ad01e2 0xae4035879f0f1a) (w 0x2e00180090056 0x1c9c34b80370e51 0x2c000830b001a 0x2400182b90056)) (q (w 0x1c00880b5002e 0x1401540078012 0x1d1a002c0030012 0x1c72005c0071002) (w 0x4008c0090092 0x1ce2002c00f000a 0xf3c3bc83a31566 0x2c00287250f02))))) (q (q (q (q (w 0xaa002c009000e 0x1e00180091566 0x1434483af0f4d 0x1e5400087a68017) (w 0x143bf800b000e 0x15c4002c0050e5e 0x15343dc80c6800f 0x12644d081090996)) (q (w 0xeac07885150f2e 0x2a0c004806b1566 0xcdc00280070f62 0x941f34005800a) (w 0xd644fb804b0c36 0x9428340078012 0x2e0048359043e 0x1c243f98193015d))) (q (q (w 0x2c1f68009043e 0x2e0038281051e 0x18bc3f480870ea5 0x2c3ac85b70b72) (w 0x1e7c2738359043e 0xa400bc6ad0012 0x159c345873101fa 0xc4415c80050f02)) (q (w 0x1a0c003866a8037 0xaf404e86810d0a 0xe8c40a83af063a 0x6c00080bd04ea) (w 0xae400284a30622 0x5a003c0090006 0x1eac398802b01b2 0xae40e387810f1a)))) (q (q (q (w 0x5e001800901fe 0x24001802b0d81 0x233400586a48037 0x2acc07887790f0a) (w 0xc004821f062e 0x1ca402086968017 0xc5c05e800b0e4a 0x5c000801b0616)) (q (w 0x1410f82b9000e 0xac3c040078012 0x2b2005c0090006 0x3ac25381270ebe) (w 0x164084810b10c2 0x16dc2a985fd0eb2 0x1ac002821f080e 0x2c07e87810012))) (q (q (w 0x542e082ce8017 0x16ec3e087e9113a 0xfac31a862b0c66 0x1e7c3c6846312ae) (w 0x1c0ac821f0ace 0x24002878106b2 0x227402140158006 0x5a43e084910926)) (q (w 0xee431585af0c2e 0x118c4ab83fd0332 0x1a0434286750d06 0x241ac8159043e) (w 0x41d7867f0006 0x560028007002a 0x64394400b8016 0x87c0158317001a))))))) (q (q (q (w 0x3600180090572 0x400680130e49 0x1c00a800b0012 0xc08b4007800a) (w 0x3611e80068017 0x1f2c1ca800b0201 0x14c356400b87e6 0x1cc40788703008e)) (q (w 0x3400587cb0f1a 0xc0048007000a 0xc1d580068007 0x29d2002c7470007) (w 0x26ec0028003001e 0x261d78004800f 0x400480110ced 0x380050006))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h95 h106 h108 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742806 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R u121 Z2516 121),Z3763⟩,⟨Z284,Z1503,Z2795,Z3932⟩,⟨Z567,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3209 u122 122),Z4032⟩,⟨Z923,(R u121 (R u106 Z2100 106) 121),Z3517,(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z39 1),Z1201,(R (R Z2615 u52 52) u59 59),Z3820⟩,⟨Z403,Z1545,(R Z2855 u87 87),Z3952⟩,⟨(R (R Z669 u69 69) u93 93),(R u37 Z1911 37),Z3318,(R Z4052 u91 91)⟩,⟨Z956,(R u108 (R u106 Z2250 106) 108),Z3575,(R Z4157 u60 60)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1282 u91 91) u93 93),Z2680,Z3868⟩,⟨Z465,(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z3991⟩,⟨(R u95 (R u79 Z756 79) 95),(R u101 Z1988 101),Z3401,(R Z4073 u96 96)⟩,⟨Z1023,Z2329,Z3635,Z1023⟩⟩,⟨⟨Z155,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2753,Z3908⟩,⟨(R u106 Z503 106),(R u36 Z1774 36),Z3105,(R Z4012 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2045,Z3456,(R Z4098 u60 60)⟩,⟨(R u21 Z1078 21),(R u106 Z2372 106),Z3718,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),(R (R Z2562 u52 52) u58 58),Z3776⟩,⟨Z288,Z1511,Z2802,Z3936⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1890 101),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4037⟩,⟨Z927,(R u108 (R u106 Z2144 106) 108),Z3524,Z4143⟩⟩,⟨⟨(R u65 Z62 65),Z1221,Z2630,Z3826⟩,⟨(R u1 Z408 1),(R (R Z1549 u93 93) u96 96),(R Z2882 u52 52),Z3956⟩,⟨(R Z694 u16 16),(R u101 Z1935 101),Z3322,(R Z4058 u91 91)⟩,⟨Z972,(R u108 Z2259 108),Z3589,Z4163⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1311 u28 28) u58 58),Z2688,Z3876⟩,⟨Z476,Z1712,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩,⟨(R u79 Z805 79),Z2011,Z3418,(R Z4077 u96 96)⟩,⟨Z1039,Z2343,Z3654,Z1039⟩⟩,⟨⟨(R u36 Z160 36),Z1434,Z2767,Z3916⟩,⟨Z515,Z1808,(R u121 Z3137 121),(R Z4018 u91 91)⟩,⟨Z896,Z2052,Z3495,Z4125⟩,⟨(R u21 Z1083 21),Z2379,Z3724,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1190,Z2586,Z3783⟩,⟨(R Z298 u69 69),Z1515,Z2812,Z3942⟩,⟨Z612,(R u101 Z1895 101),(R u127 Z3295 127),Z4043⟩,⟨Z936,(R u108 (R u106 Z2158 106) 108),Z3563,Z4148⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1230 u87 87) u96 96),(R Z2642 u123 123),Z3830⟩,⟨(R u65 Z437 65),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2900,Z3981⟩,⟨Z718,(R u101 Z1941 101),Z3328,(R (R Z4062 u60 60) u91 91)⟩,⟨Z989,(R u108 (R Z2274 u100 100) 108),Z3614,Z989⟩⟩,⟨⟨(R u65 Z130 65),Z1325,(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨Z491,(R u106 Z1755 106),(R u121 Z2942 121),Z4003⟩,⟨Z814,(R u36 Z2022 36),Z3434,Z4086⟩,⟨(R u21 Z1048 21),(R Z2354 u42 42),Z3661,(R u21 Z1048 21)⟩⟩,⟨⟨Z173,(R (R Z1441 u91 91) u96 96),Z2773,Z3922⟩,⟨Z522,(R Z1814 u100 100),Z3178,Z4024⟩,⟨Z901,(R Z2062 u100 100),Z3505,Z4129⟩,⟨(R u85 Z1104 85),(R (R u47 (R Z2408 u15 15) 47) u63 63),Z3752,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1196,(R Z2592 u122 122),Z3789⟩,⟨(R Z379 u16 16),Z1520,(R u127 Z2837 127),(R Z3946 u96 96)⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 (R Z1904 u69 69) 101),Z3304,(R Z4047 u60 60)⟩,⟨Z945,(R u47 Z2183 47),Z3569,Z4152⟩⟩,⟨⟨Z87,(R u57 Z1245 57),Z2674,Z3835⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),Z2910,(R Z3985 u91 91)⟩,⟨Z723,(R u47 (R u37 Z1969 37) 47),Z3339,(R Z4069 u96 96)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u47 (R u37 Z2291 37) 47),Z3618,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z149,(R Z1338 u122 122),(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨(R u106 Z498 106),Z1765,(R u108 Z3095 108),Z4008⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2028 36),Z3445,Z4093⟩,⟨(R u85 Z1064 85),(R u106 Z2366 106),Z3668,(R u85 Z1064 85)⟩⟩,⟨⟨Z181,(R u21 Z1467 21),Z2791,Z3926⟩,⟨(R u79 Z543 79),(R u36 Z1831 36),(R (R Z3184 u58 58) u64 64),Z4028⟩,⟨Z907,(R u57 Z2080 57),Z3510,Z4134⟩,⟨(R u85 Z1108 85),(R Z2485 u111 111),Z3759,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1128,Z2537,Z3764⟩,⟨Z285,Z1504,Z2796,Z3933⟩,⟨(R (R Z587 u16 16) u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3210 u122 122),(R Z4034 u91 91)⟩,⟨Z924,(R u121 Z2102 121),Z3519,Z4139⟩⟩,⟨⟨(R u1 Z43 1),Z1202,(R (R Z2616 u52 52) u59 59),Z3823⟩,⟨Z404,Z1546,Z2859,Z3953⟩,⟨Z671,(R u37 Z1913 37),Z3319,(R Z4055 u91 91)⟩,⟨Z957,(R u108 (R u106 Z2252 106) 108),Z3577,Z4158⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2682,Z3873⟩,⟨Z470,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z3992⟩,⟨(R u95 (R u79 Z767 79) 95),(R u101 Z1996 101),Z3412,(R Z4074 u96 96)⟩,⟨Z1036,Z2332,Z3641,Z1036⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1365 u28 28) u59 59),Z2764,Z3909⟩,⟨(R u106 Z504 106),(R u36 Z1775 36),(R u57 Z3111 57),Z4013⟩,⟨(R u85 (R u65 Z875 65) 85),Z2046,Z3458,Z4099⟩,⟨(R u21 Z1079 21),(R u106 Z2373 106),Z3719,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1182,(R (R Z2563 u52 52) u58 58),Z3778⟩,⟨Z289,Z1512,Z2803,(R Z3937 u60 60)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1891 101),(R u127 Z3291 127),Z4040⟩,⟨Z929,(R u108 (R u106 Z2145 106) 108),Z3525,Z4144⟩⟩,⟨⟨(R u65 Z64 65),Z1224,Z2636,Z3827⟩,⟨(R u1 Z411 1),(R (R Z1550 u93 93) u96 96),(R Z2883 u64 64),Z3957⟩,⟨(R Z695 u16 16),(R u101 Z1937 101),Z3323,(R Z4059 u91 91)⟩,⟨(R (R Z983 u87 87) u91 91),(R u108 (R u106 Z2261 106) 108),Z3594,(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1312 u28 28) u58 58),Z2691,Z3877⟩,⟨(R Z481 u42 42),(R u36 Z1724 36),(R u121 Z2939 121),Z4000⟩,⟨(R u79 Z807 79),(R u36 Z2016 36),Z3420,Z4083⟩,⟨Z1040,Z2344,Z3656,Z1040⟩⟩,⟨⟨(R u36 Z161 36),Z1435,Z2768,Z3918⟩,⟨Z516,Z1809,(R u127 (R u121 Z3143 121) 127),(R Z4019 u96 96)⟩,⟨Z897,Z2053,Z3496,Z4126⟩,⟨(R u21 Z1085 21),(R u47 Z2383 47),Z3742,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1191,(R Z2588 u122 122),Z3784⟩,⟨(R u79 Z331 79),Z1516,Z2813,Z3943⟩,⟨Z618,(R u101 Z1896 101),(R u127 Z3296 127),Z4044⟩,⟨Z941,(R (R u106 Z2168 106) u122 122),Z3564,Z4149⟩⟩,⟨⟨(R u65 Z68 65),Z1235,(R Z2644 u123 123),Z3831⟩,⟨(R u65 Z440 65),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2902,Z3982⟩,⟨Z719,Z1957,Z3331,(R Z4063 u91 91)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2276,Z3615,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z139,Z1328,(R u37 (R u21 Z2716 21) 37),Z3895⟩,⟨(R u106 Z492 106),(R u106 Z1756 106),(R u121 Z2943 121),Z4004⟩,⟨Z818,(R u36 Z2023 36),Z3436,Z4088⟩,⟨(R u21 Z1052 21),(R u106 Z2361 106),Z3663,(R u21 Z1052 21)⟩⟩,⟨⟨Z175,(R (R Z1443 u91 91) u96 96),Z2776,Z3923⟩,⟨Z528,(R Z1815 u100 100),(R (R Z3179 u58 58) u64 64),Z4025⟩,⟨Z903,(R Z2063 u100 100),Z3506,(R Z4130 u60 60)⟩,⟨(R u85 Z1105 85),Z2435,Z3755,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1197,(R Z2593 u122 122),Z3791⟩,⟨Z400,Z1521,Z2838,Z3947⟩,⟨(R u79 Z645 79),Z1905,Z3307,Z4048⟩,⟨Z946,(R u47 Z2188 47),Z3570,Z4154⟩⟩,⟨⟨Z88,(R u57 Z1248 57),Z2675,Z3854⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),Z2911,(R Z3986 u91 91)⟩,⟨(R u79 Z751 79),(R u47 (R u37 Z1972 37) 47),Z3341,(R Z4070 u96 96)⟩,⟨Z1016,(R u37 Z2296 37),Z3619,Z1016⟩⟩,⟨⟨(R u36 Z150 36),(R Z1339 u122 122),(R u101 (R u85 Z2742 85) 101),(R Z3902 u91 91)⟩,⟨(R u106 Z500 106),(R u36 Z1770 36),(R u108 Z3097 108),Z4009⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2029 36),Z3446,Z4095⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93),(R u106 Z2367 106),Z3670,(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93)⟩⟩,⟨⟨Z184,(R Z1470 u31 31),Z2792,Z3927⟩,⟨(R u79 Z551 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3205 u122 122),Z4029⟩,⟨Z920,(R Z2086 u42 42),Z3512,Z4135⟩,⟨(R u85 Z1109 85),Z2488,Z3760,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1130 21),Z2541,Z3773⟩,⟨Z286,Z1507,Z2797,Z3934⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u127 Z3239 127),(R Z4035 u96 96)⟩,⟨Z925,(R u121 Z2106 121),Z3521,Z4141⟩⟩,⟨⟨(R u1 Z44 1),Z1203,(R (R Z2618 u52 52) u59 59),Z3824⟩,⟨Z405,(R (R Z1547 u93 93) u96 96),(R (R Z2880 u52 52) u64 64),Z3954⟩,⟨Z689,(R u101 Z1932 101),Z3320,(R Z4056 u91 91)⟩,⟨Z959,(R u108 (R u106 Z2253 106) 108),Z3578,Z4159⟩⟩,⟨⟨(R u1 Z104 1),Z1305,Z2684,Z3874⟩,⟨Z471,(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),Z3997⟩,⟨(R (R u79 Z772 79) u111 111),(R u101 Z1997 101),Z3415,(R Z4075 u96 96)⟩,⟨Z1037,Z2333,Z3652,Z1037⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2765,Z3910⟩,⟨(R u106 Z505 106),Z1782,(R u57 Z3112 57),Z4014⟩,⟨Z883,Z2047,Z3488,Z4100⟩,⟨(R u21 Z1080 21),(R u106 Z2374 106),Z3721,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1187,(R (R Z2565 u52 52) u58 58),Z3780⟩,⟨Z290,Z1513,Z2804,Z3938⟩,⟨(R u108 Z600 108),(R u101 Z1892 101),(R u127 Z3292 127),Z4041⟩,⟨Z930,(R u108 (R u106 Z2154 106) 108),Z3528,(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),Z1227,Z2639,Z3828⟩,⟨Z429,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2884 u52 52) u64 64),(R Z3958 u60 60)⟩,⟨(R Z697 u16 16),(R u101 Z1938 101),Z3325,(R Z4060 u91 91)⟩,⟨(R (R Z984 u87 87) u91 91),(R u108 (R u106 Z2262 106) 108),Z3598,(R (R Z984 u87 87) u91 91)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1314 u28 28) u58 58),(R Z2694 u100 100),Z3878⟩,⟨(R Z484 u42 42),(R u36 Z1728 36),(R u121 Z2940 121),Z4001⟩,⟨(R u79 Z808 79),(R u36 Z2017 36),Z3432,Z4084⟩,⟨Z1041,Z2345,Z3658,Z1041⟩⟩,⟨⟨Z162,Z1436,Z2770,Z3920⟩,⟨Z520,Z1811,Z3158,Z4020⟩,⟨Z898,Z2057,Z3500,Z4127⟩,⟨Z1102,(R u47 Z2387 47),Z3745,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1193,(R Z2589 u122 122),Z3786⟩,⟨(R u79 Z335 79),Z1518,(R Z2830 u63 63),Z3944⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1898 101),(R u127 Z3298 127),Z4045⟩,⟨Z943,Z2170,Z3566,Z4150⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),(R Z2645 u123 123),Z3832⟩,⟨(R u65 Z443 65),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2906,Z3983⟩,⟨Z720,Z1958,Z3333,(R Z4065 u96 96)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u47 (R u37 Z2278 37) 47),Z3616,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z141,(R Z1336 u122 122),(R u37 (R u21 Z2719 21) 37),Z3899⟩,⟨(R u106 Z495 106),(R u106 Z1758 106),(R u121 Z2944 121),Z4006⟩,⟨(R u21 (R u1 Z836 1) 21),Z2025,Z3437,Z4089⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2362 106),Z3665,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z178,(R (R Z1445 u91 91) u96 96),Z2778,(R Z3924 u91 91)⟩,⟨Z532,(R u36 Z1819 36),(R (R Z3180 u58 58) u64 64),Z4026⟩,⟨Z904,Z2064,Z3508,Z4131⟩,⟨(R u85 Z1106 85),(R u47 Z2437 47),Z3756,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1199,Z2594,Z3792⟩,⟨Z401,Z1543,(R u127 Z2840 127),Z3948⟩,⟨(R u79 Z648 79),(R u37 Z1906 37),(R Z3316 u96 96),(R (R Z4050 u91 91) u96 96)⟩,⟨Z953,(R (R Z2194 u44 44) u59 59),Z3572,Z4155⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),Z2677,Z3861⟩,⟨Z460,(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),(R Z3987 u96 96)⟩,⟨(R u79 Z752 79),(R u101 Z1985 101),Z3352,(R Z4071 u96 96)⟩,⟨Z1017,(R u101 Z2311 101),Z3620,Z1017⟩⟩,⟨⟨(R u36 Z151 36),(R Z1340 u122 122),(R u101 (R u85 Z2745 85) 101),(R Z3903 u96 96)⟩,⟨(R u106 Z501 106),(R u36 Z1771 36),(R u108 Z3098 108),Z4010⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2030 36),Z3447,Z4096⟩,⟨Z1076,(R u106 Z2368 106),Z3706,Z1076⟩⟩,⟨⟨(R Z191 u100 100),Z1500,Z2793,Z3930⟩,⟨(R u79 Z556 79),(R (R u36 Z1840 36) u44 44),(R Z3206 u122 122),Z4030⟩,⟨Z921,(R u121 (R u106 Z2093 106) 121),Z3514,Z4136⟩,⟨(R u85 Z1110 85),(R u57 Z2490 57),Z3761,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),Z2560,Z3775⟩,⟨Z287,Z1510,Z2798,Z3935⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1889 101),(R u127 (R u95 Z3241 95) 127),Z4036⟩,⟨Z926,(R u121 Z2109 121),Z3522,Z4142⟩⟩,⟨⟨(R u1 Z45 1),Z1220,(R Z2620 u59 59),Z3825⟩,⟨Z406,(R (R Z1548 u93 93) u96 96),(R (R Z2881 u52 52) u64 64),Z3955⟩,⟨Z690,(R u101 Z1934 101),Z3321,(R Z4057 u91 91)⟩,⟨Z962,(R u108 Z2255 108),Z3579,(R Z4162 u60 60)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1310 u28 28) u58 58),Z2686,Z3875⟩,⟨Z473,(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),Z3998⟩,⟨(R u79 Z804 79),(R Z2009 u111 111),Z3417,(R (R Z4076 u60 60) u96 96)⟩,⟨Z1038,Z2339,Z3653,Z1038⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1367 u31 31) u59 59),Z2766,(R Z3915 u60 60)⟩,⟨Z512,Z1785,(R u127 (R u121 Z3132 121) 127),Z4017⟩,⟨Z894,Z2051,Z3491,Z4124⟩,⟨(R u21 Z1081 21),Z2375,Z3722,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1189,(R (R Z2567 u52 52) u58 58),Z3782⟩,⟨Z293,Z1514,Z2806,Z3941⟩,⟨(R u108 Z611 108),(R u101 Z1894 101),(R u127 Z3293 127),Z4042⟩,⟨Z932,(R u108 (R u106 Z2156 106) 108),Z3546,Z4146⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1229 u87 87) u96 96),(R Z2641 u123 123),Z3829⟩,⟨(R u65 Z434 65),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z2885 u52 52) u64 64),Z3959⟩,⟨Z706,(R u101 Z1939 101),Z3327,(R Z4061 u91 91)⟩,⟨(R (R Z988 u87 87) u91 91),(R u108 (R u106 Z2265 106) 108),Z3613,(R (R Z988 u87 87) u91 91)⟩⟩,⟨⟨(R u65 Z128 65),Z1316,(R Z2696 u100 100),Z3879⟩,⟨(R u106 Z489 106),(R Z1737 u42 42),(R u121 Z2941 121),Z4002⟩,⟨(R u79 Z812 79),Z2019,Z3433,Z4085⟩,⟨(R u21 Z1044 21),(R Z2351 u42 42),Z3660,(R u21 Z1044 21)⟩⟩,⟨⟨Z172,Z1440,Z2771,Z3921⟩,⟨Z521,(R Z1813 u100 100),Z3166,Z4021⟩,⟨Z899,(R Z2058 u100 100),Z3501,Z4128⟩,⟨(R u85 Z1103 85),(R (R u47 (R Z2406 u15 15) 47) u63 63),Z3746,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1195,(R Z2591 u122 122),Z3787⟩,⟨(R u79 Z344 79),Z1519,(R Z2832 u63 63),(R Z3945 u91 91)⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1901 101),Z3301,Z4046⟩,⟨Z944,(R u47 Z2181 47),Z3568,(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),(R Z2646 u123 123),Z3833⟩,⟨(R u65 Z449 65),Z1659,Z2907,Z3984⟩,⟨Z722,(R u47 (R u37 Z1960 37) 47),Z3337,(R Z4066 u96 96)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u47 (R u37 Z2287 37) 47),Z3617,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z148 36),(R Z1337 u122 122),(R u37 (R u21 Z2720 21) 37),Z3900⟩,⟨Z497,(R Z1761 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4007⟩,⟨(R u21 (R u1 Z842 1) 21),Z2026,Z3439,Z4090⟩,⟨(R u85 Z1061 85),Z2365,Z3666,(R u85 Z1061 85)⟩⟩,⟨⟨Z179,(R u21 Z1452 21),Z2790,(R Z3925 u96 96)⟩,⟨(R u79 Z539 79),(R u36 Z1822 36),(R (R Z3181 u58 58) u64 64),Z4027⟩,⟨Z906,(R u57 Z2076 57),Z3509,Z4133⟩,⟨(R u85 Z1107 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3758,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1200,Z2613,Z3816⟩,⟨Z402,Z1544,(R u127 Z2849 127),Z3951⟩,⟨Z651,(R u37 Z1910 37),Z3317,(R Z4051 u91 91)⟩,⟨Z954,(R (R Z2222 u111 111) u123 123),Z3574,(R Z4156 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),Z2678,Z3866⟩,⟨Z462,(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),(R Z3988 u96 96)⟩,⟨(R u95 (R u79 Z753 79) 95),(R u101 Z1987 101),Z3395,(R Z4072 u96 96)⟩,⟨Z1020,(R Z2325 u111 111),Z3632,Z1020⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨Z502,(R u36 Z1773 36),(R (R Z3100 u122 122) u123 123),(R Z4011 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2031,Z3452,(R Z4097 u60 60)⟩,⟨(R u21 Z1077 21),Z2370,Z3716,(R u21 Z1077 21)⟩⟩,⟨⟨Z247,Z1501,Z2794,Z3931⟩,⟨Z565,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3207 u122 122),(R Z4031 u60 60)⟩,⟨Z922,(R u121 (R u106 Z2096 106) 121),Z3515,Z4137⟩,⟨(R u85 Z1111 85),Z2511,Z3762,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
