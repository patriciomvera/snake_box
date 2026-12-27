import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126458065109076) (lf 57349) (lf 57349)) (lf 7315365933) (lf 123709085573321) (lf 2056419)) (node (lf 92918464454791) (lf 12416606375) (lf 123709622493385) (lf 3227907)) (node (lf 1237015) (lf 1859779) (lf 15101305041) (lf 3178833)) (node (lf 8412526037914533249156) (lf 119310502125705) (lf 15638241449) (lf 17046683683))) (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 14698586323) (lf 16443416757)) (node (lf 9731956871) (lf 4228358203) (lf 16846151899) (lf 3162391)) (node (lf 1269787) (lf 117111478853765) (lf 125909316706469) (lf 3309935)) (node (lf 8486285992611741450374) (lf 1925325) (lf 1925347) (lf 12080144436))) (node (node (node (lf 13221601413) (lf 16643981419) (lf 13221601413) (lf 13221601413)) (lf 11879702673) (lf 121510599237781) (lf 16980599005)) (node (lf 1543675923) (lf 499765) (lf 139103322218709) (lf 3326247)) (node (lf 999903581216882830) (lf 56630687883271) (lf 495452590436827174) (lf 126453501706256)) (node (lf 128104984289447) (lf 6241755149) (lf 13503584176538449985582) (lf 14228676692))) (node (node (lf 11208417415) (lf 32988906012708) (lf 119311441748167) (lf 17114816735)) (node (lf 46732801122323) (lf 2089151) (lf 123710025195735) (lf 3326271)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 57731273269289) (lf 14228414548)) (node (lf 876603) (lf 14966989007) (lf 15906513073) (lf 2064579)))) (node (node (node (node (lf 286727) (lf 16913170516) (lf 286727) (lf 286727)) (lf 11611185293) (lf 114912724066449) (lf 1859763)) (node (lf 110510650499205) (lf 12819161239) (lf 1117015867454570696) (lf 3318163)) (node (lf 1237139) (lf 55531042054213) (lf 6913040483) (lf 3293521)) (node (lf 56627600613383) (lf 8560262138234951729288) (lf 16712016073) (lf 13087604776))) (node (node (node (lf 872488965) (lf 139653010145376) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 14698569875) (lf 1121530463204868280)) (node (lf 1187857) (lf 4228341787) (lf 1810525) (lf 3244315)) (node (lf 14698373275) (lf 125907840311429) (lf 9003074085041039229092) (lf 3219847)) (node (lf 26940786663433) (lf 1794243) (lf 16980484325) (lf 117659824472116))) (node (node (node (lf 1543577607) (lf 17046683755) (lf 1543577607) (lf 1543577607)) (lf 11879653521) (lf 8117540287063797563540) (lf 16980353213)) (node (lf 10134659219) (lf 103916332548268) (lf 1135030266232520908) (lf 3260715)) (node (lf 303139) (lf 98531217821735768159698950) (lf 131407143297191) (lf 139647641436176)) (node (lf 101716705222793) (lf 15906480325) (lf 17114718415) (lf 15033983072))) (node (node (lf 1122313) (lf 101716973740197) (lf 118211661586583) (lf 17114833145)) (node (lf 3556941829) (lf 507964) (lf 14967070935) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 57729259986953) (lf 66527500509225) (lf 15033720928)) (node (lf 1925293) (lf 16040845519) (lf 1071986469257216176) (lf 117661166649416)))) (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 14027399313) (lf 16712114405)) (node (lf 900812293645844612) (lf 104465954029718) (lf 6241869907) (lf 3211529)) (node (lf 14429642887) (lf 55531042021381) (lf 1876069) (lf 3342691)) (node (lf 96218610196615) (lf 647235) (lf 9150634525732254580904) (lf 123156577386536))) (node (node (node (lf 1409392645) (lf 136354743648356) (lf 1409392645) (lf 1409392645)) (lf 1450033) (lf 50583239802948) (lf 13946306040904549089338)) (node (lf 360314359609655304) (lf 16845889723) (lf 53332555767885) (lf 3260709)) (node (lf 50579279872012) (lf 8412670172895966150788) (lf 9003074085041038983332) (lf 10939924496)) (node (lf 468396903785332744) (lf 5436448837) (lf 16980484269) (lf 12080472116))) (node (node (node (lf 2617434119) (lf 17047715966) (lf 2617434119) (lf 2617434119)) (lf 3557187603) (lf 9003002018649834291348) (lf 69827243663423)) (node (lf 12013723795) (lf 1564735) (lf 53332690001999) (lf 3211569)) (node (lf 1351843) (lf 127008023060679) (lf 1071984270166769830) (lf 12080930868)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 131407143362735) (lf 15436636262))) (node (node (lf 40134925950983) (lf 103915996881045) (lf 972895731106496662) (lf 2089185)) (node (lf 5704687637) (lf 1597507) (lf 17114587343) (lf 3227975)) (node (lf 125905692598437) (lf 468414498119122952) (lf 128108608659625) (lf 15436374118)) (node (lf 1053944579064430754) (lf 53331750412361) (lf 811091) (lf 13422649416)))) (node (node (node (node (lf 1597573) (lf 16913186902) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 5704933395) (lf 16980549845)) (node (lf 112709673787525) (lf 16711622825) (lf 6376087579) (lf 3244301)) (node (lf 180244) (lf 117111747322053) (lf 486445941139456036) (lf 3342701)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 876643) (lf 15771959336))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 3288670225) (lf 121510599237843) (lf 17114816731)) (node (lf 97317584773257) (lf 1548349) (lf 123709890978005) (lf 3211559)) (node (lf 14966595727) (lf 56630687899719) (lf 495453140528414790) (lf 13087408144)) (node (lf 101716168335525) (lf 6241755205) (lf 1957999) (lf 139650057355316))) (node (node (lf 11208302727) (lf 12148170899) (lf 51682885648454) (lf 69827176546366)) (node (lf 1220629) (lf 1564859) (lf 69825364418639) (lf 3277107)) (node (lf 1351717) (lf 118211393151111) (lf 57731273498697) (lf 1597603)) (node (lf 483373) (lf 7449731143) (lf 1958065) (lf 1925315))) (node (node (lf 2751602697) (lf 9002857885867424759956) (lf 119311441764553) (lf 139654890193120)) (node (lf 98966046916740) (lf 811075) (lf 53332622934096) (lf 3195211)) (node (lf 125906229502117) (lf 128106595147973) (lf 136904835915977) (lf 16643981347)) (node (lf 7315267629) (lf 53331750363153) (lf 2056437) (lf 139651399532616))))) (node (node (node (node (node (lf 155653) (lf 14227955796) (lf 155653) (lf 155653)) (lf 11879686309) (lf 14027448521) (lf 2056403)) (node (lf 110510650499207) (lf 12819308711) (lf 136903762026697) (lf 3252619)) (node (lf 5838659603) (lf 1613893) (lf 15101304993) (lf 3211601)) (node (lf 8412526040113556504708) (lf 8560262142083443769540) (lf 136904835899593) (lf 17046986878))) (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 14295916691) (lf 2039929)) (node (lf 11745239183) (lf 4094124083) (lf 14967070875) (lf 3277079)) (node (lf 1270064576834265106) (lf 125907571875973) (lf 128108474179749) (lf 3342703)) (node (lf 1384489) (lf 1695939) (lf 2056427) (lf 13087703092))) (node (node (node (lf 11074183301) (lf 16644923512) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 119311307415701) (lf 16980598973)) (node (lf 1812127763) (lf 499757) (lf 139103322218701) (lf 3162411)) (node (lf 15100813457) (lf 98530627489893313900199942) (lf 131407277777063) (lf 15771762704)) (node (lf 128105521160359) (lf 14027432133) (lf 17114718439) (lf 14362001475))) (node (node (lf 13355901063) (lf 32988906012692) (lf 122610110881991) (lf 17114816703)) (node (lf 172037) (lf 4228358193) (lf 123710025162959) (lf 3350935)) (node (lf 55528894341157) (lf 1646665) (lf 66527500738633) (lf 14362001443)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 1908945) (lf 17046683715)))) (node (node (node (node (lf 548871) (lf 139652204838996) (lf 548871) (lf 548871)) (lf 15906218149) (lf 14027432081) (lf 1728691)) (node (lf 110512261111941) (lf 104465954128038) (lf 1117015867454554312) (lf 3326211)) (node (lf 14429642899) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3342673)) (node (lf 10846892702916925472774) (lf 8560262142083443769480) (lf 16712016041) (lf 109962437656616))) (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 8043744303020015894674) (lf 2056315)) (node (lf 26939175837705) (lf 8254906427) (lf 53332555817045) (lf 3277083)) (node (lf 119859250946194) (lf 125908377182341) (lf 8707908163813707907236) (lf 3277179)) (node (lf 26940786647049) (lf 1925339) (lf 15906676941) (lf 123157382692916))) (node (node (node (lf 2617319431) (lf 17047576702) (lf 2617319431) (lf 2617319431)) (lf 797232803100295312) (lf 9003002018649834406036) (lf 9335178535360133824700)) (node (lf 10403094675) (lf 138551150198964) (lf 1826911) (lf 3309867)) (node (lf 319523) (lf 118211393167559) (lf 1071984270166999238) (lf 11274616867)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 17114718383) (lf 15301640259))) (node (node (lf 1140924423) (lf 103915996995749) (lf 122609976533143) (lf 2089213)) (node (lf 5704425477) (lf 4161241136) (lf 17114587355) (lf 3293509)) (node (lf 88255274414894044026257412) (lf 44535120437257) (lf 15638257893) (lf 15301640227)) (node (lf 1532079) (lf 16040714383) (lf 1007715) (lf 123158724870216)))) (node (node (node (node (lf 1106053) (lf 14362173526) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 1728595) (lf 16712114389)) (node (lf 1155085) (lf 104465551376534) (lf 8255152219) (lf 3293449)) (node (lf 1761431) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3178861)) (node (lf 127005338443943) (lf 876623) (lf 1925227) (lf 125355600674856))) (node (node (node (lf 2483200005) (lf 16913301604) (lf 2483200005) (lf 2483200005)) (lf 3288719401) (lf 50583239802900) (lf 17114833147)) (node (lf 88520417992845) (lf 12550824091) (lf 6510321749) (lf 3309861)) (node (lf 50581561622548) (lf 1630279) (lf 1892455) (lf 92368640737296)) (node (lf 468400752277372936) (lf 6241787981) (lf 139104127590605) (lf 15772057652))) (node (node (lf 4764917767) (lf 11289668610479358230546) (lf 1761367) (lf 69827243532351)) (node (lf 14161207443) (lf 8523341883) (lf 69825498701911) (lf 3244337)) (node (lf 1368227) (lf 118210990497927) (lf 1071983720075411622) (lf 548899)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 9372022478413690945710) (lf 876611))) (node (node (lf 1140924421) (lf 134702322458773) (lf 999917878962077846) (lf 2072825)) (node (lf 46732801122309) (lf 565315) (lf 9371954918371161194702) (lf 3293511)) (node (lf 99517145063557) (lf 468418346611163144) (lf 16712016103) (lf 1925155)) (node (lf 1417261) (lf 53331750412305) (lf 811059) (lf 15772221512)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 6107619411) (lf 16980549813)) (node (lf 112159850864772) (lf 136901614280873) (lf 14967087323) (lf 3293453)) (node (lf 1476558856) (lf 125907840344261) (lf 468429893160960036) (lf 3211631)) (node (lf 11745419399) (lf 1695949) (lf 1007723) (lf 136350717116456))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (lf 11215841098488869093392) (lf 119311307530389) (lf 17114816699)) (node (lf 7674638247921714299016) (lf 4094124085) (lf 139103322218715) (lf 3227943)) (node (lf 999887088542466190) (lf 47833655336967) (lf 495453140528414758) (lf 116557896908816)) (node (lf 92919941079177) (lf 7315497029) (lf 69826438291535) (lf 13422362691))) (node (node (lf 13355786375) (lf 1532083) (lf 51682885648406) (lf 69827176415294)) (node (lf 172051) (lf 17114325179) (lf 12913153249393756520526) (lf 3309875)) (node (lf 29140078370853) (lf 127008023044231) (lf 57731273498665) (lf 13422362659)) (node (lf 876589) (lf 7449862223) (lf 1941737) (lf 16643981379))) (node (node (lf 4899086345) (lf 9002839869819446395028) (lf 136903762043093) (lf 3162371)) (node (lf 116558232961156) (lf 1614019) (lf 6510329948) (lf 3244363)) (node (lf 125906229436549) (lf 110514274869385) (lf 128108608430249) (lf 16644333688)) (node (lf 4094009381) (lf 12396576851988690042896) (lf 2007267) (lf 117661971955796))))) (node (node (node (node (node (lf 286725) (lf 15772319828) (lf 286725) (lf 286725)) (lf 12685025453) (lf 114912858284177) (lf 2056371)) (node (lf 110512261111943) (lf 12416508055) (lf 1008925627905638600) (lf 3260675)) (node (lf 5838659591) (lf 46734412161093) (lf 8302034753247350751392) (lf 3244369)) (node (lf 1368103) (lf 7969930299079227113608) (lf 136904835899561) (lf 98967321215016))) (node (node (node (lf 873787397950718084) (lf 136354475212896) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 14698602707) (lf 16712114393)) (node (lf 13892722831) (lf 8254890043) (lf 14698569883) (lf 3293463)) (node (lf 12550627475) (lf 125908377247941) (lf 130307497435301) (lf 3252619)) (node (lf 26940786663461) (lf 1794255) (lf 1941613) (lf 109963242962996))) (node (node (node (lf 13221666949) (lf 2064491) (lf 13221666949) (lf 13221666949)) (lf 11879686313) (lf 134704470204565) (lf 16980484317)) (node (lf 3422740499) (lf 139100906021045) (lf 139103053717709) (lf 3195179)) (node (lf 15033704592) (lf 98531217785703672605851654) (lf 128108608413863) (lf 136349106503696)) (node (lf 97318121808009) (lf 14832771277) (lf 16040911055) (lf 14362894422))) (node (node (lf 13356032135) (lf 29140413874196) (lf 122610110881943) (lf 17114718399)) (node (lf 434197) (lf 4161241136) (lf 15101321431) (lf 3178821)) (node (lf 55528894275589) (lf 40136939708425) (lf 66527500738601) (lf 14362632278)) (node (lf 1433773) (lf 16040714439) (lf 1908913) (lf 17047249022)))) (node (node (node (node (lf 286739) (lf 123159664394326) (lf 286739) (lf 286739)) (lf 12684992653) (lf 15101206729) (lf 1126034062429536434)) (node (lf 110512261177481) (lf 104465954128022) (lf 1794139) (lf 3350935)) (node (lf 14429642899) (lf 55530236715013) (lf 15504023779) (lf 3211615)) (node (lf 10847144907794593103878) (lf 8560262142083443753096) (lf 15638012073) (lf 116559507521576))) (node (node (node (lf 2483101701) (lf 15301697636) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 1744981) (lf 8523833435)) (node (lf 44533509398537) (lf 12819341499) (lf 6510321755) (lf 3178789)) (node (lf 6241624085) (lf 7822338331541218279556) (lf 9003056068993060733092) (lf 3342715)) (node (lf 57727649128457) (lf 1053962173398220994) (lf 15906676909) (lf 125356405981236))) (node (node (node (lf 4764803079) (lf 16913465464) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 9002984002601856041108) (lf 2089087)) (node (lf 12013707411) (lf 138551150198956) (lf 53332690034775) (lf 3326251)) (node (lf 417827) (lf 127007486189767) (lf 1071984270166999206) (lf 11275624488)) (node (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 140203773452495) (lf 15302418532))) (node (node (lf 2751537159) (lf 103916265447589) (lf 999917878962176198) (lf 17114833121)) (node (lf 5704687637) (lf 507952) (lf 14967038159) (lf 3342661)) (node (lf 99517413531813) (lf 57729259970569) (lf 136904835916005) (lf 15302156388)) (node (lf 1925295) (lf 8781650092566125265038) (lf 1007699) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 15772336214) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 5839167571) (lf 16712114357)) (node (lf 9887797121270329483268) (lf 12416622761) (lf 6376087635) (lf 3178765)) (node (lf 14429642887) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3195245)) (node (lf 11342766215) (lf 745539) (lf 893035) (lf 126455112319016))) (node (node (node (lf 4630683653) (lf 139653278580836) (lf 4630683653) (lf 4630683653)) (lf 3288703017) (lf 46734747664404) (lf 16980599003)) (node (lf 97316511015049) (lf 16845856923) (lf 6510321741) (lf 3326245)) (node (lf 50581561573388) (lf 47834058006599) (lf 61029942616135) (lf 98965710602256)) (node (lf 468400752277356552) (lf 7315529805) (lf 139104127590573) (lf 136351522422836))) (node (node (lf 4765048839) (lf 1482931) (lf 52232641470535) (lf 69826438225983)) (node (lf 14161240211) (lf 8523341871) (lf 69825498701903) (lf 3195187)) (node (lf 1466531) (lf 127007083520135) (lf 1908841) (lf 1597475)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 1958125) (lf 1925187))) (node (node (lf 2751537157) (lf 6936804533563976614036) (lf 999917328870719638) (lf 2072801)) (node (lf 117110136283283) (lf 581699) (lf 1843297) (lf 3342663)) (node (lf 125906229469349) (lf 468418346611146760) (lf 15638257865) (lf 1335403)) (node (lf 3288703013) (lf 53331750395977) (lf 679987) (lf 136352864600136)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 5839151123) (lf 16443547861)) (node (lf 112161729912964) (lf 136351858458792) (lf 16846135515) (lf 3326221)) (node (lf 180232) (lf 112713432342661) (lf 486445941139210276) (lf 3244399)) (node (lf 15503581351) (lf 1679555) (lf 1941739) (lf 16912810024))) (node (node (node (lf 13221568645) (lf 16913317990) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 117112149942421) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 499771) (lf 139103053766869) (lf 3260711)) (node (lf 999903581619568790) (lf 56629748359175) (lf 468430992672604198) (lf 117657408552976)) (node (lf 101716705222823) (lf 5167947789) (lf 69826438291503) (lf 13423370312))) (node (node (lf 11208351879) (lf 1466515) (lf 47834259308566) (lf 69826371108926)) (node (lf 3556941843) (lf 1564847) (lf 12913288357932669026382) (lf 3211583)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 66527500755017) (lf 13423108168)) (node (lf 385059) (lf 4058707078566841466894) (lf 1941713) (lf 16644595832))) (node (node (lf 4899282953) (lf 9002857884217955877012) (lf 123709622509769) (lf 3187075)) (node (lf 116560313360530) (lf 1630403) (lf 6510329936) (lf 3293515)) (node (lf 6641602578041397330052) (lf 114912455614601) (lf 16712016101) (lf 2064419)) (node (lf 3020201997) (lf 12396644407632502292496) (lf 2007251) (lf 123159530176596))))) (node (node (node (node (node (lf 155655) (lf 136353669906516) (lf 155655) (lf 155655)) (lf 12684992677) (lf 14027432137) (lf 1859795)) (node (lf 92918464454789) (lf 12819259559) (lf 1117015867454570708) (lf 3293443)) (node (lf 1252047976952643590) (lf 55530505183301) (lf 1859683) (lf 3260753)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 128108474212521) (lf 11274838056))) (node (node (node (lf 1089541) (lf 16913268832) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 14430134419) (lf 16711884985)) (node (lf 11745222791) (lf 4228341811) (lf 9224371956933029675162) (lf 3326231)) (node (lf 14698111123) (lf 117111747289221) (lf 9003074085041039229124) (lf 3187075)) (node (lf 22542605918217) (lf 1925327) (lf 1639370194860736556) (lf 116560312827956))) (node (node (node (lf 13221798021) (lf 2064619) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 9003002018649834406084) (lf 16980484285)) (node (lf 5570224147) (lf 139100905971885) (lf 1008927827197329612) (lf 3244331)) (node (lf 1335331) (lf 98531217821732469624815622) (lf 127008828350631) (lf 16912613392)) (node (lf 101716168319113) (lf 14832738501) (lf 16040911023) (lf 15033172035))) (node (node (lf 7305658333200028598407) (lf 32988905898004) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 696341) (lf 4161241136) (lf 140202699612375) (lf 3195205)) (node (lf 88253503491431971867082756) (lf 44535120453641) (lf 57731139051561) (lf 15033172003)) (node (lf 1532077) (lf 13893165199) (lf 1712305) (lf 116561655005256)))) (node (node (node (node (lf 548883) (lf 125358687682646) (lf 548883) (lf 548883)) (lf 15906349229) (lf 123709085524113) (lf 16980582645)) (node (lf 756683911430455428) (lf 101167016493206) (lf 6376104027) (lf 3178761)) (node (lf 1237127) (lf 55531042086981) (lf 8634112179769926238370) (lf 3318163)) (node (lf 11745435815) (lf 630851) (lf 136904835670185) (lf 117659019165736))) (node (node (node (lf 4630585349) (lf 15772450916) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 51132995510293) (lf 8523833403)) (node (lf 360314359609671688) (lf 16845873339) (lf 6241869909) (lf 3227941)) (node (lf 32987093827596) (lf 8412634141899923931268) (lf 9003074083391570215076) (lf 9663963152)) (node (lf 468400752277372964) (lf 1679437) (lf 16980484301) (lf 126455917625396))) (node (node (node (lf 2617368583) (lf 139654620758136) (lf 2617368583) (lf 2617368583)) (lf 3959857203) (lf 9003002017000365523092) (lf 69827243663455)) (node (lf 14161191059) (lf 138551150149804) (lf 69825498701915) (lf 3178801)) (node (lf 811043) (lf 113812943986823) (lf 1044962122311188646) (lf 12080021539)) (node (lf 8560081976655523119240) (lf 1695823) (lf 140203773452463) (lf 15435874371))) (node (node (lf 4899020807) (lf 101716973625493) (lf 999917878962176150) (lf 2089209)) (node (lf 5704425477) (lf 491568) (lf 17114587351) (lf 3211591)) (node (lf 95119098552453) (lf 468418346611163204) (lf 128108608659657) (lf 15435874339)) (node (lf 1925307) (lf 1712209) (lf 1007667) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 136353804124246) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 6107603027) (lf 16980549861)) (node (lf 95117487743109) (lf 16711622837) (lf 8255168603) (lf 3195149)) (node (lf 1543675913) (lf 97926681115943859833552900) (lf 486445941139456068) (lf 3309933)) (node (lf 15503532199) (lf 876635) (lf 909419) (lf 11275165736))) (node (node (node (lf 4630814725) (lf 15435915366) (lf 4630814725) (lf 4630814725)) (lf 3288702993) (lf 50583239688212) (lf 16980598971)) (node (lf 97317584773263) (lf 9224227824150620029082) (lf 6241820749) (lf 3162407)) (node (lf 10805797007) (lf 56630151028807) (lf 61029808136231) (lf 9664225296)) (node (lf 97318121824421) (lf 5436448781) (lf 9298226494919463764140) (lf 16912908340))) (node (node (lf 10134560903) (lf 12550840499) (lf 52232641372183) (lf 69827176546398)) (node (lf 7748434236364146507923) (lf 1432213954964701230) (lf 69825364451415) (lf 3227955)) (node (lf 1859747) (lf 127008023109831) (lf 66527500755045) (lf 1335363)) (node (lf 368675) (lf 6375989319) (lf 1958097) (lf 1597547))) (node (node (lf 4899020805) (lf 9002857885867424759972) (lf 123709622509781) (lf 2040033)) (node (lf 117110136283269) (lf 680003) (lf 53332690051153) (lf 3162443)) (node (lf 125905424130181) (lf 119310502125765) (lf 15638257833) (lf 1925283)) (node (lf 4094042157) (lf 53331750395921) (lf 67076786634802) (lf 16913072200)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 14430150867) (lf 16443547829)) (node (lf 1215997189231337478) (lf 1531963) (lf 14832853147) (lf 3293455)) (node (lf 163848) (lf 125908377215173) (lf 130307497681061) (lf 3285391)) (node (lf 15503515783) (lf 1794253) (lf 1958123) (lf 139649252048936))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 11879702697) (lf 121510599237829) (lf 9372081034554964132026)) (node (lf 1204243) (lf 4094074925) (lf 123709890928845) (lf 3309863)) (node (lf 999903581619536014) (lf 56630687948871) (lf 495453140528185382) (lf 123154966773776)) (node (lf 97318121824393) (lf 7315628109) (lf 13503516619794991923246) (lf 14227767363))) (node (node (lf 13355835527) (lf 1482805) (lf 51682885550102) (lf 17114816751)) (node (lf 5704425491) (lf 17114325167) (lf 12913288357382577635406) (lf 3277119)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 66527500754985) (lf 14227767331)) (node (lf 876591) (lf 14027448519) (lf 1941681) (lf 2064451))) (node (node (lf 79791760605864921497911300) (lf 9002857885867424645268) (lf 136903762043081) (lf 3195139)) (node (lf 116560313360516) (lf 1728707) (lf 6510313552) (lf 3342667)) (node (lf 8412490009117514285188) (lf 128107668906183) (lf 15638241481) (lf 2064547)) (node (lf 7315234853) (lf 12396644407632368042000) (lf 2007219) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1162318c59b0c61 0x17fc13f48538672 0x954146427584ea 0x215e20a845a90ab) (w 0x117a42cc5ed0cb5 0x17ec298485b8672 0x18242a6452b8a56 0x21762fa845a8a63)) (q (w 0x112622885fd0891 0x1132228c4150865 0x98a42fc0f70642 0x17d4430c2c101ca) (w 0x97412d812a90c7 0x1af638f86bc90cb 0x219e3db85a90f59 0x21a640485a90ffd))) (q (q (w 0x21ae30a861b1099 0x1162436c5090a71 0x1ca437c486f882a 0x21ce1a9806690e3) (w 0xa3243ac2e10521 0x16a4293487785c2 0x11c243dc31f10f3 0x1394237487d86a2)) (q (w 0x22062f6865690ff 0x21da441c319088d 0x20bc0f8488584aa 0x221e0a8816d02ea) (w 0x2072444c35308e5 0x5b40f8488b8aae 0x93c32b82d6911b 0x183c3db488f8bde)))) (q (q (q (w 0x1a2435248918c2a 0x183c30c88068d13 0x186c30c87a68d4b 0x1b2c38786fc9127) (w 0x7c244ac1e30732 0xa3a44bc59f0b96 0x96413c4899832a 0x3d4012489b81ea)) (q (w 0x227e1a98024913b 0x1b360f1868d0d99 0x1a9a450c5f30a35 0x1f7401246a78d1a) (w 0xd4c23847dd8ef6 0x229626984fc9147 0xa42453c1970aa1 0xb6c0f848a9831e))) (q (q (w 0x227e17e889e85b7 0x196a455c4150869 0x182c14748ad8c5a 0x22c631a84a6915f) (w 0x78a459c5f50869 0xf942e946cb8d96 0x126c1e383ac916b 0x54c0aa828e916f)) (q (w 0xd5c1a687e89173 0x22f616082629177 0x227245fc15f04cd 0x19cc3fb489d81ee) (w 0x230e24e860c9183 0xe32462c5b70bd1 0x17a2463c3ef00d2 0x22dc22548c98b4a))))) (q (q (q (q (w 0x198431f48b7889a 0x19860f681eb0942 0x1832465c31f0a59 0x36413348cd8c7a) (w 0xc64203838c919f 0x234e14b862891a3 0x98a46ac6130906 0x134c22c48d78bea)) (q (w 0xe64438871a91b3 0x237616a88db8b7e 0xbba46fc159035d 0x1c9434048e18582) (w 0x239600886c711c7 0x113a473c2c703e1 0xb1447348e98952 0x4447186fa91cf))) (q (q (w 0x21940a048e38732 0xac431f48eb851a 0x23b612e860d051a 0x199a477c2b50c7d) (w 0x223413d48f18c0a 0x23ce39286fa911b 0x10c247ac25504f5 0x105446c48f78612)) (q (w 0x23ee12b81f091f3 0xbaa2d9c5b30a4d 0x146a175c64b0572 0x1a3434548fd82be) (w 0x1a3612c80d68d17 0x145a47fc0d9086d 0x7c2480c4310be2 0x9ec13c82d9040e)))) (q (q (q (w 0x1832481c25510aa 0x241e31e890584b6 0x242621883030a4d 0x1832485c25b03e1) (w 0x3c4219490d8c6a 0xbba488c4b3121f 0x16ac29349138462 0x245e31d81f0922b)) (q (w 0x47a477c8ef0c19 0x13a4237491981ca 0x2476080811c9237 0x13fa48fc5670361) (w 0x1a04008492187de 0x184429346818d06 0x248e18484368d07 0x249603e856706e1))) (q (q (w 0xdc2493c2970f71 0x1f42b389298612 0x24b603c811c9257 0xeb4497c4251199) (w 0x16742d685ab03e2 0x1e9418487ac9263 0x24d636687229267 0xa3249bc1010231)) (q (w 0x24e60a9819d1216 0x67449c82871261 0x24c62ce85ad02a6 0xcb41cf83a111d9) (w 0x1a0c2948047004a 0x95413b48ed9262 0x24ee03e81b29263 0x9249ec2b10c19)))))) (q (q (q (q (q (w 0x64c0f8493f84b2 0x239647281e29283 0x78a47ac29711e9 0x1f41b846c78d8e) (w 0x1bee37d83989287 0x9fc13c8173127d 0x1814157888c84ff 0x19cc428488d8b46)) (q (w 0x47a4a2c66f127f 0x16a4294494780d2 0x252e45982649293 0x9e24a6c04304f1) (w 0x3b4132494f840e 0x254e14b893092a3 0x1cce03e807b0e65 0x14a24aac29710a9))) (q (q (w 0x39c21b49578b6a 0x256e03b811e92b3 0x19ee33e867b0021 0x224433ec0ed023d) (w 0x19f43db495d80fa 0x258603e829712bf 0x20ca476c15311d9 0x119c23088ed1256)) (q (w 0x1e744ae89610c52 0x19419982fd032e 0xd5c21685470a8a 0xd443fb89450c9a) (w 0x12cc21944618ce6 0x24ae259845091db 0x1186230881901ce 0x11424aec4b309f5)))) (q (q (q (w 0x40422f496181da 0x2596170866692c7 0x168c48b49678996 0x25a60738432922f) (w 0x18e44b5c4eb0ccd 0x25be26584fa92db 0x4624b8c25b056d 0x11824b9c10101b2)) (q (w 0x39c08c44618ce6 0x25de20a845c92eb 0x87c2df82d31269 0x236249ac6570cb6) (w 0x57c48f49798826 0x25ee034811c923f 0x23524bec7270d59 0x120c31448d58a8a))) (q (q (w 0x113c01e802492ff 0x9ec0ea860b04b2 0x227413f816d040a 0x5cc21180249303) (w 0x23ec44e827b0c1a 0xe941d384c91302 0x11ec241835d0736 0xa6c13f8629111a)) (q (w 0x18542a385450326 0xbf40a98065113a 0x104c46c879e84ff 0xabc156860d0cce) (w 0x23d413c820703e2 0x15240a9833304aa 0x6743cc86150a8e 0x11ec3c7835d07c6))))) (q (q (q (q (w 0x227430a85450c52 0x235417e815300ca 0xa5c33984f504fe 0x2236195852c8537) (w 0x23ee12c8025118a 0x94462c17b1189 0x79433982cc9303 0x1f448e498383d6)) (q (w 0x107c45b88c108de 0x227430a835708f6 0xa6c17e815300ca 0x260214dc1ed11aa) (w 0x185413c827504b2 0x9a613488fa916f 0x108c22685250bd1 0x9f4462802502fe))) (q (q (w 0x151445b862704d2 0x227430a85470a92 0x13d4339827f02a6 0xe6c4c1822103ca) (w 0xbf414d835d07be 0x9a603281ed11aa 0x17a213fc07d0239 0x940bd85b71226)) (q (w 0x7c4157860d0846 0xd741cd83a707be 0x81c23d84830572 0x95447a862904f2) (w 0xbf444e8269052e 0x15242a2806502a6 0x9a630a86730a8e 0x202214dc4d309f5)))) (q (q (q (w 0x9a6339846104d2 0x20222dbc0e9023d 0x2022230c67308c2 0x132c23746278ce6) (w 0x22de2fa88d8913b 0x13f2462c24d0519 0x1f448c48d587f2 0x18fc4bc860c91f7)) (q (w 0xccc475828705b2 0xa1e40c88470c26 0x504477833312f1 0x40414382830502) (w 0x1f43378945023a 0xf9c1a683e30fee 0x11843098547074a 0x20640cb879d108e))) (q (q (w 0x22fc41942878ce6 0x1d1c208838d063e 0x120c08f806900f2 0xa1c1ae80e50582) (w 0x11842a2806505fa 0xa1e33981970f3a 0xd44230c8fb0fed 0x65c339879d050e)) (q (w 0x151e03e811e850f 0x1fe245fc2310bd1 0x134c3cf48ef91f6 0x97430649138f1e) (w 0x106c46c49798846 0x9a414387b69303 0x3c449542698ce6 0x260e065813a850f))))))) (q (q (q (q (q (q (w 0x18324c2c41f08dd 0xbba159c2b50566 0x21c438642b58472 0x137e26f88718732) (w 0xb324c3c10108b9 0x34c2154989840e 0xb2c0f382ce9317 0xb3e0ac82668597)) (q (w 0x14a2282c4e50a09 0x20a24c6c52d0792 0x107c226498f8cee 0x9942f985189323) (w 0x25fe309897e9327 0x2656309847b0c51 0x18324cbc5890c51 0xeac2d087d91316))) (q (q (w 0x14342a7498b8b46 0x266e271846c9333 0x253612a894d12a5 0x78c0b5897d0d85) (w 0x1094270846c92fb 0x267e2138470933b 0x1ca437349a1821a 0xa3a4d1c7030dcf)) (q (w 0x22524d2c06300ca 0x14f24d3c5bb0b7a 0x10341c649a98be2 0x26b6286854c9357) (w 0x6824d7c5790c51 0x182c457828d044a 0x16e419985529363 0x614080828e9367)))) (q (q (q (w 0x26de3088628936b 0xab44c449b98ada 0x8ba4c4c27b04f2 0x11dc4c240a38146) (w 0x15a42af87ee845f 0x26f619c845c9377 0x153a345c68b0021 0xa3a4dfc50d0ad6)) (q (w 0xb7c16d49c1833e 0x270e0f582cc85b7 0x271630f817b04f5 0x95442a8225051d) (w 0x272631b81f1138f 0x9ea4e5c5090a75 0x16a4297494f929e 0x273e157860c939b))) (q (q (w 0x14f24e8c2db10a9 0x275619c89d38a12 0x240a4ebc62b0c95 0xce41b84903938e) (w 0xfb605283ec93b3 0x276e00d801301f5 0x149a4eec0610515 0x152a4efc5ab0636)) (q (w 0x23cc37449e18a1a 0x14ba479c3150732 0xc2441949e38c02 0x8240bf49e58fee) (w 0x18fa01fc151007e 0x167c2e942098b46 0xd8617e83608ba7 0x143a1afc2fd06bd))))) (q (q (q (q (w 0xbf41ae450f8602 0x10ae17f842a86bb 0xcb2198c2fb0661 0xbec197432d85f6) (w 0x6860a981a0865f 0x5f20bfc15102fd 0x5440c0417d82a2 0x60e0a881828303)) (q (w 0x254a31fc59f1169 0x185447a48b58c2a 0x169e2ca85a691eb 0x6320c5c14b0315) (w 0x534129418d8296 0xc5e179831684a7 0xd0a18ac2f30629 0xbd41a3434385ea))) (q (q (w 0xd2617a8348868f 0x59a1a2c2f50689 0x165c2e041678292 0xc4e17983128b83) (w 0x142a2dfc5970b7d 0x5240b4450b8b32 0x5ae0a4816a82d3 0x255a465c61d1195)) (q (w 0xa5c4a649538c2e 0x223630e888c929b 0x269a4abc55913a9 0x1a1c00849a78b2e) (w 0x19fe33f80108d0f 0x78a008c6850021 0x1b140f146858d86 0x78e36481e28d87)))) (q (q (q (w 0x94a362c6d704a5 0x1b5412946c98db2 0x94e36d82528dab 0xe6236bc6f70731) (w 0x1bf41cc46d98df2 0xe6637f83988db7 0x18c2285c7110a15 0x1cb431846f78e56)) (q (w 0x1a8639386a08c63 0x1a1235bc7270d6d 0x1c9c36b46858e4e 0x1a5e39486968daf) (w 0x19fa37cc7290e29 0x1ca4361467f8e52 0x1b5639486d48d87 0x1aba36cc7290db1))) (q (q (w 0x1c9435d46af8e4a 0x1ba639286e88d77 0x1b12378c7250de1 0x1c7c35846c58e4a) (w 0x1bf638f87068d63 0x78a008c71f0021 0x1c3c34941e38e3e 0x1a6e387869a8d27)) (q (w 0x1baa34fc70f0d3d 0x1c3c37946eb8e1e 0x1bfe38787088de7 0x1b6a343c70f0d0d) (w 0x1b8c37046db8e1e 0x1ad637186b48dc3 0x1a72360c6e30d81 0x1f64012469d8dc6)))))) (q (q (q (q (q (w 0xe8e1d180248dc7 0x9217fc2ff0049 0x1d5401242fb85f6 0x1c263eb80248e0f) (w 0x92178c2f10049 0xc0401242fd85fa 0xe761ce80248603 0x921d4c3a90049)) (q (w 0x1f34012470f8f12 0x1c563de80248e23 0x9238fc7c10049 0x1f9401247258fc2) (w 0x1ca63e280248e4f 0x92395c7d10049 0x1e8c012472d8f92 0x9639c80248eab))) (q (q (w 0xeb2011c0230759 0x641d647398eb2 0x7e00f83ac8033 0x1b8a1d6c7770e71) (w 0x55c28746e38eee 0x1c1e0a387068a1f 0xbc2384c7750e11 0x55c18042f18eae)) (q (w 0x1ce630a894c8603 0x1c3a285c14f0a15 0x1db4388470f8e9a 0x1c563ae87148e23) (w 0x1c9238fc7610e3d 0x1e0c39347258efe 0x1ca63b287288e4f 0x1cb2395c7710e55)))) (q (q (q (w 0x1d443aa472d8ed2 0x9639880248eab 0x992398c9390521 0x57c4c947598be6) (w 0x57c45082608eef 0x15a42b287ec8f13 0x94412788e48f47 0x15fc18f838c8f7b)) (q (w 0x8c3ee47c1881a 0x1f164218019003e 0x15fc20683230719 0x1f360cb854e8f93) (w 0x18ec4a782cd04f1 0x96413d42cd8c0a 0xb6c14647d182ea 0x7e41dd88948faf))) (q (q (w 0x1f6628c851b0b2a 0x117c20e833b0d01 0xc243fc47e188b6 0x5cc13d47e5906a) (w 0x1fe42b188349143 0xb362fc82cc9273 0x22be457819505fd 0x25363d285630f59)) (q (w 0x264e41985630fed 0x27562e185770a61 0x170c4f3c1970a99 0x27ae181844e93d3) (w 0xbba4f6c4790899 0x10c13b49ef8572 0x106420b88e293e3 0x2566259895893e7))))) (q (q (q (q (w 0x146a4fac0e7023d 0x1b44f949f782b2 0x27ee459826293f3 0x23960c3818911c9) (w 0x17da456c4cf1159 0x38c08f49fd8ca2 0x52c0a481ae93ff 0x280e08580d69403)) (q (w 0x41c351c0110d45 0x27e2503c051140b 0x39c08f843300ea 0x37c08c49f98966) (w 0x282e25584309413 0x12ac506c4cf09f5 0x284628985f6941f 0x9f2509c4a909f5))) (q (q (w 0x285e06c8a1582b2 0x12b45064a1984aa 0x286e1e5809c941b 0x6cc06d80e3140d) (w 0xc4a503c11f023a 0x287628b851902c2 0x3dc1784a1f8bd6 0x13144414a2181ea)) (q (w 0x13b427487c49447 0x288c089846f144b 0x1a1a513c41f08f2 0xc241ba4a2981b6) (w 0x7c3934a2b80fa 0x1daa516c84b0032 0x28be0a4814f0a32 0x2222518c1150e4d)))) (q (q (q (w 0x11e422548898222 0x228e08888a29467 0x6d428e80750625 0x217e310885e946b) (w 0x28de08581110fb9 0x28e610b82190cb1 0x28ee17b82f30861 0x28f610b82190cb9)) (q (w 0x6c40a580510cf5 0x3ac06f8515023a 0xfec219843100f2 0x1c5c36b86ff082e) (w 0xed41e985a70e26 0x165451d84ff09f6 0x29061b181f9147f 0x9f4521c0d9023d))) (q (q (w 0x1f6412a81590356 0x1b640f081df0b32 0x95450a4a458e06 0x291411c83fa942b) (w 0x291e12a827c948b 0x1b408e80510361 0x25407381349493 0x1c0c34b86d903b6)) (q (w 0x1e44fa469787f6 0x291415c86969497 0x27e234bca4b1476 0x13ec1e98697072e) (w 0xd8c51d861b09fe 0x2404188830f145e 0xf4c4fc4a459482 0x291442284ff09f6)))))))) (q (q (q (q (q (q (q (w 0x29045178901061e 0x1c4c2d34a419476 0x7e41da8a458dae 0x105c47b4a4d8b2a) (w 0x28ec0fc8a4d147e 0x23de27f84fb07a6 0x13ec1e9830f13f1 0x1fc451d8a2f09fe)) (q (w 0x290447b89010612 0x27e603a81b091ef 0xdca51fc5951489 0x7e451f4a418666) (w 0x293e0ac81b0948b 0x1472367c6850d9d 0x1b5c3804a51806a 0x2872529c3fb0e03))) (q (q (w 0x1c0c37386d905f2 0xd442364a5587f6 0x29660fc85a694af 0xd4189868b0dd9) (w 0x166450e4a5b85e6 0x1b9c37c8a5914aa 0x11ba52ac3fb0e06 0x28a52ec41f08f2)) (q (w 0x7c42e3819d05ba 0x1cec3b088051002 0xb1c16280a394ba 0x47406c8101148e) (w 0x14240ac81ab023e 0xec41da85170a3a 0xd8c30d823114aa 0xf4c26584cf0472)))) (q (q (q (w 0x2986335880a94bf 0x132c531c11314ba 0x299e01a811e94cb 0x13fc47b8a5f14c9) (w 0xbcc4924a5f89f6 0x6438a4a6585ea 0x18d41ab835b0046 0x141c284860d0fde)) (q (w 0xec412a851708ea 0x293420f8113075e 0x1eec3f387f314aa 0x1a9c1cc4a698c36) (w 0x292428c81070b32 0x29ae0ce88e68d4f 0x54c44a8593106e 0x195416982931396))) (q (q (w 0x95411982e905a2 0x7d40d28a470572 0x40451786a702b2 0x47452680d90182) (w 0x1f41fa8a65023e 0x186c1e984cb14d2 0x166428c46a7899e 0x29b633587f894d3)) (q (w 0x292402985151249 0x169c38986a1020e 0x47408f80c103f2 0x19ac424451580fa) (w 0x1a8a538c4df14df 0x292428e8107061a 0x47408f80c114ca 0x1b1436346a380fa))))) (q (q (q (q (w 0x20fa539c2a70d8b 0x29ae0a9884b14d6 0x28140298a111249 0x291c15c82e914e6) (w 0x125c351815902c2 0x8d45388397092a 0x30428a8a2f0466 0x299408f811d01b2)) (q (w 0x97c536807d07ea 0x8e4353861b07a6 0x13fc27d88f714be 0x1a9e2df8658872f) (w 0x14f438d82d30c5e 0x144c36c8895034a 0x1fdc49283f50d46 0x44c23a8a5d0666))) (q (q (w 0x293420f877d108a 0x133c11a82330fbe 0x297e40483d30996 0x29d608a810d0e49) (w 0x107c23c8a5d10be 0xba453985f694ef 0x5642898a470572 0x137c24a84970d46)) (q (w 0x40423a8333124a 0x47428a80d90182 0x1fdc03e83f5023e 0x21141e9825f14ee) (w 0x107c31087df0efa 0x297c26582350466 0x13fc27d83971012 0x5840d8439791ee)))) (q (q (q (w 0x52c0a481b0892f 0x23de4d183fa8a2b 0x14f24d1ca5d0ff1 0x8544e54a5f80a6) (w 0x3ac08f4a798432 0x142428c4a7b80ea 0x10dc18789f294fb 0x14e253fca3b0866)) (q (w 0x2a0e1eb8a8187b6 0x1a2a533c07514cd 0x58408f811d0182 0x268c4054a858356) (w 0x297e0288a5e9347 0x2a1e0b080350a35 0xc4a369c6810da5 0x13bc4284a898762))) (q (q (w 0x2a3628485169517 0x27e2528c16114a1 0x1c4c38c867b150a 0x2a161f886fa93f3) (w 0x14640ec83bf147d 0xefc28e4a8f8fb2 0x36c3404a918772 0x44c1494a938df6)) (q (w 0x28ca54bc255152b 0x10bc28b4a99883e 0x1a840834a1d943a 0xefc5224a9b8e26) (w 0x225405187f0953b 0x28e11883b9085e 0x145c2cc84b51129 0x195416989cb0146)))))) (q (q (q (q (q (w 0xb1402982e906e6 0x291c50282b9058e 0x47c08080d90182 0x6ac0d28161023a) (w 0x8d4119823902b2 0x123c27b84cb0c36 0x1c6c35340a389aa 0x166444a86d905a6)) (q (w 0x2a4428c8a7d0bd6 0x2a7451780a3034b 0x8cc1cb848f09aa 0x1b3438c40a3846a) (w 0x2a7e2ca8a590d4f 0x2a862cd85970cad 0x2874551c5eb0cad 0x12b444a83f107aa))) (q (q (w 0xb4c54f86cd0dda 0x36452382b905d2 0x5640a481ab023e 0x13f41d982350466) (w 0xb4c4564aa59542 0x24d2553ca9f153a 0x2a9c28c8a7d0bd6 0x2a7c28c4aa79542)) (q (w 0x197432b82d30bd6 0x2a9e1d98aa707aa 0xc4c21781070231 0x1c4c38b86a10dd6) (w 0x28bc28d807d14b2 0x14006814f0a2a 0xecc5528a49154e 0xe5c30d80a309fa)))) (q (q (q (w 0x2872002c2350466 0x19641b985bf0a12 0x1ba4169862f00a6 0x1bec44a8a930e36) (w 0x11e43fb400d8db2 0xdd4310841f0896 0x3425883b91012 0x58408e811f01b2)) (q (w 0x135454e81a50356 0x8cc25484f7091e 0x28e3be8845046a 0x1a86169862f0cb5) (w 0x225428b83d51545 0x283c21786a1153e 0x2a9408f86211012 0x13f41d98aa70356))) (q (q (w 0x14422877d0146 0x1611a8233072e 0x6ac52c8a9b0239 0xbe41c7851b0a2e) (w 0x14005800f05e6 0x28e24784de800b 0xf7252dc42f14b5 0xefc28b4347868e)) (q (w 0x2a6e310880887bb 0x2a6252dc0db14b5 0x2a763fb88090c42 0x123c0518a711089) (w 0x2a8e20885e894e3 0x1fdc554c5c30aea 0x2aae4288747107a 0x15d4556c3510a95))))) (q (q (q (q (w 0x19ac4d14aaf8b86 0x36425484b3153a 0x2a762848a5e9347 0x29c41eb83731345) (w 0x141cb84cb09ee 0x6ac08e811f0202 0x1b642cc8a1c94e3 0x1b9c37c84ad14b2)) (q (w 0x29aa50ec3fb0e06 0xb4412a82930cd6 0x186c52382b905d2 0x2ac620f844e94d7) (w 0x10bc53588090c42 0x14c54e89250606 0x36408084a9140a 0x47c0b081590182))) (q (q (w 0x8e450e81ab023a 0x268a50ec1ab023e 0x281454e8a6b1516 0xfc406080d90202) (w 0xe5c53884fd143a 0x47c0b08159000a 0xe5c25a81ab023a 0x28c2cc8a8e9347)) (q (w 0x27e2051ca91091e 0x296c28e8a5901b6 0x47408c807d0352 0x1b624fcca911492) (w 0x146454485990956 0x1b9c37c8a590a3a 0x1b9e54883fb0e06 0x2964381ca7d0319)))) (q (q (q (w 0x1a2c33f87190d72 0x28760d8811f0182 0x28e05186e709f9 0xd44373c411070d) (w 0x20fc3a48a5b8aea 0x29ae181866b0ff2 0x1a7404a82bd025d 0x29c652c8a9f0e32)) (q (w 0x2a445388a6b0a39 0x152c283851894d7 0x170c2ba83510b4a 0x214441e87f71556) (w 0xba2535c23114d6 0x274c5354a718572 0xf5c535ca050186 0x13f41e88a6a951f))) (q (q (w 0x6a408b80a3151e 0x8d450e806900fa 0x8cc4fc8a911492 0x1adc0c640a38472) (w 0x146c52c85090e26 0x1d453381b10a3a 0x268c5248a910146 0x28e1198005072e)) (q (w 0x6a63be866b0f01 0x28c3ef866b0fc5 0xdca002c0050352 0x1a2408340a380fa) (w 0x13f41ea86568353 0x1654534439789aa 0x268e02382fa8d6f 0x1c424fcc3f906e9))))))) (q (q (q (q (q (q (w 0x112c1a98a1d81ea 0x107c23c847110be 0x3040718a0494d3 0x29a43f6807d023e) (w 0x29ae3e5876b0202 0x1f406c8a330fd9 0x28ce20f811d0232 0xdcc35683f10dad)) (q (w 0x14c52487ed02d6 0x29ac534800100da 0x12b425a8a330202 0x1f2c416825f046a) (w 0x47a535c61b0952 0x285e0368a49142e 0x20cc53584b30ffd 0x299c18b4a6b800a))) (q (q (w 0xccc03e83f506e2 0x107c52e84750fda 0x11e442f4a8f8ffe 0x474388807d0fda) (w 0x107c0808115021a 0x5ac524868a9557 0x47408f8a670182 0x1bb403e83710d6a)) (q (w 0x11d454787ed0666 0x1dac12f8aab14ba 0x299e3ff841f0f96 0x299a547c0330361) (w 0x31c2194a67846a 0x1b44fa4aab81be 0x1dac5558a051567 0x299c4ba8a7b0f96)))) (q (q (q (w 0x29ac27d84ff0996 0x29243814005800a 0x1af40ae8201035e 0x280436e86df0d86) (w 0x1f450f83968dbf 0x12d450386db0b4e 0x1b2c3728713095a 0x1b7c16b8a010d0a)) (q (w 0x1b7e17682ef0542 0x28d40c686c10dd9 0x2a4452486a314fa 0x1b7c0ae8201035e) (w 0x6d2351ca0105de 0x1fc236fc16100ea 0x291c23c80d90a8e 0x107c0ac8303088e))) (q (q (w 0x200c35b85170c36 0x1c0e2ca8599108a 0x2a2c4048a770fed 0x107c23c887c943f) (w 0x202c41f87f9146b 0x4b449b8a1f0cd6 0x86c0d9807d1396 0xbbc176821f05aa)) (q (w 0xb0c35385a6943f 0xbcc17c838f0a2e 0x12a43818a1f0d46 0xbb415082b91402) (w 0x1a9e00284b305de 0x1c92381c61b1535 0x170c2a84a1f81ee 0x47c50c81b49493))))) (q (q (q (q (w 0x299e168865a9433 0x2a5a4d1c1511345 0x291c0ac81af030a 0x11d2535c2ed05a2) (w 0x1c5412a829300ca 0x40452e82ed05a2 0x36407b80f50232 0x107c27d84cb14d6)) (q (w 0x29de265847294d7 0x2a4608c84fb0202 0x2a52535c9ef14d5 0xe6254bc2d1030a) (w 0x133c09886cd076e 0x281453180c305aa 0x56452380d90232 0xf4c50b8a97035e))) (q (q (w 0x13fc27d82550996 0xaf440482ed0dbe 0x1f9c17782b90586 0x29ac3af87bf1006) (w 0x28045328a06942f 0x1450b8a0780fa 0x240250bc7030d4e 0xfea531c3b1076a)) (q (w 0x1b403c86810e0a 0x39c219811f0832 0x13fc27d83d314c6 0x29965008a7b1476) (w 0x13ec080833314ed 0xc24245811d06e2 0x13d4532836300fa 0x285c21686a7000a)))) (q (q (q (w 0x165402889f28d4f 0x4740d98a3b0862 0xdd453183f11202 0x6d40a4811f01d6) (w 0x16fa50bc07d0612 0xec447b4a6b8e3a 0x1aec0c648f79512 0x146c10d86c70a12)) (q (w 0xbb450081af0d6e 0xfec34e870a94ef 0xfea1dbc3b7012a 0x1aac37e8011071e) (w 0x4c406184990246 0x291c06c8119076e 0x23dc1618a7702b2 0xa8450c806d00f2))) (q (q (w 0x280417782ed0572 0x13fc27d83d30dbe 0x18bc32c43b78e06 0x11341e384c88933) (w 0x1a7650b8a648c5f 0x1884519810114d1 0x1bf633588328d57 0x17fc08081850525)) (q (w 0xb4450c811d0366 0x23de01182fc8e17 0x25f250bc6a70df9 0x1d40c281af03f6) (w 0x954089870b0526 0xa8450b883505aa 0xbbc15c82ed05a2 0x1dac416800504be)))))) (q (q (q (q (q (w 0x1c8c2df40058d4e 0x1b45558a048d4f 0x12cc073811f0232 0x1dac35587ff14f6) (w 0x142b287a30f96 0x11e44b7846c8d57 0x104c4b4470b883e 0x13ec08984cb08ea)) (q (w 0x1aac254870b0ffe 0x15942af882b06a2 0x19fa002c0050f46 0x154c3778185092e) (w 0xccc29985c30692 0x1c6452c82ee892f 0x584523868b0572 0x142428b851b02b2))) (q (q (w 0xf441fa84971022 0x181c1b8837500a6 0x1884224844b0606 0x3642b287c30ec6) (w 0x14c50244978182 0x30453d830906e2 0x159403e811d023e 0x1a2c50683988d57)) (q (w 0x133c526470b8182 0x8d42f58509126a 0x58436f8a510a36 0x14c1e883f50e16) (w 0xc0c40d837106ea 0x1aac3fd8449092e 0x1f408e811f01b2 0x1d8c27a87e90912)))) (q (q (q (w 0x203c2b288130f86 0x170c2a64497800a 0x1c2e33588188dbf 0x25be11982350d95) (w 0x159427e8aa5154d 0x47a4bec2350466 0x6ac0b0811d001a 0x8cc2b28a45034a)) (q (w 0x13dc24784d5046a 0xb54351400d92fa 0x1d8c25a800d05da 0x10b42b288130f86) (w 0xb54176400d8c42 0x171c0ce854c834b 0x15d452388e70d47 0x142408f881101b2))) (q (q (w 0x145c0ac81ab0a0e 0x293452a83b10a3a 0x133c40c83b70472 0x3427d84ff07a6) (w 0x10b4310870b1036 0x15943e18765102a 0x125c1b18005101e 0x1c2e002870a801b)) (q (w 0x298c11c83d314a5 0x12cc34e84fb09fe 0x1fec385881b141e 0x1f0c24b8363001a) (w 0x1440785651026 0x126454e85be801b 0x38c340872105a6 0x1bec36d88950182))))) (q (q (q (q (w 0x1f41fa811d023e 0x125e11a82330aca 0x47c06c8649148d 0xec428e81590356) (w 0x8e4526849714aa 0xf4c40987c30ec6 0x12a427d84cf09fe 0x2064216861b0aca)) (q (w 0x125c50383b6892f 0xede2b284a9085a 0x1aac34e8a630d2d 0x186c1db87fb14f6) (w 0x1c2c40d84cf1032 0x12a427d84ff07a6 0x15943e18763001a 0x1ca2002c005101e))) (q (q (w 0x20540118019003e 0xede1fa84fe801b 0x199a24bc07d06e9 0x290423a46978c02) (w 0x28ac403469d883e 0x1f441885670d3a 0x27bc50c469d8fea 0x1c2e20f84748d57)) (q (w 0x1a7626584f70d39 0xb4c4bec2bd05d1 0xfd450bc895140f 0x1f6c420877909fe) (w 0x1a7435582350466 0x213c26a84cf0226 0x159c435884d0cd6 0x205c3fa807d1062)))) (q (q (q (w 0x19ac426469d800a 0xfc42568a169433 0x21043bc84fd0766 0x213c11982350fb6) (w 0x201a50bc7f51432 0x285c3554a2b8966 0x1f4418856710d6 0x1a8444a46ab8fea)) (q (w 0x28ce20b8430942f 0x1434e86ab09f5 0x21345138a2a8d3b 0x39c53f46ab90d6) (w 0x21043bc807500da 0x289c40386ab13ea 0x21ac426881709aa 0x21ac35584fa90d7))) (q (q (w 0x205c34e8a19109e 0x11ca002c0051062 0xdc234eca37144a 0x142428d46ab861a) (w 0x11e420f8a5690d7 0x29162dc86569483 0x29562ba83510715 0x295e20184070f89)) (q (w 0xcba460c07d1181 0x2966225844d078e 0x1322532c01501ea 0xf4c27d4a69874a) (w 0x12b425a8a5294ef 0x23064608004952f 0x47c06c8a7104f1 0x2a962e385509537))))))))) (q (q (q (q (q (q (q (q (w 0x95414b86151535 0x2a6e089895505a2 0x2a6a553c30306e1 0x268a460c0051182) (w 0x641974a9b803e 0x2ad6225844d078e 0x2ade26a84cf0db5 0x2ae626a84cf0df5)) (q (w 0x13fa55dc3f109f9 0x105c5054abd8952 0xede25883b6882f 0x282e42580231459) (w 0x112a516c60708e9 0x21da55fc41f08f6 0x54413b4ac18226 0xccc23a4ac382aa))) (q (q (w 0x153a563c101158b 0x23da564c4750c0e 0xbf247bc34b06a6 0x107c42f4acb81ea) (w 0x2b3e18e838c959b 0x2b461a584ed08d9 0xbf40aa890d0759 0x16842874ad38602)) (q (w 0xe2c01e83828a1f 0x2b5e14b800495ab 0x26c256cc0f50899 0x9e2234c4691172) (w 0x2b5c4cb49b193e2 0x14460847f0c2a 0x27c621382fe9183 0x206256bc2551581)))) (q (q (q (w 0x23040028adb8ce6 0x27e603d89f89183 0xfc41b783d709f9 0x2b7e037811c95bb) (w 0xbb2570c12b0281 0xcdc5404ae394f2 0x28ee51d87be95cb 0x13f2573c159039d)) (q (w 0x1541a14a839506 0x29de53b84fe95d3 0x14e2367c6cf0475 0x2a0c1eac3d507a2) (w 0x2bae1b5811e9507 0xbd4179836f0f75 0x8de11b82ee95db 0x2152577c18f0515))) (q (q (w 0x7fc0b34af192e6 0x27a62bb89e895e7 0x2bd618880eb086d 0x18c1f1846b06b9) (w 0x198c158820895ef 0x198e08082908413 0x113257cc3e306c1 0xd444d04afb8c26)) (q (w 0x2bfe265865a95fb 0xd7a580c5730c51 0x1e52581c46f07c6 0xc52582c78b0aba) (w 0x5fa583c67b0dca 0x113a0bfc27b129e 0x26a44294b098842 0x40414881851353))))) (q (q (q (q (w 0x14a242dc85b05a2 0x1532585c5ad02f2 0x14a2586c54b04d2 0x107c2384b0f8a1a) (w 0x2c4e0c289569623 0x255612a89dd12a9 0xa424eec0610341 0x4143454b15830a)) (q (w 0x1bec1cc87e10206 0x11fc1a88382962f 0x2c6e20f84469633 0x160e2c1847f0c51) (w 0x146a4d7c47f135d 0xc7c2234b1d8612 0x4545884b1f8902 0x123c24a84329643))) (q (q (w 0x2c8e0768434892b 0x10d2592c2f305ee 0x14343064b2781ce 0x111c022844a9653) (w 0x151a596c6131657 0x134c4ae4b2f81ce 0x2cce46c87c69663 0x145a0f1c1e30ded)) (q (w 0x16942d487cb0ac6 0x152a37bc2f905e6 0x2cde2e68b35869a 0x236259cc5650a35) (w 0xbc259dc2f705ea 0x22f259ec0230032 0x187c3e848bd81e2 0x2cfe2b483708fa3)))) (q (q (q (w 0x2ce25a0c2f305ea 0x2ce617c82f302be 0x2d025a1c20b02f9 0xc7c2264b4180fa) (w 0x2d1e16082e8968b 0x47a5a4cb250f7d 0xf8c2384b4b80f6 0x11ec2374b4d88de)) (q (w 0x112c1e3844c969f 0x18be317844a878f 0xbb25a8c5c70bd1 0x18c2374b538472) (w 0xd642394b5588da 0x11d25acc11116af 0xcb42964b5b8222 0x2d7e18f852696bb))) (q (q (w 0x2d124f6c41f13d9 0x18645114b458c3a 0x11d2511c41f08f2 0x127c2254b6186b2) (w 0x13944444b63894a 0xd6c0cc89be96cb 0x2da603c811e96cf 0x2cf25b5cb410f75)) (q (w 0x2d1259ec7d5003e 0xbd41b84b6d8846 0x2dac3c34b6f85e6 0x1b3a5b8c5810afe) (w 0x13fa367c7d30ea6 0xe0a463c11f118e 0xd2c201857f063e 0x2dd60ac852a96e7)))))) (q (q (q (q (q (w 0xbe417985570a2d 0x2c6e18f8b1a96ef 0x11ba48dc4251235 0x181c2934b79884a) (w 0x14b45a1852696f7 0x1cc25a1c5fd0c0e 0x2df63ea875705b6 0x21e25bfc5ad0a55)) (q (w 0x9341494b818c2e 0xbdc16886510bee 0x8742e04b8385f2 0x130430c8446970b) (w 0x2e260cb828e970f 0x2e2e168823105cd 0x9ea5c6c4a90c95 0xbc25c7c2550c3e))) (q (q (w 0x5dc149835504ba 0x2df414e81b90f9a 0x15bc29685270416 0x84c0f14b7d8a1a) (w 0x9840f882a5057e 0x1d5c126825b0bee 0x1f4c3a982f70faa 0xa720f1c39505f2)) (q (w 0x78c14682930372 0x14b429381590416 0x6142a041e384be 0x182433382930b72) (w 0xe5617c82f50c02 0x161c29e829d1629 0x1f3c1ca81e30aaa 0x1f8c18f82e116fa)))) (q (q (q (w 0xbe427a88d90912 0x1164265810104be 0x1f0c17a82f708ba 0x157429e41e38c3a) (w 0xbd40c281970f9e 0x157429c439585f2 0x2df617c82f5162b 0xe54149824d10c1)) (q (w 0x1bfc35f43958f76 0x16f403d818b07fa 0x2df429e8aed06e2 0x2c1c882f50aba) (w 0x1eec1c782f905e6 0x2df62d6852890c3 0x21843e7850d0ae2 0xb643f181f102e2))) (q (q (w 0x1e1c1ca82e105ba 0x1f1c24087bb1682 0x1f543ab861d03c6 0x40459287bf0c46) (w 0x1f0c17a82f708ba 0x8c42bb81ce83c7 0x1a40ac88e1032e 0xbd42b183710a36)) (q (w 0x2ce43c382f905e6 0xb844ea8292872b 0x12043e388d90fc6 0x1efc0cb83950f76) (w 0xbdc22e8101164a 0xe5659c878705ea 0x93c2fb82ab05d1 0x62c35c86c30576))))) (q (q (q (q (w 0x14e428d821d02c6 0xe543e7855713a6 0xbd40f187cb1672 0x2c3e9875305ee) (w 0x78e3e182f905e6 0x18ac32789650fc5 0x1b12155c5b90996 0x1d4c53982e90546)) (q (w 0xb5a151c00f0fa6 0x62c11a82ed1706 0x1b2436a86bd0dba 0x3c00582a303b2) (w 0xaac2fb821d030a 0xbdc17a85390a7a 0x1f1a007c10105f2 0x10d426987bf0902))) (q (q (w 0x2e3c43b80d90fc6 0x1e1c3e5829502ea 0x15742af85570f76 0x117422c8101001e) (w 0x1f0c17982f705ea 0x3e0f187a104aa 0x22aa151c2e10525 0xb5e3df82ab81ce)) (q (w 0x2d043e387bb0902 0xa3c14a87871676 0x1e8412a87c305e6 0xb5a1cac10103c6) (w 0x2cca16bc7c305e6 0x2d043dd82d70902 0xbd41ca81970f0e 0x3c3e787c305ee)))) (q (q (q (w 0xbc409282b6872b 0x5ec13681f1122e 0x14342b788cb02f2 0xb8412a87d50eae) (w 0x8e45548736824b 0x291c15c82ef0462 0x146c28b81590b4a 0x288409287cb0aca)) (q (w 0x2d0416b87bb0c42 0xa540ce819f0f0e 0x1f8c170828d0546 0xbe41798101072a) (w 0x1f3c0f187a104aa 0xbdc17a845d001e 0xa5413c400f8f86 0x2cf431e8978824b))) (q (q (w 0x5c419289a303e2 0x1f543ab85290a4e 0x241c59e41e38c3a 0x78c2d685ab03e2) (w 0x15341ab835b0b8e 0x1d5c286861d137e 0x65c2bb841f0faa 0x146c1248ae683c7)) (q (w 0x2dbc034807b0e6e 0x65c0f187cb0ac6 0x1e1c17c82f30aee 0x7fc2d341e39682) (w 0xbcc5bb851b05af 0x19e21c7c38f05f2 0x1f2c5b885e90dee 0x1c8c2e0864d071e))))))) (q (q (q (q (q (q (w 0x62c35c86c10df2 0x9242dc821d07de 0x1cdc29c853d15da 0x1f3c2ae8b6f00f6) (w 0x1eec5a0878703c6 0xe4417a847708f2 0x3c31182f90016 0xa540ba8b8e8017)) (q (w 0x2c59387be801f 0xa8a005c2f305ee 0x14e40c285b911e2 0x8c38f41e38a7a) (w 0xe3e402801f0032 0x11cc237835b13e1 0x64c11f81d28723 0xefc2478398872b))) (q (q (w 0x1b16023817c8c9f 0x14e429e821d0315 0x1b7628687cc8dab 0x1a2a1f6c40507d9) (w 0x260a070c0e101e6 0x1ef413140f38192 0x1bde30e8b1a880b 0x21c0b78243039d)) (q (w 0x15c62b886dc8df3 0xd1236ec4bf1105 0x3c3b5473787a2 0x1ef62af85570e96) (w 0x1c1a430c6730ef9 0x1f428a4883821e 0x23c619c853c8a2b 0x151a483c2d105d1)))) (q (q (q (w 0x52c478496581b2 0x16043a548f1829e 0x15542bf875b0a2a 0x188407b88a09307) (w 0x226608a88989143 0x43407a894f13a1 0x1dcc0a388990e0e 0x253e14a862104aa)) (q (w 0x1d6a4e8c4791599 0x52458e49d58a2a 0x28343c049f1829e 0xcdc450894f147e) (w 0x14f43af83bb0ec6 0x27c4517851b11e2 0x15dc3b5875b0ede 0x5240a585810b1a))) (q (q (w 0x9543a981d7029e 0xa3a3a9c2950aaa 0x19ac3be48f18226 0x1bfc54183fa929f) (w 0x169c2ba87170ede 0x1d6c0eb814f09fa 0x52c0d880790a2a 0x275a0ebc5550292)) (q (w 0xeec0eb47178952 0x1428d851909a6 0x253c3c089830ed6 0x53c0a487530e96) (w 0x1df2002c55510c2 0x143b381d78cea 0x7c4287893c800b 0x51c139816d02ea))))) (q (q (q (q (w 0x186c3be42738ee6 0x8144a381d48ea7 0xb640f8875304ee 0x1dcc0a380cf04e6) (w 0x21544e380d9000a 0xa5412a828f032e 0x8143a989b084e7 0xe40ea82d903e2)) (q (w 0x654139870702e6 0x51c14789c710aa 0xa5400282550ee6 0x1df2139c0d9126e) (w 0x9de3b9814711ce 0xb7414881091105 0x9ec0b98277031e 0xa5412a875304f2))) (q (q (w 0x10441c6427384e6 0x1d4e0ce89ac84ef 0x14f4034833300cd 0xccc373872e9107) (w 0x47a373c75b0606 0x46408080a71106 0x1c1c0cd814f0296 0x157c06c80f701ea)) (q (w 0x9cc3a588610ef2 0x8e403486e6814f 0x6c428a84350a7a 0x29c3af84151402) (w 0x53c0a4814b0abe 0x364139874b000a 0x1462053c8610ef2 0x1d4c2f4876b0b4a)))) (q (q (q (w 0x1d6c39785c70822 0x280428a82310472 0x1d4a373c14f0292 0x1b9c2b2876b0b8e) (w 0x1de405386e78ede 0x9cc3a5800510c2 0x1c1e1a889be814f 0x15a42b2875b0ed6)) (q (w 0x15441a889d49107 0x1d8c0ce8883000a 0x21843bc82730e96 0x1bc438e493d8b8e) (w 0x14ec1ec85c10686 0x52c32685150a7a 0x157c0ee814f0012 0x9cc3a588610ef2))) (q (q (w 0x19e42d483308013 0x11e423e80450792 0x10442f4838b070e 0x1d6c19985b90e5e) (w 0x14ec118823900d2 0x28040d885150a7a 0x157c0a781490296 0x218400280090ef2)) (q (w 0x1dbc3b182730e96 0x1df2004c0a7127a 0x29f43b580a78b52 0x1cbc20885e90b4a) (w 0x14ec11882390b72 0x53c0a4814b1402 0x1ef428a875b03bb 0x24139874b000a)))))) (q (q (q (q (q (w 0x1de437388610ef2 0x9cc3a5800510c2 0x109c48680228013 0x14a429389a30636) (w 0x44c23a43318b52 0x1df23dec4cb0dcf 0x67c2a585c50662 0x14343b9888306a2)) (q (w 0x157c3b785650ed6 0x10c2441c5690eb6 0x18dc20a893d971a 0xc0c18f81f10ebe) (w 0x16a4294852702f2 0x220c3b1877d11ce 0x2412a8773028e 0x1dac28680050c3e))) (q (q (w 0x1d6c2af876f0aca 0x1de4139874b0ad2 0x220422d475f90c2 0x195c38b84fa8ef3) (w 0x19e4269861b11ce 0x243b981470ece 0x17a42e187810b72 0x6c403c872f0822)) (q (w 0x280411881490296 0x14543ad81dd0ede 0x14139874b0ebe 0x28ba004c1d710c2) (w 0x1c82053c5a5014e 0xe5c2df83fb0dfe 0x13f427d83b30cae 0x29c004414789a6)))) (q (q (q (w 0x143455740098ebe 0x29e3af80a683af 0x11f40cf83310cf1 0x295455785c5137e) (w 0x1dba0eec3510a1a 0x17a42dc81dd0a76 0x53c3b9814b0822 0x218412a861f0462)) (q (w 0xe320eec75f000a 0x1d9c181840f08fa 0x7743b588c10a36 0x1cbc0048763014e) (w 0x1a428a80790eb6 0x5240a58a010362 0x9cc3a58005029e 0x5e44a940058ebe))) (q (q (w 0x107c23c8b448013 0x52e2868aac814f 0x2a920a7c3c90659 0xf941ae41938326) (w 0x39413241dd8a9a 0x534002874f0292 0x187418f844e800b 0x5360ee87cc8293)) (q (w 0x233a139c2990c51 0x18b42fb43318572 0xf442f688d88a2b 0x11c1964717872e) (w 0x142e17c850a8e5f 0x25523a5c613157d 0x107c5a7474f852e 0x1d7e23e8b648eb7))))) (q (q (q (q (w 0x1f0237bc4790ded 0x155c4e947638902 0x1dae2ab89ca8ecf 0x2c7a3b7c5571539) (w 0x15dc1ca47738c3a 0x1df623c8b72872b 0x64a2cac5950c9d 0x18cc16641938aee)) (q (w 0x193e2ab8a7c859b 0x289a3c0c62114c9 0x156c43547c18c32 0x22061cd8a6890c3) (w 0x3f607e801501fd 0x298a07fc4230f01 0x3244cf47818766 0x12ac25883989107))) (q (q (w 0x23f628488fc919f 0x253e00280e31451 0x2c124aac0231535 0x155c47e49839376) (w 0x26b60b28264933f 0x27560c4806d0361 0x18324ebc005160d 0x40c22e49f18a1e)) (q (w 0x288619c8a01883a 0x1411d86cf0da5 0x11c291832e8d9f 0x18cc30646d3878e) (w 0x28a6081845a944f 0x238a517c5650f3d 0x215c22c8103067e 0x1c3426e48e3800a)))) (q (q (q (w 0x3dc56544dd8db2 0x113c1bb844a8e1b 0x109423a4a638e1a 0x29a60fa816a94cb) (w 0x145a32fc65f0c19 0xb5e2f8851b05ae 0x49254dc477170d 0x1f4407f412584aa)) (q (w 0xd444ce47d181ea 0x18b426b8656933b 0x2a9637a8344953b 0x113a554c56306dd) (w 0x13ea557c5fb0c0e 0x24d255fc4fd0766 0x144d34935800a 0x239600288e4934f))) (q (q (w 0x19ea3ecc0050fb1 0x14008467b800a 0x19fe002867e8023 0x1a2a4f9c00513e5) (w 0x14340468b800a 0x1a1e00286868d03 0x1b32365c0050d95 0x1436346cd800a)) (q (w 0x1a1600286848d8f 0x1f82361c0050d85 0x1453f47e1800a 0x28160028a0494ff) (w 0x225250bc005142d 0x145394895800a 0x25be002896e94e7 0x2a7a549c0051525)))))))) (q (q (q (q (q (q (q (w 0x1458b4a9f800a 0x101600284049597 0x9ca002c00501c1 0x15bc0a540e18b0a) (w 0x2b362bf88ca8297 0x1b2a573c58f04e5 0x1a0438e4aed8d0e 0x23641ec833b0b7e)) (q (w 0xfe43a34b0590a6 0x174c2f44b078fee 0x82c10185e8962f 0x1fc33d868e9637) (w 0x1b1c35d818a8d1f 0x163c23f8272963b 0x6400f872c8b1f 0xe6258fc8230046))) (q (q (w 0x4342374b278d16 0xec0e64b33884e 0x54c4a04b3983a6 0xe441af84729283) (w 0x136419a8458967b 0x7940f582c89683 0x2d960b18260969f 0x153a5b7c2951261)) (q (w 0x1bea0ccc19906b6 0x16fa5b8c4d1099a 0x63c4854b738432 0x242e14c8291051a) (w 0x2c9a5bbc2db0ccd 0xe41c24b83860a 0x22821c2c3210892 0x1cbc2944b87852a)))) (q (q (q (w 0x16842ce83a10a4e 0x18742b78b5e8743 0x152a397c5a10b3a 0x16842cf854d00ca) (w 0x183406786e296bf 0x16842d189b104f2 0x1bec37883449723 0x2d6e1ad8b5a9727)) (q (w 0x167418f861d0a4d 0x12cc27f4b958b42 0x2e660c2828a972f 0xa322c1c6110b05) (w 0x18324eec28b13ba 0x2e6e2d085a3083e 0x1e625cec5a10a95 0x6140cb8b9f9276))) (q (q (w 0x2e862d0859f0a9a 0x2a925d1c1c1173d 0x1b343534aa58d16 0xa4c19989628d4f) (w 0x14a4362852692c7 0x16842ce81e90d8b 0x131e263864a974b 0x167c58686771045)) (q (w 0x18844024ba78b42 0x168c20984150c1a 0x19d44234ba98b42 0x1fcc2b48ba09757) (w 0x167c5ce4ba186a2 0x1fcc2b4893a973b 0xb540a3493b86a2 0x134c46c85ed10b2))))) (q (q (q (q (w 0xe9c40a835d06c6 0x8c44258ba10666 0x208c05487990a66 0x92c5d388431756) (w 0x51e0f68b5f03d2 0x259e2cf85a312cd 0x2e863d982551751 0x2eb602280cb05f9)) (q (w 0x2e820a3c1471739 0x20bc2b281af02be 0x116420a88050e5e 0xe9c229896706ba) (w 0x2d7c1998ba71086 0x167c2d0854d030a 0x1cbc49d88148e5f 0x2e740a3854d030a))) (q (q (w 0x16842cf8ba71086 0x51e2f287990462 0x7b441788870a51 0x1cbe2d0859d03de) (w 0x221e2d0859f13cd 0x221a49dc41f1535 0x51e0a388878aee 0x1b8a4f3c23111c1)) (q (w 0x9541454a9b82e6 0x279c3d98b8b052a 0x20bc30f872e96bf 0x1ecc30d88468e5f) (w 0x10f41c487f29717 0x262c4d2843b137a 0x2ea430681c50202 0x494498828f1722)))) (q (q (q (w 0x16842d1829504aa 0x2e2c40a81471072 0x279c3d98b5f0572 0x226454d81d0887b) (w 0xa3c086829504aa 0x279c3d9829504aa 0x9544784899887a 0x1ecc21e88990392)) (q (w 0x2e543f941c993ce 0x10f62ab855d105e 0x226616881130521 0x211a4c5c85910a5) (w 0x1a0455c4a9b8ce6 0x2e2e089847296bf 0x208a5c8c61d0a51 0x10744724b9d9756))) (q (q (w 0x1f542c988d90ece 0x28408780669743 0x16f43634ba78106 0x2fc47286811396) (w 0xccc5d383410dc6 0x146c0ae81611742 0x2e54190882f0a12 0x7a412587d50b26)) (q (w 0x157c26986a103da 0x7240a388390f32 0xc0c5ce8a9b1086 0x2e8459888049743) (w 0x3cc4744ba1973a 0x1b8c14d86190846 0x2d405c8089090e 0x19e41c38ba70706)))))) (q (q (q (q (q (w 0x7b40f4824b0822 0xeac1d3864d09e6 0x2e7454d81c909ea 0x2b8205ac8151742) (w 0x28442c80b985a2 0xd8403188d90036 0x13cc26980b50666 0xeac1d381ef102a)) (q (w 0x19340f681e90496 0x2e7427a81470392 0xa4412a829c816b 0xb4408980f38526) (w 0x72411880b505da 0xcc50240b59536 0x47408f81890182 0x157c03e81b3036a))) (q (q (w 0x1f5411884530dc7 0x7243cc80b50fe6 0x51c41c8a9b1086 0x6d40198aca91d3) (w 0x16ec03e8abf023e 0x214c2f6841b0cae 0x1fcc474881509a6 0x210c2af8b9d016a)) (q (w 0x8c43ea85931536 0x7243cc81471072 0x7260808292816b 0xce44d448e985a2) (w 0x212c33588469353 0x1b1a05ac0b515c3 0x179405a4ba18d5e 0x198e1688662816b)))) (q (q (q (w 0x6fe02c81bf0341 0x2e9e0d080651641 0x18845d4c2550c19 0x107c17782c10f66) (w 0x2eae11885a10b46 0x7060e081b70a51 0x2d40c289671351 0x259e0a388390aba)) (q (w 0x2d42d0859d0381 0x2eac4b388148383 0x24c43d949678fe6 0xae416081590506) (w 0xb9c0d7805d027e 0x1e6412581a10286 0x40426586551046 0x26f422c88d90382))) (q (q (w 0x14fc41785f10c3a 0x7a419c89570a7a 0x2d40c2823103da 0x1fcc2ae89671096) (w 0x11b2173c1471072 0xe9c0ca835f09ca 0x2d423b8ba7083e 0xb9c40a81ed028e)) (q (w 0x26a630e81c085cf 0x12a432a861905d5 0xfe427f84fd0cf2 0x20bc4e582490e86) (w 0x8c42ce85a31352 0x208c31180b5030a 0x20e43f9855d05ce 0x2e7c4b3884b028e))))) (q (q (q (q (w 0x20e411887f30aba 0xb9e05a8185028e 0xe2a175c479174d 0x92c20881bf0bca) (w 0xb9c0d0806503d2 0x6fe0a380b503da 0x120427980b905d9 0xe9c0f7864d037e)) (q (w 0x18400d82310756 0xb9c17581a100ba 0x2b840a381ed016a 0x1ecc3108b6e80c3) (w 0x8c417782b90582 0x18605a8061036e 0x9d205cc06506bd 0xae416887b315e2))) (q (q (w 0x8c417782ed13ce 0x6de05a81b7037a 0x2d40c282311745 0x51c41c87f30aba) (w 0x7a630b8846837f 0x6fe03081bf0742 0x187c3cc88df0a51 0x8c42d0859d0e5e)) (q (w 0x7be28880b5030a 0x211c30b81c11749 0x6fe0df857f03de 0x157c3cc81e90381) (w 0x6fe0a38839037e 0x233c2e0865509f5 0x87c15086cd0e46 0x6bc0ae82ef05da)))) (q (q (q (w 0x1f542c981b70f32 0xf6403088050462 0x2e742ab87671396 0x51c41c81bf105e) (w 0x210a030c0b5030a 0x2e9a030c0611536 0x1a1c35f40b588f6 0x57c13041478daa)) (q (w 0x6fe07689fa836f 0x7060b0830d0a35 0x10d202fc05f06bd 0x2bcc28b41e98612) (w 0x18745cd41ef8a36 0x13542dd86568497 0x1a2c376831685cf 0xeae1288a04874f))) (q (q (w 0x13ce0ae82350369 0x1b521fec70107f9 0x1b36284876f08ae 0x1a1c472896f0365) (w 0x30454387d50b26 0x47408f84f30ede 0x1c062848a9b1086 0x282244cc89905d1)) (q (w 0xc4428d48df8206 0xd043b3416182c2 0x13641cc48e58312 0x1c0403c8a9692cf) (w 0x134c14d86a109fa 0x142454187d50b26 0x15d441c857f105e 0x16742cf80610bd2))))))) (q (q (q (q (q (q (w 0x31434047018fe6 0x3b44a886fb0232 0x1f542c98a7b141e 0xbac160889892a3) (w 0x27541dd8951100a 0xa740af899f0c9e 0x1c0440a88c10f66 0x20bc41c85091506)) (q (w 0x167c2f4857f0aea 0x1e64030859d03da 0x208c3f9866b1096 0x2a6c42188470cea) (w 0xc41e08a9283db 0x2c40d9811f009e 0x135411c8079015e 0x13fc27e8743091e))) (q (q (w 0x164c0f683ef0822 0x19ac42587990faa 0x1fcc42386751046 0x2ab445288148063) (w 0x157c2f4883907de 0x167c3f980310aaa 0x1e6403085a10b3a 0x19d4411866b1096)) (q (w 0xc654d8843108e 0x12a420989eb1009 0xa6c42988f906e2 0xc2027c4d30672) (w 0x13fa057c799165e 0x2c61fa83750772 0x164c55b896f0dc5 0x7b654d88430faa)))) (q (q (q (w 0xdc44b7833d0351 0x113c15c830305de 0x7b427d84a90c96 0x2bc402841f140e) (w 0x164430b804f102a 0x16742c985a30a66 0x3641b1866b1096 0x2c408e811f0182)) (q (w 0xc43cc807d0ad2 0x19d44118a9b1086 0x14448f404f908e 0x230452887b30d02) (w 0x13542698ab9147e 0x1f43ea8593099e 0x210c41780c10ad2 0x25bc0d240af9536))) (q (q (w 0x24d431686db142e 0x2bc35084fd07e2 0x20e42b5882f09e6 0x212c3ea8593009e) (w 0x2c408f811d0cd6 0xc43cc807d0ad2 0x19d44118a9b1086 0xd45af404f908e)) (q (w 0x28c1ba84fd00a6 0x2c402785e907de 0x15a408e811f0182 0x212c411803100fa) (w 0x164c2cf866b0cea 0x210c03087d50b3a 0xc63cc88471536 0x1ecc549876f0e5d))))) (q (q (q (q (w 0x1f542c980ed01d6 0x2a62027ca9b1086 0x12c402740af8c32 0x47c06c80af100a) (w 0x20e42548847023a 0x13e2cf85a1155a 0xc5452e84351009 0x31c08086d50a12)) (q (w 0x1bc434081190686 0x2ae454986bb0dd2 0x123c3f987d50b26 0x134c40a84d50996) (w 0x2e54546882e8353 0x12c41dc83bf100a 0x13c039806b0352 0x134c40a8aad1072))) (q (q (w 0x13f43a1848f09aa 0x17a41f7841109fe 0x16742cf87f30b1a 0x6a60d180610b42) (w 0x1a0418680330a35 0x47408f876f0182 0x142454d88430faa 0xc2406f84348067)) (q (w 0x7b63ea859313e6 0x1aec0808ac50da9 0xbac06d811885d7 0x1a040f68805083e) (w 0x2ae4019807700de 0x132c28487d50b26 0x13fa0f6c4d3102a 0xbae1fa830707ba)))) (q (q (q (w 0x93430c8b9b1029 0x12442fb880510a6 0xc1e27d8493141e 0xcc03783670da9) (w 0xc1c36d86fb0d7e 0x2a0c17581ed09fa 0x211c3ea85930a12 0x2054126824a8067)) (q (w 0x13f416084d304c2 0x14a41f787b302b2 0x185c2f4872f0742 0x16742cf882f0b02) (w 0x20e20f6c0610b42 0xd8c0f68033110e 0x19ac42581a30352 0xce42386751046))) (q (q (w 0x27cc00288f30869 0x20143d984b1119e 0x20e42ab843d0e5e 0x2ab43a1807300d6) (w 0x164c3f98411009e 0x2a6c42187d50b42 0x167c03085550bd2 0x158c0f6404f8b3a)) (q (w 0x134c40a804f06c6 0x13fc27e848f09aa 0xcc2aa85e907de 0x19ac33a884b1046) (w 0x210c030859d0b3e 0xc601888471536 0x1412019c2d30931 0x2aac502404f88fa)))))) (q (q (q (w 0x47c03a868680c3 0x6a620e868080d7 0x7b608181050d15 0x1b2a125c23700fd) (w 0xe62183c2d505a6 0x17ac29d437587b2 0x86c10f853a8743 0xf601e832c8783)) (q (w 0xf7645e85f51221 0x46a21ec6170a51 0xc1a282c06d020a 0x1b2a28dc2ef0586) (w 0x1a1c10d82a103f6 0xbb417781b3036a 0x1172150c117020a 0x16460f6868b0682))) (q (q (w 0x166c0f086c90bed 0x1d9c1ec85c08b27 0x167e24985f68b3b 0x165c35b81a71395) (w 0x238c19f8a808b43 0x442c983990b47 0x12bc08c810303da 0xbcc12f850911ca)) (w 0x10d418884330772 0x6c9882a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,9335097462319832539309),(5,14563614787),(6,981902380337037398),(7,125906229469332),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,657604719426961424),(24,235),(25,8523726907),(30,954875284611965065),(31,125355601207437),(39,8302025743298780012704),(47,1035941177416278159),(48,27808467073959402814881796),(53,14942159959821473955846),(81,468418346611163177),(83,1031442526463664276),(87,9335043411426850447508),(88,468427692728459272),(90,75264118741675602070536359),(92,1035941177416278183),(112,1121530463003541673),(121,1116997172468170902),(126,14228553877),(127,8412688192242479177875),(146,1098981675319500948),(163,2109625644049131934415444317880324),(164,8449599694789079015572),(165,1071983720276877513),(166,574474002033391393987513073798),(167,1067469673342738564),(176,3837377684775725506565),(179,10773132750418941878276),(180,10773348923201055662084),(181,10773348927599370608644),(190,810742502202318980),(191,604183654732200676539210301572),(192,1026919682362613892),(193,1026919682631049348),(197,1324083581899038726),(198,1324114368627269638),(201,127006881996969),(204,8560329705974398263431),(208,1035923583082487942),(210,8523218991),(212,14647106653327127003140),(219,454896551270432809),(223,46733808074805),(224,3837377684774920200197),(228,104465551376407),(235,1148544913942175945),(238,574474002033391393989526339718),(241,631416522428970897253002395718),(244,454910297112125460),(246,1842020080779714564),(247,722988418740655753939327975428),(260,138555311210687),(279,1013431976379195542),(283,4026900497),(293,653654103621245821291096752132),(297,1819486138784964626),(308,1121523314164293729),(313,1121530463204868265),(314,846777897163456660),(315,8560262138234817093768),(319,4899282966),(323,53332153114677),(333,69825498677335),(336,17614380530170430972451434583310876676),(337,140199679279254),(341,5839167556),(345,1099002567986733211),(346,4026867729),(357,16912982196),(358,1148555906038276244),(359,90713736257556),(363,13429698115552707969092),(365,1148546560659128482),(371,572024229798355023),(373,3837377684776531107913),(376,80273342496835),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(387,1819524075560099884),(393,11953868503918762827780),(394,11953940561512800755716),(395,11953940565911115702276),(406,954875284611965060),(407,1026932878649892996),(408,103913848479780),(417,12027664488512367419398),(418,12027736546106405347334),(419,54168272145859904448755603852866207750),(420,12027736550504854511622),(430,963883583378350214),(431,1035941177416278150),(432,1035945575865442438),(442,123314529255307582965866562),(450,66498890031625530464845957),(455,981901280825409620),(456,69823657410009289765077124),(458,1040432680737775752),(459,69827176439887),(460,15053020595190753755202),(462,923326993851793540),(464,554003234286264358),(465,932334193106534532),(467,247613398103503846055725809668),(468,986377388634980484),(469,25994340330651076257693700),(470,119860593524899),(475,53332018831433),(480,468430992672546863),(483,9002984002601856114836),(490,468430992672694351),(494,6510256181),(502,8781650092015966797969),(510,262472305868950137102397882384),(514,2150098844208105591415719610859524),(523,53332421550148),(533,981902380739747986),(542,9335115478367811158180),(548,990910679573102740),(552,50583374045204),(560,138551887306793),(564,69521167678161807784345734),(586,52232909922324),(587,468418346611146793),(588,69826370846779),(611,5132068673496698176017452230082748),(622,311992929976338370547801489474),(623,311992929939422362203222278210),(633,468429889603969032),(642,47831507435527),(645,224307217989731),(647,15436906723),(650,572011034853392434),(653,1819524075560099888),(661,1062977070777794724),(664,1071984270166614182),(675,4899282964),(696,127008962560169),(705,1121522215726686392),(711,1121530462063894697),(712,123616465476733269268643844),(713,14757877198009343049746),(714,15053034108739421585474),(718,906210194384828244073138995238),(719,441403896880578610),(720,3948071662766717739017),(721,9683608126280175465510075628634245606595627106308),(723,200118431744044),(729,76473561146694288360972484),(731,3556835333),(735,1648378493358686254),(736,1648386740299874350),(745,1144045712428351662),(787,16711843924),(791,623995532539951399431013286036),(792,1837537925454839866),(799,1144045712428294318),(807,544994935452770340),(815,9408938487307757568178),(816,138555311251631),(817,101166210342935),(829,1751936540138848260),(830,5704687624),(831,1769950938648330244),(832,1787965337157812228),(833,9187541525778134745284),(834,1751958533056086060),(835,1823994134176776196),(836,3318039),(837,1842008532686258180),(838,7748447747163028619411),(839,178283314408939000453610389508),(841,3318025),(843,1148548762098712766),(845,3318029),(846,74961370777932934717407352),(847,3318031),(848,8523595835),(849,127558852821167),(850,139104663568468),(851,33551602663459632861003820),(853,3837377671030823256069),(855,3252517),(856,3285285),(858,3350821),(859,58830852235300),(861,3252519),(862,3285287),(864,3350823),(865,1769972931565568044),(866,604186074354943536044875022504),(867,1783483730447679532),(868,3671415751186331202931917605642260),(869,1819512527466643500),(870,5963328036398969960842355181682711),(871,1176501089039917271056484411686916),(873,4949484888639168088682494141178004),(874,88859885128367218314510342),(875,14352044320389790793794),(876,14499618272979467206722),(877,14942340130748496445506),(878,73752777004220180550230217),(879,1148545463832297638),(880,3350847),(883,122060220809414),(884,3252549),(885,3318085),(888,3252551),(889,3318087),(891,1031445275377049801),(892,8560068465856640852101),(893,14610298737421724516418),(894,17114628196),(895,3318097),(897,16443154516),(899,1040457422434017446),(900,80273342496875),(901,999917329072046230),(902,7859209291242790887558),(903,756685010740740136),(904,1026900988382969956),(906,900800198816596040),(907,572010484829134927),(911,954843394345042004),(914,138548264091780),(915,1143994578694602878),(916,963850593599782998),(917,1035908187637710950),(918,1008886589873487968),(920,8634116662475946819734),(921,92368641007625),(923,12027736547755672788998),(924,136901815607429),(933,1121517267924459668),(935,136901949825159),(937,1071984270167023791),(938,810728206269186100),(940,54429382639636),(941,1121518367436087446),(943,123709488177287),(945,1031448024021803144),(947,544992186539229222),(949,544996034964398118),(951,544992186538844167),(953,8449622216635707965641),(955,3984965149811403989012),(956,572017632124526614),(958,1031442526463713481),(960,468429892288651341),(964,3837377668281373466665),(977,1026930674324283433),(990,118211594469471),(992,9335169512216416821368),(994,1117012568181407864),(996,8449622214435878797445),(998,1044962122311188649),(1000,65289853472986468395065491),(1003,77077654905419305472770198),(1004,17282012711237326575327518455906025508),(1006,1116972980930379896),(1008,119989355976491107170304004),(1010,9371972920119111884869),(1065,463922444504809545),(1066,104465954152598),(1067,51682885672982),(1068,69825297276990),(1069,455593370328782586904215863359),(1070,51682885394454),(1071,7969952822025367494789),(1072,463926291520102436),(1073,679989),(1074,14631198875),(1075,130304208306228),(1076,130306355789908),(1077,468430992873914404),(1078,495453140528439366),(1079,51682885673030),(1080,12950091770787864870978),(1081,64987179143083960426365063),(1082,140200081932438),(1083,140200082030742),(1084,9335151507164830122180),(1085,76473561146694288361038025),(1086,8523368657784919367830),(1087,1013428677844287638),(1088,138553499295951),(1089,972895730300788883),(1090,140200082055318),(1092,999917878962102407),(1093,8412724170455587283040),(1094,8560320698775009263749),(1095,96113661366432238636785710),(1096,16712114228),(1097,139104663273524),(1098,262470492037476332793191841836),(1099,1148549309102653602),(1101,9002970478057333629075),(1102,972895731106103391),(1103,7933005284632488460420),(1104,7859141737249454235781),(1105,972895731106521223),(1107,1071984270166769833),(1108,855785096015585430),(1109,47834460618772),(1110,69825498669118),(1111,63777626147688221615734916),(1112,9335052421375286984858),(1113,46733808001044),(1114,136901815607460),(1115,572010484829044787),(1116,12349366422),(1117,1040445326731427912),(1118,5704687666),(1119,1071986469257216049),(1120,1026920227353051177),(1121,9003029042996780351666),(1122,104465953898547),(1123,70125667436419618410561556),(1124,1071984268623085677),(1125,8560320698775009566884),(1126,9003029041896664555698),(1127,123314344747336099095494722),(1128,8560262144832491298952),(1129,1121530463204868277),(1130,53332622778385),(1131,45633759518740),(1132,572010484829143110),(1133,274854729019115366590001463342),(1134,2576140874392781259207890914787391),(1135,5839167507),(1136,434224),(1137,144296839291692997547935750815164783443972),(1138,4464575992130506661895),(1139,9335106447525834768546),(1140,97867675459607),(1141,8191336257911761584270),(1142,53332018872340),(1143,1144024264971034665),(1144,118209849475238),(1145,2150183033198643116711202311913476),(1146,136901345706132),(1147,579421832775745762476176982148),(1149,4899381289),(1150,3837386693623106936873),(1151,81919790981188),(1152,3984965149814021595204),(1153,73753108901480723838582932),(1154,1126034062429536443),(1155,1564732),(1156,604186074354943536038968729682),(1157,75264266203015660738723990),(1158,9335151503865624019122),(1159,50583239802933),(1160,53332018872373),(1161,9371909852130196578344),(1162,9003056068993060806852),(1163,1148555905367113890),(1164,434184),(1165,120411020517526),(1166,1237000),(1168,14026547292),(1169,454914145604149268),(1170,454903699237011497),(1171,1144051206965936180),(1172,3837377677628094857224),(1173,53332153114644),(1174,2751643665),(1175,9003029041897000100018),(1176,1098981675520925860),(1177,8412616116498780954676),(1178,38387896255756103330676780),(1179,1237012),(1180,9371972920119112179817),(1181,1139534415213011140),(1182,626473226745202394264494555204),(1183,17047691390),(1184,8634116660276118233255),(1185,468414498119122985),(1186,2039934),(1187,1122324),(1188,9335151507164830122148),(1189,382843355278901268),(1190,8412616116501197168692),(1191,222655533981702),(1193,9335097462319832473764),(1194,8634058124478226407589),(1195,463926292795432998),(1196,6510256196),(1197,4899110917),(1198,6510329941),(1199,138550545391624),(1200,50583374045237),(1201,7342659923133277651031),(1202,9999818793),(1203,1010197459362780703868869771330),(1204,6174711890),(1205,1148555359906652350),(1206,140203706245310),(1207,1819512527466668073),(1208,1126004373065261210),(1209,1237141),(1210,696342),(1211,47834460635158),(1212,1126034062429560979),(1213,1122326),(1214,507963),(1215,1121523864859910328),(1216,572010485097619526),(1217,1035937876733272169),(1218,999917878962200726),(1219,83018967040070),(1220,76171329507118304313360532),(1221,4685936917166730846270),(1222,9003056068993060806820),(1223,139654687866976),(1224,9002984003701568995476),(1225,1135032463845695593),(1226,1121523864994226360),(1227,1121530462131003576),(1228,1044962122512515238),(1229,8302007728900404797638),(1230,8523409192380991725769),(1232,118761685827731),(1233,108312969494662),(1234,109413756452999),(1235,314470321470415540720478142508),(1237,8560302678878136598664),(1238,454892702778163205),(1239,9187577554024458166456),(1240,9002857885867424759941),(1241,1040455769877504071),(1242,101167015452695),(1243,1121523865933775032),(1244,1121523316177961144),(1245,1035937873579024425),(1246,463918595878494230),(1247,127008962560166),(1248,1040432680938946695),(1249,138551150108844),(1250,8449437547608159715461),(1251,101167217893526),(1252,626473528607488225424522363030),(1253,495453140528439334),(1254,9335151505515361108132),(1255,9003029036947452944562),(1256,968391031363379333),(1257,468430992873930790),(1258,468430988847120391),(1259,247610980104290664207699984388),(1260,3837386685926861209608),(1261,14228299911),(1262,8486358059002610696360),(1263,9003056068993060806857),(1264,1071984270167023814),(1265,9261364533069014925476),(1266,1135032463845400645),(1268,140203236540585),(1269,9003002017000365129797),(1270,9002979499001624690836),(1271,1548336),(1272,9224471041622993944754),(1273,262468981064678267941168398340),(1274,696328),(1275,743151119899574340),(1276,468427692459982865),(1277,382843355748802580),(1278,4685972948162437439538),(1279,65541),(1280,5839044627),(1281,7933045805483725848723),(1282,3173137230899041058820),(1283,1040443),(1285,1144034165945630846),(1286,8523620443),(1287,69825498669141),(1288,4501460462632102674469),(1289,14831853662),(1290,1098981675319328805),(1291,2576128491365168170659189658861612),(1292,17114792056),(1293,108313439215748),(1294,68916630846242718391238756),(1295,9298118379386046660742),(1296,56630687899667),(1297,1139528917520589001),(1298,1117015317564457080),(1299,9408979022453182972082),(1300,51682885648403),(1301,1117009263874285661),(1302,1022439175633813654),(1303,9371702663459204046949),(1304,9371914346387263750270),(1305,50583642480708),(1306,1040449725718405270),(1307,1117010915222388856),(1308,69827176046639),(1309,14227832899),(1310,69825296998447),(1311,4021795574921199894572),(1312,1040453574143418569),(1313,1220616),(1314,131400163344478),(1315,1098981675319459988),(1316,1148545463832068262),(1317,5704589329),(1318,4021795576570601553969),(1319,743151115872550920),(1321,262470492148165809933201719312),(1322,8523368657784785150088),(1323,1117012568382709880),(1324,604183655912936430039030988932),(1325,8523364146487770620040),(1326,999917329072070806),(1327,468430992672219143),(1328,139102449025108),(1329,4949452701291341583086985149694086),(1330,999919528229519510),(1331,105011884277854),(1332,10773348927599706152964),(1333,1783486482179801134),(1334,139101643718728),(1335,16979574891),(1336,1548350),(1337,32038858743756181790359570),(1338,138552894742660),(1339,6510313551),(1340,468430992873758767),(1341,5704589317),(1342,486445941273698340),(1343,262473817100029646078455365636),(1345,468430992672825423),(1346,980480551227314684194674253890),(1348,11953868506667541897220),(1349,138553432137854),(1350,486445941273698372),(1351,3837107435808439205893),(1352,7969961822620572418068),(1353,262470492037476332790708486148),(1354,118210252128422),(1358,69826371084375),(1359,4021732513529488326700),(1360,8523702366),(1361,8781713156154645151889),(1362,252563344724350999821138575364),(1363,887266306096152584),(1364,4464566973385440542788),(1365,50583239319571),(1367,1022438075987951764),(1368,9003002018100078477460),(1369,5704589319),(1370,40546200519853740955700543665076764820),(1371,122408425186410819356295234),(1372,119688342092277903713206338),(1373,53332622827593),(1374,14831853648),(1375,6510329933),(1376,140202162454706),(1377,1098981675520925859),(1378,999917328870326343),(1379,999917328869679127),(1380,70126220933327874010955926),(1381,2150168177918503742550628840783876),(1382,1031448573777617060),(1383,70125667467949770584162437),(1384,972895731106570441),(1385,5132053807939250390002940544860292),(1386,8560262142083443769477),(1387,140202162454709),(1388,73752444949314404689027219),(1389,16711860310),(1390,468427692862677060),(1391,4899127303),(1393,468430992873865263),(1394,3837386691975651647561),(1395,1121530462131003561),(1396,12027664488512367419431),(1397,44535120437268),(1398,262463237744553761983627837444),(1399,855785096216961193),(1402,55531511914501),(1403,122608969900183),(1404,1035950524204638342),(1405,9187451443338951557268),(1406,1040450275608436883),(1407,122604070322238),(1408,1121530463137759416),(1409,569517707998579934010404946054),(1410,172881887401904745725890694958196736540676),(1411,1135017066924613713),(1412,9003002020299101733012),(1413,9003056068993060610221),(1414,9187550532977523703905),(1415,9003074085041173471396),(1416,972895731307823254),(1417,752157769398411337),(1418,4464607518428148342854),(1419,628944875140655635248625090734),(1420,75264192600710592740270276),(1421,1071984268623061157),(1422,32038674249289998237229062),(1423,1008926177124515936),(1424,972895731307823239),(1425,46734747664437),(1426,5704802357),(1427,262470492037476332790507159556),(1428,9224471042172816867506),(1429,9003002018649834406021),(1430,9187469459386929922181),(1431,5704851497),(1432,69825498636373),(1433,122060287959187),(1434,8781695141208057831625),(1435,9408884439714182586569),(1436,8560118009301034123397),(1437,69825498636355),(1438,4503229787095005882048728666259588),(1439,4464440867097980248072),(1440,572004986935435337),(1441,70126147096801536703266948),(1442,8449581680390569533588),(1443,507957),(1444,14227628085),(1445,4899110929),(1446,972895731106570390),(1447,12685050031),(1448,8707908164912011411631),(1449,4161085457),(1450,999917878962176135),(1451,8191327264457945694343),(1452,999917878962151559),(1453,1040453574143393927),(1454,4949482416688578056024804088381572),(1456,8191322758109539254407),(1457,9002997515050206584980),(1458,454896551270432813),(1459,1040457422433755271),(1460,2751627281),(1461,109959283499049),(1462,8449581680389965119635),(1463,1098981675319500964),(1464,119687567288493311217205314),(1465,1648378493358686257),(1466,1062977070777794597),(1467,77078245444454833737531554),(1468,999919528296767638),(1469,9003074085041039106244),(1470,9003056068993060544676),(1471,1044961020786090148),(1472,1139538264443338948),(1473,17614096571487847391846150224063021060),(1474,1648386740299874343),(1475,959366238378991749),(1476,1040432680939102358),(1477,122060287959238),(1478,9335178535360133562461),(1479,1031425481885646996),(1480,8707908163813708046500),(1481,2150187984958800258232302042628102),(1483,6510256208),(1484,104465954127911),(1488,1319612968828518444),(1492,1126034062429536437),(1494,7342691439533838475398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a042c985a30df5 0x20f22d1c4150022 0x1b26364881f0cea 0xe241c3840d090d) (w 0x211418388508dc7 0xbbc16186750ce2 0x9dc39f470185da 0x47c03c8701090e)) (q (w 0x117408181050d0e 0x10b431186e30666 0x10d4179830308a6 0xc444a38575082a) (w 0x1b8a13bc415086a 0x1b8e2298333128e 0xaf417482a9025d 0x6ac04a86b70d96))) (q (q (w 0x1a1c33d811f0d2a 0x1b8c22e8103020a 0xbcc181842d0c46 0x10d418884330772) (w 0x8cc11a8239082a 0x9de36482770aea 0x105421a867513c9 0x10d418485110fd6)) (q (w 0x116213bc277082a 0x24ac13b42a98e6e 0x40c08285a284ef 0xee417984af0232) (w 0x142420a8433086a 0x105421a83110b47 0x13643cf469584be 0x7b424a83990cd6)))) (q (q (q (w 0x1e74371845d08b2 0xee41798303085a 0x1e5c20a8433086a 0x1b263ca878b0aea) (w 0x1b22380c6710f3d 0xc4418486950c46 0x9de13b8415086a 0x1bea2c9c5990b25)) (q (w 0x2afc27d83d10956 0x1a5620a84fd08b2 0x63213bc0e704ed 0x1b260d881b5042a) (w 0x464397c1ed119d 0x1d0e20a843309a2 0x7b4345806d0235 0x117400383448f33))) (q (q (w 0x1b640f687990dde 0x1540d847b38732 0x1f56082806d08ba 0x17dc0b581d904a5) (w 0x1ae435984930d92 0x142c03e83351596 0x7b44eb867f0d0e 0x116417a81050206)) (q (w 0x18ac32b41d98772 0x29ec4eb47f38c96 0x762402c2f50672 0x41408180110b26) (w 0x201453d845905ea 0x40c20a845904be 0xa8a0ecc3b9020a 0x10d2402c85104aa))))) (q (q (q (q (w 0x215c20a843303b2 0x1a844b782a083b3 0xa8608181050d0e 0x76613b80e703b1) (w 0x164c05183d30731 0xbcc0f6801113ae 0x29ec008c4570206 0x10d424a85050772)) (q (w 0x1054219825f04ee 0x13fa0ecc11903b2 0x233c21888158762 0x6c453481b29047) (w 0x76607381d8905f 0x20e6017836513ad 0x40c0828843823e 0x1e1c13b885708b2))) (q (q (w 0x105421984350772 0xd94479484783b2 0x117408d83d7005e 0x221e017811e9097) (w 0x1d0e20a84350e86 0x19b40f689670f3d 0x1e4408f879d005e 0x211c24a884b0e86)) (q (w 0xee43cb878704ee 0x76420a8433086a 0x215c24a884a83b3 0x105421984350772) (w 0x208e411839884ef 0x1ee20ecc0e703b1 0x16841cc484790ee 0xbb22d0c2f5154a)))) (q (q (q (w 0x22664b7851b8a36 0x19b43dc48a58d42 0x99a47cc7b70f56 0x25460af891f8582) (w 0x16841c988a511f2 0x10cc1dc84af023e 0xbd43cc81050d0e 0xc2442b810308b2)) (q (w 0x40c4218415086a 0x116417a8857020a 0x105421984350772 0x168633887aa8727) (w 0x1ee21c9ca7b0725 0x1ec43d582a10ce2 0x215c1c980ed01d6 0x76420a845905ea))) (q (q (w 0x13642d187b28543 0xbcc24a87b111f2 0x10d418484330772 0x212a1c9c951082a) (w 0xbcc28287b10022 0x40c2a389d68023 0x10d41dc82f30a0a 0x17da2d1c4150866)) (q (w 0x20e42cd859904a2 0x168c22e811b04ee 0x125428283930022 0x10cc21a83b905e6) (w 0x460ec82a1082a 0x42129c68704a5 0x1a52008ca7b01ce 0x24ac07586810f62)))))) (q (q (q (q (q (w 0x116417a8103020a 0x10544888857082a 0x1ec407387428543 0x440ec82a10f42) (w 0x4620a80111222 0x58e15f816304cd 0x196c32e849306e9 0x19b43ce42a1860e)) (q (w 0xa8634382a086eb 0x3b4188816303da 0xe4e08281030772 0x1e1c1ba879f1086) (w 0x10cc21a83b90f2e 0x105422c878501da 0x76442b81050206 0x168e00887910022))) (q (q (w 0x1c0234ac1ed0231 0xc4434a839909b2 0x10d41dc87970f0e 0x12543c884150866) (w 0x7643c280ed0b46 0xbc2db47018022 0x1e7c26c839903da 0x1e1c380827706ea)) (q (w 0x10cc21a83b90f2e 0x168c24a8791082a 0x764008878501da 0x440ec8785050e) (w 0x15d4206838283b3 0xc2c19a8b2684ef 0xa8634582a0866b 0x153a1bac0311391)))) (q (q (q (w 0x299c14645a3833e 0x12dc59347018c56 0x2a3a077c0ef095e 0x15d452447998056) (w 0x212e35c86c88f67 0x56e0ad82bf04cd 0x2732033c0a100cd 0x15fc29548a58c2e)) (q (w 0xee44eb49118b52 0x18c2495c433086a 0x1eda152c493054a 0xcec19a44938cd6) (w 0x54c1454305860a 0x135c4b3433582aa 0x19ac33a88288677 0x259e33a87aa8c63))) (q (q (w 0x1ee24cfc6010a4d 0x15ac29349a98cd6 0x16d62da817c9393 0x2722096c12d05d1) (w 0x219c30b89c98a1a 0x7c2433c7ad0f5e 0xc439841f18062 0x240e01889028e63)) (q (w 0x239a16dc03105b5 0xc43eb48e78062 0x6601880188faf 0x8a00fc031003d) (w 0xc455a40238062 0x23de01888f6939b 0x242a4aac03112a9 0xc45bb490b8062))))) (q (q (q (q (w 0xc6018894093cf 0xa424a0c0190ea9 0x8c3924a09821e 0x8c00f872a9493) (w 0x68c0084a518032 0x299e170828a8023 0x25024b4c41512d1 0x2df24a0c023003e)) (q (w 0x2dfa540c58102e2 0x1c3a543c58102e2 0x1b52547c0190046 0x13422e4a5f94be) (w 0x37c0f6811d0d16 0xa540ec4a97882a 0x6400f8a4883b3 0xaec15f86ca9493))) (q (q (w 0x2a6e07687b69533 0x2ab608781090e21 0x20f255ac0ed0f55 0x239a570c1850ece) (w 0x16a42954af18426 0x54413d4af38b02 0x3ac54b4b5f82aa 0x2bbe16d8aee952f)) (q (w 0x39c08c810110ed 0x13725bbc1d904aa 0x2a5c3a144dd891e 0x2dde5bb8492952f) (w 0x7c226ec4dd12d1 0x73c5bfc23f048a 0x3b43a14b958b1a 0x209a3a1cb77164a)))) (q (q (q (w 0x19c43a18b778cd6 0x187c0ba8b6e8e87 0xb7416c81f09737 0x2e7e28486d4973b) (w 0x233a5d1c571107d 0x2e6a467c4d1152e 0x14fc41a818b15e2 0x19fc41f86b90d9a)) (q (w 0x414081802f1712 0x47c1eb83db0202 0x39c26e84350232 0x105412a81d9096e) (w 0x21443c180110f3e 0x25a43a187e3119e 0x7f405580948d9b 0x48c168812f05ca))) (q (q (w 0x65c34c86a90526 0x14e4017883f0d02 0x17cc127811f04ce 0x40c45e82c1049a) (w 0xf6c22e8101020a 0x10d41dc84dd07ae 0x233c36687b901da 0x1e7c4b4848f082a)) (q (w 0x2ae3a187e30022 0xdc471412392ba 0x144c15285f683fb 0x99413189ad0d16) (w 0x40444242a5886a 0x48c47c80ab10ae 0xb940ec85a085cb 0xdc49542e58246))))))) (q (q (q (q (q (q (w 0x994152833907b7 0x21dc0cb824d103e 0x105421a87c710ea 0x207412682a489bb) (w 0x1f1c0e185870526 0x144e4a38388854b 0xa9621a8303054a 0xc2440f85711039)) (q (w 0x137415287eb0672 0x10d422c833305c2 0x215c08081050206 0x10b42438ab5121e) (w 0x2ac311841508a6 0x443c882e504be 0xafc5b241238246 0x48e3388122854b))) (q (q (w 0x238a172c01f151d 0xee4257811f005e 0x20fc07384350866 0x1ee40ec82551712) (w 0x1f8c008879f082a 0x215c08281010246 0x2e8c3f244dd8156 0x168619983630672)) (q (w 0xb0425781fd04cd 0x2ac42b81050fc6 0x3b421a890f0772 0x7f6091841509ba) (w 0x7f441f857b0dc5 0x10d418185a10ff2 0x10b422c84dd01da 0x1e7c0558623082a)))) (q (q (q (w 0x2e22055c1230022 0xf441cc412384aa 0x13f45078abf03da 0x7f617a84d301d6) (w 0x282226ec6090515 0xc2c5c145a1832a 0x424087872c8be7 0x1aa60fa82ee8d33)) (q (w 0x221c34a46cd83f6 0x10d417983b90732 0x135c20a80e708a2 0x2e7234ac0ab09b2) (w 0x1d0e4738b6f02da 0x3ba3f2c21f0b7d 0x14c21a84310182 0x2d0422c82f510ae))) (q (q (w 0x1452077c0ab082a 0xc140f682530a16 0x3bc081830b0612 0x14c17a86a10672) (w 0x1a5442b841508b2 0x92c08f40ef8156 0x19fc15086910586 0x105422c805305ea)) (q (w 0x39c22883b9110e 0x2ac34a885701de 0x215c08182ab0022 0x17ac32d40ef8d2a) (w 0x3bc20a8b228497 0xe4c08188428543 0x14c1dc842f05e6 0x105422c80ef0156))))) (q (q (q (q (w 0x2ae150869510ae 0x1bea150c9a70cb9 0x2ac4b042ab8d76 0x7ec0b440ab81de) (w 0xdba077c26504c6 0x48c41b43058766 0x62c384853b0212 0x164c12986bd004e)) (q (w 0x16642cb81df03c2 0x77e3d887970fa6 0xd044168571106d 0x59c22e86b70666) (w 0x77c3588001020a 0x237c3cb81db0b26 0x17dc32c82d10b42 0x16642cb859b082a))) (q (q (w 0x1ec40ec80110f2e 0x14ec41b41678156 0x16642cb8185032e 0x443cb8a6703b7) (w 0x76412a81671092 0x4620b3c0ab0f62 0x212432c82d10392 0x9342cb88210cda)) (q (w 0x17dc42280ed03b6 0x443cb8599082a 0x726055859b02ce 0x212408c81010545) (w 0x76c12681c909a6 0x17dc00880ed0f2e 0x59c2cc84150b36 0xa8c42441678156)))) (q (q (q (w 0x59c42b86570202 0x10542fb824d03b6 0x1e5c2cc85970b36 0x1f72008c0110156) (w 0x153a055c10f0212 0x7f422c416783ba 0x209a0e4c41510ae 0x5c44a941d98cee)) (q (w 0x77e2e3854c83bb 0x7862d485810a51 0x14b42948045029d 0xe541c08192829f) (w 0x95c0b681f083fb 0x14aa129c27904ea 0x78212bc5ab0636 0x39c476430b8a1a))) (q (q (w 0x12ec26189408727 0xe241998458872b 0xe341ef83608767 0xc8c29544518712) (w 0x242a25dc58702ee 0x269417e44c3973a 0x42408787248a17 0x164e2c289b68a2b)) (q (w 0xa4a27cc2a909f1 0xe040e945c785ba 0x2c9a1c0c1970f9a 0x2092336c341067e) (w 0xdc21a46958cea 0x23ca01bc2651256 0x10cc00186b18962 0x1ac201bc037086a)))))) (q (q (q (q (q (w 0x8f40f846b18002 0xc44397423d8486 0x1af620a84350866 0x96c397c1df03e1) (w 0x210e5ce82930c12 0xf6e4fd83db04cd 0x782442c02d04cd 0x291458648cf82a2)) (q (w 0x17ce17985f291bf 0xdc2471c2290521 0x16d429648ed8666 0x14b22dac6170a4e) (w 0x1bd247cc32302f6 0x105421984f9000a 0x1e442b2881c800b 0x242e30b894889f3))) (q (q (w 0x55c3a685650eda 0x20d2487c55502a2 0x173c2a6492b945e 0x187c0ba830a8b9f) (w 0x21be17a886e8617 0x8c00c801f0e29 0x22ac44389d69293 0x7c401885ce910f)) (q (w 0x16ce18d85b28063 0x173e4b7830705d9 0x29f24a9c5c51669 0x40c1ed49618ab6) (w 0x25a6128826487b7 0x213a4d3c4ab147d 0x80c29449ad9662 0x19ac4d642038d8a)))) (q (q (q (w 0x26b63398675104a 0x7c24dbc6730f35 0x180431b89fb8d46 0x28be5ce813e9413) (w 0x237a522c56b161d 0x1cc246fc6010c56 0x1ac421a4a7d973a 0x98201bc0370866)) (q (w 0x1b408e46b1911e 0x2a3e0818686911f 0x10aa54bc19d0b8d 0x241415b80d5094a) (w 0x1c40d940d584b6 0x24160208a1a894b 0x29924cec47d1339 0x9545c344e789ce))) (q (q (w 0x48e14a81229437 0x23f212bc57f04ad 0x185c0f048fd8ab6 0x233e0ab88ce83c3) (w 0x254a47cc61f11f1 0xbdc4f949538aea 0x29960fc8a9e93e7 0x2a924ebc2f313ad)) (q (w 0xbd441c4a9f85ea 0x94e56182529073 0x298a552cb5f1205 0xbcc4794a638c42) (w 0x2ad617a8b9291e7 0x19b21c0c57b0701 0x1814380466d85ea 0x24d655089348e03))))) (q (q (q (q (w 0x20e2467c617119d 0x54c4734839809a 0x2c3e0ba81e095e3 0xa4a591c66b109d) (w 0x267c3254b358c0a 0x1fd24cfc4a90606 0x15fc43c4b658a8e 0x13c42e683ec90f3)) (q (w 0x2dbe4bd838687db 0x74a5c1c069070d 0xb144738b7f031e 0x94a5c3c61b024a) (w 0x404091425391ce 0x2e8e3d1878a9727 0x1054455899f0865 0x267e4d680110aaa))) (q (q (w 0x2e963c8855f103d 0x7262698aa10391 0x2e9e0088b3109f1 0x1e4a598cb311749) (w 0x2e8e3d18ba30ac6 0x2eae3cf855f107d 0x134c46c83d109f9 0x12ac55a4baf882a)) (q (w 0x116c02980050962 0x134c46c8baf082a 0xf6449a4005882a 0x105426988d90fe6) (w 0x2c7a5d8c64b0c56 0x143430b89530b66 0x16a430b893c9767 0x17bc0768036927b)))) (q (q (q (w 0x2ebc29a8a9d0cae 0x4420a84d311b2 0x134c5508004806f 0x19d45d389ac8a6b) (w 0x26b4008866b1256 0x239c504893c9257 0x185c29383030012 0x2e9e28686a30b52)) (q (w 0x20a25d7c5690fd5 0x12cc2184bb58cd6 0x14342938303176a 0x26b40088555082a) (w 0x2ede49585a90c2e 0x445db866b1755 0x2ecc5d74bb7935a 0x24f45d886350f22))) (q (q (w 0x291429981f3040e 0x149c18184310952 0x24ac2d486170a1a 0x2edc20a80110aaa) (w 0x2e9c3624207935a 0x16a430b850d040e 0x442aa890f1256 0xa32103c415135a)) (q (w 0x81c598492b8c12 0x19d44d68bb70022 0x14d65928534840f 0x20a433582870f71) (w 0xccc4bb42878cd6 0x210c3e68101127b 0x2cc60088555032e 0x129a5d7c675050d)))))))) (q (q (q (q (q (q (q (w 0x155c41f4bb18252 0x155c3d74bb3906a 0x19ac5d94bb78f5a 0x222e445881e9773) (w 0x25dc22c81ed0675 0xc0c1dc83110dc6 0x10b407688ab0866 0x442aa8623082a)) (q (w 0x14d441087eb164a 0xc4600885630a66 0x16e414982d10cb9 0x4042a785510c12) (w 0x134c46c845b0666 0x155420a87ab0677 0x207229ac1970022 0x65c29a83110676))) (q (q (w 0x81c0088555082a 0xc4633a89ad175e 0x155c41b8005103d 0xc445db8b250ac6) (w 0x164d68baf0022 0x20b440e855d006d 0x1459280111056 0x2ebc0088311176e)) (q (w 0x2cc2002c675135a 0x81c28681dd119e 0x26b40088555000a 0x1241b683da806f) (w 0x267c08f81190572 0x4420a80ed1156 0x26b459286170a22 0x221a0eec0050b52)))) (q (q (q (w 0x14c0e48103157e 0x1054269845b11b2 0x1eac008855d0f42 0xdc3d782870a22) (w 0x1600281dd135a 0x1201bc10f0e4d 0x4044ba40058cea 0x94a0e4cbb90246)) (q (w 0x72400841dd8c36 0x7260028207135a 0x1410389370245 0x77449e819284a7) (w 0x40412980d916be 0x186c10382950246 0xf4435e4253800a 0x236455084fd1072))) (q (q (w 0x13ec08184b1023e 0x21bc20a88ab0232 0x26b4008888b09a6 0x72612981c901ce) (w 0x11407d80c9138d 0xa545cd800f11ce 0x7240ba88cf15e6 0x160028207085a)) (q (w 0x7263b685570ee1 0x81e2b185570fdd 0x81c3f6855d1055 0x55c36f8782840f) (w 0x64180425382a6 0x12143c01f0046 0x96c01840058cea 0x254441843118c12))))) (q (q (q (q (w 0xf6e33987b50f36 0x14d63c285670f59 0x216432b839711b9 0x1af6339877a872f) (w 0x46236fc1030231 0x59420246e3820a 0x11620b2c16304ce 0x1bcc36d87370922)) (q (w 0x1dc618382e88e6f 0x1fb608781090ea9 0x21ea0c6c04b0319 0x201c28686a50ade) (w 0xf6c3398b65000a 0x12f426282e487b7 0xf6e1ed89b69057 0x112241cc08300cd))) (q (q (w 0xcac446886f8086 0x134c35085ce910f 0x1efc4018a610d0e 0x6ac13348dd800a) (w 0x134c380493d85de 0xd9c4c08aca92a3 0x29824c0c07707e2 0x4f24cfc0050536)) (q (w 0x404265828d10ca 0x16d209ec11909f6 0x255433381810a86 0x2941088a0b0032) (w 0x51447580b3016e 0x13d409e892b0522 0x13ec26581190202 0xb845a387b88167)))) (q (q (q (w 0x2cc39840b785a2 0x131425e84d3016e 0x1904322899f09f6 0x40414e84a90c92) (w 0x2372059c6230232 0x1d428287a702b6 0x1408c8103023e 0x1a1c15d896e816f)) (q (w 0x21243f182e905da 0xb443028951108e 0x1a1c3b8413d85c2 0x98c3d887a10f72) (w 0x16c432582b90cd6 0x1864146824d0c0a 0x29c4325454383e6 0x150c168813d0b62))) (q (q (w 0x1d428280b314fa 0x2dc30c8103023e 0xa7408c81011172 0x2312059c3db0c46) (w 0xb04174826305a2 0x2cc3c281190202 0x2ce1ed8623053a 0x2de0cf83551071)) (q (w 0x69209ec3d9153d 0xaec2e743db8466 0x1f1c0ad893d0d0e 0x1d431886751042) (w 0x56e08f81050206 0x2cc0ad86750f21 0x2ce08c80b312ce 0x29f20adc5650eed)))))) (q (q (q (q (q (w 0x15bc46545439172 0x13143e246458a1a 0x88c0f84777897a 0x20e61f88aca8447) (w 0xba20a6c1970299 0x98c126811911d2 0x134c50948478582 0x23160cb88469173)) (q (w 0xcec2f6841b072d 0x1eac3dc84d3157e 0x19ac46287b10f42 0x22321cbc1970a66) (w 0x2ca462c50d02ee 0x14c44b14397872e 0x195c16885b90aa2 0x134c19d85ed10b2))) (q (q (w 0xc0417e87cc8677 0xe5e33a839691bb 0x23a615e82c30d95 0xe5a475c3c3065d) (w 0xcea059c0b30aee 0x98a1cbc1970aee 0x13742a9493d849e 0x216419985b905a2)) (q (w 0x137622d845f0ef2 0x154e15f86a904cd 0xbea354c57912fd 0xc941d6801f0046) (w 0x65c19d49518656 0x267e07280b292c7 0x26b617a82f708b1 0x1de43f083d914d5)))) (q (q (q (w 0x13454f47e188be 0x22b416a8b0494c3 0xfc4565841b153a 0x19fc4254a6b89a6) (w 0x1f4036813c9097 0x4f608e845f0ef2 0x2b7a447c105111d 0x7cc1834a7d820a)) (q (w 0x4140968543129e 0x1e1409e829b0202 0x36c0718397053a 0x1e843d880b30a66) (w 0x2ce4cf896709a6 0x1de422d821f10b1 0x29ac27e412d8fc2 0x3742698aa10162))) (q (q (w 0xb4c4b7454381d2 0x2ca3bcc2ef05d2 0x27ac1b840b38ce6 0x11742688a608fc3) (w 0xc6422749eb88b6 0x2b7e262894094c3 0x2ce4cf80b31351 0x2a124cfc4bd15bd)) (q (w 0x2a1655f84fd141a 0x216432e89b308b1 0x2b7e16081649367 0x2d12579c6171489) (w 0x16a418f857f16f6 0x10842234b058c32 0x722598c619097a 0x1162487c90f119e))))) (q (q (q (q (w 0x2c4c1454b5f8be2 0x2dee07281189627 0xce422f89b512ad 0x12f42628b1e92af) (w 0x2ebe06480f8936b 0x1a1a5dcc3ad05fd 0x94401a896f0faa 0x1e2413385f5049e)) (q (w 0x15940af86b7036e 0xa961528b1c836f 0x6dc47045f58bea 0x12d427f41b78582) (w 0x22623c4c3f50d6f 0x7b244cca0d0db6 0x1f42a3811d01c6 0x1c5c44c4bbb8732))) (q (q (w 0x1a8455f889989fa 0x253c2e74bbd89a6 0x151c08e810509e6 0x1e4441087c700fa) (w 0x23a417745cf89f2 0x294c039868a977f 0x1b7c3718bc18732 0x2afc50680e5023e)) (q (w 0x241a371c4d309fa 0xf044744bc38582 0x294c11c8b5305de 0xed428b4bc58db6) (w 0x15942848bc50762 0x2f261618236978f 0x1c5c5e5ca53112a 0x2f3e03a84f2979b)))) (q (q (q (w 0x13f455f8a0d1799 0x1aa5e6c4d30d42 0x2efa035c94f0dbe 0x41409e4bbf92de) (w 0x1ac003800111ca 0x250a000c6a1177e 0x9040f840078672 0xb4434c829280d7)) (q (w 0x6d40c681ae827b 0x26044ff8aca831b 0x2b2e51e82ec9287 0x1c5c4a18bcd05aa) (w 0x250e5068abf09fa 0x114c335879f1226 0x4ba489c7970f0e 0xa6071811f0052))) (q (q (w 0x46408e806d1525 0x1d44ff4bd183da 0x16de03a85b693ff 0x226238bc71709f9) (w 0x2a8442448998d42 0x2f465e8839897a7 0x1bb438c8a8905ad 0xfc422c845f03da)) (q (w 0x12b44ff8bd107a2 0x2afc27d84fd17a6 0x2da544c565135a 0x3dc08c87270202) (w 0x2d4205bc0d901ea 0x291c32388e70482 0x14742ba8159016e 0xed41d8883f0e92))))))) (q (q (q (q (q (q (w 0x1fe45e383ef07ee 0x2f4425a878909fe 0x1e0c4ff81b70f72 0x134426687e31092) (w 0x143358a8909a6 0x2de48985650c32 0x2f2a0dbc4d31131 0x8e417682d305aa)) (q (w 0x134c50684fd14a6 0x2a2626987169133 0x1f2c41681b71225 0x1f2e05b866b106a) (w 0x2f1e161823505dd 0x1f2a5e5c4d3157d 0x19ac41a84d3157e 0x1f9432b40b7816e))) (q (q (w 0x1f962f688590f97 0x116422d80531569 0x1b42c88a9e956b 0x117408c811d01b6) (w 0xe6454fc9ff03da 0x2f560c385c097a3 0xce42f88a5f08bd 0x12b427d4bd790a6)) (q (w 0x29b25edc4cd17b3 0x20e43f88abf036e 0x19ac5e9891313fe 0x26b455f84fd17b6) (w 0x20fc5418bc49073 0x149c0db85070a1a 0x16a42bf891317a6 0x20e41b1831f0cd6)))) (q (q (q (w 0x186427e8abf135a 0x2eea0dbcbdb016e 0x1fe43f188490f12 0x134c5ed866b1226) (w 0x6a45b8483989a2 0x6a64ff84d117a2 0x14e429e872317a9 0x29b620e84550d16)) (q (w 0x2dbe199845716dd 0x2dbc29c8bd50a79 0xfbc5368a9f0e46 0x27540d484b509fe) (w 0x27fc283850d107e 0x1f8c424852702b2 0x16a42bf89111226 0x13442698bdb0cd6))) (q (q (w 0x20e418f883906c6 0x6a605b8619036e 0x6de5e58a891131 0x20e63dd87f10ff2) (w 0x2eac3e78837036d 0x20e418f85270a1a 0x244c2b4855f0aaa 0x16a433581a90c32)) (q (w 0xb9c37d40b7816e 0x2f5c2f6841b0d76 0x23a20d4caa110a6 0x9c09641b7947a) (w 0x13f41b3845e825b 0x2a4a2f6c78916e2 0x2afc22f83d1095a 0x1ada41cc4fd09f6))))) (q (q (q (q (w 0x20e45b883f787ee 0x19fc34885ed00fe 0x17b601580db0d02 0x20e62c3831f070d) (w 0xa541638aef11cd 0x115429c489984aa 0x3a434749138be2 0x116c08c811d083a)) (q (w 0x1a3e22f8341135a 0x46420d80e91525 0x29b655f89ad08b6 0x214a38bc7170dc5) (w 0x1345364a9f90c6 0x1a3c08e845f07e6 0x1cc33643f389fa 0x3945ed811f14a6))) (q (q (w 0x1342f6433f867e 0x26b408e811908be 0xfcc081833e8bdb 0x26b405b81a3153e) (w 0x116427e8abf17a6 0x28f428d433f90c6 0x26b45ed8bcd0db6 0x2afc0d48a89157e)) (q (w 0xcfc3dc81a3135a 0x6a605b866b17a6 0x26b44c08543023d 0x16fa19fcabf09fa) (w 0xfce4568a9d05aa 0x20fc544833f0dc5 0x6a441b87af0cd6 0x297a0d4c0b3135a)))) (q (q (q (w 0x115c0f6802d0eb2 0xcfe3608119023e 0xcfc07480dd0b21 0x2b401686ce867f) (w 0x85c1538251020a 0x98c08c811f0aa6 0xb0407282e904ce 0x2e1429e40ad91c2)) (q (w 0xcfc2f884551226 0xa9e36c83990e36 0x1f8c15380ad0d6d 0x2dc0d1866b1092) (w 0x6a426684d109a6 0x2b60d484d31352 0x134c056866b107d 0xa42056c0b30352))) (q (q (w 0xba416888a915e2 0x1c420d4c2950572 0x193c0e981951736 0x1a42d285db0bbe) (w 0x5b41ba811f0c96 0x2b0c06c80f502b2 0x286c0d481251262 0x404153c619052a)) (q (w 0x2f4c27d85ed0952 0x2b405b81a30cd6 0xba41688334867f 0xcd614a82b91132) (w 0x3640b689370fad 0xcd409289311586 0x186419ac29504aa 0xda22ac0b7015a)))))) (q (q (q (q (q (w 0x2e742d040378212 0x282c07a816d0746 0x12f426281251262 0x286c01b82a70352) (w 0x134c22a8783052a 0x2b405b8619067e 0x48c4a1883e824b 0x19ac5e985ed0202)) (q (w 0x2dc05681250346 0x20fc01b81228353 0x286c0d484d3066a 0x49405680b70c32) (w 0x1f3c4c381228353 0x4940d482f505ee 0x2442056c0b7015a 0xfcc55a4125863e))) (q (q (w 0x41439b87210fca 0xa6c2f684fd157e 0x6a654484d30ac6 0x2ca153c4d30e2d) (w 0x39442342f78616 0x2a8459d82a6866b 0x2edc3358bb309a6 0x81e056820706c6)) (q (w 0x63c0ca8a1d03b9 0xa3a153ca1b052a 0x286c14a82a7155a 0x20dc0d442a784aa) (w 0x2ecc15385570f9e 0x68c0e482070cd6 0x1fe2103c0ad016e 0x1e92153c83f0aba)))) (q (q (q (w 0x1ac219fc7af0aba 0x1b842f481f50b72 0xfbc1188a3d060e 0xbbc17483990db6) (w 0x2f6c54484fd157e 0x134c5508b3b0582 0xcfc33582a707e7 0x81c2d480ad0aaa)) (q (w 0x1ee4072891e88ab 0x24ac0dc829288af 0x2e743f6851b8c12 0xfce0ac845707e6) (w 0x186455783310c95 0x19ac1f943318c02 0x12ec54389110a4e 0x155430c8455063e))) (q (q (w 0x81c46785a9015a 0x63c0e643f3816e 0x2e6c16288e716fe 0x233c1f9829502ea) (w 0x2b42aa80b7040e 0x23721f9c0b3040f 0x53222ac123021e 0x1f4422a801d02ae)) (q (w 0x53650d82950912 0x7f40c9837b0899 0x108c07a8b8703ba 0x286c14a861908aa) (w 0x1db40d487828327 0x5340c987570eea 0x13d4311845307e6 0x14cc05685550346))))) (q (q (q (q (w 0xbdc05b82070cd6 0x1a12056c0b7040e 0x5a4356867b0fa6 0x85c1278251020a) (w 0x98c08c855304ce 0xb0407282ef05d2 0x536442811e816f 0x2de16080e5016e)) (q (w 0x2c9a0b4c1590661 0x26f426b810513fe 0x11342098b4110a6 0xdc41d8830312ca) (w 0x122403e8a210146 0x186422987eb0672 0x1e4441087c70c46 0x1a1a051c0ad0c62))) (q (q (w 0x25bc0d4c94f0dbe 0x7f617482ef05a6 0x275440e81590249 0x23a2092c0ad11ca) (w 0x27fc1ed81fd0352 0x2e9431880a3024a 0x1f1c410881f0f22 0x1bb2051c675015a)) (q (w 0x27fc08e831703da 0x81e4a788e8824b 0x93e1c6805b0705 0x17dc35c82510cfd) (w 0x99e1e086530316 0xa9217bc0ad0c61 0x21b432b83410bde 0xa9616a82d31396)))) (q (q (q (w 0x117c22c876f0be9 0x3a40b1437b8a6e 0x244c1a08267163a 0x142432a89cb10da) (w 0x7720b1c2d505a6 0x1a6439688a901ea 0x1da414a8a1b0b42 0xd040728ade83bb)) (q (w 0x58c152837b0a7a 0xb4c16a81dd0f56 0x20843e381a305a2 0x620b1c0ad0a12) (w 0x2d1a133c403080e 0xb743a1416382c6 0x7763b4861903ba 0xbdc0ee81630f55))) (q (q (w 0x1aaa0b1c0ad103a 0x19d40b142a580ee 0x19d444541638146 0x117a0b1c0ad02c6) (w 0x28a217bc1050682 0x28840a34341883a 0x68c05b41478672 0x1eaa1f9c51106f7)) (q (w 0x19d405683f303ba 0xe32051c0a302c6 0x253c4ad4163838e 0xfce35c86bf0cfe) (w 0x2b40518675103d 0x11560568bb48147 0x63222bc0b30145 0x291c36381590d76))))))))) (q (q (q (q (q (q (q (q (w 0x208417789ef0586 0x2d44473418d8f22 0x1f540fe45438c8e 0x17ac32c82e30be2) (w 0x150c52381590fb2 0x1cfc38d841116e6 0x8c411a82390d86 0x2cc3b48533031a)) (q (w 0x426b84d913fe 0x1e443e3882107b6 0x2a3a000c575140e 0x406c81190a0a) (w 0x281c2e78bbf0fd6 0x1f1c30c83db13fe 0x28c22a87911042 0x2b40ee80ad103a))) (q (q (w 0x64c059400188ae 0x155427c85630fd6 0x2b43b4881d0002 0x1b1a000c6750146) (w 0x158c3ae418d87b6 0x239c50a41938eda 0x4141f98a970d92 0x151c08e80db0202)) (q (w 0x95403e85690a66 0x1da43e380a30c32 0x2b43f5879108ae 0x2b43f5879112ca) (w 0x2b41858456815b 0x2b633a80a30002 0x14342b7861910f5 0x600080a3015a)))) (q (q (q (w 0x1fd2051c6731049 0x2f641cc40ad8ce6 0xfd408f80e303da 0x77627e811d07e2) (w 0x7720e0c1c114d5 0x213c0eec4d300fa 0x20943ed88410f36 0x2b400086730cd6)) (q (w 0x2ca056c6750002 0x1f6c0ee43f384be 0x29bc42241dd9082 0xd442bd854e88ab) (w 0xa5c2c188c088af 0x136607b89c489af 0x151a27cc6731089 0x157c29c450581da))) (q (q (w 0x165c2af853a8a87 0x17144f045838b32 0x16fe33a88448b43 0x14b403e8569149d) (w 0x65c2a287f10f2e 0x6142a0883706a2 0xccc2fe860b0526 0x16642cb847308de)) (q (w 0x173e089822e8a8b 0x176e08681150e11 0x196416881130519 0x240a2efc5970b36) (w 0xc2c41b45ed8202 0xc2e2b4855d0f2e 0x12f42ed88f708e1 0x1bdc4e88a2308f2))))) (q (q (q (q (w 0x18322fac41f0eea 0x14342b580091412 0x1dd41858539106e 0x186c12a85990b2e) (w 0x26e42c280b48013 0x11ec4ca89c7051e 0x2f4a05ac255052e 0x2419984750996)) (q (w 0x193420f80b51082 0x1f455385448013 0x11cc3cb86070666 0x132c168829508de) (w 0xc2c5e986590bbe 0x165c2cd88410916 0x241b182550c9a 0x200a004c1130ce6))) (q (q (w 0x4042ed88a112ea 0x272a05ac29504aa 0xa3c41b81850ab2 0x1e5c14a80b51712) (w 0x165c004882d1182 0x2114409882104aa 0x2e9c20984748013 0x6142c1883706a2)) (q (w 0x17d42bf82931006 0x1e5c4608113108a 0x2f4c14a82d10996 0x166c3ba85df0cb2) (w 0x95432688130b2e 0x135c2c78796816b 0x2102185c8130c2a 0x243f8830b016a)))) (q (q (q (w 0xd4441b40099042 0x182c0c284750b06 0x196416885df0522 0x44c26585970b36) (w 0x1e5c14e864d17a6 0x28b40f040b58c46 0x155c2a0882d0666 0x65c0ed81b9106e)) (q (w 0xc2e2cc8597030a 0x17dc01684191409 0xc2c149824d04ca 0x46408f88450092) (w 0x196416887d30b32 0x200c07685970b36 0x2f4c08984cb14ba 0x2405a87b10c9a))) (q (q (w 0xb640984550b7e 0x11d441b83330a81 0xa443058185032e 0x166405a802d0bbe) (w 0x165c2cd865905a2 0x245e981130996 0x204c2df84550c9a 0x76c2ae8836805b)) (q (w 0x165c58a40b5832e 0x218c2fb41db8b32 0x166405a8293049a 0x165c2cd865905a2) (w 0x122a05ac7f10226 0xc2e2398475083e 0x1fc405a88fb0f2d 0x16fc00487b1005a)))))) (q (q (q (q (q (w 0x10ca004c4551026 0x13e4420402d91ae 0x11562658b8a816b 0x2c6a004c0090169) (w 0x7941cd84070ba6 0x5642838528816b 0x2d7a26bc1af0a76 0x9ca1eac3d507a6)) (q (w 0x26941ae42738b16 0x153c14785c508ce 0x156454644f98a9a 0x2b1c1b945418612) (w 0x1dc1d54545823a 0x46408f82630092 0x47a2c1c0e50757 0x55c30645858092))) (q (q (w 0x194149459982aa 0x1e9c00287a88b37 0x4002871e8b7f 0x8400b801d0eca) (w 0x177e1a5846c8bb7 0x19622fac3091519 0x11f42ef45f78742 0x2b5417f45df89c6)) (q (w 0xd2c2ef88891666 0x1006271847d0802 0x18c60068005071d 0x220c52e849b11ed) (w 0x45408682fa8c8f 0x47401581188ca7 0xa4c0de828c8057 0x29fa0decb9d0226)))) (q (q (q (w 0x2bd408c811f0092 0x114c45d85a08cdb 0x1a6625f84468d1f 0x2bfc23746ab92a2) (w 0xf1a358c6030c56 0x27ca35bc5ff0c16 0x10dc2198049005e 0x14f2364c119023e)) (q (w 0x1dbc08e804b009a 0x109c12e8a028097 0x1b3e337880a809b 0x13f41fa85090381) (w 0x1f408e81030ab2 0x200c3df81c189a6 0x1e34337880b0ffe 0xd8c27a848504e6))) (q (q (w 0x7043c646e188a6 0x200c3df89570532 0x1ffc37085ff09a6 0x20220e0c66f1016) (w 0x2cc404460f8c1e 0x2c02370c80104be 0x183c37087a7052e 0xd8c27a84851002)) (q (w 0x1ff20e0c1c108a6 0x2a920e0c1c10cee 0x47408f810101b2 0xe6c1e18b16890b) (w 0x1400087fc8c1f 0x1e1429a84968dc3 0x125e3d389330f4a 0x14d60a981570a9d))))) (q (q (q (q (w 0x16fa371c76506a2 0x6ba2dfc7a90002 0x5760ae896103f2 0x166238bc5a915e5) (w 0x59a2ccc41f0c32 0x59e0ab8153003a 0x1662182c3b90609 0x21c426d46338c66)) (q (w 0x1cde2ba86e289b7 0x1d0e0ab81511721 0x22921d6c4ed0759 0x10ca3abc15702a2) (w 0x13a41d647598832 0x55c0a88acc875b 0xc0c4ec87148ecb 0xf7e1ef835e8edb))) (q (q (w 0x1dbe0ab81511319 0xb440a981551529 0x14ec57485388eeb 0x1f4e08982a28fa3) (w 0x289a027c40f009d 0x1a1a207c2550c36 0x2bea3eac0df01d6 0x188422347d788f6)) (q (w 0x1f963108b088fb3 0x22ca204c409070d 0x1fb645e80f181e2 0x2b8a33fc0dd0cfd) (w 0x2a0a1e0c5090782 0x51a3f8c5090ab6 0x130a0a3c07700de 0x5cc0b68783006e)))) (q (q (q (w 0x472261c84f0f72 0x17b63fc807d0bda 0x184c31487830b12 0x208613682710f3e) (w 0x1e0c41084830bd9 0x9b4138879f0c26 0x2b442845ed909e 0x2086241847b1036)) (q (w 0x168201bc037051d 0x218441f45a186ae 0x16402e80ba905b 0xfc5a980370e92) (w 0xb442be85e30bca 0x1ce431487270e9e 0x226c410879f04aa 0x1ee426185ed124e))) (q (q (w 0xde405884f0c26 0xb3a01fc6d30899 0x21ba167c0e50582 0xc7c5a144c3808e) (w 0x1e2b080068bc7 0x28c22b0c5e31689 0x10c3eb45e38216 0xda2f2c41f008e)) (q (w 0x6643cf4037859e 0x155415385690a1a 0x1a6450545ed8ff2 0x107c27184e112a2) (w 0x5dc39346998c3a 0x1fe42b485ed0f3e 0x7c415882928bdb 0x1a8c12e8979032e))))))) (q (q (q (q (q (q (w 0x131442846d3821a 0x228c39380c90c8e 0x1bdc23c841f0f06 0x191e40580a70086) (w 0x191c39cc5470ff1 0x1f5e06c81750f3e 0x5643eb891f0f71 0xf8c4a847d781b2)) (q (w 0x107c1c884710936 0x12742d0895087c7 0x17b41f180d10c1a 0x187420f8783054e) (w 0x178a410c521008e 0x1f5c20f844d008e 0x1e7a41bc80b0c3a 0xdc42f4807d0492))) (q (q (w 0x132c239833307ca 0x254427f84fb07de 0x27e43a484a9097a 0xfa423948478606) (w 0x211c33c485387ca 0x14943fc862309ea 0xdc323803f1042 0x107c226844b106e)) (q (w 0xfe405861d0fae 0xfc4148699045d 0x1a0201fc80b106e 0x8be0378077017e) (w 0xfd424680bf164d 0x1c9c037807707e2 0xd6c1b8836f12aa 0x212423a833306ae)))) (q (q (q (w 0x1a6602383030fc6 0x1fe41818ac506e1 0x2086405841f0c8e 0x84c0c5848d0555) (w 0xf9431f853f12aa 0xfd412485e90b72 0xccc1b783ef07e2 0xc0c3f1884908ea)) (q (w 0x1f4037879f107e 0x27e43a485251042 0x20a419286990606 0x191c3fc803f08ee) (w 0x1ee2155c80b083e 0x1834126826b04c2 0x9360ac82b90c86 0xf842f48b1b00d5))) (q (q (w 0x18dc31a895107d2 0x107c3c1824d0c96 0x10fc29285210c3a 0x19e2126c03f1016) (w 0xaac12682618c46 0x191c3fc89f90e92 0xc0c23b8829006e 0x35a126c03f1016)) (q (w 0x5c436942ab8c0a 0xa9c2f685690f3e 0x18743c18521049a 0x202c01b86470ff2) (w 0x1e7c10586d2849b 0x17b42b4850d1392 0x1fe430e8783054e 0x17b62d48850854f))))) (q (q (q (q (w 0x190e03780510239 0x170439186c10daa 0xccc29e8539043a 0x13ec2658ae508ea) (w 0x876254841f0346 0xa3c5ce81790539 0x1f40d881850526 0x141c41f821d0f3e)) (q (w 0x17b429389c90c12 0x1fe431181590f06 0x1f5c30e8ab1054e 0xfc23b8829049a) (w 0x87640580370c8e 0x47401a80c1074d 0x1f42a389d506e2 0x160423a879f0666))) (q (q (w 0x13fc27d83f50996 0x144420f81590fc6 0x11dc41486470ff2 0x2ac42548555007e) (w 0x202c30e821d0a46 0x1f42a2403f8fae 0x15ac01f883e849b 0x266a01fc113043a)) (q (w 0x12e400c421d86ae 0x2302153c4c3097e 0x23040c043a788a6 0x148e435883e8987) (w 0xfc3cf84530985 0x170630c88508987 0x10c023841f089a 0x17b423c88ee8bdb)))) (q (q (q (w 0x1e7c26183a70f72 0x11ba1d3c80b007e 0x11dc20f82a709c6 0x1c9c2718b56854f) (w 0x12fc25c80f51416 0x60431087d9089a 0xa9e23b841f054e 0x13943c183911059)) (q (w 0x11dc3cf883502b2 0x20a415380470606 0x202c01f8113074e 0xe4624d846e854f) (w 0xe9e41f8bb310d5 0x20d420f815910fa 0x170452c44c38606 0x178c023841f0986))) (q (q (w 0x4e405e44c3808e 0xcd43dc41398176 0x148c0cb81230b83 0x178c181883502b2) (w 0x11c26184791272 0xe9e1d388348987 0x3340cb8bc30525 0xd6c38687270f72)) (q (w 0x5643c183a708e2 0x110c0238303083e 0xdc01f82a70986 0x130e02385e31016) (w 0x115c24d80c9155d 0x15c0dd8a0b0e4e 0xe2420184070076 0x28d41a88a410706)))))) (q (q (q (q (q (w 0x155449c8bb308f2 0x3641c8844888af 0x282c08e811f0202 0x107c1c18403080e) (w 0x79431f8b1a8723 0x17b63108ad88a47 0xd441be85230306 0xec04287270722)) (q (w 0xdf62c6841f00d2 0x101c5058b3104c1 0xe241c689ab0696 0xa9c261858d06fa) (w 0x9864058037007e 0x132c393810116ad 0x1ee427d80ff0232 0x12a42628a0b123e))) (q (q (w 0x111c41480d90086 0x186449d8b31089a 0x98420f815910a2 0x3fe405803f0986) (w 0x13f436a86c10b29 0x2a0c1b5836509fe 0x4740608a0484c3 0x12c1868261023e)) (q (w 0x20fc1d385090c9e 0x48a130c8350fc6 0x65c2e081730bc6 0x68c229815904c2) (w 0x11dc41484790ff2 0xa9c261845701fe 0xfe4058037007e 0x3fe10081f905dd)))) (q (q (q (w 0xfea100c4230bd9 0x98627f84fb07a6 0x206c153c00110a1 0xde01b880b007e) (w 0x2de201fc3b1062d 0x13a44a8430d89c2 0x9de1a8827686fb 0x1b403e83bd13ad)) (q (w 0x47c09a84371556 0x4d6073811913fe 0xe461a880b30f51 0xe9e47b834b0031) (w 0x1eda1dec4b91281 0xe9c23843fb8ce6 0x107c5118a5d09d2 0x4c07c44578226))) (q (q (w 0x138608687548987 0xd6c5904523822a 0x170607386c88b2b 0x9dc4ce83191281) (w 0xef213bc41f043a 0x187437b877d0dba 0x11dc20f8277176e 0x1874355894084ef)) (q (w 0xc34064844a877b 0x23143aa83bd0972 0x87430e87850332 0xcfc4a685690a1a) (w 0x107c23b82770f4a 0x1284306421d8aaa 0x33606480cd08de 0x12741f180d10c19))))) (q (q (q (q (w 0x107c066844b089a 0x2722066c50d0c3a 0x9de4a880d18b56 0x1d5406685a11282) (w 0x14343c28199118a 0x1d443d2833f0ad2 0x1bda1dec61d0aaa 0xe321f1c3ef157a)) (q (w 0x29c06c83e3128e 0xef62aa83bd063e 0x21f4080897b14a9 0x13a44a043e3883e) (w 0x29041f1840707c2 0xef61de894d176e 0x13a409382ab094d 0x107c221843f12a2))) (q (q (w 0xf8643387b68557 0x16842ae85630556 0x66446287550216 0x1e942b487850aaa) (w 0x11e44a6833f0a1a 0x8743d543bd877a 0x54066421d877a 0x42e08582aa877b)) (q (w 0x1684299851107c2 0x15ac0cc88c50eaa 0x25441f042ab8a1a 0x14cc28882ab019a) (w 0x66446287550b42 0x3363a8850d0ad6 0x2504085c10b0779 0x1b140be85ab0a5a)))) (q (q (q (w 0x1684286861d0ea2 0x33600a80cd0ad6 0x16b4293810b12a1 0x143430e8751019a) (w 0xf82066c56b0b42 0x26fa085c5330a22 0xcac3aa835b033e 0x1a02066c0cd0216)) (q (w 0x2482085c07700de 0x14043d541998952 0xf1426441998332 0xef62d689c88557) (w 0x219c1e2c30312b1 0x8743d385330a22 0x1ed42df899d0f56 0x135433643e387f6))) (q (q (w 0x19d43d584b312ba 0x1e9c07387ad0f62 0xfec3da85bf043a 0x192a21fc66b0f72) (w 0xfbc5cb45018baa 0x8743d386750f56 0x178e1fd87b50b7e 0x1b9c093835315a5)) (q (w 0xe9427481130282 0x8ac3c284bb084a 0x1ebc2e9855f045a 0x19ac30b83a507c6) (w 0x10fc2d485e30bd2 0x15541fd87b50b7e 0x6e40e38872824f 0x109c45781e10eaa)))))))) (q (q (q (q (q (q (w 0x1d4408986e70c0e 0x1ed42df85a90976 0x157c3c2843f07f6 0xfa434783eb0f5e) (w 0x1d4409383a71282 0x16a42f185e906c6 0xfec3da85bf087e 0x8ac54a41278aaa)) (q (w 0x182428685d30452 0x17a4093839b0b66 0x185c2aa866b0bc6 0x1ed42df843f0b52) (w 0x13b44a0412787f6 0x14343d7422d89d2 0x15543c282030abe 0x6f612d81bc87c7))) (q (q (w 0x49c1f1824516fe 0x1d4421f86170b52 0x49e1fd87b50b7e 0x16fc37b877d133d) (w 0x135a1f1c3fb0f6a 0xb443dc86551732 0x185c176866b09f6 0x177c1ca43e98b52)) (q (w 0x16fc25483e90f56 0x182414e87850462 0x80c28687af0c0e 0x49c2d4857f0c2e) (w 0x192a1cac3fb0f6a 0x80c300839513de 0x8c42bf85a90c2e 0x1ed40de85be8407)))) (q (q (q (w 0x1d445bf824507f6 0x25743d541bd8406 0xf8c3d382038cea 0xfa620986e6872b) (w 0x10cc1d8803511e5 0x13dc1f4843f8862 0x2e5c26a84cb0f62 0x1ed450783630b7e)) (q (w 0x12cc3d543e987f6 0x12ee1f187a70cea 0x14e42f885071211 0x13fc1f785e90b72) (w 0xccc1c887af0976 0x19ac3dc839507d2 0x16a430b8511024e 0x6f433a87ab0afe))) (q (q (w 0x2caa0dec3e30f4e 0x2eb44584391933e 0xf8e1fb8966872b 0x288c2238395074d) (w 0x1d443d38893083e 0xfec3da85bf06a6 0xe5421680fc872b 0x1e9c25985c081fb)) (q (w 0x1ec407e80af07d3 0xfec3da85bf12ce 0x267c2e087a681fb 0xfa21fbc7b10952) (w 0xf8c1fb80fd08f2 0xd2c26589670f62 0x16fc1a887af0b76 0x21b44d483fb0f6a))))) (q (q (q (q (w 0xccc0de87ad024e 0x1ed42df83510f5e 0xe5405740fd87f6 0x13ec3d384a908f2) (w 0x1ed42df896712ba 0x25743d3434b87f6 0x139451187ab072b 0x16fc07e834b045a)) (q (w 0x3f639a83fb0f6a 0xe9c1a5c11316f1 0x1ed42df87510b5e 0x96c54a43e387f6) (w 0x90412381f105b2 0x294c5cb42d98ea2 0x11e424687a7061e 0x16bc1f18a8d074e))) (q (q (w 0x1d443d887a10b4a 0x16ec07e80a906c6 0x259c436866b0f72 0x49c19981bd0f5a) (w 0x1ed42df83510f5e 0xd2c2df430f87f6 0x294a1a5c3fb0f6a 0xf3425484ff141e)) (q (w 0xebc51180990f4e 0x2ccc3aa834b074e 0xc3c2f4837f06f2 0x1d443d887a105b2) (w 0x1044054835306c6 0x142429e818501fa 0x16e433587b90b76 0x6f43d6896710da)))) (q (q (q (w 0xd443d781270666 0x2a61fd87b50b7e 0x9242c689f7039d 0x6144e942d9811a) (w 0xe34181850905b2 0x1eb4093858d011a 0xd443d78333037a 0x2a423180fd0822)) (q (w 0x2361fd87b50b7e 0x2a207ec4e50f55 0xfec3da85bf045a 0x5844f9839285b3) (w 0xb641d78a230f4e 0x150c29e85bb0312 0x49c3d8866b0f72 0xd443d785090666))) (q (q (w 0x1ed42df81bd0f5a 0x3f4046878507f6 0xfec3da85bf0152 0x11cc44484e0811b) (w 0xe4207ec4e90153 0x80c3d38893083e 0x49e1fd87b50b7e 0x3f44a08a230729)) (q (w 0x259c04685bf024e 0xe5207ec3fb0f6a 0x259c2df80fd08f2 0x1ef207ec3fb0f6a) (w 0x16fc04680fd084a 0x19b2093c3fb0f6a 0x1e9c0b0c0e70966 0x135409389411446)))))) (q (q (q (q (q (w 0x16fc3d889a901fa 0xfec3da81bd0f5a 0x1ec40b040fd92ce 0x2343de85be824f) (w 0x2a20b0c3fb0f6a 0x49c3d38479070a 0x2343d684fb0952 0x3f40de8403079e)) (q (w 0x259c1fd87b50b7e 0x1ed42df84ed02c2 0x1eb2046c0fd07f6 0x1e9c1e781bd024e) (w 0x3f44b385bf083e 0x2361fd87b5011a 0x1682054c6a10541 0x1f2c32d40fd8ad6))) (q (q (w 0x195c1ec836e824f 0x4720b0c4d507e2 0x1b3428e41bd80a6 0x434147420381fe) (w 0xd3c41c42a184ba 0x23b423842d9810a 0xc3e20f84490606 0x284a1a5c5810bd1)) (q (w 0x12fc4a043798996 0x126c1bc87ab09c6 0x4e4124878486f3 0x148c187806900fa) (w 0xc643d289f90e6a 0xc0c1e183cb064e 0x8b410e87ab0892 0xfec3da837909ca)))) (q (q (q (w 0xde6089846e861f 0xde2187c30f083e 0x12fc3d584fb0996 0x4e21bcc41f0952) (w 0x2cf43c28249128e 0x1cd407c801b0a8e 0xc0c1e183cb13f2 0x18643d284471656)) (q (w 0x1d443d587b7011a 0xfec3da821d083e 0xde41cd830f01b2 0xc3c4b9841f10fe) (w 0xde600d84c28273 0xdfe2238bad094d 0x36408c81011309 0x4e609c822d061e))) (q (q (w 0x107c1b783330dcd 0x1ed410e84790f4a 0x73a187c13908f6 0x4a411e8577032e) (w 0x1ebc1ab89411162 0x2ac407c8043173e 0xc5c05f86190dce 0x1ba434087350f6e)) (q (w 0x1dc1b284a90d76 0x12455c806900f6 0x47c27f84fd0f0a 0x1e842a381190f12) (w 0x107c21687510f62 0x1ed410e84790f4a 0x4e423b87ab08f6 0x210a11ec30f0606))))) (q (q (q (q (w 0xc3e0cb85770df2 0x284052875506be 0xc1c56540a18ea2 0x4bc27b82c311d2) (w 0x28405d80930262 0x1a0405f80c30dce 0x12403480770492 0x1bec36d87850202)) (q (w 0x28342a38119023e 0xfbc20f87b10f42 0xfe439a83f107ea 0x1e9423b87ab047a) (w 0xbb2049c13908f2 0x2ae454240a183ee 0x36c3c48681014b 0x1e84015811d00de))) (q (q (w 0x24c23c87a50f62 0xae09c84770f56 0x1edc30c899f1561 0xfc3b387af06ae) (w 0xdcc1b886e70606 0x1ba4340864300a6 0x10b43d887a11572 0x2c406080d9083e)) (q (w 0x1eac049802b022e 0x11ec3da821d08ee 0x4c609c84790f4a 0x18640298aa71561) (w 0x2a1425487b70d02 0x1e943d887a109f6 0x11dc3d5821d08f2 0x4c409c847b0f6a)))) (w 0x45c06080d901c6 0x15c0930056 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(2,16979255381),(3,463918595274473513),(4,876630),(5,14563614787),(6,981902380337037398),(7,125906229469332),(8,66527433515093),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(20,4026744837),(21,67103316047942497199972404),(22,414377898989232148),(24,631419546256495266526410383522),(25,8523726907),(27,139649050722388),(30,954875284611965065),(31,11953940565911451246596),(37,4464580496830585651207),(38,118207835963539),(39,8302025743298309914769),(47,1035941177416278159),(48,27808467073959402814881796),(51,7305658333200229924999),(53,837766849014022289),(70,139101711269940),(80,4161249325),(81,139103254282336),(82,119688342092277902438113346),(83,1031442526463664276),(84,314467903286734918135356833836),(85,136349576364152),(86,1139527817136242775),(87,9335043411426850447508),(88,468427692728459272),(89,139103724535895),(90,76775349870719781553152165),(91,54981420294184),(92,1035941177416278183),(102,8523427204580276338740),(104,1099005318041018564),(106,619043772456578838027178574011),(112,1121530463003541673),(119,88255274419400942389723140),(120,46733808017459),(121,1116997172468170902),(126,127008962699471),(127,892973),(133,1787969188669833225),(145,127005741097110),(146,247614305093047989056840212488),(147,13503588686185123004494),(150,329330437608243094834840616982),(154,450410545976672297),(156,972895731307675700),(158,8264943077023875334207),(163,257522661627167865631523799049),(164,8449599694789079015572),(165,1071983720276877513),(166,32988905766917),(167,604184865318429938479321612437),(173,4464598510126361813012),(174,3837386693621563334694),(176,38387896246746154290192452),(177,574469467897426503481458761893),(178,262473816140686350512724017158),(179,1044962121505898659),(180,626468994877572400713565511733),(181,10773348927599370608644),(190,810742502202318980),(191,604183654732200676539210301572),(192,1026919682362613892),(193,1026919682631049348),(197,1324083581899038726),(198,14610393321808649879593),(201,1026930677142986857),(204,121510062096436),(208,1035923583082487942),(210,8523218991),(212,1824005682270093316),(219,14905541226990418763825),(222,4764794887),(223,46733808074805),(224,9187505485976468881481),(228,1035953269560516713),(235,1148544913942175945),(236,16913473632),(237,544994385696727110),(238,74958086829587018495369257),(239,1044962122311000230),(240,1139536614974103716),(241,631416522428970897253002395718),(244,454910297112125460),(246,1842020080779714564),(247,722988418740655753939327975428),(248,102266259734690),(254,314468809722737116886476046340),(256,972894630655205523),(257,57181383196717),(259,3911007014740023222278),(260,138555311210687),(270,7933059317379904643124),(273,860289795288826018),(278,1004420928095289396),(279,1788009871070216201),(283,4026900497),(293,69825632911422),(294,67103316034376716025143337),(295,8560262142083443753095),(297,127558852305022),(299,125907840344228),(304,12396648917279309365264),(307,119860794826885),(308,1121523314164293729),(313,136905573990569),(314,846777897163456660),(315,73752998423698609201070285),(319,4899282966),(323,124809201172684),(333,69825498677335),(336,118209849376915),(337,140199679279254),(338,468429891483254789),(339,1144031411797172311),(340,807167736690847856388574085126),(341,1135030266232520913),(345,1099002567986733211),(346,4026867729),(357,16912982196),(358,1148555906038276244),(359,1351733),(363,13429698115552707969092),(364,69218862422775455957721223),(365,140200551743650),(370,981897982156013608),(371,572024229798355023),(373,3837377684776531107913),(376,80273342496835),(379,56631157776391),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(386,468425493705203782),(387,1819524075560099884),(389,74961665957369358910537878),(390,1013430327178879126),(391,8523156959461347827845),(392,77077581330112742876848290),(393,11953868503918762827780),(394,11953940561512800755716),(395,11953940565911115702276),(406,954875284611965060),(407,1026932878649892996),(408,626468994877572400713564594212),(410,1359925),(413,8560329672983143260247),(415,8486403092796035375156),(416,6308945939),(417,12027664488512367419398),(418,12027736546106405347334),(419,54168272145859904448755603852866207750),(420,12027736550504854511622),(421,8781713154505847472297),(430,963883583378350214),(431,1035941177416278150),(432,1035945575865442438),(442,76473819184912146277613718),(444,12080816263),(445,92915444146229),(446,8449613206687674122437),(447,2787925302296982284059550938786404027631575174),(448,69823804988457783964074153),(455,981901280825409620),(457,6510256210),(459,1040424431178752087),(460,15053020595190753755202),(462,923326993851793540),(464,554003234286264358),(465,932334193106534532),(467,8043748802220925706402),(468,986377388634980484),(469,3173168779738751606804),(470,122609976574115),(473,574469467639149535459931775058),(475,53332018831433),(478,1099005318040944813),(480,57181517684783),(482,13221240917),(483,9002984002601856114836),(490,3837386685927398170694),(493,8523210793),(494,6510256181),(495,1035942826683719814),(496,882804489857040436),(502,9408879922918737887377),(505,139103723774005),(509,16711581748),(510,262472305868950137102397882384),(512,8560302678328783478946),(514,2150098844208105591415719610859524),(516,70125261608051102956265608),(519,1148557008368713909),(523,53332421550148),(533,981902380739747986),(542,9335115478367811158180),(543,2150183033803548788914180938383432),(548,990910679573102740),(552,574473699433001609407595872390),(554,118761685827679),(555,9335025397028340965538),(560,138551887306793),(564,69521167678161807784345734),(578,134152768102408),(585,17114234932),(586,52232909922324),(587,68916594038340008603680820),(588,69826370846779),(594,3837251556495415623687),(611,5132068673496698176017452230082748),(620,8449568153646822473861),(621,262472306053458114634320543810),(622,69822255232231323395088406),(623,311992929939422362203222278210),(627,1148538315932745878),(633,468429889603969032),(636,574474002033404904787401916582),(640,9335178535360335151292),(642,46734143561769),(645,7342632901535245418628),(647,15436906723),(649,8560262138234951729172),(650,16912670852),(653,1022421580360491158),(661,1062977070777794724),(664,1071984270166614182),(666,127558852591779),(672,486445391383535689),(673,4464607518428148318249),(674,67103316034376716025143304),(675,4899282964),(681,3557138452),(688,4706086069875033720009534223843460),(696,127008962560169),(705,387349704557953077),(706,1543667719),(711,1121530462063894697),(712,123616465476733269268643844),(713,1121522215793655977),(714,1040450275608535175),(716,1139548159108358307),(717,896320791397974151),(718,906210194384828244073138995238),(719,441403896880578610),(721,1044962122311188615),(723,200118431744044),(730,626467786025566774630070681732),(731,3557105669),(735,1139528365549494324),(739,97868280283286),(743,123709958054101),(745,1144045712428351662),(749,139102583545977),(754,1121514519010779269),(761,262470492295739760873408970758),(762,3984965150914137202761),(763,4685968447862754230310),(775,628944875140655633598753669294),(787,16711843924),(791,623995532539951399431013286036),(792,9335034403677772824780),(793,1148557007630540963),(799,1144045712428294318),(802,1040457422299799716),(807,544994935452770340),(809,968382232652865668),(815,9408938487307757568178),(816,138555311251631),(817,101166210342935),(822,3911164657772029132820),(829,1751936540138848260),(830,5704687624),(831,14499438108649581494276),(832,1787965337157812228),(833,9187541525778134745284),(834,1751958533056086060),(835,1823994134176776196),(836,3318039),(837,1842008532686258180),(838,7748447747163028619411),(841,3318025),(842,139104864895072),(843,1148548762098712766),(845,3318029),(846,74961370777932934717407352),(847,3318031),(848,8523595835),(849,127558852821167),(850,139104663568468),(851,33551602663459632861003820),(852,1121523315104096440),(855,3252517),(856,9261238420729274294334),(858,3350821),(859,972894631259168916),(861,3252519),(862,16979878008),(865,1769972931565568044),(867,1783483730447679532),(868,3911124121526622322708),(869,1819512527466643500),(871,136903425769556),(874,88859885128367218314510342),(875,14352044320389790793794),(876,14499618272979467206722),(877,14942340130748496445506),(879,5838635027),(880,1139533859148005463),(881,1044962120633180246),(883,122060220809414),(885,3318085),(888,3252551),(889,3318087),(893,14610298737421724516418),(894,17114628196),(895,3318097),(896,1130504671607119966),(897,16443154516),(899,1040457422434017446),(900,80273342496875),(901,999917329072046230),(902,7859209291242790887558),(903,756685010740740136),(904,1026900988382969956),(906,900800198816596040),(907,139103724937380),(911,954843394345042004),(914,138548264091780),(915,1143994578694602878),(916,963850593599782998),(917,1035908187637710950),(918,1008886589873487968),(919,70126220951326327857004706),(920,1040435979876663446),(921,92368641007625),(923,127007083225174),(924,1144024264970936340),(929,1062977070777933987),(933,1121517267924459668),(935,136901949825159),(937,1071984270167023791),(938,810728206269186100),(939,139103590449315),(940,50583239294995),(941,1121518367436087446),(943,123709488177287),(945,1031448024021803144),(946,125908377215139),(947,544992186539229222),(949,544996034964398118),(950,4056969713236549262495811879231496),(951,1099005867796832419),(952,1819524075560075308),(953,8449622216635707965641),(954,14429741119),(955,9335169515514951745656),(956,1819524075560075305),(958,1031442526463713481),(960,468429892288651341),(964,6510190665),(972,468396903785209861),(977,1026930674324283433),(985,1148544912062988454),(992,9335169512216416821368),(994,1117012568181407864),(996,8449622214435878797445),(998,1044962122311188649),(1000,807170154911494033511581073480),(1001,140202162405542),(1002,1824004582758588422),(1004,8117540287063797563573),(1006,1116972980930379896),(1008,4949452701291341344343970848227336),(1010,8117553797861740028052),(1014,5704810549),(1016,463926293466570793),(1017,626471413061253009550160543838),(1026,1135006623040979070),(1034,53332488593477),(1041,1010191112170163812991679184962),(1045,9335047913926496157736),(1047,722988418703555085364703068164),(1057,8560329676284295921814),(1061,2109623158496576760461501847879684),(1065,1076479072627450006),(1066,104465954152598),(1067,51682885672982),(1068,69825297276990),(1069,455593370328782586904215863359),(1070,51682885394454),(1071,7969952822025367494789),(1074,14631198875),(1075,9334935305786890158132),(1076,130306355789908),(1077,468430992873914404),(1078,495453140528439366),(1081,64987179143083960426365063),(1082,140200081932438),(1083,140200082030742),(1084,9335151505515361149124),(1086,8523368657784919367830),(1088,138553499295951),(1091,70126147164368727669645445),(1092,999917878962102407),(1093,8486529217774857560160),(1094,8560320698775009263749),(1095,5838807047),(1096,16712114228),(1098,262470492037476332793191841836),(1099,1148549309102653602),(1101,9002970478057333629075),(1102,972895731106103391),(1103,7933005284632488460420),(1105,972895731106521223),(1107,1071984270166769833),(1109,47834460618772),(1110,69825498669118),(1112,9335052421375286984858),(1114,136901815607460),(1115,572010484829044787),(1116,121504558489687),(1119,1071986469257216049),(1120,1026920227353051177),(1121,9003029042996780351666),(1123,70125667436419618410561556),(1124,1071984268623085677),(1125,8560320698775009566884),(1126,9003029041896664555698),(1128,8560262144832491298952),(1129,1121530463204868277),(1130,53332622778385),(1132,572010484829143110),(1133,274854729019115366590001463342),(1135,75869282704328803736100958),(1137,1076464776895651990),(1139,1139514621721690274),(1140,222108462850094),(1141,1026935627428962436),(1144,118209849475238),(1145,262473514794756239832910438404),(1146,136901345706132),(1148,8560320698774204096645),(1149,4899381289),(1150,463926291520200745),(1151,81919790981188),(1152,3984965149814021595204),(1154,13221855373),(1155,1564732),(1157,1139538264443338916),(1158,9335151503865624019122),(1159,1139537160501665897),(1160,1139536613296603300),(1162,9003056068993060806852),(1163,1148555905367113890),(1164,434184),(1165,120411020517526),(1166,1237000),(1169,454914145604149268),(1170,454903699237011497),(1172,3837377677628094857224),(1173,124807321944214),(1174,2751643665),(1175,9003029041897000100018),(1176,1098981675520925860),(1177,8412616116498780954676),(1178,4686022489958167199788),(1179,1237012),(1181,1139534415213011140),(1182,32989308690452),(1183,17047691390),(1186,2039934),(1187,1122324),(1188,981897982156275784),(1189,382843355278901268),(1190,8412616116501197168692),(1191,222655533981702),(1192,1031444175731146949),(1193,127008761307337),(1194,981897982156251301),(1196,6510256196),(1198,6510329941),(1199,138550545391624),(1201,8560329674632410701911),(1204,29139474219027),(1205,1148555359906652350),(1206,140203706245310),(1207,1819512527466668073),(1208,1126004373065261210),(1210,696342),(1211,47834460635158),(1212,1126034062429560979),(1214,507963),(1215,1121523864859910328),(1217,1035937876733272169),(1220,76171329507118304313360532),(1221,4685936917166730846270),(1223,139654687866976),(1224,9002984003701568995476),(1225,1135032463845695593),(1226,1121523864994226360),(1227,1121530462131003576),(1228,1044962122512515238),(1232,118761685827731),(1233,108312969494662),(1234,109413756452999),(1235,269900248446815801249853095980),(1237,8560302678878136598664),(1239,9187577554024458166456),(1240,9002857885867424759941),(1241,69823804758733514997424190),(1242,9335061429123894853728),(1243,139099496185896),(1245,1035937873579024425),(1247,127008962560166),(1248,1040432680938946695),(1249,138551150108844),(1251,101167217893526),(1252,1099008066954502340),(1254,4949472509843348838667799039115412),(1255,9003029036947452944562),(1256,968391031363379333),(1258,468430988847120391),(1259,30225949719762040749342724),(1261,14228299911),(1262,8486358059002610696360),(1263,9003056068993060806857),(1265,9261364533069014925476),(1266,1135032463845400645),(1267,9408965508355497230498),(1268,140203236540585),(1269,2069045966237253913933491984211972),(1270,9002979499001624690836),(1272,9224471041622993944754),(1274,696328),(1277,8560329705972452130978),(1278,4685972948162437439538),(1279,335877),(1280,5839044627),(1282,3173137230899041058820),(1283,1040443),(1286,8523620443),(1287,69825498669141),(1288,4501460462632102674469),(1291,2576128491365168170659189658861612),(1292,17114792056),(1295,9298118379386046660742),(1297,1139528917520589001),(1298,1117015317564457080),(1301,1117009263874285661),(1303,8191129076934129139854),(1305,50583642480708),(1306,1040449725718405270),(1307,1117010915222388856),(1308,69827176046639),(1309,14227832899),(1311,4021795574921199894572),(1312,1040453574143418569),(1313,1220616),(1314,1099008066954502308),(1315,1098981675319459988),(1316,138553096519884),(1317,5704589329),(1318,4021795576570601553969),(1320,1035947774888738918),(1321,262470492148165809933201719312),(1322,8523368657784785150088),(1323,1117012568382709880),(1325,8523364146487770620040),(1328,73752592523266994969583764),(1329,544758000333999643855835906182),(1330,490934144717955118),(1331,140200082030758),(1332,10773348927599706152964),(1336,1548350),(1337,32038858743756181790359570),(1338,138552894742660),(1339,6510313551),(1340,468430992873758767),(1341,5704589317),(1342,5839069191),(1343,262473817100029646078455365636),(1344,1099004218327802025),(1345,468430992672825423),(1346,119688342092277903646072898),(1347,125907236135081),(1348,69825498636367),(1349,138553432137854),(1350,486445941273698372),(1352,7969961822620572418068),(1353,262470492037476332790708486148),(1354,118210252128422),(1355,127005539819670),(1356,1819512527668027438),(1357,138550545391637),(1358,69826371084375),(1360,8523702366),(1361,8781713156154645151889),(1362,1098979476296089748),(1364,4464566973385440542788),(1367,1022438075987951764),(1368,9003002018100078477460),(1369,5704589319),(1371,122408425186410819356295234),(1372,119688342092277903713206338),(1373,53332622827593),(1375,6510329933),(1376,140202162454706),(1380,70126220933327874010955926),(1383,70125667467949770584162437),(1384,972895731106570441),(1386,8560262142083443769477),(1387,140202162454709),(1389,16711860310),(1390,468427692862677060),(1392,9298194932881251147846),(1395,1121530462131003561),(1397,44535120437268),(1398,262463237744553761983627837444),(1403,122608969900183),(1404,1035950524204638342),(1405,9187451443338951557268),(1406,1040450275608436883),(1409,569517707998579934010404946054),(1410,9335083944373252595860),(1411,1135017066924613713),(1413,9003056068993060610221),(1414,9187550532977523703905),(1415,1139536614974202025),(1416,972895731307823254),(1417,57430765635211376213024841),(1419,628944875140655635248625090734),(1420,75264192600710592740270276),(1421,1071984268623061157),(1422,32038674249289998237229062),(1423,1008926177124515936),(1424,972895731307823239),(1425,139104864944248),(1426,5704802357),(1428,9224471042172816867506),(1429,9003002018649834406021),(1430,9187469459386929922181),(1431,5704851497),(1432,1139531116745236676),(1433,122060287959187),(1434,138001461330070),(1435,9408884439714182586569),(1436,8560118009301034123397),(1437,69825498636355),(1439,4464440867097980248072),(1441,70126147096801536703266948),(1442,8449581680390569533588),(1444,14227628085),(1445,4899110929),(1446,972895731106570390),(1447,12685050031),(1449,4161085457),(1450,999917878962176135),(1452,999917878962151559),(1453,1040453574143393927),(1454,4949482416688578056024804088381572),(1456,8191322758109539254407),(1457,9002997515050206584980),(1458,1117002666804060180),(1459,1040457422433755271),(1460,2751627281),(1461,109959283499049),(1462,8449581680389965119635),(1463,70125372288514438923477063),(1464,119687567288493311217205314),(1466,1062977070777794597),(1467,17114595424),(1469,434198),(1470,9003056068993060544676),(1472,1139538264443338948),(1473,8560226109437932765193),(1476,1040432680939102358),(1478,9335178535360133562461),(1479,1031425481885646996),(1481,127005741096983),(1482,60755385385630143480086664),(1485,125906699329705),(1486,12819202210),(1487,88859885128368867581952006),(1488,1319612968828518444),(1489,1026930677478531177),(1492,1126034062429536437),(1495,98966181159044),(1496,9224371956933029675195),(1497,9371981942711529709673),(1500,65894242622850078675615876),(1502,4685950429614880342057),(1504,17614096561584327188257083266009473030),(1507,368681),(1508,368657),(1511,468429889603969029),(1517,6510305367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1edc30c84c51561 0x47402983710606 0x38c052868100de 0x1ec43d080d901b6) (w 0x1eac10e84790f4a 0x4e423d87b508ee 0x47a049c02b075e 0x1ec43d08ab90216)) (q (w 0x11dc3d584790f4a 0x4c601583af0272 0x4c411ec10b1509 0x11e43d287b10f42) (w 0x4e423b87ab023e 0x1e8405241318126 0xebc23c87a50f62 0x4e423b87ab0056))) (q (q (w 0xd7c1bc8ab0814b 0xe6c23c80cd064a 0x1eb43db84c50c32 0x1ed410e87af173e) (w 0x336199813908f6 0x3341ad830f0ea9 0x1aec08c81010dce 0x1bc09880bf014a)) (q (w 0x1d442a38785023e 0x4e423c87a5083e 0x1512015c0930056 0xac39a807b07f2) (w 0x87423c87a5083e 0x11ec3da84770f56 0x290c558402b8272 0x6da03dc30306d6)))) (q (q (q (w 0x22b417682e90db6 0x29636d88e88127 0x2544295851b0a4d 0x1ec10140cd8b02) (w 0x18642d780cd0f5a 0xbbc4b787850f6e 0x13a436d8a17014a 0xb4435084a909da)) (q (w 0xebc1f8809305aa 0x11e43d28465045a 0x1eac10e802b0996 0x4e423d87b508ee) (w 0x1eac50687a10f62 0x1eac27d813908ee 0xac265813908ee 0x1eac01584cb09fa))) (q (q (w 0x2ac2015c13908ee 0x279a03dc61d0656 0x124c3dc4093912e 0x28d2066c02b014b) (w 0x2bb2098c3210ca6 0x4e62848a790096 0x10602083cb0659 0xf520dbc0e90cfd)) (q (w 0x814111420387a2 0x2bdc1494205855a 0x15dc0cb85310aa2 0x88e0898b88843b) (w 0xf32187c02f0625 0x1efa04cc3270132 0x168a193c7df0002 0x10a4461438586aa))))) (q (q (q (q (w 0x187c2868b0a8723 0x10a446643958ade 0x254c3518a4903e2 0xa14346439b8efe) (w 0xe6a1e1c25504f2 0x1c9430f82550b56 0x15bc286838511f2 0x8ac1494395872a)) (q (w 0xd72115c19d0ea6 0xf941cdc02313be 0x6c30f850d0a9e 0x9e21e6c429084e) (w 0x9e612a82ad0506 0xcb4156c9530045 0x9b429685290792 0x187c28680d510aa))) (q (q (w 0x109c2118603002a 0x1532069c42901a6 0x33c0698279079a 0xe6a067c61f0a1a) (w 0x153414983e5021a 0xac431e801b0a9e 0x143412a80cf0c1a 0xf2415640d38c3e)) (q (w 0x9bc0a7852d0a52 0xf0c07a80c910aa 0xabc31e82b101a6 0x1434067860d0566) (w 0x7c2067c61f04aa 0x187c286819d1616 0x2df2069c0cf0042 0x8ac14781f104de)))) (q (q (q (w 0x8430f82550192 0x35628680d3019e 0x5e4294820f04f9 0x354397820f8c3e) (w 0x143401080cf01a6 0x10ac4e740cf84aa 0x16b41d2827d03e2 0x23e4294835d029e)) (q (w 0x34e30f801302f6 0x3563bf81510e2d 0x54c0cf80d305f9 0x14342a6854b0ea6) (w 0xbea069c0cf04aa 0x14b4022814f070a 0x9542868179041e 0x149a0a7c0cf0c3e))) (q (q (w 0xe7c196820f8baa 0xa4c158860d0856 0xe140cf854f00c6 0x33c30f82550a1a) (w 0xbec107427981a6 0x33c30f850d04f2 0x9e60a781f101a6 0x9e40bd85d50a51)) (q (w 0x9e6069861f0a1a 0x18c17e88f906b9 0x6742e8822b0a9e 0x33c12a850d04f2) (w 0x59a069c0d501a6 0x187c58541678eca 0x254448a801e8457 0xa4c158860d0842)))))) (q (q (q (q (q (w 0x9542a4835d00c6 0x1a8c11581f10c3e 0x171406981670a1a 0x14b444682fa8457) (w 0x9e44d1820e84f3 0x1434115854f033e 0x34c0b380cf0c3e 0xbf40bd82788457)) (q (w 0x14342a6854b033e 0x34c0b380cf0c3e 0x149c2d4839482cf 0x34c0b3822b063e) (w 0x152a069c61f0a1a 0x268c17e85270baa 0x1434067827902f6 0x1f459f41678c3e))) (q (q (w 0x1d0c2ea854c8457 0x59e286816702a6 0x6213cc35b0b45 0x83c17d83290b8a) (w 0x6740a781f1125e 0x9542a7854b0a6a 0x9e40b380cf0c3e 0x27ea107c50d01a6)) (q (w 0x14b41948019125e 0x9540a782fd02f6 0x9e40b380cf0c3e 0x34c10783570a1a) (w 0x5443b78b5c829f 0x83c1a8814f002e 0x1434069827902ce 0x109448640d38c3e)))) (q (q (q (w 0x34e2b580d2829f 0x187c0bc82c704f9 0x83e4a8852682cf 0x1e9c3da80110f51) (w 0x83e30e820e855b 0xabe4038005102d 0xca621083790899 0x2bea184c3091201)) (q (w 0x23c01c8b0d0c0e 0xe0c1c484110bae 0xef2047c4830aea 0x1a02196c61d063e) (w 0xc21cac9ff111e 0x10f2018c6010c76 0x5441cdc5a90afe 0x19ac3bf415782ae))) (q (q (w 0xef630e8b28873f 0x19ec3ea841903d1 0x1bc03b86ad0d66 0x62e0c5853e8787) (w 0x226a1e6c4c11369 0x13942e743d58c42 0x13e0a1804e87b3 0x1a9a0a1c5631251)) (q (w 0xf2430743e38b2e 0x5762ad815c8793 0x51a1f4c0dd12d1 0x155c025414780fa) (w 0x49617981248097 0x20f209cc5570271 0x20ca179c7f70aba 0x210a1fbc83d0aae))))) (q (q (q (q (w 0x25dc1818101150e 0x65c00885551156 0x143bf85710666 0x34618d80d087f3) (w 0x20f2214c00510a1 0xbc4eb442b8abe 0x47c08181050772 0x39c08c8433086a)) (q (w 0xee62888363082a 0x10f606c800f1535 0x2e0a1cfc39f05b5 0x1554455811b0606) (w 0x46e4bb83330022 0xee400283f70021 0x20cc2b2879c889b 0xee40088005091b))) (q (q (w 0x1edc5c9811a8773 0x65c00280e7066a 0x46e1dc844d081a 0xee6002843d07f1) (w 0xfe63fb85690f39 0x1e1221ec0d30f49 0x113621e856901a6 0x1408d83b907f1)) (q (w 0x4400289930022 0x1417943b98236 0x46e008811b0772 0x1ffa1dcc1e51385) (w 0x12ee4078493800a 0x2002261c1f50a31 0x7c226bc0050002 0x45414944e19502)))) (q (q (q (w 0x182412d84e089c7 0x1e74000878c89c3 0x86c10f853e8a47 0xdcc01f83708437) (w 0x39c2a387f6807f 0xdce48c87b6843f 0x762234c9a508d1 0x12e43b9452d89ea)) (q (w 0xe0427c44b98842 0x46c4264381832e 0x2dc41d944f98a5a 0xbc25886810fee) (w 0x40c082806906da 0xc0c08c811f0866 0x10543ef88451156 0x114c21684870aaa))) (q (q (w 0x13e4413884d0022 0xf442558a92805f 0x13f442b84fb00a6 0x1f7c4228459157e) (w 0x3ac27c8827082a 0x25dc1b489ea86db 0x10540f68591023a 0x134426688230022)) (q (w 0xbc07580df06da 0x209c20a87df108a 0x23ca017c84d09f2 0xc6c20443698762) (w 0x13e427d882686db 0xbc4a284d30966 0x5f21d9c4f9104e 0xcb4322808901a6))))))) (q (q (q (q (q (q (w 0x157c41e83f9091a 0xa041de44098f3a 0x4045ce88430e62 0x52424e80e50232) (w 0x34c3db817d0086 0xe1c1a68a490842 0xc7c19680d10812 0x15543bf861d0c8a)) (q (w 0x10442af883d091a 0x1b9a204c79d07f2 0xdb4524842509d2 0x257a20ac0fd06a2) (w 0x20c0448725019e 0xbc40c841500d2 0x155431184091012 0x1e742af883d07f2))) (q (q (w 0x10841de402f891a 0x7c4524825b0c7a 0x14343bf86a312a6 0x20e30e80d1065a) (w 0x20240698a9b16d1 0x20f401787470106 0x155424683f90abe 0x216c4c5402f8f3a)) (q (w 0xa3a044c33909a6 0x155c54640cf84aa 0x23459787a481a3 0x3343d343f98f6e) (w 0x2343db40cd87f2 0x1eda204c7a507f3 0x15e458c44158b7e 0x1ae123806a890f)))) (q (q (q (w 0x232a070c61101c1 0x91e3038b430076 0x1eda246c4d11575 0x187452240b38166) (w 0x27fc44781fc899b 0xfbc464851689f3 0x44c42182451552 0x65c2a685070ea2)) (q (w 0x1ed44a687a50666 0x229c1a8893307f6 0xac3d385110aee 0x139424584708a5b) (w 0x153c56486070a6b 0x1ed43d281430666 0xc1a2a2c7a707f6 0x17c432c81e90faa))) (q (q (w 0x24cc0f7454b8bd6 0x1bc1e1854b129a 0xfe43d2854500ee 0x16e4089884303e6) (w 0x1ec43a885110a5a 0x68c01587a70f42 0xfec3da8577032e 0x183430b87b68a5b)) (q (w 0x43412e82930562 0x5c43aa81f1084e 0x1382158c75102ee 0x1c5c3db44e18bfe) (w 0x2d9c0ef82b10a8b 0x15dc29687ad0a1a 0x1ee405987a9032e 0xdc418183e083bf))))) (q (q (q (q (w 0x1e94226833300fa 0x1ed429987071332 0x1eb42b583fb0f0a 0x19d424589a08563) (w 0x23443387171346 0x15ac13c853307f6 0x15243db87ad0a1a 0x2cc3d4802b0562)) (q (w 0x1512158c1df0f72 0x15340c281b102b2 0x1e94226807d0ad6 0x1eb428682b10296) (w 0x1e143da80b30f52 0xd220a5c3fb03be 0x105c37d86f1037a 0x24d20dec78107a2))) (q (q (w 0x2d4a158c62d091e 0xac436d83fd060e 0xc245198a3e8563 0x1e040de84f30562) (w 0x125c03e892507a2 0x1edc04687a51266 0x1e140a585110aca 0x1ea401587a703be)) (q (w 0x14cc3d087b10166 0x2ce1fd87b50f72 0x2cc12e81090545 0xd543d9414b832e) (w 0x2e520dec1970166 0x6f43aa816f0116 0x65c3a881e70296 0xccc22f87a88297)))) (q (q (q (w 0x279c45384cb08d6 0xc4414981010062 0x52c16d81970af6 0x2cc2e180b30ea2) (w 0xf0c2f881ee8063 0x52e08f81e900ee 0x1804170821d0ccd 0x2cc01889e90b86)) (q (w 0xfec20a87b48063 0x33606687848167 0x6f623a85490ccd 0xc601880cd0165) (w 0xcfa059c0410421 0xfec3da803107f2 0x77e0b589d4819b 0x7ba0f3c5ad0695))) (q (q (w 0x142415281430786 0x68c0f387ad1266 0x1e941fd87b50f42 0x1eac33a87b68287) (w 0x182c14e846883cf 0x11bc26580a883d3 0x1e843d2848b076e 0xfec50784f5085a)) (q (w 0x18fc0a181e8843b 0x192c22a81990666 0xedc35885fd0152 0x16c43d2848b043a) (w 0x8c415c87b7011a 0x2e7417682e903e6 0x1e843a882d105ba 0x10b406682ad0226)))))) (q (q (q (q (q (w 0x79c50784f50c9a 0x2941fd80310f5e 0x50e20983928153 0x7dc3db808d043a) (w 0xab408982ed05d2 0x1ebc0f3842d019a 0x66605283fb0062 0xa3414e81b903c1)) (q (w 0x6e630586070526 0x6e423784cb12b9 0x1e9424585f50f5a 0x1ebc3db8a65011a) (w 0x33415681130062 0x79c27a83fb085a 0x66416a82d30152 0x17fc3254199814a))) (q (q (w 0xa4c59a84a90373 0x8b405c84fb0b5e 0x11bc2388b4d0996 0x50c04681130062) (w 0xab43db808d0916 0x13d41fd842d019a 0xbbc15c80a903ce 0xedc20440318332)) (q (w 0x1052018c1e70062 0x1ed401887a70056 0x14fa015c0a507f6 0xbb4018c2150432) (w 0xf9c02f408d8436 0x29607a8a1e80bf 0x124a054c4b31011 0x2c3ed40cd8002)))) (q (q (q (w 0x50e166802a8017 0x20220ccc6f30685 0x23f20f3c8190766 0xd3c1c141e98606) (w 0x86e1e984fe83ef 0x115a10eca770cd9 0x13b4373422d88f2 0x15d41a88ad4854b)) (q (w 0x206c08d880a855b 0xb361818b748563 0x43432982fd0705 0x187455842dd822a) (w 0xc461d384748613 0x203219fc4d71021 0x12cc10e43498dc2 0x336066880e8697))) (q (q (w 0x193c43583bb061d 0xd3e031813e861f 0x1a1c1ed8a990ef1 0x151c07480dd0727) (w 0x202423d881914fa 0xf0e42287df0a0a 0x79c17d847f15f9 0x15b42868083070a)) (q (w 0x14a4023846101aa 0x2c342ea86830c22 0x34c015856d0a1a 0x13841c040478f3a) (w 0x1764023829901c2 0x15b43518b0d01aa 0x2032023c6730a1a 0x19cc0ec4083800a))))) (q (q (q (q (w 0x1f9a023c04701ab 0x43c4e040e18382 0xe0612a82970383 0xe161ab84ed08e9) (w 0x1fea1e8c8c10055 0xb540b240e181c2 0xf0c01543e185d2 0x176459c82fc8787)) (q (w 0x15cc58687cd04f2 0xfe614c82a101aa 0xcea18ec31d090d 0xfe21fdc573033e) (w 0xdca111c2230c12 0x1fdc02388c100fa 0x88a1b9c0d50ce6 0xdcc3ce8299032e))) (q (q (w 0x88e339877f1032 0x4b21b9c0d5072e 0x294552817f0202 0x11c29982550702) (w 0xdcc06a87df09a6 0x88c22981e70c26 0x18a41e186730fee 0x79c30983730f3a)) (q (w 0x1fdc111857308a6 0x3a4425412d8ce6 0xac0af83e90a8e 0x159c53e812d052e) (w 0x1fdc1b9879d00fa 0x11c29988330fbe 0x79a096c2230ce6 0x19cc09682970d52)))) (q (q (q (w 0x5fe0968297135e 0x1e452a84110e8d 0x19cc3ce867d00d2 0xac096858f08fe) (w 0xc7417f422382fe 0x2c3413c838f0bae 0x246c239860709da 0x2684111811310fa)) (q (w 0x114c23f83510e6e 0x19cc06a857303ce 0x4c40474223825a 0x114c1a885950e6e) (w 0x25fc14c848301aa 0x4b41118adb0ae6 0xc7606a83fb04f3 0x35413c85730675))) (q (q (w 0xadc10881f08677 0x26e06582cb0136 0x8c04d8b6301ad 0x100c20885e70bba) (w 0x2d8c317409b8846 0xbec21184f501ae 0xc7414c808f0642 0x54c4bf82850502)) (q (w 0x35419d82690ce6 0x4b411184830ae6 0x26c1c580691486 0xc640c082fb11be) (w 0xa14140808f0642 0x54c0ce82690506 0x19cc023831d0676 0x25fc14c848302fe)))))))) (q (q (q (q (q (q (q (w 0x134c09685730446 0x21f2023c27901aa 0x1cdc16e408f85ba 0x79c229887d055a) (w 0x184c3128b0d0bae 0x4b402385fb0bfa 0x11e33980d50ae6 0x251204dc61511a5)) (q (w 0x11ec2234047808e 0x1ff206bc613083e 0xd341f640838106 0xef4135864a825b) (w 0x5fe31a84bd0842 0x60600f80191771 0x95a0cec4e9163d 0x58e203831b02c6))) (q (q (w 0x12f430c837f0895 0x13a45d842238c6a 0x26c40154269884a 0xf1c530848884d7) (w 0x12cc40a86c884f3 0xa063cb80e712b2 0xa0e4c180fd1745 0xba4176803111d1)) (q (w 0xfc117812a8063 0x484014876703d6 0x50447481850342 0xc416882d501e6) (w 0x1b5c36d86fb0dca 0x1e5c3c38789141a 0x1e541e783a50c46 0xd5c1ac83e70053)))) (q (q (q (w 0x13b408986e70666 0xeaa090c41f085a 0x1c3401582858582 0xa140f742ad81b2) (w 0x1c3c2f5807b0f26 0x1c6c3cf80bf024e 0x2a4c33586b50d16 0x1bc27b83990db2)) (q (w 0xdc41b78add00ee 0x1e1c1568ab10606 0x12a4299874d0f2e 0xd6c2298333060a) (w 0x1ee3ce8619095a 0x1ee03d84b30f19 0x1e3c142c0110a45 0x1ee023879b00f6))) (q (q (w 0x1e4a15bc2c10b05 0xc0c52681f50a3a 0x133c55b830701a6 0x19ac415879f1562) (w 0x1e1c17782e90f3a 0xdc20fac6210f2e 0x2ae418189a3045e 0x19ac415879f1562)) (q (w 0x1e1c15c879d148e 0xfd427d83330f2e 0x1e34310835b06ae 0x1ec27f83f10502) (w 0xadc01582ad03ea 0x1e1c229835706b6 0x1e341fa84fb0e9a 0x1ec27f83f10502))))) (q (q (q (q (w 0x7d4291878e83eb 0x1ec27f83f10502 0xc203dc0470f36 0x1e2436d84df0caa) (w 0x256457584fe83eb 0xc2117c4b301ce 0xb84168879f156e 0x119c386806501e6)) (q (w 0x13fc25487d91562 0x188c3a6879706d6 0x1e24199807b0f2a 0x1e1c15b802b0c36) (w 0x8bc3c6841f0f3a 0xab618182850f1e 0x20ac3cf83590051 0x3640808ab10cd6))) (q (q (w 0xc0c156811f023a 0xd8c03d805f0666 0xac30d84cb0f1e 0x1e743c38285056e) (w 0x62a014c22f0f1a 0x2adc0fa86bf011a 0x1bc335879f099e 0x1e24014837115ba)) (q (w 0x1ec3ca87970f0e 0xa6142879d0666 0x40407981210171 0xc408c879f05a2) (w 0x1e3436d8a930cd6 0x1e5c3c3895d095a 0x1e5431183630666 0xa143c7879d00f6)))) (q (q (q (w 0x13f41f884fb157e 0x1ee03780770052 0x10bc3c686191561 0xdc408f830301b2) (w 0xa427d84a900f6 0xccc3ce82850f1e 0x16a44a889c88053 0x13b4172407b8c3a)) (q (w 0x2e612c802a811b 0x9da0c5c5f913c5 0x4401422f8c3a 0x3942a94259908a) (w 0x73c13781d284ef 0x5b60b6802a850b 0xaa13dc27b0055 0xa5c01542ad90aa))) (q (q (w 0x9f613e802a852f 0x3e213ac2750055 0x3d401540f984be 0x3de07b802a81eb) (w 0xaa137c26f0055 0x188401542dd8c36 0xc7630f802a860b 0xaa0b9c1730055)) (q (w 0x9540154295852a 0xb2612f82c884ab 0xaa162c2c50055 0x5e4015417582ea) (w 0x5ee0bd802a82f3 0x5f214ec25f0539 0x97c0c1417d84be 0xb2e12f82ca8307)))))) (q (q (q (q (q (w 0xaa136c26d0055 0xb1c015427184e2 0xcee498802a858f 0xaa1a6c8b50055) (w 0x23d40154359954a 0xdbe4c4802a86b7 0xaa1b9c8e70055 0x1c0c015437f938e)) (q (w 0xe3e42f802a8703 0xaa1cbc74f0055 0x97c5a143ab95ae 0xf0e4e8802a877b) (w 0xaa007c00f0055 0x298c01543c7971e 0xfe6386802a87db 0xaa1fdc25f169d))) (q (q (w 0x2014015437586ea 0x48e091802a87fb 0x16d2204cb9b0055 0x23e4015441584be) (w 0x1096587802a882f 0x2eba217c4850055 0x1f64015444d84be 0x115e5d4802a88ab)) (q (w 0xaa100c2010055 0x1f9401543d587aa 0x103e207802a88bf 0xaa069c0d30055) (w 0x97c194416782ce 0xde612f83788653 0xaa233c4d90055 0x97c12340cf819e)))) (q (q (q (w 0x26e04d802a848f 0x1582052c0a50055 0x5fc015425f84be 0xae142802a82ff) (w 0xa1640380471001 0x1ca2234c49509b5 0x2042084c10f0212 0x285a087c285000a)) (q (w 0x36c36f4285957e 0x11ac3ed839488d7 0x95c186801888d7 0x11c623e87c90076) (w 0x20620fcc1f90985 0x2024242c82707b2 0xece00283b2890f 0x149a244c0d307a1))) (q (q (w 0x123e18d85ab0afe 0x14aa105c20b02f9 0xa42249c58702ea 0x16a41074497973a) (w 0x2462261c4c9050e 0x15fc18f838900d2 0x288c59884c28713 0x135e3be857f063e)) (q (w 0x15fc18f80e5118d 0x13041a444d98952 0x4ea260c4d9104e 0x8c17e413b8a06) (w 0x143432289530076 0x32409d44db8eca 0x1d9417e8b6d0196 0x136c1b083e715f2))))) (q (q (q (q (w 0x13043b184b9097e 0x91c5a244bf8712 0x91e18f808b0072 0x15fc2608763097e) (w 0x7160e2817c897f 0x12fc1ec84d7104d 0x177429544bf89b2 0xc7c01c8043071a)) (q (w 0x11ba260c0a70afe 0x107c05384c1089a 0x2d40b1817c814f 0x95c2bf866f0c52) (w 0x95c1c6803b109a 0x29c24d84c90556 0x18741ec835109ae 0x12fc1c4857f063e))) (q (q (w 0x2d625f884c814f 0x114458d81c50bd1 0xfcc52b804307ca 0x2cc458285a90eee) (w 0xe242bf831f016a 0x2d605384bf102e 0xbf422680cb0275 0x91c1f38881168a)) (q (w 0x114457c83610c0e 0x2d432289111196 0xe242bf831f0eca 0x19cc44040b5814e) (w 0x2d402383610cee 0x1322053c389014e 0x181c042848f0ec6 0xca45a28b0504be)))) (q (q (q (w 0x1874053801306f2 0x3e2053c57f063e 0x11243038423110e 0xc7c30e80a7088e) (w 0x100c16c40a78afe 0x108c0c083bd05fe 0x2d62bf831f0eca 0x32e00f840303ed)) (q (w 0xe0c22a840d0985 0xbf41ce83a305fe 0x29c100857f0eca 0x101c127413b863e) (w 0x181c1c740cb8196 0x32c09d4163882e 0x15fc0538163063e 0x1cfc5b487908197))) (q (q (w 0x36425c83ef09fe 0x93c20884a9168a 0x1d942bf81630752 0xc7c05384550402) (w 0xaa09dc0cb0842 0x19409d84930bc2 0x58c1d4824f00b6 0x10845a282010eca)) (q (w 0xc7c2bf80a70196 0x10845a280d90a26 0xae18f857f0196 0x3643a38b690f39) (w 0x12a42108149014f 0x32e1f7841109fe 0xa1c465820b0a4d 0xc7c30e80cb04ce))))))) (q (q (q (q (q (q (w 0x32e20184070afe 0x4ee20184071491 0x32c09d80a708bd 0xfbc18f84ff0952) (w 0x290c0a440a78822 0x1cf43038079097a 0x4293878f001a 0xc7c30e80a70b52)) (q (w 0x104401584790afe 0x149a006c403080e 0x16a4488849302d2 0x29e2bf831f0c3a) (w 0x206405b85dd0925 0x144427f84a9014e 0xc7c00681a307de 0x602006c02b08f2))) (q (q (w 0x209a053c4230842 0x11e400680b78692 0x2da006c02b0902 0x2de015848108f2) (w 0xa4a065c5d512d5 0x4ee1c3805900ae 0x14aa0b1c0630b35 0x1a5a0b4c5ad02f2)) (q (w 0x108405a418189e2 0x24c1658970816b 0xb6c31c849b093e 0x7de24e84c8838b) (w 0xa1c2e484f113cd 0x206445c8851038a 0x14ac2d6860108f2 0x1d9412b89111196)))) (q (q (q (w 0xac05b857f063e 0x199414e89dc838b 0x71616781c48417 0x14ec0d785b9117d) (w 0x4245ce80f3030a 0x5ec3c785070abe 0x419f852702b2 0x3c33c85a91222)) (q (w 0x11e430e876501a6 0x110400684810906 0x15fc0e281690056 0x7dc22b40f3863e) (w 0xac21c84810c3a 0x16ac079866b038a 0x180406584c883ef 0x5a416d848103ee))) (q (q (w 0x714079866b0eca 0x16ac18f857f0056 0x132c5b781e28197 0xbc41e84fb0a2a) (w 0x149c295850702f6 0x12a430e88190196 0xc7c2bf816905b6 0x3c23c80d30eca)) (q (w 0x19ac05b81c50882 0x3e015800d01e6 0x5f4465829d1255 0xb8401584830afe) (w 0x14441bd866b0a2a 0x129c0948092805f 0x1a5a065c63909d6 0xe1c00c8af90b92))))) (q (q (q (q (w 0xe432282571196 0x32c01780130086 0x11e42bf831f0eca 0xac21d800f001a) (w 0x82c58d402f85c2 0x16b4293852b0c12 0x18740f28a87065a 0xac241857f063e)) (q (w 0xbc40c40cb801a 0x32c335802b08f2 0x32e0b1813a805f 0x206419988b704c9) (w 0x71c0dd849681e7 0x3406480f3070e 0x564015847901b2 0x10b401780370b52))) (q (q (w 0x149c2d6817d016e 0x15fc4658043063e 0xe1a094c7650c3a 0x1d9409482fd128e) (w 0x10c18f80d9001a 0xe1a094c57f1196 0x5f4094808501e6 0x10c01b85a90b5a)) (q (w 0x10b4465852702b2 0x342bf831f0c3a 0x11e401780d9016e 0xcc440c40f38056) (w 0xc7c0ac802b08f2 0x4a6079851f001e 0x40458d851b02f9 0x196c42e85b905a2)))) (q (q (q (w 0x17bc09484d30cae 0x364006857f04ca 0xdc021815901e6 0x10e05b842d005e) (w 0x2a2455f8bc109f9 0x134c1a08a0d023e 0x32e5ce80ca8253 0xbdc094413b8602)) (q (w 0x2114428883d09a6 0x2c06c83631032 0x3cc28680431222 0x120c23c831f005e) (w 0x2062017c0b70056 0xf944f3803711b2 0xec1c3833315f2 0x16a42d689530026))) (q (q (w 0x180c20980a7016a 0x5244658527091e 0x1d94216802f155e 0x11e42bf831f0c3a) (w 0x3c05b800d0056 0x108c06582fe805f 0x1d945578149082e 0x15fc0b4800f001a)) (q (w 0x3e0178255063e 0x9bc5ce89370559 0xc7c2bf81690eca 0x10e017800f01b2) (w 0x3dc021813b1195 0x5a412a800f01ea 0xc7c3b2800d005e 0xa6c427400d8afe)))))) (q (q (q (q (q (w 0x524138864a801f 0x19ac007402f8c3a 0x181c01784a9001f 0x16a448885270c02) (w 0x15fc18f861d109a 0x3440b8481104a 0xbe01584790906 0x205c240800f1049)) (q (w 0xac23c8483001a 0x120c006884d0952 0xcc4293400f8056 0xc7c30e884d0b52) (w 0xac241800d0afe 0x3e0ac800f005e 0x120c00689111099 0x3618f800f0056))) (q (q (w 0xb92007c3b30a45 0x260c5d18283045e 0xf64007878e8057 0xbe000879c801f) (w 0x1e3a021c4e90119 0xada015c02f0056 0x2363c5802f0f0e 0x2a12053c66b0f39)) (q (w 0x474373810b0996 0x2d63c387970052 0xac2d4817f0e2d 0x1e7430c8ba31306) (w 0x14c3f0402b811a 0x36c05a8117140a 0x20ac30c80d901c6 0xbc3c7841f0242)))) (q (q (q (w 0x1e2c053879f0056 0x1e743c3800f0f22 0x18dc0f981f0816b 0xdcc018864b060e) (w 0x19c0cf819b0f2a 0xd9c04c86db0e1e 0x102c2d780bf07e2 0x132c0218a0509fa)) (q (w 0x1a403b873300de 0x1e2437381130232 0x283441580b5023e 0x1e7c01580290242) (w 0x1d343cb808d014e 0xbc3c7841f0f0e 0x1e443c5879d0c32 0x1d34116400f801e))) (q (q (w 0xbc3c7800f0f3a 0x2c72007c79d136e 0xaec49e402980aa 0xc0c0ac894a8057) (w 0xbe07685270a52 0x1f42018c0a105d1 0x196436185eb0dde 0x8541d040438932)) (q (w 0x123c18840559472 0x185c30086030c6a 0xa04259821a811b 0x2864ae800f0f1a) (w 0x29e21b83b10d91 0x59205ac8ff04f9 0x2de17482ef042e 0x32e3f680e70295))))) (q (q (q (q (w 0x1e42071c6750f39 0x3c3c680e30142 0x2862b484a4801f 0x171a071c5b70725) (w 0x3a079c1150336 0x1440d41218812 0x1439e41299016 0x14c502413b8e76)) (q (w 0x38e4ea80e280a7 0xe083800300fd 0x3a0a4c1d5001d 0x164c007414b82ea) (w 0x5d62c5800e82cb 0x6720bec1d1001d 0x88c1d3419b89da 0x6761a9841f1446))) (q (q (w 0xba413b82170809 0x47c08c82ef0092 0x1b9a0ddc0e50582 0x62c32541c585fa) (w 0x7562c08b808317 0xf420fbc61710f1 0x19d43bf420b91fa 0x85e4858724842b)) (q (w 0x85a10ac21505f5 0x85e4d183010afa 0x1c7c10a83c50e59 0x133c35086848437) (w 0x88e2d38a3f0e26 0x88c1da83bf09fd 0xbc438483c11506 0x34443581ff0a12)))) (q (q (q (w 0x1c9c38883030e56 0x86c31982150e5a 0x34617d877f0e52 0x19644568a3911b5) (w 0x5841d7877505da 0x166438a832f0c56 0x1c2406885330e6e 0x18cc393830305e2)) (q (w 0x85439687290436 0x64a068c2fb0efe 0x3442aa890f0dc6 0x722068c2fb0efe) (w 0x5862aa81930dc6 0x64e309847b04e5 0xc0c0c9820b001d 0x1cac38882150e5a))) (q (q (w 0x3443bd821b008e 0x3a068c2fb0e52 0x439241938326 0x26a0ffc21b01a2) (w 0x1624241872b11fa 0xc0c0ff877b008e 0x8be10d871105f6 0x68c11780ad0e49)) (q (w 0x742056c0d10436 0x54c4d180690532 0x1dec056800f0b16 0x1caa0e8c2fb03fe) (w 0x7fc3bd80470eda 0x74606881d105f6 0x744117c48315cd 0x86c30980ad001e))))))))) (q (q (q (q (q (q (q (q (w 0x2b617d81ff0ef6 0x94c0e4866f0ef5 0x3a0e8c5550f06 0x156c3ae81ff845e) (w 0x11c309872b0ab2 0xbec10d80ad0e22 0x15944b1800e845f 0x74411787dd0392)) (q (w 0x1c4406880ad0aaa 0x2b610a872d05f6 0xeb437340d1842e 0x3c20f822b0666) (w 0xc043bf81e10bb6 0x1c5419289a30606 0x2b417d821b0eca 0x23c2056c0d10fba))) (q (q (w 0x1cb41e88673053a 0x54c0aa84531276 0x3460568757001e 0x3440e4c5db0d79) (w 0x746597871481a3 0x56c2a983bb134d 0xf44105821d0fe2 0x1cac3ee86750e5a)) (q (w 0x39c0e887370ce6 0x3c068871f0766 0x1d5c38882f10e12 0xa4a068c725015a) (w 0x73c11882ed05a2 0x46408f810100d2 0x1d8430c89ec82b7 0x1cb20e8c0d901ce)))) (q (q (q (w 0x7440ad41e18cea 0x54c0a881550b1a 0x3fc111415b815a 0x14e426781f481ff) (w 0x145c1b5836509fa 0xf0454182eb01fe 0x73c2bb872b0a12 0x47c01280690492)) (q (w 0x5840a981511696 0x1c5433a872d08a6 0x56c33587270e12 0x1d5c38882f101a2) (w 0x9ea012c725015a 0x1d8430c80e5052a 0x55401280d901ce 0x1af439280d102a2))) (q (q (w 0x9639281c90e4a 0xea400086730f89 0x1c94012839d0746 0x151c0fb894881a3) (w 0x12a454840ff87a2 0xbf44c8845501b2 0x1cb401282ff0c32 0x1ca439280ad1276)) (q (w 0xbf423a415181a2 0x48c528415385fe 0xe6435a81ef0a12 0x13f425683f106d6) (w 0x1e240a984cb09f6 0x46408f810100ee 0x3c21287110ac6 0xbc4180870901fe))))) (q (q (q (q (w 0x1f741ce83a90746 0x24ec39680250ce6 0x11e438a8725015a 0x3fe068872902a2) (w 0x42c55c866b0e4d 0x132c0a98101023a 0x1c2427f83f509f6 0x1c5449d872d05e2)) (q (w 0x1ca406d815108f2 0x36422784a901a2 0xbfc392861901fe 0x1c9a07fc0ad004a) (w 0x1cac33580dd01c6 0x27240ac85550a8e 0x16a42978415001e 0xbc4180870903aa))) (q (q (w 0xb0405b4123815a 0x1c4408f81190092 0x186417887090246 0x2de39280ff01ca) (w 0x252423c80f91321 0x34439480ff016e 0xe8c39280ad0c32 0x2de012839d0752)) (q (w 0x34605b83dd0e3d 0x78207fc58d001d 0xc9a068c72501a2 0xecc12c41238766) (w 0x96010802482a3 0x2d620a9c63d04d1 0x44c084415589da 0x43e19f810e8213)))) (q (q (q (w 0x1520adc4e50335 0xb740bf40558432 0x2360ab808c82c3 0x3a025c5090095) (w 0x91400741578486 0x5be0b7800e82ff 0x3a0b6c16d001d 0x15dc007419b8b02)) (q (w 0x74614c800e8393 0x3a0eac249001d 0x21c00741e1847e 0x206040800e810f) (w 0x3a042c085001d 0xa54007417382e6 0x70e0e1800e83df 0x3a0c7c18f001d))) (q (q (w 0x65c00741918322 0x5c60b8800e832f 0x3a0bbc177001d 0x71c007408b8116) (w 0x6560ca800e838f 0x3a0e6c1cd001d 0x74c00741cb8396 0x3e0e7800e83a7)) (q (w 0x2420d0c1a30341 0x68c14e40918346 0x73e073834a8347 0xe8c1d481c50c61) (w 0x9417f839d016e 0x7bc38041c58e4a 0x132c0ad810907a2 0x183438f8005038a)))))) (q (q (q (q (q (w 0x2dc1d183a90c62 0x1c9c16e8255073a 0x9417f8301081e 0x1b9a0adc72501a2) (w 0x149c2be81090a6a 0xc040ad85a903ee 0xbf406882dd015a 0x18c438f800505fe)) (q (w 0xe7405b83a30752 0x492002c725004a 0x343fb402580fa 0x264c4cc82f2815b) (w 0x209c05484fe816f 0x2552068c3ef081a 0x17a41f5867909ce 0xe1c23e831b0a4a))) (q (q (w 0x188c00780d10716 0x138a068c00d03ce 0x5fc0f8825b173a 0x21443980d103c2) (w 0x20f40f3855f022a 0x2163bf8999001a 0x65c068c33503dd 0xd542a786090382)) (q (w 0x20cc1fb8565032e 0x6540cf842a824b 0x2141a981e682b7 0x2160ad8125001a) (w 0x3e0bf8171001d 0x18c02d81259086 0x264c17980b70ad2 0x1dfc0ad80850fee)))) (q (q (q (w 0x44c3bf812480c7 0x71c1508004810b 0xae4108403b8076 0x20241818041037e) (w 0x5fc2d684cd0a56 0x214089803b1086 0x14342a683e506ba 0xbcc05b856901a6)) (q (w 0xee3bf87f71326 0x14150867d03dd 0x79c40480690116 0x52c0be4041801a) (w 0x157c020833503de 0x340f38707107a 0x145414740418076 0x140c1825d03de))) (q (q (w 0x21143ef81ba810b 0x5b205bc173004e 0x159405b8085066a 0x732042c0411066) (w 0x104419856501a2 0xcd413a40b7810a 0xa2c14782050192 0x7c412d80d10efe)) (q (w 0x3263bf817f03c2 0x1c9404580d102f9 0xec04280b70192 0xee02088330aca) (w 0x25c0ab80870179 0x216182827c8083 0x394160814d0375 0xee031803a812f))))) (q (q (q (q (w 0x18e3ef8845012d 0x2de3ea87590d0d 0x2f623a837708dd 0x28dc295831b144a) (w 0x17a2064c52b0646 0x16ec43640d18336 0x5360bf8148824b 0x43a0abc6ed007d)) (q (w 0x43e22983f30002 0xa3c16886091365 0x65c26e81010522 0x5f600087e682b7) (w 0x60e0ca81150521 0x67e1e182010e59 0x128c30684450099 0x143c12e83a70942))) (q (q (w 0x4c405e872d1622 0x1da419083190ca6 0x2c42026c41f1146 0x5dc44640bd9606) (w 0x5de595844c8263 0x67a0ddc3d70685 0x2c84002404d809a 0x17941ad419f8a16)) (q (w 0x3402641bf81ee 0x2f2026c41f1146 0x8940d040bd883e 0x97408682a1051a) (w 0x5360ba814c8383 0x74a0e2c14b078d 0x116a0e3c1970392 0x7fa0fac45d07ae)))) (q (q (q (w 0xd7c18541f78c26 0x8061338ace83ff 0x1640f8816d0291 0x3417940598322) (w 0x1640e6419187ee 0x7c00c800480b3 0x3e435b40198046 0x39c39c401f84ba)) (q (w 0x7360b885288047 0x33a105c16d0675 0x4560f78195022a 0xb740f782c70415) (w 0x8460f783aa8417 0x202210ac4910b3d 0x19ac03142178cd6 0x86e33581e68433))) (q (q (w 0x142402583430da9 0x86c10c8210843b 0xc0c30480b48423 0x2d618e852b0a52) (w 0x12027c4a9009d 0x5e0108017003a 0x7614482050395 0x170c0cb85310fa5)) (q (w 0x65c53340218392 0x279a0e5c25503de 0x8160f282df11c6 0x10da050c1890141) (w 0x7fa10cc265059a 0x182c0b1866710a6 0x7fe23784730c06 0x6f2111c2270341))))))) (q (q (q (q (q (q (w 0x44c30288750c16 0xf5c2a141bd9582 0x17602e8222844b 0x1fda111c3150869) (w 0x34c40e422f8cd6 0x8fe2af8565103e 0x1bf40ebc1d7045d 0x90e10885650ad2)) (q (w 0x7fa122c5050421 0x9fc2458a8b0202 0x844326862306c6 0xf4c24a836883ff) (w 0x13fc27d895901ce 0x19ac53d81ff0152 0x2ddc28880110012 0xf420ffc2e10422))) (q (q (w 0x8445bb824787ba 0x7fe10d81ff0022 0x7fc2af866b1079 0x91406941ff8422) (w 0x75e10d81ff03ae 0x75c00882470421 0x90c10d41d796ee 0x85c33881d703fe)) (q (w 0x4460888b6083af 0xccc1b3891d0e15 0x84625e801883ff 0x85e02f834f06bd) (w 0x10602081370175 0xfb405c83910c5d 0x11b4287889f07f2 0x11e400683c316aa)))) (q (q (q (w 0x5c182866b083e 0x75c33581908173 0x2cd40988a74826f 0x172c0c780930d2e) (w 0x5c0cd866b03d6 0x197c28385388127 0x7c4333825b0b72 0x107c1cf8093122e)) (q (w 0x24e00b81d70c3a 0x66c04985ad0399 0x141c28488330c3a 0xb84335883d03c6) (w 0x107c08986e70666 0x4dc010c02103ae 0x24c0cb803a8127 0x8633580210aaa))) (q (q (w 0xd6413d817314e9 0x7bc12a8305014a 0x8140d04093822a 0x2b0443a860500ca) (w 0x68c20f81130dce 0x5c0eb80210c46 0x19417081bc80cb 0x19631180210346)) (q (w 0x1ad40508a6913a9 0xc5c37286ed0cf6 0x7fc060822b006a 0x151c12683f5023a) (w 0x1f42448511107a 0x15a433587df07a2 0x75c20f842d08a6 0x86032822f0042))))) (q (q (q (q (w 0x75c0108a410171 0x75a010cb7700ca 0xc22010c02107b2 0x13bc010406592a2) (w 0x286259880a8043 0x16ec19b85eb0a85 0x6240d840b985ce 0x16ec32e407180e2)) (q (w 0x18140dc413189aa 0x1fd446a8744826f 0x63c0e18b168347 0xba41688b35051a) (w 0x6e612e850f12f2 0x18042e983fb0a01 0x6f60cd820f01a2 0x19e040819500cd))) (q (q (w 0x6e616081bd0371 0x6e40cb89071529 0x264033800504ba 0x68c2d7840b03aa) (w 0x13a4276846308ca 0xb0433584cb144a 0x7c40c7829280cf 0x5040f988650566)) (q (w 0x143c17482d1060e 0x1b6c1d281130582 0x5c42087db079e 0x5fc0a28a2e8373) (w 0x3420dec01703aa 0xf7c1f281b90b52 0x346373805f06be 0x2ec1688145042d)))) (q (q (q (w 0x23ac19783cb05d2 0x6e602f82c109ea 0x18d40a982c90c95 0x66c2d48065001e) (w 0x65402d8ab10372 0x34400983790222 0x44c27a805f037a 0x19ac427841f0dce)) (q (w 0x1412e8a94801f 0xba4205809905a2 0x2adc3b840138346 0x834043804080b7) (w 0x14c409b80050bae 0x1f1454a88b104ba 0x68c174801305a2 0x7cc0bf85b100b6))) (q (q (w 0x65c5ad83571086 0x44c373800f0392 0xb043ed884100ce 0x5c335884f083e) (w 0x65c2d78012801f 0x2ccc05e84cb144a 0x112c51b837901f2 0x107c160800f1656)) (q (w 0x28940ce869c801f 0x3c23c8a231656 0x201c3528017083e 0x12a425984b5095a) (w 0x4e426800f8ce6 0x2142020c1d11329 0x2cc295405b8cde 0x1960bf85ad02e2)))))) (q (q (q (q (q (w 0x47c0b780690299 0x96c0c7800503e2 0x60c146829104ba 0x19e00b81d105a2) (w 0x2e740f8825b0519 0x15044194087802e 0x2254109808700ca 0xac15c82bf147e)) (q (w 0x44c03382e90262 0x21143ef817503a2 0x3b43fb8047107a 0x202425584b11012) (w 0x16e02d81750082 0x4c02d81f70151 0x13b41be400f801e 0x16e0728b648027))) (q (q (w 0x2bc23c81771469 0x16e30c841f00b6 0x11e441881e9088d 0x16c41d8b65001a) (w 0x12a420f861901ca 0x16e515884d001e 0x16c02386731079 0x20240f480d680cb)) (q (w 0xde422680bc80cf 0x11ec3a58b2d001a 0x19cc4048833083e 0x19cc0334099808e) (w 0x16c00784a90132 0x19cc054400f80ca 0x3e02d800f085a 0x6e023801b0381)))) (q (q (q (w 0x213202dc00f01a9 0x16c00788250cea 0x21c0c78290801f 0x2814061813280b7) (w 0x1dc3ed800f08a6 0xb0408c811f0092 0x2132032c7f501ca 0xb440340678f82)) (q (w 0x394160800f00ce 0x174149402d80ca 0x17602f86e70c16 0xdca032c01703e1) (w 0x5c1d34067802e 0x2ce00b83748133 0x100205ec0171739 0x5c03540d1802e))) (q (q (w 0x35e00b822c80d7 0x67a047c017011d 0x5c00e4131802e 0x5e00b8058803b) (w 0x22c0a489a31355 0x4fa02cc0ff000a 0x592045c11300ba 0xf2401e413383a2)) (q (w 0x16b40b881490a56 0x10201ec1e502fe 0x44c02d40418afa 0x11c0e8803d017a) (w 0x118201ec0410afa 0x20ca01ec03d0ce6 0x1fdc40480ed1246 0xf601e81930ce6))))) (q (q (q (q (w 0xf423086730059 0x207a01ec00f005a 0x2d344e6404187b2 0xb4337803c80b7) (w 0x2640348200807b 0x2ccc239811f000a 0x404265891b1112 0x2024076811909f6)) (q (w 0x266339847f0b12 0xa4a06ac0d503ee 0x25e410486610342 0x234401c80f9003e) (w 0x1d6c48d80190c5e 0x184c339811315a2 0x228c023800d0a1e 0x35420f847f0b12))) (q (q (w 0x3c0ec809909ea 0x3e016803d0ce6 0x394269823d023d 0x2c8c00fcb7b0206) (w 0x205c3fa88410fb6 0x19d4412884d001e 0xb041f0402d909a 0xabc00688311646)) (q (w 0x39401688410fb6 0x3c40b8b7b020a 0x1cc343402d909a 0xba411b83068073) (w 0xb40078ada807b 0x7dc00f87f68133 0x76442287df03ce 0xb404c8673001e)))) (q (q (q (w 0x38a007c02d128a 0xb0427c401f87d2 0x2a8404c800f01ab 0x3e04c84d31676) (w 0x3c0ec86730059 0x7b40ab400f805a 0xb4007893e8133 0x20f2007c02d0cde)) (q (w 0x1dc202402d867e 0x14ea071c11f00de 0xac2014c5390052 0x26207cc453054e) (w 0x844084099822e 0x1f3c04b4105907e 0x4740298370822f 0x45c0cb833480a7))) (q (q (w 0x5363e18096826f 0x206209bc009026d 0x18a0a9c8510042 0x23ec0078137021e) (w 0x61419989be821f 0x56418181b10456 0x185c2d487171392 0x49a09bc07d0ad2)) (q (w 0x25a093c71d1572 0x8441441579692 0x27f41764165901a 0x3bc11d85090ed6) (w 0x1b0c58e86af0da2 0x6920b7c00f0d8e 0x31c0b7405580aa 0x38c50282bb04a2)))))))) (q (q (q (q (q (q (w 0x154c08c8b4b0012 0x15408f807700de 0x1a8203bc00f0aba 0x107c2378b1d0996) (w 0x2c943e187bf0a7a 0x1dc17a82f90016 0x154c080806f00aa 0x15743118119023e)) (q (w 0x25a005c00f0012 0xf643df406f8012 0x1de3e38b250f86 0xfa005c00b021d) (w 0x1a1c085833d0096 0x157436586c70dd6 0x2e072800a807f 0x25c40980211091))) (q (q (w 0x1f0c01087e2818f 0x3c005806f01c7 0x39637088268017 0x3c19c81db012d) (w 0x3c087800b0246 0x2aec36d400b91f6 0x42e3c48a0d156e 0x84203dc0fd00f5)) (q (w 0x161408c40fd898a 0x46408f8003021f 0x36425480ae8007 0x404265811909f6) (w 0x602057ca351482 0x2a520b7cb370b9a 0x2408b4171817a 0x114c037411788a6)))) (q (q (q (w 0x25a037c00b0f76 0x241ec80af0f8e 0x45c037815708a6 0x1be03184530012) (w 0xfcc057c8130299 0x1be007806f005a 0x18a08bc66b1035 0xae45c6406f80de)) (q (w 0x180407682630432 0x203a017c617005e 0x54400440ed801a 0x1424541821c829b) (w 0x41c039825101de 0x1bcc35786bb0006 0x1b2c36386930d12 0x154c08c811f021e))) (q (q (w 0x1eea001c00f0056 0x2c0a6809701ae 0x2a6401e402b801e 0x5340158156807b) (w 0xf403f402b801e 0x28143438691023a 0x34407804b036e 0x15400180e901ba)) (q (w 0x3c00087e90f86 0xc2ab80ec8007 0x55c00780010fd2 0x534015806f0016) (w 0x5444094003801e 0x4a202ac097007b 0x4057407383ae 0x3c015800300e6))))) (q (q (q (q (w 0x3c2af801e8007 0x1ce0a68096803f 0x1fec18180f1005d 0x34488857f0b52) (w 0x1fa40ac815f019a 0x3c0a680d5003e 0x7c09187c2803f 0x1bc005800f0056)) (q (w 0x114c06340038006 0x2e0078055001e 0xc005812301c5 0xb542fb4003801e) (w 0x2e2af85bd030e 0xa436a85bb0685 0x1b0c35c86cb0de6 0x43c0818038803f))) (q (q (w 0x3a014c119023e 0x48c03b402b80e6 0x5f43f4400f801e 0xc007802a805f) (w 0x75c405400380c6 0x134410184fc801f 0xe62ae80888057 0x42c50286b303bd)) (q (w 0x47406089ff178e 0x20f4049807d0a8e 0x1f7c28880d305e6 0x1fdc40c8153108a) (w 0x9202ac003001a 0x2240f78007157e 0xb426987f705e6 0x34c006800308a6)))) (q (q (q (w 0xc02a842d0a22 0x21dc233851480c7 0x92037c00304aa 0x7bc03e822b0162) (w 0xb4179833900de 0x144400687f701a6 0x214402a8453085a 0x96242800300c6)) (q (w 0xba408c81950cc5 0x71415c80d9014a 0x15600181ef0242 0xce408e80350131) (w 0x1e03e80070a8e 0xb40c88055015a 0x1444012845301a6 0x9600187df085a))) (q (q (w 0x71423380f50009 0xc12a81ef022a 0xba43318118806b 0xae403380d9031e) (w 0x940f78121038a 0x58438b40638006 0x1be00185a900f6 0x88448280bb0289)) (q (w 0x58c1ef80910342 0x4c373808b00ba 0x2f4089841f0656 0x1ce001825502e2) (w 0x141c095864112f1 0x68429e814103d6 0x13b4088833300be 0x2ac425e80fd054a)))))) (q (q (q (q (q (w 0x2f40b8818500e6 0x95420f831d02ce 0x17e00181131376 0x107c221801316a9) (w 0xc07a80f7000a 0x3f422081548027 0xc07a80f7000a 0x5e413780b280ef)) (q (w 0x4c03b818b0c96 0x3dc00280f300ce 0x16a4089805f01ea 0x19d412a87ef063a) (w 0x94031800d087a 0xd8c02f40138006 0x364012813709ea 0x17e03180130a8e))) (q (q (w 0x42c5e388e90ee1 0x1de1ed836316d6 0x1ee0318013029a 0x4dc03d805f107d) (w 0x18c0098021004a 0x2f1c503803e80bf 0x151c08e80c113fe 0xd8c5b5807d085a)) (q (w 0x4dc40f80211052 0x20a440f800b0cea 0x17c0048675026e 0x401080630026) (w 0x1dc031400b804a 0x94216802f007a 0x2c08b800b001a 0x2032009c0250002)))) (q (q (q (w 0x400580130cea 0x6c098400b804a 0x4cc12a8297037e 0xc005884d08f6) (w 0x51412080ba8027 0x1741ef80910342 0x27415281110116 0x113c26280fd144a)) (q (w 0x28dc0398171017a 0xc74042816702f6 0x13d40068035083e 0x2c12a801300de) (w 0x192422740258006 0x3640b3802500e6 0xc740378255023e 0xd403e8013083e))) (q (q (w 0x2c00687f509ea 0x4c00586950006 0x1f72009c0130ce6 0xb1407a81e1002e) (w 0x7140cd846700ce 0x52c12a81ef0242 0x5e005884d0006 0x343fa81dd1645)) (q (w 0x2c4268013102e 0x2c4268695002e 0x21c22181688017 0x474080837f06b2) (w 0x15f43fb809b00fa 0xa5c02a831d001a 0x2a006c0030016 0x132005c00d0ce6))))) (q (q (q (w 0x36001847907b2 0x2d2009c64d0cf1 0x29c4001831d171a 0x5e2d4890b0c02) (w 0x16a41cd86070191 0xd626a80a6804b 0x9f201ec00304f5 0xc13a403f8006)) (q (w 0x15600180f4809b 0x224202ec00301ed 0xc16e405f8006 0x1be001830480c7) (w 0x952039c0030639 0xc0b5407b8006 0x226001817880ff 0xb1a045c00304d9))) (q (w 0xc19d40918006 0x25e001834c8127 0xd6a04cc00306b1 0xc1b7409d8006) (w 0x19e0018066814f 0x50a056c00306fd 0xaf8006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,53),(2,9798992004),(3,257522661700954847974145933353),(4,876630),(5,1876181),(6,118211795820640),(7,116556689252436),(8,66527433515093),(9,138555109933183),(11,9335097462315671003198),(12,14631420108),(13,1121514517064474665),(14,57733181584610906826932264),(15,1416241617112322323451351312598509467646361606),(16,17114521721),(17,1144024264971296809),(18,626472621839539218834678644856),(20,1824005682270208017),(21,468430992605634639),(22,126458199482470),(23,9335016381576574042184),(24,507949),(25,8523726907),(26,314468810091802620345000271892),(27,139649050722388),(28,55615273720259850533527625),(29,1135034660587249769),(30,1098979476094877844),(31,1098981675118133396),(32,1035946126090223712),(33,172881721430971722680908198335741566500908),(35,2040039),(37,66527366520839),(38,103366442385556),(39,1013428127148417117),(41,257517522770011727527621492740),(42,14295408787),(44,557138307089100190409538191400),(45,40546078800636713760167099021177045140),(46,14295408773),(47,2040053),(48,27808467073959402814881796),(49,2072821),(50,12483674284),(51,16980091054),(53,12483698833),(55,2007253),(56,3837386678228132069383),(57,2007269),(59,4686017988557764370473),(61,179),(63,1315106069726666756),(64,79723788034088),(65,1139533865390080096),(66,7859159749997756579892),(67,101166748106902),(68,15369347237),(69,12685090981),(70,76473819387596672383656086),(71,574474001664461021613125083268),(72,16980091053),(73,134153036562596),(75,16711647396),(76,134152767848596),(77,136904768684084),(78,16711450772),(80,1144030862041161821),(81,139103254282336),(82,1135024214086041652),(83,9298257996474402357396),(84,138552692973661),(85,136349576364152),(86,12349464726),(87,140204578373780),(88,468427692728459272),(89,9335183005970116821044),(91,14942277077604128309252),(92,38387859348754407243718697),(94,1564844),(101,31435797935129352936636456),(102,1139536064412590180),(103,101166211055668),(104,1044958823038181577),(105,15504023604),(112,9187505487084370067540),(113,69277353427011),(114,123153423269975),(124,1144038008866938967),(127,15638011944),(130,1035897191648772182),(132,10134519894),(135,163847),(138,118206560108584),(141,123703179010133),(144,125906698272808),(145,8120885315),(146,4685941425715100115014),(147,8032148676692188641883245681147970),(150,1148544912465666193),(152,65289927318509558187573380),(154,450410545976672297),(156,20106723626711015559700079660293570564),(157,1139528367697166352),(158,8264943077023875334207),(163,31435871780660139847598089),(164,8560118009300698333224),(165,125905154768936),(166,991339),(167,9335151503865624060082),(168,8121049175),(169,138546921807958),(173,8523224494210546327592),(174,463926289976598566),(178,1008875593884500054),(182,95118829191208),(183,9408884439712907468990),(184,118209446772902),(185,90718635196456),(186,16712015912),(191,11879686184),(198,14610393321808649879593),(199,11745419304),(200,1135033564229738601),(202,11208286248),(203,15503515688),(204,14942250052158476574726),(205,15638241320),(208,1035923583015108649),(212,1824005682270093316),(221,12027705025307060264966),(223,1121514519010517044),(226,1031425479670136872),(227,1040432680804614184),(229,140203235115048),(231,58280895062101),(232,16711622696),(233,8560118009300832550952),(234,11879456808),(235,17114497145),(236,16913473632),(240,11879702568),(243,16913187028),(246,1842020080779714564),(247,12415565864),(250,47834259382294),(251,136903493492776),(252,468429893160804397),(254,314468809722737116886476046340),(259,3911007014740023222278),(261,139099831173160),(266,53882311630898),(271,138551887568937),(273,802215371738732613350342164484),(274,36574064790963392701128745),(287,8264686338307594289193),(293,69825632911422),(304,12396648917279309365264),(309,9002857885867223064628),(316,5030641764152748960412167417995412),(322,2576128492272010163367046256377900),(331,16711622708),(333,69825498677335),(336,118209849376915),(337,140199679279254),(339,1144031411797172311),(340,807167736690847856388574085126),(343,1139547059529613432),(346,4026867729),(363,13429698115552707969092),(371,572024229798355023),(387,1819524075560099884),(390,1013430327178879126),(391,6571800324508520073554724399644681),(393,11953868503918762827780),(416,6308945939),(418,12027736546106405347334),(419,54168272145859904448755603852866207750),(438,70126147069782688925884552),(448,16442359860),(450,1040449725517127830),(458,1787976885251416082),(459,136901949448244),(460,15053020595190753755202),(461,1139536614974365860),(463,17114325164),(464,554003234286264358),(469,140202162454580),(473,712789),(475,53332018831433),(476,16912982191),(480,57181517684783),(486,1139532216055480416),(488,1026874047126208553),(490,959370087072161844),(492,15101255893),(493,8523210793),(497,4095636594410358423596),(507,1135033565236371561),(510,1134998375629832244),(532,139646433157205),(535,134152767045640),(543,2150183033803548788914180938383432),(564,2150173131189781296628164591108116),(565,1788065399561707561),(568,69219305176157872622583941),(579,138544908255316),(582,53332153065545),(605,1139536064413335652),(611,5132068673496698176017452230082748),(633,468429889603969032),(636,4685950424115912867881),(647,15436906723),(650,16912670852),(675,4899282964),(718,906210194384828244073138995238),(761,262470492295739760873408970758),(787,16711843924),(832,1787965337157812228),(835,1823994134176776196),(836,3318039),(837,1842008532686258180),(845,3318029),(847,3318031),(848,8523595835),(855,3252517),(856,9261238420729274294334),(858,3350821),(865,1769972931565568044),(867,1783483730447679532),(869,1819512527466643500),(871,136903425769556),(877,14942340130748496445506),(879,5838635027),(885,3318085),(889,3318087),(893,14610298737421724516418),(895,3318097),(940,50583239294995),(943,123709488177287),(947,544992186539229222),(949,544996034964398118),(972,468396903785209861),(977,1026930674324283433),(1002,1824004582758588422),(1017,626471413061253009550160543838),(1047,722988418703555085364703068164),(1068,69825297276990),(1076,130306355789908),(1093,8486529217774857560160),(1095,5838807047),(1102,972895731106103391),(1110,69825498669118),(1140,222108462850094),(1160,1139536613296603300),(1174,2751643665),(1183,17047691390),(1191,222655533981702),(1196,6510256196),(1206,140203706245310),(1207,1819512527466668073),(1210,696342),(1212,1126034062429560979),(1214,507963),(1223,139654687866976),(1226,1121523864994226360),(1227,1121530462131003576),(1232,118761685827731),(1258,468430988847120391),(1261,14228299911),(1266,1135032463845400645),(1269,2069045966237253913933491984211972),(1272,9224471041622993944754),(1274,696328),(1279,335877),(1280,5839044627),(1282,3173137230899041058820),(1287,69825498669141),(1288,4501460462632102674469),(1292,17114792056),(1298,1117015317564457080),(1309,14227832899),(1317,5704589329),(1321,262470492148165809933201719312),(1325,8523364146487770620040),(1330,490934144717955118),(1332,10773348927599706152964),(1337,32038858743756181790359570),(1341,5704589317),(1343,262473817100029646078455365636),(1348,69825498636367),(1354,118210252128422),(1355,127005539819670),(1358,69826371084375),(1361,8781713156154645151889),(1368,9003002018100078477460),(1369,5704589319),(1375,6510329933),(1389,16711860310),(1392,9298194932881251147846),(1411,1135017066924613713),(1417,57430765635211376213024841),(1425,139104864944248),(1431,5704851497),(1433,122060287959187),(1449,4161085457),(1458,1117002666804060180),(1460,2751627281),(1461,109959283499049),(1464,119687567288493311217205314),(1488,1319612968828518444),(1497,9371981942711529709673),(1502,4685950429614880342057),(1507,368681),(1508,368657),(1511,468429889603969029),(1517,6510305367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x29ca05ac0030701 0xc1e840bb8006 0x3260018396818f 0xeaa06ac00304d5) (w 0xc53440d78006 0x2ce00180b281bb 0xff2074c003105d 0xc21740ed8006)) (q (w 0x3c600183d481df 0x33a069c00301a5 0xc04d40cf8006 0x29600180a48137) (w 0x52a079c003052d 0xc0b940f58006 0x3f600181ee81ef 0x482085c00302d9))) (q (q (w 0xc0e241118006 0x486001820a822f 0x452042c0030109 0xc0df41158006) (w 0x4ae001823e8253 0x3a2001c0030395 0x37c35a868b0312 0x227442c40eb81d6)) (q (w 0x76442641338826 0x3e0078806826f 0x206a0a0c1651049 0x21a0a1c81703ae) (w 0x66c0a4414b8226 0xbbc118811f00d2 0x36408882b901ea 0x3ea07ac0fd022e)))) (q (q (q (w 0x24445028045017e 0x46408787e700ea 0xfc06c8547023e 0x1efc229807b00e6) (w 0x25ba022c00b01ea 0xcc29f82e70332 0x15fc2f485b90742 0x1f439d87e70822)) (q (w 0x6bc0d882310472 0x2244ea8171030a 0x114c004807b02b2 0x2c40080f50abe) (w 0x15fc551407581a6 0x8a439d80770fce 0x19c15a81710442 0x1d402282b90122))) (q (q (w 0x114c004807b0ffa 0x2c07a866b1016 0x202428888690cea 0x19cc40340458016) (w 0x1160058809008a 0x6bc0fd8ba100fd 0x3ac1cc407585de 0x1f42a380b9076e)) (q (w 0x4fc208814480ef 0x16e426582270bd2 0xa7c01986a100ca 0x2f403d81710226) (w 0x12cc51d80b680cb 0x2244ea806512de 0xbb400b823102b2 0x29ec22980090016))))) (q (q (q (q (w 0x16a407a855f008a 0x106411140658afe 0x1f5405b86870962 0xbe429e40918dd6) (w 0x1b407440b985ea 0x25bc36380910d5e 0x2407a8511046a 0xc1a05fc04508a6)) (q (w 0x6bc03681fb0122 0x3ae05f82ef0366 0xb4c54a81850172 0x2403d851105a2) (w 0x11453d83db08a6 0x24205cc0f50abe 0x14444b780bf0312 0x114229800901ea))) (q (q (w 0xd8c05c806481f7 0x17cc0ac807080cb 0x36406f843f007e 0x13ec219843109aa) (w 0xae432584a909fe 0x144417481330d62 0x114c004807b00e6 0x11407a8a0f0abe)) (q (w 0x157c2888076807f 0x16a401f407181ea 0x2dac24580710172 0x240058a0f00ca) (w 0x44c02280f508a6 0x17ac112403f8026 0x16e432c80430cba 0x8e439f84110bd2)))) (q (q (q (w 0xf6c17680310462 0x195a021c3630abe 0x16e41d0853f0376 0x104407485e900da) (w 0x1b1c39f86f30d5e 0x8c411a823912de 0xd8c00480f50a22 0x2a540c280750afe)) (q (w 0x15fc02182d105a6 0x114c004807b0a22 0x157c0228a7b07b6 0x2cbc3f5404381ea) (w 0xfc2d4804300cb 0x4e07a80450026 0x6142dc8033017d 0x22420881710bd2))) (q (q (w 0x2d4c00b82310e82 0x29ec1ed807b05da 0x34c3e780f5008a 0x5e2bf83630b52) (w 0xb4c54a818501d5 0x1ec288801705a2 0x29ec1ed84530012 0x34c3e780f5008a)) (q (w 0x6b44fa401786c6 0x3d402282ed007f 0x11401f80f48087 0xc1c5598090807f) (w 0x29ec22980090a22 0xbbc161804501ea 0xd8c00b8043007e 0x34c41e881f0f9e)))))) (q (q (q (q (q (w 0x5c59787ee802f 0x11407a80d30026 0x5e2bf80248027 0x131a012c4b300c1) (w 0x1484512814f011a 0x2c039838706da 0xa34045857f0b52 0x22405e811300f6)) (q (w 0x17a201fc411002e 0xd4c0d082410452 0x1e43a28411007e 0x16a407a80d300d2) (w 0x5c04481710afe 0x114073811f00f6 0x5c0738b64802f 0x4c022884d01ea))) (q (q (w 0x28415e81348027 0x38c288823301f6 0x29ec22981050abe 0x11400581d701a6) (w 0x1aca00bc36301ea 0x1b40fd807f0122 0x2a540c281b3035e 0x5c17682ef05a2)) (q (w 0x38c03d851106c6 0x29ec22981050abe 0x8c07a804501a6 0x11407a800b03ae) (w 0x5e22980130282 0x4c00b8b231099 0x11c459980048027 0x34408984e50ebe)))) (q (q (q (w 0x11410f847d0afe 0x4e009867501ea 0x276a00bc67502a5 0x33c05681a10016) (w 0x34c03981130132 0x4e00980f301ea 0x2752011c2d10191 0x1b2c357809101ba)) (q (w 0x17a42dc80330d8e 0x8d411c873d0822 0xf6c2af85110462 0x1c43f4857f14f6) (w 0x20443e18009141e 0x50c40b80f501a6 0xce009800b0ff6 0x6140d9806d0049))) (q (q (w 0x29ec03d81010526 0x34c408855f0f86 0x20c01982ed05a2 0x1fec0f385a90cea) (w 0x4c40b80f50016 0x2c4ba87fa804b 0x4c56d80250026 0x2a245ed8284804b)) (q (w 0x1e409d403389a6 0x564118806b036a 0x18dc2dc839b0bd2 0x1cc32587f30c02) (w 0xfe2bf80f50016 0xfbc01f82b909f1 0x134c14d84fd0952 0x1efc00387e71006))))) (q (q (q (q (w 0x20042af80130a22 0x1e07a80d30016 0x21a400386750ff9 0x201c007851103ce) (w 0xecc012800b0026 0x2c3134007804a 0x1e01283b3000e 0x12005c3b90341)) (q (w 0x4e03780f101aa 0x9602a805d0009 0x31c07e81150132 0xfe003811300de) (w 0x2b404381211011 0x44c01f80c701fa 0x3dc01e403f800e 0x4a01ec06f00ba))) (q (q (w 0xa440c7819500ce 0x3f403d8121017a 0xf408488190087 0xfc3fd80c701fa) (w 0x26201fc00700f6 0xf40028055021a 0x1bc03d80fd022a 0x6c40288206808b)) (q (w 0x1f1c15c808502b2 0x19a028c0d900fa 0x5640208085152e 0x61408381b10096) (w 0xba4183813d0d12 0xf6c004807b00a2 0x30408084f301b2 0x158c2a3807d023a)))) (q (q (q (w 0x203440e800d0fd6 0xe141e64051800e 0xc0c0258ab10082 0x1440138053140a) (w 0x36420f806f0f8e 0x1f408e80c10202 0x343f585630a8e 0x121c003880d103a)) (q (w 0x1ff4412880d008a 0xd427f400d807e 0x13405480d909f6 0xba408581210572) (w 0x44c14682d1017a 0x1ec21680c701fa 0x9e003800d0012 0xaf400f83650195))) (q (q (w 0xf0401885090ece 0xb44445881f05d2 0x33c1468185032e 0x46408f81010092) (w 0x2403d80fd01ce 0x7e00387c7103a 0x10640628a110869 0x1b43ea86810232)) (q (w 0x146201ac1b3035e 0x29940d582e30496 0xffc1a3403f8d42 0x61401a86510ed6) (w 0xfc17682d10526 0x12dc36d8095025e 0x2dc061809f095e 0x1a6c34f86f30dfe))))))) (q (q (q (q (q (q (w 0x1a8436586c7140a 0xf6c53d800900f6 0x47c5b48547178e 0xd608c8101021e) (w 0xf5c0928a5b103d 0x10d425b830308d2 0xd450284190eb2 0x43c3f5873f00d2)) (q (w 0x151c5b48119023e 0x7c0958a7b01ce 0x24013881d0f8e 0x213200fc007001a) (w 0x44c14680bd0242 0x7c41280c701fa 0x203200fc00700f6 0x7c4078813039e))) (q (q (w 0x132006c007001a 0x3c4002805d01ee 0x189c4f28958803f 0x2654314847f000e) (w 0x340ba81d100be 0x340ec800d15b6 0x4c2013c00d0ce6 0xd623d807b0252)) (q (w 0x1c01fc0c7004d 0x17c23f89968083 0x12403287fc8093 0x9c079801b006a) (w 0x2032006c00d0082 0x36003800d007e 0x2f6c0198bc914a5 0xac1e08abf09fa)))) (q (q (q (w 0x644419801b8072 0x3f409184d30002 0x6a013c0070a66 0x9c0f384bb0aae) (w 0x3f409184d308a6 0x56c016401b800e 0x114c0a680fd0036 0x19c00f401b89a6)) (q (w 0x7e07e818f032a 0x342298043055d 0x3f403d803d0156 0x21340068453055e) (w 0x74a00dc00d0036 0x29c01281950102 0x2c4c27e8b0703aa 0x20f403d81f70fee))) (q (q (w 0x17c02384d31066 0x19cc003817503a2 0x79a013c01b001a 0x114c013802b8ce6) (w 0x2ea00dc01b001a 0x85422c853702ba 0x134c20d88ad153a 0xe5437d40278a12)) (q (w 0x2f3c3404033957e 0x2a74013812707c6 0xa6c55f80330c5a 0x223c1a086a11512) (w 0x21143ef856507b6 0x1c269884d1066 0xb5416986c6804f 0x2f1c4be818c8067))))) (q (q (q (q (w 0x21042358bc70066 0x6c00680270002 0x200c3df8bbc804f 0x3400d83b3004e) (w 0x120c2c4809a804f 0x3cc03e80ee8067 0xcc339805f0fee 0xaa00dc0270036)) (q (w 0x6c013800d08a6 0x20c406688328037 0x3940514027800e 0x3600d8827001a) (w 0x4740fa807d0689 0x223c081841d1402 0xae33a800c8037 0x2022019c0071066))) (q (q (w 0xd600683d90cea 0xa84047833315c1 0x16400a84271342 0x11f433a80fd022a) (w 0x52a00ac0ff081a 0x540bf81e101fa 0x13c3a34015801a 0x292c025812514fe)) (q (w 0xccc1a8883d01ce 0x13940898a7b08e6 0x5433a800d08fa 0x26004800d006a) (w 0xa84059819713e1 0x3540028427021a 0x1ec07e81150242 0x32a00ac00700c6)))) (q (q (q (w 0x1f7c24387f713ca 0x63c0334035800e 0x1ec090801502e2 0x3427a8035002b) (w 0x14a01ac0330012 0x29ec03e854701be 0x1f7c24387f713ca 0x2401a8675000e)) (q (w 0x26019800d09ea 0x155401d819707ed 0x242b28015000e 0x19d440c40098066) (w 0x71a004c009001a 0x47417680690462 0xa2c168828f0202 0xd603d80fd032e))) (q (q (w 0x3427a8675026d 0x56418740098012 0x81c04986eb023e 0xe62ab82b911d2) (w 0x1b444a780290475 0xb4c0fc86c30d96 0xcc00482e905de 0xe40a3811e8053)) (q (w 0x3408d8029040e 0x155c1e0804b0a12 0xd401680330012 0x114c0a88123016a) (w 0x3f4004800d0236 0xf405580428053 0x13d409b82af00f6 0xa407e8453001a)))))) (q (q (q (q (q (w 0x1b7c09c40298012 0xbb44ff82bd040e 0x48c0a882e90062 0x6a4183402d911e) (w 0x5440168bc713fe 0xcc1ed888f0246 0x6c343402d8012 0x27fc0fe88e90de6)) (q (w 0x223c0918151005a 0x26014800907b6 0x19dc004802b1099 0x2c0094009801a) (w 0x1ec02380c90516 0x16743b5400b81e6 0x2bc4bc400d8012 0xe7c1454005800a))) (q (q (w 0x54c40d8121003e 0x4e00480fd00f6 0xa3c04c81950149 0x145403780fd00f6) (w 0xf402280130002 0x12009c07b01fa 0x2142002c06f004a 0x2ecc008881b002a)) (q (w 0x14cc009800f03ae 0x24a009c0070012 0x15c1cf810b003a 0x140ca828f0516) (w 0x3f403d806f007a 0x3f406b8142800b 0x14cc287884f000a 0xecc00380090026)))) (q (q (q (w 0x4c4278005001e 0x1c00485330a1e 0x20fc00281d68027 0xd400380090a1e) (w 0xc41d40058026 0x240098005109e 0x16004898e8007 0x19bc004893f0005)) (q (w 0xa9c06340038006 0x4e00380030012 0x213c0798483132d 0x243fc806f0026) (w 0x6e07c881a802b 0x213a00ec00907b2 0x54414801d000a 0xf0400640058012))) (q (q (w 0xaa2006c0030aca 0x2dc418984fd05ae 0x25b40b78019075e 0x3441e85c30aea) (w 0x1bd438c8723030a 0x3b41ca82e10dda 0x223c080810303da 0x159406389ff029a)) (q (w 0xc3118021004e 0xc3a00ac0070012 0xc2b2800d034e 0xebc2548260801b) (w 0x104c4b6801904f2 0x20f44f585c3025a 0x1c1437682e1001a 0x1d1c1ca868b0e42))))) (q (q (q (q (w 0x24b406c80db129e 0x27fc00a8119023a 0x84311806f004e 0x31c000888f000a) (w 0x31c09180070006 0x592000c0070006 0x6004800101ca 0x4002866f1431)) (q (w 0x8401787f68003 0x2a006c001000a 0x343fa866905c2 0x600180050002) (w 0x600086710009 0x2400086cf001d 0x9401182e88003 0x213c04b809d0572))) (q (q (w 0xdc41480090026 0x2f6c1cc40058012 0x31c24680b103da 0x1e6403e811d16d6) (w 0xc1b187a30a8e 0x6144228827000e 0x474080866b0546 0x1ec000807d000a)) (q (w 0x2c50c400d8006 0x3400182e10cd6 0x114c0634005800a 0x3c3fe80e10017) (w 0x1c0008363000a 0x16a002c0090006 0x1bc20f8477061a 0x474080801b000e)))) (q (q (q (w 0x1f41b1811f01b2 0x213a006c0090006 0x4405800d0cee 0x143388009000a) (w 0x2406381408003 0x44002c003000e 0x442788350aca 0x3600380030012)) (q (w 0x20d42b28011002d 0x1c00180010012 0x36004884f001a 0x19c400083b30009) (w 0x2c0014005801a 0x14004898f000e 0xc33780048007 0x2421480008007))) (w 0x19bc00480031036 0xa 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h14 h15 h28 h32 h44 h58 h59 h62 h64 h76 h78 h79 h91 h120 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u32 (R u14 (R u12 Z789 12) 14) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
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
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4117,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),Z2042,(R u121 Z2939 121)⟩,⟨Z173,(R u91 Z1369 91),Z2260,Z3321⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R u128 Z2475 128),Z3689⟩,⟨Z933,Z1853,(R u120 Z2686 120),Z4015⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨(R u79 Z331 79),(R u21 Z1449 21),(R u101 Z2316 101),Z3422⟩,⟨Z618,Z1753,Z2577,Z3824⟩,⟨Z985,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z4036⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4156,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1218 120),Z2156,(R u128 Z3187 128)⟩,⟨(R u1 Z408 1),(R u32 (R u14 Z1512 14) 32),Z2367,Z3506⟩,⟨(R u79 Z776 79),Z1785,(R (R Z2620 u59 59) u179 179),Z3911⟩,⟨Z1022,(R u37 Z1914 37),(R Z2830 u56 56),Z4082⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2198,(R u128 Z3240 128)⟩,⟨Z469,(R u91 (R u79 Z1598 79) 91),Z2409,Z3612⟩,⟨Z899,Z1817,Z2657,Z3996⟩,⟨(R u21 Z1057 21),(R u101 Z1986 101),(R u120 Z2901 120),(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4122 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1108 85),Z2050,(R u121 Z2943 121)⟩,⟨Z180,(R u91 Z1384 91),(R Z2274 u76 76),Z3326⟩,⟨(R u91 (R u79 Z550 79) 91),Z1726,(R u57 Z2490 57),Z3694⟩,⟨Z946,Z1868,(R u120 Z2690 120),Z4021⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R Z3102 u123 123)⟩,⟨Z353,(R u21 Z1461 21),Z2329,Z3445⟩,⟨(R u79 Z660 79),Z1757,Z2589,Z3868⟩,⟨Z995,(R u101 Z1898 101),(R u120 Z2790 120),Z4040⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4160,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1227 120),Z2165,(R u128 Z3200 128)⟩,⟨(R u65 Z434 65),(R (R Z1547 u78 78) u96 96),(R Z2379 u78 78),Z3522⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,Z2639,Z3917⟩,⟨Z1032,(R u101 Z1937 101),(R u120 Z2840 120),Z4086⟩⟩,⟨⟨Z141,Z1316,Z2211,(R u128 Z3291 128)⟩,⟨(R u12 Z473 12),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u79 Z2421 79),Z3635⟩,⟨Z906,Z1828,Z2667,Z4000⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R u120 Z2908 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,(R u120 Z2056 120),(R u121 Z2974 121)⟩,⟨(R Z191 u76 76),(R (R u91 Z1392 91) u123 123),(R u37 Z2281 37),Z3352⟩,⟨(R u79 Z556 79),Z1732,Z2541,Z3774⟩,⟨Z968,(R u37 Z1878 37),Z2697,Z4025⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4145,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3129 u62 62)⟩,⟨(R (R Z379 u16 16) u136 136),(R u85 Z1488 85),Z2340,Z3493⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),Z1763,Z2593,Z3899⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1906 37),(R u120 Z2794 120),Z4044⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4167 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1245 57),Z2169,Z3226⟩,⟨(R u65 Z446 65),Z1553,Z2387,Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,(R Z2645 u123 123),Z3984⟩,⟨Z1039,(R u37 Z1959 37),Z2851,Z4090⟩⟩,⟨⟨Z151,Z1331,(R Z2220 u123 123),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u14 Z478 14),Z1659,(R u79 Z2428 79),Z3645⟩,⟨Z922,(R (R Z1842 u44 44) u164 164),Z2677,Z4004⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2016,(R u57 Z2926 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4131 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),(R u57 Z2074 57),(R u121 Z2978 121)⟩,⟨Z286,(R u91 Z1429 91),(R u37 Z2291 37),Z3375⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1749,(R (R Z2563 u58 58) u178 178),Z3817⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z4029⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1199 32),Z2144,(R u121 Z3143 121)⟩,⟨Z396,Z1500,Z2356,Z3500⟩,⟨(R u79 Z759 79),Z1773,(R (R Z2615 u59 59) u179 179),Z3905⟩,⟨Z1017,(R u37 Z1910 37),Z2806,Z4049⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z459,(R u91 (R u79 Z1591 79) 91),Z2399,Z3559⟩,⟨Z883,Z1809,Z2650,Z3992⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),(R u128 (R u120 Z2894 120) 128),Z4094⟩⟩,⟨⟨(R u12 Z158 12),Z1337,Z2251,(R u128 (R Z3313 u96 96) 128)⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z927,Z1847,Z2681,Z4011⟩,⟨(R u21 Z1080 21),Z2029,(R u121 Z2931 121),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4118,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),(R u120 Z2043 120),(R u121 Z2940 121)⟩,⟨Z174,(R u91 Z1372 91),Z2263,Z3322⟩,⟨(R u12 Z516 12),Z1712,(R u128 Z2477 128),Z3690⟩,⟨Z934,Z1865,Z2687,Z4016⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z3052⟩,⟨(R u79 Z334 79),(R u21 Z1452 21),(R u101 Z2317 101),Z3427⟩,⟨(R (R Z644 u5 5) u15 15),Z1754,Z2583,Z3825⟩,⟨Z989,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z4037⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4157,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,Z2158,(R u128 Z3188 128)⟩,⟨(R u1 Z417 1),(R u32 (R u14 Z1514 14) 32),Z2369,Z3517⟩,⟨(R u79 Z812 79),Z1787,Z2627,Z3913⟩,⟨Z1024,(R u101 Z1932 101),(R u120 Z2837 120),Z4083⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,(R u128 Z3241 128)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u32 Z1608 32),Z2413,Z3613⟩,⟨Z901,Z1818,Z2661,Z3997⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u128 (R u120 Z2902 120) 128),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4123,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1109 85),(R u120 Z2053 120),(R u121 Z2944 121)⟩,⟨Z183,(R (R u91 Z1389 91) u123 123),(R Z2275 u76 76),Z3327⟩,⟨(R u79 Z551 79),Z1727,Z2511,Z3696⟩,⟨(R Z957 u27 27),Z1869,(R u120 Z2691 120),Z4022⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),Z2112,Z3105⟩,⟨Z365,(R u21 Z1462 21),Z2330,Z3446⟩,⟨(R (R Z669 u69 69) u78 78),Z1758,Z2590,Z3870⟩,⟨Z1001,(R u101 Z1901 101),(R u120 Z2791 120),Z4041⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1229 u96 96),Z2166,Z3209⟩,⟨(R u65 Z437 65),(R (R Z1549 u78 78) u96 96),Z2382,Z3524⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,(R Z2641 u123 123),Z3981⟩,⟨Z1036,(R u101 Z1938 101),(R u120 Z2841 120),Z4087⟩⟩,⟨⟨(R u12 Z146 12),Z1319,Z2214,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u12 Z474 12),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u79 Z2424 79),Z3639⟩,⟨Z908,Z1831,(R u120 Z2674 120),Z4001⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u57 Z2923 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,Z2064,(R u121 Z2975 121)⟩,⟨Z247,(R (R u91 Z1393 91) u123 123),(R u37 Z2284 37),Z3357⟩,⟨(R u91 (R u79 Z557 79) 91),Z1734,Z2551,Z3810⟩,⟨Z969,(R u37 Z1880 37),Z2700,Z4026⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4146 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1187 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨Z381,(R u85 Z1490 85),(R u14 Z2342 14),Z3495⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),Z1765,Z2594,Z3900⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1907 37),Z2796,Z4045⟩⟩,⟨⟨(R u1 Z103 1),(R Z1256 u27 27),Z2170,Z3227⟩,⟨(R u65 Z447 65),(R u32 Z1557 32),Z2388,Z3547⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,(R Z2646 u123 123),Z3989⟩,⟨Z1040,(R u37 Z1960 37),Z2858,Z4091⟩⟩,⟨⟨(R u12 Z152 12),Z1334,(R Z2221 u123 123),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),Z2429,Z3649⟩,⟨Z923,(R (R Z1843 u44 44) u164 164),(R u120 Z2678 120),Z4006⟩,⟨Z1076,Z2020,(R u57 Z2927 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),(R u57 Z2076 57),(R u121 Z2979 121)⟩,⟨(R (R Z295 u69 69) u78 78),Z1435,(R u101 Z2304 101),Z3378⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1750,(R (R Z2565 u58 58) u178 178),Z3820⟩,⟨(R u91 Z979 91),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z4031⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4151,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1205 u56 56),Z2147,(R u121 Z3144 121)⟩,⟨Z402,(R u32 Z1501 32),Z2358,Z3501⟩,⟨(R u79 Z772 79),Z1774,(R (R Z2616 u59 59) u179 179),Z3907⟩,⟨Z1018,(R u37 Z1911 37),Z2823,Z4079⟩⟩,⟨⟨(R u65 Z118 65),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u91 Z1592 91),(R Z2404 u15 15),Z3560⟩,⟨Z894,Z1811,Z2651,Z3993⟩,⟨(R u21 Z1048 21),(R u37 Z1972 37),(R u128 (R u120 Z2896 120) 128),Z4097⟩⟩,⟨⟨(R u12 Z159 12),Z1338,Z2252,Z3317⟩,⟨(R (R Z507 u76 76) u78 78),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3665⟩,⟨Z929,Z1848,Z2683,Z4012⟩,⟨(R u21 Z1081 21),(R Z2034 u56 56),(R u121 Z2932 121),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4119,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1104 85),Z2044,(R u121 Z2941 121)⟩,⟨Z177,(R u91 Z1375 91),(R Z2271 u76 76),Z3323⟩,⟨(R u12 Z521 12),Z1723,Z2483,Z3691⟩,⟨Z936,Z1866,Z2688,Z4017⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4138,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u128 Z3090 128)⟩,⟨(R u79 Z335 79),(R u21 Z1456 21),(R u101 Z2320 101),Z3428⟩,⟨(R u79 Z656 79),Z1755,Z2586,Z3854⟩,⟨Z990,(R u101 Z1895 101),Z2753,Z4038⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4158 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1221 120),Z2163,(R u128 Z3198 128)⟩,⟨(R u1 Z420 1),Z1533,Z2372,Z3519⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z1788,Z2630,Z3915⟩,⟨Z1027,(R u101 Z1933 101),(R u120 Z2838 120),Z4084⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2203,(R u128 Z3246 128)⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u79 Z2415 79),Z3632⟩,⟨Z903,Z1822,Z2662,Z3998⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u128 (R u120 Z2903 120) 128),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4124,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1110 85),(R u120 Z2054 120),(R (R u121 Z2945 121) u123 123)⟩,⟨Z186,(R (R u91 Z1390 91) u123 123),Z2276,Z3328⟩,⟨(R u91 Z554 91),Z1728,(R u121 Z2516 121),Z3752⟩,⟨(R Z962 u27 27),Z1870,(R u120 Z2692 120),Z4023⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),Z2117,(R u57 Z3117 57)⟩,⟨Z372,(R u85 Z1475 85),(R u14 Z2333 14),Z3488⟩,⟨(R u14 Z690 14),Z1760,Z2591,Z3872⟩,⟨Z1008,(R u101 (R Z1904 u69 69) 101),(R u120 Z2792 120),Z4042⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4165 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2167,Z3211⟩,⟨(R u65 Z440 65),(R (R Z1550 u78 78) u96 96),Z2383,Z3525⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,(R Z2642 u123 123),Z3982⟩,⟨Z1037,Z1957,Z2849,Z4088⟩⟩,⟨⟨(R u12 Z149 12),Z1325,(R Z2217 u123 123),(R u128 Z3293 128)⟩,⟨(R u12 Z475 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u79 Z2426 79),Z3641⟩,⟨Z920,Z1834,Z2675,Z4002⟩,⟨(R u85 Z1068 85),Z2009,(R u57 Z2924 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u57 Z2067 57),(R u121 Z2976 121)⟩,⟨(R Z270 u5 5),(R u91 Z1422 91),(R u37 Z2287 37),Z3372⟩,⟨(R u91 Z558 91),Z1735,Z2560,Z3811⟩,⟨(R u91 Z970 91),(R u37 Z1882 37),(R u37 (R u21 Z2710 21) 37),Z4027⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1193 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z385,(R u85 Z1493 85),(R u14 Z2344 14),Z3496⟩,⟨(R (R (R u14 Z697 14) u16 16) u142 142),Z1770,Z2600,Z3901⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1908 37),Z2797,Z4047⟩⟩,⟨⟨(R u1 Z104 1),(R u121 (R u91 Z1265 91) 121),Z2181,Z3231⟩,⟨(R u65 Z450 65),(R u32 Z1562 32),Z2390,Z3555⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,Z2647,Z3990⟩,⟨Z1041,(R u37 Z1961 37),(R u128 (R u120 Z2887 120) 128),Z4092⟩⟩,⟨⟨(R u12 Z155 12),Z1335,(R Z2222 u123 123),(R u128 (R u120 Z3304 120) 128)⟩,⟨Z495,(R u37 (R u1 Z1672 1) 37),Z2435,Z3651⟩,⟨Z924,(R (R Z1844 u44 44) u164 164),(R u120 Z2679 120),Z4007⟩,⟨(R u21 Z1077 21),Z2022,(R u57 Z2928 57),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R u57 Z2080 57),(R u121 Z2980 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1446 u76 76) u96 96),(R u101 Z2310 101),Z3380⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1751,(R (R Z2567 u58 58) u178 178),Z3821⟩,⟨(R u91 Z980 91),(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4152 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,Z2152,(R u121 Z3150 121)⟩,⟨Z405,(R u32 (R u14 Z1503 14) 32),Z2361,Z3503⟩,⟨(R u79 Z773 79),Z1775,(R (R Z2618 u59 59) u179 179),Z3908⟩,⟨Z1020,(R u37 Z1912 37),Z2824,Z4080⟩⟩,⟨⟨(R u65 Z126 65),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z462 12),(R u91 (R u79 Z1596 79) 91),(R Z2406 u15 15),Z3608⟩,⟨Z896,Z1813,Z2655,Z3994⟩,⟨(R u21 Z1049 21),(R Z1983 u167 167),(R u128 (R u120 Z2899 120) 128),Z4098⟩⟩,⟨⟨(R u12 Z161 12),Z1339,Z2254,Z3318⟩,⟨(R (R Z508 u76 76) u78 78),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨Z930,Z1851,(R u120 Z2684 120),(R Z4013 u62 62)⟩,⟨(R u21 Z1082 21),(R Z2035 u56 56),(R u121 Z2933 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4121,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1107 85),(R u120 Z2049 120),(R u121 Z2942 121)⟩,⟨Z179,(R u91 Z1378 91),(R Z2272 u76 76),Z3325⟩,⟨(R (R Z538 u15 15) u27 27),Z1724,Z2488,Z3692⟩,⟨Z943,Z1867,Z2689,Z4020⟩⟩,⟨⟨⟨Z35,(R Z4139 u62 62),Z35,Z35⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u128 Z3097 128)⟩,⟨(R u79 Z343 79),(R u21 Z1458 21),Z2325,Z3430⟩,⟨(R u79 Z657 79),Z1756,Z2588,Z3866⟩,⟨Z992,(R u101 Z1896 101),(R (R Z2777 u56 56) u62 62),Z4039⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4159 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1224 120),Z2164,(R u128 Z3199 128)⟩,⟨(R u1 Z421 1),Z1544,(R Z2377 u78 78),Z3521⟩,⟨Z830,Z1789,Z2636,(R Z3916 u62 62)⟩,⟨Z1029,(R u101 Z1936 101),(R u120 Z2839 120),Z4085⟩⟩,⟨⟨Z139,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2205,(R Z3263 u123 123)⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2420,Z3633⟩,⟨Z904,Z1825,Z2663,Z3999⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R u128 (R u120 Z2905 120) 128),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4125,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1111 85),Z2055,(R u121 Z2973 121)⟩,⟨(R Z188 u76 76),(R (R u91 Z1391 91) u123 123),(R u37 Z2278 37),Z3351⟩,⟨(R u91 (R u79 Z555 79) 91),Z1729,Z2537,Z3756⟩,⟨(R u91 Z967 91),(R u37 Z1874 37),Z2693,Z4024⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2135,(R u57 Z3118 57)⟩,⟨(R (R Z378 u16 16) u136 136),(R u85 Z1482 85),(R u14 Z2336 14),Z3491⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1761,Z2592,Z3898⟩,⟨(R (R Z1011 u28 28) u148 148),Z1905,(R u120 Z2793 120),Z4043⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1242 57),Z2168,Z3225⟩,⟨(R u65 Z441 65),(R (R Z1552 u78 78) u96 96),Z2385,Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1798,(R Z2644 u123 123),Z3983⟩,⟨Z1038,Z1958,Z2850,Z4089⟩⟩,⟨⟨(R u12 Z150 12),Z1328,(R Z2219 u123 123),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u14 Z477 14),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u79 Z2427 79),Z3644⟩,⟨Z921,(R (R Z1839 u44 44) u164 164),Z2676,Z4003⟩,⟨(R u85 Z1073 85),Z2011,(R u57 Z2925 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),(R u57 Z2070 57),(R u121 Z2977 121)⟩,⟨Z285,(R u91 Z1424 91),(R u37 Z2290 37),Z3373⟩,⟨(R u12 Z567 12),Z1737,(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨(R u91 Z971 91),(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37),Z4028⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1196 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z387,Z1496,(R u14 Z2347 14),Z3498⟩,⟨(R u79 Z752 79),Z1771,Z2613,Z3904⟩,⟨Z1016,(R u37 Z1909 37),Z2804,(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1268 121),Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z455,(R (R Z1579 u15 15) u27 27),Z2394,Z3557⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,Z2649,Z3991⟩,⟨(R u21 Z1045 21),(R u37 Z1969 37),(R u128 (R u120 Z2893 120) 128),Z4093⟩⟩,⟨⟨(R u12 Z156 12),Z1336,Z2250,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z505,(R u37 (R u1 Z1677 1) 37),Z2437,Z3661⟩,⟨Z925,Z1846,(R u120 Z2680 120),Z4008⟩,⟨(R u21 Z1078 21),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1144 21),(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨(R (R Z321 u5 5) u15 15),Z1447,(R u101 Z2311 101),Z3388⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1752,Z2574,Z3823⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z4033⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1215 120),Z2154,Z3155⟩,⟨Z406,(R u32 Z1511 32),Z2366,Z3505⟩,⟨(R u79 Z775 79),Z1782,(R (R Z2619 u59 59) u179 179),Z3909⟩,⟨Z1021,(R u37 Z1913 37),(R Z2829 u56 56),Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3239 128)⟩,⟨(R u12 Z463 12),(R u91 Z1597 91),(R Z2408 u15 15),Z3610⟩,⟨Z898,Z1814,Z2656,Z3995⟩,⟨(R u21 Z1052 21),(R u101 Z1985 101),(R u128 (R u120 Z2900 120) 128),(R Z4099 u62 62)⟩⟩,⟨⟨Z164,Z1340,Z2257,Z3319⟩,⟨(R (R Z511 u76 76) u78 78),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3670⟩,⟨Z932,Z1852,(R u120 Z2685 120),(R Z4014 u62 62)⟩,⟨(R u21 Z1083 21),(R Z2037 u56 56),(R u121 Z2934 121),Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
