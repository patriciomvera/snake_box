import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702671) (lf 136903762043093) (lf 3522869)) (node (lf 792713258540826760) (lf 101717107974313) (lf 1071984270166999238) (lf 3539303)) (node (lf 103914386137229) (lf 1630403) (lf 17248690353) (lf 12080930868)) (node (lf 127005338443943) (lf 1695823) (lf 1153061709118423230) (lf 15302418532))) (node (node (lf 10000343173) (lf 11879686289) (lf 69825364451415) (lf 3375433)) (node (lf 12013756563) (lf 12550824091) (lf 1925227) (lf 3219847)) (node (lf 122058542629006) (lf 1026932878448541828) (lf 2056371) (lf 1925283)) (node (lf 1333091880732508196) (lf 1712209) (lf 3260675) (lf 15772319828))) (node (node (lf 13355835527) (lf 1482805) (lf 17114587351) (lf 3391829)) (node (lf 117110136283269) (lf 139100905971869) (lf 16980484301) (lf 1335440)) (node (lf 55528894308389) (lf 4765294601) (lf 8389615675) (lf 15771959336)) (node (lf 1433773) (lf 14698586323) (lf 3408153) (lf 139653278580836))) (node (node (lf 86321394720901) (lf 30239992635415) (lf 13134568224772871192612) (lf 3318163)) (node (lf 14429642887) (lf 17114325179) (lf 16040714415) (lf 1335452)) (node (lf 125906229436549) (lf 1794243) (lf 14020088513050138345532) (lf 12214362166)) (node (lf 11879686285) (lf 118761551593620) (lf 3457321) (lf 11879686285)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 1794139) (lf 3473719)) (node (lf 936845489248256136) (lf 101717040857256) (lf 1071983720075411622) (lf 3342701)) (node (lf 103364630364300) (lf 5704884293) (lf 1153052362329948336) (lf 1335363)) (node (lf 100617059360903) (lf 6375989319) (lf 17249067261) (lf 1597547))) (node (node (lf 13221601413) (lf 3691421747) (lf 14967070935) (lf 3490121)) (node (lf 3556941843) (lf 4094124085) (lf 1007723) (lf 3441021)) (node (lf 303139) (lf 6912860231) (lf 137454121795762) (lf 16912769148)) (node (lf 101716168335525) (lf 14027448465) (lf 3416479) (lf 125358687682646))) (node (node (lf 7305658333200028598407) (lf 1387137825643986964) (lf 17181688024) (lf 3539285)) (node (lf 3691175955) (lf 1135011022429847708) (lf 139104127590573) (lf 1179715)) (node (lf 88253503491431971867082756) (lf 180325276237832) (lf 16980599003) (lf 100067638165556)) (node (lf 1532079) (lf 14698569875) (lf 3162395) (lf 138553901154406))) (node (node (lf 112710479126669) (lf 1396149973036613654) (lf 1062977070778040516) (lf 3342691)) (node (lf 188437) (lf 17114325167) (lf 9372022478413690945710) (lf 1597596)) (node (lf 1368103) (lf 5436448837) (lf 1153060609606910140) (lf 125356540198966)) (node (lf 15906218149) (lf 1540282755446358086) (lf 3195179) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 3288719401) (lf 14698569883) (lf 3440955)) (node (lf 3422740499) (lf 1531963) (lf 16712016103) (lf 3482023)) (node (lf 14966546575) (lf 6778560517) (lf 1007699) (lf 14362001443)) (node (lf 6715398561535624495238) (lf 14966989007) (lf 2105599) (lf 16912449603))) (node (node (lf 1105927) (lf 3691405331) (lf 17114587351) (lf 3244363)) (node (lf 5704425477) (lf 8389107765) (lf 2056427) (lf 3383707)) (node (lf 1351843) (lf 56630687948871) (lf 140754200363224) (lf 100066832859176)) (node (lf 8560118009301034123428) (lf 1712273) (lf 3522821) (lf 16644751446))) (node (node (lf 2751537159) (lf 101716973625493) (lf 1859683) (lf 3473751)) (node (lf 5838921751) (lf 8523341883) (lf 69826438291503) (lf 15302000740)) (node (lf 99517413531813) (lf 745551) (lf 16846119099) (lf 117659824472116)) (node (lf 1417261) (lf 51132995510293) (lf 3227941) (lf 16912449643))) (node (node (lf 918828892453707908) (lf 105015777091735) (lf 1062977070777794724) (lf 3457381)) (node (lf 10537361555) (lf 499761) (lf 17248936113) (lf 15436316774)) (node (lf 56628540153895) (lf 7315497029) (lf 2089087) (lf 16644489270)) (node (lf 1433647) (lf 119311441649815) (lf 3211569) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 11879702697) (lf 68725718556749) (lf 3473729)) (node (lf 14161191059) (lf 12685107355) (lf 15638241449) (lf 3539315)) (node (lf 14966841487) (lf 117111747289221) (lf 679987) (lf 15435874339)) (node (lf 1384489) (lf 16040845519) (lf 2105593) (lf 117661971955796))) (node (node (lf 10134560903) (lf 12148170899) (lf 2089183) (lf 3178833)) (node (lf 117108525670547) (lf 139100906021045) (lf 13429720636300764741676) (lf 3506559)) (node (lf 1351717) (lf 127008023044231) (lf 1153058409375531192) (lf 117659019165736)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 3293453) (lf 15301697636))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 1876069) (lf 3277149)) (node (lf 12282159251) (lf 69823216705591) (lf 16040911055) (lf 2031760)) (node (lf 125905424130181) (lf 1794253) (lf 68726792364093) (lf 15772057652)) (node (lf 4094009381) (lf 1531274456545656852) (lf 3309863) (lf 16913465468))) (node (node (lf 13892968591) (lf 855785096552530070) (lf 1612349146651181094) (lf 3408231)) (node (lf 120409073885339) (lf 581699) (lf 15906513073) (lf 17046929534)) (node (lf 56628540137479) (lf 15906480325) (lf 1720444884831944766) (lf 14228676692)) (node (lf 7449468967) (lf 972895731106496662) (lf 3391797) (lf 7449468967))))) (node (node (node (node (lf 1106053) (lf 16040468655) (lf 16711885015) (lf 3359031)) (node (lf 936828446616682632) (lf 136901614297269) (lf 1071984270166999206) (lf 3178861)) (node (lf 846763051944411276) (lf 1728707) (lf 1153052362330144976) (lf 12214255651)) (node (lf 100616656707719) (lf 5436465223) (lf 1153061708313116862) (lf 15435874371))) (node (node (lf 11074084997) (lf 11879653521) (lf 69825364418639) (lf 3408201)) (node (lf 14161240211) (lf 16845856923) (lf 893035) (lf 3375485)) (node (lf 122058542596238) (lf 1026937276495052932) (lf 1859795) (lf 2031651)) (node (lf 1333088032240467976) (lf 184723389923404) (lf 3293443) (lf 16644735060))) (node (node (lf 11208417415) (lf 29140480991253) (lf 14967054545) (lf 3424597)) (node (lf 954848892909928580) (lf 139100905906333) (lf 16980484269) (lf 11275468840)) (node (lf 55528088969221) (lf 180325276237892) (lf 8523833435) (lf 16644374568)) (node (lf 1532077) (lf 14295916691) (lf 3473689) (lf 15435915366))) (node (node (lf 95117487743109) (lf 1396149973036711974) (lf 1603340847750348836) (lf 3342687)) (node (lf 14429905047) (lf 12819292335) (lf 140203773452495) (lf 11275567144)) (node (lf 6641602578041397330052) (lf 1925339) (lf 1711436585126035516) (lf 13087719478)) (node (lf 15906250925) (lf 1761367) (lf 3506473) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 6376104027) (lf 3506487)) (node (lf 936845489248239752) (lf 136351858475188) (lf 15638257893) (lf 3211631)) (node (lf 103364630315148) (lf 6778626117) (lf 1153052362061512880) (lf 1597603)) (node (lf 127005875364007) (lf 7449731143) (lf 17249067261) (lf 1925315))) (node (node (lf 11074183301) (lf 3959857203) (lf 17114587355) (lf 3539273)) (node (lf 5704425491) (lf 8389107771) (lf 1941739) (lf 3506557)) (node (lf 319523) (lf 6912925767) (lf 141303956185273) (lf 17046683683)) (node (lf 101716705222823) (lf 1712333) (lf 3449251) (lf 126458199326806))) (node (node (lf 1122313) (lf 1387141674136010772) (lf 17181688016) (lf 3359063)) (node (lf 5838659603) (lf 1135011022027194524) (lf 9298226494919463764140) (lf 1597584)) (node (lf 88255274414894044227608610) (lf 180325276221448) (lf 16980598971) (lf 12080144436)) (node (lf 1925295) (lf 8043744303020015894674) (lf 3195163) (lf 139653412798566))) (node (node (lf 112711552868493) (lf 11437260579116744491030) (lf 1062977070778040484) (lf 3375461)) (node (lf 172041) (lf 1144019321196298414) (lf 17248936173) (lf 14228357204)) (node (lf 30239724216359) (lf 6241787981) (lf 140754468946108) (lf 126456051843126)) (node (lf 12684992653) (lf 1540282755446358038) (lf 3244331) (lf 12684992653)))) (node (node (node (lf 1597587) (lf 3288703017) (lf 16846119067) (lf 3350935)) (node (lf 10134659219) (lf 94905178124558541550665754) (lf 15638257833) (lf 3359091)) (node (lf 12819030159) (lf 55531042086981) (lf 1007667) (lf 14362632278)) (node (lf 8486322024707362447522) (lf 14966972615) (lf 17249050873) (lf 16913031292))) (node (node (lf 4764803079) (lf 92484965266054652776169490) (lf 1827031) (lf 3260747)) (node (lf 5704687637) (lf 8389107757) (lf 1941613) (lf 3408255)) (node (lf 1368227) (lf 56630687883271) (lf 140754200363192) (lf 11274838056)) (node (lf 8560081976655523119240) (lf 1728595) (lf 3547567) (lf 138552827412566))) (node (node (lf 2751537157) (lf 846777897163571364) (lf 6913040483) (lf 3490135)) (node (lf 47832446984211) (lf 4228309039) (lf 13503516619794991923246) (lf 15436218470)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 9372081034554964132026) (lf 125356405981236)) (node (lf 3288703013) (lf 1531274456545771588) (lf 3309861) (lf 16913358972))) (node (node (lf 9731956871) (lf 101717107859607) (lf 1892455) (lf 3506533)) (node (lf 12550643867) (lf 175926021685296) (lf 15906709713) (lf 1278059)) (node (lf 56627600613383) (lf 7315628109) (lf 69827243532351) (lf 138550679928886)) (node (lf 4228259887) (lf 122609976533143) (lf 3309873) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 11879702673) (lf 1567303803656110156) (lf 3506497)) (node (lf 10403111059) (lf 16845873339) (lf 136904835899561) (lf 3252619)) (node (lf 104463940632718) (lf 125907840311429) (lf 1666398938913718322) (lf 15436374118)) (node (lf 26940786663461) (lf 14966972559) (lf 3195139) (lf 125358553464916))) (node (node (lf 11208302727) (lf 12550856883) (lf 14967070935) (lf 3211601)) (node (lf 117110136283283) (lf 139100906021021) (lf 16980484325) (lf 3539327)) (node (lf 29140078370853) (lf 963883583311200390) (lf 2056315) (lf 125355600674856)) (node (lf 385069) (lf 6107619411) (lf 3326221) (lf 15772450916))) (node (node (lf 92918464454789) (lf 846777897163456660) (lf 1603340847750594628) (lf 3342685)) (node (lf 14429642899) (lf 69823216672815) (lf 16040911023) (lf 16912613500)) (node (lf 99517413499013) (lf 1695939) (lf 1711436586065690716) (lf 16644472884)) (node (lf 7315234853) (lf 118761551708356) (lf 3326247) (lf 17047683198))) (node (node (lf 927837190414786694) (lf 828762948696850582) (lf 1612345298024710182) (lf 3424615)) (node (lf 981886983818403986) (lf 680003) (lf 17248886993) (lf 11274616867)) (node (lf 88858040197222780681601030) (lf 13758931085) (lf 1720444884026638398) (lf 14362001475)) (node (lf 7449600047) (lf 999917878962077846) (lf 3424565) (lf 7449600047))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 16711885013) (lf 3408183)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 1044962122311188646) (lf 3244397)) (node (lf 86321998758028) (lf 1859779) (lf 1153052362330144944) (lf 12215148598)) (node (lf 127005875314855) (lf 6376005711) (lf 1148555359906676926) (lf 15436636262))) (node (node (lf 13221568645) (lf 797232803100295312) (lf 1576312102422495310) (lf 3424585)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 909419) (lf 3391869)) (node (lf 999903581216882830) (lf 1630279) (lf 1859763) (lf 2031779)) (node (lf 1333091880732508168) (lf 1712335) (lf 3326211) (lf 138552693194836))) (node (node (lf 13355901063) (lf 1387141674136125476) (lf 140752388292816) (lf 3473749)) (node (lf 954862087049461892) (lf 1135011022429913260) (lf 15906480301) (lf 12080775220)) (node (lf 55528894341157) (lf 1477224662940811272) (lf 8523833403) (lf 138549740404776)) (node (lf 1925293) (lf 14698602707) (lf 3490073) (lf 15772467302))) (node (node (lf 112709673787525) (lf 1396149973036711958) (lf 130307766132901) (lf 3514795)) (node (lf 118209782145159) (lf 140200551833775) (lf 140203773452463) (lf 12080873524)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 139105067180221) (lf 116560447045686)) (node (lf 12684992677) (lf 52232641470535) (lf 3522857) (lf 12684992677)))) (node (node (node (lf 1335431) (lf 8781505959783715618958) (lf 6376087635) (lf 3522871)) (node (lf 1204243) (lf 136351858475176) (lf 136904835916005) (lf 3285391)) (node (lf 10403111055) (lf 6778691653) (lf 1153051262549885104) (lf 14227767331)) (node (lf 127005338427527) (lf 7449862223) (lf 17249067257) (lf 2031683))) (node (node (lf 13221666949) (lf 3557187603) (lf 1827035) (lf 3162443)) (node (lf 46732801122323) (lf 68723570860085) (lf 1958123) (lf 3539325)) (node (lf 417827) (lf 5839052807) (lf 141303956054201) (lf 17046986878)) (node (lf 101716168335497) (lf 14027432081) (lf 3490053) (lf 14362173526))) (node (node (lf 2751537159) (lf 103916265447589) (lf 140752388292816) (lf 3408215)) (node (lf 3691175943) (lf 1564735) (lf 1957999) (lf 14228258900)) (node (lf 88255274378863047984037892) (lf 647245) (lf 17114816731) (lf 13087703092)) (node (lf 1532067) (lf 1744981) (lf 3326235) (lf 2031723))) (node (node (lf 112710479093893) (lf 101717107957911) (lf 1044961022799544484) (lf 3391845)) (node (lf 153933104447496) (lf 516157) (lf 16040960209) (lf 14362574934)) (node (lf 56628003282983) (lf 7315529805) (lf 139105000063164) (lf 12214689846)) (node (lf 15906349229) (lf 1540278906820018198) (lf 3309867) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 1369121227842879528) (lf 1126021967331868826) (lf 3375425)) (node (lf 10403094675) (lf 12819341499) (lf 136904835915945) (lf 3391859)) (node (lf 14966513807) (lf 55531042021381) (lf 811091) (lf 15301640227)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 17249050873) (lf 17046683715))) (node (node (lf 2617434119) (lf 12282405043) (lf 17114587343) (lf 3293515)) (node (lf 46732801122309) (lf 68723570810925) (lf 68726792429645) (lf 3441023)) (node (lf 1466531) (lf 127008023109831) (lf 140754200232120) (lf 13087604776)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 3383707) (lf 139652339056726))) (node (node (lf 73733) (lf 846777897163571348) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 47832446984199) (lf 8523341879) (lf 13503584176538449985582) (lf 1179755)) (node (lf 99517145063557) (lf 1695949) (lf 2072701) (lf 126455917625396)) (node (lf 3288702989) (lf 1531274456545771540) (lf 3326245) (lf 17046683755))) (node (node (lf 11745239183) (lf 105015642742935) (lf 61029808136231) (lf 3539301)) (node (lf 14698127515) (lf 1597507) (lf 15906709681) (lf 2031772)) (node (lf 30239724199943) (lf 14027432133) (lf 1720444884832075870) (lf 139650191573046)) (node (lf 7449485359) (lf 999917878962176198) (lf 3309875) (lf 7449485359)))) (node (node (node (lf 78582687194285503361908741) (lf 97318390276241) (lf 1567320846287716428) (lf 3522881)) (node (lf 12013723795) (lf 12819325083) (lf 16712016041) (lf 3449251)) (node (lf 122056126677134) (lf 125908377182341) (lf 2056419) (lf 1925155)) (node (lf 22542605918217) (lf 16040714383) (lf 3227907) (lf 126458065109076))) (node (node (lf 13355786375) (lf 12282388627) (lf 17114587355) (lf 3342673)) (node (lf 99516339626117) (lf 103915996946589) (lf 15906676941) (lf 1278096)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 8523849851) (lf 126455112319016)) (node (lf 876603) (lf 5839151123) (lf 3277079) (lf 16644866148))) (node (node (lf 92368171745412) (lf 1499191) (lf 1603340847750594596) (lf 3211615)) (node (lf 118209782145171) (lf 12819325111) (lf 17114718415) (lf 17046831230)) (node (lf 125906229502117) (lf 1794255) (lf 1711436586065690684) (lf 138550545711156)) (node (lf 11879686309) (lf 118761551708308) (lf 3375401) (lf 139654889193596))) (node (node (lf 114908697043081) (lf 855785096552431766) (lf 128108608413863) (lf 3457383)) (node (lf 86322065875085) (lf 811075) (lf 17248886961) (lf 11275624488)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 1153061709118554334) (lf 14362894422)) (node (lf 11879702695) (lf 999917328870719638) (lf 3473717) (lf 11879702695))))) (node (node (node (node (lf 1335429) (lf 11745419407) (lf 136354006221012) (lf 3424567)) (node (lf 936845489248256140) (lf 136901614280873) (lf 1071984270166769830) (lf 3309933)) (node (lf 103364630364308) (lf 1613893) (lf 1071986469257216176) (lf 1597475)) (node (lf 127004935774343) (lf 7449747535) (lf 141304359002361) (lf 1925187))) (node (node (lf 11074117765) (lf 1466419) (lf 1576329145188302926) (lf 3457353)) (node (lf 1220629) (lf 1548349) (lf 876643) (lf 3416479)) (node (lf 1335331) (lf 5839118407) (lf 1728691) (lf 16912449571)) (node (lf 1333091880732491784) (lf 14027448465) (lf 3350935) (lf 139652204838996))) (node (node (lf 13356032135) (lf 1387141674136125460) (lf 14899937488) (lf 3490133)) (node (lf 1237015) (lf 1135011022429913244) (lf 139104127590605) (lf 12214992950)) (node (lf 55528894275589) (lf 180324605132808) (lf 17114833147) (lf 139649252048936)) (node (lf 1433763) (lf 14430134419) (lf 3522841) (lf 16644882534))) (node (node (lf 95118293082253) (lf 1396146124410372118) (lf 130307497435301) (lf 3228003)) (node (lf 963870385950048390) (lf 17114325175) (lf 131407143362735) (lf 12215091254)) (node (lf 8412526040113556504708) (lf 1679437) (lf 140754468946156) (lf 117659958689846)) (node (lf 11611185293) (lf 52232641372183) (lf 3162411) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 1450033) (lf 14967070931) (lf 3391803)) (node (lf 1812127763) (lf 136351858458792) (lf 128108608659625) (lf 3342703)) (node (lf 12819062927) (lf 5704818693) (lf 1007715) (lf 14228414548)) (node (lf 127005875298439) (lf 14027448519) (lf 17249067257) (lf 2031811))) (node (node (lf 13221798021) (lf 3959873587) (lf 14967038159) (lf 3195211)) (node (lf 3556941829) (lf 4094074925) (lf 1925347) (lf 3359103)) (node (lf 811043) (lf 6912794631) (lf 136904835801273) (lf 98967321215016)) (node (lf 101716168319113) (lf 14027432081) (lf 3514795) (lf 15772336214))) (node (node (lf 73735) (lf 103916265447573) (lf 17181638864) (lf 3424599)) (node (lf 5838659591) (lf 4228341815) (lf 69826438291535) (lf 14362476630)) (node (lf 88255274414894044026257412) (lf 745549) (lf 17114816699) (lf 116560312827956)) (node (lf 1053944579064430754) (lf 51132995624981) (lf 3178789) (lf 2031851))) (node (node (lf 112711552966797) (lf 105015777091751) (lf 1062975421309026468) (lf 3424613)) (node (lf 155037179535378) (lf 516145) (lf 17248936145) (lf 15302099044)) (node (lf 30239321546759) (lf 6241755205) (lf 140754468831420) (lf 15772074038)) (node (lf 15906218125) (lf 1540282755446259734) (lf 3326251) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 97318524493969) (lf 68725718605909) (lf 3408193)) (node (lf 12013707411) (lf 12685107379) (lf 16712016101) (lf 3506547)) (node (lf 14966841495) (lf 125908377247941) (lf 811059) (lf 15302156388)) (node (lf 8486322024707295297670) (lf 13893165199) (lf 2105597) (lf 17047249022))) (node (node (lf 4764917767) (lf 12550840499) (lf 1827023) (lf 3342667)) (node (lf 99516339626131) (lf 103916399665309) (lf 68726792429613) (lf 3473791)) (node (lf 1859747) (lf 127007486173319) (lf 136904768684216) (lf 116559507521576)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 3195149) (lf 126459138850916))) (node (node (lf 335881) (lf 828761849185206420) (lf 15504023779) (lf 3178845)) (node (lf 10256777044238822162438) (lf 8523341871) (lf 17114718439) (lf 1925264)) (node (lf 125906229469349) (lf 1679555) (lf 68727732019293) (lf 12080472116)) (node (lf 7315267629) (lf 1531270608053633044) (lf 3227943) (lf 17047576702))) (node (node (lf 13892722831) (lf 855785096552530086) (lf 1612349146651181126) (lf 3359079)) (node (lf 120407060603027) (lf 565315) (lf 17248919761) (lf 16912711804)) (node (lf 56628540203047) (lf 15906513101) (lf 1720444884832075838) (lf 14227767363)) (node (lf 4228243495) (lf 999917878962176150) (lf 3375413) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 11879686313) (lf 1826911) (lf 3547567)) (node (lf 14161207443) (lf 16845889723) (lf 1117020816129425576) (lf 3187075)) (node (lf 122058542629014) (lf 954875284410613892) (lf 2056403) (lf 1335403)) (node (lf 10920688686960707141640) (lf 8781650092566125265038) (lf 3252619) (lf 14227955796))) (node (node (lf 11208351879) (lf 6863008549520194945170) (lf 14967038159) (lf 3375445)) (node (lf 117110136348821) (lf 139100905971885) (lf 15906676909) (lf 1179683)) (node (lf 29139809902597) (lf 1035945575395639430) (lf 8389615707) (lf 11275165736)) (node (lf 10994736881380318609442) (lf 14430150867) (lf 3375385) (lf 138553766936676))) (node (node (lf 147339658756109) (lf 34638307680295) (lf 1603336999258325028) (lf 3293535)) (node (lf 12282159239) (lf 140200551866551) (lf 17114718383) (lf 1277987)) (node (lf 125905692565637) (lf 1925327) (lf 1711436586065559612) (lf 139650057355316)) (node (lf 12685025453) (lf 117112082825364) (lf 3408169) (lf 12685025453))) (node (node (lf 114910844559501) (lf 855784546461073558) (lf 131407143297191) (lf 3506535)) (node (lf 103914386186381) (lf 1614019) (lf 15638077617) (lf 12080021539)) (node (lf 100617059377319) (lf 1062963875027648652) (lf 1153061709118554302) (lf 15301640259)) (node (lf 12819243183) (lf 14564384981) (lf 3506485) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x96a3efc32b07d1 0x56e05e815b057a 0x96a3f0c23504f1 0x15e23f1c0bd02aa) (w 0xed41f547e58a7a 0x1fa628885788fcf 0x10dc0918045073d 0x19b23f5c1ff0406)) (q (w 0x2cc12347ed8d4e 0x192a3f8c2290fdf 0x1fd631087f38d62 0x1fde195834707de) (w 0x1a923fcc6b10c05 0x147c2be47fb8d4e 0x12ec01683208ffb 0x15242b383db07ba))) (q (q (w 0x1fcc2df47ff8782 0x15e428982649003 0x16ac2d786b50c16 0xd92401c64f0ca6) (w 0xfaa402c437085a 0x147c1ee48078a32 0x151c2b348098ace 0x20361da83d49017)) (q (w 0x202a407c6b10d5d 0x1d743af88118b0e 0x114c23b48138eb6 0x192c358863e902b) (w 0x20663538616902f 0x18ba40dc4bb1015 0x151c2b5481d8d42 0x208640b83d6903f)))) (q (q (q (w 0x1a4e2da86930a35 0x17ea411c2e9039d 0x1a4432848258d3a 0x1fe42fb48278cfa) (w 0x20ae28a845e9053 0x1902416c2e704f1 0x16d42fb482f8d4e 0x206640c85f88b6b)) (q (w 0xfda418c69d0c85 0xb542bc48338866 0x20de2c5881e906b 0x9222e5c6a10b95) (w 0x12ec2b748398452 0x17b433086349077 0x95241ec1bf06a6 0x210605d883f8472))) (q (q (w 0x17be0df85a70bdd 0x117a421c3bf07b9 0xb042b548458a2e 0x21260ee81ce908f) (w 0x52425c6a70bf1 0x15ba3c7c7250f1e 0x19942ff484d8982 0xf5c124884f8c8e)) (q (w 0x19c4348864490a3 0x215622f83d710a7 0x73a42bc2c104a9 0x199432342df85be) (w 0x216e2c3853290b3 0x15ba42ec2870a65 0x10cc1fd485f8966 0x218e358867690c3))))) (q (q (q (q (w 0x149c13d48658cd6 0x21a62a4841490cf 0x6fa435c51907ad 0x3d408e45ed8bda) (w 0xf2407b841490db 0x1fa63f483ea81ef 0x1aa242bc23510ad 0x21be1238825904a)) (q (w 0x98a438c69d0d51 0x1a9c2ef487385aa 0x154429448758bf2 0xd4c40e868a90ef) (w 0x1a74327468b89a6 0xfa443cc6b50c9f 0x189634e862490f7 0x181a43ec5470af9))) (q (q (w 0x98c303c6b50d3a 0x1a6c2ce487f8af2 0x220e00085eb1103 0x221615c82bf039d) (w 0xd4c00088810c61 0x221e11482449103 0x188a444c23504ad 0x1052445c6410d4e)) (q (w 0x145c131488d81ea 0x22461148262911f 0xaee15d82c3039d 0xbaa449c14108bd) (w 0x2256091811d053a 0x2922d2c5a70b49 0x145422d45a78472 0x16a4320866d07a6)))) (q (q (q (w 0xb740f281ce8cdb 0x8d43f0825704aa 0x226611d8528912f 0x194a44dc7f30d45) (w 0x227e305889d8cca 0x68241fc0b7107d 0x8ec0e741a18282 0x215e05e88569143)) (q (w 0x14a2451c51507ad 0xac412348a58a92 0x22a61da83e8914f 0x14141c784c506c9) (w 0x140a455c3010a16 0x78c28148ad898a 0x100429841e38a16 0x140c0f184ca915f))) (q (q (w 0x22ce1c9833a9163 0x22d60fe81ab0321 0x99a45bc54f039d 0x199431448b9913e) (w 0x171e2d985c68c53 0xf4a45dc0570691 0x20c435448bd861a 0x157c28883d4917f)) (q (w 0x16bc35486471183 0x16be2fd85ff0b56 0x16762cf859d0001 0x14642d5864307a9) (w 0x16bc2af82470d52 0x47a2d5c2b10b3f 0xf1443b45fb81e6 0x191e02b83468c87)))))) (q (q (q (q (q (w 0x16aa43bc30d0ea5 0xc343b445ab8166 0xdc61b8855a9187 0x4cc0c588a104f1) (w 0x231605987489143 0x94a463c0a707b1 0x16cc2f248c9846a 0x18362d9860c8bcb)) (q (w 0x20e2465c181039d 0x16cc30048398166 0x180644181be8b67 0x156a441c6230685) (w 0x57446448cd8966 0x22261418888919f 0x16be28985af048d 0x16ae2d582b10166))) (q (q (w 0xf522f5c5eb037d 0x1464468c55b117e 0x143c22d48d38a26 0x18c631883528a1f) (w 0x235615e82b7039d 0x1a941e985110abd 0x962320c5a90c82 0x235e16088470a42)) (q (w 0x23662a6843d1119 0x236e2fc86a70b81 0x177a46ec7ed0c45 0xac12a48df8fda) (w 0x238e0f2825491c3 0x189a472c0b30491 0x2cc37246278d22 0x286050823e91cf)))) (q (q (q (w 0x232211fc88b07ad 0x3cc152488b8506 0x23ae02b86c291d3 0x11aa476c2830fc1) (w 0x20bc2e048ef8992 0x23ce02b81a291e3 0x178247ac7f30bed 0x20041f645e18d22)) (q (w 0x23e645c83ec91ef 0x22da47dc5b311c9 0x4b447248b78962 0x151c2bf48e58252) (w 0x22d609988b491fb 0x92247fc3010675 0x29c1ee490191b6 0x241618e846c9207))) (q (q (w 0x68a483c2b10ab9 0x3c408349098282 0x243602388fe9217 0x157a487c067010d) (w 0x17e435282470a26 0x1a7c2e445a98b52 0x17e611080868b93 0x1a9605c80f10149)) (q (w 0x1772488c2e10b09 0x180e30189138d62 0x47248ac0f5020d 0xefc1fb4095812a) (w 0xa8c1508528922f 0xc041f988b28547 0xd4c40e865c87e7 0xa6614c82c4903b))))) (q (q (q (q (w 0x1ea2a7c54f1221 0x227c1f6407b840e 0xb22135c26b113f 0x27c1e548b383ca) (w 0xb1c0e182ca9223 0xb2e29e8834858f 0xcec1c9838f0895 0xe4e023833b8602)) (q (w 0x15f241ac829048d 0x100c29849198872 0x14ca23ec47d0726 0xde4235491b8506) (w 0xf8248fc46d123b 0x166423e4921860e 0x1ac6358866a88fb 0x924491c51708b9))) (q (q (w 0x142c1bb8504924b 0x24a602b81a4924f 0x12bc3c589110a51 0x11da3c5c4b106c6) (w 0x14d2488c3ed0a2a 0x100c29a492b880a 0x24be03a8088925b 0x14ca498c69d0d69)) (q (w 0x24d624889338b32 0x24de24684570909 0x222a438c8710cdd 0xfd2470c23511c2) (w 0x192a49cc3c50852 0x205c1ea493b9226 0x10e42c0493d8fce 0x250641383ec927f)))) (q (q (q (w 0x70c11b816504a5 0x114023827a8387 0x237646e83469287 0x120a4a2c7f5068d) (w 0x100c19f494788ae 0x19fc23d433f8602 0x9ac32985170cca 0x1a74337426b87da)) (q (w 0x19be429845a8ca7 0x15a22dac5b50d5d 0x24c433d46af8966 0x1d343ac88049263) (w 0x19f6348867c900b 0x25261da887707ad 0x11324a5c3a50899 0x10bc226494d8866))) (q (q (w 0x10a4224494f874a 0x19de489867692a3 0x158623188710ac1 0x21c60b480c704f5) (w 0x14e2338c6910ce1 0x22ca348c5990922 0x22ce12b8255052a 0x952489c0750419)) (q (w 0x29c2b589538a42 0x1abc231495587ae 0x96c12a81390a42 0x255e0c582768d5f) (w 0x2566259830706fd 0x96a48bc3ff122d 0x41a4adc0210046 0x10c0c8495d81e6))))))) (q (q (q (q (q (q (w 0x15a213ac20504ea 0xed43d5495f8976 0x1ac432549618f3a 0xc341f6845f0c97) (w 0x2122358c4530656 0xf4242484983fe 0x2596292825292c7 0xfea2d2c5a50001)) (q (w 0x122c24249678862 0xec13d496988ae 0x25b6195826a92d7 0xb7a4b7c0750245) (w 0x72416442df85ca 0x25c60b082568593 0x15fc4b9c20904ed 0x9ea4bac54705ca))) (q (q (w 0x25de11a87e1040a 0x95a4bcc45308f1 0x10c41fb48e391c6 0x25f611f834692f7) (w 0x18724bfc29b0a51 0x81c091461d8c3e 0x22a4c0c2e304fa 0x9c08549838762)) (q (w 0xcac229847a930b 0x262643c83ea930f 0x157a44bc977112d 0x25d4442498b8a7a) (w 0xfc040498d846a 0xc061498f8076 0x10c13b49918016 0x19ee34e867a9327)))) (q (q (q (w 0x120234ec41f0891 0xed449e499588ae 0x265e29e8576927b 0x160c2c084df116d) (w 0x135c2a788231333 0x159c28e846e9047 0x73c17085809337 0xc343df499d916e)) (q (w 0x9c0f38164933f 0x1ee01f807a9343 0x268213ac13304e9 0x4cc0c949a18262) (w 0x154e25885528327 0xcf2274c4ad09d1 0xc0c1e5433d8602 0xc7e17f831e8797))) (q (q (w 0xc8a190c2ff0641 0x4cc0c8432385fe 0x65e09981968323 0x132a0cac1330329) (w 0x4c40b244cb8956 0x58e098816282cb 0x2820b3c13102cd 0x4c442440a18542)) (q (w 0x12e625184b88543 0x5f20bdc12b02f5 0x4b4119417d8256 0x52609481488467) (w 0x134a26ac4a509a9 0x129c22a44d3894a 0x536094814c88ab 0x52a0a7c129029d))))) (q (q (q (q (w 0xa0c470414b8252 0x23862ca892a9093 0x70a455c1c51155 0xd843ff41c3839a) (w 0x80610087ea839b 0x22d1c5a30001 0x1684000459b8b36 0x16862d6801c8003)) (q (w 0x6fa00ec5b10039 0x17a40df45ad8bce 0x8ce2fa8232837f 0xa4a2d8c60f0525) (w 0x18b41a942938c22 0x17a631783528bcf 0xd4a2fac63306a5 0x18dc1a9460f8c6a))) (q (q (w 0x1846333845486a7 0x146a22ac66908a9 0x1a6428d462d8d2a 0x146e34b851a8c5f) (w 0x18b22d8c6a70b61 0x19942e2462d8d4e 0x168633285a08b8b 0x16b200ec61f0039)) (q (w 0x1a7c2f345ad8d3e 0x16de35085b68bcf 0x6fa2cdc6a10b35 0x1a842f441bf8d42) (w 0x174634d85d08bd3 0x18422ebc69b0bad 0x1a3400046118d36 0x17d634685f48003)))) (q (q (q (w 0x197a2dcc6610b71 0x19842d1461f8cc2 0x183e330860e8b47 0x17322eac6130ba9) (w 0x184c2ed45cd8c26 0x16ee30985ba8bb7 0x521adc35b0029 0xbfc00a43038606)) (q (w 0x184e383801485ff 0x52319c7890029 0xc0400a42f585ea 0xc1618280148603) (w 0x521abc3570029 0x1cd400a436186c2 0x18de3c080148c6b 0x5232fc7790029))) (q (q (w 0x1e5c00a46618f26 0x199e3be80148ccb 0x52334c7630029 0x1d3400a468d8f0a) (w 0x1a5e36580148d2b 0xd9200ac6e90029 0x1c2c1b240138026 0x2600483648d33)) (q (w 0x1a62007c00f06c9 0x4d405043658e42 0x184e09386128143 0xbd2319c71f0c65) (w 0x4dc18242f58e12 0x11560978454860b 0x18d2308c12f0c21 0x1c5c31b46358dfa)))))) (q (q (q (q (q (w 0x197e387865e8c6f 0x1992330c7290cc1 0x1c4c33346658e5a 0x19a638286688ccf) (w 0x1a52346c71b0d19 0x1b0434b46958e02 0x5637080148d2f 0x73234cc8a104f9)) (q (w 0x50449241cd86b2 0x1a7e0a084628d37 0x1a860a088450489 0x1a9e116822b0c01) (w 0x4fe1258247027e 0x1a8642587ed0d41 0x2400780130f1d 0x248c12246c18f9e))) (q (q (w 0x1ba60c284848d97 0x1aec383c60d04c9 0x12f41d585028e13 0x1c8619587548e17) (w 0xfbc1de832d0b39 0xc343e0473587d6 0x1d8e40187e68e9b 0x94a3bcc30707bd)) (q (w 0x70c11b877d8056 0x1e064d0810a8387 0x1e161dc83b71101 0x145412d813908bd) (w 0x1fb41ec83d3014e 0x21ac1234789905e 0x167a3c9c84b105e 0x5cc300459f8b5e)))) (q (q (q (w 0x151c2c045af82da 0xac0f481648c03 0x15ac290825304aa 0x70c12a47978ade) (w 0x3242ce41c3846e 0x23e04780ee8fd7 0x35a3ffc17112f1 0x23a2000c0010b7a)) (q (w 0xf1444640d7846e 0x36c052443b8876 0x2dc0788239078e 0x211611882648b7b) (w 0x1464132486b8192 0x22862a5856a9103 0xc82491c1dd02c9 0x11ea492c379005e))) (q (q (w 0x1adc2ba49a382e2 0x15c186834a934b 0x240078664934f 0x19c04049a98fae) (w 0x117438a49ab80e6 0x1faa4d6c129025e 0x15743e847eb819a 0xc824d7c4a30952)) (q (w 0x42c1ef837b0052 0x15042af49b1817e 0x36c070878e9367 0x7cc0fa8576936b) (w 0x96411a828c83e7 0x179c31c49b784b6 0x244e17189128c73 0x18024dcc58910f9))))) (q (q (q (q (w 0x82444249bb85ce 0x68a4dec133095a 0x19b24dfc12b0252 0x26ca4e0c4b50626) (w 0x15c4df49b38556 0xda4287855a9387 0xdc23d450f896a 0xe241c68476938b)) (q (w 0xd601a89c4938f 0x142a4e2c2cd04c5 0x114c22d49c989ae 0x964290856a9397) (w 0x12a42528574939b 0x274628b845a939f 0x159a4e9c37308b5 0xbc17f49d58966))) (q (q (w 0x4c007863693af 0x14c0d349d98012 0x1e044db49db8286 0x275e09889d6936f) (w 0x118a4eec0e304fd 0xdb433649df8272 0x129c22d436d86d2 0x137443e466d8946)) (q (w 0x1dc1d4808693c3 0x183c34384b893c7 0x279e34784d293cb 0x27a610882130bd9) (w 0x27ae26d818b0905 0x4c004800f0ccd 0xa9c4c549ed8f5e 0x27c61db83d293df)))) (q (q (q (w 0xd1a4f9c6770349 0x237c0d149f58622 0x114c0b8845f13ef 0x27ee0b881a293f3) (w 0x114c3ff838b08f5 0xc941fd49fd82e2 0x120410481ce93ff 0x130c28e854b090a)) (q (w 0x1b02500c56f0ad6 0x21240b24a03909a 0x121a502c2831192 0x12dc2b04a0789b6) (w 0xf4a2b0c13d0566 0x24190482b9056 0x15f428e84809413 0x283630686809417))) (q (q (w 0x2354507c2e91331 0x237c22f4a11857a 0x284e094812f137e 0x26a63eb80131351) (w 0x28561df840107b9 0x213250bc7ed0cd9 0x11ea50cc5930582 0x286e229817113e6)) (q (w 0x94a089c1130105 0x95a50ec1350262 0x148c2424a1f8a42 0x30400a4a2187fa) (w 0x26840814a23817e 0x86c0434a2584b2 0x18543fc8264944f 0x288e05d8a229453)))))))) (q (q (q (q (q (q (q (w 0xc0409a88a506c9 0x8240c848a5860a 0x952515c4850902 0x203c2bb477d8efa) (w 0x28be1e38302945b 0x15fa518c53d0ae9 0x86c45b81cf05c2 0x13744584a338442)) (q (w 0x28de034810a946b 0x21a51cc4c11015 0x281251dc21b00ea 0x255a51ec283131a) (w 0x235412a495785c6 0x1cc0404a3f817e 0x15a40f4888a8103 0x161c2a3898d147a))) (q (q (w 0x28cc28545698506 0x28ce2c68530931b 0x116a301c6030345 0xc8251ec30b096a) (w 0x5dc1314a4186f2 0x5e41334a4385a6 0x17b42f585a30fd6 0xe1c1c184768fd7)) (q (w 0x22400f8086870f 0x29160bf8276803f 0x120a523c1db0291 0x2926240847d88fa) (w 0x154a1f9c04507e5 0x163c29a4a4b853e 0x293e2cb8566949b 0x159a528c41f07d1)))) (q (q (q (w 0x12cc2384a538976 0x258e01d896294ab 0x11aa52bc3c107bd 0x14ca52cc4bf02ba) (w 0x115c2354a5b8922 0x297e24b853294bb 0x115c2344a618b1a 0x82c4b94a63891a)) (q (w 0xfe61df83f892e7 0x23b2532c18f126d 0x297a4c9c2351326 0x218c4c34a678b26) (w 0x12cc1d0850894d3 0x29b6021819494d7 0x1692537c48d0a65 0xd4c39a80cb019e))) (q (q (w 0x209c23b47358c62 0x209c23d4a7187de 0x29d618383da94e7 0x160c2c08973116d) (w 0xc3442a4a7785be 0xffc4214a7988a6 0x28b651686a29087 0x24463f988631221)) (q (w 0xf5a498c9310aed 0xaf4467466f8cde 0x29ee05e8970919f 0x9ea1fcc0e507f1) (w 0x3944304a7d81be 0x29fe11a89430806 0xf52540c45308b9 0xfb2206c40b081a))))) (q (q (q (q (w 0xb41ee4a8381a2 0x8e44eb4a8587b6 0x2a1e1ef825b04aa 0x2a2617b82f9068d) (w 0xbdc54480eb07ad 0x1944313864d105e 0x1ddc17c82fb1506 0xbec17c8a829513)) (q (w 0x2a3626f85829517 0x165c547c3b10895 0x15f626b857c9523 0x160a549c3a10685) (w 0x2a5e26e8a95886a 0x268a54cc1e902c5 0xf7a4d1c2fd05f2 0x151c4234a9b88ce))) (q (q (w 0x2a7e3838654953b 0x16542a382e9127d 0x2a8e2ca88469543 0xfda552c3a70899) (w 0x17dc1234aa78802 0x100c4194aa98d26 0x2ab62c386009557 0x117a557c40507b9)) (q (w 0x191a558c5fd0ce2 0x268c559c67f0c52 0x2ade2488530956b 0x111a226c5990899) (w 0xb542bb4ab98742 0x2af624685309577 0x1e0a55fc49d0e65 0x27ca55ac491156a)))) (q (q (q (w 0x1141fb49f380ae 0xbe455a4ac187ea 0x2ad655f876105ee 0x2b0255fc0b307ad) (w 0x14c2561c3bf0802 0x11aa562c4030b32 0xc7c2364ac78976 0x2ad655a8ac49593)) (q (w 0x2b2e21c858f0891 0xd1c566c7f51505 0x2b462cc8ab6959f 0x992569c41f0595) (w 0x2b5e1148ad585aa 0x2afe17b82fb157d 0x1dec56884051511 0x14ca544c761156a))) (q (q (w 0x1ccc56cc287093a 0x1d2c328867d1346 0x2a2c326882f157e 0x268e2cc84050eee) (w 0x1112545c24d08d5 0x3441334adb883e 0x189c549844e95bb 0xbec17c8a830ca2)) (q (w 0x1e0c4d1859905ee 0x2a243b08ab50ef6 0x80610080888ec3 0x140a3c1c2290c59) (w 0xf0c1ee42038406 0xf6c28f856687bb 0x4221bbc37506ee 0x34456b49a380d2)))))) (q (q (q (q (q (w 0x2a4e2cc84489513 0x9123b0c7610f19 0x1a40454ab58562 0x23c40764adf875e) (w 0x2b8e160883a95c3 0x127a572c4e10a09 0x13742854ae78332 0x2bae19e83f495d3)) (q (w 0x2a662368a9908d1 0x20ea576c2e704fd 0x16242b34aef8b2e 0x116a578c5470976) (w 0x90c31649d593aa 0x2bd62c9853295e7 0x202a57bc58d0a65 0x83c179480b8b16))) (q (q (w 0x2bee20f844695f3 0x278257ec49115e9 0x107c22549e1886a 0x2c060f3816295ff) (w 0x16441aa83a51469 0x24009865e946b 0x35a581c7a1001e 0x22dc46a80d785c2)) (q (w 0x2c16110821b039e 0xfec1fb8339145d 0xfee034810487ef 0x28be0ab823704a5) (w 0xaec26d82190a09 0x6741a34b078ade 0xd4a584c9870656 0x121a585c3730816)))) (q (q (q (w 0xb6c41e4b0d89ae 0x10142984b0f85b2 0x2c4e01781629623 0x11ac58ac46903ca) (w 0x12ec41d85670a3a 0x7e40bd4b178b26 0x1ba20bdc47708f6 0x24c04a46e988ae)) (q (w 0x3ee14e80fa812b 0x1fe4068880704c9 0xa540e74b198fe6 0x2c6e2b5856703da) (w 0x1ba2353c6a7048d 0x14f431746e9891e 0x163c30687270e56 0x4ac06882670b2a))) (q (q (w 0x2c761da812f025a 0x2ad258fc30d08bd 0x1ac255ac129025a 0x209c1f746b1876a) (w 0x26fa590c32b130e 0xc3450949bf8bc2 0x123437d871500ae 0x250423d4a13892a)) (q (w 0xed450987190656 0x24b449587110e1a 0x4bc09585991236 0x11c24a0c0c70506) (w 0x235436f4a13860e 0xa0c4bb871d024e 0x79c4c74b239282 0x2dc0e782a10c26))))) (q (q (q (q (w 0x49c36f86bf05ba 0x2124129827b0e3a 0x25dc11a8b2304aa 0x49e4a088ed0506) (w 0x4bc095832b08f5 0x4bc0948b1e83cf 0x1c8a35fc7150c27 0xb8c13e4127824e)) (q (w 0x1c760c589468dbf 0x1c624a0c4b308b9 0x149c12b494783ce 0x15c4df8608931f) (w 0x2c8e0cc828c937f 0x259a592c4911589 0x11ec063872b064a 0x1fe4431826710e6))) (q (q (w 0x259e097812d0256 0x1c644b385dd11e5 0x4a40958403164a 0xa1c37d81270e06) (w 0xb54303857691e7 0x2c9e1bc831e92cf 0x24b2594c4031499 0x23ce4798b2b8b32)) (q (w 0x2cb6096812b15b9 0x23cc38881270e06 0x251e2488946965f 0x14dc2028b1d0e19) (w 0x182433e89470a66 0x1c440938703165e 0x17844e1494791e6 0x3444df8266963b)))) (q (q (q (w 0x4ac4a382870df6 0x1c440938703025a 0xc7a093c72311e6 0x60450348f3897a) (w 0x26fe1ca88fe928f 0x212c55a4a078906 0x1bfa597c1270dfe 0x270a55ac127156a)) (q (w 0x1bec598cb2f0bbe 0x1c0a599c723050a 0x4b40958b3315ba 0x14da56ecb2f0c0a) (w 0x1c8c3868add080a 0x2cce4e186fa95bb 0x2b740f38719092a 0x1c8c59786790bbe))) (q (q (w 0x2cbe26b8a4895bb 0x14da309c8650c25 0x20a45964865850a 0x49c37f81291072) (w 0x2bda59acadd165b 0x1784599849d050a 0x2ad2599cab50bfa 0x2ccc3954ab58bee)) (q (w 0x4b455a86930a7a 0x1c0c56e83b5025e 0x217a395c723166a 0x184c0f34ab5854e) (w 0x125424d87190e2a 0x17f20f3c2850a66 0x79c37d88e5163a 0x1bfc3918b2d0e06))))))) (q (q (q (q (q (q (w 0x165439341e7824e 0x79e39181e70e56 0x1c34309c5951621 0x1c0e395872703ce) (w 0x29c2b6851f07bd 0x2b7618384b3054e 0x1c0a490c0a71241 0x19dc4c34b1d892e)) (q (w 0x1c5424887191386 0x270e381812b163a 0x9144d68add08bd 0x19e42d987ed0492) (w 0x1c5438c89870d02 0x4b4095849b092a 0x49c37f812f0252 0x1cac39381e70e1a))) (q (q (w 0x270c37d41e78e06 0xe4422741e783ce 0x79e0f387228723 0x2cba381c58d14b5) (w 0x1274562472b8922 0x79c2018710935b 0x14c424b86be9387 0x23942fe86711386)) (q (w 0x1afe2cc81270dfe 0x1c9e2c98b310e4d 0x68c22f834108f5 0x17f443185e10ce2) (w 0x4bc094812b0bee 0x4ac48182488257 0x125c24887150e32 0x4a40968727115e)))) (q (q (q (w 0x10041df81270dfe 0x79c38886bf0e1a 0x49c4d686fa824f 0x49e39181e70e22) (w 0xc7a094c3b11299 0xeac286412b805e 0x27fc23d412d8982 0x79e17e8610825f)) (q (w 0x264a17ec2fd08a9 0xefc55344558506 0x1afe2518b0a8c23 0x270237dc493128d) (w 0xd7c51a46ff8832 0x1c462498b068e1b 0x2c5a1b6c36b06d9 0xdac2874715892e))) (q (q (w 0x1c661418a7e8a1f 0x2a6a391c4531125 0x15ac2b789cd0a3e 0xf7a393c0bf0582) (w 0x27342b7851f124a 0x224e05f82c1108e 0x1a4a457caf307ad 0x164454742fd85fa)) (q (w 0x240e142853291cb 0x211a492c84f0495 0x127457a49478a92 0x19c4584845e9327) (w 0x18fc32288630c4e 0x270622983b5117a 0x14d24e1c3790add 0x200454149ff8506))))) (q (q (q (q (w 0x34402b832b01da 0xef406583ec946b 0x29aa54dc32b14ff 0x69c1a4845d041e) (w 0x11762f086270ce2 0x922535c49d1205 0x101c22442499562 0x11e64478478954f)) (q (w 0x114c447c32b08ed 0x2b7606880ec9563 0x15ba4ecc7bb13b1 0x2662583c4c3057e) (w 0x21f426f81ed1636 0x159c26089d90856 0x1c5c3dd89e1106e 0x197421349998a8e))) (q (q (w 0x1e543ea865d8bd2 0x2c2e19583ec8f2b 0x20bc20c837107a5 0x74c0a74b178ff6) (w 0xe461c88448963b 0x112a596c58710f9 0xffc1ed4b2f8756 0x2cce159855e9663)) (q (w 0xb541148a2905e5 0x150c21085749453 0x1084211883c966b 0x8ac3f74b37824e) (w 0xeb41d380088fdf 0x26ee2c589ba9673 0x16ba09fc127027d 0x49c2cd45af824e)))) (q (q (q (w 0x1e1609387848b37 0x16722d2c1270b49 0x49c2d1459d824e 0x17b609385ec8b47) (w 0x17aa2f7c1270bdd 0x49c2d645eb824e 0x6fe09381be8b5b 0x20f2000c1270001)) (q (w 0x49c4f4483d824e 0x1fae09387ea93d3 0x2c3a39ac1270e69 0x49c3534b0f824e) (w 0x1a9e24d8864824f 0x120a59dc59314d5 0x2cf622b8185091e 0x2cfe0a685a30ba5))) (q (q (w 0x1c8a5a0c5a506a5 0x8c0d84b438ce2 0x14842b341b7836e 0x7bc0f6810a968b) (w 0x232e09988ca968f 0x106a46ec8dd08b5 0x2cfa20dc5e70cae 0x6612282470032)) (q (w 0x23220afc15f08e1 0xc245a04b3f8502 0x8a406882649693 0x2d360b484829697) (w 0x120a5a7c03d11fd 0x5040d34b518916 0x120c023848096a7 0x2d5e25784ad16ab)))))) (q (q (q (q (q (w 0x3b25acc0b301d9 0xefc5754b5b8b8e 0x29b413c4aeb9586 0xc344e04a6d84ee) (w 0x2d7e195834296bb 0x12bc25883bf0a51 0x1f4e2b687d296c3 0x11a25b1c02d063d)) (q (w 0x962589c46b1626 0xec42814b65854e 0x12ac256859916cf 0x71411287cf16d3) (w 0x10444a4b6b8396 0x12443e74b6d808a 0x22045414b6b96d6 0x12c415887d296df))) (q (q (w 0x23fa3e9c2a70956 0x6ac29b8b718806 0x12542418b570902 0x12bc1af84ad0f9e) (w 0xefc59841ab96d6 0x14de1df8a8486bf 0x9ea598c2230dad 0xbca3c5c2350f16)) (q (w 0x8b42d748199032 0x2da41124b578456 0x1f3c0e581c51662 0x2dae186872296d3) (w 0x24fa5b9c4fd16d1 0x192c5b54b7585ce 0x1e2c1da875907d2 0x1ebc195892b0f42)))) (q (q (q (w 0x12c45b989188c97 0x133c39a478b895a 0x2ac41dd83110616 0x1fb443183e908be) (w 0x11742ef85dd0ca2 0x1d6402b8141034e 0x1e1c25084ad0506 0x1d043c587d7041e)) (q (w 0x125c3dd845309fa 0x6ac3e28b690656 0x128602b8a1a88bb 0x1cd60d587c5041e) (w 0x1cd43b78adb08b9 0x13fc27e87410a5e 0x2da419584970f76 0x192a22ec1ab0f8a))) (q (q (w 0x1dba325c3e315fe 0x83c22e864b0942 0x1eec27f84fd0e82 0x1f145b4832b092e) (w 0x89c122445d8356 0x2dac3d087d316c2 0x69c2ef884b0fda 0x6ac3e2820f0282)) (q (w 0x11743d784970f76 0x12865b4874100ae 0x1fe413480c710c1 0x286c0d283250bba) (w 0xa0c3b7817105aa 0x15c25087590a6a 0x1eec22e87af0806 0x83c3a084fd092e))))) (q (q (q (q (w 0x1f5c5b481ab0f8a 0x11765b4849d0f16 0x1286071886707f9 0x1f3a27ec057034d) (w 0x107c3ef445d88ba 0x64c02383f889ff 0x237c0d043f9832a 0x83c24b87bb16d6)) (q (w 0x11740b481ab0f8a 0x68659887410f9e 0x89425584ad16cd 0x6840e28b310396) (w 0x24b20d0c7cf0b32 0x8d429483cb0506 0x1d640c984af0962 0x65400587cf0342))) (q (q (w 0x6ac22e81cb1662 0x1f3c2cc83cd06c6 0x68620083f88327 0x6843d789f3130d) (w 0x1e845b484970f76 0x5a43e2820f0326 0x11740e58b310e82 0x17620c9c7cf0356)) (q (w 0x92a0d0c17b0b46 0x2cc3c941ab8272 0x14241d886d6838b 0x16640c984ab095a) (w 0x200c40387088327 0xb5406881cb8596 0x156c45f88bc844b 0xfe633d888e86c7)))) (q (q (q (w 0x112222ec1410489 0xc341eb44ab8866 0x12be0158162895b 0x12c622f8a4708b5) (w 0x1e4a29ac22f04c5 0x111a325c0b3061a 0x27c236bc43307fe 0xfa2384c30d082e)) (q (w 0xeee19583bb0842 0x69a39ac5ad0d05 0xe8a3a0c13d0426 0x191c1c186398c72) (w 0x64e0c987ce8eb3 0xf0c11e80d90d49 0x50c18a845e8d4b 0x1e1e20c855a8edf))) (q (q (w 0x16723c5c0570695 0x2a0a3d0c5eb02de 0x102c2ad47af8656 0x33c2d247bb8a7e) (w 0x11447f47c58196 0x17d432c841c8f9f 0x245a32cc4230beb 0xb442f647d381c6)) (q (w 0xed458b47d785ae 0x92c09d813e9007 0xbcc0cd8890900f 0x2186012831e8337) (w 0x3b2433c0410239 0x26ea447c04d019e 0xccc1f648df8872 0x65248bc7c50b4a))))))))) (q (q (q (q (q (q (q (q (w 0xb9c091803f040e 0x165c423403f95da 0x1f2454e87ca840f 0x274c1e9492d8de2) (w 0x165c46b49bb8626 0xfe21c803e91af 0x108c1f4838b1461 0xd461a8841c8717)) (q (w 0x23924e9c3b50959 0x16442c149f18872 0x135c21c82e713e7 0x169431e83a29437) (w 0x26de16089b6948f 0x12b254ec4b70ab9 0xbbc0d24adb905e 0x5be0b7804d04d2))) (q (q (w 0x2b8a026c04d01d9 0x15042ae42ef8b2e 0x68c58e81a495c7 0xfb41a080ec95db) (w 0x2bfe1da834187ae 0x1d7a58ec439154d 0x2cc63a4875d11be 0x2d863af89f10d89)) (q (w 0xd4a119c5a30465 0x1084211853d1006 0x1f14193835296cf 0x5141254b6985f2) (w 0xacc54e4b6b855e 0x139417488fc953b 0x2dce2c88aa691fb 0x2b8a5bbc22f0bd9)))) (q (q (q (w 0xc9c5a04b798556 0x63c2424b7b861e 0x273425989de96fb 0x129c34949df8ade) (w 0xabc1254b7f8952 0x150c1a94b818276 0x2e0e0eb81a68a87 0x26525c2c0730091)) (q (w 0x179a5c3c48b09ae 0xdbc20e8657064e 0x106420b86308bcf 0xd361a683508caf) (w 0x165c15381ab1335 0x2dea1a8c4bb15de 0x2c024cdc309065a 0x15cc17e4027804e))) (q (q (w 0xbf6133826502e2 0x15ce22b84d716a1 0x2c061968051068d 0x26e25a8c51d08d1) (w 0x122c23449b989ca 0x2116069884496f7 0x1d4c3af85730ea9 0x2e2e1c283429713)) (q (w 0x73a5bdc45716f5 0x64c34c41cf8326 0x225e0c988968d33 0x235215dc1930575) (w 0x64c45848d58326 0x208e0c988229163 0xb7a150c1930541 0x64c44242df8326))))) (q (q (q (q (w 0x26760c9899c910b 0x3a004c1930011 0x64c009400f8326 0x28060c98a008027) (w 0x2822508c1931421 0x64c51f4a098326 0x26360c9898c947f 0x29da2b4c1930ad1)) (q (w 0x64c58d4a778326 0x1c460c987109637 0x2ce2582c1931609 0x64c4654b398326) (w 0x53e0ed814e8327 0x1c5c39685730e35 0x2434a48cb8266 0x2e3e06f827c971b))) (q (q (w 0x1972169c2d30bd9 0xc343364b0f961e 0x2400986689723 0x2e5654886c69727) (w 0x1a325cbc0130cc1 0x2e660048013001e 0x2e2a5cdc32507d9 0x205c5854b8b8712)) (q (w 0x4c0078b8c973b 0x2e7e25f846a971b 0x95a5d0c49902a6 0x18d25d1c1350262) (w 0x2a3231ac0090026 0xba40e74a8d85d2 0x5ee01a817a85d3 0x2e5a019c03307d9)))) (q (q (q (w 0xbca5cbc009001e 0x66122801903a6 0x74e15482af0bd9 0xfb2154c0b30eb9) (w 0x117a157c0d5065a 0x2cc3a94ba588a6 0x2cc62aa8b30974f 0x207e2c582bb103d)) (q (w 0x2ea610c821f039d 0x2eae17182dd039d 0x5259fc151167d 0x2eb60048013001e) (w 0x2c725d7c1e50add 0xf3458ec59107c6 0x2ece21c8b729763 0x2e4a31ac00f0c69))) (q (q (w 0x25740e74b93801e 0x7de0fb817c976b 0x16925a4c30f1691 0x2d225dbc0ab0162) (w 0x2c43e24bb985ee 0x26ea5ddc41706a6 0x2ef63f6882f08a6 0x9125dfc4ed090d)) (q (w 0xe942254bc183b6 0x73a5e2c5971787 0xbca2fdcbab0bf6 0x167432b4bc783e6) (w 0xf4c05680b51793 0x25141f440ad87ae 0x12ec5a840b58656 0xfa25a8ca530932)))))) (q (q (q (q (q (w 0x7640a64b6996d2 0x1c04444872483b3 0x2eac5224bcb8262 0x8d412a88e311aa) (w 0x37c06c878e948b 0x2c2c4138986979b 0x281e5038484979f 0x188c1a34bd1892a)) (q (w 0x5606c801497a7 0x1c8440a88271615 0x126c57b48278eaa 0x29165e58a4497ab) (w 0xb8c5d588d5167d 0x1e3c0c18bcd04fa 0x1c9452280b7017a 0x16645354a458dea))) (q (q (w 0x22ca522ca45167f 0x1d6a459c255110a 0x240a522ca45167e 0x16542b54bd78b2a) (w 0x2f6e24a853297b3 0x1d6a5eec15311dd 0x2914140c2850502 0x85e10b86d8948b)) (q (w 0x2eda27dc4fb088d 0x2d9c44e83d7055e 0xed4302860b105e 0x2f861178b3697bf) (w 0x95409c80a710a9 0x136c2414be384a6 0x1fcc5cd848697cb 0x117c3e3866b09b6)))) (q (q (q (w 0x13ec0d881390d62 0x85c18683b50892 0xf5a10bc72511aa 0x85c5f144fb95c2) (w 0x9a4113851702d2 0x89420f8bdf04ca 0xf34186840701a2 0x1d8416a83b507c6)) (q (w 0x85e37a8a450ee2 0x2b861d383ad0d81 0x35a5cdcbb10fb5 0x2e6a06bc1cf116e) (w 0xec42274217842e 0x29ce5398a829763 0x101c5f1c5971761 0x280a5f3c3e3079a))) (q (q (w 0x1b62501c549086e 0x2fa63ec8be797ce 0x2a9a5f5c4370d81 0xb0410385971406) (w 0x2fb621b8bc49407 0x2e761da8b9d1179 0x27ca10bc21717d1 0x25b416a87db0872)) (q (w 0x64c10482050f8e 0xaf410c81b102d2 0x27ce39288d5056e 0x6e40d8803b0f1d) (w 0x96c3f18ba9016e 0x1c9424c89f3145e 0x227457f41b982ae 0x182c41785c50fc7))))) (q (q (q (q (w 0x6e437a49f38c0a 0x3443de8771076a 0x6e610b8a450ee2 0x294a10bc0591355) (w 0x126423549ab8b2e 0x13240e74a2f8976 0x12742cc853897d3 0x35e46a80d697df)) (q (w 0xd0c31087f30f5d 0x11aa3d7c3b50656 0x25525f8c46d164e 0x120a357c6af10a6) (w 0x992429c577099a 0x166456c495593a2 0x5a40da41b98372 0x24ce24e893293a3))) (q (q (w 0x1c1a56ccbb706a5 0x1952383c6490a2e 0xb043784b5b96b6 0x254a357c0a70d5e) (w 0x29c3778aa30582 0x11ac0168b2692a7 0x5e41354b2788da 0xb5c3f24bf38666)) (q (w 0x85e10e821697eb 0x19ba5fbc3251505 0x9a2189c31306e6 0x34416a822517be) (w 0x2fee001816697f3 0x1d5439089451615 0x2f3c09c89d097fb 0x1d524e8c3b50d62)))) (q (q (q (w 0x12744e88bff926a 0x1d6c522874901a2 0x24d45fe49d18372 0x1d2406889d10096) (w 0x1d6c3a98877148a 0x2d9a4e8c3b50372 0x2fcc02a864d0b4a 0xed43aa8bfd1616)) (q (w 0x8945ef884501a2 0x1d8449a8b6785aa 0x2f543af8a450e92 0x21aa5efc1b90eb6) (w 0x2fcc32a8b490c1a 0x2fce06883b51616 0x108c2108bdf17fe 0x1d743b082d5044a))) (q (q (w 0x2f543af8a450e92 0x27460dc89d10eb6 0x5a4025849d0369 0x1ac45e78bfd0272) (w 0x1d6c1da875310ee 0x126c29941b58eaa 0x16545ed80d1036a 0x1d6c4e88a450e92)) (q (w 0x2ae43d741b58372 0xf8c1e68407061a 0xb540688763083e 0x6d41438a450ee2) (w 0x23fc02288668373 0xeac360848701ea 0x1ebe22383a509de 0x165c3ec8bf902d2))))))) (q (q (q (q (q (q (w 0x101c18686f50892 0x1d8c20f83e3079a 0x1f1c24980d105aa 0x29143b887610372) (w 0xa1c3de81b5050e 0xa1c5cd41b9836a 0x162c42386f490cf 0x6e443349d18a8e)) (q (w 0x205c15741b9836a 0x117a40bc3b5117a 0x2e2a383c3d30e0e 0x1974433c327159a) (w 0x11c443081b29573 0x111c27b85010756 0x14062038499154e 0x2ae2430c3e3079a))) (q (q (w 0x2c743ed4ab9876a 0x284c5fc4acd844a 0x111c3ed816909ee 0x101c5b98aa70a02) (w 0x55c24c83cd07c6 0x1dc43b08287083e 0x1dc41e68acd050e 0x235c37a44f7850e)) (q (w 0x2182280c157014e 0x3444f9826902d2 0x1f6a430c157083e 0x21843b188d793a2) (w 0x14063ec80d10a02 0x1f6428082d511ad 0xa1c3b881b909ee 0x25120dcc1b5148a)))) (q (q (q (w 0x2b3a27bc2af065a 0x13dc5db8353064e 0x105c20c80eb076a 0x1d243b0850187a2) (w 0x2f22430c1b9148a 0x3b4157886700aa 0x171c3f98b1910d6 0x2524324863f0c1a)) (q (w 0x1d4c06883b5061a 0x29143a4876110c2 0x6ec0a448618372 0x1764134870702fa) (w 0x168c30686710ba6 0x22f440b86490c8a 0x5261da830d173a 0x1d840bec0ab0162))) (q (q (w 0x29143a4819901a2 0x1540a447078372 0x18342e3886b01da 0x218438383d50c92) (w 0x6640688761076a 0x6e43a98a450e92 0x1c1e1d886c48293 0x107c3ae85950896)) (q (w 0x21860dc88178eb6 0x19ac30684b312a9 0x1d8c58c86551026 0x218446bc0d10fce) (w 0x1d4c522874907a2 0xc4a1e8c1b90292 0x18342fa82650a2e 0x235c324840b10ce))))) (q (q (q (q (w 0x3441da830d1292 0x1d243b083d10ea6 0xc4e0dc8149148a 0x5f6068819902f9) (w 0xf4620f8a910d89 0x1d74189817d127a 0x1d2406887610292 0x5260dc8753148a)) (q (w 0x13341da84d7104d 0x1d7c2c784390b06 0x1d4c0a482cd05aa 0x1d6c522874901a2) (w 0x1fcc5fb41498372 0x2d9c31f817d926e 0x1d6c1da8ab907ae 0x108c4e38b888627))) (q (q (w 0x19f4076804f1692 0x2a0c32a86510b8e 0x3441da83131336 0x2d82189c16908b2) (w 0x99428b8313044a 0x14044f9886b04d2 0xc4e20b841901a2 0xc4c280c2d516c1)) (q (w 0xaea40bc8170627 0x2c6a413c8371542 0x21865568b2d0416 0x132421c8aa11339) (w 0x205c3b1875f1026 0x1d742ca80d10e02 0x1d843a481490626 0x204e0dc875b148a)))) (q (q (q (w 0x1d7c40bc547127d 0x165440982cd05aa 0x1d243b083130eba 0x6e43ad8149148a) (w 0x18fc0b4817c8627 0xed41e98bf916ce 0xc45db417d8eb6 0x12cc0d488d117a2)) (q (w 0x1d5422b8a6308da 0xc1c1848bf306a6 0x1d841da853d02fa 0xc4c3ad81490936) (w 0x3443b184210846 0x6d40dc8a450e92 0xf443b1414987c6 0x1d74522874901a2))) (q (q (w 0x6e45b081b90292 0x6e452287490a02 0x5f6507899c8293 0x1b020dac49b10b9) (w 0x22ba0dcc42b086a 0x2c2c358864d105e 0xc4e229830d076a 0x18b41eb824308bd)) (q (w 0x1eba121c82f0fda 0xf4632687e7083e 0x20bc44e82af0159 0x1d8c302860b0846) (w 0xabe11482d504ca 0xc9c16588791151 0xed415745018846 0x101c32583d0855f)))))) (q (q (q (q (q (w 0x124c1578771030a 0xf8c1e683130f8e 0xac437a830d0f1a 0xf462c887db0a7a) (w 0x49c3d7c2d7178d 0x16cc1258b6b028e 0xf5c30b86b30c92 0x2cc06788138c96)) (q (w 0x1e341da830d07a2 0x16443ed853d0562 0xf463ec87bd0292 0x219e067804f01d9) (w 0xc3432588130b82 0x2cc0a44813876a 0x1fc44148b4a90f3 0x1334243482985aa))) (q (q (w 0x108c1988a709153 0xf462cc83d0915f 0x234606889f31695 0xc1c52a48d785aa) (w 0xac43fd81c5120e 0x195432685b30356 0x220a0d5c0b30562 0x111c5a483a1038a)) (q (w 0xfa4067841f0846 0xed41958b0b1536 0x13bc57d83e89107 0x1f1c3748b3d064a) (w 0x14f424c81ab1106 0x1e341e883b50fb6 0x5242d584170562 0xf341f184070fb2)))) (q (q (q (w 0x3c43c744ef8b22 0x18c458581e68dd3 0x108c210862d113a 0x1d8c302860b0612) (w 0x8a41da8265055e 0x3440f3c2d50a7a 0xc9c32e42af8f1a 0x17dc3f983ed0fce)) (q (w 0x167c1238419082e 0xabc05980d1076a 0x11643c682b10452 0x16cc00c42af8292) (w 0x105c5a440198c3a 0x192435680ad1316 0x35406985010032 0xac41da82d503ce))) (q (q (w 0xabc3b840198452 0x171442c8afe815b 0x34e2fb85ff0fe6 0x13bc05640d58fe2) (w 0x241a056c3d10fb2 0xc1c25983d7117e 0x1ad20f3c46d08d6 0x34406a42af87f2)) (q (w 0x1dca1e8c0b301ab 0x166405643f991ae 0x13be4988978815b 0x91a2cfc30d0cdd) (w 0x19e42d9817b0a2e 0x19761eb87930c92 0x20f2337c60d1695 0x12e2441c419082e))))) (q (q (q (q (w 0xeac18f47358e6a 0x235e1d286c0917f 0x10b436083ad0db1 0x101c22784490722) (w 0x2b4498c3e3079a 0x25161d5844e927b 0x25560568a6b1279 0x1972499c9331279)) (q (w 0x108c5a486570bae 0x2c2c54d83e9019e 0x2cc0cc83b50656 0x29422ebc4170292) (w 0x2f442428b6d064a 0x6a424e83e317ca 0x175c3b5845703ce 0x204c00c87690356))) (q (q (w 0x6641da82b10b56 0x2cc29e8761093a 0x255449e89330292 0x2cc15880d48033) (w 0x5244aa80190eea 0x29ac4f886c68033 0x2cc056893d01aa 0x640a482b10292)) (q (w 0x1f7453583f88033 0x52449e80b3015a 0x10e447286da815b 0x240a00cc019015a) (w 0x3d408240ad8936 0x6ae1428bda81ab 0xf5c32482ed0cdd 0x2cc1da830d07a2)))) (q (q (q (w 0x27cc1768b4a83cf 0x1c0c3ba43d187a2 0x4cc0d843f98ed6 0xcc45a045d78262) (w 0xc94454465d8666 0xf542f383ec8cdf 0x182c417889d07ae 0x8a41da82650c0a)) (q (w 0x204e54f87e68bcf 0x1704326803301d9 0x165c00c4033819e 0x24ce56d85c09153) (w 0xb4a49ec8ff0911 0xb542f342cf859e 0x101c22742d38842 0x2f940e745e78756))) (q (q (w 0x2eac13f85250476 0x24c6454893092ab 0xbb432a85b30fe1 0x34411487e71026) (w 0x267606882d292f3 0x1daa4e3c2bb1401 0x230a4e8c49d1206 0x20bc1eb830706a2)) (q (w 0x240c5ca4a0f9096 0x22a400c8931093a 0x2cec3b04a13883e 0x5244ce8a12948b) (w 0x24c452288790aaa 0x271c373499d8032 0x19341f483250df6 0x27444818705141e)))))))) (q (q (q (q (q (q (q (w 0x240e4bc83b5093a 0xfa43268b3b141d 0x26744bc89030656 0x24c400c8149076a) (w 0x275243cc8791152 0x193429d89038fda 0xc341da8b0b0626 0x14ec4ea431388a6)) (q (w 0x1f2a121c7ed0486 0x2c6a46fc1ab11be 0x151c4cec6011372 0x271e3ba87050ed6) (w 0x168c33c85d902f5 0x51c12180cb019e 0x29e418684530626 0x90e19580b3076a))) (q (q (w 0x2cec3b48af10ee9 0x207c37343138486 0x271a40fc7051542 0x237c3ba89c78872) (w 0x20bc55f831291bf 0x237c19583e90c9a 0x5240cc83b51426 0x21e445480191262)) (q (w 0xc4e15d856a8033 0xf4606880b307a1 0x28ba00cc1490032 0xc18f48798262) (w 0x22e645c83ea9153 0x237e0a0830d10a1 0x274624884970f6d 0x27063a988771381)))) (q (q (q (w 0x9ea4eac9bf1455 0x2152507c1950126 0x234246fc8df0a2e 0x67407648d18166) (w 0x22e432a88390b8e 0x34411487e701a6 0x1f9a45cc0b3076a 0x5a449b4a1396b6)) (q (w 0xbf42df4a2f864a 0x4ec0ce85ef01da 0xb6416d82671072 0x8a446889f301a6) (w 0x34e05983b501a2 0xbf60a0830d11bd 0x2c2a069c0d31171 0x3445e748b996b6))) (q (q (w 0x23463aa874902e2 0x1a6e1258ab50d35 0x73a2cfc59f0f71 0x236c07648e991d2) (w 0x2916021848491b7 0x1fc2528c4710f79 0x7662e7883903b2 0x173e18687ed13bd)) (q (w 0x4924efc2230a19 0x13042864125818e 0x135c26c89a894ab 0x2a7e26181ce94e3) (w 0x14742a589eb0ade 0x24ba55ac56b155b 0x37c47f492f8436 0x62c5f6848712aa))))) (q (q (q (q (w 0x7f42824ab98576 0x142a55fc4db17ca 0x2eac13f820903fa 0x7742864209839e) (w 0x19ba0eecb1308d6 0xb84174466f82d2 0xed405982fc85c3 0xbf64f581ce85d3)) (q (w 0x22e2566c51d0a96 0x2b343db8209018e 0x8262a585210e2e 0x8342488189067d) (w 0xe7c10484f5088a 0xe9421b84e100f2 0x13044ec81cf1756 0x15bc2a4854b0986))) (q (q (w 0x1c5c5d380570ad6 0x6262c983b505d2 0xaea104c4db1571 0x2e0409f86ef03e2) (w 0x192441785b30066 0x1dfc38b87b9054e 0xaec16182088067 0x4b41d582028413)) (q (w 0x107420489d90982 0x1edc45c87c50cb6 0x1dfc2aa83e30412 0x1bbc5f687170576) (w 0x113c29782788407 0x276426083ab168a 0x1f1432d841d0812 0x80c4e888b9018e)))) (q (q (q (w 0x1bbc15d82e317da 0xf541eb836f061e 0x1dfc5d380570066 0xed40c482e90e2e) (w 0x2662019c5930aaa 0x34c3e041898b26 0xba43dc87690312 0x2ab45ec40338066)) (q (w 0x34e38085930922 0x1c84229885f11b9 0x21dc2c980d30eaa 0x1b92069c0570ea6) (w 0x124438083e30412 0x108c5db86be8313 0x2d44be88dd019e 0x1c845fe89c108a6))) (q (q (w 0x2cc406981890eaa 0x1d2c1da825d00ae 0x24d205ac75310ee 0x1d4c05a88d10512) (w 0x4aa019c3b50066 0x1474234846b1386 0x125c25d859312be 0x34e5d58122816b)) (q (w 0x1b8a019c7150065 0x1bf41f18ab50412 0x974121873d0922 0x1cc20c4c7330b26) (w 0x626397818903ce 0xcc0c487150e75 0xba441d87bc8067 0x103432c41898b2e)))))) (q (q (q (q (q (w 0x1fcc42c83e9101a 0xc241a885f70bfe 0x79e2aa83b5060e 0x192402885b3100d) (w 0xed40f383d712fa 0x122c3e3832b0166 0x7c43ed851d1626 0xb0c15d881b14a6)) (q (w 0x12ec392878d0f9a 0xa9c2cb82e90f7a 0xcc3ad87430312 0x6262458a5c80a3) (w 0xce01980510de9 0x74a028cbab0d31 0x152c5f441d38b46 0x7c638b8b1a83cf))) (q (q (w 0xaec2b581e70add 0x13245d788ee83cf 0x7960f2846e8407 0x204c32685171205) (w 0xf2a106c30d0fce 0xa94121c0a30822 0x1e4a152c23b1132 0xffc29b42e9860e)) (q (w 0xd462c589e0867f 0x21e2096c5970259 0xbec3c2440d826e 0x10462008aea85f7) (w 0x266a20ecba3112d 0xbe432e44c385f2 0x13265d188b285f3 0x2902270c2c1107d)))) (q (q (q (w 0xf7c2338a870006 0x954290856d0a4e 0x119e16080bf04b6 0x29f229bc7271125) (w 0x15a4332856d831e 0x28742708857046a 0x299232cc2830582 0x123442d86651286)) (q (w 0xa0c42b84e10cb2 0x15a437c44e1846a 0x221232cc283143a 0x197611a872d12ae) (w 0x4400380c31795 0xf3432c865d0ad2 0x15a627082830482 0x15a4246885b0df1))) (q (q (w 0x138601984e10506 0x232c2b4c8850ad5 0x19662c3854708e6 0x171c32ec05715b9) (w 0xed43a683d70c92 0x26f405a46658eea 0x2a0c19289370902 0x123432e85bf0fe6)) (q (w 0xf343ba866508ae 0x161c4e34665876a 0x26e425681f08d33 0x170420f882f0c02) (w 0x15c068865d1426 0x1a642c38547076a 0x139432c41f188e6 0x116424684571492))))) (q (q (q (q (w 0x1b8a0f8c66503e2 0x1d1c300c5471546 0x7c601984e103e2 0x30c5d5809304f1) (w 0x2324424825502ba 0x25da270c2350506 0xb9c5364659818e 0x8d4141858712ea)) (q (w 0x18fc0ce8a688ccb 0x1d342568a7912fa 0x67619583b50f82 0x25dc44281e709c1) (w 0x15c45c8595018e 0x1d1c0ce82830e5a 0xed41e686650f96 0x1dd20cec1f10066))) (q (q (w 0xed43e58747146a 0x155451a892c89c3 0x138440f8587076a 0x7c40ce84e10c02) (w 0xb043cb419d8066 0x7040058a0e83e3 0x212412a8a050186 0x17d2061c2350506)) (q (w 0x196427d44e18816 0x274438d830d110a 0xa0c57e85931236 0x9ec099888489f7) (w 0x13ec45c80c712ee 0x2bf453381f10186 0xed41e68283046a 0xb0450040c38b26)))) (q (q (q (w 0x230c4be83250dce 0x6220f8c70500ae 0x7c425d80b5049a 0x164c1e68afd0922) (w 0x13ee461897c83e3 0xcac27d82ef0dcd 0xed406181f10ed6 0xe3c24040c380ae)) (q (w 0x7c621b84e70896 0x130c3dc89370f85 0x2a0c0b483d7064a 0x1fcc2568269108a) (w 0x16fc210882f0ff2 0x197451a8a130b82 0x15c06182d501a2 0x2fb431a40c3876a))) (q (q (w 0x16543718a19128e 0xe9c31a40c38186 0x251c2b7844b098e 0x30c0ce44fb8582) (w 0xf443af40c38066 0x18063ab8148833b 0x15ac2b7854b153d 0xc7c23846598576)) (q (w 0x12a4253862e8ccb 0x25e45a582d30c1a 0x1d8416a83b50452 0x62169c0d104ba) (w 0x1f5400c46998eda 0x128c253859e8e4f 0x1654056859f8032 0x6234cc3b50d32))))))) (q (q (q (q (q (q (w 0x12b432286710cda 0x1bca336c3b5061a 0x67400c871f104e 0x1ee400c419d8d32) (w 0x6760ce80c28d33 0x1db238fc3b113bd 0x167a3c2c01917ae 0x18022cfc3b50936)) (q (w 0x167c2aa878505a6 0x6d20cec0c3033a 0x19b434c42d38b2a 0x30e061819d05a6) (w 0x9fa0cec0611799 0x10b45f542d38a42 0x1f3449880328b3f 0x280c37a466d8186))) (q (q (w 0x30c33683cd07c6 0x2eac4b785fa8187 0x140c26d88848cdb 0x58418f83ab1386) (w 0x122c22b818908d2 0x11ea34cc4bb0b2e 0x3d408f4785941a 0xbe421083ea900f)) (q (w 0x18143058bbd113a 0x9ae0b8826b04d2 0x344539851711f1 0x70e15c81c285f3) (w 0x115c24684e31491 0x1edc18686ae8573 0x1abc5e789528d5f 0x2eac4ab827702d2)))) (q (q (q (w 0x70c47180c7039e 0xa0c11a8bcb112e 0x165406180a7076a 0x27320e1c0330482) (w 0x1654357c2c10f02 0x1e040e186e68f03 0x70e06180a70066 0x83420f8a910d79)) (q (w 0x83606882d50b2a 0x1d040b5822f0bd5 0x18142ef826904ca 0x22142b28abe9027) (w 0x83428e88130b9e 0x1bbc18684f70b3a 0x2ac06880570de6 0x165405383b50162))) (q (q (w 0x124416a825d0ec2 0x1b8c05387810dc2 0x1bc2106c0a70f02 0x34437986ef04d6) (w 0x8341da80b10156 0x70c37c82d50dc6 0xcc06180a70f02 0x1b9c1418a668387)) (q (w 0x2294515420d85de 0x16540f8800f0026 0xcac17c41f184ba 0x9a2135c92d02e2) (w 0xe9c22544f78c06 0x1d8c369841f0acb 0x15c27b81711732 0x3440f8826b05aa))))) (q (q (q (q (w 0x14744a383b50aaa 0x7c62ca8aa30a3e 0x1d8c361841f09f5 0x3440f8874705aa) (w 0x584263846503ce 0x27342b781310272 0x25b20f8c5950582 0x1a64378426b82e2)) (q (w 0xed41e680d104d6 0x1be437182d50dc2 0x30c053820d03e2 0x15a20e1c1c30066) (w 0x1b842a385951542 0xcc0e185471546 0x7c62cb86ae8387 0x1bd401980c3014e))) (q (q (w 0x167c22540338386 0x1e45e68122841b 0x1b041468bab0b3e 0x14840b084c704aa) (w 0x211c4a389cd0ade 0x79c3ad81c10582 0x30c05386f50166 0x165c01981c30e4a)) (q (w 0x1e62c98ab68067 0x30c05986010065 0xc3450b86788187 0x12943e187b91562) (w 0x16540da8bdb0032 0x2f9c01980c3050e 0x30e21684488067 0x6d622b8b150311)))) (q (q (q (w 0x165c20684bb0e21 0x221445081ce8387 0x9ae28e856a83cf 0x1bac104c2091569) (w 0x2c4410486f4851b 0xcc232c3e3051a 0x1fb434d44f78b2e 0x196227dc1411096)) (q (w 0x31c37a80510382 0x165c27d85c101da 0x1d6c3a187bd00ae 0x13de27b8491051e) (w 0x197c2b4c4910c25 0x44003800d0e4a 0x2bf227bc03309ee 0x13de27b87710512))) (q (q (w 0x2dac1258147024d 0xddc06189d8824f 0x20122e7c44f0722 0x1654227844906ee) (w 0xa244704377880a 0x180e108883c8c03 0x122c25d81b515dd 0xf7227bc4f7036b)) (q (w 0x136c28543dd8172 0x4d4099827a8d33 0x1abe4ab82ba8d37 0x20a028c69b00a1) (w 0x43607a810d1672 0x1bce21b80770245 0x6c40db81e902cd 0x6c60ff81ce82cf)))))) (q (q (q (q (q (w 0x11920dbc5950355 0x124c01981b70e4a 0x125430941b78b2e 0xcc0db87710eca) (w 0x10b455341b789ee 0xec434c44659606 0x13de2cb86590446 0x165c38884c108c9)) (q (w 0x18408646998e1e 0x1d8e1ba8320821b 0x151c2c584391339 0x204e11582468f03) (w 0x13da40dc0b91215 0x1b6437a86130e4a 0x1baa40fc4930c26 0x1c3c366849509ee))) (q (q (w 0x207e019881f0f46 0x209e39287810fb5 0x1d0c30585c50cb9 0x211456b8826908b) (w 0x9741448afd01a2 0x1802413c81f036e 0xcc3a7875b04ba 0x6de0db881f104e)) (q (w 0x1b9a300c3110491 0x4cc0c281810cb2 0x147429d8852903f 0x6cc5a78486904f) (w 0x112c5e284f909da 0x2ea409644f98926 0x136447f8a09001a 0x1524241848507be)))) (q (q (q (w 0x124c28e851f0a96 0x13e45fd88fe908b 0x124c2258bbf178a 0x2e4c249820889f3) (w 0x2fb427c842d06ca 0x159c260856b0586 0x1bd40e183e3108a 0x8260db80a7103e)) (q (w 0xbfa27cc1410d95 0xc5c1b2800f0026 0xc0c1ef431d863a 0x3c0048a090026) (w 0x37c49e436586ca 0x255c0288bed0a4a 0x196426d818b0382 0x1bd41f187710e4a))) (q (q (w 0x1a62104c209051e 0x1a6601983e317da 0x13044268b450d5d 0x1a641478bed08ca) (w 0x8243b2870f0dd6 0x59a104c03307c6 0x165c10441678432 0x11961e0888c8413)) (q (w 0x6040b346998a92 0x165c0e186590e22 0x235c10641678926 0x15ac42685490387) (w 0x1ef40a08245054e 0x165c0b38743036a 0x1bd456b86051096 0x1d6c06882290e4a))))) (q (q (q (q (w 0x59e104825d0516 0xf8c14641b58ad2 0x164c24880330e1e 0x59c01981b50eca) (w 0xa2e30387e88413 0x97414484f70d99 0x2bf424886eb0e1e 0x8240b38033036a)) (q (w 0x6d607b801282cf 0xd92104c1670fb5 0xd4457884c10856 0x8242a3880b0afa) (w 0x1e8c0db8597014e 0x8262b481b78066 0x151c38788fd0625 0x8243d386eb0b0e))) (q (q (w 0x59e0db81670066 0x1de20dbc0730105 0x82627d86a1014e 0xa3635089210495) (w 0xf6a189c5ef13cd 0x21d412544f78642 0x181e40c845c8b0f 0x2c82350c3c107b5)) (q (w 0x9dc13c8169018e 0x261c33b89088d5f 0x2d442a4831c8cef 0x14543c246cb94a6) (w 0xbe428c88f904ce 0xf7c183869e85f3 0x15ac2b7851f0966 0x7341d586348d3f)))) (q (q (q (w 0x293a3bcc44f0722 0x117428f85171282 0x8260a087ed0412 0x29c10482a70d3d) (w 0xf6a104c7ed09f6 0x12bc1ef44fb8a3e 0x10ac2be44af88de 0x82642582088d3f)) (q (w 0x117a3c2c171130d 0x73a22fc1430622 0x152c5ee8ba915ca 0x1fa624c84bb0a3a) (w 0x73440484c106c9 0x13de54284f686cb 0xbe2365c7e90d95 0xbe60b8832b01a2))) (q (q (w 0x19723f4c8351695 0x1474545480b9202 0x294c533883b0e2a 0x13da38ac4970976) (w 0x290427d44f78a3e 0x93c060856f0ad6 0x17f41838b429033 0x1b542d745fd87b6)) (q (w 0x68c115822d0d92 0x16cc02b82450e82 0xa9c1cd8675010a 0x2a0400b80250052) (w 0x13d4520856b088a 0xf8428f83a50966 0x14c455783651012 0x8242ef8141080a)))))))))) (q (q (q (q (q (w 0x216279844e802f 0xa9c28f85fd0495 0x29c042856f149e 0x14c43bc8141002e) (w 0x2f8c3694017880a 0x5e2028079002e 0x173a03cc39106c9 0x125c3094085880a)) (q (w 0x79e58381e68457 0x1304581842b10c1 0x1c3c2a38351149e 0xd460f182de848b) (w 0x14221b2c32b0c8d 0x73a1cdc3a1041e 0x13ec2b5421b8436 0x13d605f89b689e7))) (q (q (w 0x7ee2ba81fb09a5 0xcac1d98a75068d 0x5b426a44d38fbe 0x169423b847b0d1e) (w 0x12221dec3bd07ca 0xda431c43e58a3a 0x7960f284ae86d3 0x9fa23bc3c111b1)) (q (w 0x1544fa448981be 0x135654886d0895f 0x6861958a9b0341 0x165c20686cb1355) (w 0x12044868482881b 0x173e0a1801c89f7 0x682244c18f0911 0x1cea0d0c7f310c6)))) (q (q (q (w 0x17f62cb8743002e 0x188c326869d09a5 0x165c20280850412 0x1334489408580ae) (w 0x69c5588659041e 0x177c33c86f502d2 0x50410486770db2 0x21439287bd0ee2)) (q (w 0x165c2fe805705f2 0x1edc2ca8016810b 0x1d6a00bc0850f8e 0x1bd200bc01706ee) (w 0x1e2042c0170a6e 0x21420288e11032 0x59a00bc597002e 0xb5439840798482))) (q (q (w 0x15a400b40858e8e 0x59c27a86f48413 0x215200bc209002e 0x50418682490a32) (w 0xdde071897a8413 0x1132269c4d91329 0xcf41fe444d874a 0x15a60b587a089eb)) (q (w 0x23fa2fec4150025 0x9ec26c83f11286 0x13ba1f8c483090a 0x64216dc2db02ee) (w 0x13be2418481008e 0x1b262e288590fc5 0x1d42365c20b05d5 0x272a3bcc74f0066))))) (q (q (q (q (w 0xcc58147a1861a 0x10bc55247e393da 0xacc1558b369033 0x115c2468480903f) (w 0x2e1c0238572906b 0x210e05f8842908b 0x2126180830307e9 0x214e3b380330ec9)) (q (w 0x2d5a42ac48d08d9 0x19ac3a0845d08be 0x215e22985dd0bee 0x180242dc58f16e9) (w 0xe3428c83bd015e 0x218c48883ef1616 0x19dc0b988570fe6 0x29ac39b80570282))) (q (q (w 0x15c43cf87770562 0x9143d2832b08a6 0x29b2057c79b0b1e 0x29ac1738439151a) (w 0x2bc3a782350506 0x19da057c4730b1e 0x9e4142873700ae 0x23b429081690e9e)) (q (w 0x31c173893f05a6 0x2be2c7879b015e 0xb9c21c84d70b05 0x2be057879d0b1e) (w 0x197a122c49d10c9 0x62c46a877d107e 0x8d4141845504ee 0x107c51842d38e1e)))) (q (q (q (w 0x140c22583bd899a 0x13e425986cd0762 0x177442587ed101e 0x13e2300c2b10bbe) (w 0x1ab435485b30ca6 0xec428684b3120e 0x18040d3820f0d9a 0x1664158853d0282)) (q (w 0x1d3c0b387a50922 0x20fc2b6865e89f3 0x255c5d588d502b6 0x13e411a828305a6) (w 0x2bc3d3870f0dd6 0xd4a169c79b00ae 0xc2c2d284cf0776 0x1c8c22f8a9b1562))) (w 0x17743f687f310c6 0x185c4530bbe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340335139282386731012),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,824244503850303620),(11,1139536064345866327),(12,92915846799445),(14,130868728892618215167950853),(15,936845489248256133),(19,98967322140813),(25,16979255381),(26,1612345298024325127),(31,9408875406123427233942),(38,1261030437128667143),(40,1040432681274671254),(60,139103723774005),(61,113260906021007),(64,792713258406576263),(66,1144014372185038888),(71,155037179535383),(74,122055791108238),(80,100067639189659),(86,1153058409173934249),(87,77078208505918592798875732),(90,1139547610292060348),(97,17181663448),(105,8191178622027722571918),(106,120407060545676),(107,9408654724793481052317),(123,1126021967331434643),(125,981889732597473426),(134,5792975780109901430917),(137,7674705805214861066376),(146,999903581216817175),(147,6247244631740855176926266120110086),(148,140751985631377),(149,116561924366501),(150,139103791849648),(151,886432171481282684979665190950),(159,51177427936563469212387987541813526534),(164,761166616981053492),(165,10773348927599370633253),(166,10773348923201055662084),(167,10773389486384832880644),(173,828761848849604741),(175,8707908163811694452869),(177,810742502202318980),(178,1026915284316102788),(179,139103724535895),(183,11438314421428945076231),(189,886453927976544622506294968343),(190,1153061707238965410),(196,129757876101284),(200,819750800968704134),(201,1040433780048076967),(202,1035923583082487942),(203,1035927981531652230),(205,792375319181330021054232731685),(206,9150409305613543809165),(208,8376890211578125284721349147803652),(213,1153058409308151977),(216,860289795288826018),(218,9224371949235441213587),(219,936828446482432135),(220,140204377366732),(223,1769972931565568044),(225,140754133139660),(226,1878047778421571637),(229,38388006882169101574660118),(230,1153060607526371541),(231,102266259734690),(233,262463237855265752722788368388),(236,960734561463297070718536450052),(238,633896635297792662644333117608),(241,1153052362061512877),(242,4787215711311954991283090314657960),(243,1153060604975890594),(248,9335079421529151479956),(249,1720444884831576111),(251,10847144917140509089798),(253,945896811412547758550583722047),(256,62871780360216891752513671),(257,9445872504003733766317),(259,139104999612573),(260,3726683702385613021204),(262,140754133057740),(267,779215654804922503),(269,837766849014022289),(274,572025878461734967),(277,139104932896981),(281,163425616602537183589726994436),(287,1481731012152557588),(289,117661972979867),(290,136903694672041),(292,30528992813381748808515604),(309,140754468757692),(314,105014636109975),(320,101717107875892),(325,103374632023873477340020758),(326,8458527441076799388097268620271652),(329,126941712344346214680379418),(332,1135011022027194523),(336,105015844151461),(337,124258908332187),(338,619038331847659695132846284983),(340,1135006070466060309),(343,1724939137335443543),(348,1148554809681158351),(349,1139514621251829917),(355,138551150149788),(356,1135011021691650204),(357,1720444885033271351),(359,1819512527802261548),(361,616563963442872283078314328105),(365,38387896273771052065546287),(367,1148522920622260386),(368,140200551743650),(372,15385471813333629181972),(375,139103590326429),(378,80273342496835),(380,56630687752233),(381,32039670540121858879045636),(382,70126220951326328595251362),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(389,49350165472009087438687525738035617798),(393,33551602663459632861003820),(398,1031444175731146949),(399,116561924366468),(400,125358017388676),(401,125358554259588),(413,140751851282566),(414,126457663250566),(415,14430150789),(416,846853755896435892690528419860),(422,191323345494095),(424,633902377916810261919564226722),(425,15053020595190753755202),(427,923326993851793540),(429,932334193106534532),(431,14430150852),(432,986377388634980484),(433,37783433354955438108090450),(434,1477237308465381417),(436,3911115112128344268866),(438,1878056575655616589),(440,14020088513049064480837),(443,1148536666665402551),(451,1612345298024800335),(453,115465033918169381509677135),(456,17181638863),(457,140751851282599),(461,1153052362328907825),(477,1540300898462031959),(478,1720506464261365885),(485,981902380739747986),(488,47834460512309),(494,118761551274131),(498,1130534363857469606),(504,574474002033404895991241785510),(505,14966907031),(507,69823657410009289765077124),(508,9187307311102807556150),(509,923324245609709713),(518,139103590588585),(520,9187514498681872752846),(525,32039965719555534293139522),(526,828762948898046100),(541,137453652074653),(550,136904097595599),(554,1121500773102297223),(558,11363649245956354228265),(559,1603336999258103813),(562,1126021967331893405),(563,1139527816062607517),(571,140202431127709),(572,108210298332287599078989862),(574,9187550532977523704007),(580,1040435979809603719),(592,8191322751510926254246),(597,17181638871),(598,1531279404348096532),(599,180326685523973),(600,881501563282706316697627066372),(604,1639370194458083372),(609,32039855025580842439712786),(612,57732997103667068974366868),(613,1135037413527748780),(617,1044962122512588998),(618,139103523553380),(624,37480611545690227966836802),(628,1144045712428351662),(631,71939646596776408078729384),(633,9445872495206566756540),(634,69521425950599287017750662),(635,1130528865292820684),(637,8781695141208057888974),(638,162730942472228),(639,1540353675020132434),(640,4686035992510108131383),(647,14021128846212858519629),(653,1927607717301207090),(666,1396149973305188390),(667,1153060607123431581),(673,123315119627687931564097602),(679,140203706269883),(681,1144052860663316666),(688,37783433323425291303231529),(690,140752388219025),(692,2150098843603716459575852614696964),(697,140203236565158),(702,1153061709118496990),(707,1337602078234935316),(717,1769950938648330244),(718,1787965337157812228),(719,16644825292),(720,129659803073003585993244677),(721,1823994134176776196),(722,1842008532686258180),(723,7748447747163028619411),(724,15385147558008749203476),(725,68725651447861),(726,1751958533056086060),(727,2150190453584585897409895756611588),(728,126035017979635242799349786),(729,3547445),(730,3137845),(731,3219725),(732,3318029),(733,3350797),(734,118209647976595),(738,3514649),(739,3547417),(740,3186971),(741,3219739),(742,3350811),(743,1072086601907026440054445768709),(744,3252517),(746,3350821),(747,1044936280432255139),(749,3350823),(752,3481897),(754,3547433),(755,1153057858411725005),(756,14499618272979467206722),(757,1783483730447679532),(758,1819512527466643500),(759,1842030525603495980),(762,37480611536681379444654146),(764,936843839980814476),(765,67102135280663800927461526),(766,75566055026152235596988563),(769,2150158270771006118241827769647145),(771,30527664611779644701933609),(774,3547447),(775,14942340130748496445506),(776,1121518367436087446),(777,139104932921557),(782,3547457),(783,3318111),(786,3449161),(787,3481929),(788,3514697),(790,1878068121400131634),(791,1945622115810689074),(792,14610298737421724516418),(793,80273342496875),(794,981897982156013608),(795,1026900988382969956),(796,3911115112128344326210),(800,15385147558010427047996),(801,1017933926738911410),(803,180324605132841),(805,1878056575655444533),(807,3449175),(809,3449189),(811,119688268305299409180672066),(812,1153060604506030237),(814,1261055728110870548),(815,954843394345042004),(816,1134987379439861884),(818,71335183677954199131553924),(819,963850593599782998),(820,819735405523927094),(822,67102135271651103778979985),(823,1044962114592628775),(824,3481957),(827,31133566489221897969254408),(829,3449191),(830,3481959),(837,274854729019115366590001463342),(838,1035908187637710950),(840,136904701575352),(841,1860053722890649650),(842,810728206269186100),(843,80274013601924),(844,1139532766214004893),(845,101167352012950),(846,17181638751),(847,1153061709118496987),(848,120411020501188),(850,117110270566547),(851,1121522215793647785),(855,470472832268456805746699124823),(856,3800484190580992409622),(863,15053034108739421585474),(864,136354073264332),(868,1932092074602184724),(869,1144045709810942134),(875,14430150864),(879,828762948495523990),(884,1116979029653635204),(889,113812205387921),(893,127006881996969),(895,1878069770868924493),(897,140204444541112),(899,14027227188),(900,1531292599561445461),(901,1153052362061684941),(902,1148556459015700687),(904,77380587570814081209483421),(906,1153060609539743912),(908,1121514516997644423),(910,8781695141208258961583),(911,1153051262549565585),(912,1035926876180766772),(915,1144007222541082709),(917,140204444541154),(922,32947139744644019507281964),(928,1333121018059104264),(934,1144039658134085701),(940,812120705626208014630497304617),(944,1491011),(945,125358352932996),(951,13134536697925339521029),(956,1139528367697461300),(958,846777897163571333),(960,140204712976546),(961,15385134050509878386741),(962,13208332683068834242601),(963,14020088513050138288205),(964,1032498819066746063026261762116),(965,180325276221481),(967,136349240836228),(969,15384967400829514850324),(970,9371513495230343659596),(971,77380587534761645697310888),(976,1603340847884836949),(983,14094753694022032130095),(989,1711436585126060123),(994,1842020080779714564),(999,117661570228375),(1001,122060220833975),(1003,1819524075560099884),(1007,1540287703718486098),(1008,855785096552554646),(1009,9335034403677772824780),(1010,1720444885033271358),(1011,1540282755446382614),(1012,26296424243129542303432724),(1013,421967749342159459622661963987299036446724),(1014,3416421),(1015,1387155418501308469),(1016,1387155418501275701),(1017,3383639),(1018,2810185),(1019,3800452665382459850760),(1020,3383607),(1021,3416445),(1022,1153061708313116883),(1023,13208364209366676987945),(1024,2810137),(1025,15385147574503235821645),(1026,122609238179892),(1027,999919526551462038),(1028,9445872506201884500116),(1029,26296165957184563393626132),(1030,1531274456680013844),(1031,3383679),(1032,140204713124076),(1033,1387141674538803220),(1034,1612349146651205702),(1035,140754603188414),(1036,1153040266292748433),(1037,117110606110867),(1038,12950091770787864870978),(1039,2576175536713622981926657091674158),(1040,1544781406935744532),(1041,9445881510652762488994),(1042,3121461),(1043,115461677083684206663426110),(1044,4685864854623078506549),(1045,107606942186586264648056868),(1046,1148519072331612310),(1047,3416405),(1048,3449173),(1049,118761685926038),(1050,1121527164602982598),(1051,17114833084),(1052,1387155418165714980),(1053,140754468774076),(1054,262470492037476332793191841836),(1055,846777897163399315),(1056,959370087072440467),(1057,118211795656861),(1058,140203236565127),(1059,1153060609606459549),(1060,67103352950414751847989380),(1061,3416373),(1062,140754468577468),(1063,2793781),(1064,25692699239112873404039188),(1065,1139528367697477686),(1066,9187519006130528878756),(1067,68457391973387330436585070876067946504),(1068,3514709),(1069,140204511797431),(1070,1153058409375244457),(1071,140754468438125),(1073,3383655),(1075,153937466523655),(1076,1139532766213980314),(1077,170428463505427),(1078,999919524336812174),(1079,1715904446934171668),(1080,828762948695810071),(1081,1396185707164614694),(1083,1026919676791791668),(1085,1724930340168548422),(1086,1153061709319880926),(1087,38387896201690914952200230),(1088,1396161518378606614),(1089,2535563671855448907461402672087084),(1090,1139514621721690274),(1091,1387141674270367780),(1092,1121496924677243028),(1093,1121499673590669476),(1094,1126021967331868829),(1095,1261055727171174407),(1096,1396149973036736550),(1098,9371945888628964769934),(1100,1126024165750956215),(1101,3121495),(1102,3514711),(1103,1400667318371532822),(1105,1531278304836354068),(1107,1387177408264028180),(1108,116561924366471),(1109,77380034150470326601253037),(1110,9445804950007913750701),(1111,38387453520385335926317078),(1112,77380550686333686760734924),(1114,833265998501306502),(1115,1148555905367113890),(1117,180325276237865),(1118,1531279404817883218),(1119,116562259910788),(1120,114860497212360430753120276),(1121,1026920776303419446),(1122,819754093932625941),(1123,1531305793096949828),(1124,846777897297813668),(1126,1711498158918287452),(1127,8449437548707872874653),(1129,4612172457770383466516),(1130,851279847053607069),(1132,140202431103133),(1133,169876023050248),(1134,3984951637364395507720),(1135,250089580634885928402423152660),(1136,139104932765880),(1137,828761849185280148),(1138,17114579089),(1139,98966516178965),(1140,619027450555899340452879679645),(1141,11275468809),(1142,1121500773102297238),(1144,2793753),(1145,1067479019996881028),(1146,2810165),(1147,1265559329550417942),(1148,26297162157928486757777430),(1149,1950105371452784676),(1151,117661570228358),(1154,8560320698775009263749),(1155,1711436586065690677),(1159,7674638263315883761806),(1161,8781474434586324025489),(1162,120409140994196),(1163,1012738319093439253098075930628),(1164,140754603163886),(1165,1153058409375260853),(1166,8560320698774472663204),(1167,1044961022799618212),(1169,1026918033095172228),(1170,1535760461839237140),(1171,1153052362061488304),(1172,162730942472230),(1173,140754200207544),(1175,114360954527880),(1177,1265567026333237268),(1178,16711999672),(1179,1121523316177813670),(1180,120411020517574),(1181,2810153),(1185,896317493198864519),(1186,17181638861),(1188,102767107193236858792738836),(1189,140752388292815),(1190,140751985631440),(1191,140751985631439),(1192,140752186966231),(1194,70126220757663846895992982),(1195,1040432681274720431),(1196,936861431831044165),(1197,846777897163235461),(1198,103366643654804),(1200,1035945576267300947),(1201,1044962122310688903),(1202,1022420481855627428),(1203,1400689311288770615),(1204,127008962560166),(1205,6789226075723526119559),(1208,8449437547608159715461),(1209,1076461478293684399),(1211,828762948898250902),(1215,1017928977191755954),(1216,999900284628361366),(1217,96766755176584),(1218,846767450192248965),(1219,1612345298226176038),(1220,1724930340168548374),(1221,1711437685778513980),(1222,77380661366798127675490449),(1223,950360688592978068),(1224,116558702747783),(1225,139104932528297),(1227,1720444885033402430),(1231,1135032458745126981),(1232,125355601207437),(1233,923341288241315985),(1234,1909596069181636702),(1235,1477236208819634217),(1236,1144034165945630846),(1237,16980590821),(1238,16711868585),(1239,208924121587772),(1240,8412674679793524318365),(1241,208915598639163),(1242,136353871487108),(1245,107606942186589563183054925),(1247,131406002446470),(1249,1153060606586691772),(1250,1396220891536703526),(1252,9445881511203122577584),(1254,9445872479811256221844),(1255,210015244607582),(1256,136904834859108),(1257,1531279404482338836),(1258,591805464999363113123472277638),(1259,108312969494662),(1260,1026940575633997924),(1261,1333121018260430853),(1262,968378385771675814),(1265,113811265822860),(1266,269902968788186869195566759980),(1268,1819512527466668073),(1269,1044962122311065775),(1270,981902380337037398),(1271,1711471770773463132),(1272,2089105),(1273,1400667318572466196),(1275,1607807609510068232),(1276,31133566403654604560826376),(1277,10920936392636995239944),(1278,13208332683068297371689),(1279,1153058408301519029),(1283,8560329705974331129990),(1285,77380661366798129219485894),(1288,77380661294716892325626013),(1290,136903627808916),(1293,17114652855),(1295,1130504673687797908),(1296,70126220933327874010955926),(1297,117110136283270),(1298,564557484106178380711255556244),(1299,936844939492442252),(1300,4685743240939995267094),(1301,70126220951332925597876358),(1302,1715941285204705342),(1303,1121523316176773159),(1304,1720444885033402462),(1305,140204444549336),(1307,923341288241266833),(1308,140754603188429),(1309,114360954527884),(1310,1603350193599430733),(1311,64382089111547529435299997),(1313,1396172513025081391),(1314,8560329705973257265287),(1315,24483625881581596249735172),(1317,1144052860663316671),(1318,140204444418232),(1319,16980590828),(1320,9150648037628500541540),(1321,140754468946149),(1322,9445872504002324308144),(1323,120410819035284),(1324,1044961022799421613),(1325,140754200355000),(1327,140754200338616),(1328,140204444524728),(1329,1121526065091354820),(1333,140754199961769),(1334,69520245219352135872135336),(1335,1153058409308528824),(1336,1076487319165960318),(1339,633902377326298265033976938658),(1340,3800484189481279455252),(1341,8449437547608159789189),(1343,188022327394323),(1344,1603340847884836900),(1345,1540278906820018231),(1346,118761551708293),(1348,1396185709312139317),(1350,140754602934447),(1351,17181687953),(1352,16980361361),(1353,16711925976),(1354,1153061708312993982),(1355,140754602811582),(1356,70126147164355531113824388),(1357,188023401275411),(1358,1711436586065633325),(1364,36875853429412795251048468),(1365,136903627784342),(1368,1612349146651205719),(1369,197367035363369),(1371,140754200355032),(1373,1720444884832075831),(1374,1153058409308528856),(1376,999917878962176135),(1377,1121518367436087431),(1378,16712007895),(1379,1139538264443338916),(1380,70126147164364328817426564),(1381,17114800344),(1383,3210102802482377187336),(1384,16711999704),(1385,1720497661725876279),(1386,1396185707164614678),(1387,1396185707164639254),(1388,262470492295739762522475110406),(1391,923334691171475592),(1392,136354073288849),(1393,1711436585125773371),(1395,1117020816129425449),(1396,9445881511201579065520),(1398,732948758531360015135107252228),(1399,16980418748),(1401,126035018141776923609833493),(1402,139104932921528),(1403,140204444549304),(1404,175933739221052),(1406,139104932913336),(1408,1477228511097069575),(1409,981901280825409620),(1410,9408654726442077364369),(1412,886464203846024866999950450725),(1413,1540287703248683030),(1414,1148545463832068262),(1415,2150170653798250262905154383044652),(1416,140754200363221),(1417,71335183677961894102401192),(1419,15385147574503101579341),(1420,1860038328989499447),(1421,9445872513896787853474),(1423,1603336999258464292),(1425,136351858475049),(1426,16711999703),(1427,8560320698774942154901),(1428,140204444410040),(1429,16711868600),(1431,17181688013),(1433,1711436586065559597),(1434,1720444884026613847),(1435,2576128491667288936085707345477676),(1437,139104932520105),(1438,1071983720276615337),(1439,16711606441),(1442,140754468831411),(1443,130303739011220),(1445,1396163717401862197),(1446,1071984270166999079),(1449,10920927384338698674184),(1450,1071984270166999175),(1451,2150190453584401461496005454520324),(1452,1261054628464869384),(1453,188567720722440),(1454,3800484193329906098217),(1455,1477237308465479748),(1457,116561924366485),(1458,815249400095998013),(1460,6936846556150277352343544537473028),(1462,9371945897975350673543),(1463,103374594950228149008785430),(1464,1121515618052923526),(1466,140754603163831),(1467,14905446623357811671084),(1468,208915598770235),(1469,129757876101316),(1470,8560329705973257527431),(1471,227056332455986),(1473,10920963408737201324040),(1474,7305658333200229924999),(1475,140203236565190),(1477,180326282944580),(1478,981897982156111924),(1479,855785096552431751),(1480,195720251220053),(1481,981897982156128310),(1483,1135026966690889852),(1484,1035947774888738918),(1486,3800484193329906098198),(1487,1044961022799356068),(1488,125909249401001),(1490,1603338098971279396),(1491,1026919677798555669),(1492,102266461036706),(1493,105015642783906),(1494,119860593524892),(1496,17181638801),(1497,140204377293012),(1498,6936759492618826784916),(1499,1842018981268070406),(1500,32039855016569794759639046),(1501,20771337599840442171142088128733569045),(1504,11363685274753373192237),(1505,17181688015),(1509,100616253898804),(1510,136351724003460),(1512,75264155684703894810968198),(1513,228703116754952),(1520,21103644603738430964414112925221240876),(1521,16980312209),(1522,1044962122311000230),(1526,2072783),(1527,136903694680233),(1528,8560320698774942154884),(1530,1720444885033271343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11740e9ca9b03a5 0x19ac5ab85b30fe6 0x237454083110cea 0x5cc0a0832b08a6) (w 0xc4602b867702da 0x227442b845f03a5 0x19e433f88630fda 0x12cc28484cd1562)) (q (w 0x83c36683b10622 0x16641858741034e 0x50433b817302da 0x114c02b879f0eee) (w 0x3640ad865e82db 0x9dc13d8bab01be 0x28ea0e9c2350e1e 0x232408088d50762))) (q (q (w 0x68c09c86cd1112 0x74c0b480570e1e 0x261c34085e50506 0x1bac14181d302d2) (w 0xb4c3ce816d0e9e 0x2be05787a70f36 0x2be0578b3f0e6d 0x5ec33f8629095d)) (q (w 0x5ee2018bee82db 0x12b20e9c2290fd1 0x1212169c2090a2a 0x2a62185c133026e) (w 0xeb42234311892e 0x4cc0068a0688bb 0xdcc20d44f9826e 0x180640e84248adb)))) (q (q (q (w 0x1c8e09b813108d5 0xd0e1c383290685 0x4dc09884bb08dd 0x4dc098891e870f) (w 0x1c045118258826f 0xb4e05982d28fd3 0x20e240ec8f51505 0x20e60a082d3109e)) (q (w 0x163c427c4310891 0x194c3d048578806 0xac43f446538d52 0x4c40068135054e) (w 0x145c219812e826b 0x4be1348263018e 0x98e28a885f08b5 0x168a3f4c0e30cd9))) (q (q (w 0x2d6242fc0ab0162 0x10e453b486180ae 0xed4499865c90cb 0x21e620283da90eb) (w 0x1fc2449c4291581 0x26a240ec3b5103a 0x20aa44bc3a7075a 0x682415c82f0fda)) (q (w 0x134a0d0c055009e 0xbe43e544d3866a 0x166424b8b109143 0x202e114880a914b) (w 0x1b72459c4bd08d1 0x1124227842d112e 0x1e9c3ed8599080a 0x22e602b89fa912f))))) (q (q (q (q (w 0x42a465ca451455 0x20ca14cc1050532 0xa9c1314833877e 0x20bc3f681c507ae) (w 0x215622b885484c7 0x11f622b847d1069 0x2722468c4330f65 0x147c1bb48d78b22)) (q (w 0xdde2c78b750806 0x23be2ad8b330971 0x73a47ac1490e9d 0x278c27448fd8416) (w 0x240e1d78a549203 0xfdc07080db1091 0x183433d847887ef 0x114c559847a88f3))) (q (q (w 0x253c4a28b8c88f7 0xeac5c6484992a2 0x100c4244909874a 0x16541e687791093) (w 0x37434a490b8eba 0x20cc19f828901ca 0x5c20288e10ea2 0x1d740cc890b0e9e)) (q (w 0x165442440e588b2 0x1274309433f8eba 0x1cbc19f87790d2b 0x1de2072c75d01ca) (w 0x3943a9875d0456 0x3963ae85951092 0x23f219fc8490ea1 0xa54286850b03da)))) (q (q (q (w 0x20ce19783468ef3 0x15a247ec2430545 0x27f417d490b845e 0x1aec23c86b4921b) (w 0x20bc38444798aee 0x20d41c984829223 0x22d21c9c48d08ae 0x11e2408483008e)) (q (w 0xa8c29484130aa5 0x1974478880c8827 0x20d625e8b7a8aa7 0x13e02a804f0b39) (w 0x1565c3884511fd 0xfd620083bf07e9 0x10461ae84290821 0x134a036c06d06fd))) (q (q (w 0x7ec2bc44298916 0x134e484844483f7 0x15e605882fb07a5 0x23c611e80dd04f5) (w 0x2b0c30880930601 0x162451c43f587ea 0x2c6c105887c8b13 0x2852308c5470b02)) (q (w 0xefc2008a8507ea 0xa7614e81b087eb 0xa6014837b063d 0x6c614a81df0361) (w 0x3cc13f807b0235 0x23ac076407b8476 0x10062168b9686f7 0x19618c806506fd)))))) (q (q (q (q (q (w 0x169a18cc5150491 0x169e11a825504e6 0x62c38e820b04fd 0x115c4df848490fb) (w 0x952475c3c70016 0x247e11a829504de 0xa943f0824d17e1 0xf0c28f800508ae)) (q (w 0x120a1e1c09f078e 0x2641e1891f11d6 0x37447f43c388ae 0x1214241827f072a) (w 0xf0c294829f0016 0x2c9a475c457046a 0x24c3f0891f84a2 0xa7c47585a70176))) (q (q (w 0xf0c29482a30536 0x2c9a151c23508ae 0x11ac0f682590176 0x115c0c581cf02ba) (w 0xf0e1518011046a 0x9ec0e78251173d 0x4411a809310fa 0x94622b83c30546)) (q (w 0x57423581ed04b1 0x73c06c887c8787 0x4415182510786 0x25c2128c23508ae) (w 0x25fa151c161164e 0xd7412c81cf0796 0x11ac47f8b27097e 0x63c180800302c2)))) (q (q (q (w 0x120c240871d0266 0x169e128823508ae 0x115c0ae8b270785 0x13b422243c3846a) (w 0xd6418f846909d6 0xa7c29483cb081e 0x114141827f080e 0x115c0c784851286)) (q (w 0x1c762d38251046a 0x23ae275891b0f1d 0x115c38e82ff08d2 0xf0c0e785a704a2) (w 0x2420784448e3b 0x136427584ed0a52 0xc6c12c84070536 0x11b42358b270506))) (q (q (w 0x73c38e81610546 0xf0c2d3823508ae 0x21f43e784848547 0x115c151818b09ce) (w 0x1c92151c5a7046a 0x11ac207c4eb1236 0x115c2d382a30262 0xc74459800e8547)) (q (w 0x9fc14f85290782 0x8d423f88ff008a 0x115c4f58a59039e 0x111626c82a309f2) (w 0x11fe0c781610f1d 0x169e236890505fd 0x169c275891b08fd 0x9442228485031e))))) (q (q (q (q (w 0x11a415184f908ae 0x12140c785a713ae 0x13e41288457088a 0x5842d344458546) (w 0x120c240818f0602 0xa8c27c825108ae 0x23ac240418f888a 0x5844eb830108d2)) (q (w 0xa8e22b82510b4e 0x4cc391840f0905 0x2df2099c4570546 0x136400442a38672) (w 0x23aa207c2ff0636 0x103c236846902c2 0x62c1e181cf0c86 0x8d424284810616))) (q (q (w 0x63c151813304a2 0x190c17e430b88ae 0x584236831b0012 0x94411a83c30602) (w 0xcd422b82a30266 0x2b22128c18f0616 0x9440038131026e 0x115c0c782a30266)) (q (w 0x63e01986ec8267 0x94607a842d0239 0x1ce2099c48b0265 0x1ec2151c7370066) (w 0x2af217ec7a30066 0x123423e43018b32 0xc6e54786968617 0xc6a1e1c591109d)))) (q (q (q (w 0x99a18dc5910872 0xf620fbc26503ee 0x2c42ce440f8af2 0x1572222c6570156) (w 0x75e15982f303ae 0x9a223ec92507ad 0x11fe1da80d1113e 0x1f4a2bcc0f30241)) (q (w 0xf1444945a78866 0x1c760d88778878b 0x22ba189c4a50625 0xc344154723899e) (w 0x68602b81a08ef3 0x13ba131c0b304c5 0x1f3e283848303fa 0x1a7e2c8854d0d3d))) (q (q (w 0xd4a3e9c42d0895 0x3443e2823316fe 0x6f448380cf0196 0x1f141a984a30952) (w 0x22dc0fe8482837b 0x10443642338a3a 0x7ea020c8ff001e 0x150c34783530842)) (q (w 0xb260e082c883f7 0x150e29f840b0abd 0x1a3e1d583a513b1 0x20ae3d480330f35) (w 0xdfa427c5991761 0x13d2037c06f098a 0x2b2a06ec00b01ba 0xb5423c44c5880a))))))) (q (q (q (q (q (q (w 0x55c45f87ce89eb 0x2dec0c4845702c2 0x125c56247cf8916 0xfac1c48b0e90db) (w 0x1fe43f98a831696 0x2c4076438981a2 0x75c2b4405380a6 0x8c4117851304be)) (q (w 0xfae1d88a2684bf 0x206422783ad1731 0x2f8a40cc40312a2 0x1eac019879d080a) (w 0x2a4240cc5951032 0x20643e3487d8866 0x100c2ca84aa9033 0x206640c86d28957))) (q (q (w 0xb54132825f04d1 0x73a12fc25d0ec2 0x8ee292823b1742 0xfd2449c32306fd) (w 0x2a2446843f58866 0x227420f828a913f 0x227c06882d50c16 0x13c419428b8eba)) (q (w 0xee41a1863105f6 0x20845854631876e 0x1f4400c4821876a 0x1ecc3d287451067) (w 0x227c2028bee913f 0x227e3a2817b0e8a 0x209a457c9ad0e89 0x2d7c10b87c90326)))) (q (q (q (w 0x2a1418385510cc2 0x2e5c1e086a108ca 0x14ac1d083ad074e 0x1014224844707ba) (w 0x183435d86090c4e 0x1d7454486db0dee 0x22bc3d982870516 0x227c142877305aa)) (q (w 0xaa44f941938e8a 0x1d7454481930f4a 0x22bc3d980d1050e 0x1d1444f82850ee6) (w 0x22bc41987b28327 0x13143d2428b8e8a 0x64e0c987dd0516 0x4441538af9010d))) (q (q (w 0xeb403483fb0216 0x29c5cb86db0dee 0x16fc32e842d086e 0x1f7416a8b190c2a) (w 0xa2e0c9841f0872 0x1f443df84e11179 0x1f22154c3b50f22 0xf760c982f915a2)) (q (w 0x24dc039818d1129 0xc9436d8a2b1196 0x115c12e889d1506 0x133455d418d891a) (w 0x9a428981690906 0x63430586b904ca 0xb542b88457091a 0x1fb458f418d81a2))))) (q (q (q (q (w 0x15a43a0813d0bbe 0x9941348517045e 0x1f9c1b582a8827b 0x189c44e88bd134e) (w 0x1814304860b105e 0x2c40558327027a 0x1efc4cf8875159e 0x15c1da87c9031a)) (q (w 0x10143d280d105f2 0x1e443e882d507ba 0x63614581930332 0x1f9c193836d0551) (w 0x34402b8acf134e 0x20bc1868459076a 0x227430486270c0a 0x22da154c1930c16))) (q (q (w 0x16042c181d109ca 0xcb42d182cd059e 0x2c405587c9027a 0xbe402b8875159e) (w 0x1f4418682a901a2 0xa2c0c987290f22 0xed40c687dd0b1e 0xae615c80548553)) (q (w 0xf8c0c982f90f92 0xaa43df818d0fba 0x1ecc42186f68553 0x66412e8289031a) (w 0x10445cb436d8326 0x101455b8945129e 0xa2c22443dd8b32 0x215c3d9858f080a)))) (q (q (q (w 0x1eca145c36d0fba 0x29343ee818d07ba 0x25320c6c4050516 0x21b44cf878b0742) (w 0xaa43d984030326 0x18a42cc818d0f4a 0xaa459287b28517 0x4ba1b6c18d0f4a)) (q (w 0x19fc1b687c902e2 0x1f7416a828b0c16 0xaa43d9840310ae 0x4be0c9818d0f4a) (w 0x31c35889570f91 0x1bdc09c88d5083a 0x1ca4053888904aa 0x39411a82830f66))) (q (q (w 0x24d43e4418d8f7e 0x274c322862706ca 0x64c3df899f031a 0x10143d284030f66) (w 0x4bc3b980e50506 0x2eac4678990831b 0x25dc13d8195083a 0x8d439480c70fc2)) (q (w 0x244c36d428b8266 0x68c4b9820f02d2 0x1bdc09c88d5034e 0x3b4053888904aa) (w 0x2c2c3f985bf0bba 0x63409987c90516 0x1ca40728283046a 0x15c09787730332)))))) (q (q (q (q (q (w 0x100c3d983b50326 0x21820c6c4050f4a 0x68e1da8b0b1002 0x69e1da823f06c9) (w 0x102c107c4231771 0x20bc3f9880d0fbe 0x8fe1da86230c42 0xe8a145c59914bd)) (q (w 0x1934417880d069a 0xaa619583b507d2 0xaa4107c421041d 0x32c195823f1176) (w 0x69c18481a3019e 0x148401f423f8166 0x14b411f87dd16ea 0x1f1431e865b0516))) (q (q (w 0x68c06381a7061e 0x6643c887d10f92 0x1ecc0c9812f0ee6 0x10143d280b30806) (w 0x2e5c25e81dc847f 0x6642cc83b10fa6 0x115c24682410326 0x19b2145c18d047e)) (q (w 0x13640f1848304e6 0xe9c21b8599126a 0x1ca436d86f70516 0x115c246812f0ee6) (w 0x237a097c18d047e 0x4bc3df899f0282 0x1e941da818d0166 0x64c20184050f66)))) (q (q (q (w 0x192428b88fa825f 0x6360a082d30412 0xeb420041938166 0x1b6c22784490722) (w 0x66a097c599025e 0xfc20cdc60d0c3a 0x4bc3ec4209830a 0x153421e8580847f)) (q (w 0xedc1dc8bb88517 0xd2a154c3d907aa 0x27120d2c1a50736 0x287c12b857f044e) (w 0x12cc02b81a485a7 0x189c2f0830d0f42 0x181430487ed02e2 0x15c4fc813905a6))) (q (q (w 0x18c2169c30d02e2 0x269c1ec84ad06d6 0x19cc431862910b2 0xd2e18684530cd6) (w 0xf64256837305f5 0x189c0d2434d861a 0xd3432486450bca 0x29c1a587a10966)) (q (w 0xcbc19482d30286 0x15c23d875113f2 0x1eb43bd830d1072 0x29843d4858d02e2) (w 0x29c1a687a0834b 0x19e412d882f0fda 0x1bb419787ff11aa 0x69423d84cd09be))))) (q (q (q (q (w 0xc343d6871302e2 0x5043a881430272 0x1164239849f0a5e 0x115433341a58332) (w 0x235405e80b705ca 0x1d9c444888b0dda 0x1d4409c8713034a 0x1164239849f0282)) (q (w 0x195c4c541a58332 0x244129859d054e 0x1a4c35580ed044e 0x192431f88590b8e) (w 0x1eb43bd834d05f6 0x2052048c53d08a6 0xb4e26783291566 0xd2c3d08a3d0121))) (q (q (w 0x1d4402b87ad0ef6 0xc3416984530326 0x1ed40d28af68123 0x2e943b781390122) (w 0xe0c22983cd080e 0xc34323832f134e 0x7542dd805e8123 0x10641a985e513b6)) (q (w 0x50c1ec8709003a 0x19d4339834b10b2 0x269c32383830122 0x24d43d58057061a) (w 0xf34203877b0f5a 0xd44868000803b 0x3b4256876f0772 0x20bc3f686ff10c6)))) (q (q (q (w 0x18ac31186210b8e 0x24d43d58453003a 0x101c02b87ad0ef6 0x16543cb4001879a) (w 0x116400087b30582 0xf340c98751080e 0x7637680018332 0x31c36783251709)) (q (w 0x994323896302d2 0x1834313866710e6 0x192432280bd016e 0x145409c84ad139a) (w 0x116c23187ab0a2e 0x12cc135830d0f42 0x1d4437682c10ade 0x17d201ac2d50326))) (q (q (w 0x12b41c1836b076e 0x21644d3864707b2 0x1ed401a86730c52 0x1d9c37682c1106e) (w 0x165400e852f0506 0xc343d6877b0f66 0xf3420381930ea2 0xd620c8638803b)) (q (w 0x191c1ec87090706 0x19cc3148859134e 0x1d644d34091861a 0x1ed20d2c419061a) (w 0x27c41d8844b15a6 0x694310880f0d9e 0x1eb418683d90e12 0x105c01a41a58ef6)))))))) (q (q (q (q (q (q (q (w 0x166c02f85ce806b 0x143c1d1863b0b6e 0xa0c3b380c903ab 0xdc1c186ed0002) (w 0x3b43a089a70c8e 0x171c2f286270d56 0xc34324864510b2 0x64c3a8840700ae)) (q (w 0x1eb41e6801d0122 0xa0c00040378ef6 0xdc0d287670dda 0x64c3a884070b32) (w 0x2e92000c01d079a 0x9dc3d5816913ee 0x4e446a8bab12ae 0x8d4444825511c6))) (q (q (w 0x4f200ec7130506 0x2c4055805701d2 0x17943a082cf0c1a 0x1dec3d6885f00ae) (w 0x1d9c00e87b0806f 0x1d4402b830d006e 0xde37680a70326 0x743b380cd02dd)) (q (w 0x29c37680370f62 0x64c3a88057061a 0x1ec200ec5e50c1a 0x7400086cf109e) (w 0x45f186ce803b 0x1d440f886ec8003 0x11640cc80a70166 0x22f2000c7b30002)))) (q (q (q (w 0x18e451e84190a2a 0x269c32387090706 0x7431586490cea 0xc343d6877b0002) (w 0x7bc1be84ca8003 0xcac43b88dc803b 0xddc58887510e9e 0xde22984590b1e)) (q (w 0x147448483510afd 0x1c0439584d70d3e 0x2c42d7413d8b32 0x5be25b847b0156) (w 0x1d543908037034e 0x1d5c1bb8751027a 0x116443b80570e96 0xde2cc8b110e9e))) (q (q (w 0x1d5420182f90ea1 0x1d2414487030a72 0x1d6c2cc8199006e 0xbe45948750806f) (w 0x1d6c0cc87490512 0x69c0b788dc834b 0x11643a5875710ee 0x134a0b7c45300ae)) (q (w 0x101421c82e70516 0x1d44390816f0e9e 0x12443aa81a506ee 0xde3ad8599006e) (w 0x11240d2c9451009 0x1c840b7874f080a 0xcfc239875b0b32 0x21220f7c75b0b32))))) (q (q (q (q (w 0x1c2430141f18b32 0x179441789290e82 0x95602b86bb0d66 0x20f436485e30e81) (w 0x2cd41f38bb705ae 0x95451881fb0aee 0x120424284cd02d2 0xcb4192853d00ae)) (q (w 0x171c3e280ec84ab 0x2524048864908be 0x11643a58757176e 0x2444359426b80ae) (w 0x114413581fb06a6 0x1d543a5875704aa 0x10641b141fb865a 0x2c40de4255896a))) (q (q (w 0x1fcc384894907da 0x188c310882f0ff6 0x21dc3a581fb0c8e 0x14f41da825508b2) (w 0x191c3fa83e8837b 0xed40de83270846 0x1d3c43b81f10ea2 0x7bc3aa84911622)) (q (w 0x1d6c2cc80370ebe 0x14f455d403788b2 0x166454741bd899a 0x1d7c112841f0d8a) (w 0x39417c87550e06 0x7be0cc82890e92 0x7ee3fc87f316dd 0x216a135c41f0449)))) (q (q (q (w 0x1a7411242c18a42 0x29ac51987490ebe 0x12742cc80e5080a 0xb965db86c885a7) (w 0xb4e3ab82d311e9 0x2b8a10dc2210435 0x142c25984cd145a 0x1b141d8821b0a1a)) (q (w 0x1c0414882ab05a2 0xca6072853d0b32 0x166425e88050895 0x16641d881dd0762) (w 0x1b1422b849105a6 0x1d7c19480370ea6 0x1cbc0728491027a 0x1c2c3a9403785a6))) (q (q (w 0xca451d816f09d2 0x201421b875f00d2 0x1c1c2cc80e50872 0x1b9439087550d8a) (w 0x1c1c22582d30e5e 0xdc2cc8b110e9e 0x1fcc27f844a81cb 0x1c1c43b83650c42)) (q (w 0xb4c3978599076a 0x39424b80370eaa 0x10142cc81a4806f 0x101422480370e9e) (w 0x7bc2cc80370e9e 0x1d4201bc2d30e5e 0x17b201bc03703e2 0x28429440e590be)))))) (q (q (q (q (q (w 0x19c2fc40a18486 0x57e012815e827b 0x2f0a01bc0370eb5 0xdbc1b8416f886a) (w 0x10ac21a89ec834b 0x7c6000879883df 0xb4e22b848b14b1 0x151411782d90b61)) (q (w 0x48407f8a3a85b3 0xa5c052432980ea 0x27640e786370782 0x46c03b807500e6) (w 0xa6c0e740a58e2e 0x45403a89d908ca 0x1a4033871700ee 0x10b421b89d8822b))) (q (q (w 0x29408a8121052f 0x404030806900ce 0xc8452b40a581fe 0xf7a08ac3a713b2) (w 0xe41908637013e 0x18403481150112 0x1d414b811d0202 0xb840d8829505d6)) (q (w 0x1c5c07f80a51756 0xe7a04fc06900ce 0xe9c100407d80fa 0x29631b800f0072) (w 0x18404f80751036 0x1f207fc0f500d2 0xe3c044403d807a 0x82c0ff803d0092)))) (q (q (q (w 0x3c07f8123040a 0x206c083863701ea 0x1d404f806100d2 0x1c5c5da8069052e) (w 0x1ef2024c09f00ce 0x1fc14b8447080a 0x21e43de407d80d2 0xe9c4ec83210782)) (q (w 0x1a408e80390112 0x2e431b807301fa 0xa5c03e80610092 0x1a414b404980d2) (w 0x18dc2a880f680fb 0x1d403989d9039e 0x1a4033871700ee 0x73a03fc07d00c2))) (q (q (w 0x48c07a80f1014a 0x1c5c03f81210af2 0x1f4030806900ce 0xf41d3808880ff) (w 0x2eac0e786cb03fe 0xd4a01ec71705c2 0x1acc35c8b1705ca 0x10841cf84cd0aee)) (q (w 0x1efc29e8225074e 0x3843d48033076a 0x7245b68895018e 0x1dfc3dc8381007a) (w 0x1f045d58769059a 0xc6018871705c2 0xec43de85990fa5 0x1e6c018806913b2))))) (q (q (q (q (w 0x19c03f807d0092 0xbe40a4873a8063 0xf940da403d8f72 0x1b2c04483a711fe) (w 0x17451282b70362 0x274030806904ea 0x1ee401e87b70032 0x2cc03086370e2e)) (q (w 0x2763d48769174e 0x75c2bb81f90625 0x1b2430d86ab0d72 0x994134822f007a) (w 0x108c04e89f31696 0xcc3df853d044a 0x47406380db0f52 0xc431b809501e2))) (q (q (w 0x1f403080490f36 0x1f045d58769059a 0x1c5c033807f05c2 0xf2414f84148063) (w 0x43c4ec81cf0c6e 0xc403b807500e6 0x1a4030807d00fe 0x2232018c71700ce)) (q (w 0x1d438b81cf053e 0xe34441403d8232 0xbcc3f2857703e6 0x1ab4351861d101e) (w 0x1f61c689e48093 0x1f9a03fc7e50aee 0x1ea44f2842316d2 0x193c00d87bd1556)))) (q (q (q (w 0x1fc35986b50f26 0x91c28c8049120e 0x10643bf87b90fde 0x1f4483401b8b56) (w 0x203c35687e50aee 0x92a024c5f70b66 0x16ac20c80490036 0xa9c00dc77f0f72)) (q (w 0x4243e087bf0a76 0x74446c8869036a 0xc44ec8409007a 0x46403b82cd01e2) (w 0x2e43cd8099014e 0x224a01ec0b7006e 0x42414a81cf03da 0x1c5c05c803d075a))) (q (q (w 0xf603a80f10062 0x1f62d9819b110d 0x3c4018803d0209 0x21c1d68296807b) (w 0xf408e81090362 0xf607880310e2e 0xf403fc0930209 0x1fa01ec0f10062)) (q (w 0x11f203fc0f10062 0x130c30787d70276 0x203c1f4838b0fca 0xf5a049c3b50fe6) (w 0x1a8c31f890712b2 0x9e4142873b0126 0x8943de84170ed2 0xeb41da853d0b56))))))) (q (q (q (q (q (q (w 0xa5c3d487c106ce 0x25c3cd84330872 0x1efc08280a70172 0x1d446a82bb006e) (w 0x1fc08f811b083e 0xc43bf87170f72 0xa9c01e80f1011a 0xf601880f10212)) (q (w 0xc8c03780c50531 0xf401882970762 0xf62aa8241079a 0xcc03fc4330f51) (w 0x1eda01ec03d0f7e 0x8c4485408d85f2 0x25e216888c812b 0x9f204cc60d1101))) (q (q (w 0x2f4201cc03b0072 0xac0d480c50016 0x10142468457164e 0x2c4ea84ee813b) (w 0xac0b180c50382 0x274593848d08ae 0x247c202848d08ae 0x1014246845707c6)) (q (w 0x2742018766813b 0x241c412824a813b 0x73c46a895c813f 0x1c141c986e709b6) (w 0x296449a809d0b32 0xc042018457091a 0x142a04ec9350512 0xbc45f4047808e)))) (q (q (q (w 0x1d9c00c809c814b 0x1db420284030eca 0x8ec104409d8602 0xa1405684f10bae) (w 0x1a9c22b848d13d6 0x27e29e809e815b 0x2dc205cc513120d 0x164c38a40c5872a)) (q (w 0x3de2a882a481b7 0xac437c88e7013d 0xac14c86eb006e 0x12cc25f8139004e) (w 0x4cc53188550622 0x36c09784570e56 0x2940ee4027880a 0x13b41c9402b88d6))) (q (q (w 0x3da04fc5990806 0xe64242800904de 0x112c1c9833b058e 0x4cc24684570532) (w 0xa449a80db0006 0x27c25e831f16c6 0x166401584bf039e 0x123427c89eb0266)) (q (w 0x101401384570806 0x2cf2013c09d15a2 0x9e04e8027015a 0xa22015c867024d) (w 0xacc2f7409d8482 0x29605c8246813f 0x1e62056c18f0dd5 0x2e615187a90326))))) (q (q (q (q (w 0x3de0a0884b0519 0x3f619a843f07f9 0x22c207fc1930ddd 0x4565b88355074a) (w 0x1ea2057c0af0f31 0x262451841198326 0x25c0048b2f083e 0x133426c851d0a46)) (q (w 0x45208dc487090a 0x46a062c599018a 0x2bc08c83b50676 0x24d41398003018e) (w 0x1664588891b006e 0x45607180270922 0x9c07180ff015d 0x166448d80371622))) (q (q (w 0x39a08ac1150922 0xc00280e7958a 0x1424880e68243 0x45608a80e78006) (w 0x2bc0b38119006d 0x2bd456280e70506 0x2c440138115025e 0xa8a08ac4910b32)) (q (w 0x2bd456280e7050a 0x49e24885991622 0x1ce41da811b0dc5 0x9c55b8ac5018a) (w 0x1cdc1398003018e 0xa1424885991622 0x24d408a8127025e 0x1d1a08ac4910242)))) (q (q (q (w 0x6ac13980c5161a 0x9c0938a5b156e 0x45400185990922 0x64c3e0411b81ce) (w 0x59c0628b0d0243 0x2b1413980af0232 0x2c440138a5b156e 0x246c01b81150006)) (q (w 0x46c248859901ce 0x456090874681cf 0x1cac26b851d0afd 0x135c28e89188237) (w 0x10c45a41278e56 0x110c1f9850b090e 0x249c1d285fc8267 0x19a445a809b0a16))) (q (q (w 0x11406240438086 0x4cc0218486808b 0x1db400c82888087 0x1bc08b88e88137) (w 0x25c5c983ab165e 0x136c04d86e711aa 0xc8c022804309b2 0x14942918a5b156e)) (q (w 0x9c38280e70a3a 0x2c4442987650ece 0x232a021c4910b32 0x2adc022809b050e) (w 0x16645888765004e 0x6446540978922 0x1db404b8691008a 0x16645888765004e)))))) (q (q (q (q (q (w 0x1d9c42980430922 0x2b1424885991622 0x122418240438922 0x39c2aa8045090a) (w 0x2adc139827104da 0x11601384910b32 0x25e01b81670171 0x25c09780d90089)) (q (w 0x2c440138285158a 0x24d424885991236 0x286c08a40438086 0xac12385130f5e) (w 0x185c2e086b30b66 0x1cec4e9864b0c92 0x2cc39c873f0e66 0x22b416f40458562))) (q (q (w 0x14742bf89d90d1e 0x135c34f870d0326 0xdc01381150e56 0x31624885991236) (w 0x19c121871d0211 0x744368801b0762 0xac405982cd1756 0x6e2d584170a7a)) (q (w 0x28c403782e90d65 0x112c266841f052e 0xa5c403406f83c6 0x24a073c3ab0d1e) (w 0x241c55486a3045a 0xdfc44c84b308a2 0x14016829b0796 0xc401e83fb0212)))) (q (q (q (w 0x62c0e780f300f6 0x107c21b829712aa 0x39c22587d300de 0x2cc3bf87b90036) (w 0x14f407f83b50562 0x3142d58419082e 0x2bc01b80450232 0x24d41428097025e)) (q (w 0x1664588891b0086 0x1140c980270922 0x9c0578097025e 0x166448d80371622) (w 0x2b1449a82850922 0x64c38740058922 0xa1400286fd0e2e 0x9c48d8037126a))) (q (q (w 0x1624885991622 0x2b143b2809b0ecd 0x1424885991622 0xac43d7802a8037) (w 0x14f401b876d0ec2 0x18742e385b3101e 0x1d9c4e986490c7e 0x2bf41fc817b025e)) (q (w 0x23140c987310036 0x9c3b48473006e 0x166458880050eca 0xc9c0ea401b8922) (w 0x1d0432389a70196 0x189c355888f01da 0x191442c85c70bca 0x15c4e980910c92))))) (q (q (q (q (w 0x18f428783a28057 0x269c5808327176e 0x189c33886ab0c8e 0x42a016c64510b2) (w 0x2e4c0348a3b11aa 0xec43e9844b086e 0x1b9c05387050d8e 0x1d843b687690056)) (q (w 0x1cc43b38853025e 0x230c00d885d158a 0x2c440028765004e 0x1ed2002c4910b32) (w 0xcb456c401b8e4e 0x20d4538830a804f 0x191c015c3070e9a 0x166436e83b10fa6))) (q (q (w 0xed41f686510c4e 0x6c3a387b501a2 0x105c3ca4031800a 0x53c3dd403d8832) (w 0x27a426185d309fa 0x26cc05880ab10be 0xf42a988bd07a6 0x170c41787fb0bc2)) (q (w 0x1f5412e87610b82 0xc9c019823f076a 0xac1e94043865a 0x9a2015c7b5076a) (w 0x150c59982ed0ad2 0x216430686ab1366 0x102429f802b0c92 0x2edc01e8663084e)))) (q (q (q (w 0x10c029865d0156 0x8fc3ea825d0ec2 0x1406882410066 0xcb4193801b0e8e) (w 0x130a01ec0310f6a 0x195c1e9802b0812 0x14c32e80ab0b3a 0x195432685c7105e)) (q (w 0xc9c196803d0fce 0x9743b080d10062 0xcc11f83b50faa 0x1400d87470f6a) (w 0x106420b83888057 0x202c2a985bf0276 0xed412e876110c2 0x2cc0688033047e))) (q (q (w 0xac01b87b50faa 0x6e002801b0e8e 0x6a015c229114d 0x2ec12c401b964a) (w 0x101456840318472 0x6e00d87a7007b 0x1d84132809504d1 0x138c54a404384ba)) (q (w 0x84430384b8808b 0x183c34586870376 0x15dc2058373071a 0x262c4d7855d0596) (w 0x14f403e86ad0d76 0xac4114825d0ec2 0x1ee278808a80df 0x2152037c2d500dd))))))))) (q (q (q (q (q (q (q (q (w 0x1554037407d923a 0x246186873680df 0x97a049c9db0ad1 0x1a8c2df860d00a6) (w 0x2a0c0fd86550c2a 0x25e1da82d501a2 0x24a021c0530085 0x1c2049c9290556)) (q (w 0x1c6044808303c2 0x167432b802d1179 0x2ac5678327065a 0x7c43d4402d8162) (w 0x26e1c686008107 0x193c1348a2f1505 0x2aec35d86b50c1a 0x2ee00280d105aa))) (q (q (w 0x2aec05d80990d75 0x1bb400280d105aa 0x136c0e788fd020e 0x14f416984f9099a) (w 0x24d448f872b0036 0x26601b8457091a 0x215205dc5990725 0xc126846b11e6)) (q (w 0x4bc05d89d50132 0x24d42cc82870e2a 0x115c01b800504ba 0x115c03e4099891a) (w 0x100c04c407d891a 0x125442e409995a2 0x15c01688748177 0xc341da825d0ec2)))) (q (q (q (w 0x1c7414e89a2805b 0x46c46b81e31162 0x107c112801b09ae 0x155400283b1151e) (w 0x22f2062c5990922 0xc9c1da89d3088a 0x145c25840e7865a 0x174c2ec802d03ee)) (q (w 0x34423980b110be 0x1924306832d061a 0x1d8407386450ce2 0x1b0a016c00504ba) (w 0x1bf4062c6e3018a 0x1401688750032 0x13e414380c48033 0x189c3238491126a))) (q (q (w 0xdc00c83ed0ca2 0x1418683b501a2 0x29c09c8b648033 0x274c23089af044e) (w 0x20bc3f687fb0c5a 0x12a4251830d076a 0x239400d402d894e 0x1f9c55d86d5083e)) (q (w 0x1294016864d0d66 0x155401b80190952 0x24d200cc00501a2 0x640008739050e) (w 0x2ec39c4019806e 0x4bc2ca80330002 0x49a00cc0370032 0x107c547402d8b32))))) (q (q (q (q (w 0x6c11286d10177 0x8fc0028599005a 0x26400c87a90066 0x46c00d4019964a) (w 0x26600282cd05aa 0x27c4225826b0035 0x1b341d88599000a 0x39e26d81e6818b)) (q (w 0x11c28e82070159 0xec4062812f01ce 0x124449a85990d9a 0x1e64387803704ba) (w 0x10145928019000a 0xb34092401995a2 0x11e114889104ce 0x1bec4f6842d0081))) (q (q (w 0x1c4432c8bed0982 0x2e456b80c7015a 0x59c3898595080a 0x10600280190482) (w 0x10143cc830d04c5 0x9040b387a90b2a 0x10602086050032 0x1c4c02087810035)) (q (w 0x10600c824102ce 0x204430884c703dd 0x26aa062c5950e26 0xe64073c7e30a92) (w 0x3fe02085950726 0x11a073c0e70081 0x4561cb8395169a 0x12040b4839d008d)))) (q (q (q (w 0x17dc3fc8115126e 0x2842b582a70fe2 0x123422b800504ba 0x6412081670f32) (w 0x120c0c08288808f 0x11c2a581cf09ce 0x1412e80ff01ce 0x16541018a6f0e26)) (q (w 0x59c020848d08ae 0x209a023c0190482 0xa9c3c982d50d66 0x15bc2b381a9060e) (w 0x131c03e8b1314c6 0x80c062801b008e 0x2cc2468457000a 0x6412081670f32))) (q (q (w 0x1014020859514de 0xc6442840418806 0x16540208ab6808f 0x14f44b38ad68083) (w 0x1cdc40e873880fb 0x185c35681d68143 0x105c42585b30092 0x9743b087f10832)) (q (w 0x12616a853d0562 0xae41c981bd0035 0x1fc42fb880f0b32 0x1402087b30562) (w 0x31659287990032 0x235c26685770035 0x88c1d880990a16 0x1ce428884950b32)))))) (q (q (q (q (q (w 0x3143d48083095a 0x17fc40788590d9e 0x1e6405987f10bee 0x1ecc00c82b1000a) (w 0xf601e8041164a 0x1572020c041025d 0xd0204cc2b51782 0x146c2e3864d10b2)) (q (w 0x2cc1da862f0c5a 0x12442cc8b110f3e 0x140688229094e 0x262a062c03d0032) (w 0x1fec345890706e6 0x1814210842303ea 0x28a4544822500fa 0x34412e87610562))) (q (q (w 0x1400c84730a7a 0x10400d853d018a 0xda002c02d007a 0xb0401f4019850e) (w 0xdea00dc005018e 0xfb432a85c713e2 0x1cf419583b50036 0x238c432401b800a)) (q (w 0x2cc01b8283046a 0x1bf42c7801b014e 0xb610d801e8037 0x76201ec3b10d85) (w 0x24418785ff0b5a 0x23e441086c902ee 0x8fc05982ad056a 0x1cdc15180a1076a)))) (q (q (q (w 0xcac06882290e7e 0x253c31a40418e72 0xc540a382488143 0x39e3be8036818b) (w 0x3960bb817901c9 0x7e044801f00b9 0xda07fc843006d 0x10bc22640bf817e)) (q (w 0x19c4f18634822b 0x35c58287d3165e 0x1b8c1d88439151a 0x1bf402080370d86) (w 0x5f2020c0050e7a 0x23b401b41178882 0x1a451d82ba8233 0x2fb43e98b03109a))) (q (q (w 0x46e38783b10b2e 0x49632486ad1181 0xda093c2bd006d 0x94c01b413382a2) (w 0x53e12b8036828f 0xda0a8c15b006d 0xa0c01b415b8fc2 0x5ee12c803682cf)) (q (w 0xda0bec25b006d 0x2dc01b40bd817a 0x62e1278036816f 0xda060c0c1006d) (w 0x8d401b415582aa 0x66e11b8036831f 0xda0d4c2b7006d 0x57401b415782ae))))) (q (q (q (q (w 0x5860b0803682bb 0x58a0d5c241051d 0x90416241638482 0x6ee15f8036836b) (w 0xda0dec847006d 0x222c01b41d19192 0x76620e803683ab 0xda0eec8d5006d)) (q (w 0x246c01b41e19112 0x7be4ad803683cf 0xda0f8c885006d 0x25c401b41f392ee) (w 0x7fe4b2803683ef 0xda100c5bd006d 0x26c401b42038f12 0x8265088036840f))) (q (q (w 0xda105ca3f006d 0x233c01b42118e32 0x8b653d80368437 0xda118c2ef006d) (w 0x35c01b42358a6e 0x8de264803681af 0xda11cc83f006d 0x9040f2423b88ce)) (q (w 0x90e4ff803683cb 0xda120c2410531 0x296401b42499082 0x93e3e78036849b) (w 0xda129c98f006d 0xb4c01b40318062 0x1e8c002879c806f 0x136066804c84af)))) (q (q (q (w 0x14f42bb809b0fc9 0x96609d824a8137 0x12f4286837508e1 0x95c01987aa84b7) (w 0x66c0d4817a84bf 0x27e155809e8353 0x292133c42b11c9 0x8fa052c84b0ff6)) (q (w 0xec400f426b8066 0x4ee09d8b82803f 0x157c48383730971 0x205c3da426d8562) (w 0x9c60b884f484df 0x9ce25f815d08e1 0x2a5a13ac9450c69 0x30c13a42798b22))) (q (q (w 0xa0e0ae817a84eb 0x1122143c0691475 0xa263a18599080a 0x1014144843704e9) (w 0x9d63a185990e86 0x21b439c83b50fbd 0x9d439b864f0e86 0x12cc01e85028513)) (q (w 0x13342cc81e7120e 0x14f45188085092e 0x1ce413587e50e86 0xf62b882750e6e) (w 0x1d0a042ca8f0d85 0x1aa435a803d10da 0x2394361403d8512 0xa2601e87470862))))))) (q (q (q (q (q (q (w 0x163c00d80410e61 0x1d1c14487390e86 0xf613a8737007a 0x42a020c54d0875) (w 0x1d0a085c061017a 0xf601e873d000a 0xa2649c83c50679 0x1664042428d8806)) (q (w 0xf601e8743083e 0x216002835d0519 0x282146c8c702f5 0x2142cc8433165e) (w 0xf62050c7430806 0x13c32b428f8ab2 0xf4c1a383430156 0x20bc313867d13a6))) (q (q (w 0xed4135864d0ca2 0x245a027c32b08a6 0x9541a985db02da 0x1d1c29e84210846) (w 0x2c2c53f87310036 0xcac0278a8307d2 0x9ac399873f0122 0x1439e8453076a)) (q (w 0x1ce413a87370e86 0x6e01e873b0142 0x2e6201ec4370ac9 0x792027c6c1000a) (w 0x2e443dc4091863a 0x1b3408d86ea8143 0xb54137411b8066 0x644c9416d859a)))) (q (q (q (w 0x79411a86f483cb 0x7962cb81e505fa 0x165c2c481b91519 0xfbc05d86d884df) (w 0x1f6c544860b113a 0x1bd42cb865904de 0x1e43e380d10656 0x1ec2137c6950e4a)) (q (w 0x9be0f2826f0d2a 0x240c5f6842d13d9 0xa443678ba9151e 0x1814521886b0fd6) (w 0x1eb412e876104c6 0x51422980c50e26 0x2cc114830d008e 0x127408d879902da))) (q (q (w 0xbf4002859504be 0x11e0f2826f1056 0x13cc2b589c309ed 0xde41c889ec818b) (w 0x62c0e683e11012 0x238420280c5013a 0x31600b87b10b2a 0x20c00282f904bd)) (q (w 0x6c12e80c505fa 0x1643c740c5808e 0x31208dc01b00b6 0x36c0624145892e) (w 0x1c7c367416d8332 0x5b400d80470976 0x2e2023c593028a 0x164c0f3861301b6))))) (q (q (q (q (w 0x2e602387671676 0x36e202884f0d9d 0x6c05c84970106 0x11e02387671676) (w 0x1b3c11a803d0121 0x147428f85490dda 0x12ec2cb840d14a6 0x2fb42f389ec8123)) (q (w 0x11c2cb8a530a92 0x6a048caef0122 0x161c5a940b982ae 0x1cc37441458282) (w 0x1eaa08fc123023e 0xb245364123800a 0xfa0abc18f01ce 0xa04416403f831e))) (q (q (w 0x2201fc18f007e 0x164413c8b2f0516 0x37c06c831b0872 0xfe50d82e7007e) (w 0x40a0b6c0010f51 0x40e03081ef021a 0x7a086c03b036d 0x1d406f817f03fa)) (q (w 0x7e0c782e304ee 0x29b2081c0bd0205 0x2cfc29487e31496 0xd5c1ad8305000a) (w 0x40c5e683610606 0x38c0c7820b03ba 0x44a081c0d901be 0x4045358a6d00ba)))) (q (q (q (w 0xec42cc800503aa 0x1c09887251796 0x63c06f801f0206 0x1ac4057401f807e) (w 0x1b4409c85991256 0x1b4c05e81f703c2 0x36400286cf0d2e 0x7c36c80e301be)) (q (w 0x29e200fc18f018e 0x4e410886cf076a 0x1b3434b81d50da2 0x2fc05b81dd0436) (w 0x7cc5d580a7017a 0x4640ec86d30d36 0xfe00f86d9000a 0x297c0ca89a10219))) (q (q (w 0x7541d88599167e 0x1a6c13d81f303ba 0xfc00f818f000a 0x167c03481b68203) (w 0x4f45d5866d0072 0xe61d8872500e6 0x7740a882390f1d 0x56c39282e31756)) (q (w 0x243c49181468207 0x2eac0ee821b042e 0x944570815b05c6 0x1c94081800300e6) (w 0x63c00f803f0202 0x21c15081d0803f 0x47421b8bad00d6 0x2eac06f800b01f6)))))) (q (q (q (q (q (w 0x2e03982dd001a 0x2c1ac896b00e1 0x1cc06f8003031e 0x77c0f580868007) (w 0x1af403983b10006 0xe00f800d1756 0x56a005c5991255 0x260a001c0df0006)) (q (w 0x8dc0d880630042 0x39c0ab82c91756 0x65201fc6e1031e 0x1ae0c7827b03e6) (w 0x2b201fc005007d 0xfc00a407191c2 0x1c459f800500d6 0x100c5f7806a802b))) (q (q (w 0x1435e801501c6 0xe00f80030dea 0x1bd200ac34f0849 0x42a00fc00302ce) (w 0xfe08f866d024e 0x774085810d0f1d 0xfc2cf80691476 0xfe1d8818f04fe)) (q (w 0x19c09e810f0211 0xec41718bab03ba 0x42c5e6803e80d7 0x1a42cf403f80d6) (w 0x774194807507d6 0x2dc08340718762 0x1ac038803f01e2 0x7c00181670db2)))) (q (q (q (w 0xe00181670e4a 0x1e3a00fc36b0835 0x6c17c871b000a 0x1e3a01fc66705fe) (w 0x1b5c191406b90da 0x1c12038c06b0ec6 0x5c06287251676 0xfc24e8502815b)) (q (w 0x71c002859909d2 0x19a43c7807105fe 0x15c41bc837506aa 0x4d407b8622807f) (w 0x1a34121801b06ca 0x142cc8405048a 0x18dc183803f0e4a 0x199c18b80ad0cc2))) (q (q (w 0x1cb201fc2ff00e2 0xfe17f803f0636 0xc82038c62306c9 0xbfc39288a5007e) (w 0x125c09b831e807f 0xc8c17f803f0e4a 0x2b61af803f807e 0xfc1c380170ccd)) (q (w 0x21f434b4017815a 0x2b632f826b0cce 0x1c9200bc661002e 0x19a207dc017135a) (w 0x3ec3928b3b018a 0x198401f8387002e 0xd8420286c0802f 0xf6c00b835706b6))))) (q (q (q (q (w 0x3ee00b8303007e 0x5a080c9ad0035 0x16440b740178022 0x42e401826a8207) (w 0xb206ec3c701b9 0x128c39a402d800e 0x43e26882da821b 0x9aa089c4a50d15)) (q (w 0xac405241198a02 0x47e29e87ae814b 0x2e743d0855715e5 0x2c2400d814908a6) (w 0x284328867d0c4e 0x1fb45d2882108b2 0x9ac1da8b0b0c9a 0x127400d40a1861a))) (q (q (w 0x4d610e801a8263 0x6a09bc21f0035 0x126c00d41338266 0x52624c801a828f) (w 0x6a0abc48f0035 0xa1400d416f8926 0x6c6111801a8317 0x6a0dbc2190035)) (q (w 0x16400d405b80b6 0x5560aa801a80b3 0x6a0e3c2810035 0x60400d417f82fe) (w 0x61e0c3801a8303 0x6a0c2c1850035 0x56400d415382a6 0x6b60d6801a82b3)))) (q (q (q (w 0x6a0d7c1af0035 0x6400d41838306 0x6e0d9801a8033 0x6520c8c1990321) (w 0x6640b241958332 0x58e0cc816282cb 0x6aa02ec19900b9 0x66404e41ab8332)) (q (w 0x3ec0568660813b 0x3ee05c846c815b 0x11a423681e902c5 0x6ce0a4846c8333) (w 0x3ea0e6c2050321 0x125c0cc41d58292 0x64c03586368333 0x1e84147864a80d7))) (q (q (w 0x1fb441780b3061a 0x1e3c035810083b3 0xefc01f887880d7 0x1ae3c7806b0cbe) (w 0x2d5c2d785411551 0x188c3268a7f095e 0x84c195867708a6 0x18dc02b80f7028a)) (q (w 0xecc29884970262 0x142cc88790d1a 0x1ac333863305ea 0xf8405380ad0562) (w 0x1e3a07bc78f007e 0x207207bc0f7080a 0x199c002868d0656 0x3dc32f82b100d6)))))))) (q (q (q (q (q (q (w 0x6845e94101815a 0xc340ec832b0c7e 0x297c31b89d308a6 0x166408086690316) (w 0x2b417a80050d1a 0x199c07b865f0166 0x64c31b406b80d6 0x197c3c7806b0332)) (q (w 0x1ae182803f01ee 0xc34050887108f5 0x63c0b38a5f0c6e 0x166403582f90cd2) (w 0x2b6002868d0656 0x19a407bc0d10141 0x4c40ea81e70c6e 0xc1401f8599015a))) (q (q (w 0xfe002868d00d6 0xbe409880190a71 0x1a3403584050b32 0x2b601f865f000a) (w 0xfc32f81670015 0x1e3c03580ad0cd2 0x16640948696807f 0x1e3c01f86670806)) (q (w 0x1ae0d88982807f 0x54c00d40ad80c2 0x23c401f4101826e 0x22a011c023035e) (w 0x18e031813500b6 0x5163e680050f85 0x66609b81b7039d 0x4520d0c4031525)))) (q (q (q (w 0xc5c23841158806 0x1a437a41af897a 0xeb4202831706fe 0x76620286d9097a) (w 0x1720efc25307bd 0x4c457b40218042 0x796156881283c3 0x84c4f482cf0a69)) (q (w 0x19c02c808083d3 0x1a94336803f026a 0xb5c26889968103 0x7ce46d824a83df) (w 0x33c19988f7111d 0x1c006801683ef 0x5bc0c08be4802f 0x2b1c096812a83fb))) (q (q (w 0xa6c28e819908d2 0x155400b883b14a6 0x58a00bc1490976 0x2e4238402f805e) (w 0x122c385412b8292 0x235c0f1823282c7 0x2401f420589ae 0x2514004c013001e)) (q (w 0x30c21b8008801f 0x6ec09981d08027 0x174434241bb838e 0x13ac2c2414d829a) (w 0x9cc28e811705c2 0x52422080fb0256 0x4ae0a6826c81f7 0x164413c828b0011))))) (q (q (q (q (w 0x74603b8008829b 0x96c00483a515d1 0x8462c881490172 0x3bc2a0822f0b61) (w 0x8542f885cb037e 0x104081800881df 0x6fe2188591165e 0x292109c4bf0cc9)) (q (w 0xa3210bc1e5021a 0x11c423583070a4a 0x6f62a381bc8433 0x22e03381350115) (w 0x61c02c80e11709 0x66445541358672 0x10e42a788231416 0x164434f816f09ae))) (q (q (w 0x2f44c2817a830f 0x86e093828282f7 0x6f210ec19b0c85 0x2cbc00441bd8b16) (w 0x88e597814c843f 0x7362b988450399 0x1b1a119c10d0ab5 0xb9c1114235951e)) (q (w 0x22111c4390b22 0x135c2c8869f02c6 0x2e40a4801a82c7 0x1c006803e846f) (w 0x74404440078022 0xea4004400d95be 0x460d88adf001a 0x1dc09e843f01a5)))) (q (q (q (w 0x22600380e30752 0x14ca069c15708d5 0xbc2344147828e 0x12ec529851d158e) (w 0x3a017c593092e 0x100c08a8599010a 0x45600383f4801f 0x140a00dc1590035)) (q (w 0x1a425e8a3b09d2 0xc3c0954157875e 0x1e0c1e7802a8257 0x56635d86b30b66) (w 0xeac1d282890d81 0x1e8c1ff84730dae 0x2a141fb41d1801e 0xefc0e887c70866))) (q (q (w 0x1c00787a307fe 0x8e643e86d883a3 0xcf42504243801e 0x260401c8089032a) (w 0x172122c43301c6 0x1cc4c1848b02be 0x8840338245097e 0x1dc41d887e9027a)) (q (w 0x64c3de80490db2 0x1f640e887cd0866 0x1c00781ab0486 0x18c02c803e827b) (w 0x2243f480dd0116 0x56404d4089800e 0x105c02482d508a6 0x22206ec53d0832)))))) (q (q (q (q (q (w 0x1dc2044c4330762 0xf8c3e3808901ba 0x4f436c878d0f9a 0x3c0e882430fb2) (w 0x15ec1c280348113 0x71431186b3068a 0xc3452840358562 0x141c2668035060e)) (q (w 0x277408482cd03da 0xfc192823d01e2 0x19c51080230096 0x1fa40c2808b00c6) (w 0x10cc3c687cd01c6 0x4d40b781b10762 0x90c3ec86d90112 0x1c09e800f03a2))) (q (q (w 0x192c359809a8047 0x8c3b8804905aa 0xac43c687cd07c6 0x1f640e88419082e) (w 0x87a011c00f0486 0x1f6a01ac1030b22 0x1bd40078023037e 0xad412c4023801e)) (q (w 0x2260c1827a8093 0x77206ec007039d 0x1c16f40e3800e 0x40e00381f081e3) (w 0x82a084c0070411 0x1c4c64135800e 0x5660038baa827b 0x17ea06bc00701ad)))) (q (q (q (w 0x1c32c415f800e 0x716003866c830b 0x20208bc007022d 0x1c0cc4081800e) (w 0x3ee00380fa8333 0x61a0e7c0070409 0x16ac3d14007800e 0xac0748ad6830f)) (q (w 0x18342d985a70ee2 0xf0c3ed898b0d5a 0x61c158802307fe 0xae01182390fb2) (w 0x64c3ce4115822a 0x64c3b441d18f6e 0x4843d341938eca 0x2e04e800a8243))) (q (q (w 0x16642d581290d99 0x454255812f0806 0x1f22011c0230056 0x111a015c76b00de) (w 0x115c06941158b3e 0xd541d2820c81a7 0x77608d80108253 0x1bd434c8b2f0385)) (q (w 0x107c2cb802305fa 0x1a6436041c38fb2 0x19f44d241ed8b3e 0x1ef42c48ab10fb6) (w 0x14240a4853b099a 0x130409683ab149e 0x61409481b703da 0x1f1c2cb82fd0dea))))) (w 0x8c3d887d900f2 0x12d8386 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,963825851366547497),(1,1499188),(2,2040039),(3,17114652712),(4,14631420108),(5,1121513417417859113),(6,8043717261627418091656),(7,2040023),(8,981871040161447976),(9,140752455401676),(10,1576312102153994317),(11,1153060608197427240),(12,136901613223976),(13,70126146939159054117806120),(14,138554371768461),(15,32039965719555534494482498),(16,81922811281449),(17,1761333),(19,2150158273491421307821162794336277),(20,14228693133),(21,76170812957720502415564841),(22,936850986806395013),(23,9335174023509872910377),(24,959370085729984564),(25,16979255381),(26,17114579162),(27,127008962355252),(28,74960190042171187485876359),(30,17181565073),(31,9798992004),(32,140202431144093),(33,6288240255593688089911211581579286),(34,1153061707843231934),(35,139104932773974),(36,11363757328498583478292),(38,1261038134985129991),(39,119860593524838),(40,1040432681274671254),(41,1261054627659563013),(42,1148544913942167758),(44,79723788034088),(45,79723788017704),(46,75325540171817),(49,936843839980740648),(50,8707822583874506072197),(53,79723989368872),(54,8707800064226497896581),(55,4686036000754431860777),(56,1873554075673985065),(60,139103723774005),(61,9482702928556592300168),(62,4686036005152478371862),(63,125359291662422),(64,549709759494818799651061268520),(65,1026938377012428841),(66,16711901399),(68,6789226075723526103080),(69,7674624743720103247912),(70,8486529149602854527017),(71,155037179535383),(72,139103590596694),(73,402915093772010781875689143081213387677714),(74,262463237633895815541051154436),(75,314474552821451150514035548201),(76,114859316620756203868667949),(77,7748194943147759566609713067475006),(78,101717039816745),(79,1842040974185308206),(80,463926292795531286),(82,1878069771338424340),(86,707144865218076712),(87,9187505487084369928276),(90,1139547610292060348),(91,86321663205428),(92,125905154768936),(93,17181057119),(94,86321663090740),(95,117108525670452),(96,117107988668468),(97,17181663448),(98,139103523487799),(105,1062976521021718568),(106,120407060545676),(107,1148513574035103796),(109,136903560699990),(110,12483674284),(113,103915527053364),(114,2150190459327278751542655389589525),(115,846777896961876020),(119,4649875532691191908779093701508421366057336850),(120,140200551833772),(123,463926292795531319),(125,9408870920117192917032),(126,1040449725517127830),(127,118211795460148),(128,8560320669634796781608),(129,139100905914420),(132,9445881505702745448500),(133,1878068120661958733),(134,4021840609816753848364),(135,4686022490508392587311),(137,33551455035463848864268334),(138,136353939062988),(139,140754602877100),(140,572004987136761911),(141,1116972981668618280),(143,14094753694022233456687),(144,9371972926716181389353),(145,136903559790678),(146,15938549880221713530900),(147,103915459944500),(148,17181901007),(149,63140865403071556289114251619404677157),(150,136347763777576),(151,16913473660),(152,16712015912),(153,95118829191208),(154,7859141735599918260276),(155,11879686184),(157,10920963413135516311560),(158,9445881514501724569745),(159,51177427936563469212387987541813526534),(162,876646),(163,1153058409173942312),(164,15638241320),(165,10773348927599370633253),(166,17114431678),(167,828760198978109492),(168,828757449729155124),(169,125905692565544),(170,90718635196456),(171,5192925802200968673070121735135377),(172,12819292332),(173,855785096552300596),(174,125905692565556),(175,8191178623127905345686),(176,125905155432500),(177,140203236565198),(178,1026915284114505769),(179,136901614297140),(182,1026938368556703785),(183,15638257704),(189,846774597017706548),(190,846777896022474804),(191,100617059360808),(192,127005338427432),(193,100616522227752),(194,140754468323485),(195,1117009264209788981),(196,129757876101284),(197,136901614297128),(198,454910295165706260),(199,12282388532),(200,819750800901324841),(201,8412670160791740522537),(202,1035923583015108649),(203,1035927981531652230),(204,12483698728),(205,12550823988),(206,9150409305613543809165),(208,16711925975),(209,3800421139084550152214),(210,1711436586065436741),(211,3800421139085556785172),(212,842263300809064500),(213,136351857418281),(214,101716033871912),(215,1044961021927202980),(216,11879456808),(217,1031448572636463144),(218,1135011022429847605),(220,140204377366732),(221,1139511322648936488),(222,140204712370228),(223,17114521757),(225,136347764121653),(226,8191178622027387027601),(227,101717106917416),(229,38388006882169101574660118),(230,9408879935012694573097),(231,9445881521648550338768),(232,8486529211176512299049),(233,3210012724991399206932),(234,1031448572635545640),(235,14020966716627682312237),(236,125908645748941),(238,9150566931600166232104),(239,7859195782093310427188),(240,140204444155944),(241,1153052362061512877),(242,1387177408666705940),(243,1153058409375260724),(244,122112945239815046927032358),(246,9335169511116435456157),(247,1720444885033345071),(249,2213847999418082689032),(251,3800421137434477232135),(253,15237402456538739040278),(254,127008761045032),(255,1022420481855488052),(256,118208037281844),(257,1032498819066385770107799896116),(259,8412674679793524121652),(263,314468810017979611403778146310),(264,9408870921765118181416),(265,70126147101309533907353732),(267,8458527413569567915109957092343828),(268,6896603643066257636832965005320244),(269,8449410521610939695156),(270,1017933926738911284),(273,2089143),(274,572025878461734967),(277,139104932896981),(278,8449437545957482864692),(280,139103590129716),(281,7707625171273383367602563061235756),(282,140752388014134),(283,8449401510561984184360),(285,1139527816062410804),(287,2064508),(288,9297933718607117778997),(289,2072791),(292,959370087072161844),(294,1044961022799355956),(295,71939794170730649035915316),(298,4612235513112969232461),(299,14227914836),(301,9445777926760680521892),(307,17114554513),(309,8322211925),(312,4686022494356817502249),(313,1044961020786090036),(316,17114456254),(323,936861434180247697),(329,126941712344346214680379418),(340,102762605791365006471888902),(343,1724939137335443543),(357,1720444885033271351),(359,1819512527802261548),(364,15385156547615750807578),(380,56630687752233),(381,32039670540121858879045636),(382,139104865665236),(399,116561924366468),(400,125358017388676),(417,13209345994085242626116),(425,15053020595190753755202),(434,1477237308465381417),(436,3911115112128344268866),(453,115465033918169381509677135),(477,1540300898462031959),(478,1720506464261365885),(488,47834460512309),(519,841831266642862133021472489478),(521,9372081020809457844379),(532,127008962699471),(558,122060287877265),(562,1126021967331893405),(571,140202431127709),(572,38387896273771049448300582),(575,3210116313280856645670),(598,1531279404348096532),(604,1639370194458083372),(618,139103523553380),(637,8781695141208057888974),(688,37783433323425291303231529),(692,2150098843603716459575852614696964),(694,32947139713126520442175554),(702,1153061709118496990),(718,1787965337157812228),(719,16644825292),(720,129659803073003585993244677),(721,1823994134176776196),(722,1842008532686258180),(724,15385147558008749203476),(725,68725651447861),(729,3547445),(730,3137845),(732,3318029),(738,3514649),(739,3547417),(740,3186971),(742,3350811),(744,3252517),(746,3350821),(752,3481897),(754,3547433),(756,14499618272979467206722),(757,1783483730447679532),(758,1819512527466643500),(759,1842030525603495980),(774,3547447),(775,14942340130748496445506),(782,3547457),(783,3318111),(786,3449161),(796,3911115112128344326210),(800,15385147558010427047996),(805,1878056575655444533),(807,3449175),(809,1715930838569099349),(811,119688268305299409180672066),(823,1044962114592628775),(829,3449191),(830,3481959),(839,125358957011044),(850,117110270566547),(855,470472832268456805746699124823),(863,15053034108739421585474),(864,136354073264332),(879,828762948495523990),(889,113812205387921),(895,1878069770868924493),(900,1531292599561445461),(902,1148556459015700687),(913,4685936919365754150934),(928,1333121018059104264),(944,1491011),(951,13134536697925339521029),(956,1878056576125411364),(962,13208332683068834242601),(963,14020088513050138288205),(969,15384967400829514850324),(994,1842020080779714564),(1001,17181663440),(1007,1540287703718486098),(1010,1720444885033271358),(1013,421967749342159459622661963987299036446724),(1014,3416421),(1017,3383639),(1019,3800452665382459850760),(1020,3383607),(1021,3416445),(1022,1153061708313116883),(1031,3383679),(1036,16980426854),(1037,117110606110867),(1039,2576175536713622981926657091674158),(1044,4685864854623078506549),(1045,1139536064413335652),(1047,3416405),(1048,3449173),(1054,262470492037476332793191841836),(1061,3416373),(1065,1139528367697477686),(1077,170428463505427),(1078,16711983319),(1079,1715904446934171668),(1081,1396185707164614694),(1082,3726634162789846163476),(1085,1724930340168548422),(1087,38387896201690914952200230),(1099,17046683732),(1101,3121495),(1102,3514711),(1104,9371981886633818906665),(1105,1531278304836354068),(1106,16711983317),(1108,116561924366471),(1116,1333122118241820708),(1117,180325276237865),(1121,1026920776303419446),(1126,1711498158918287452),(1129,4612172457770383466516),(1136,139104932765880),(1138,17114579089),(1143,114861382656092462492909644),(1152,76775608125120868756103308),(1154,8560320698775009263749),(1155,1711436586065690677),(1159,7674638263315883761806),(1162,120409140994196),(1163,1012738319093439253098075930628),(1172,162730942472230),(1173,140754200207544),(1175,114360954527880),(1181,2810153),(1186,17181638861),(1189,140752388292815),(1190,140751985631440),(1200,1035945576267300947),(1201,1044962122310688903),(1204,127008962560166),(1217,96766755176584),(1221,1711437685778513980),(1227,1720444885033402430),(1235,1477236208819634217),(1241,208915598639163),(1242,136353871487108),(1245,107606942186589563183054925),(1255,210015244607582),(1256,136904834859108),(1257,1531279404482338836),(1271,1711471770773463132),(1272,2089105),(1300,4685743240939995267094),(1304,1720444885033402462),(1307,923341288241266833),(1309,114360954527884),(1310,1603350193599430733),(1315,24483625881581596249735172),(1321,140754468946149),(1327,140754200338616),(1328,140204444524728),(1348,1396185709312139317),(1350,140754602934447),(1351,17181687953),(1357,188023401275411),(1358,1711436586065633325),(1379,1139538264443338916),(1383,3210102802482377187336),(1386,1396185707164614678),(1391,923334691171475592),(1395,1117020816129425449),(1398,732948758531360015135107252228),(1413,1540287703248683030),(1416,140754200363221),(1419,15385147574503101579341),(1425,136351858475049),(1427,8560320698774942154901),(1429,16711868600),(1431,17181688013),(1435,2576128491667288936085707345477676),(1442,140754468831411),(1443,130303739011220),(1450,1071984270166999175),(1453,188567720722440),(1454,3800484193329906098217),(1457,116561924366485),(1467,14905446623357811671084),(1468,208915598770235),(1469,129757876101316),(1477,180326282944580),(1479,855785096552431751),(1497,140204377293012),(1499,1842018981268070406),(1500,32039855016569794759639046),(1501,20771337599840442171142088128733569045),(1510,136351724003460),(1520,21103644603738430964414112925221240876),(1522,1044962122311000230),(1530,1720444885033271343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2d140ec86af0f79 0xb8c0f684c1128a 0x1bd40c285970252 0x4b40d582f90ee2) (w 0xbf42cb87c70386 0x8c3d887d900f2 0xd623b803480f3 0x24542a881eb0369)) (q (w 0x57a06ac46501aa 0x4a6045892f179a 0x1fec054809901dd 0x18140e981f51096) (w 0x2a2416a8a2900fa 0x14f4158822901a2 0x1a9406a81dc80fb 0x26605380b30f46))) (q (q (w 0x1afc0ed811f0bdd 0x294407861b03ca 0x16fc2e2884b0b52 0xac407681f30b82) (w 0x20420384468153 0x31c031c1c500c6 0x1f43b880990152 0x1f343c684210846)) (q (w 0x1e42aa80230f62 0x1b641d886f5083e 0x1dc405681288103 0x1084040807d0096) (w 0x1b641d888e50fb6 0x1e401187b10f9a 0x1ba040c6f5083e 0x15b42ae406f85f2)))) (q (q (q (w 0x71204cc53d1316 0x172077c241033a 0x1dc03986c100ca 0x8844878b47001a) (w 0x2cc3d180d501de 0xec420f8555014e 0x1bc3b886f50db2 0x8c3d880790102)) (q (w 0x3d403686c0801b 0x1745a38105004a 0x19c03b89830042 0xe4010c221121e) (w 0x3405480c7038a 0x1b641d8806f0ee2 0x1f343c684230dea 0x107c03c80230f62))) (q (q (w 0x3604081ab00ae 0x1f6c032c8e50db1 0x2b2006c41f001a 0x1b606c8bcd0236) (w 0x192c12581db0255 0x212c3fd80a50f26 0x44c518406f8562 0x1acc08f87df0716)) (q (w 0x1ba03bc6170c9a 0xed420b8077014e 0x1a9408287a3030e 0x2b7c043811b0222) (w 0x18c2cf836700d2 0x1b641d881b100da 0x1e3429e82250ee2 0x1e415880230f62))))) (q (q (q (q (w 0x192031c6f5001a 0x18c032c7db0872 0x2fd40a0821680c7 0x203c024824b06e6) (w 0x16fc42585a9014a 0x82024c2b10b82 0xa1c0ca40218762 0x714028827d0b3e)) (q (w 0xec401c802102b2 0x12602480ec8073 0x3cc02480a70209 0x840308a3b01ba) (w 0xe406380df179a 0x1dc437a86d90762 0x1e401187b1044a 0x19403181ab001a))) (q (q (w 0x1b421681c48043 0x1dc437a80110116 0x1e401187b1044a 0xec402b804b001a) (w 0x112a006c0210db2 0x164437a8adf0372 0xec40d8800d0fb6 0x8402586d900ae)) (q (w 0x8643d8574801b 0x11c200dc1490035 0x54c25f81971152 0x84a01cc1490202) (w 0x11c3d9404984b6 0x894210807c80a3 0x3406d879880c3 0xef428540638046)))) (q (q (q (w 0x1b3c1d881b1151e 0x2cc29e806f0d66 0x8c02885990262 0x1b3a032c063001a) (w 0x8c036c7b513e2 0x55c004406580ca 0x2a3c01e842d00f3 0x15c437686cf007b)) (q (w 0x20c24b8599000a 0x18c1e6802300ca 0x18e011806d001a 0x2b1a032c18b0a65) (w 0x5a036ca530a3a 0x4c401180c51622 0x4c45884017801a 0x1374004407d801a))) (q (q (w 0x6c4133850b0103 0x1b3421c8b2f0762 0x1f43cf80610f4e 0x340988017025e) (w 0x2c443b2401780c6 0x1940068131002e 0x20a200bc00d0262 0x8d2030c26b0562)) (q (w 0x1840378077083e 0x14f42d58419082e 0x9ac15880b3076a 0x18600b876100c6) (w 0x99c09e8b2f0101 0x1dd436384390762 0x4c4031806107a2 0x4c40328017001a)))))) (q (q (q (q (q (w 0x5e0068599001a 0x30c009894b0011 0xaa009c405128a 0x3400280171032) (w 0x4c52f81928057 0x3401582f90b32 0xae00b809d00c6 0x1634530892b03a1)) (q (w 0x5c00680050f96 0x2984005819280c3 0x27403082f90eea 0xac00b8063001a) (w 0xae2cc80128017 0xb0c0174061801a 0x129c15789ce805f 0xda445d4065894a))) (q (q (w 0x264354862506ca 0x1be19584210846 0x1f9409d82d10219 0x1ae448381a5023e) (w 0x227430e85e50ff6 0x1fdc1f786550c9a 0x1de29e82b10656 0x12fc03389010a09)) (q (w 0x21ba03ec1c10442 0xeec3ef80990a32 0x47c09f40818562 0x16cc05286b90276) (w 0x193444e861d0bca 0x28c2043c2b10caa 0x146426782470b6a 0x3a404387df0102)))) (q (q (q (w 0x2061588057019e 0x2d4006802f0dd5 0x2c01180af002e 0x1da017c061001a) (w 0x8fc158806f0102 0x1ddc0578459005e 0x14011879d0f3e 0x18c030800b001a)) (q (w 0xf2017c01700ae 0x1bc44e886d30b32 0x15c4006800503a2 0xbc059818d00c2) (w 0x21c3ef403d802e 0x1861da826b041e 0x19436a85990175 0x19417b806080cb))) (q (q (w 0x68c0d381f70196 0xbc1da80b3007a 0x5c031800d00ae 0x133c1988020805f) (w 0x88c3e540218846 0xbc006800b000a 0x1e9c45287c0807b 0x34005802f0446)) (q (w 0x116401580ae80c3 0x34030800b0046 0x56437980788047 0x1b741d8807d0fa6) (w 0x48437c84970b32 0xbc005800d000a 0x18c0d180c7079a 0x88c005400d802e))))) (q (q (q (q (w 0x13740f180f08017 0x2c006401784f2 0x1352005c023007a 0x5c0e6400d80fe) (w 0x15424583a5008a 0x10e401a40178b22 0x10d40e7857c8047 0xbe2c88163074a)) (q (w 0xd620c84170135 0xf648a8a370011 0xa022c00b0439 0x3fc37a40558016) (w 0x165c0a4806c80c3 0x1f64031c00b0172 0x2c8c11d86f480cb 0x2c03287d900aa))) (q (q (w 0x2c00c814680db 0x1b4115823e80df 0x2c0b0890480db 0x9940b58b7680ef) (w 0x6c411b407984d2 0x12e005804b0db2 0x1f600580610f61 0x1f6a030c00b00c1)) (q (w 0x1fe16682d5029a 0x2fc018891503b9 0xa9c04c40318016 0x72c21184210062) (w 0xf3437a80230fb6 0x1a8c3e6825d0ec2 0x34419581fb0db2 0x6bc03f807d00da)))) (q (q (q (w 0x20600581490172 0x18842b1801f0689 0x121c19281fb0d46 0xa9c07181810096) (w 0x1b64547803109d6 0x107c21184210dea 0x12cc3ed83070396 0x115c069802f0366)) (q (w 0x6bc03f80810f8e 0x1d8403683cd0292 0x3443e680b904ba 0x121a00fc00b00fa) (w 0xbe02e803b066e 0xbc241892f0321 0xf2017c4fb16aa 0xbc26d84d901c6))) (q (q (w 0x2fc12e86d90762 0xf8c22b848b00ee 0x7c03e82f90f8e 0x1dc200fc6f50016) (w 0x2294005801f0006 0x934292821a8007 0x233410c401f8016 0xbe005882f0ff6)) (q (w 0x171c418804d0551 0xc62af81250d52 0x49a01dc26b00a1 0x2c0a7403d8016) (w 0x1460058150809b 0x5f202ec00b02b5 0x2c05f406d8016 0x1f600580c080ef))))))) (q (q (q (q (q (q (w 0x66a03fc00b031d 0x2c0a540818016 0x22e005815c810f 0x79a04ec00b01c5) (w 0x2c08140a58016 0x2a600581fe814f 0x80a057c00b0401 0x2c10340b38016)) (q (w 0x2fe0058108816b 0x39a060c00b0269 0x2c11640c38016 0x32e0058230818f) (w 0x35a069c00b15d9 0x2c12440d58016 0x366005824e81af 0x2da01bc00b006d))) (q (q (w 0x2c0b340b78016 0x2f600580bc81b7 0x9ca06fc00b0351 0x2c00c40e38016) (w 0x2e600580b88033 0x71a073c00b02a9 0x2c09940ef8016 0x3ce005821081e3)) (q (w 0x3ea07fc00b0375 0x2c0ef40fb8016 0x40e00581d48203 0x6f2082c00b02f5) (w 0x1664037400b8016 0xfc051841280df 0x2740408105020e 0x25a45f2833901ba)))) (q (q (q (w 0x206245803708ae 0x187430681e905e5 0xd4c04f809b0d76 0x5c426884cf0c1e) (w 0x28e20c841705aa 0x22e41538139005d 0x18243fd85e10abe 0x75c11941058c0a)) (q (w 0x17843fd8b170c32 0x18c3d241098bbe 0x21b403240638006 0x1acc3fd81d680cb) (w 0x27c179809b042a 0x133c2f483530be2 0x27e29e82d509a2 0x12e404785c90d05))) (q (q (w 0xaac5bc82d90223 0x21c2d0411f8ff6 0x16e42e8830f00be 0x17b407285eb0fd6) (w 0xb544358261023e 0x8bc072405f82ee 0x12c02f826501da 0x1f3416a845902d2)) (q (w 0x75c23c80030f46 0x1ae430685c70ff6 0x27c4cb86bb0d66 0x14f43b08419082e) (w 0xb5400187a30f9a 0x17e43683e300ca 0x14f43fd89ef005d 0xc3c1848a46805f))))) (q (q (q (q (w 0x11d402583470692 0x1e8c3b0816902f2 0x187c00a404b8006 0x75c2ad85ed021a) (w 0x20c407482a8802b 0x33411780150d52 0x133c025826910e6 0x116416581ef132e)) (q (w 0x21ac31187cd0a7a 0xf8c3d1802f0c0a 0x524032886d0006 0xbc35982d50172) (w 0x52403287a300be 0x12e43680030172 0x185c4078035005d 0xb543b0804b0c2a))) (q (q (w 0x1943e680030f46 0x21b41f180b90292 0x9940888292806b 0x12e11782ab16f2) (w 0x12412d80250071 0x45c07d8a8d026e 0x10c40a480b90006 0x11cc01a87db0b22)) (q (w 0x114027403590da 0x7f40c480dd097a 0x1f1c22b80370852 0xd643680350172) (w 0x21b43ec80cb0de9 0x11605e803e8073 0x1264b480810672 0xc408482f11251)))) (q (q (q (w 0x21cc0748519045e 0x13e29e82d504d2 0x1aec4d980150595 0x1fe430687fb0c2a) (w 0x133c051804f0c0a 0x11640b8827109a2 0x14f416a83e30ec2 0xe400187a30f9a)) (q (w 0x2dea00ac86d006a 0xfc1838b5509d6 0x89c28c80c707ae 0x5a4134887301d2) (w 0x124547860d105e 0x2bc36c86bb0d66 0x106420b809b0866 0x155459183e30ec2))) (q (q (w 0x115c3e682d50ae2 0xc3d186f50916 0x1ea02fc86d0072 0x2dec06c89630052) (w 0x234c06384b3007e 0x9a443980e9044e 0x122c22b82d50006 0x4e4178819e8053)) (q (w 0x1fec01785e10abe 0x5a401486050c12 0x1b6402483b1151e 0x15c02f8433015e) (w 0x1bd400a87c70916 0xc2b8853d0f46 0xe42aa886d1646 0x2a42374015806a)))))) (q (q (q (q (q (w 0x22c25f8051063e 0xc08b80bf165e 0x1f6c37a84310b22 0x21b401a8b23002a) (w 0x18c17c8256802b 0xc11f80910066 0x75c0258b368053 0x1854351860d0216)) (q (w 0x1954326864f02ee 0xcac585847f03f6 0xed4068853d05aa 0x6a017c2250842) (w 0x66406e80250302 0x2c9c25e80df063e 0x115c01b81890206 0x1ec437a802f0f8e))) (q (q (w 0x52403787a30f9a 0x1d8400184590172 0x45200dc0150052 0x1b6420f83b108ba) (w 0x963d88407044a 0x13a019c2f90f31 0x134426780a3020a 0x1d8422c87ad04e2)) (q (w 0xc01981710a7a 0x2ec369403585f2 0x166401a87ab044a 0x6c0128005092e) (w 0x6e00a80290006 0x3ca014ca8d01a9 0x1f6c36c81b104ce 0x5c3e3403580de)))) (q (q (q (w 0x5e3d887db05f2 0xa40718b63003d 0x7e21c8003165e 0x166424b87b50dda) (w 0xbe400f86f08053 0x125c2cc80291142 0x6c01a8017000a 0x16c0564015802a)) (q (w 0x544368770802f 0x16940b980d28037 0x105c47740298baa 0xa201ac68906a6) (w 0x2a6a014c0b10156 0xde2d287c516b6 0xd4c01a889b0775 0x69c1878309006e))) (q (q (w 0xed429e802103ee 0x694038403780ae 0x24ec48b40398216 0x2ac05883b50052) (w 0xd601c80348053 0xeec1b280cf1771 0x1aa43f9862507da 0x2ac01480350d46)) (q (w 0x841958057006e 0x14f41da876d0ec2 0x1dc403780050ed6 0x6c42987670ee6) (w 0x54001876508b2 0x125c00f86e68007 0xc3ba85910ee2 0x23c56a4003802a))))) (q (q (q (q (w 0x8bc15582d90b9a 0x1ec200ac83d06a6 0x154001401b8246 0x47407a80108007) (w 0x46070807300b2 0xfa00fc2f10125 0x132014c0d70186 0xde03e803581ce)) (q (w 0x5fc0c180a70051 0x1fc07f815904fa 0x1bfc04d402981de 0x2ca01cc82f0e12) (w 0x15a443f4049854e 0x26cc0a185190772 0x20bc3fd877907a6 0xc3416a82cb0d66))) (q (q (w 0x2dc022404b8a7a 0xc54451876e808b 0x2a741a18014809b 0x18343fd86250cf6) (w 0x26c35d86b30d6a 0xc3422984170832 0x13e29e810f05aa 0x1b7a024c0490c81)) (q (w 0x2e3a02cc0ef02fe 0x1ef202dc0ef0306 0xc006405f8006 0x18e02a8768801b) (w 0x36001800d0f7d 0x36c00c82f90ed1 0x20ac00288e10f6e 0x1efc00683e300be)))) (q (q (q (w 0x1a3c4a6400d8006 0x1ef42cc8403010a 0x14e2032c0030f52 0x101417c80190262) (w 0xc00287b70b32 0x1bc017879a80df 0x143db87b90efe 0xc00680650f7a)) (q (w 0x156a006c00300c6 0x4401f402f8ca6 0x6843d14011802e 0x1543b840178866) (w 0x18e121823e807f 0x8fc03180470f61 0x2407c8106808f 0x136c26c809d01ba))) (q (q (w 0x2b7c00e80670a0e 0x6c41d8816f00d6 0x10cc00840638006 0x4637a86d9015e) (w 0xd1c4d3838305f5 0x1fb4312804d095a 0x26c35986b5105e 0x9743b084170832)) (q (w 0xc2026c30d00ae 0x188c00f804b1716 0x13402485610bbe 0x14f406680c901d2) (w 0xc3416a825d0ec2 0x1fec0eb8042803f 0x1acc30e860d0b8e 0x1d0404a40318d76)))))))) (q (q (q (q (q (q (w 0x177c1348ad500a6 0xc401c86050b82 0x1d8429e87a3003e 0x2c8c02b82d50f9a) (w 0x11c008806104ba 0x1bfc2074011801a 0x3c008401f905e 0x10cc0d0803e8023)) (q (w 0x12d43c340118022 0x24ac04181308063 0xc2cc80db014a 0xec40d8850c8073) (w 0x13c01784b30d9e 0x16643d6877b0262 0xe43b3800d0a7a 0x3401587990002))) (q (q (w 0x443d8801b008e 0x3bc06287708003 0x28f440f40118006 0x7ec351866b0132) (w 0x894391832b0842 0x1e343e68453021e 0x14f416a800101a2 0x18a00dc3cd001a)) (q (w 0xa9c36c881b0236 0x1e343e686a30132 0xbe03b83cd0fb2 0x7ec134866f132d) (w 0x1bd201cc7f9101e 0x108c2108039005e 0x6c3e3816f044a 0x1f6400dc2d501a2)))) (q (q (q (w 0x1dc400083e30022 0x11d44cb402f81de 0x1fe440781fb04d2 0xbcc2f982148087) (w 0x2a744dd881f0c1e 0x1854351863f0cd6 0x34229810f0086 0xed429e82d501a2)) (q (w 0x411284210846 0x141c00e806a8087 0x121c1d881b1035a 0x7e423f83250db2) (w 0x108c4cb84cd0226 0x1a8c01882250842 0x10c3e3816f0072 0x34416a87cd0f1a))) (q (q (w 0xbc3d180ef0ee2 0xf8c00887d90a7a 0x76001800d0002 0x540ba8bb713a5) (w 0x1aec359860d04d2 0x2a740188353003a 0x5bc01c86a30c7e 0x108c21080430f8e)) (q (w 0x1f3401787a3044a 0x14f416a80d10f1a 0xf8c00887d9001a 0x4607787710002) (w 0x2edc31c832d0689 0xa200ac9d301d6 0x1dc403f8037179a 0xf8c11f82fd018a))))) (q (q (q (q (w 0x155400d401d8006 0xfc0008011003a 0xd4c18680148037 0x1a8c310863f0062) (w 0x10c3e3816f0072 0xb5411284230842 0x1e343e6800d01a2 0x1e8c008801d0a7a)) (q (w 0x2f3200ac0010036 0x114036805d01ce 0xd45e6401b80b6 0x6c022809d00b2) (w 0x11200dc07f00b6 0x1440368bcd0112 0x6c0ac80f1007a 0x1bd400a877100fe))) (q (q (w 0x149c05a40118022 0x6e00180c4802b 0xc04e80150181 0xc840b28100802b) (w 0x1d451d802d00d2 0xec400a81c10392 0x9400180770db2 0x2c8c00d87d90dea)) (q (w 0x43b8801107c6 0x64299401180aa 0x5600885990262 0x6e00180c510a5) (w 0x21cc51e8be10595 0x1fb43fd86b703ae 0x19e433e861d0c1a 0x1e140b8810f0d02)))) (q (q (q (w 0x412b879f08a6 0x7616a800d0a7a 0x4ba012c02b0021 0x954013401b8036) (w 0x258443a8421012e 0x7408c8225028a 0x54002800d05f2 0x9400d853d0ec2)) (q (w 0x7600083e30022 0x69c12a80211775 0x230c1da80a116ba 0x743b2876d0ed6) (w 0x34012801b0a7a 0x44002800107c6 0x1540018761002a 0x166409880a48003))) (q (q (w 0x1f6c0df87b0801b 0x1bd2008c6f50002 0x1e8c00087db0046 0x443b880d10142) (w 0x1f1a008c05500be 0x43ed8011000e 0x460008896800f 0x56003801903c2)) (q (w 0xc00c81e10f81 0x3dc3da401b8002 0x400287cb1656 0x6e00d801903c2) (w 0x6400d81e10ee9 0x5600380150002 0x1e00a800d000d 0x164401180130de9)))))) (q (q (q (q (w 0x1d9400b8032801b 0x1c008800d04ae 0x461e6800d80aa 0x2b9a009c0010fb5) (w 0x1c344da87fd01fa 0x2cbc004805109ba 0x2c5918041022e 0x1c00985910862)) (q (w 0x2ecc02a86f50006 0x3c004c0110026 0x34003816d0017 0x14046400f8006) (w 0x1c001800f0012 0x4407b800c8023 0xb3c03c4013801e 0x7c30285df0e82))) (q (q (w 0xcb42d1859d0cae 0x2b3c05580b1064e 0xec186805710ea 0x9743b0800b076a) (w 0x4c06881450022 0x34003800f0012 0x1da411187c08017 0xe00080030016)) (q (w 0xc18680e9034d 0x2840068007001e 0xe006800f0006 0xc3e582230ed5) (w 0x400480050016 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1158 85),Z2252,Z3570⟩,⟨(R Z400 u80 80),Z1422,(R Z2641 u123 123),Z3792⟩,⟨Z714,(R u101 (R u65 Z1698 65) 101),(R u120 Z2905 120),Z3984⟩,⟨Z969,Z1958,(R Z3260 u123 123),Z4088⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1224 120),Z2394,Z3652⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),Z2700,Z3868⟩,⟨(R (R u79 Z774 79) u80 80),(R Z1761 u100 100),(R u121 Z2941 121),Z4008⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,Z3323,Z4119⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R u79 Z2427 79),Z3708⟩,⟨Z505,Z1545,(R u120 Z2793 120),(R Z3899 u8 8)⟩,⟨Z898,(R u36 Z1822 36),(R u57 Z3112 57),Z4029⟩,⟨(R u85 Z1060 85),(R u121 Z2096 121),Z3433,Z4147⟩⟩,⟨⟨Z284,Z1355,(R Z2566 u58 58),Z3756⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R u120 Z2842 120),(R Z3942 u14 14)⟩,⟨Z929,(R u101 Z1898 101),(R Z3183 u58 58),Z4051⟩,⟨(R u85 Z1105 85),(R (R Z2169 u110 110) u122 122),Z3512,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),Z2276,Z3577⟩,⟨(R Z404 u80 80),(R (R Z1441 u76 76) u96 96),(R Z2646 u123 123),Z3817⟩,⟨(R (R Z721 u80 80) u110 110),(R u36 Z1723 36),(R u120 Z2909 120),Z3991⟩,⟨Z979,(R u37 Z1969 37),(R u120 Z3292 120),Z4093⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1239 57),(R u112 Z2409 112),Z3658⟩,⟨(R u12 Z462 12),(R u32 Z1501 32),(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1771 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4014⟩,⟨Z1017,(R u120 Z2047 120),Z3331,Z4125⟩⟩,⟨⟨Z139,(R (R Z1312 u28 28) u58 58),(R u112 (R (R Z2484 u80 80) u110 110) 112),Z3715⟩,⟨(R u12 Z515 12),(R Z1550 u96 96),Z2797,(R Z3904 u8 8)⟩,⟨Z904,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3137 121),Z4034⟩,⟨(R u85 Z1066 85),(R u121 Z2109 121),Z3441,Z4152⟩⟩,⟨⟨Z288,(R (R Z1366 u28 28) u59 59),(R Z2588 u122 122),Z3774⟩,⟨(R u16 (R u12 Z566 12) 16),(R u79 Z1599 79),Z2858,(R Z3948 u14 14)⟩,⟨Z936,(R u37 Z1906 37),(R Z3206 u122 122),Z4057⟩,⟨(R u85 Z1109 85),(R (R Z2191 u44 44) u59 59),Z3519,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1187 32),(R u101 Z2320 101),Z3593⟩,⟨(R u1 Z420 1),Z1447,(R u120 Z2678 120),Z3830⟩,⟨(R u79 Z765 79),(R u36 Z1728 36),(R u57 Z2924 57),Z3997⟩,⟨Z983,(R u101 Z1986 101),(R u120 (R u112 Z3298 112) 120),Z4099⟩⟩,⟨⟨Z88,(R u57 Z1251 57),(R u112 Z2414 112),Z3665⟩,⟨(R u12 Z474 12),(R u32 Z1513 32),(R u101 (R u85 Z2746 85) 101),Z3881⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R (R Z3099 u122 122) u123 123),Z4018⟩,⟨Z1037,(R u120 (R u112 Z2057 112) 120),Z3338,(R Z4130 u60 60)⟩⟩,⟨⟨(R u36 Z151 36),Z1328,Z2488,Z3721⟩,⟨(R u12 Z522 12),(R u32 Z1557 32),Z2824,(R Z3910 u8 8)⟩,⟨Z920,(R u37 Z1879 37),(R u121 Z3150 121),Z4040⟩,⟨Z1076,Z2135,Z3491,Z4158⟩⟩,⟨⟨(R Z298 u69 69),Z1373,(R Z2593 u122 122),Z3780⟩,⟨(R u79 Z645 79),(R u32 (R u16 Z1620 16) 32),(R u120 Z2894 120),(R Z3954 u14 14)⟩,⟨Z945,(R u37 Z1911 37),Z3211,(R Z4062 u60 60)⟩,⟨Z1129,Z2205,Z3546,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1215 120),Z2346,Z3617⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),(R u120 Z2686 120),Z3841⟩,⟨(R u79 Z770 79),Z1756,(R u57 Z2928 57),Z4003⟩,⟨Z989,(R u101 Z1998 101),(R u120 (R u112 Z3307 112) 120),Z4114⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),(R u112 (R u79 Z2418 79) 112),Z3689⟩,⟨Z492,Z1533,(R Z2776 u56 56),Z3885⟩,⟨Z883,Z1811,(R Z3104 u122 122),Z4024⟩,⟨Z1041,(R u57 Z2074 57),Z3378,Z4142⟩⟩,⟨⟨Z173,(R Z1339 u122 122),Z2541,Z3746⟩,⟨(R u79 Z550 79),Z1566,(R u120 Z2838 120),(R (R Z3915 u8 8) u60 60)⟩,⟨Z925,(R u101 Z1891 101),Z3178,Z4045⟩,⟨(R u21 Z1081 21),(R (R Z2143 u44 44) u58 58),Z3505,(R Z4165 u60 60)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1390 u123 123),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨Z654,(R u37 (R u1 Z1672 1) 37),(R u120 Z2901 120),(R Z3960 u14 14)⟩,⟨Z956,(R u101 Z1937 101),(R (R Z3234 u59 59) u64 64),Z4082⟩,⟨(R u21 Z1142 21),(R Z2220 u123 123),Z3564,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),(R u112 Z2255 112),Z3572⟩,⟨(R Z401 u80 80),Z1424,(R Z2642 u123 123),Z3810⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1703 65) 101),(R u120 Z2906 120),Z3985⟩,⟨Z970,(R u37 Z1959 37),(R Z3262 u123 123),Z4089⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1227 120),Z2399,Z3653⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1762 u100 100),(R u121 Z2942 121),(R Z4011 u60 60)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R Z2035 u8 8) u48 48) u56 56),Z3325,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z1296,(R u112 Z2466 112),Z3710⟩,⟨(R Z507 u76 76),Z1546,(R u120 Z2794 120),(R Z3900 u8 8)⟩,⟨Z899,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z3117 57),(R Z4031 u60 60)⟩,⟨(R u85 Z1062 85),(R u121 Z2100 121),Z3436,Z4148⟩⟩,⟨⟨Z285,(R (R Z1363 u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3757⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),Z2849,(R Z3943 u14 14)⟩,⟨Z930,(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64),Z4052⟩,⟨(R u85 Z1106 85),Z2170,Z3514,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),(R u37 Z2278 37),Z3578⟩,⟨(R Z405 u80 80),(R (R Z1443 u76 76) u96 96),(R u120 Z2674 120),Z3820⟩,⟨(R (R Z723 u80 80) u110 110),(R u36 Z1724 36),(R u120 Z2910 120),Z3992⟩,⟨Z980,(R u37 Z1970 37),(R u112 Z3293 112),Z4094⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1242 57),(R u112 Z2411 112),Z3660⟩,⟨(R u12 Z463 12),(R u32 Z1504 32),(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1773 36),Z3096,Z4015⟩,⟨Z1020,(R u120 (R u112 Z2051 112) 120),Z3333,Z4126⟩⟩,⟨⟨Z141,(R (R Z1314 u28 28) u58 58),(R u112 (R (R Z2485 u80 80) u110 110) 112),Z3716⟩,⟨(R u12 Z516 12),(R Z1552 u96 96),Z2804,(R Z3905 u8 8)⟩,⟨Z905,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z3138 121),Z4036⟩,⟨(R u85 Z1068 85),Z2112,Z3443,Z4153⟩⟩,⟨⟨Z289,(R Z1367 u59 59),(R Z2589 u122 122),Z3775⟩,⟨(R u16 (R u12 Z576 12) 16),(R Z1601 u96 96),(R u120 Z2887 120),(R Z3950 u14 14)⟩,⟨Z941,(R u37 Z1907 37),(R (R Z3207 u110 110) u122 122),Z4058⟩,⟨(R u85 Z1110 85),(R (R Z2193 u44 44) u59 59),Z3521,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1193 32),(R u101 Z2322 101),Z3613⟩,⟨(R u65 Z434 65),Z1470,(R u120 Z2680 120),Z3833⟩,⟨(R u79 Z767 79),Z1729,(R u57 Z2925 57),Z3998⟩,⟨Z984,(R u101 Z1995 101),(R u120 Z3301 120),Z4100⟩⟩,⟨⟨(R u1 Z92 1),Z1256,(R u112 (R u79 Z2415 79) 112),Z3666⟩,⟨(R u12 Z475 12),(R u32 Z1515 32),Z2753,Z3882⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,(R (R Z3100 u122 122) u123 123),Z4020⟩,⟨Z1038,Z2064,Z3339,Z4131⟩⟩,⟨⟨(R u12 Z155 12),(R Z1336 u122 122),(R u57 Z2490 57),Z3722⟩,⟨Z528,(R u32 Z1558 32),(R Z2829 u56 56),(R Z3911 u8 8)⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),Z3155,Z4042⟩,⟨(R u21 Z1077 21),(R (R Z2138 u44 44) u58 58),Z3495,Z4159⟩⟩,⟨⟨(R u79 Z331 79),Z1375,Z2594,Z3782⟩,⟨(R u79 Z647 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2897 120),(R Z3955 u14 14)⟩,⟨Z946,(R u37 Z1913 37),Z3227,Z4063⟩,⟨(R u21 Z1131 21),Z2214,Z3550,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1218 120),(R (R Z2351 u14 14) u48 48),Z3618⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),Z2688,Z3854⟩,⟨(R (R u79 Z771 79) u80 80),Z1757,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4004⟩,⟨Z990,(R u101 Z1999 101),Z3319,Z4116⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),(R u79 Z2421 79),Z3690⟩,⟨Z495,Z1536,(R u120 Z2790 120),Z3886⟩,⟨Z894,(R Z1813 u100 100),Z3105,Z4026⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3380,Z4143⟩⟩,⟨⟨Z179,(R Z1340 u122 122),(R (R Z2562 u52 52) u58 58),Z3749⟩,⟨(R u79 Z551 79),Z1571,(R u120 Z2839 120),(R Z3916 u8 8)⟩,⟨Z926,(R u101 Z1894 101),(R (R Z3179 u58 58) u64 64),(R Z4047 u60 60)⟩,⟨(R u21 Z1083 21),(R (R Z2164 u110 110) u122 122),Z3506,(R Z4166 u60 60)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1391 u123 123),(R (R Z2618 u52 52) u59 59),Z3787⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1677 1) 37),(R u120 Z2902 120),Z3981⟩,⟨Z957,(R u101 Z1938 101),(R (R Z3236 u59 59) u64 64),Z4083⟩,⟨(R u21 Z1144 21),(R Z2221 u123 123),Z3566,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R u112 Z2261 112),Z3574⟩,⟨Z402,Z1429,(R Z2644 u123 123),Z3813⟩,⟨(R (R Z719 u80 80) u110 110),(R u101 (R u65 Z1704 65) 101),(R u120 Z2907 120),Z3986⟩,⟨Z971,(R u37 Z1960 37),(R Z3263 u123 123),Z4090⟩⟩,⟨⟨(R u65 Z65 65),(R Z1229 u96 96),(R (R Z2404 u15 15) u48 48),Z3654⟩,⟨Z455,Z1496,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨(R u79 Z776 79),Z1765,(R u121 Z2943 121),(R Z4012 u60 60)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u120 (R u112 Z2045 112) 120),Z3327,Z4122⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1310 u28 28) u58 58),(R u112 (R Z2482 u110 110) 112),Z3712⟩,⟨(R Z509 u76 76),(R Z1548 u96 96),(R u120 Z2795 120),(R Z3901 u8 8)⟩,⟨Z901,(R (R u36 Z1840 36) u44 44),(R u57 Z3118 57),Z4032⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),Z3437,Z4149⟩⟩,⟨⟨Z286,(R (R Z1364 u28 28) u59 59),Z2580,Z3763⟩,⟨Z558,Z1597,Z2850,(R Z3944 u14 14)⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),Z3193,Z4054⟩,⟨(R u85 Z1107 85),Z2181,Z3515,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1180,(R u37 Z2287 37),Z3579⟩,⟨Z406,(R (R Z1445 u76 76) u96 96),Z2675,Z3823⟩,⟨(R u79 Z761 79),(R u36 Z1726 36),(R u120 Z2911 120),Z3995⟩,⟨Z981,(R u37 Z1972 37),(R u120 Z3295 120),(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),(R u112 (R u79 Z2412 79) 112),Z3661⟩,⟨Z469,Z1507,(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1774 36),Z3097,Z4016⟩,⟨Z1023,(R u112 Z2052 112),Z3336,Z4127⟩⟩,⟨⟨(R u12 Z149 12),Z1325,(R u112 (R Z2486 u80 80) 112),Z3718⟩,⟨(R u12 Z520 12),Z1553,Z2806,(R Z3907 u8 8)⟩,⟨Z906,(R u37 Z1873 37),(R u121 Z3143 121),Z4037⟩,⟨(R u85 Z1069 85),Z2117,Z3449,(R Z4156 u60 60)⟩⟩,⟨⟨Z291,Z1370,(R Z2591 u122 122),Z3776⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 (R u16 Z1609 16) 32),(R u120 Z2888 120),(R Z3951 u14 14)⟩,⟨Z943,(R u37 Z1908 37),(R (R Z3209 u110 110) u122 122),Z4059⟩,⟨(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3524,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1205 u8 8) u56 56),(R Z2325 u110 110),Z3614⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2682,Z3835⟩,⟨(R u79 Z768 79),Z1732,(R u57 Z2926 57),Z4001⟩,⟨Z985,(R u101 Z1996 101),(R u112 Z3302 112),Z4101⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),(R u112 Z2416 112),Z3668⟩,⟨Z479,Z1518,Z2770,Z3883⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R (R Z3101 u122 122) u123 123),Z4021⟩,⟨Z1039,(R u57 Z2067 57),Z3341,Z4132⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1337 u122 122),Z2511,Z3724⟩,⟨Z532,(R u32 Z1560 32),(R Z2830 u56 56),(R Z3912 u8 8)⟩,⟨Z923,(R u101 Z1889 101),Z3158,Z4043⟩,⟨(R u21 Z1079 21),(R (R Z2140 u44 44) u58 58),Z3496,Z4160⟩⟩,⟨⟨(R u79 Z334 79),Z1384,Z2613,Z3783⟩,⟨(R u79 Z648 79),Z1659,(R u120 Z2898 120),(R (R Z3958 u14 14) u60 60)⟩,⟨Z953,(R u101 Z1932 101),(R (R Z3232 u59 59) u64 64),Z4064⟩,⟨(R u21 Z1133 21),(R Z2217 u123 123),Z3560,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z61,Z1220,(R (R Z2353 u14 14) u48 48),Z3619⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),(R u120 Z2691 120),Z3861⟩,⟨(R (R u79 Z772 79) u80 80),Z1758,(R u121 Z2939 121),Z4006⟩,⟨Z992,(R u101 Z2000 101),Z3321,Z4117⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),(R u79 Z2424 79),Z3696⟩,⟨Z502,Z1543,(R u120 Z2791 120),(R (R Z3896 u8 8) u14 14)⟩,⟨Z896,(R Z1814 u100 100),(R u57 Z3106 57),Z4027⟩,⟨(R u21 Z1057 21),(R u57 Z2080 57),Z3427,(R Z4145 u60 60)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1341,(R (R Z2563 u52 52) u58 58),Z3752⟩,⟨Z554,(R u79 Z1591 79),(R u120 Z2840 120),(R Z3917 u8 8)⟩,⟨Z927,(R u101 Z1895 101),(R (R Z3180 u58 58) u64 64),Z4048⟩,⟨(R u85 Z1103 85),(R (R Z2166 u110 110) u122 122),Z3508,Z4167⟩⟩,⟨⟨Z392,(R Z1392 u123 123),Z2630,Z3789⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),(R u120 Z2903 120),Z3982⟩,⟨Z959,(R u101 Z1941 101),(R Z3258 u123 123),Z4084⟩,⟨(R u85 Z1156 85),(R Z2222 u123 123),Z3568,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1167 85),(R (R Z2273 u76 76) u100 100),Z3575⟩,⟨(R Z403 u80 80),Z1435,(R Z2645 u123 123),Z3816⟩,⟨(R (R Z720 u80 80) u110 110),Z1712,(R u120 Z2908 120),Z3990⟩,⟨Z972,(R u37 Z1961 37),Z3291,Z4092⟩⟩,⟨⟨(R u65 Z67 65),Z1235,(R (R Z2406 u15 15) u48 48),Z3656⟩,⟨Z459,Z1500,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨Z830,(R u36 Z1770 36),(R u121 Z2944 121),Z4013⟩,⟨(R (R Z1015 u28 28) u52 52),(R u112 Z2046 112),Z3328,Z4123⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1311 u28 28) u58 58),(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3713⟩,⟨Z512,(R Z1549 u96 96),Z2796,(R Z3902 u8 8)⟩,⟨Z903,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3132 121),Z4033⟩,⟨(R u85 Z1065 85),(R u121 Z2106 121),Z3439,(R Z4151 u60 60)⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u59 59),Z2586,Z3769⟩,⟨(R Z562 u76 76),(R u79 Z1598 79),Z2851,(R Z3945 u14 14)⟩,⟨Z934,Z1905,(R (R Z3205 u110 110) u122 122),Z4055⟩,⟨(R u85 Z1108 85),Z2188,Z3517,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R u101 Z2313 101),Z3591⟩,⟨(R u1 Z417 1),(R (R Z1446 u76 76) u96 96),Z2677,Z3825⟩,⟨(R u79 Z764 79),(R u36 Z1727 36),(R u57 Z2923 57),Z3996⟩,⟨Z982,(R u101 Z1985 101),(R u112 Z3296 112),(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),(R u112 Z2413 112),Z3663⟩,⟨(R u12 Z473 12),(R u32 Z1511 32),(R u101 (R u85 Z2745 85) 101),Z3880⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1775 36),Z3098,Z4017⟩,⟨Z1029,(R u120 Z2053 120),Z3337,Z4128⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1326,(R u112 (R (R Z2487 u80 80) u110 110) 112),Z3719⟩,⟨(R u12 Z521 12),(R u32 Z1554 32),Z2823,(R Z3908 u8 8)⟩,⟨Z908,(R u37 Z1875 37),(R u121 Z3144 121),Z4039⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2124,Z3488,(R Z4157 u60 60)⟩⟩,⟨⟨Z293,Z1372,(R Z2592 u122 122),Z3778⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 (R u16 Z1614 16) 32),(R u120 Z2893 120),(R Z3953 u14 14)⟩,⟨Z944,(R u37 Z1910 37),(R (R Z3210 u110 110) u122 122),Z4060⟩,⟨(R u85 Z1112 85),(R (R Z2195 u44 44) u59 59),Z3525,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1214,Z2335,Z3615⟩,⟨(R u65 Z440 65),(R u85 Z1478 85),(R u120 Z2684 120),Z3840⟩,⟨(R u79 Z769 79),Z1755,(R u57 Z2927 57),Z4002⟩,⟨Z988,(R u101 Z1997 101),(R u120 (R u112 Z3304 112) 120),Z4102⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),(R u112 (R u79 Z2417 79) 112),Z3670⟩,⟨Z491,Z1532,Z2771,Z3884⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,(R (R Z3102 u122 122) u123 123),Z4023⟩,⟨Z1040,(R u57 Z2070 57),Z3373,Z4141⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1338 u122 122),(R u121 Z2516 121),Z3742⟩,⟨(R Z538 u15 15),(R u32 Z1562 32),(R u120 Z2837 120),(R Z3913 u8 8)⟩,⟨Z924,(R u101 Z1890 101),Z3166,Z4044⟩,⟨(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),Z3501,Z4161⟩⟩,⟨⟨(R u79 Z335 79),(R Z1389 u123 123),(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨Z651,(R u37 (R u1 Z1666 1) 37),(R u120 Z2899 120),(R Z3959 u14 14)⟩,⟨Z954,(R u101 Z1934 101),(R (R Z3233 u59 59) u64 64),Z4081⟩,⟨(R u21 Z1140 21),(R Z2219 u123 123),Z3563,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1221 120),Z2382,Z3620⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R Z2697 u100 100),Z3866⟩,⟨(R (R u79 Z773 79) u80 80),(R Z1760 u100 100),(R u121 Z2940 121),Z4007⟩,⟨(R Z1010 u28 28),Z2009,Z3322,Z4118⟩⟩,⟨⟨(R u65 Z126 65),Z1282,(R u79 Z2426 79),Z3707⟩,⟨Z504,Z1544,(R u120 Z2792 120),(R Z3898 u8 8)⟩,⟨Z897,(R Z1815 u100 100),(R u57 Z3111 57),Z4028⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),Z3432,Z4146⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),Z1352,(R (R Z2565 u52 52) u58 58),Z3755⟩,⟨(R u79 Z555 79),Z1592,(R u120 Z2841 120),(R Z3941 u14 14)⟩,⟨Z928,(R u101 Z1896 101),(R (R Z3181 u58 58) u64 64),Z4049⟩,⟨(R u85 Z1104 85),(R (R Z2168 u110 110) u122 122),Z3509,(R u85 Z1104 85)⟩⟩,⟨⟨Z395,(R Z1393 u123 123),Z2639,Z3791⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R u120 Z2904 120),Z3983⟩,⟨Z967,(R Z1957 u110 110),(R Z3259 u123 123),Z4087⟩,⟨(R u85 Z1157 85),(R u112 Z2250 112),Z3569,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
