import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s2710728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913031292) (lf 57349) (lf 57349)) (lf 3288719399) (lf 134154513055892) (lf 16980549861)) (node (lf 1171471) (lf 16711606453) (lf 15101321435) (lf 3293443)) (node (lf 1270064576834273307) (lf 1728707) (lf 8781695141208057757862) (lf 3211631)) (node (lf 125905692598437) (lf 15906513101) (lf 62129856897071) (lf 16107044899))) (node (node (node (lf 872488965) (lf 131956428636256) (lf 872488965) (lf 872488965)) (lf 3288719377) (lf 135804250415255) (lf 8523849851)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 141302345490641) (lf 3227943)) (node (lf 88521223397525) (lf 5839052807) (lf 136904835916005) (lf 123154966773776)) (node (lf 127004935774343) (lf 14966989007) (lf 62129856946257) (lf 1376363))) (node (node (node (lf 1105927) (lf 15436071014) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 8255152219) (lf 68726725247036)) (node (lf 1946329107) (lf 68723570745373) (lf 59930162520101) (lf 3277119)) (node (lf 14966546583) (lf 5436383241) (lf 1007723) (lf 117658213859356)) (node (lf 483373) (lf 53331750395921) (lf 9445818464107210014896) (lf 136351522422836))) (node (node (lf 73735) (lf 32988906012692) (lf 12839366271999406604316) (lf 69827176415294)) (node (lf 1252047976952643590) (lf 12819325111) (lf 9003074083391570215076) (lf 3293521)) (node (lf 303139) (lf 1679555) (lf 110016824868412175078228012) (lf 548899)) (node (lf 3288702989) (lf 6107619411) (lf 2007219) (lf 14362894422)))) (node (node (node (node (lf 9518817198302440767492) (lf 125358687682646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 52232641470487) (lf 16443547829)) (node (lf 11745239183) (lf 16644489396) (lf 14967070935) (lf 3227925)) (node (lf 14698127515) (lf 5167947781) (lf 1908841) (lf 3252619)) (node (lf 125906229436549) (lf 1062963875027648652) (lf 69826438291503) (lf 16912449571))) (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 7583703057) (lf 9076798002144061571222) (lf 8523833403)) (node (lf 1543675923) (lf 4094124061) (lf 141302345441441) (lf 3162411)) (node (lf 103914654638229) (lf 98531217821735768159698950) (lf 136904835915945) (lf 15771762704)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 508967238281003088) (lf 16912810108))) (node (node (node (lf 2617434119) (lf 16644923512) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 16846151899) (lf 141304224653501)) (node (lf 3556941829) (lf 139100906021021) (lf 486445941139456036) (lf 3227973)) (node (lf 855771900466610318) (lf 57179302821896) (lf 2056427) (lf 10469859356)) (node (lf 1417379) (lf 101553901350691461298487312) (lf 9445818463007429755056) (lf 1597622))) (node (node (lf 92918464454791) (lf 12685058213) (lf 1826911) (lf 141304224686305)) (node (lf 12282159239) (lf 4161241136) (lf 495453140528414790) (lf 3244381)) (node (lf 1351843) (lf 1925327) (lf 139104396091597) (lf 14362001443)) (node (lf 7315365933) (lf 1794259) (lf 2023603) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 131955757547606) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 51682885648406) (lf 16577781975)) (node (lf 13892968591) (lf 4228358203) (lf 53332690051153) (lf 3293467)) (node (lf 14698373275) (lf 13758931077) (lf 66528037642343) (lf 9663963152)) (node (lf 1368103) (lf 7449747535) (lf 132507192058063) (lf 12080971828))) (node (node (node (lf 13221568645) (lf 136354743648356) (lf 13221568645) (lf 13221568645)) (lf 132503030849681) (lf 15101272279) (lf 1135045110511911098)) (node (lf 5570224147) (lf 4094074925) (lf 1153045214564843680) (lf 3309867)) (node (lf 846763051944411276) (lf 127008023044231) (lf 136905372803241) (lf 9664708624)) (node (lf 15637749927) (lf 8781650092566125265038) (lf 141303419363565) (lf 13087703092))) (node (node (node (lf 13355786375) (lf 1925246) (lf 13355786375) (lf 13355786375)) (lf 12550824083) (lf 68725987057755) (lf 1139548161054703804)) (node (lf 12147925139) (lf 139100905906333) (lf 125909316706469) (lf 3342663)) (node (lf 999903581619536014) (lf 745549) (lf 62129722662957) (lf 138548935098396)) (node (lf 1532079) (lf 132506252353741) (lf 811091) (lf 15436529766))) (node (node (lf 86321394720901) (lf 9002857884217955877012) (lf 69825498701911) (lf 141304157569248)) (node (lf 1543675913) (lf 491568) (lf 128108608643271) (lf 3211615)) (node (lf 1351717) (lf 5436448837) (lf 139104127590573) (lf 15301640227)) (node (lf 12684992677) (lf 14698569875) (lf 1859795) (lf 1925187)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 135804653084887) (lf 16712130777)) (node (lf 360314359609655304) (lf 12685107355) (lf 6510313552) (lf 3227941)) (node (lf 51131384569877) (lf 1630279) (lf 7584161893) (lf 12214992912)) (node (lf 96218610196615) (lf 7449862223) (lf 1080995317913796814) (lf 14362673238))) (node (node (node (lf 11074183301) (lf 15772467302) (lf 11074183301) (lf 11074183301)) (lf 132503030800529) (lf 136354476007638) (lf 68726792364093)) (node (lf 12013707411) (lf 8389107757) (lf 15504023779) (lf 3326257)) (node (lf 14966595739) (lf 5436399685) (lf 1925227) (lf 98966515908636)) (node (lf 15637815465) (lf 62128917192783) (lf 132507057856721) (lf 126455917625396))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 33538661834773) (lf 53332555702301) (lf 69827243532351)) (node (lf 810733704834072708) (lf 1564735) (lf 9003074085041039229124) (lf 3260747)) (node (lf 15100813457) (lf 745539) (lf 68726792429645) (lf 12080021539)) (node (lf 1053944579064430754) (lf 1080987069898670284) (lf 2023669) (lf 16644489336))) (node (node (lf 112710479126669) (lf 12819292327) (lf 12913153249393756520526) (lf 3195139)) (node (lf 180232) (lf 680003) (lf 127008828350631) (lf 3195245)) (node (lf 10773132750418740527108) (lf 7315497029) (lf 9298240007368015970476) (lf 876579)) (node (lf 15906349229) (lf 134154915823812) (lf 16980582645) (lf 16107724912))))) (node (node (node (node (node (lf 155653) (lf 1032259) (lf 155653) (lf 155653)) (lf 4228259887) (lf 134154915709076) (lf 2072821)) (node (lf 1216014781417381894) (lf 16711606441) (lf 123710025162959) (lf 3326211)) (node (lf 1270064576834265106) (lf 1859779) (lf 9076843046387410583718) (lf 3244399)) (node (lf 125906229469349) (lf 15906480325) (lf 69826572574799) (lf 16107462768))) (node (node (node (lf 1409359877) (lf 136354475212896) (lf 1409359877) (lf 1409359877)) (lf 7583703087) (lf 122609976533143) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 123710025113761) (lf 3260711)) (node (lf 103914654638235) (lf 6912794631) (lf 128108608659625) (lf 125353990062096)) (node (lf 100617059360903) (lf 16040730831) (lf 62129856946225) (lf 1925288))) (node (node (node (lf 1543577607) (lf 16107044971) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 6376087635) (lf 141304224768237)) (node (lf 3556941843) (lf 95509714816837451367415836) (lf 55531981545509) (lf 3326271)) (node (lf 12819062927) (lf 7047094281) (lf 1941739) (lf 123155772080156)) (node (lf 876603) (lf 7584096337) (lf 8892402629997261095088) (lf 138550545711156))) (node (node (lf 1140924421) (lf 29140413874196) (lf 12839492374438441861148) (lf 69826371108926)) (node (lf 12282159251) (lf 12819292335) (lf 9003074085041038983332) (lf 3227987)) (node (lf 319523) (lf 1794253) (lf 139104396091621) (lf 1597475)) (node (lf 7315267629) (lf 5839151123) (lf 2056439) (lf 15033172035)))) (node (node (node (node (lf 1106053) (lf 126458199326806) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 47834326425623) (lf 2007221)) (node (lf 13892722831) (lf 16644489384) (lf 14967038159) (lf 3277077)) (node (lf 120407060603027) (lf 6778560517) (lf 62129454243941) (lf 3187075)) (node (lf 6641602578041397330052) (lf 1695823) (lf 110620845065368920025317422) (lf 16912769148))) (node (node (node (lf 4630683653) (lf 15301697636) (lf 4630683653) (lf 4630683653)) (lf 11216124826914795126800) (lf 9076770979996205891734) (lf 16980599003)) (node (lf 3422724115) (lf 8389107771) (lf 1153045214564909264) (lf 3195179)) (node (lf 720662262378037388) (lf 127008023109831) (lf 136905372803301) (lf 131951059927056)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 508967238281003056) (lf 1376382))) (node (node (node (lf 4764917767) (lf 16912449643) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 14967070875) (lf 1153060609606975724)) (node (lf 10182836931262867980292) (lf 103915996946589) (lf 468429893160960036) (lf 3293509)) (node (lf 999887088542466190) (lf 57179973926920) (lf 1941613) (lf 15771861020)) (node (lf 1532077) (lf 132506252353743) (lf 1007715) (lf 14362787926))) (node (node (lf 92918464454789) (lf 12685058197) (lf 53332690034775) (lf 141303956250849)) (node (lf 14429642887) (lf 507964) (lf 495453140528414758) (lf 3277149)) (node (lf 1368227) (lf 1794243) (lf 139104396091565) (lf 14362632278)) (node (lf 11879686309) (lf 1728659) (lf 2056419) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 47834259308566) (lf 16577781943)) (node (lf 1187857) (lf 8254890043) (lf 53332622934096) (lf 3326235)) (node (lf 981886983818403986) (lf 125907840311429) (lf 7584161895) (lf 10939924496)) (node (lf 1324083581831888902) (lf 6375989319) (lf 132507192058031) (lf 1491112))) (node (node (node (lf 10000375941) (lf 138553766936676) (lf 10000375941) (lf 10000375941)) (lf 97318390276241) (lf 16711885015) (lf 2072701)) (node (lf 3025491222364862709779) (lf 4094074909) (lf 1153045214162190496) (lf 3326251)) (node (lf 846764701413179532) (lf 1035945575865442498) (lf 1080992019110461608) (lf 10469269532)) (node (lf 11879653541) (lf 1712209) (lf 132507192107217) (lf 117659824472116))) (node (node (node (lf 13355835527) (lf 136355548954736) (lf 13355835527) (lf 13355835527)) (lf 6863008549520194945170) (lf 53332555816989) (lf 1153060609204256956)) (node (lf 10537312389) (lf 851282596235411612) (lf 130307766132933) (lf 3162443)) (node (lf 999903581216882830) (lf 876621) (lf 68727060930637) (lf 10470015004)) (node (lf 1925295) (lf 123709085556881) (lf 811059) (lf 1491051))) (node (node (lf 95117487743109) (lf 12819292339) (lf 69825498701903) (lf 141303889133792)) (node (lf 1476558856) (lf 1597507) (lf 131407277777095) (lf 3277151)) (node (lf 29140078338053) (lf 6241787981) (lf 130307497500845) (lf 15302156388)) (node (lf 11611185293) (lf 14564352197) (lf 1859763) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 122610110881943) (lf 17249018073)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 123710025179345) (lf 3309861)) (node (lf 270231922305826828) (lf 5839118407) (lf 8121032805) (lf 9664225296)) (node (lf 127005338443943) (lf 7449731087) (lf 1080995317913600174) (lf 15033761888))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 1080961229026295952) (lf 1794139) (lf 68727664902236)) (node (lf 12013756563) (lf 8389107741) (lf 8634112179769926238370) (lf 3309875)) (node (lf 14966595735) (lf 4765294601) (lf 893035) (lf 12215091228)) (node (lf 15637749897) (lf 6510223437) (lf 132507057856689) (lf 12080472116))) (node (node (node (lf 7305658333200028598407) (lf 16644030584) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 29140480991253) (lf 68725987057693) (lf 69826438225983)) (node (lf 1237015) (lf 8523341883) (lf 9003074085041039229092) (lf 3293515)) (node (lf 123705863938193) (lf 876635) (lf 68726792429613) (lf 12080930868)) (node (lf 1417261) (lf 1008921229322190992) (lf 2056437) (lf 16912924796))) (node (node (lf 95118293049477) (lf 12282290327) (lf 12913288357932669026382) (lf 3227907)) (node (lf 163848) (lf 811075) (lf 131407143297191) (lf 3244397)) (node (lf 10773348923200854310916) (lf 7315628109) (lf 1957999) (lf 1925155)) (node (lf 15906218125) (lf 118761350267028) (lf 16712114405) (lf 16643981379))))) (node (node (node (node (node (lf 548871) (lf 1597566) (lf 548871) (lf 548871)) (lf 7449485359) (lf 1761367) (lf 16980549813)) (node (lf 9731956871) (lf 16711590057) (lf 15101321431) (lf 3350935)) (node (lf 10537361555) (lf 1613893) (lf 9076870068535266164902) (lf 3285391)) (node (lf 125905424130181) (lf 13758931085) (lf 69826572574767) (lf 16643981347))) (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 3288702993) (lf 9076798002144061571270) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 1548349) (lf 141302345490593) (lf 3309863)) (node (lf 103914386186389) (lf 56630687948871) (lf 136905372803303) (lf 126453501706256)) (node (lf 127005875364007) (lf 14027448463) (lf 62129722695729) (lf 16107503728))) (node (node (node (lf 2617319431) (lf 16108052592) (lf 2617319431) (lf 2617319431)) (lf 11289668610479358230546) (lf 8255168603) (lf 141304224768189)) (node (lf 1946329093) (lf 103916399665309) (lf 59930162274341) (lf 3350935)) (node (lf 14966841499) (lf 57179973926980) (lf 1958123) (lf 125354795368476)) (node (lf 10994736881380318609442) (lf 6510223377) (lf 9445818464107209818288) (lf 12080627764))) (node (node (lf 73733) (lf 32988905898004) (lf 12839492372788972978204) (lf 141304224751857)) (node (lf 14429642899) (lf 105015844192430) (lf 1892455) (lf 3178845)) (node (lf 417827) (lf 1695939) (lf 132507057823949) (lf 1335363)) (node (lf 4094009381) (lf 12470404365078690807826) (lf 2023651) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 14362173526) (lf 1204357) (lf 1204357)) (lf 4058562945784431820814) (lf 52232641372183) (lf 16712130791)) (node (lf 11745222791) (lf 16644473000) (lf 1008928926708973774) (lf 3277079)) (node (lf 12550627475) (lf 11953940561512599404548) (lf 66527500755045) (lf 3219847)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 110621361578709332567638062) (lf 1032227))) (node (node (node (lf 4630814725) (lf 15772450916) (lf 4630814725) (lf 4630814725)) (lf 97318524493969) (lf 9076798002144061472918) (lf 16980598971)) (node (lf 1812127763) (lf 68723570860085) (lf 1013431976446263456) (lf 3244331)) (node (lf 846764701413228692) (lf 118211393151111) (lf 132506789388457) (lf 136349106503696)) (node (lf 11342766245) (lf 16040845519) (lf 508967238012370992) (lf 12215287860))) (node (node (node (lf 4765048839) (lf 16913358972) (lf 4765048839) (lf 4765048839)) (lf 12550856883) (lf 16846119067) (lf 1153060609606975676)) (node (lf 99516339626131) (lf 139100905971885) (lf 486444291670442020) (lf 3342661)) (node (lf 999903581619568790) (lf 57179973910536) (lf 68727060930661) (lf 131951865233436)) (node (lf 1925293) (lf 123709085573265) (lf 1007699) (lf 15033876576))) (node (node (lf 92368171745412) (lf 12148056213) (lf 69825498701915) (lf 141304157634800)) (node (lf 14429905047) (lf 4161241136) (lf 468430992672604198) (lf 3293533)) (node (lf 1466531) (lf 1053962173398220994) (lf 132507057627309) (lf 15033172003)) (node (lf 12685025453) (lf 14698602707) (lf 2056403) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 11745419407) (lf 51682885550102) (lf 16577650871)) (node (lf 44533509398537) (lf 8254906427) (lf 6510329948) (lf 3178789)) (node (lf 1286173) (lf 15369543813) (lf 8121032807) (lf 11275468816)) (node (lf 1324114368157466630) (lf 7449731143) (lf 132507191861423) (lf 1376323))) (node (node (node (lf 11074117765) (lf 15301853284) (lf 11074117765) (lf 11074117765)) (lf 132503030833321) (lf 136904298930391) (lf 68727732019293)) (node (lf 10134659219) (lf 8389107765) (lf 1859683) (lf 3178801)) (node (lf 10805797007) (lf 963883583311200390) (lf 1117020816129425576) (lf 10940022812)) (node (lf 11342749833) (lf 6510223439) (lf 132507192107185) (lf 123157382692916))) (node (node (node (lf 11208417415) (lf 138554572243056) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 68725718605853) (lf 69827243663455)) (node (lf 12147990677) (lf 1135011022429913260) (lf 128108474179749) (lf 3195211)) (node (lf 10805813393) (lf 647235) (lf 68727060930605) (lf 1376291)) (node (lf 1532067) (lf 132505178579089) (lf 679987) (lf 1925302))) (node (node (lf 112709673787525) (lf 12282388647) (lf 69825364451415) (lf 3162371)) (node (lf 180244) (lf 565315) (lf 131407277777063) (lf 3318163)) (node (lf 55528894341157) (lf 7315529805) (lf 139104127393965) (lf 15435874339)) (node (lf 15906218149) (lf 14564352149) (lf 1728691) (lf 1925315)))) (node (node (node (node (lf 873787397950718084) (lf 15033262176) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715618958) (lf 135804250415303) (lf 9445854497302812360920)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 141302345490649) (lf 3326245)) (node (lf 414347110381682700) (lf 6912860231) (lf 8121098345) (lf 13087408144)) (node (lf 100616656707719) (lf 4058707078566841466894) (lf 1076488969238724782) (lf 15302197348))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (lf 1080961228892078224) (lf 6376104027) (lf 68727664902204)) (node (lf 7748434236364146507923) (lf 68723570810925) (lf 1876069) (lf 3277117)) (node (lf 14966595727) (lf 7047094343) (lf 909419) (lf 10469531676)) (node (lf 8560081976655523119240) (lf 7583965261) (lf 132507057660081) (lf 15772057652))) (node (node (node (lf 1122313) (lf 16912466044) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 68725718491165) (lf 69827176546398)) (node (lf 5838659603) (lf 8523341871) (lf 8707908163813707907236) (lf 3342667)) (node (lf 123156108116112) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 1490979)) (node (lf 3288703013) (lf 1080978823360118928) (lf 2007267) (lf 1491070))) (node (node (lf 112711552966797) (lf 9076653868811560468630) (lf 12913288357382577635406) (lf 3252619)) (node (lf 1269787) (lf 1614019) (lf 9076870068535266394310) (lf 3309933)) (node (lf 99517413531813) (lf 3984911095072614285324) (lf 69826572574823) (lf 1335403)) (node (lf 8707709976289488437388) (lf 134154915823764) (lf 2040053) (lf 16644595832))))) (node (node (node (node (node (lf 548883) (lf 123159664394326) (lf 548883) (lf 548883)) (lf 4228243495) (lf 52232641470535) (lf 2007269)) (node (lf 96216999387271) (lf 12215287976) (lf 15101321423) (lf 3211535)) (node (lf 12550643867) (lf 6778626117) (lf 9076870067985174806694) (lf 3342703)) (node (lf 125906229502117) (lf 15906480269) (lf 69826438291535) (lf 16644333688))) (node (node (node (lf 4630585349) (lf 15033417824) (lf 4630585349) (lf 4630585349)) (lf 7583703085) (lf 8191327264458147414166) (lf 8523833435)) (node (lf 1204243) (lf 4094124085) (lf 141302345441489) (lf 3326247)) (node (lf 103914386186381) (lf 56630687883271) (lf 132506789404841) (lf 9664552976)) (node (lf 127005875298439) (lf 14966972615) (lf 62129722499121) (lf 16644374648))) (node (node (node (lf 4764803079) (lf 16643981419) (lf 4764803079) (lf 4764803079)) (lf 12282405043) (lf 4501428942933745877018) (lf 139105067180221)) (node (lf 3557007381) (lf 139100906021045) (lf 486445941139456068) (lf 3178821)) (node (lf 14966841487) (lf 43985163288584) (lf 1925347) (lf 126454307012636)) (node (lf 1433773) (lf 7583965201) (lf 9445818464106941382832) (lf 1491011))) (node (node (lf 139273) (lf 103915996995749) (lf 12839492374438441746460) (lf 141304224751841)) (node (lf 118209782145171) (lf 4228358193) (lf 61029808136231) (lf 3195229)) (node (lf 811043) (lf 1794255) (lf 132507057823917) (lf 1597603)) (node (lf 7315234853) (lf 1761491) (lf 2023635) (lf 15301640259)))) (node (node (node (node (lf 1335429) (lf 15772336214) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 51682885648454) (lf 16712130775)) (node (lf 13892706439) (lf 1531963) (lf 1843297) (lf 3244315)) (node (lf 14698111123) (lf 15369609413) (lf 7047274597) (lf 85771570872336)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 110621361574202983892762670) (lf 1335422))) (node (node (node (lf 9463472261) (lf 131956697071716) (lf 9463472261) (lf 9463472261)) (lf 132503030849705) (lf 9076798001593970114710) (lf 16846119099)) (node (lf 3422740499) (lf 68723570860061) (lf 1153045214564909216) (lf 3260715)) (node (lf 846764701413228684) (lf 127007486173319) (lf 136904835899561) (lf 138548129792016)) (node (lf 11879653543) (lf 16040714383) (lf 508966138500743216) (lf 12080144436))) (node (node (node (lf 11208302727) (lf 1032299) (lf 11208302727) (lf 11208302727)) (lf 12282388627) (lf 1126021967331868826) (lf 1153060609606910140)) (node (lf 10537312403) (lf 139100905971869) (lf 486445941139210276) (lf 3293511)) (node (lf 999903581619568782) (lf 630851) (lf 62129722662989) (lf 136349911810076)) (node (lf 1433763) (lf 132505178595473) (lf 1007667) (lf 15302312036))) (node (node (lf 1155085) (lf 103915996881045) (lf 53332690001999) (lf 141304157634784)) (node (lf 118209782145159) (lf 507952) (lf 495453140528185382) (lf 3342685)) (node (lf 1859747) (lf 1679437) (lf 139104127590605) (lf 15033720928)) (node (lf 15906250925) (lf 14430134419) (lf 2056371) (lf 876611)))) (node (node (node (node (lf 1597575) (lf 14362329174) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 122610110881991) (lf 2039929)) (node (lf 360314359609671688) (lf 12819341499) (lf 6510329936) (lf 3195173)) (node (lf 33537050976269) (lf 1026932878448541828) (lf 66528037642341) (lf 98965710602256)) (node (lf 100617059377319) (lf 5302181903) (lf 131407143362735) (lf 1597608))) (node (node (node (lf 13221601413) (lf 15435915366) (lf 13221601413) (lf 13221601413)) (lf 132503030833297) (lf 16711950553) (lf 68727732019261)) (node (lf 10403094675) (lf 4094009373) (lf 6913040483) (lf 3211569)) (node (lf 12819112091) (lf 1035941177349128326) (lf 1117024664621449384) (lf 11275567132)) (node (lf 15637749925) (lf 7583965263) (lf 141303419363537) (lf 125356405981236))) (node (node (node (lf 13355901063) (lf 16107159664) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 68725987057741) (lf 69827243663423)) (node (lf 12147925125) (lf 1135011022429847708) (lf 130307497435301) (lf 3244363)) (node (lf 15100813469) (lf 745551) (lf 62129722466349) (lf 1376419)) (node (lf 1925307) (lf 132506252353681) (lf 67076786634802) (lf 16107618416))) (node (node (lf 95118293082253) (lf 12282388631) (lf 69825364418639) (lf 3187075)) (node (lf 1476558856) (lf 581699) (lf 128108608413863) (lf 3178861)) (node (lf 55528894275589) (lf 6241755205) (lf 8855504637150434525356) (lf 15436374118)) (node (lf 12684992653) (lf 14564237461) (lf 9224480056518695862450) (lf 16107044931)))) (node (node (node (node (lf 1089541) (lf 15772418144) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 119311441649815) (lf 2056315)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 123710025179297) (lf 3211559)) (node (lf 414364153013288980) (lf 6912925767) (lf 132506789404901) (lf 117657408552976)) (node (lf 127005875314855) (lf 14027448519) (lf 1974385) (lf 15436415078))) (node (node (node (lf 7231862348606289805445) (lf 138553901154406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 6241869907) (lf 68727664771132)) (node (lf 1220629) (lf 68723570810909) (lf 59930162520133) (lf 3211583)) (node (lf 10403111055) (lf 5436399625) (lf 876643) (lf 13087506460)) (node (lf 385069) (lf 62128917192781) (lf 9445818464107210014928) (lf 131953475846196))) (node (node (lf 1140924423) (lf 32988906012708) (lf 12839492374438441861196) (lf 69827176546366)) (node (lf 5838659591) (lf 1432213954964701230) (lf 9003056068993060733092) (lf 3178833)) (node (lf 1335331) (lf 1695949) (lf 110016824881924623630434348) (lf 1491107)) (node (lf 4094042157) (lf 1728595) (lf 2007251) (lf 14362001475))) (node (node (lf 918828891648401540) (lf 12282405033) (lf 123710025195735) (lf 3260675)) (node (lf 1270046982634954770) (lf 1630403) (lf 9076870068535266394278) (lf 3342701)) (node (lf 95119098552453) (lf 14027432133) (lf 62129856897103) (lf 1925283)) (node (lf 1433647) (lf 1098997070428668052) (lf 16712114357) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x103a42fc31f081d 0x1942430c32508de 0x18843304863854a 0x219e2e6866090cb) (w 0x193a03fc38500fd 0x138a327c6530bb6 0x5ea26ec4dd0bba 0x2433a86770d2a)) (q (w 0x17a42f984fe89c7 0x21a62be865e8ca7 0xff42b1803b062d 0x180c315864b07f2) (w 0x19c07c486b87d2 0x121c240836c90db 0x21c62ea841090df 0xff401d80cf0039))) (q (q (w 0x177c1fd487387f2 0x17b41fe43fb8806 0xcda201c6030c96 0x21d621384290c22) (w 0x109e21385e70859 0xacc216c0c704c1 0x44a43cc5d510ef 0x1a8a43dc24f049a)) (q (w 0x158c3db46a38e0a 0x192a43ec7bf0f86 0x12dc274487f8bc6 0x220e38686d49103) (w 0x1872442c5f90c39 0x174420748878bfa 0x222e2b184d89113 0x10a2446c6210cb9)))) (q (q (q (w 0x173432e488f890a 0x197a449c40f1123 0x20b40ec48958c42 0x225e0b4817d0306) (w 0x173c120865d05bd 0x226e2b1864e9133 0xd7435886f50db5 0xe6c449489d838a)) (q (w 0xa943264397872e 0x71434286b28737 0x227e1f383fc8d67 0x132a450c19d00b5) (w 0x181432648a38ba6 0x18b40ec48a5859e 0x22a62be8662914f 0x72455c60307f9))) (q (q (w 0x2f23fec7870ffa 0x33c12788ad820a 0x67c3098504915f 0x9c42fa84009163) (w 0x22d631386609167 0x71245bc62b089d 0xea42ce46b18d62 0x22ee2f0864a9173)) (q (w 0x22f62b582350b91 0x18fa45fc8670821 0x1902460c45b057e 0x116c31f48c38a9a) (w 0x231e10f82f0918b 0x18fa464c19f0f31 0x233615a88cb8c42 0xe9c225c44b0919))))) (q (q (q (q (w 0x17da246c1510292 0xafc12f48cf8c5e 0x234e1e1849691a3 0x220c38048d588e2) (w 0x23662c588d786ba 0xf9c43948db85ba 0x1640b582ff066a 0x1ab4384867a91bb)) (q (w 0x7d42bc48df8012 0x762470c4d909be 0x162a471c2c7059a 0x1884432865d05ba) (w 0x239e150863091cb 0x113a474c471081d 0xb440ec48eb8212 0x1a1434148ed8592))) (q (q (w 0x1a1612580bc8d07 0x18bc477c24d0bed 0x23ce30f866091e3 0x17da47ac6210c75) (w 0xbfc19a48f78c56 0x23ee2fd861c91f3 0x23f63e7854d0fad 0x126247fc2b504c1)) (q (w 0x15b41b649018786 0xbfc2e385c1073e 0x171c0f785be9207 0x17f4219861c920b) (w 0x242615a82ea920f 0xbc2485c3a70669 0x23243e5490d856a 0xe7c2e387d69193)))) (q (q (q (w 0x18f2487c2ff066a 0x239c2fb49118aaa 0xe9c0a9840f07be 0xbfc19a836706d2) (w 0xcd41d586330632 0x1e4c13c827b04ea 0x13e402c82ff08e2 0x9e63d5860d1192)) (q (w 0x243c473c8d50fb9 0x232413c819f035e 0x9e627b84fb00b2 0x9e2464c1550299) (w 0x17f427b860d120e 0x233646687dc84f3 0x19ee33e867b0011 0x2f233ec5fb09b1))) (q (q (w 0x41c0a64913889a 0x245e1f688ce922b 0x3d248cc6b30e0d 0xde431d491b81b6) (w 0x247e0cd81d8923b 0x712490c2d90cbd 0xf1424c48df91be 0x24962e782609247)) (q (w 0x712493c3c30689 0x172c26346ad8d5a 0x1b5e36b835c9253 0x24ae16582c503b1) (w 0x7640d4862d11dd 0x171c482820f035e 0x17407d490582d6 0x2ee05d8252925b)))))) (q (q (q (q (q (w 0x1c52497c1070545 0x15c426d493180ce 0x24d62e786609267 0x19d633b86750011) (w 0x1eaa33bc0db0829 0xd0424b4937833e 0x24ee084836c9273 0xb4a49ec90711f1)) (q (w 0xb6c48c493f83f2 0x1974330820b0b16 0x250603280fa9233 0x1d324a1c8d50f55) (w 0xf7c4744945818e 0xe7c3d587a5120a 0xc6417f833506d2 0x13dc27c8059080a))) (q (q (w 0x250c30684fb0bf2 0x239c202890e86d3 0x1641b4819f035e 0x1f2a1b4c4f709f6) (w 0x18741b488e78866 0x17e427b860d033e 0x243e2198798920b 0x183430e8369120a)) (q (w 0x1f2a1b4c5f909ee 0x2fc1fe490588e2 0x7401d83f8928f 0xf9c21483fd016a) (w 0x5ac30682ff0866 0x11a448285f900b2 0xcac1f38874920b 0x16417f827b0f32)))) (q (q (q (w 0x24140cf890f033e 0xd1a43ac46908e2 0x5540994905860a 0x252646987a4921f) (w 0x67c1b488750cca 0x253646987d69297 0xda44a5866510ea 0xda449b87dd06d3)) (q (w 0x21d6219889e86d3 0xa1449bc2810f25 0x253e18a84de9297 0xb5a091c12302a5) (w 0x3ea4a8c1f90536 0x231439d49538192 0xf9c3ed82b510e6 0x17f402c816b05fe))) (q (q (w 0x18843ed48738866 0x23e2439c36910e6 0x41409648c580b2 0x18c405d85f692ab) (w 0xeac1d38153020e 0x230439d88c506ce 0x21941ef80db05b2 0x1f2c23888e9082a)) (q (w 0x21cc3ed86210faa 0x13e40b5860d0632 0x2ee2fe894b06d2 0xbaa27cc2291219) (w 0x8a4178487385b2 0x255e03b80a09183 0x9844acc5cf0c7d 0x23fe06388fe92b7))))) (q (q (q (q (w 0xad44acc45b12b2 0x231421988dc92bb 0x2ee05d87dc91bb 0x1cda46ec5fd11b9) (w 0x8dc050495f88b6 0x258e18a83fa92c3 0x2ec0cf83690f51 0x257e4af849492cb)) (q (w 0x9ec214846911ba 0x1834195843307ce 0x259e4b280bb033e 0x10024b4c48f0ce1) (w 0x11c43d5496b817e 0x1eaa4b7c79912db 0x259415a863f0c42 0xfac12785f692e3))) (q (q (w 0x1c3438088e492e7 0x1eac4b7835d0daa 0x25a42cf87950f42 0x25944b8845708a2) (w 0xcac1c5836909ca 0x22b606788ac91cb 0x1e42457c3eb115d 0x1eb2472c94b11ca)) (q (w 0x252c472819f0176 0x239614187a88177 0x2ec13c89658fb6 0xa0c3c840bb86d2) (w 0xaec46587c484f3 0x237439c87c308b6 0xda417f833512ce 0x2ee02c80bb1296)))) (q (q (q (w 0x4b219ac6650b8d 0xf9c21443698212 0xa8414f85f691bb 0xbfc211890a853f) (w 0x155415e863c8543 0xd7444186f08847 0xb5223ec47d1107 0x36c209490b8532)) (q (w 0x259e15a863c9297 0x5440a683ab1275 0x136a49dc2ff10de 0x12b24b4c4df0706) (w 0xaec1784971873e 0x25de2e984c892eb 0x25e62e383810b81 0x25ee20985d109d1))) (q (q (w 0x28a4bec3c70695 0x15f432e497f8112 0x148425c85029303 0x120c21249838c1a) (w 0xfb423f8424930b 0x262607387fc930f 0x22724c5c3a90b35 0x13b24c6c5870b12)) (q (w 0x12e427f498f8ba2 0x264e2e584e89323 0x21be3d887bd10dd 0x141a4cac54d0c79) (w 0x22410e49978632 0x266e18f84149333 0x132a46ec43111b9 0x41c096499d860a))))))) (q (q (q (q (q (q (w 0x268618f8412933f 0xd324d1c0510a05 0xf1c1a649a5860a 0x26a63088506934f) (w 0x224d5c3810965 0x184428146838d06 0x13ba4d6c4b90a3e 0x2240a849af863e)) (q (w 0xf1c2be85ac9363 0x26d625b84ea9367 0x16ba4dbc57d0b55 0xf5c05249b9878e) (w 0x26f625b84ec9377 0x12e427e49bf863e 0x1f6c15d873a9383 0x192c2f584e09387))) (q (q (w 0xd40f9818c938b 0x1fe01b807e938f 0x94a4e3c169138d 0x1524318425382da) (w 0x16762a2859c8c63 0xcca2ccc5450b31 0xbfc19b433385fe 0x12ee18184ba866f)) (q (w 0x6a218bc2fd062d 0x5ac0d541a982d6 0x166e2a2859a8357 0x15e22bbc5430aed) (w 0x5a40c645798a86 0x62e0b4818a831b 0x22e20c7c169031d 0x183c48348b98a8a)))) (q (q (q (w 0x25463238950920f 0x15824c5c5451315 0x14ec2af45618a76 0x157629d855c8abf) (w 0x64a0cac1630329 0x594122419382c6 0xf9617c83e4848b 0xca2186c2f50619)) (q (w 0x5840bc432985ee 0x163629e858c82f3 0x162a2c7c53d0b1d 0x5840bd458b8a7a) (w 0x24ce300893282f7 0x26fa4a7c607129d 0x18044e249bf8a1e 0x7360e68902938b))) (q (q (w 0x21aa481c1571275 0x180c431486b86d6 0xe5e23b839690c7 0x26ca49dc53d1319) (w 0x584271498d8a26 0x1a06340800889c7 0x2233cc6790011 0x1aa40e240098cfe)) (q (w 0x1aa635581c48cff 0x9120e2c6af0389 0x1b4c1ae42458d76 0x1abe36a835c8d57) (w 0xd7235dc6d906b9 0x1b741ae46d38db6 0xf9637183e486bb 0x1aaa33fc70b0cfd))))) (q (q (q (q (w 0x1c3434b46ab8e16 0x1b5638686e68d2f 0x19e236cc70d0df1 0x1c3435446798e1a) (w 0x1abe38686ae8d53 0x1a62344c7090d11 0x1c2435046998e12 0x1b2638486c88d43)) (q (w 0x221f2c70907c9 0x1c140e240098e0a 0x1aee38286ba838b 0x1b2a348c6f50d21) (w 0x1bd436746cb8dea 0x1b6e37a86e08d9f 0x1a0236ec6f50dd9 0x1bd436946818dea))) (q (q (w 0x1b0e36286c28da7 0x1a4a34ec6c50d39 0x1b1435346938d8a 0x1ae636286b88d4f) (w 0x72362c7f50039 0xc0400e436586ca 0xbf617e801c8603 0x72370c7630039)) (q (w 0xbcc00e46e38fe6 0xbfe17f801c85e7 0x72181c3030039 0xdac00e436186c2) (w 0x1b9e3cb801c86d7 0x72376c7e90039 0x201400e46f59002 0x1c163fc801c8df3)))) (q (q (q (w 0x72384c7e10039 0x1fb400e470b8f92 0x1d8e3f2801c8e1b 0x723cbc7b10039) (w 0x1cfc00e471d8e3a 0x6e00d836c803b 0xdb239fc76706d9 0x5c1b640118022)) (q (w 0xdb63bf873e802f 0x12ea362c77f0d89 0x57c37044bb82de 0x1b8e3be86e28dc3) (w 0xc0a179c76505e5 0x1d5c373430382de 0x1bb63b986ec8dcf 0x1be237ac78b0de9))) (q (q (w 0x1e0c38246f98f1e 0x1c263b587088e0b 0x1c32385c75f0e15 0x1dbc3b1470d8eee) (w 0x1d8e3ad87968e7f 0x72389c7130e39 0xd8c435401d8e6a 0x1d9e2e982628e3b)) (q (w 0x237a3bfc54b09c1 0x1ff23cbc2430482 0x212400880170036 0x1f2630985028f63) (w 0x8d416947e1833e 0x193c32585c90c5a 0x1f9629686010ac6 0x1fa62bb81f90c99)))))) (q (q (q (q (q (w 0xff41fd83830bda 0x26e23f6c4030c06 0x22723f9c2290a9a 0x132c29d81e306f2) (w 0xc7c3dc47f58992 0xf8c190867a8ff3 0xbba400c411082a 0x146c41a48058452)) (q (w 0x237e28d87ce90d7 0x26ce28685171075 0x26e615a82bb0e71 0x12aa3f4c7e90c95) (w 0xe0c3f449c98796 0x146c3db49cb87f2 0x273e28d8832939b 0x13fa4e8c305098d))) (q (q (w 0xc1420049d3833e 0x141c2bd865e93ab 0x2924ebc5eb0c3e 0x271c09949d983f6) (w 0x13242e5863a93b7 0x277e1e1834c93bb 0x193c32681ef114d 0x229e2cd850683df)) (q (w 0xd7245ac46d1169 0xd721dcc3b9077e 0x195c2eb49e18a9e 0x27962a785a893c7) (w 0x3ea4f3c5ed0855 0x196c24b49e9818a 0x12241f688ea93d7 0x39405e49ed8c56)))) (q (q (q (w 0x41412589ef87de 0x2434649f1819a 0x12fc2eb40e181c2 0x1a362368494897f) (w 0x1af24f9c62d0c99 0x1a2a161c2c3038a 0x114c346468b8012 0x1af606a83fc8d1b)) (q (w 0x12243d849f58c0a 0x30434049f78916 0x27ee2be84e893f3 0x5c37c49fd896e) (w 0x26a4ffc8510022 0x16a2500c08500ee 0x1dc2501c53b0a7a 0x28160b081670992))) (q (q (w 0x131a503c3990b51 0xbec3f387ff0a9a 0x18f44254a0985ea 0x2652505c53b0a82) (w 0xdc18b4a0d8c42 0x3540998401070a 0x150431d4a0f8c16 0x284e312863e9423)) (q (w 0x3ac3fe4a15855e 0x3bc4c44a1781ca 0x80c102865e9313 0x80c10286629433) (w 0x287605f80fa9437 0x287e13882470515 0x288635586f70abd 0x288e29d81e306ea))))) (q (q (q (q (w 0xd2a510c53b1441 0x19fc35a4a258632 0x1b7e35586de944f 0x2662514c1e30abd) (w 0x14fc264499985c6 0x284629d8a109457 0x284a516c1df0c81 0x24a431d4a2f8556)) (q (w 0x32a518c55906e2 0x12c276468b8d16 0x81410089b49467 0x28de25b84c8946b) (w 0x28e61c9839909d1 0x131a519c0491465 0xed436b4a3b896e 0x1bac0608464947b))) (q (q (w 0x28fe36b86bb0cf6 0x290613885ef0c99 0x14ec51486b30dfd 0x150429e865c9487) (w 0xb6c3148660948b 0x29261bd84c6948f 0x1192520c6051481 0x12dc5194a4b8dd2)) (q (w 0x293e1f38400949b 0x1972528c2a505d5 0x294e23984970722 0xbaa515c53b1455) (w 0x13042eb4a5585b6 0x24a431e44c18c6a 0x295e1da834a9253 0xbf252cc0a90d15)))) (q (q (q (w 0xf141a64a5b807a 0x297e0d2827c94bb 0x4400d80170dd9 0x28b60f18a2c94c3) (w 0x9f2531c305149d 0x3542004a65834e 0x276c50f4a6787ce 0x29a616c866093b7)) (q (w 0x9f252dc16914b5 0x1c0c2c54a6b81da 0x14ec29f84c694db 0x29c6314865e94df) (w 0x29ce04583cf0141 0x1572490c57b1241 0x295253ac6d30dfa 0xb741774a558556))) (q (q (w 0x164c0d284fe94ef 0x4400b870894f3 0xb7a53dc80f0036 0x26242144a7d8d82) (w 0x291c44e4a7f8c2a 0x2a0e31686509503 0xd72542c30b0691 0x18ac3d84a87860e)) (q (w 0x2a2e2bd865c9513 0x140c27e821703b1 0x19342b585eb0c5a 0x55404e4a8d8c9e) (w 0x2a462c98504951f 0x296a549c3050691 0x4418b4a95802e 0x11cc23686d2952f)))))))) (q (q (q (q (q (q (q (w 0x11cc23686d69533 0x214400d89fe9537 0x2a761cf83d893ff 0x12521e0c3c10931) (w 0xf1424b4a9f88b6 0x2a8e18c842e9543 0x35c00e4aa581b6 0x34417f401d81aa)) (q (w 0x2aa6311863a954f 0x6a200ec0d10039 0x6a628184fd042e 0x12ea555c469092d) (w 0x188443444bb8a8e 0x2abe1f78300955b 0x282558c0790265 0x26a559c2310112))) (q (q (w 0x17d41384ab5810a 0xe8c2cd49c7938e 0x29760338a5c956f 0x2ae61a28393092d) (w 0x2aee3ce827f0f9d 0x3e255cc3b51571 0x123c3374abd80c2 0x2b0606a8270957f)) (q (w 0x131a561ca3505dd 0xc5a562c3070ab2 0xbd41a24ac78706 0x5c40de4ac985ee) (w 0xd1403083289597 0x2b361c983448653 0xd1251cca39092d 0xca41a64acf863a)))) (q (q (q (w 0x289e513822a8653 0x13a2568c05d0379 0x28e4569c391071a 0x2b56380858c9473) (w 0xbe051802f0141 0x5e256bc22505e1 0x15c1504ad983ce 0x2b6e2fe83fe8543)) (q (w 0x192a56ec6690c95 0x15344944adf8ac6 0x2b8e1cf88f895c3 0x2b82027c04f1345) (w 0xad446149a3856a 0x2b962a584c695c3 0x10ac21483a7066d 0x2ba630783ef15cf))) (q (q (w 0x2bae2bf831d09d1 0x632576c5150f3d 0x2920c6c03d09aa 0xfa42004aef80ee) (w 0x263e4c7885e95e3 0x2bce2b3818709b5 0x13fa57ac51d0f49 0x136a57bc4fd0176)) (q (w 0x12e433e4af98972 0x3a43734afb8a42 0xf9c2154afd81c6 0x35c06886e695ff) (w 0x2c0e0d389829603 0x183429084b915ed 0x2c1e2c1865c960b 0x200406e80df0d05))))) (q (q (q (q (w 0xe72584c6d706ba 0x160c18d8397872e 0x2c2e18283f8873b 0x269a586c431113d) (w 0x19c4be49a780ce 0x2c460778afe961f 0x2c4e25b850b0991 0x4ee09d81410255)) (q (w 0x506228846b0929 0xbc258ac4571201 0x1c6a516c2b9145a 0xecc1eb834700ce) (w 0x282258bc2f505ee 0x17da504c7e70a2e 0x2c6e2fd8b198972 0x175a58ec0c701e9))) (q (q (w 0xec1fe4b1f8c42 0x2c8e2fe8b2187f2 0x542592c10905a5 0x14744934b278436) (w 0x131a594c2f505ee 0x152c2b187e70a36 0x12b2595c2fb05ea 0xf5c2584b2d82b2)) (q (w 0xf541c44b2f8cd2 0xbe417b88e89663 0x25c624189709667 0x2cd617c82f70825) (w 0x2cde00d801105e5 0x62a59cc6110855 0x135c2004b3b83ea 0x2cfe3018650967b)))) (q (q (q (w 0x187c15286370ffe 0xc545274b418a96 0x2d1630b82889687 0x2c8243bc8770e79) (w 0x19c07d4b4787ce 0x10a41d3842a9693 0x183c21984289697 0x2d3e306861c969b)) (q (w 0x2d462fc843707f9 0x26025a9c2b504bd 0x149430e4b558c42 0x14845a74b578c1a) (w 0x109402b842896b3 0x2d7628984e896b7 0x183c1f3843316b5 0x17411c81bc96bf))) (q (q (w 0x2d8e1d6859a96c3 0x18725b2c0eb085d 0x2d9e30784350cd6 0x10aa5b4c56309b5) (w 0x55c2574b6b80aa 0x2dbe13484da96db 0x12aa5b8c4690955 0x134c30e4b73890e)) (q (w 0x2dd620183fb0bce 0x2dde2b18569062d 0x1c6c3fb82390b8d 0xecc1e283c30af6) (w 0xbd417b834509d2 0xcb42174b7985f6 0x2b7e3008ade96f7 0xbaa4d5c9ab0c9d)))))) (q (q (q (q (q (w 0x14743fb4b7d8576 0x2dfe1d98b171592 0x1e525c0c1570e79 0xfac1fe4b838a5a) (w 0x1fc400b8b36970b 0x2e1e0fd8578966f 0xd225c4c4b909bd 0x2c7a5c5c2f505ee)) (q (w 0x192a58fc2fb05f2 0xdfc1c083f90bda 0xae44884b8d8c06 0x2e3e0ab84ac9223) (w 0x2e4611483c70b59 0x2d725c9c1f90af1 0x2d762be82fb05ee 0x2e5617c82f7081d))) (q (q (w 0x2925cbcb330fc5 0x289a5ccc3d500f2 0x1702513c7ef0ec2 0xcdc2124b9b8b2a) (w 0xbd428684c6973b 0xfb42144b9f85f6 0x2e8e15982ea9743 0x226a445c6011115)) (q (w 0x185413e4ba58cd2 0x175c3ef823f174f 0xb6432d8657081e 0x1f1c17d82f905ee) (w 0x2eae104858c9753 0x27ea5d6c60307f1 0x62a4fdc2fb05ee 0x123c21c4baf83e6)))) (q (q (q (w 0x1fac28a84ec9763 0xbec17b8191033e 0x19544014bb38f8e 0x2ede28a84e8976b) (w 0x21da5dcc2fb05ee 0x23e4029815102ae 0x148c27f85030752 0x175c5da8bb90fd6)) (q (w 0xbe413e823f0be6 0x2ecc23487c705f6 0x9041588a2690ef 0x19c2eb82ef05d6) (w 0x27ec32a85891752 0x1fac28a8bb90692 0xbe417b86131006 0x36c3e382fb05ea))) (q (q (w 0x1a9232ac7951766 0x64c1e48a278db6 0xd244fd858900ce 0x14545dc84ed1592) (w 0xbd4002835505ee 0x262a5d4c34f05f6 0x13fc28184db0ace 0x2ea43f584b90a46)) (q (w 0xb8440181d90302 0x2ecc32a887705c6 0x181c5d887e30f2a 0x185c3e387f10eca) (w 0xbe420980db081e 0x1fda32ac7df05ee 0x87c2d381bd0a4e 0x175a43bc7c7033e))))) (q (q (q (q (w 0x21dc17882571682 0x132c263805d02e2 0xbdc28d8ac90692 0x1e5417d82f505f2) (w 0x175c14a82ea90ef 0x1a7c35482a70482 0x132c10481750326 0x1fac28689bd09d2)) (q (w 0xbdc32a87e710ee 0x143f7876105f2 0x1e5232ac2fb05ea 0x1f1c32a87af04fe) (w 0x2cdc31789728cab 0x6041878a5b03b2 0x1fc43b284db09b2 0x2cda43bc6070f8e))) (q (q (w 0x159c2b281d911e2 0xcac198859310ee 0x12e430389ad09fe 0xf9c30a87f10eca) (w 0x21de3e3819f0a4e 0x1c6c26582391595 0x146c5c5805d00ce 0x149c0cf88770fce)) (q (w 0x1e543e382fb05ea 0x157c319866e90ef 0x132c2a581e70b8a 0xd3c17d82f5173e) (w 0x19ba1a7c7f70c2e 0x2e0c5bc85c31656 0x1a7c36c834f0fce 0x15ec10483b30326)))) (q (q (q (w 0x13a42768ac90472 0x14545c580670e36 0x1fdc3ca88770fd6 0xbdc21887e31652) (w 0x195430b82fb000a 0x10a41988aae869f 0x166a32ac611084e 0x8bc2e046d98426)) (q (w 0x1f9e32788ed0b26 0x21de1bd843d06b9 0x221a477c61311dd 0xf40c54887886e) (w 0x136c33e81f111e3 0x158c44d864b0bd6 0x8240c949ad8cca 0x1f82557c4e909da))) (q (q (w 0x144c5754acb8972 0x7644768a8295d7 0xfac06886849507 0x145428e883a9657) (w 0x7e414b81d8966f 0x1efa5a0c64d0c96 0x1e0c47188ed128a 0x1e5c1304945908a)) (q (w 0x5fc11981bc8f2f 0x15cc2704b7980d6 0x2b2e2918aca8ae7 0xaf412f81e70c81) (w 0x5840b28b529707 0xc7c2764b9f8eb2 0x13aa5d4c16702c6 0x1e043ba8bb18afa))))))) (q (q (q (q (q (q (w 0x58c3aa85230a5a 0x28125d9c50902ce 0x6944c84a058a96 0x2ed613f87549323) (w 0x1b82448c8910821 0x2ee600880170036 0x2ec25ddc3790689 0x19725d8c16702c6)) (q (w 0x1d725dec62108e2 0x66c5484bb5976a 0x13fc1d488f89523 0x2ea628a8ba8977f) (w 0x1f825cfcbb5173d 0xa0c3aa4bc1977e 0xe1c0fd85769787 0x5840b28262978b))) (q (q (w 0x1d725e3cbb50eb2 0x2fc1324bc39786 0x2f2e2f684009793 0x25fa1cdc6030735) (w 0xe842594bcd845a 0xf8431385d6979f 0x11925e8c16702ca 0x11c424a4bd386e6)) (q (w 0x240c30989c097ab 0x2ea45d980e90eea 0xdc1c283170dc2 0x197420082d90af6) (w 0x1dec2e683df10ce 0x1e245e187850c06 0x2ec25d9c75d173e 0x2b2c3ba8bb18a22)))) (q (q (q (w 0x7ec3c085770eaa 0xe6c59f8669070e 0x175c207861f0632 0x4cc3ae81671766) (w 0x1e240ab812d020a 0x97c15280bf173e 0x31c399816502c2 0x1e145da8759178e)) (q (w 0x3a40a84bb39786 0x1c4403880890dc2 0x1e040ec822905c6 0x2cfc177866903f6) (w 0x57c30f86590736 0x41c08281330ef6 0x2f1c05f8157025a 0x2ed43ac825f054a))) (q (q (w 0xe6e234816502c2 0x1dd43aa832f1595 0xc5c3708ba9002e 0xf7c2008037070a) (w 0x59c3bd839b0bae 0x414099875d0c06 0x1e240ab812d0212 0x97c15280bf173e)) (q (w 0x31c399816502c2 0x1e145da8759178e 0xe6e3b68bb31786 0x173447446e197aa) (w 0x1aac5d4ca53071a 0x125c5e983730dca 0x11c45e380c717a2 0x1d645cf87790ec2))))) (q (q (q (q (w 0x2642370c6e1176a 0x1b841cd47618c26 0x1b86126892e8737 0x11a43bcc3b3092d) (w 0xe6e1cd878c9323 0x2ee25d9cb9f0f11 0x2ec43c24bb98ef6 0xa9412f4bb19786)) (q (w 0x16541bf8bb897a3 0x62c11785c10b92 0x23b426d84d9007a 0x226c2f5862b05a2) (w 0x1dec0af856315be 0x2f425ebc601176a 0x2ed43ac816102ca 0xcac2cb84fc97a3))) (q (q (w 0x15c42b781d91772 0x2ec43ba8bd10c9e 0x17ac316862b0f1a 0x1da43bd815f0bc6) (w 0x57e5eb87810736 0x18040af8bd10c99 0x100418284cc82bf 0x2f1c05f83e70c06)) (q (w 0xe6c3b4816702c2 0x1dc45e8864f0a96 0xf442e4415f82be 0x31c5e3477b8ad2) (w 0x2ed43ac815f0e66 0x132c291877082bf 0x180c52783050eaa 0x59c0b08bc7017e)))) (q (q (q (w 0x57c284839b0ed2 0x1dd45d8878c8e67 0xff2399c7810e66 0x1e361f386030862) (w 0xa94327889b1409 0x14240b0816504be 0x2ed43ac873302be 0x2b2a0afcb9f0f12)) (q (w 0xc3c3ae8bb90656 0x158c3288a4f0c56 0x1cce303839b0ed2 0x1e043ba87710cde) (w 0xa9428e85150a36 0x1da421880bf04be 0x57c3aa82630736 0x5840b28bc30f0a))) (q (q (w 0x19ba3aecbb50eb2 0xe6c3b4815f0862 0xf3c2e147819786 0x13ac315857b1772) (w 0xc3c11c8775167e 0x1c4429687330ac6 0xc142658a5d0ee2 0x58c3c08603149e)) (q (w 0x2fc12f82a502ce 0x1db40b0816504c6 0x2ed43ac87550862 0x19cc3ae839b0ed2) (w 0x2f0c1cd87690862 0x180c4a3415f82be 0x57c0b0816504c6 0x1da41f38bb50eb2)))))) (q (q (q (q (q (w 0x11a4469415f8736 0x57e0af8bb282c3 0x21d20b1c387170d 0xf9c5a641658bfa) (w 0xe6e3058a6682cf 0x26d2388c50d1379 0x143452647338a1a 0x1d663068af68eab)) (q (w 0x2c423aec60d1635 0x14ec43b47698c2a 0x1dc62938a908edb 0x1fca3bac50b13f9) (w 0x143451b47818a32 0x1e262d38a228f0b 0x26b23f9c01315d1 0x178c4eb48758bf6))) (q (q (w 0xe7623b839c90ef 0x8f23f3c5270fcd 0x141211dc23b038e 0x21d211ec5010bca) (w 0xdcc51845018a56 0xe761db839c8a0b 0x21d60af80c513f1 0x193c52085ed1679)) (q (w 0x251e06a82cf0c9a 0x2b1a4d6c01b1529 0x193c2f68401007a 0x35416788a51482) (w 0x2f1409948a58c06 0x98a4ebc64f137b 0xe0c32749f982ee 0xf8c06e841293fb)))) (q (q (q (w 0x13a2511c31f140b 0x28de25b8a31863e 0x103c1a283df13a9 0x29864168a609483) (w 0x299e2b582cd0c9d 0x1042548c0450325 0x1bc423d4a9581ba 0x200c42786f18d5e)) (q (w 0xc1c2a784c695d3 0x35c5534af78ba2 0x147428d882e954f 0x1654199805a9623) (w 0xf143954b1b8436 0x2f3c2574b4d8786 0x2e7e1e884b0970f 0x2ec610082090b59))) (q (q (w 0x2eb2583c5cd160d 0xae431f4bb38862 0x12140728654976b 0x2272006c019001a) (w 0x132c26483790aa2 0x11d432e4bb982be 0x5640a54bc38c4e 0x11d423b889c978b)) (q (w 0x146c1a24bc782be 0xf4c1e68010979f 0x17742f8840097a3 0x125c1b9849497af) (w 0x183c332888497b3 0x24660af8918910b 0x1fd249dc15f1275 0x57c33a47f582be))))) (q (q (q (q (w 0x260af80088ceb 0x1a0a33cc15f0cf1 0x57c33d468382be 0x1a060af86808cf7) (w 0x1aca358c15f0d61 0x57c35646b382be 0x19fe0af867e8d5b 0x712354c15f0d51)) (q (w 0x57c40041c582be 0x3860af80e09003 0x2272540c15f1501 0x57c161489d82be) (w 0x28fe0af8a3e8587 0x2962345c15f0d15 0x57c5214a5982be 0x2c260af8b089487))) (q (q (w 0x22720afc15f0f2d 0x33c3734797876a 0x1aee35d86ea97b7 0x1a0435846eb97a6) (w 0x1a04352819297bb 0x1c0a5efc0a91466 0xe54190858b0cf6 0x13fa5f0c85f11d2)) (q (w 0x2f8e25c819f0a46 0x170a5f2c3c50e5d 0x158c3394be78b3a 0x1ab4350819297d3) (w 0x2fb623b866297d7 0x1cfa5f7c3c30b59 0x207c00d8011002e 0x2fce341835c97e3)))) (q (q (q (w 0x2fd61da831b0689 0xfbc30a80e70851 0x4c409c813297ef 0x22ee2f788ba8273) (w 0x2fe60fd81f90265 0x118248fc16b123d 0x109a5fdc6ab0dca 0x138a5fec655066e)) (q (w 0x138e12f82610052 0x160c32e838f0b51 0x71c0e882d297ff 0x940ee815e9803) (w 0x3d407d826501be 0x30160ba825e9807 0x18440d083310a05 0x11bc23586d6980f))) (q (q (w 0x302e102858a9813 0x303630580d70801 0x2f8a607c19f0a0d 0x14447c4c118c26) (w 0x274e30989d29827 0x141a5b2c33116c9 0xf9c5ce4c1591f2 0x22725cec60f16be)) (q (w 0x18542fb4c178aaa 0x30662a3854907ce 0x1db260dc60b048e 0xc6433b4c1d8d06) (w 0x184c283867784fa 0x308659f884c983f 0x23c626d88f109b1 0x308e01d80b705fd))))))))) (q (q (q (q (q (q (q (q (w 0x74c416889709b5 0x74e2a3854303ae 0x75e2a3854513a5 0xc1444bc3e71765) (w 0x180c5a349d3868a 0x15143098c0e968f 0xac46024bb38a8e 0x28c2607cbeb180b)) (q (w 0x15f4612c8690b96 0x30a613f87bc984f 0x30824cec99d0801 0x150c2a482a5056a) (w 0x30ae30384da9843 0x30b610f8c2105e1 0x74a617c27f0fa9 0x103a0e9c82d0c12))) (q (q (w 0x7a42644c3187c2 0x30bc3de4c3383ca 0x219c42f4c2d985a 0x30d615c889c985f) (w 0x1e8a4c7c31f131d 0x1a643564c2d985a 0x8fc12f4c3782f2 0x2dae02c8b6a9873)) (q (w 0x97a61dc059066d 0x160444e4c3d82e2 0x1f5414187a2987f 0x310e310863c9883) (w 0x2abc622c6810d49 0x15442a7889c988f 0x312e02983369893 0x982626c427101d)))) (q (q (q (w 0x8fc61e4c4f854a 0x3dc05885d6987b 0xc2c33d80c30486 0x3244fc4c51869a) (w 0x132c56c84c698a7 0x31560618bf295b3 0x97a62bc6071831 0x161c32e4c598482)) (q (w 0xac52c4c5b88e6 0x31043198abe98bb 0xc6418f8c4c957f 0x310442485150696) (w 0x317e0eb87d4989b 0x3e406d8c4d1072 0x129c1eb872900ce 0x15142e183b30942))) (q (q (w 0x3142626cc2d0a86 0x8ac03380f90eaa 0x286435686a90d6e 0x1fc429c8a5505e2) (w 0xad431e855b096e 0x31463108c411092 0x318624284310959 0x3e44a987550d01)) (q (w 0x175c1e4824300ce 0x2274358843f0db6 0x14e452a82f11432 0x18f42ad84b70fe2) (w 0x18846208849056a 0xad44658c5115a6 0x1f5236dc4b7158a 0x311a60dc7bd1836))))) (q (q (q (q (w 0x288c1a5806500c2 0x1fc460d880f063e 0x289c5574c63896e 0x19c030833f0792) (w 0x289e25b8ad3158a 0xd242c4830b17bd 0x203c18f89bf146e 0x289c07c80fb1836)) (q (w 0x289e41684b70fe2 0xc7c1f08475081d 0x1b6c5138c629837 0x149c2968839105a) (w 0x207c4288c4d0a12 0x19fc37b46db908a 0x313612180e0944f 0x1e8a1e4c6df0791))) (q (q (w 0x22b236dcabf0db6 0x1b7e1f5824f01c6 0xecc4288c5118c5 0x20b429388390a12) (w 0x17042e287a30a5a 0x21142a18545185a 0xddc24c46db8db6 0x132a456c3bb069a)) (q (w 0x2a433d830b0052 0x1fc407c80fb0eaa 0x2afe25b8c411092 0x1f5455786151545) (w 0x2cfa551c6a101b6 0x1ef43a58c51859e 0x2a8c07a80c30182 0x194030867b07ce)))) (q (q (q (w 0x14e42a48a9b157e 0x11a425b87f10a86 0x1262551c471101e 0x29261dd83071492) (w 0x8fc3018c19101d 0x10fc2eb885f0faa 0x2aba21fc4950882 0x1a9455f8061067e)) (q (w 0x125c21f86d30dae 0x12dc51c8a491546 0x10fe42687f10a72 0x203c11f8c570fa9) (w 0x125c610847104be 0x136c1d987bd02e2 0x14b430085c303a6 0x151c2a18545105a))) (q (q (w 0x19e435b41d3985a 0x1106115806500c2 0x10fc41c852718bd 0x19a440f885103a6) (w 0x74a2a3c845109a 0x214440f85470a36 0x310442488450cd2 0x225c40741d3909a)) (q (w 0xd341a58305063e 0xecc1eb872900ce 0x207c21f88508a8f 0x14b441c882d0a8e) (w 0x17042e285090a4e 0x1b6c42687a303a6 0x30b42a18545108a 0x10fe16d8a7083a7)))))) (q (q (q (q (q (w 0x151e1c68b07081d 0x1b6e2a1854918a1 0x1ca644e82af17f5 0x1b6e3a586db0f79) (w 0x1d2e311843d0c75 0x125424b84510771 0x37406f8682908b 0x1894156863c9547)) (q (w 0x20e418c8bb2957f 0xf844c08b07881e 0x30663d181d30c4e 0x153c3098be31059) (w 0x15f42c1889d1072 0x15142d785ad03d2 0x1e8c0e987f10a72 0xac415b86da9843))) (q (q (w 0x1b6c1de889c8db7 0x30641788c210a8e 0xb740e987f10a72 0x20e22a3c7d505b6) (w 0x75e284851103ae 0x310442487d50a8e 0x151e42887a303a6 0x219c3ea857d160d)) (q (w 0x21443d181d30cc6 0x274a2a3c84d0a8e 0x15f441c8bb30632 0x21343d181d30b5a) (w 0x30862f0865093a7 0x3b42a1854904fa 0xa943ea82d90c2a 0x1ccc1ba8560985b)))) (q (q (q (w 0x67c41c857d136e 0x1bfc4e98c2d0322 0x14e417886db0d66 0xb7442687a303a6) (w 0x21243ea885105b6 0x75c42445619882 0x75e3d181d31882 0xba22b0c7d50ac2)) (q (w 0x15842a1854910c6 0x213440f8547101e 0x37c5f584ea8a8f 0x15f44c088910b96) (w 0xe7457b889c8ac3 0x2f8c18c882d081e 0x158441c86131766 0x14e42a282db1832))) (q (q (w 0x75c3d181d30fe2 0x274e42887d50db7 0x291c4338561160d 0x1f540eb81d30a72) (w 0x88c4e988510f46 0x23720ebc1d3044e 0x158630a80ed090a 0x151c0eb880f0faa)) (q (w 0x244436d41d7903e 0x74c31082dd0faa 0x21422a3c1d710a2 0x151e0eb854710ca) (w 0x30a236dc05711f1 0x2f8c4168995056a 0x1e8c2a289811072 0x1854428862103a6))))) (q (q (q (q (w 0x1f540eb8547101e 0x15160a1809a83af 0x75e0e988d303ad 0xdcc2a3c37b0b51) (w 0xb6c1788227178e 0x1fc429c865b05ba 0x19ea416c1d703a6 0x37c55e48398642)) (q (w 0x324061867b13a7 0xa943f885391806 0x15242a186030ca2 0xbc411386ad1852) (w 0x74c29c82dd05b6 0x194415288510f46 0x2c1e2a485430c06 0xbaa5d9c3070689))) (q (q (w 0x180c32882a5160e 0x1f5442685430a92 0x300e11186b0960f 0x18545fb8b5b0d89) (w 0x10c41f38b470faa 0x75c2348b07101e 0x1e8a362c81f109a 0x10e445547a384fe)) (q (w 0x1524339864a960f 0x180c0e9859f0a86 0x2134362848f1882 0x15263d187d48a87) (w 0xdcc2d446c58f7a 0x232a3d1c5530c76 0xbac4288543105a 0x1b142a1880f056a)))) (q (q (q (w 0x203e1c78acc8d8b 0x20b630a80ed11b9 0x1f5440f81d708d2 0xb6c35846c58d8a) (w 0x207e54c87d585ba 0x188432d84230f46 0x150c0eb87f10a72 0x1ef4362885103a6)) (q (w 0x15243de89090a92 0x21240e9851d0a86 0x34c4b141d39882 0x14e60ee825e83af) (w 0xf022a1c5cb09d5 0x82c27543c188ae 0x63c0de4549840e 0x1a0c19384128d8b))) (q (q (w 0xe5444647bd9546 0x212623b840f0fe3 0x213639387d50e61 0x55c30282cf13b5) (w 0x258e2ad863c90a3 0x210a4edc6250c79 0x8a42d74acd8b52 0xd7419086829833)) (q (w 0x30b60c486e69853 0x992620c2b304c9 0x258a628c2b102ea 0xaac4ed49638572) (w 0x315e2f9827c93b7 0x175a62fc1a70a05 0x992631c5410a7e 0x189c1ae4c658562))))))) (q (q (q (q (q (q (w 0x31a62c2866298cf 0x1982635c08500b5 0x3162314c6290522 0x10c1a54c59855a) (w 0x2ebe01a8bae98db 0x31be3da86690f7d 0x1f5a638c5eb09b1 0x1362639c7cd0cd2)) (q (w 0x180463ac4b90a3e 0x1edc3dc887d0f7e 0x7660e981d890fb 0x24aa476c1d311d9) (w 0x74c470492b83a6 0x240e0e9890291c3 0x42471c1d311c5 0x74c0f7401183a6))) (q (q (w 0x5e0e9801683df 0x2a3200dc1d30035 0x74c54b4a8d83a6 0x2d060e98b40952f) (w 0x2a0a3f3c1d30fcd 0x74c5e84a8383a6 0x26b60e989ac97a3 0x163a0e9c1d3123d)) (q (w 0x163e2d485af040a 0x1ac22d7c0110ec5 0x6c385491f8406 0x164c4cc4c778022) (w 0x1c3263cc1a50462 0x31ee008801b002e 0x27764ee825d0c81 0x16be00d80170b5d)))) (q (q (q (w 0x14b40c0856709b5 0x4400d86e698fb 0x32065198aae98ff 0x1902641c071007d) (w 0x173c12f4c85856a 0x2e262918b88990f 0x97c27181dd05d1 0xa9c15886b09913)) (q (w 0x323615d87369917 0x12c2647c4b70995 0x1fa41c08c9182ae 0x3c3854c938c96) (w 0x1ec3854c958032 0x4b4083810503b2 0x227264acc950266 0xaac1754c978562))) (q (q (w 0x18240c18b889933 0x23b4116809a9937 0x1c40958133027e 0x3276044809a827f) (w 0x1fe202fc05f01f1 0x76264fc3191596 0x3252650c22f046a 0x76264ac75f11da)) (q (w 0x4b403b8ca3820e 0x762652c8ed0266 0x2aba653c2e305c2 0x32ae34f8ca9896e) (w 0x193a656cbf90ca1 0x28d41764caf83e2 0x31fe00b8c7e85db 0xbba63bc01718ed))))) (q (q (q (q (w 0x267c0ec4cb18446 0x2d43b1499f91da 0x38c074873e9967 0x32de0ee82f0996b) (w 0xdcc1a24cb983ca 0x32ee2c2865e86e7 0xc8420980430691 0x2b2c4c58be2997b)) (q (w 0x68464a4be38c26 0x16cc11e4c958336 0x33060f3825e997f 0x1f5432f85a305d1) (w 0x188415a863d0846 0x197c60582e89987 0x19a41e584b09817 0x329c48a81d8998b))) (q (q (w 0x331e50c82e8922b 0x32b2664c5850b55 0x9f41718ca711da 0x32b62f585dd0be6) (w 0x13fc4c582e3164d 0x18046384b278fc2 0x31c656f852d0ac6 0x5ea665c6a10dad)) (q (w 0x3336131826103ca 0x6440cf84eb106d 0x1ff2667c53f0a7a 0x140a668c0e901c6) (w 0x262c27f4bbf977e 0x3356333864c99a7 0x1cb266bc1811265 0x164c27f4cd980ce)))) (q (q (q (w 0xf341e987b099b7 0x337e24387b099bb 0x2802670c4871989 0x19a456f4a0180d2) (w 0x264e2be899299c7 0x33962b1852d09b5 0x13fa673c57103b1 0x3322674c65f0af6)) (q (w 0x7fc0ec4ceb9432 0x1cfc020868099db 0x28061198a0099df 0x1cea60bc553182d) (w 0x63a066c70b019a 0x4243d84cf18016 0x6ec0dc80a299e7 0x33de25c8ce499eb))) (q (q (w 0x336a67cc0670695 0x331a67dc1d903a6 0x24944b34cc785ba 0x88c6644925856a) (w 0x37c03080f69993 0x33fe15a8a0c99fb 0x1dd2680c57b0479 0x9541444d03863e)) (q (w 0x248e491872c9a0b 0x341e07180e90de9 0x1572684c1630265 0x23043964a27944e) (w 0x3436171827c9a17 0x12ca687c19f17c6 0x4240954d1187a2 0x14c4294883a9a27)))))) (q (q (q (q (q (w 0x345e3508c089a2b 0x2602680c3191a01 0x76268cc4750c4e 0x1f5268dc233045a) (w 0x184c6874d1d8d02 0x347e11382f09a1f 0x180467185eb19c9 0x348e15281329a43)) (q (w 0x17cc1268cdb03b1 0x34963098ca704fa 0x18ac1e583d11359 0x338c69087e518e2) (w 0x349e01282649a43 0x1f72694c47110b5 0xf141a54d2b8506 0x34be19083449a5b))) (q (q (w 0x1dc63b888ed1519 0x1932546c2291319 0x33943c14d3191da 0x2a2c3ac4d3382d2) (w 0x34de02988f89a6b 0x76269cc48118ed 0x86c246492f925e 0x20c428c88529a77)) (q (w 0x15602a85029a7b 0x33da5b4c60116d1 0x140a67bc6090306 0x120443d4cd399a6) (w 0x24ba69fc1510292 0x24be309827d034a 0x194c0ec8d3b0a05 0x20c269dc24d04ea)))) (q (q (q (w 0x2f8c3bb4d418c02 0x20bc28888289a87 0x16441b681d89a8b 0x18ac31687590b26) (w 0x351e2b4856b0bd6 0x24ba6a4c59113fd 0x15ac0ec492f994e 0x18b453c864f1a97)) (q (w 0x25fa6a6c64d0bd6 0x3a447c497f8462 0x694670823d1a4a 0x17026a7c8ed02ae) (w 0x1b840ec4d51841e 0x354610b8d509aa7 0x7ae47881eb09b5 0x24ea6aac62b0ca1))) (q (q (w 0x355e330865d05b6 0x17ac3168a7903b1 0xb442c98d4e9ab3 0x329c0a84d4f91da) (w 0x2be628f8af89ab7 0x34d26aecca714bd 0x34ea69ac5eb0c3e 0x339a69dcca70be6)) (q (w 0x329c6a94ce78c5a 0x192a6a9c6510ae2 0x226412f4d5f8ade 0x358e120889c9ac3) (w 0x193a6b2c3810fd1 0x339e476864d19ce 0x193a6b2cd650c95 0x359e47681d90aea))))) (q (q (q (q (w 0x24ca686c1a51a19 0xba499c571195e 0x196c2d64caf97a2 0x35ae1118c8a9ad3) (w 0x357261fc57f187d 0x18044998ce71a76 0x2a0a69dc6130972 0x297e3098ca714be)) (q (w 0x3052686c6131a19 0x3576048808d0436 0x2d625a3c431168d 0x146457b4b598bf6) (w 0x251e304894695ef 0x31823bdc6690ef5 0x17e466a4c6182ae 0x33963008ce499ab))) (q (q (w 0x29e2699c16f1a65 0x18046af4a798c26 0x290e0f18a429abf 0x2e72288c511136d) (w 0x18cc43e49b78866 0x2e762928d4690fb 0x305a673c60119cd 0x14ec6244c178a76)) (q (w 0x30fe29e8c3e9893 0x2c6a10ac2151ab9 0x67c64a4b1b8b26 0x351e3008d52992b) (w 0x32b248cca451231 0x3c09f4cad8bca 0x1dc62938770827f 0x22925dcca2b1771)))) (q (q (q (w 0x180469948a5928e 0x28de2878a36928f 0x2c6a500c1551401 0x23b46a34b1b842e) (w 0x32b60b78cac9a67 0x352a09fc155027d 0x23b4326864f0c5a 0x18b466b81d89a8f)) (q (w 0x33526a5cd330bd6 0x184c5934cd5854a 0x17bc13e4b27833e 0x120466f4d538bc6) (w 0x5340488cf299bf 0x19442b78cdf02a2 0x352c0cb82e31aa6 0xa94159874f02ae))) (q (q (w 0xea436d40918f0e 0x33ce0f485aa8db7 0x245665389b11229 0x1d3a4d8c3bd178d) (w 0xf342584d5d8566 0x55c66f84b09adb 0x35c63328b569adf 0x35ce11382230d65)) (q (w 0x12ba6bac51b0f39 0x178c66d4d778902 0x2be40f888f09af3 0x4442274d7b8972) (w 0x20d428688409afb 0x360628a88289aff 0x15ec13e82d90cc5 0x36c281823d0be6)))))))) (q (q (q (q (q (q (q (w 0x184c47484110632 0x158c3f34d8388e2 0x3616334859f128e 0x1be26c3c5150f71) (w 0x14543e84d8981d2 0x238c4f981d89b17 0x14343bb49f38c0a 0x146c6c04d8d8ee6)) (q (w 0x363e28d87729b03 0x19324d9c9b31a89 0x1dca6a2c5eb0bba 0x2f8a6c8c7830a2e) (w 0x14743eb4d938432 0x70415384e29b2b 0x365e33287a689c7 0x36666a381a51b05))) (q (q (w 0x313e3098c4f1a99 0x219c32e8a5311b5 0xbac62887d491b7 0x1e7439b86810566) (w 0x37c03287950f42 0x1e4407a80fb01ba 0x313c3c84d999b32 0x180c3d58d990baa)) (q (w 0x221c3d34c4f9b2e 0x35326cbc79b0c26 0x19a44114d4f9a9e 0x313e6278d970cca) (w 0x1d5c62785250f4d 0x90c1314c4f850e 0x366652989189b2f 0x31a63ea8c690d61)))) (q (q (q (w 0x31a26cdc0dd01e9 0x57a634c2a70562 0x3676628826502ee 0xbaa6cfc0df0821) (w 0x250c3d24da18faa 0x369633388869b47 0xc5a6d3c7a70f36 0x56c06983f91356)) (q (w 0xacc66a87370bda 0x26ae3338437054a 0x3ec033871505e2 0x3ec0308d9c99ab) (w 0x88c11487151356 0x1e743d0879519aa 0x1e9421b86670fda 0x368c30187a70f36))) (q (q (w 0x1fa24d5cc4f0f22 0xf342564c4f8c56 0x369c2808da299ab 0x26ac3d3860d0a42) (w 0x33c1f588aa9357 0x36a62c985c69b47 0x253c6d5c03907f5 0x185c1464dad862a)) (q (w 0x2c241f088e89b5f 0x36c603283b5067e 0x125a4d5cdaf1355 0x8fc13e4db39752) (w 0x36de0d281d89b6b 0xbba6dcc669104d 0x35ae3ea82eb1ad6 0x4ca6ddc2dd1975))))) (q (q (q (q (w 0x5426dec07101a6 0x28a6dfc4870116 0x370604581510742 0x180c2b7830f09c1) (w 0x2c8406c83fc9b87 0x180c31583e912e6 0xbac16c8db49b8b 0x67c309886304c2)) (q (w 0x34a61418d2890c7 0xb64141866110b5 0x187c0cf80db1aa6 0x180c3268d2901ea) (w 0x36d62b586729a53 0x1a040bb8be91061 0x36d40ec81ff1916 0x934328826304c2))) (q (q (w 0x184c13e8d53047e 0x36d63c387fb108e 0x11c42b588f30ca1 0xb64653885b0ce6) (w 0x36c06e80df1b6a 0x1e1c694819f0c06 0x7160e28a7c91e7 0x26ac14188f301e9)) (q (w 0x29f6439827c91e7 0x98411f8d299236 0x371e36c81bc9b6b 0x36d2108c21103b1) (w 0xa946e4c19f0c26 0x23ce4d588f31b97 0x26ac47982831045 0x23cc14187c091e7)))) (q (q (q (w 0x5dc3e748f39356 0xed41ae87e50d06 0x2f6424b868d0766 0x1cec3e987ad0f8e) (w 0x19323f2c8d30fae 0xecc11c85c9173a 0x14a455084970e32 0x7fc6ce87ce973b)) (q (w 0x1f943f38d470ac6 0x234c3eb875f04ca 0xa943e387ad0fa6 0x11c446987d7173a) (w 0x3d406e80df0fba 0x2e761118d9c8fcb 0x19943ee84711299 0x23cc3ec87cd0fca))) (q (q (w 0x2a223f2c6031356 0x22f4325877b0796 0x353469281f9046a 0xa0c3c3819f0c26) (w 0x1f84686898a91e7 0x19346a285ef09fe 0x372c544c19f0c26 0xa0c06d87c111e6)) (q (w 0x29a46a948f38c06 0xa946da4dcb8c3e 0x372e3018dcb0c9a 0x373655b839f0a0d) (w 0x1d3c0ac82b31a15 0x1ec46e68d6f0962 0x354c6868ca70aea 0x351432785ef0c56)))))) (q (q (q (q (q (w 0x214c3c386130c9a 0x367411182f09a17 0x11a468582a51b9b 0x211c30986031b96) (w 0x20c4429885b0ff6 0x37c47985270a46 0xa0c3e0819f01b6 0x184c5e048f381ea)) (q (w 0x34c4eb4bc1833e 0xef42d44d0b82ae 0x34c6568bc09b97 0x254a6e7c19f0016) (w 0x211c634868100ca 0x2d243964c698ff6 0x17ac2f9892f1402 0x24be159874f0f0e))) (q (q (w 0x262c36c81c70d89 0x13fc3f0804f065e 0x22bc6e787fd125e 0xacc048874f02ae) (w 0xa0c3e0819f0c26 0x19a420280db1b92 0x3d430182830f82 0x1b1655b84fe8123)) (q (w 0x218e322864910c5 0x246c14180910f82 0x41c03d8cec8123 0x1a0409681331916) (w 0x245203dc01f01a6 0x11a45a4872d1402 0x1ec3fe8c690f0e 0x1fec42380dd01be)))) (q (q (q (w 0x19a4429885b0f0e 0xacc3a788af02ae 0x373203dc0f50506 0x211c03d80f501be) (w 0x20c433488530ff6 0x2f2a03dc2830a46 0x26f40998651006e 0x1ea01bc15701a6)) (q (w 0x4fa03dc8631236 0x246c03d486381a6 0x23cc14187c10122 0x18342948da480f7) (w 0x26ac3f2807b0fb2 0x294c16e8c9680f7 0x17341f0886704c2 0x360c5238bd90baa))) (q (q (w 0x545e0409188e2 0x10143f2cd4d1a8a 0x87c56848f38c26 0x5c4497c2f101f6) (w 0x31a60cf8ad184ca 0xecc45e891b1a49 0x1ed43e28471092e 0xa940cf8c690eb6)) (q (w 0x246c6a948f391e6 0x13fc3f0898b0432 0x67c309864d1a8a 0x325e1528ad098d3) (w 0x1f52634c19f18d2 0x23543e24ced844e 0x23cc63487b50f7e 0x88452184c891e7))))) (q (q (q (q (w 0xbbc435873106de 0x13fc16c8a011a92 0x17ac6a987670df2 0x355441a817102fe) (w 0x15ac6a581bd0ca2 0x349445781c7046a 0x184c319878f0ea6 0x242634c59f033e)) (q (w 0x11c45228d8305f2 0xacc1538c688123 0x3ec02e80f501b6 0x67c568819f0122) (w 0x354c49084fe8123 0x15ac32885eb0c3e 0x246c490c6131a4a 0x31a6048876f033e))) (q (q (w 0x36e26a4c2b31b69 0x67c64b809118d2 0x17341f088da8123 0x1f142388bd91b06) (w 0x2443dd87af0f6a 0x2460cf84e50b3e 0x236e25c8185129d 0x23cc30b80910ce5)) (q (w 0x19da048c9ab00f6 0xb642bd823d0ca6 0x360c2e688670cba 0x24233bc61308e2) (w 0x184c3f240918c06 0x13fc3f082191316 0x184c3268d451aa6 0x17ac59347e5833e)))) (q (q (q (w 0x7d40978651028a 0x87c0de818f03e6 0x343c16c803705de 0x55c0cf861304fa) (w 0x5c41d48dc691e7 0x17cc32982630fc2 0x132a634c19f047e 0x1a0401280270ece)) (q (w 0x1d4c3a685171ad6 0x23cc3a287490e7a 0x19a402e8c691a1e 0x2b4415282b10fca) (w 0x3ec06d80dd01be 0x67c6a4840501ea 0xde45e347e58c26 0x24d465d84cb0992))) (q (q (w 0x23ce2e785d304ae 0x33245f68bc313c1 0x2a8c33d86ad0b0a 0x314415388f313f2) (w 0xba24f0c0df01ba 0x278606f89e1173a 0x1c9c38d8ad18a2e 0x1b125cec7230e56)) (q (w 0x7cc32880a50bd6 0x67c30981bd03ea 0x364c60846c58466 0x2b2c36d8c1097db) (w 0x2d241eb87168db7 0x1d6c0cf8d25117a 0x100245ec91b0cd2 0x240c0a48383024a))))))) (q (q (q (q (q (q (w 0x194c45d87e10436 0x329c68685f30bea 0x67c0ab82d111da 0x9340f881d898d3) (w 0x31a46008d29125e 0x67c3098a89054a 0x280438b4c978eb6 0x329c01b88050ec6)) (q (w 0x184c13e8d0f05b2 0x22bc3df875b033e 0x21bc1c18bac9977 0x17d43288b27093a) (w 0x55c65d85ef0be6 0x52409288aa9977 0x194c593821b093a 0x329c52f85f30bea))) (q (q (w 0x32ec32482d111da 0x4963ad819f02ae 0x201438b81590d89 0x9f468682d9194e) (w 0x1efc3ad819f0c26 0x54c6e281128d8b 0x86c69f84a50952 0x194c3f0898b05c6)) (q (w 0x184c2f9824d049e 0xa9436244a5833e 0x3ec02e84a51a52 0x22f448d8c97024a) (w 0x4963f2819f0c26 0x994131824111e5 0x26ac092807a894b 0x27f2048c6030122)))) (q (q (q (w 0xfe4590831714a2 0x343416c8b410bda 0x22ea092c61304fa 0x12a62f785f51396) (w 0x1dbc3c788d50f05 0x185c33984a9024a 0x10e4301819f1236 0x4ba092c617080a)) (q (w 0x6ec47680770a8a 0x9f46868ca70372 0x1cc2254c19f0c26 0xcbc00b4545973a) (w 0x359c31588770d8b 0x16a3f2c8ed0c9a 0x4bc2fb814309e2 0x19444de81fb07ea))) (q (q (w 0x1f400b405b82ae 0x190c43b81fd065e 0xf7c05941438c56 0x2eb407e82570d02) (w 0xc5c0978d9d1916 0x152c2ba81fb1992 0x1f940a1865100b6 0x10425280f7004a)) (q (w 0x1cc4393871b0a8a 0xdc39587230e26 0x55c45788ed0952 0x6dc1708d0d0a46) (w 0x329c0ed81bb0372 0x67c13e82d91692 0x16e28485270c26 0x50e11185850419))))) (q (q (q (q (w 0x1d140dbcad101e9 0x1d2439e87530e9a 0x149c13e82d900b6 0x184c0cf8d490a46) (w 0x2142cd8c1480b7 0x9cc6df8d3f0112 0x10145a4870f02b2 0x7ee2f9819f0c26)) (q (w 0x127425389d91229 0x854453420d82ae 0x544389808f00a6 0x9cc0dc81bb041a) (w 0x149c0cf8613080a 0x12740ab824f0be6 0x17d42918ac7175a 0x19340fd80371692))) (q (q (w 0x17bc13082a50ca2 0x148c293805b047e 0x16e309819f1a92 0x1dcc13e82d9036d) (w 0x1d943be878f0f06 0x67c309805b02da 0x26ac48d85230a4e 0x127448a405b80f6)) (q (w 0x1d8c5638a01175a 0x1d6c01b86510c9a 0x26a047c8af02b2 0x2240a481bb024e) (w 0x23c47682e3045a 0x149c25485ef0bea 0x23e0ac875b0a46 0x3dc3b1805d10c5)))) (q (q (q (w 0x23c06d80e901c6 0xadc60182ee811f 0x9f469482d90552 0x1ac2093c0f501b6) (w 0xbc20dbc2a9056e 0x50a0fdc2eb19da 0x7ec15b81b70faa 0x1a1c34f8083032a)) (q (w 0x37c03286790d02 0x1ce407a80fb01ba 0x2d241ce8717011e 0x1eec3d787bf0f8a) (w 0x26ac29384e500b6 0x148c29381250c06 0x16e03d80911356 0x153c18383bd06f9))) (q (q (w 0xd742a78dca811f 0xc2c45140919786 0x242092c17713f2 0x5d4341815f0b0a) (w 0x83613082650486 0x20041f08af70dad 0xdfc18b42738822 0x129601384ca87eb)) (q (w 0x35ac0fd81bf1915 0x3482278c6810953 0x16c5a245459b0a 0x1a4635405b80f6) (w 0x153e120826080f7 0x1d8a3f2c997081d 0x33c4aa4805819e 0x228e3068da490c7)))))) (q (q (q (q (q (w 0x992453cd011121 0x53a45ec2b1196e 0xe8c1d0821d1946 0x23ce3018d308743) (w 0xbaa4aacd0b0e9d 0x193c2a584cf04ba 0xd224d5c3050a32 0x2f4418b49cb8632)) (q (w 0x27661bf839f07ba 0x17b42008a511355 0x19324d5c603017e 0x26ae30189ab14a2) (w 0xd3c2d48a6f1361 0x193c2a58ac712aa 0x25561828519097a 0x1cf44d8c6b30121))) (q (q (w 0x26c2528c5190e92 0x26c628c834f14de 0x2f0400881b90741 0x3a4668836f0962) (w 0x2f1c5418157042a 0x211c3fd87871aa6 0xb440e989b10fb2 0x100418289550c8e)) (q (w 0x17ac2f6862d0c56 0x11a430184050bc6 0x11dc52884bd0fda 0x196c16d8a511926) (w 0x2fc4d582d905ba 0x11dc2348603018e 0xc1c69743a1897a 0xb6c3ea889d0d02)))) (q (q (q (w 0x25141d981ff05d6 0x55c4eb84b1054a 0x1fdc421874d0a36 0x2fc60283a110a6) (w 0x11a406180c9018e 0xe8625e847708ea 0x18ac43b89d90801 0x1cea323c6030bda)) (q (w 0x5ac0cf819b1a8e 0x17ac30f8ce890ef 0x304c11e49458bc6 0x33142de85b3037a) (w 0x1dea2d9c5270962 0x23e454b80151942 0x13fc28184010b22 0x17ac2f6862d0c56))) (q (q (w 0x16f629386030bc6 0x349438780db10d9 0x55c39d873502b2 0x97c0b885b30e1f) (w 0x193432582a503f2 0xe8429388770b7a 0x180c06380bf080a 0x12c21d0c4bd08d2)) (q (w 0x1d340cf81570c8e 0x146426546478fae 0xc1425e80c70c8e 0x180c05f85ed0802) (w 0x1cf428d8bb88c8f 0x141a4aac74f0e9a 0x27640e98a970746 0x275c25882d106fe))))) (q (q (q (q (w 0xb744aa81570747 0x12f423b847508d2 0x18b431584010c8e 0x31c2f185eb0bda) (w 0x191e05f84690c06 0xbac16e815712a9 0x31c3238d650962 0x11dc23a84690c06)) (q (w 0x33c447c4647897a 0x12c465f8cc50b66 0x7e438785b38a4e 0x21dc2de864d0c96) (w 0x96412d86470a4e 0x10141d085d30482 0x11a430180c7017e 0xe8c2004259897a))) (q (q (w 0xb242f585ed0c56 0x12c430189d71aca 0x184c1d1c1570743 0x23e2323c7cf0e8a) (w 0x140c1cf870f802e 0x18ac20081d3061e 0x180c2f185ed0c5a 0x2f8a4aac5230972)) (q (w 0x31a24d5c73b1802 0x148c46d860319a2 0x2c9a4d8c7d90f0e 0x12e45658bc100ae) (w 0x14742d449d98a46 0x2b464ec87d694a3 0x29442bd8c110511 0x152c4d589b115a2)))) (q (q (q (w 0xecc4aa864d0c96 0x12e449986030962 0xea438749558a46 0x74c187850309fe) (w 0x17b4316862b0802 0x148c25c86030bc6 0x19340ab89aa8e1f 0x148c49989550e1e)) (q (w 0x191e30186470972 0x1dcc3a286131a9d 0x191c29385450f9e 0x16c06380bf080a) (w 0x16c12c84690c06 0x101421c87ec84b3 0x171c0748ae28a8b 0xb4411785931a4a))) (q (q (w 0x149c6a687711a8e 0x25560cf86130c06 0x86c54481231a75 0x30445f18bed196a) (w 0x25542a2852311b6 0x9643e6876f0e86 0x31c05f840508d2 0x307a091c60300b6)) (q (w 0x17ac2f7861f1516 0x2f5c1268c1e8437 0xd7c1c182d30b36 0x192c3f481f91802) (w 0x966301821b0c9a 0xb8c330861f1681 0x1cd40cf825905b2 0xe8a4d5c6030e76)))))))))) (q (q (q (q (w 0xe8e3018c930bc6 0x86e30f8a690435 0x2c242bd83e10fc9 0x31dc1ce836f0cba) (w 0x1f1c3e987d7090e 0x17ac30f862b0436 0x1a040fd47e58bc6 0x1f4c3eb841101be)) (q (w 0xf7c0a2827d0f8e 0x4ec09585e70bea 0x1fa41c183870802 0xb240e987e50c96) (w 0x127c4eb82a505a2 0x180c06180c90746 0x26ac164c0bf0fda 0xe8e06380bf097a))) (q (q (w 0xb2606382c90e89 0x304418c857b1125 0x121c69c449f9596 0x191c3878d5f093e) (w 0xb2429184b91266 0x16c05f80c70746 0xfa459e42c9880a 0x84c0278017037a)) (q (w 0x30445f18bc10752 0x148c25c86131596 0x36c45384148747 0x86c325856b1a4a) (w 0x31da323c73b0e6a 0x16cc240836d12aa 0x1934168815719c2 0x180c2de864b0ad2)))) (q (q (w 0x21dc3238d85080a 0x31c05f82c90a4e 0x1512164c60300b6 0x1dbc3a18955093e) (w 0x2fc20282c90f9a 0x48e091805b018e 0xbf2164c159165d 0xc3c1b680170036)) (q (w 0xc0420045b3862a 0x5c0088a970036 0x48c146464786da 0x19dc29185448247) (w 0x11c44a6848f033e 0x1cd60cf86768a8b 0x2fc2a285270512 0x48e146812300b6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(6,1040455223477985427),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,99515802632220),(23,7674638256168252850309),(27,626471413208863011281915060357),(39,9076843046387410083975),(42,74357498236005667501695111),(45,1139537711398051860),(47,1476534279),(61,7305671852795540676743),(63,108313439240333),(71,508962289404715020),(72,67793203930858071529951519323565178946),(93,1121523314164293729),(102,6715430076285440786460),(112,3173137230899041058820),(145,633901773822830817082081992757),(146,468429890140667909),(147,8194702601689527294289132896100372),(156,1004406081533935756),(157,1004389038701052044),(159,626448742787238901243712700549),(160,68725987041367),(161,4685981935568133865486),(175,2150098844208105591415719610859524),(176,14966202465),(177,138554573168781),(178,16711868564),(179,136904097587350),(188,1315079681447600132),(189,1315106069726666756),(197,810742502202318980),(198,1049447026616762533),(199,1026919682631049348),(201,161631296610310),(202,161635054706694),(212,609136625549358428175966994566),(213,1035923583082487942),(219,1819512527667970077),(226,4649056922773817245740),(230,633898146676441616215547707565),(233,1040433780048076967),(235,125908578181253),(236,102266259734690),(245,604186074354943536044875063464),(247,77380587606819239265419426),(253,1819524076030214204),(262,11601929382714764480611152654729576078416856268804),(264,860289795288826018),(266,9076838540038198648975),(269,75868618400830034323161175),(285,131953274978448),(286,1071984270166769830),(290,1819486138784964626),(297,837769598330101906),(300,191585055279280284814749189119990685525226541751713879),(313,2292174759029812583535615030771716),(316,136901480054836),(335,9076897086833086128283),(336,14966907031),(353,307041168527758110209454997532),(356,1139543211977195665),(374,3837386693622704341039),(377,80273342496835),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(390,1459221259950268420),(395,125358017388676),(404,98531291680774055686422596),(409,126458200178887),(410,76473745654672370307825840),(411,126457663250566),(423,14563614787),(430,15053020595190753755202),(432,923326993851793540),(434,932334193106534532),(436,986391683225854100),(437,986377388634980484),(438,119860593524899),(441,468425493705179204),(459,38387453479846891496267846),(461,118210654806173),(462,69826572378191),(464,2854839792045872972529851590293971738524098708),(465,332155471762212561398935765463724715196564),(476,123314603042287727034376258),(480,68725986926609),(484,2271892347914856037619194541916176),(498,1787978535861379090),(506,125358352932996),(509,14497120404),(513,1153060608667222164),(529,563017031214342189),(531,999917878962077846),(534,32988906012701),(543,8523726907),(544,277318517883936931955645480969),(549,1008928926440472731),(574,311992929939422362203222278210),(582,67707742001203571661652110),(591,69823915515782242878865495),(594,3837377684772436910085),(596,1819524076030214197),(605,15436906723),(607,4501496501875354673202),(608,37782953708079925550268453),(622,1062977070777794724),(625,30225580726324977457053702),(632,314470926043897713438660542468),(636,68727060471825),(640,9335174030110768922792),(642,563007134804615245),(648,4686017992406793510960),(668,270245118056210477),(673,554003234286264358),(675,4169459613798215843917),(676,468430992672546863),(679,32989308690452),(686,13429734148748914294828),(687,13429788193594314162220),(688,15101255863),(697,73752924623204367514050724),(699,1080994217999302828),(700,1135039063399170220),(709,13503521126143398363182),(710,13503584177088541343790),(711,906210194089666828644727259214),(716,131957436235982),(717,131957436039342),(718,131407076245678),(727,981897982156111924),(729,125908712800453),(734,42041926848265403864224071564456673428),(788,69825297096763),(792,138555311210682),(803,9003038048545895186580),(807,140754468831420),(809,1071984270166614182),(810,69823657410009289765077124),(826,1751936540138848260),(827,70126220757660545743331415),(828,1769950938648330244),(829,1787965337157812228),(830,9187541525778134745284),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,7748447747163028619411),(836,3252501),(837,19949194611137382822494212),(838,69825498669085),(840,3318043),(841,3350811),(843,3219749),(844,3252517),(846,3350821),(848,3252519),(849,3285287),(851,3350823),(852,1769972931565568044),(853,14352044320389790793794),(854,1783483730447679532),(855,14499618272979467206722),(856,1819512527466643500),(857,1842030525603495980),(860,3350833),(861,12876304794493026664514),(862,1098997070428545181),(865,3350847),(866,1040451374381850759),(868,3252549),(869,3318085),(871,3318087),(873,14942340130748496445506),(874,3219805),(875,14610298737421724516418),(876,131957436039345),(877,8523427204028507168919),(878,3318109),(879,12282208403),(880,9224227824150620070045),(881,80273342496875),(883,92368775725188),(885,2515281262251981717995589676318748),(886,1026900988382969956),(888,311992929976338370547801489474),(890,1134987379439861884),(892,80273342496894),(898,1080944183911415920),(900,963850593599782998),(901,100065357119620),(902,1035908187637710950),(903,626473528497010441107438641300),(904,544992186539229222),(905,657604719426961424),(910,1153060609002791128),(916,170158797678754987868579696304014959689772),(921,544996034964398118),(922,70126220757662195010773079),(927,1008886589873487968),(933,68726725271643),(938,544992186538844167),(940,9187550532977523703905),(942,9224493560170953719986),(944,8781695141208258961583),(945,810728206269186100),(947,54429382639636),(948,972895730301067399),(950,15053034108739421585474),(952,42540427923887284501313756118492922013),(954,572019281996062790),(956,14026547294),(957,9335137996365679403184),(959,9003042556542897651821),(960,68727060865041),(962,544994935452770340),(964,37480722203630075017445425),(966,139103322169492),(971,2150175605558518084890695901233196),(977,4612235519711716900941),(984,1117012568181407864),(990,123616465476733269268643844),(996,8560329705973257527462),(1002,1819524075560099884),(1008,8560329705973257527465),(1011,633901773564598946088650817693),(1012,77380587633871627583520972),(1014,9445872508401713086612),(1016,572025878461669447),(1017,9187514495383337353363),(1018,17282012711237326575327518455906025508),(1020,1035926876180766772),(1022,1116972980930379896),(1024,14647138180723541983236),(1026,6641535013599545688116),(1031,57180980633668),(1039,314468810091802611547632033836),(1046,123709958054071),(1052,14647106646730057334788),(1058,123315045795675641727402050),(1060,572025877991931983),(1062,1819533418523099152),(1064,626472621691947233152580427924),(1071,56631157776466),(1072,463924093772251215),(1073,103364831715475),(1074,69827377741886),(1075,69825297276990),(1076,572024230469492798),(1077,125352782274665),(1078,180241),(1079,1013432525396541492),(1080,51682885394454),(1081,1564732),(1082,1823994134915096582),(1083,633901773675301928529045020700),(1084,5570469917),(1085,981885336094474395),(1086,76471790025011701868167220),(1087,1153060609405649132),(1088,495453140528439366),(1089,12950091770787864870978),(1090,9335174030110970544343),(1091,1153058410315186401),(1092,54432134520902),(1093,9335137996365948010692),(1094,69827377872990),(1095,9076811512942943682710),(1096,572017632124526614),(1098,69827377872958),(1099,139103322169540),(1100,96113661366432238636785710),(1101,1153060609002873020),(1102,262470492037476332793191841836),(1103,134154915864724),(1104,59848580340445931772117127),(1105,1139547610493542625),(1106,140754468380829),(1108,572019281996005438),(1109,139102718148756),(1110,57181114834952),(1111,100615851262099),(1112,8781695141206178586793),(1113,9002893916863466864788),(1114,69825498669118),(1115,1139532766213980314),(1116,131407076188334),(1117,140754468831411),(1118,3557138452),(1119,572008835561537558),(1120,7583793169),(1121,563012082607030332),(1122,117661570228391),(1123,1450044),(1124,8191210138978240086161),(1125,69827377725500),(1126,100063947489333),(1127,74357940935341590908985522),(1128,562979093835186205),(1129,7584096350),(1130,69826572460119),(1131,13540387581146570522690),(1132,2271904730338006202848682145497134),(1133,1044962122512277637),(1134,1108009218291196054),(1135,125356540371049),(1136,623995533130310267332200071364),(1137,1139514621721690274),(1138,138555176706172),(1139,136903761772630),(1140,572010484829143110),(1141,1126021967331868829),(1142,1139514621251829917),(1143,75566866777478066511241399),(1144,604186074354943536044875022504),(1145,9445872513895646904477),(1146,69827377856604),(1147,76473634987712128990462130),(1148,117661570228358),(1149,9445854497302007029976),(1150,1080989267109322861),(1151,68723033915421),(1152,7584096348),(1153,8301953676907440742550),(1154,108307264618504),(1155,140754200363223),(1156,8389115957),(1157,1135011022027194523),(1158,8389042224),(1159,846763051541733516),(1160,68727664943149),(1161,75868175800576053846638739),(1162,549700692145365843807141281937),(1163,74357940935341591244529842),(1164,38387896282777701094899756),(1165,1237012),(1166,563017029805252677),(1167,14905446627756327968812),(1168,344406301666496353439742540221680511533183),(1169,1116971880478941276),(1170,68726724927508),(1171,508963939007643716),(1172,4612172464368527114300),(1173,851279847053607069),(1174,1122324),(1175,8560050449808729014292),(1176,11275468809),(1178,69825297104947),(1179,16711590056),(1180,53332622745609),(1181,314470321470415540720478142508),(1182,77380440041898040045920390),(1183,1067457028019355804),(1184,163845),(1185,92366560829527),(1186,9261310487120478986302),(1187,1139536611148849264),(1188,131952670416990),(1189,83018967040070),(1191,1044961022799282309),(1192,138004615635100),(1193,3556835333),(1194,5192923329041010022363993788924061),(1195,62870636653085369849487502),(1196,563003283762225181),(1197,563000534983155732),(1198,68725986730013),(1199,756690507694612574),(1200,72845455256526777146785932),(1201,68727664844845),(1202,16913473660),(1203,68727664902197),(1204,9003056068993060806820),(1205,134154513055765),(1206,92365487071319),(1207,117659019255903),(1208,8302007728900203405472),(1209,9224480056518695641235),(1210,8389001245),(1211,486445941139071012),(1212,9445818464106941358256),(1213,4058752127208035762198),(1214,508963937195270152),(1215,8892267488468502978696),(1216,572024230469492830),(1217,1121523316177813670),(1218,74357239914028594649227462),(1219,9076811514592278274246),(1220,9150553435095270719608),(1221,131957435981998),(1222,572019281995628561),(1223,468430992404308006),(1224,14966988897),(1225,4686026999605779816518),(1226,563017031214735420),(1227,9076870067985174544455),(1228,8781474434586324025489),(1229,56631157776406),(1230,73752223295593263903031332),(1231,76470978332271153312407700),(1232,56630687973398),(1233,4612194982366663966773),(1234,108308875313160),(1235,62129386848273),(1236,8781690634858913120422),(1238,981897982156251301),(1239,495453140528324646),(1241,1080990369707925609),(1242,495453140528439334),(1243,1121522765952377038),(1244,98966516506685),(1245,72846082459336082153635976),(1246,72544293960492768682025108),(1247,56631627538470),(1248,9076870068535266418886),(1249,138550680191037),(1250,9445872506202756776100),(1251,604183655728356383366185123981),(1252,9445818456959444779215),(1253,109408386842632),(1254,1026919679208005684),(1255,1135032458745421929),(1256,887268507200036962),(1257,712711),(1258,134154512662597),(1259,633901773527669405504108732564),(1260,594281042772673979322696278176),(1261,8389492795),(1262,37782916828106975730901013),(1263,508963939007627272),(1264,172882219891470141419934466895528312627220),(1265,4685972948162437439538),(1266,4169459613798752714829),(1267,9261373529272213880982),(1268,1946222597),(1269,572018182081609791),(1270,139102919516317),(1271,968371786755506323),(1272,118209647976595),(1273,9445872475962495828130),(1274,1139529467074879645),(1275,1117015317564457080),(1276,454892702778163205),(1277,572019282063188035),(1278,1153060606586691772),(1279,119860593524862),(1280,779215654804922503),(1281,62129588469840),(1282,5839044627),(1283,4169450606599095320655),(1284,1135032458544029763),(1285,16912310332),(1286,572025879736918076),(1287,8412661156899544367261),(1288,8389484636),(1289,68725651243067),(1290,68725651234845),(1291,1117010915222388856),(1292,69827176046639),(1293,69825296998447),(1294,1220616),(1295,74962403673991226116571284),(1296,307042983687519092713074475052),(1297,6912925715),(1298,109408386940936),(1299,277331515939669825596911108140),(1300,13429788193594314162225),(1301,58830852235300),(1302,8389361709),(1303,8389361723),(1304,495453140528414807),(1305,468430992672219143),(1306,468430992873758767),(1307,60480052568151),(1308,468430992672825423),(1309,486445941273698372),(1310,119687567288490562035482690),(1311,20605184100368234123130393486312914948),(1312,73749935701164241816518726),(1313,37480832969660160073408558),(1314,8523702366),(1315,8523595835),(1316,468429893161197645),(1317,14610379803865089933340),(1318,468430992873545735),(1319,134154848600212),(1320,544997684701659216),(1321,69827176439887),(1322,8523849787),(1323,468427692862652424),(1324,19949194611138482535448580),(1325,108312969494662),(1326,57181114761233),(1327,42041784859018776249258642278146351254),(1328,1026940575633997924),(1329,134154848206917),(1330,74357461157846294518218887),(1331,1153060609002479789),(1333,9076766462650871070886),(1334,14610325770565971460142),(1335,58830852235332),(1336,69826370846779),(1337,8892262985418631422092),(1338,2271899778577775274351287710793772),(1339,8523218991),(1340,8892375605650314944687),(1341,981902380337037398),(1342,9076622340864584368188),(1343,614085362838499057492575682680),(1344,2576128491365168170659189658861612),(1345,76473561164678446676459677),(1346,468429891281420293),(1347,123314344765348847867699266),(1350,69826572509201),(1351,7674552679528794259592),(1352,161631296610313),(1353,108308875231240),(1354,51682885648403),(1355,1026940575633998021),(1356,122408425186410819356295234),(1357,119688342092277903713206338),(1358,1080987069898653895),(1359,68725987065885),(1360,6510329873),(1361,1842020080779714564),(1362,9076798001593969074199),(1363,896315842521899142),(1364,68726725247067),(1365,14966071376),(1366,572025879736934462),(1367,10847153946333888954374),(1368,7564011834922329342097),(1369,8892267488468502978700),(1370,6493974569610130817159),(1371,131957436063918),(1372,57181114851396),(1373,15302303844),(1374,180231),(1375,68726724976693),(1376,9002857884217955877021),(1377,468430992873865263),(1378,563007134804754509),(1379,130307430326404),(1380,6979977283),(1381,1040457421293019305),(1382,8854932610720404930640),(1383,468430991464718404),(1385,468430992672694351),(1386,14462814868921438027822),(1387,4026900497),(1388,88255422209552704338296836),(1389,1121515068565520532),(1390,9335178535360469500129),(1391,1153060609606951141),(1392,563012082607030325),(1394,1067410293070250052),(1395,74357424381469331744276614),(1396,4649011904371877331020),(1397,62129319985231),(1398,126455112474729),(1399,62870636653085369849487496),(1400,134155117035668),(1401,73753367372096930460377261),(1402,131952670613609),(1403,62129185644621),(1404,9003096605238333579428),(1405,1121526065091354820),(1406,100616589467780),(1407,1108004270018969750),(1408,99517077823622),(1409,9187519006128649724039),(1410,1121527164602982497),(1411,9335169517164286328980),(1412,262471701406067351385574752260),(1413,134154915823685),(1414,134155519844500),(1415,62129386864657),(1416,131956697145449),(1417,508966138433806372),(1418,68727060832333),(1419,132506252353603),(1420,75566940623003906559590578),(1421,72846599139315178533879943),(1422,3557007382),(1423,69827377520690),(1424,134154915823749),(1425,136903694893189),(1426,8080525186881019019419),(1428,66528037576771),(1429,99516138307731),(1430,1013431976446263441),(1432,8892393605753159688332),(1433,69825498636355),(1434,5839020054),(1435,131956831363177),(1436,8523368657784919343254),(1437,1067452079008948356),(1439,139105000063164),(1441,1099004217589399685),(1443,139103322169477),(1444,163857),(1445,9076770979996205965462),(1446,131951059804241),(1447,9445854496202495418584),(1448,1139547610023608468),(1449,68723033915428),(1450,572025879736934494),(1451,9445854496203099398360),(1452,1153058409308528856),(1453,9076798002144061571207),(1454,69826572509251),(1455,136904097587335),(1456,72846340682231216505757705),(1457,131957436178606),(1458,9076838537839242788999),(1459,9187577559523157352663),(1460,9335137996365948010660),(1461,9076770979996205637767),(1462,1153045214564909213),(1463,73753182904656193364926645),(1464,1153045214162190431),(1465,1153045214162190543),(1466,633901773859782878968665497748),(1467,1139543212782297220),(1468,8560068465856640852101),(1469,74357129229057803783684231),(1470,8389115933),(1471,123709084868675),(1472,123705863200796),(1473,563000534513369133),(1474,134154915315859),(1475,1153045214162182304),(1476,9003051565391419875492),(1477,6979870728),(1478,1153060607324987597),(1479,1013431976446263453),(1480,62129789796369),(1481,1135039063399170237),(1482,6308945987),(1483,123153825849411),(1484,72845344589573134576918664),(1485,77380144848956864486310063),(1487,9445818456959444689056),(1488,9076798003793396162710),(1489,4161183773),(1490,1139543212245655740),(1491,7932955736241568268438),(1492,572010484829134927),(1493,13503584177088541343783),(1494,139102718148804),(1495,98967322140813),(1496,508963937866604583),(1497,468429891953074246),(1498,68727664771117),(1499,544996034964373574),(1501,490949539357368390),(1502,572025879535558743),(1503,74357498236005668575559814),(1504,70126220951341721758015622),(1505,69826371084375),(1506,8302034716959037333646),(1507,2576128491667288936085707345477676),(1508,81917643235364),(1509,138005085454484),(1510,7674633757517434462344),(1511,544991085618315332),(1513,12839492372788973019164),(1514,69825498677335),(1515,15235317908),(1516,6510329933),(1517,756691059061342340),(1518,262463237744553761983627837444),(1519,2109625644048984270390312673910788),(1520,172882053839365383047538598449724981919748),(1521,8855477612800871088297),(1522,1134986279256858705),(1523,596758434119235748101247860910),(1524,9482766000947782787296),(1525,3910970977696532979718),(1526,8855477612801408032937),(1527,508967238012510256),(1528,1008926177124515936),(1529,262470492037476332790507159556),(1530,468427693399597124),(1531,999917878961954963),(1532,1067448230181314708),(1533,262472305979671133941301526556),(1534,549710667369995814319500083332),(1535,4686022496006420889679),(1536,103915929854108),(1538,55528894382125),(1539,8560329705974398263431),(1540,119687567288493311217205314),(1541,906210496653181138926179958844),(1542,115461875736709),(1543,262473815845506918486712311814),(1544,1071983720276615337),(1545,117661570228361),(1547,309519165997544756919495245870),(1548,508966138500743185),(1549,69825901322327),(1550,269899643983874462136911577092),(1551,4827785482278566801817606686490711),(1552,1139548160517439667),(1553,7342691439533838475398),(1554,38387564232378275183910974),(1555,4685981958661636546622),(1556,2150158273491163044394182490865668),(1557,1062977070778040484),(1558,8449424029661579591814),(1559,572013783833829438),(1560,51683154124870),(1561,468429893160902701),(1562,2535563670948496279326199804018734),(1563,32038674276312695781498884),(1564,98410317652004),(1565,126457663250599),(1566,98417364140085),(1567,279808000370424893023302664236),(1568,29139474292756),(1569,69827377856572),(1570,1328598175166021636),(1571,257522661627091300586346299396),(1572,279807395833728110513388732462),(1573,126457663250575),(1574,25994340330651076257693700),(1575,77380587606847829990662348),(1576,55528894341140),(1577,55528894382085),(1578,2150158270771006118239077111218180),(1579,9076820505846399418518),(1580,68723436593188),(1581,572024229798355023),(1582,20856405592772658254225414),(1583,74357498236005667501957255),(1584,123709488234653),(1585,7181320242),(1586,29140078329876),(1587,123315119627687931564097602),(1588,2854839791713403714305885385998703731141746838),(1589,7305658333200229924999),(1590,468418346409451527),(1591,9482765963555997745204),(1592,9445872508951535845545),(1593,1157564204669861984),(1594,9003096605238333579460),(1596,1085494516071653521),(1597,1035947774888738918),(1598,9003096601389706879145),(1599,119860593524904),(1600,10847153946333888954391),(1601,59243416400319521383055493),(1602,68726725247029),(1603,67623992074276),(1604,247607957420766206619247853574),(1605,1819512527668027438),(1606,92369446740029),(1607,468430992873914404),(1608,1153045214564843677),(1610,76473081247587506098249876),(1612,8389115963),(1613,1040457421158785193),(1614,6494042131851214160008),(1615,69217755492009345446109236),(1616,1085469776657326242),(1618,76470978287234057325674641),(1619,105015642783906),(1620,10847153946334090280966),(1621,14462715784781162397702),(1622,626466273170921565791928369300),(1623,68010120926460533521105029),(1624,7583809583),(1625,6641507992001781465140),(1626,1008906931979452512),(1628,368677),(1630,468422195505823751),(1632,490925348289396781),(1633,14905541237437054664757),(1634,9335137992517187395744),(1635,69827176136751),(1636,572019282331631663),(1637,10884056434532395089986),(1638,10773348928149528936452),(1639,824251651749404776),(1640,1116993323036344440),(1641,74357793388417197140197542),(1642,8302034751047723122833),(1643,9335097462319832473769),(1644,136349106503689),(1645,74357830281905344559308966),(1646,9150598490336890331256),(1647,1117016417612955768),(1648,1139543211977072800),(1649,1139548160853319905),(1650,9335137994716478775460),(1651,9445872502350774812829),(1653,4686022496006420889647),(1655,1002799137054100239357063610372),(1657,4169459613796068098093),(1658,8597119579990615269518),(1659,9335137995816191828137),(1660,57179973926929),(1661,4990069519723467428909853051265186),(1662,5838635015),(1663,572025879736918069),(1665,572019281996062807),(1666,16644489269),(1667,1135007721545826428),(1668,76171182140333495109787796),(1670,1040432131183337622),(1672,9445818456959042035872),(1673,986376289861664908),(1674,1121524411662205030),(1675,89162190343223924555874370),(1676,572019281995980887),(1677,837766848812695697),(1678,314468808947960346194156240900),(1679,7583793197),(1680,633901773564567417593462595740),(1681,720662261975318589),(1682,596757225156310956348273868950),(1683,270245116042616837),(1684,9076622340864583630868),(1685,16711491710),(1686,468427692258238472),(1689,76473782494087081736028317),(1690,75869282704328803736100958),(1691,117661570228367),(1694,1117024664285020265),(1696,1139547061609234532),(1697,72543998609917910120161382),(1698,140754468757692),(1699,77380587606848376122130589),(1700,9076622334259930308628),(1701,626467786025373107750727598237),(1702,42540427923887284501318277861337391266),(1704,9445818463007429484711),(1705,1130507972356915350),(1707,314473646016437503046470615084),(1708,5132071149981424160061995609325730),(1709,67102135271651103980306574),(1710,1116978477548412981),(1711,1153060609606852813),(1712,787363113913812902760973451300),(1713,2150158270771006118239079124811820),(1714,77380587633871627583520977),(1716,38387564205351728073662512),(1718,9445746397715132317841),(1719,77380403053821106177941624),(1720,9335174031760842088664),(1721,1842034377115516977),(1722,125355600846953),(1723,1153045214363582624),(1724,75868987556423631027691686),(1725,4949504701725126823706373920293032),(1726,1126021967331868859),(1727,1035953267077488745),(1728,126459139006569),(1731,1035926878462746676),(1732,824241754735673470),(1733,126456051998825),(1734,1035953269560516713),(1735,125355265302633),(1736,1080989265834221673),(1738,131953610137705),(1739,29139474219027),(1740,38387896282777701296357420),(1741,5838635027),(1742,262473816140686350512724017158),(1743,51682885648391),(1744,1819524075560075308),(1745,139102717714579),(1746,1139547611433074913),(1747,9335160514359990354016),(1748,77380144830941916288123055),(1749,118760410488965),(1750,1044961022799708293),(1751,12080971897),(1752,2576128492272010149857897312960521),(1753,572010485298946127),(1755,8523233532201361793186),(1756,1157564208629399648),(1757,69827176570927),(1758,846764701413154949),(1759,8301967182756507205777),(1760,62568921720526574835605640),(1761,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710728,get4 s2710728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f822a2c5270e69 0xd2c182831917ae 0xc145eb47e5869a 0x1041908bc10692) (w 0x1f941de835d0d06 0x37c27847e5880a 0x30a2449c0c30192 0x229e1a6834b060e)) (q (w 0x12a407c80610d01 0x1d3439e88931267 0x31c06180c90e92 0x194418b8bca929b) (w 0xdc4de813300fa 0x55c30188ed133e 0x29bc1a08a50933f 0x12a429d853d1056))) (q (q (w 0x28aa4d5c0610d02 0x224c631882b04b6 0x3244d580f90812 0x3c459a49b18186) (w 0x2c444d88a699716 0x38c09f87049363 0x19c395891501d2 0x54209fc78300ba)) (q (w 0x3e406d8cad042a 0x71c171813f14df 0x2fc4d88783133e 0x11a44ec819f0c26) (w 0x4fe4a6840502ae 0x26ae07c8b351355 0x26ac0788b8b1125 0x10524d5c0c30192)))) (q (q (q (w 0x224c34080f9008e 0x291425480c30192 0x20041ca8a6c9363 0x1ac2536c4151122) (w 0x3434340823f180a 0x7fc53680db01be 0x1e0c24f882f133e 0x3242728a471362)) (q (w 0x2fc5ca8a450186 0x54424e88aa9363 0x2a2668682150bea 0x4fe4a6813f1361) (w 0xa224a6c06109e1 0x16c0918673027e 0x33440848cae827f 0x2241168915029e))) (q (q (w 0xb8c0e381570f0e 0x2841c283fa9363 0x26c4250849d19be 0x12860ab8089045a) (w 0x1284396889310d9 0x1fec42380bf133e 0x214c063874f0f0e 0x12042d983fa8943)) (q (w 0x27645e0832f093a 0x128425c85231596 0x31c3a7840502ae 0x16c09f87d9017e) (w 0x4fe14681230ce6 0x2f0447680e91241 0x10e445585f119b6 0x67c29386030c26))))) (q (q (q (q (w 0x24841688d248943 0x1282490c19f0a4e 0x1d0c3cd876f080a 0x4fc2cf866918e6) (w 0x48c02d80c7017e 0x23b42d88650827f 0x17b42f88cdb09fe 0x32524d8cb070943)) (q (w 0x179c250871902aa 0x123c21c88ab1542 0x12863af86030a4e 0x2fc20285450e76) (w 0x123c3398471018e 0x22d416e8be09517 0xed458483e11786 0x2a2c1464ad188e2))) (q (q (w 0x48e02d8123027e 0x1eda09fc6c70619 0x276408c8117011e 0x19ec0ac81fb0dae) (w 0x19c030871710ea 0x31406087af0f76 0x2a1c1a44a8b8f7e 0x148c2068aa30f6e)) (q (w 0x11d454587e501f2 0x1eec05f840508d2 0x1efc06280c10f5e 0x9642ba8ca68fcb) (w 0x86c24f87e90c96 0x67c28e839d0fca 0x1ce4301875b017e 0x1eb402d87910f7e)))) (q (q (q (w 0x6f212cc1230f82 0x1d8c02e8bd7007a 0x3a407180f91782 0xbc4692821f01b6) (w 0x353456e82a503f2 0x67c69085270b7a 0xd222bac6130eb6 0x15d43c845bd86e2)) (q (w 0x16c05f840504b2 0x96609187ad0c06 0x55c30989d90741 0x4ec2fa8d0c8aeb) (w 0x192c1c183870802 0x21bc24f821b133e 0x10140cf857508d2 0x2fc3c886030eb6))) (q (q (w 0x96409187ad00b6 0xe1e4aa828c8437 0x1d6c20282590436 0x1efa10dc1230f5a) (w 0x15143c8425991aa 0x1eb412cc2590a8b 0x86e091821b0f6a 0x2440fd8585036d)) (q (w 0x9cc06f8aa310ea 0xe743f2849f0f6e 0x1efc3d787bb0a3a 0xfea048c791018a) (w 0xf341e98109152e 0x2245e6814f094e 0x55c02e80670e2e 0x27644cf82e314de)))))) (q (q (q (q (q (w 0x1d6c0cf81570c26 0x4ec52f47e5817e 0xe141c185f5038e 0x127c1fd88ab133e) (w 0x1f94234849d10de 0x180c3ad80bf080a 0x19cc14680910e72 0x48c3e087ad00b6)) (q (w 0x15143d640918436 0x86c048859f18de 0x82c43340918246 0x48e53688910822) (w 0x18ac10dc3e911d5 0x228c14187cc893b 0xc84278449f8a52 0x10543e387d70643))) (q (q (w 0x127c2388735148a 0x224c3eb449f8a52 0x127c14187c70fa6 0x24402d80c30192) (w 0xc5c005893c893f 0x158c19a8bd7073e 0x164c1178cdb0ad2 0x1cec6a387e70ee2)) (q (w 0x199414188770ebe 0x31c30680bf093e 0x2442fc852900b6 0x10dc5ac87ec866b) (w 0x16c05f879b0cce 0x369a24fc3350122 0x183430b849f0a4a 0x1e9224fc3350122)))) (q (q (q (w 0x30c06482f70642 0xc862388415148a 0x13c63ca88930f49 0x29144568ad1092d) (w 0x2914278454588e2 0xcd402d832108e2 0x23cc39b4321893e 0x19dc69a816b034a)) (q (w 0x14941438471018e 0x24424f83210cca 0x33ba190c33500b6 0xa946458dbd10c6) (w 0x1eb219ac155103a 0xc84048827984f2 0xc6c0e186d68123 0x105416f83e115ee))) (q (q (w 0x19ec11186c10822 0x2cd417882eb0012 0xe841528469106a 0x148c004c61313ae) (w 0xc860ad87308387 0xe8c32541c38386 0x12e466b870f1abe 0x221d0c19f0c06)) (q (w 0x1840e183a10642 0x3e43d5840500ce 0xc5c1fd4009904e 0x26c25383d300e2) (w 0x267c1168089179a 0x21c18041c382b6 0x15dc2008a8307d6 0x1e403b8071062e))))) (q (q (q (q (w 0x180c0dc8cf5014a 0x6e63c781c2810f 0x9f40de8c8b1879 0x1b6c1d486d903fe) (w 0x2b2c6088be317da 0x1a040cf81b90a46 0x19c03087ab0e62 0x213c40180f900ba)) (q (w 0x243398613080a 0x31c04880bf0ea6 0x1f7402d80c30192 0x6ec04340098122) (w 0xbac1148227109a 0x126c1528c6905e2 0x55c30187ed13ae 0x335c3878d5e810f))) (q (q (w 0x12044ff80870a46 0x67c2ba8cad090e 0x2a22043c1570f1e 0x267a0dcc61305c6) (w 0x21c65681b917c6 0x1e3c0ab87ab033e 0x2e2c340875310ae 0x215c202885b0a3a)) (q (w 0x1f74413805b017e 0x2406d80df01e2 0x324063809110ae 0xd22004c05b0186) (w 0xe1c144408793aa 0x1d4c6dc878f080a 0x24402d80c70012 0x1c043b6858e8013)))) (q (q (q (w 0x19e434184111202 0x277c5fa8cbd01e2 0x22ac1fd83df060a 0x101428e83c30872) (w 0x123c06180c9017e 0x139442d880310ae 0x6e6004805b0122 0x149c0cf89b112a9)) (q (w 0x1eac3c786130c06 0x2424780c70ea6 0x6e4202805b017e 0x1eaa004c2890122) (w 0x1f7404880090506 0x2443e240098122 0xf84208405b8012 0x554652409188ea))) (q (q (w 0x125c3468a3c8373 0x8a438a41c397b2 0x192c126893e8643 0xe1e6a9827d0c9a) (w 0x31fa1d0c0850139 0x12cc5c3871d07a2 0x126e05f89d48747 0x9f224fc3171759)) (q (w 0x180457c44a7849e 0x15d61f483fc89e3 0x15de30183e907f1 0x163e2b1851f1af5) (w 0x542360c3c50e49 0x2246e081490896 0xc0406c84008897 0xdb400d8011002e))))))) (q (q (q (q (q (q (w 0x1b66301856f0b66 0x192c5918ac707f1 0x31c07d46db8c06 0x179c30c86da8ee3) (w 0x18ac2d946198bc6 0x2b7a36dcadf18e2 0x2bec2c885b30c56 0x57a3f2c563160a)) (q (w 0x17b41fc47e799fa 0x32845cd81d88fd3 0x158c2f5862d19ae 0x4943f3484d8a5a) (w 0x2c923f3c26502ea 0x15ac240844f0532 0x18ac1f48add0c9a 0x28dc42048678c06))) (q (q (w 0x1dec2e285270af6 0xf4456e862d1942 0x20d443389ff0ad2 0x9fc3ee48678c06) (w 0x21de0638b4890df 0x55c0ac87530e62 0x22463e28487198a 0x2a8c3de84431001)) (q (w 0x1c0438387030d5e 0x220418583070b1a 0x12dc18f84c71446 0x20d442788031082) (w 0x171c2a585090a4e 0x7fc11785950b8a 0xf2c1c5859f13e6 0x2246448878f14ce)))) (q (q (q (w 0x127e3018b21093d 0x193414c856b05a5 0x18ac1f4844f15ba 0x213436d42998c06) (w 0x213605a80d88db7 0x226c28085eb16dd 0x1406295856315be 0x2eb2451c5ed093d)) (q (w 0x152c4e848f38bda 0x31fa201c40307f6 0x1c742b485b916e6 0x7b42ce85c48b73) (w 0x127c169835f171a 0x4a42f6862d1802 0x100c2dc864f15ba 0x187425b86030746))) (q (q (w 0x180c21b8d710c32 0x180c21b8d710f3e 0x100e1e58b728747 0x180c6b28b8d1145) (w 0x16e62f18da4893f 0x10dc3018b7516a1 0x193426988f2927b 0xc02269c6030c9e)) (q (w 0x134c2dc436d86da 0x134e21b86030c9a 0x16a2dcca6713e5 0x24fe3cf88f384aa) (w 0x1a7c24b83bb0d5d 0x28dc64083e10b0e 0x25bc18f899b10be 0x10143ca87a10f56))))) (q (q (q (q (w 0x1e6c49f84b70a1a 0x1754607493f8f3a 0xeec22c849892ab 0xce42e888e8933f) (w 0x290c0ee84cf0992 0x7fc44e81b705e2 0xed43698a6713e6 0x291c346899f092e)) (q (w 0x1e843d5896f0e6e 0x101431987950eae 0x1e44452851b0b3e 0x24fe3ce879b127e) (w 0x3674521825b0f09 0x6446a9425b85e2 0x263c16c879301b6 0x25bc3cf86611336))) (q (q (w 0x2bb430f84050f56 0x2b7c30182550b1e 0x9bc200458f9136 0x1712137c603138a) (w 0x1654178821f0ef2 0x1e442dc826f0b66 0x18ac2f685630eae 0x11c444d82a515be)) (q (w 0x163e49f858f0f56 0x9f23bcc23103b1 0x226e16c87cd196a 0x217a2c7c58f0f35) (w 0x193249fc9810b9a 0x1e923f4c6030fd2 0x163e3cd89430b1e 0x2ea46d889e91611)))) (q (q (q (w 0x250e3468bd9092e 0x1e5420287ab12de 0x8408d49b18f42 0xa32010c0c501f6) (w 0x274630b89c584aa 0x189c158885f1231 0xce426749d587c2 0xb0c0f281e913af)) (q (w 0x2ea452387a113aa 0x23a445a82dd092e 0x2f820f2c79d07c2 0x1e843ca8d9d0192) (w 0x5c44eb49d581ba 0x1e4416780d5143e 0x7941788a4313aa 0x167c39b86170c06))) (q (q (w 0x22d416e8bc3148e 0xf8420888e90096 0x2f6424b8ba90dd6 0x1eac5ea89b10f42) (w 0x10144b786330f2a 0x19cc3ce851b0f3a 0x796247858f0c2e 0x163e50789c70265)) (q (w 0x2cfa4e3c6bb08c9 0xc9444049bd937a 0x291442749d58afe 0x27662388db293af) (w 0x234a4efc071062d 0x82c2c549f392de 0x2c2c1a4458b8cba 0x28f642f831f07be)))))) (q (q (q (q (q (w 0xc7c2e88c810829 0x114c24a4a4390be 0x69c11e4a5f88d6 0x217c373879f0a3e) (w 0x123c202843903ae 0x15ec06d8319115e 0xf845e18411081e 0x1eac4ec86eb0f26)) (q (w 0x18cc3d087a50e6e 0x26c45ca81e50c2e 0x79624b849517b2 0x25b40f2859f1291) (w 0x1bac19e8c3083cb 0x276424a849717b2 0x252600b8300867b 0xf8434f86d517a5))) (q (q (w 0x1b5a36ac85f1486 0x17341f086a118b6 0x25b6522885f1486 0x14e24d8ca1b036d) (w 0x1efa29cc22b1132 0x20da44cc7d704fe 0x2b32536c53d146e 0x2b52537c53b0a7a)) (q (w 0x28dc4df86af0412 0x9c1864a6d94da 0x2a42013c34b068a 0x16041a58a491a2e) (w 0xc7c51b89bf096e 0x1b246044a878786 0x12641a28377004e 0xc7c5d98a6c9513)))) (q (q (q (w 0x2a5e03781329517 0x2b362d4837b138d 0x2b4606480c30d05 0x25b2566cacd0931) (w 0x2a1c5444ad597b2 0x13a2543c3c3063e 0x6e2571c5d1080e 0x25b43ee4b0587ee)) (q (w 0x217c43c86d492db 0x1b5624a84970c66 0x1292583c3e30d15 0x2b52252c95302ee) (w 0x1b5636a87c5172a 0x3ec4a980c30a89 0x2f6424b8b951b62 0x20dc3dc884111aa))) (q (q (w 0x32022a2c05b0daa 0x103455180250ece 0x103635380f501f6 0x103406480c30f79) (w 0x2b8c5d584ec881b 0x1c0420685d1080e 0x2a22206c6af06ba 0x11bc238831f1516)) (q (w 0x200c427805b08d6 0x10341dd854508e2 0x11bc238884f1006 0x1514543854508d6) (w 0x14f429f8a30881b 0x11c440187c5081a 0x358c130440d8a8a 0x11c420688408dab))))) (q (q (q (q (w 0x25b2206c05b0a8a 0x10340f2827f17b2 0x5c418288b28a8b 0x19442a58785098e) (w 0x36223b3c4b70c06 0x11c443748b381c6 0x151620681e50a8a 0x15162a28b331005)) (q (w 0x1cec45280d50941 0x185c20287d71286 0x1f443e9840d03ca 0x125c1e187dd0a8a) (w 0x128423887dc8943 0x12860f2840d04fe 0x1034250827f0f8d 0x128628a840d83ca))) (q (q (w 0x10322a2c51d10ad 0xdfc26c4943966e 0x16c6c5496d8702 0x33dc3e74a87881a) (w 0x79425087d10a36 0x10346ca8a87081a 0x2a1e6c0840c8943 0x36a2544c51b0e89)) (q (w 0x16a545c5b9045e 0x33dc02d4b0b84fe 0x2c9e0638d48964b 0xcf2597c5151081) (w 0x15ec6b0433d88e2 0x1f5436185c303ba 0x1b4c1d9821f1436 0x2f6417882eb06ba)))) (q (q (q (w 0xacc52f89d9092e 0x297e2388a451666 0x11c45228b330679 0x18cc6c38b2f14be) (w 0x2a1c2b1840d0a12 0x1f140638c40867b 0x17940d6827c94bf 0x9fc19e4a878be6)) (q (w 0x21aa19ec4a103ca 0xcf420685090e6a 0xcf459281e50942 0x1fbc33f433d83ca) (w 0x37c0bd86950cea 0x99410182410486 0xbac13080f5117a 0x103615980c705e2))) (q (q (w 0x10343f7cd2701f5 0xc02206c2b3018e 0xcf44a14b2581d2 0x7960f284a11616) (w 0x17b44ce433d8f36 0x180c50f876702e2 0x1c52250c4b70c2e 0x171c4cc83b319f2)) (q (w 0x2d2405f84a08ecf 0x8c41788715054a 0x15ec0c88767043e 0x16e418f8a37137e) (w 0x19a43ab879f0f3a 0x2bb419e87931b5e 0x1712118c6170a6a 0x329c6a98595041e)))))))) (q (q (q (q (q (q (q (w 0x299c3ab8afd0b72 0x9bc18a85b30796 0x2e9467185ed0c56 0x1e4c6d782310ac6) (w 0x1b32107c33d0cd2 0xdd435742319546 0x89c34f85110b5a 0xb6c16e8beb0326)) (q (w 0x2f0c2e5804910d2 0x15f4518897b09de 0x1e843d287ab073a 0x83c57a831f0f2a) (w 0x31ec2b784dc841f 0x9be24384810b66 0x9f2107c20f0f3d 0x196c4cd44a181d2))) (q (q (w 0x90c33c4535946e 0x19640c985d70d3e 0xdd451046598a92 0x14d23b3ca3b068a) (w 0x21a625b831f1902 0xa66334849d0531 0x2fac62482270a21 0x27544da8bc3064e)) (q (w 0xb7416d857d0eea 0x26760f288269287 0x1a7c51e80650cf1 0x14d4434865b0eaa) (w 0x101421c8a23146e 0x303a51ec7e30c2e 0x220432e83270b9e 0x2c2e16e82db136a)))) (q (q (q (w 0x1054207875512a9 0x32462844e789ce 0x2b8c193865917d6 0x12dc32d89b51102) (w 0x28f24aac2dd05b6 0x320251ec1e50c06 0xf7c4d08755188a 0xc7c25b801f1642)) (q (w 0x1d9c0ed8ca695c7 0x179c2fa830504fa 0x1d0a3b3c3fd07f6 0x49439082b3066a) (w 0x1d9c05f8b490fce 0x11d40c88ae3196a 0x30bc4df85890b0e 0x10e418f8a23146e))) (q (q (w 0x20743f18617080a 0x2f7219ac7cd0ede 0x1624602875501ba 0x198c5238935117e) (w 0xcd23b3c93518a6 0x7942cf86030c66 0x1f3413f87b5147a 0xcd60f28819133a)) (q (w 0x22443c7886f10cd 0x1f9e10783350cd2 0x21c41f18c051a39 0xde412d44118822) (w 0x322c0ba84cb0f0a 0x102c34085d70faa 0x13b4193841101ba 0x2914585865709ce))))) (q (q (q (q (w 0x96e16e82db096e 0x96a205c65b146d 0x12dc205825b894a 0xd3c5b88b948817) (w 0x167c2058411962e 0x139e52287668817 0x19c5a48bdf01f1 0x175c20480f48caf)) (q (w 0x1fd430f825704ba 0x28d415282a70c9a 0x11d425b82ef05d6 0x19a430184e708ee) (w 0x19a420886330816 0x21a43aa8c448817 0x2a1229aca230a6a 0xc7c29a876780ca))) (q (q (w 0xd2229ac6690822 0x19c5a486570056 0x11a416487170caf 0x28dc61789bf0b12) (w 0x1c62433c4b70ff2 0x11a4164865704fe 0x28dc61789bf0b12 0x19a42088867063e)) (q (w 0x1f9c2058535096e 0x982205c20f066a 0x1aa433c82b10192 0x290c06f85d50d3e) (w 0x14d6511899b10be 0x37c5f582b115ad 0xb244bd84ef0e46 0xc7c29a84690cb6)))) (q (q (q (w 0xb6c41586690822 0x3384530441185ba 0x11a40ab8b9f0532 0x10445d18c2f0e8a) (w 0x102c3e7827f0f6e 0x83c19a86690fce 0xc9c20a43359b02 0xf8c54a440b81be)) (q (w 0x195e13f87cc8823 0x1f9e18f8a23188d 0x2bdc5744867896e 0xc9c205841307c2) (w 0x219a434c1e501be 0x12dc4ea8869094a 0xcd442b83351366 0x21a613f87c490cf))) (q (q (w 0x200c43388718fba 0x96a433c835041e 0x96e25b884312aa 0xc9c0bb84070cb1) (w 0x1dd44da8a2b148a 0x12dc12d857d1286 0x101e4fd87f684b7 0x2ce1f180dd0165)) (q (w 0xc9c388804501f1 0x162451b465981be 0x95c08080b29123 0x1fd4348868104ba) (w 0xbbc17582a71916 0x2e8c42184b7094a 0x11d423b88910cb2 0x101c319825b09ce)))))) (q (q (q (q (q (w 0x340c44c40b39a06 0x2fac4d740b38166 0x26cc41582f1044e 0xb7416d882f0afa) (w 0x940af4101854a 0xb9c113826501f6 0x2cfc05f854b0a22 0x3a46a982dd137a)) (q (w 0xdc43186ed033a 0x20ac20386030202 0x1d140ab87cf105e 0x219c0598819081a) (w 0x79410783351366 0xc9c4bd402585b2 0x94612410181be 0x2cc417857d0202))) (q (q (w 0xcd44d98867041e 0x95e55d87b6804b 0x26cc43380b3004a 0x338a012c20f066a) (w 0x19a42cf89470db6 0x1abc2ab85108167 0x64c5f5869f044e 0xe744bd84ef0092)) (q (w 0xb6c2be8bc3063e 0x15f4518853f05ba 0x97644c825b984e 0x28c40da84b519c9) (w 0x23410e857b1636 0x14b46a5822f05c6 0x2082193c19d080a 0x1cfc65a832704b6)))) (q (q (q (w 0x101421c8da303ae 0x1f343b787e30c2e 0x10343a1882703ca 0x1ed2193c1e5097a) (w 0x14540f283270cae 0x2454234885e864f 0x28c439880db0ba2 0x1e3c18f8b9112f6)) (q (w 0x129612084e2866b 0x8cc03b82d103f9 0xcd439881810ae2 0x1a8c54843359722) (w 0x11ec1de86f30696 0x17441f084ed0de2 0x11ee18f899b1342 0x8a403383c7012d))) (q (q (w 0x24540a887310102 0x2a4a040c78f194e 0x17ac33d84e100ca 0x6042b88d330d5a) (w 0x11a404081c703b6 0x36c06f84a50a6a 0xcd42c0857f08f6 0x213c3c787dd02ae)) (q (w 0x288c42b87531006 0x2cc0f28603063e 0x83c25e840d064e 0x24543954081804a) (w 0x19741588ad708d2 0x36c2e584a517d6 0x25ec518810109de 0x210c511831f080e))))) (q (q (q (q (w 0x7fc0e387d70f06 0x32241588bea812f 0x126c1a44335894a 0x13b419a806101ee) (w 0x17541ef85d10b12 0x266c4d0897b0cb6 0x14d219aca23063e 0x354a23dcc2f05ba)) (q (w 0x644699865f05b2 0x28c427780970b96 0x1f5c3c1831f097a 0x3240b98c64812f) (w 0xc7c27687e717d6 0xc24032834882e7 0xac4645893b0d02 0x196c0b985d31912))) (q (q (w 0x11ec23a80970b12 0xcd406d80df094a 0x96c421874d02ae 0x1034301831f1446) (w 0x2cc0408407097a 0x2061078025064e 0x204438840704b9 0x83c01283270166)) (q (w 0x9419380b3166e 0x2064208025841e 0x2c7416e80df1b39 0x25e5d180c70566) (w 0x11a414c8b9f0c8d 0x180c05f80c90246 0x3384334859f04aa 0xf5c5e6412382ae)))) (q (q (q (w 0x2d2407b872500ba 0x1ddc6a387eb0246 0x48e33481570c06 0x15a463d84810531) (w 0x48c06d8d5315ba 0x351c670819705c6 0x9543bb86030cd2 0x26ac41d412382ae)) (q (w 0x20dc04b87470246 0x79440d87d10fd6 0x944148081041e 0x3dc030820c82e7) (w 0x20ec1ce8173024a 0x20dc04b87470246 0x79440d87d10fd6 0x944148081041e))) (q (q (w 0x28042348914841b 0x2d24092872504e6 0x218c38680e902e6 0x180c10682a5006e) (w 0x20ec1ce81570eee 0x20dc04b87470246 0x79440d87d10fd6 0x944148081041e)) (q (w 0x31440928d1c806f 0x37c06e889313c2 0x1d1c091883b006e 0x1f443f58837012e) (w 0x79440d88290102 0x23a01bc025041e 0x7ec36b8119022e 0x9cc340867b08ea))))))) (q (q (q (q (q (q (w 0x3e401180c100c2 0x17b4507408f81ea 0x1f4204bc157137a 0xdc08bc7b904fe) (w 0x24ca01bc025041e 0x20dc3f580c90186 0x166208cc0b31076 0x8b45e6821d079a)) (q (w 0x48e0cb82e30112 0x36f40ec8a010e19 0x23b43168863024b 0x1c9402e81231a66) (w 0x1ddc08c8b4901ee 0x9ba08cc1570166 0x48c48a81bb036a 0x55c0598777038e))) (q (q (w 0x23b431681248247 0x2d2439281231a66 0x46406d8893115e 0x20ec3bb88370fd6) (w 0x1d1c3e881570166 0x79440d820f081a 0x940408037097a 0xde012820f022e)) (q (w 0xda040c48118f5 0x2cc59b41179b02 0x9440d8037022e 0x13fa01bc1e5041e) (w 0xbaa08bc4fd118a 0xda08cc2db0552 0x195c19e412380b6 0x171a092c12303ca)))) (q (q (q (w 0x2c47c83cb118e 0x2b745eb82a5158e 0x356453c8d4d047a 0x184c3348603080a) (w 0x1c520b9c1a50b26 0x34344cc80db10da 0x2b742dd81bb834a 0x231c0dd41e58b26)) (q (w 0x10040c68a1f054a 0x164c0b981e50bda 0x299c30b86030b72 0x19a43c98247006e) (w 0x5ce3ab8123024a 0xbfa0c6cafd1a19 0x18ac2b485070d8a 0x9ac326864f1a8a))) (q (q (w 0x184c2dc8593034a 0x34406b87930eae 0xdc301866902e6 0x1a020b9c1250246) (w 0x32c20ddc8751282 0x6ec0fd81b705ba 0x1cdc04780df01ba 0x1e743d2839d10a2)) (q (w 0x49a0f2c6170f42 0x6ec3098247034e 0x10407a80dd0f26 0x1e8458087a50e6e) (w 0x48a093c0d5017e 0x4940b987ab03ca 0x5cc0918037024e 0x69c25041738f2a))))) (q (q (q (q (w 0x7540e885b883cb 0x304c13481bc83ab 0x32842c983cb047a 0x74c29385b91516) (w 0x8363348a6703aa 0x540b78bc10ebd 0x35142f184fe841f 0x16e410685930c9a)) (q (w 0x299c0ea81d3041e 0x180c20285270cd2 0x5cc0918125006e 0x83606e81ba83ab) (w 0xe7404781fb01be 0x1f4c3e787d70e76 0xb3c13f825d8f8e 0x1f54658426f854a))) (q (q (w 0x37c06e81bb036e 0x97439d82b7011e 0x1f3c3eb839d012e 0x9bc13f87c70fa6) (w 0x5cc091812510de 0x8340db408f83aa 0x974020809781ea 0x1f1c3e9870b0e76)) (q (w 0x1ac2106c2dd04fe 0x9fc3e387d30376 0x37c06e82b70446 0x3d408c82eb05de) (w 0x46413f873a8233 0x354437820d1132 0x23c05f80d101ae 0x5cc091825503aa)))) (q (q (q (w 0x194426b8270811f 0x75618a84e082e7 0x147c2b18d511af1 0x21d2106c4b919c6) (w 0x7ec694825d93a6 0x1e943098247034a 0x1e5439b87ab0f26 0xdc047820d0f42)) (q (w 0x48c47182cf054a 0x6240ea420d824a 0x1e4c123818c83ab 0x83432481d504df) (w 0x48c25c860311c6 0xc02106c037011e 0x23bc57e897314ca 0x91c0ec862d05c2))) (q (q (w 0x180c3c9826f0c26 0x9be01b808f0972 0x83450f81870312 0x23c09186170c06) (w 0x35c166826e841b 0x1e54093426f8246 0x48c106826f174a 0x1d5c01b808f024a)) (q (w 0x194c10981bc824f 0x8360e981d9009e 0x1f74497825d03f5 0x74c39d87d30fae) (w 0x335c15282c7059e 0x1f1c0c184b90a46 0x92410682fc8427 0x5ca106c5e90496)))))) (q (q (q (q (q (w 0x101413f870f0426 0x83409280b30c06 0x335c09181831936 0x12e4093852311b6) (w 0x24ba0b9c037011e 0x1f7408c82dd012e 0x1f1c39d87d30fae 0xbf402081a104fe)) (q (w 0x5cc05f80d101aa 0x60c64d88db0166 0x49409381230a46 0x10141078037011e) (w 0xdc04781270a46 0x1eaa047c7a7006f 0x4663d28097927e 0x48e115867f0d69))) (q (q (w 0x25bc3d5850f15a9 0x10143cf879d0f2a 0x199c3d341258f36 0x1e7428783a2824f) (w 0x49433480370f4e 0x1e9c30c8da682e7 0x14cc0938037091e 0x1e7c092803702e6)) (q (w 0x49449b808e824b 0x49e63c81b8824b 0x23c092893700b5 0x4960e681d8811f) (w 0x1e820b9c51d1085 0xf0c53741cd84fe 0xa0c3d0420d9086 0x259a109c7d3041f)))) (q (q (q (w 0x1092125c53b0a82 0x211a12ec3e70862 0x16444e0420f841e 0x9ce2ef842484df) (w 0xa663e9882d1019 0x67c6678515106d 0x203424282988553 0x14fc29e8bb68533)) (q (w 0x24840b9820c8613 0x212c3a48309106e 0x10bc4b388790632 0x8fc2f085f50bae) (w 0x1df429d82a9174e 0x197c16c86150a7e 0x3b4234853d0a82 0x1eec3d0881d13ae))) (q (q (w 0x213c4068299039a 0x19943f241738fa6 0x1f4c0b9820e839b 0x83e60b863c82e7) (w 0x12b214cc54b12cd 0x121c66a42a98902 0xcd61bc855c864f 0xcf6569838f1111)) (q (w 0x230a1bcc23703b1 0x1c741ee43a388b6 0x564255836306ce 0x2d6c19b447b895e) (w 0x128613d84fe8937 0x138e07c8aa50695 0x98402180651899 0x31c273c0f501f6))))) (q (q (q (q (w 0xb9610c82e48a67 0x14d60b6816f0bed 0x1daa29fc05904f9 0x7cc4784541806e) (w 0x5ac6db455789b6 0x21fa2c0c4b90a0e 0x11fc23d45b98bb2 0x9ce2ec82728b77)) (q (w 0xbf22f4c5e313cd 0x3d22f6c0ef01ce 0x2f1a30cc0f90046 0x1ab2324c2b90556) (w 0xfe232bca2d145e 0x11441ae46598b66 0x11c45ea8bd90d23 0x1afc16f862114a6))) (q (q (w 0x13b216fc6b30d52 0x1d5407c8045008e 0x182c06a8b0c808b 0xbfc18084248d47) (w 0x3e452c80fa8d6b 0x114265830b0682 0x172235fc51b096e 0x2792362c5270cde)) (q (w 0x11c449f43bf877e 0x1bc629084de8db7 0x5c42e7829909b9 0x1bce15a826504c2) (w 0x1c3e0b5816f0a05 0x2d5a38ec0370f65 0x2cec33e47458cd6 0x1d5629585fb09be)))) (q (q (q (w 0x26a23b5c57d0e19 0x1b9a3f2c16f02d6 0x158c278480d8a52 0xf9c301853489e3) (w 0x5ac00a8bbe8a6b 0x10f4207482982de 0xddc1b9482b87c2 0x15342d3802686e7)) (q (w 0x21461bd8bfa906f 0x30aa23cc88308f1 0x2b3a433c16f02d2 0x15bc270486f95a6) (w 0x18042b184e090e3 0x227243cc16f02d2 0xe7c19b487f8726 0x5bc0b489689107))) (q (q (w 0x1c2a444c4db0af2 0x5400788918506 0x196c3c748998032 0x1df43b2881e915f) (w 0x16a4113837b0f1e 0x234c1e188af17de 0x3c3fe851d1202 0x227240fc0150032)) (q (w 0x326422b8639140e 0x10f4175877d0eca 0x18e61778223044e 0x1814138827f0199) (w 0x1b4c64581b70eb6 0x5a400a800f02da 0x336152877d0eca 0x1e3a457c4730f1d))))))))) (q (q (q (q (q (q (q (q (w 0xc642bd87e50ed6 0x33422c8373159a 0x1e2c01b8709115e 0xbbc11187570c72) (w 0xbac4698901087a 0x5400780190a3a 0x3361e1877d0eca 0x18e638582830dcd)) (q (w 0x1dae00a800f0032 0x1c3a066c0cd0f0e 0x73c0b787591316 0x642cf880d0c1a) (w 0x1c3e3bb8015001e 0x5b400c8a6b0e15 0xb640b58015001e 0x334387881e8eef))) (q (q (w 0x1c3c36d878e8e1f 0x1c2430787768e1f 0x5400c800f0e1e 0x2222066c0cd103e) (w 0x5be0b781690392 0x9c20e4c9a5149d 0x2aa200ec75b003a 0x9fc385470f88a2)) (q (w 0x1f9616c89088efb 0x5de0bb897713f1 0xa9415a82bb0039 0x760b4801502da) (w 0x4a43278ac70fd1 0x1fb424f80d90966 0x64007877c82db 0x3642406c757002a)))) (q (q (q (w 0x1b9a0b7c50902de 0x54385481f84fe 0x367a444c00f0032 0x118434083e108ea) (w 0x1b7406480c70186 0x1d5c12d8d42915f 0x22240e7860702de 0x18844ca87730b3e)) (q (w 0x1e2c15a87650f1e 0x1ff44068763006e 0x5400c800f0ed6 0x73e218816c82df) (w 0x1dbc242882d1111 0x3c0b78709019a 0x2452066c0150032 0x584217416f81da))) (q (q (w 0x2fc4066830105fe 0xdac076842f090a 0xc041b0836505fe 0x5863858615019a) (w 0x140c27e82170b35 0x96e2198ada842f 0xfe23b2c77f14c1 0x182c1fc476b8862)) (q (w 0x1dce2fe83f88edf 0x108c15e8175190d 0x1dce21b877282eb 0x259a204c409092d) (w 0x173c0b889950eca 0x1d9615a826104ca 0x1d923bfc57d1461 0xbf41818401017e))))) (q (q (q (q (w 0x29ec01b86f50602 0xdac1b0836502c2 0x1d9631c87fd019a 0xabc1608ceb1139) (w 0x1b9a157c45d08aa 0x1d943bec7630efa 0x30fc3a5840a8ecb 0x12dc3b383070fce)) (q (w 0x2afc18f8a3b146e 0x67c29b480d8a9a 0x103a29bc50709fa 0x259a416c3e10e96) (w 0xedc111889d0c46 0x15ec2d485ab077a 0x1c2c406870d0a6e 0x1bb42a68175157e))) (q (q (w 0x176430586070ec6 0x1b8c181859f0eca 0x1bd428e82ff05e6 0xd940b08a7b006e) (w 0x1ff4066836b06c2 0x120c5ad41758c72 0x16ae23f8b5a8a6f 0x6a2e6c5cd0825)) (q (w 0x12e419585f7089a 0x3e462e80fa8ecb 0x137c28f8b92901b 0xc540c481d5143e) (w 0x1382444c4b904fe 0xa7a45fc26912a2 0x2bc2461cb2b07d6 0xb0431e48c58c16)))) (q (q (q (w 0x2652463c6b3182e 0x188447a8bff055e 0x30c33c42af8a9a 0x12dc2a482ec8cf3) (w 0x1fd40ee8c3685db 0xbb417882eb052a 0x1e25b8003000e 0xe1498003186d)) (q (w 0xa5625b85491585 0xb0c00186370991 0x1c1498c33052a 0x2ac2eb8c63088a) (w 0xe25b80f50186 0x1e1e683d313fd 0x2ae21b893d0fd9 0xa4e03280610fcd))) (q (q (w 0xeec161c4570931 0x9be195826e85db 0x1116398890f0ea5 0x26a31bc03d1b55) (w 0x13621d2c0a5074a 0x11bc20a47e78aca 0x39407586f88fdb 0xf401c825a8feb)) (q (w 0x34ac3d5425b87ce 0x16ca490c85b121f 0x6143d5492f8916 0x12e460387aa9267) (w 0x1be249ac509165e 0x24d649a87ab030a 0x67c0ec829d174d 0x39c53c824f12e6)))))) (q (q (q (q (q (w 0x60c3d549418c22 0x17dc22489fe9287 0x1da4268830f065a 0x181c1f383f916b6) (w 0xad43e249478c2a 0x339c5f48a8292a3 0x60433d86ad03fe 0x22f407d87ab00ca)) (q (w 0x36402089470862 0x200c427878f0df2 0x90412186070c2e 0xe43ee895110ba) (w 0x1f141328263047e 0x1d4a4a3c171017e 0x9944a380cf0566 0x24840b889430f8a))) (q (q (w 0xeb42124943817e 0x215a4a3c61109fa 0x8e43d5495191a6 0x16fe33785be92ab) (w 0x25a61d483ad084d 0x16fe39883cf0b7d 0x227e4a18607113d 0x18403280a70cf5)) (q (w 0x10ec0538bf292ef 0x18403283b50776 0xd241a289ad0df2 0x10bc18c832b0662) (w 0xc14401884f0c22 0x18543ee499d807a 0xc141a48319085e 0x10ec66549a587ce)))) (q (q (q (w 0x13bc4d681ff0326 0x170c2bd83a91172 0xf0c1dd88570472 0xc641a283b3076a) (w 0x213c3ee8615085e 0x1eac42083051006 0x1cc426b89a500c2 0xc3c4ce830514ba)) (q (w 0xf9c44f8431104e 0x99c12f87c4933b 0x172432285f7047e 0x254424b821f0766) (w 0x19160b882a505e2 0x1914328862b125d 0x10c4413860707ce 0x106423484d709a2))) (q (q (w 0xeb42df4645913e 0x16fc24489ac8b7f 0x297426b861712a2 0x19144138469060a) (w 0xc3c2188921133a 0x17bc05e45bf913e 0x6044a087dc8c8b 0x2cbc2a289350f56)) (q (w 0x181c3c784d10b7e 0x12407c44d19242 0x134452745bf80c2 0x293a268c9430c0e) (w 0x250c30384d109aa 0x134449987f489a3 0x15602a81a889a3 0x6a6308832b1309))))) (q (q (q (q (w 0x223a26acc8f1081 0xff41f3889f8bb2 0x2a7c3a9492f87ce 0x217423481f10272) (w 0x180c1c28429031e 0xff418b85d90c16 0xf41f3892f104e 0x21046bf8c8e8273)) (q (w 0xf43fa8138925f 0x27c09e80a48273 0x2c9c52e8444827b 0x9fc3e2818f03e2) (w 0x20d40b884d5033e 0x1f7430a803d060a 0x21ac18b8827070a 0x4e601e81390862))) (q (q (w 0x2e8a0c7c92f1069 0x1d4c0cf8ba705b2 0x1f1406780b90fba 0x10ac1988aa70df2) (w 0x5c43c7818f0c22 0xfdc01e830507ce 0x248426887ab0272 0x99209cc03d0fea)) (q (w 0x1f12222c0bf056a 0xfec0b8844504da 0x2eb442e44d58272 0x135609c83e709aa) (w 0x21743fac6030801 0x98c12f80bf056a 0x2abc353876c925f 0xd0419d8499092e)))) (q (q (q (w 0x2a407049339472 0xc2c49980fb01f2 0x63c25b8785008a 0x63e41a88031082) (w 0xcec19c8aab09c5 0x25543fa86c48673 0xf141e1873110ae 0x3ec1a580bf0766)) (q (w 0x292a362c8270c2e 0x99412182b50cf6 0x9fc3e28a5f125e 0x5c41f3880301e2) (w 0x10f4030830b060e 0x20d41a084970932 0x209c26887ab0272 0xbc23fac4d50862))) (q (q (w 0x156c3408241123e 0x30c49782b51212 0x182c30187c510ba 0x1fd407a80bf0802) (w 0x213c2a586c500c2 0x5c4202818f1006 0x20d430a83390616 0x21ac26a8431104e)) (q (w 0x248426887ab0272 0x174c26484cb07ce 0x5c413f87c5125e 0x4e4435883507ce) (w 0x4e649084d10f56 0x7a40c7c1e305e1 0x4e609c87dc83d3 0x1db219cc4b90f91))))))) (q (q (q (q (q (q (w 0x17c11544cb8d66 0x1aa434086b701be 0xbc417582030d62 0x90413280c909a3) (w 0x1eac43482b50486 0x21740b88803109e 0x15342ad8817006e 0x4e440b803710ba)) (q (w 0x71226ac7dd1242 0x7a417882eb0406 0x60c3e282b50482 0x213c26a88350f56) (w 0x4e440b803710ba 0x9fc3d544d59242 0x13544b387c50d8b 0x205c01b885d0b9e))) (q (q (w 0x13563ee89210272 0x2d4c3e286c50fb9 0xdc42e817109aa 0x4e64908139102e) (w 0x1356095890b0265 0x5b21b8c3710619 0x241c29885290fe6 0x2d1c14482870cce)) (q (w 0x5b430a888e82db 0x11fc5d0416d87ce 0xf2c33584aa8d8b 0x17ec25c86f08fe7) (w 0x1fd624485b28de3 0x992434c3151905 0x3502447c1df03ba 0x12145fe490b8bf2)))) (q (q (q (w 0x1cdc13f89c2923f 0x16ba490c6331372 0x1672497c3d3079a 0x39435a493394e6) (w 0x36232ac65501d6 0x3b414349358016 0xf2c1e885ae850f 0x73c067884c9283)) (q (w 0x199c5a3816d0156 0x1214257416d886a 0x250e2428b6c839f 0x154428881dd1625) (w 0x254619887688aa3 0x16ba4aac50b1475 0x181c32c49858212 0x1b1405a83fc933b))) (q (q (w 0x301c46d8763133a 0x12e40d486070f22 0x10c46c389cd0c22 0x17da4d2c50907ce) (w 0x2d405c84290892 0x184430383e707fa 0x184413749a98972 0x16cc2b28c7484df)) (q (w 0x26a413785af1357 0x1efc60388db0ec6 0x361c28e84b90f22 0x26ce4e686070a12) (w 0x12240878645089d 0x19161f383f70b66 0x116c20080cf0e71 0x1f0c2a586210c76))))) (q (q (q (q (w 0x21f6303887d09b2 0x145428d83e70c8a 0x236c3b180e504de 0x1efc3c88509180e) (w 0x27346c384b90a3a 0x1ed24d9c7c51366 0x32ca4d2c9b3134a 0x1b142d583fd1642)) (q (w 0x181c1f381a9133a 0x74412949b38c22 0x141c3b485f70b36 0x2dac5ad83310892) (w 0x1e42129c61107ce 0xc541ff80391712 0xf9c4d482530ec6 0x1e42129c4b90c0e))) (q (q (w 0x94c32c43ff8a46 0x251a129c60707ce 0xf9c129832b07fe 0x66c5b142538972) (w 0x184420b850309fa 0x16ba1ffc5230972 0x9c128836f122e 0x19d427f86c703a6)) (q (w 0x294403280610af6 0x12f44d287af0696 0xc6405387bf0786 0x13642a58b890302) (w 0x1844217832b0c8a 0x1ed41ff80e507ce 0x301c46d87630862 0x148c30384b904a6)))) (q (q (q (w 0x39432241d38f22 0x12f421887b510fa 0x1f14137859f09ca 0x301c46d876307ce) (w 0x94e25c81d30a3e 0x26a43da85b310f9 0x139425e82531366 0xf9c3e2826f0b3e)) (q (w 0x147c60388db0ec6 0x74e3c884b903a6 0x94e0768615085d 0xffe03280610cf5) (w 0x1092322c0850295 0x1096307843307ce 0x196632885b10c99 0x1da6244848b0b5d))) (q (q (w 0x2faa43ec0e50ec5 0x147c137404d809a 0x162e2c5866084df 0xed432e83950689) (w 0x5540b7439588e6 0x7a465c84ce82df 0x26ce1988b388cbb 0x5541d080690f21)) (q (w 0x1c5c1c2837f01b2 0x176455083f907fa 0x109c21584690ed2 0xf9c005801301d6) (w 0xc144e5842a937b 0xf9c1fe83fb0bb2 0x20160698804937f 0x2d7c0b380b505fd)))))) (q (q (q (q (q (w 0x3ac4d94425884a 0x21f6075887c9383 0x1efa4e5c10d13dd 0x4f43c883c30472) (w 0x26fc18c805d068a 0x297438b887d0856 0x17641bf83850622 0xff43da83fb060a)) (q (w 0x12143b489a507ce 0x1eb24dfc2790f82 0xff42ec842901da 0x30d24dfc9bf07ce) (w 0x1984446820b0c52 0x7a43ea46298c42 0x114436986290c7a 0x10a42348661092a))) (q (q (w 0x1eec3d787ad0c2a 0x1ed4310836f07ce 0x275e3da862114a6 0x26f40aa80510741) (w 0x4f24dec9bf100a 0x234c3df8239125a 0x4c5fe879108d2 0x297438b89bd01b2)) (q (w 0x2c84182837f070a 0x275c3e1860307f2 0x26941f3875b0f6a 0x26fc05f82790f82) (w 0x4c48f413d86be 0xd7c3ad803b01b2 0x227c1fc403b822a 0xf9c09e89bf0076)))) (q (q (q (w 0x1c5c4978c608077 0xd8c09e80bf1692 0xee4df803b0e72 0x36c09ec0bf01e9) (w 0x16ba01dc9bf0076 0x4c49a489f91d6 0x10a430a87ac923f 0x2fc07a80db07ce)) (q (w 0x308c227492d937e 0x1da4496492f87f2 0x94c3d6403b8076 0x24b249ac3e7125b) (w 0x26941f383450632 0x26f601d84330f82 0x2f3405282a503dd 0x1efc3398a9d03f6))) (q (q (w 0x6f24dfc75b0f76 0x220c4ebc527033e 0x26fe4df8239014a 0x346c04f89d71539) (w 0x16bc45b8111026a 0x26fc65487b90656 0x247c06c80330072 0x1eb43018253149e)) (q (w 0x1c5c3e1830d014e 0x116c35086c90cf6 0x17403380650676 0x1e440218a9b1532) (w 0x267c07d8499092e 0x1eec3d7811501ea 0x1f044d283e70eb6 0xec21887b50866))))) (q (q (q (q (w 0xfa019c9bd060a 0xe7c49a411182fe 0x344c2d7808b013a 0x19c38b815500ba) (w 0x24d24dfc0330e72 0x52c0828763065a 0x1c443e81550116 0x113a4f0c0670e2e)) (q (w 0x16bc0848a4f0bb6 0xc141f389bf13c2 0x26f60198739137a 0x21419689850295) (w 0x26f4402893501d6 0x1ce4033871702aa 0xb92019c0fb0066 0x52c0a883b1020e))) (q (q (w 0x55430a8421083a 0x17404e42e58116 0x36c43e80f700e2 0x2acc1bc43b182aa) (w 0xcb43b18071005e 0x52c2178105020e 0x1d6c04582e50762 0xde60aa803b07ce)) (q (w 0xec60aa83b10295 0x20140ec80771a25 0x18bc1d880850112 0xde42d7810911d6) (w 0xecc1f3875b02aa 0xf1438b83c30f7e 0xec21887b50066 0xcdc01a89d686f3)))) (q (q (q (w 0x28c042808b0ec6 0x349201ac239014a 0xec60cf852716f2 0x2140458763066e) (w 0x286c17744218eb6 0x124415b81b70faa 0x27c037811d0236 0x2b43d682530842)) (q (w 0x19411c867b014e 0x1e4406d804300ba 0x3d407d86d70da6 0x1ebc1bc87390d1a) (w 0xeec1d983e70f76 0x1c5c1e187bf076a 0x10c43da8033078a 0x77c17740338076))) (q (q (w 0xf9c20f892c80df 0x22c4c2411b8076 0xbaa08ec151029a 0x1eb40b780771a46) (w 0x1ce43ad811d05b2 0x2fc08d886d0e2e 0x1c5c39c81550066 0x2a6c0e1414d90da)) (q (w 0x3044cf867b056f 0x186407c8061029a 0x1ed401987bb0f5e 0x27ba0a6c03b0862) (w 0x1e42087c24f021e 0x16bc08787630762 0x1efc38887b90656 0xd2412983c306e2)))))))) (q (q (q (q (q (w 0x16fc02587ad0696 0x2a6c364867b0082 0xf9c3ad87bb0f5e 0x22b4054811b017e) (w 0x1ed4019814d01e2 0x10cc3e089a50862 0x2a4c527410f8076 0x1f0c33d86030096)) (q (w 0x1eec3d78a9f0386 0x1f0421887b5134a 0x34b21bcc03b0866 0x43c33d87170096) (w 0x1ebc06283791536 0x22b405480bf0f76 0x1ed4019814d01e2 0x10cc3e089a50862))) (q (q (w 0x12c406410f8076 0x10861e28a5d0696 0xed416c88b50dad 0xd2c3448155023a) (w 0x1ebc000804b0196 0x1ce405480f10f76 0x178c172889e823b 0xd241d98319085e)) (q (w 0x1c5c08e880d069a 0x22b408787390842 0xcc08d814d01e2 0x1ed44d283e70f5e) (w 0xec21987c10862 0xc3c35f87b68067 0x17643088a4f0f72 0xd341a48319085e)))) (q (q (q (w 0x1ebc52c880d0052 0x1f044d280bf07ce 0x36c019803b0866 0x2fe41c4410f81e2) (w 0x5540b783b3060a 0x12c3d6834b0692 0x2fc3ad80f1021e 0xec21987c1134a)) (q (w 0x43e019873900f2 0x4440ec411b957a 0xdfc04280890ec6 0x41c68d80a50136) (w 0x1e43ad81550256 0x8c3458791014e 0x43c08d80f900ba 0x2fc01987af0e72))) (q (q (w 0x23d412284be821f 0x293a088c621142a 0x4443e1811b8c06 0xd242488305061a) (w 0xde40258a990696 0xf9433d806101f2 0x31434682b70d92 0x1ebc05f810f0182)) (q (w 0x1ed44d284050f76 0xec21987c10862 0x3ea087c03306de 0x1eec3d78a9b07fe) (w 0xdbc01d84310f6a 0xffc0e141118066 0x1eec3d78111023b 0xec21887b501f6))))) (q (q (q (q (w 0x1ebc15b4111821e 0x1ed4019836f0f76 0x293a0a6c03b0862 0x1edc3038245861e) (w 0x1ee419b8ca9123e 0xec21987c1134a 0xade18c811506be 0x6dc16c80830285)) (q (w 0x1abc0fd83870d0e 0x1f0c2398a990c06 0x1efc33982af11a6 0x6543db87630762) (w 0x13940e98331033e 0x1a3430a8253056e 0x1a8407a80db0f5a 0x18408880a7029a))) (q (q (w 0x1ebc08a879101f6 0x26941f3875b0f76 0x10cc3e084310f6a 0x24c019836f0076) (w 0x2cc43df4083821e 0x188431e89950a96 0xc4452786030f86 0x4cc08282a50ec6)) (q (w 0x201403c81550256 0x1f040e983310f6e 0x20c39c803b0866 0x346c3c8410f8066) (w 0x55404d814b020e 0x43c19b805300a2 0xd7c01d875b083e 0xcc041873900f2)))) (q (q (q (w 0x298c52e4033926a 0x3ec05f84e30bb2 0xcc38b8067078a 0x10c43da89a507ce) (w 0xce01d84330f82 0xc141a08a1d149d 0x1bac36989b08107 0x22d4177886505d6)) (q (w 0xae40db86ea821f 0x2a1c26c41118da6 0x50e29685b309ba 0x50c3db80830cb9) (w 0x310c3e186030ad2 0x44417881e30f22 0x1efc24584891502 0xb7416c83c30f5a))) (q (q (w 0x1da41b783b5021e 0x269401984690836 0x10cc3e084310f6a 0x20e3d787bb0076) (w 0x15a45598b050711 0x1ce43e1815500f2 0x20c3ad868d08a2 0x1da42348aa10e2e)) (q (w 0xf0c3df83b30066 0x125401d84310f6a 0x11a401d84310f6a 0xcc23484970066) (w 0xce01d84310f6a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2109625644956748708408587106566163),(3,1013429776952729726),(4,1139537711398051893),(6,1040455223477985427),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,134151358357565),(16,32987295203333),(18,1139537157682946135),(19,11953958589105986699334),(23,7674638256168252850309),(25,118209580621876),(26,328066765676327738180347086905349080416308),(27,16979533911),(34,4464580496830585651207),(38,3911029531088892821543),(39,9076843046387410083975),(42,609136625549358428175966994583),(45,139103724535895),(47,1476534279),(55,4161249325),(61,7305671852795540676743),(63,108313439240333),(64,8486515706431924699238),(67,9002956945262849343496),(71,139103523110999),(72,69825095983126),(75,756666866718195799),(85,9445872513350320791700),(89,1139543212245655721),(93,1121523314164293729),(102,1335409),(112,3173137230899041058820),(128,495453140528324615),(139,74357719601440902302318798),(140,1080956276458635351),(141,139102650925204),(142,314468810091798102447963127817),(145,33853833920188962826453008),(146,42540184515161372426549391290252247202),(147,626470506182254210363333705873),(156,1351806),(157,1004389038701052044),(158,1220630),(159,1747451636101980164),(160,68725987041367),(175,2150098844208105591415719610859524),(176,968354193227153521),(177,138554573168781),(178,16711868564),(179,136904097587350),(182,76473745650163272652611764),(183,67103315912816914985099409),(185,876630),(186,80273342496881),(187,3984965149811403816965),(188,1315079681447600132),(189,1315106069726666756),(197,810742502202318980),(198,8523220018653901947012),(199,7315357741),(201,161631296610310),(212,8523409190731657134287),(213,1035923583082487942),(219,1819512527667970077),(220,9334836216703174738065),(221,1823994134915072006),(225,119688342092277903646015517),(226,4649056922773817245740),(228,9002979463260986277896),(230,9335174030110903541857),(231,1153045214162247840),(234,9003074083391570092165),(235,125908578181253),(236,102266259734690),(242,9076838520244908998791),(244,892973),(245,604186074354943536044875063464),(247,77380587606819239265419426),(253,1819524076030214204),(262,131948576833633),(263,2535603291981519605144082547425326),(264,860289795288826018),(265,2039915),(266,9076838540038198648975),(267,74357793388417197140459718),(269,137453853434013),(280,1463717712080592900),(285,131953274978448),(286,1071984270166769830),(290,1099004217589866644),(293,8389484597),(297,999917328870719671),(299,15301640244),(300,69822218401793570960498740),(301,136903627415685),(302,1108009218291196102),(311,1085494519158989007),(313,1103503968993730758),(316,16711581748),(323,118209580957847),(329,3837386691975114670089),(330,57181517684783),(332,130300517498933),(335,9076897086833086128283),(336,14966907031),(340,1013430327178821792),(343,314474553079791146386330239005),(353,68725986951245),(356,1139543211977195665),(367,2535563673064448460007481889112108),(374,8389402701),(377,80273342496835),(382,887298196832829572),(383,896305396087570564),(384,950348591616016516),(385,124804368744580),(388,66527634972742),(390,1459221259950268420),(395,125358017388676),(400,92368641335345),(403,1013428677307007121),(404,98531291680774055686422596),(409,126458200178887),(410,13429734148748914237484),(411,126457663250566),(412,8560329707622524969126),(414,3837386685927398170694),(423,14563614787),(430,15053020595190753755202),(432,923326993851793540),(434,932334193106534532),(436,986391683225854100),(437,986377388634980484),(438,65894242622850078675615876),(440,1459221260285812740),(441,57180846399558),(451,42540427923887282619529677922198847638),(458,4686022491057880162372),(459,38387453479846891496267846),(461,118210654806173),(462,69826572378191),(464,7674566190327542120583),(465,4612194980717128024093),(466,7637744768020833730696),(476,123314603042287727034376258),(479,4169459613798752854093),(480,68725986926609),(484,2271892347914856037619194541916176),(506,125358352932996),(509,14497120404),(511,218257487446025),(513,1153054010859258063),(515,1080933736537448515),(516,436896998181437463),(517,56631157776391),(518,54981420294173),(520,6308945939),(529,563017031214342189),(530,9187478466033005797508),(531,999917878962077846),(534,32988906012701),(543,8523726907),(544,277318517883936931955645480969),(546,81922005311524),(549,4543789646985258791548578461524104),(572,262472306053458114634320543810),(573,9445872500154973249752),(574,311992929939422362203222278210),(582,67707742001203571661652110),(589,609136020754362200886062203079),(590,139103120875677),(591,9445872508401713086673),(592,74357719601440902302064791),(594,3689646084756466712582),(595,9076653868810755031187),(596,1819524076030214197),(605,15436906723),(608,37782953708079925550268453),(613,2211045118801780238390740591689772),(616,2271892345193887405184151401414660),(617,9445872513349582594236),(618,76168968238295280820322444),(622,1062977070777794724),(625,74357129229057796870897672),(627,387345855864545300),(632,1139543212379906212),(636,68727060471825),(640,77380587629368028023267496),(642,563007134804615245),(648,4686017992406793510960),(665,387345855864545309),(666,1139548161188749475),(667,74357239914028594649227399),(668,432889683659175803158294037406260767604752),(671,74356280566225577106915463),(672,139102583545977),(673,554003234286264358),(674,131949852041321),(675,4169459613798215843917),(676,468430992672546863),(679,32989308690452),(680,4686017992406457950253),(683,604186074354943536044874989709),(686,13429734148748914294828),(687,13429788193594314162220),(688,15101255863),(697,73752924623204367514050724),(698,134155117199508),(699,139102919524548),(700,1135039063399170220),(704,609138438938101360918879723692),(709,110621398517234025747955790),(710,13503584177088541343790),(711,604183654879774623630791778452),(716,131957436235982),(717,131957436039342),(718,131407076245678),(725,74357239927539943622721671),(727,981897982156111924),(729,125908712800453),(732,140754468921580),(733,9445872500154771898583),(734,468418896635412488),(735,319495),(742,67625804152854),(756,1130522268155822230),(758,7932987261437885997188),(780,180229),(788,2576175536713586101950408737439805),(792,138555311210682),(795,14496866437),(796,136898996650116),(802,8191075029339883053191),(803,9003038048545895186580),(804,2576175536713622981926657091674158),(807,140754468831420),(809,1071984270166614182),(810,74357461301979627019059332),(811,1783494179029745710),(812,9335178535360469524668),(826,1751936540138848260),(827,70126220757660545743331415),(828,14499438108649581494276),(829,1787965337157812228),(830,9187541525778134745284),(831,1751958533056086060),(832,1823994134176776196),(833,1842008532686258180),(834,7748447747163028619411),(836,3252501),(838,69825498669085),(840,1010196854899879905402200621122),(841,3350811),(843,3219749),(844,3252517),(846,3350821),(848,3252519),(849,123709488013469),(851,3350823),(852,1769972931565568044),(853,14352044320389790793794),(854,1783483730447679532),(855,14499618272979467206722),(856,1819512527466643500),(857,1842030525603495980),(858,609133602681357510002217107588),(860,3350833),(861,12876304794493026664514),(862,1098997070428545181),(864,1035907085978312785),(865,3350847),(866,9076811514592278274198),(868,3252549),(869,3318085),(871,3318087),(873,14942340130748496445506),(874,17614096554156082120646062487361650708),(875,14610298737421724516418),(876,76473302878760408888803484),(877,572019281996030039),(878,3318109),(879,12282208403),(880,9224227824150620070045),(881,80273342496875),(883,92368775725188),(886,1026900988382969956),(888,1121523316177797284),(889,8560320682276428357652),(890,1134987379439861884),(892,80273342496894),(898,1080944183911415920),(900,963850593599782998),(901,100065357119620),(902,1035908187637710950),(903,68726725288027),(904,544992186539229222),(905,657604719426961424),(910,1139528365549494324),(916,170158797678754987868579696304014959689772),(921,544996034964398118),(922,70126220757662195010773079),(927,1008886589873487968),(930,9187577559523090243800),(933,68726725271643),(938,616566985794377865346520776836),(940,9187550532977523703905),(942,9224493560170953719986),(944,8781695141208258961583),(945,810728206269186100),(946,334878395189878547951124107566930805874835),(947,57181383213061),(949,1099002018566652100),(950,15053034108739421585474),(951,118761350267061),(952,3557007368),(953,136904298873028),(954,572019281996062790),(955,135254359957567),(956,8892168410377017901201),(957,9335137996365679403184),(958,80273342496820),(959,4685981958661636636759),(960,68727060865041),(962,544994935452770340),(964,37480722203630075017445425),(966,139103322169492),(971,2150175605558518084890695901233196),(977,4612235519711716900941),(984,1117012568181407864),(990,123616465476733269268643844),(996,8560329705973257527462),(1002,1819524075560099884),(1008,8560329705973257527465),(1010,12818817077),(1011,73753367372096930460573892),(1012,1153060607324881084),(1014,436896997912920086),(1015,32988905766917),(1016,572025878461669447),(1017,9187564039927511056591),(1018,1031446924644434117),(1020,1035926876180766772),(1022,1116972980930379896),(1024,14647138180723541983236),(1026,810734254589788212),(1031,57180980633668),(1039,824258247410106500),(1044,1108013067185864867),(1045,51133398310982),(1046,563009333156831302),(1051,802222928558244485493789605937),(1052,14647106646730057334788),(1058,123315045795675641727402050),(1060,572025877991931983),(1062,810733704968315012),(1064,269902968640626434001976442908),(1071,56631157776466),(1072,463924093772251215),(1073,103364831715475),(1074,69827377741886),(1075,129757943210147),(1076,69217054412140212074381445),(1077,125352782274665),(1078,180241),(1079,468430992672677956),(1080,76473561133181838802059428),(1081,1564732),(1082,1823994134915096582),(1083,3557007377),(1084,1139543212245418147),(1085,981885336094474395),(1087,2150170653798176453410861072367660),(1088,495453140528439366),(1089,126457864577158),(1090,9335174030110970544343),(1091,1153058410315186401),(1092,41875712508991118697611001003181768837),(1093,9335137996365948010692),(1094,69827377872990),(1095,29140346839060),(1096,1121489225746792580),(1097,314470926043992296180009852949),(1098,69827377872958),(1099,139103322169540),(1100,16711491747),(1101,74357202849376718119764031),(1102,262470492037476332793191841836),(1104,59848580340445931772117127),(1105,1139548709736612044),(1106,140754468380829),(1107,144297005587169337887797071298041693143044),(1108,572019281996005438),(1109,139102718148756),(1110,57181114834952),(1111,8214690355266556165292224770646037),(1112,8781695141206178586793),(1113,100615448461438),(1114,69825498669118),(1115,1139532766213980314),(1116,131407076188334),(1117,140754468831411),(1118,3557138452),(1119,621519652645884097418602389660),(1120,7583793169),(1121,74357940935323996776480915),(1122,120409678061716),(1123,556722723944823243670832252445381093605405),(1124,8191210138978240086161),(1125,69827377725500),(1126,100063947489333),(1127,74357940935341590908985522),(1128,562979093835186205),(1129,7584096350),(1130,69826572460119),(1131,13540387581146570522690),(1132,2271904730338006202848682145497134),(1133,1044962122512277637),(1134,1108009218291196054),(1135,125356540371049),(1136,623995533130310267332200071364),(1137,1139514621721690274),(1138,138555176706172),(1139,136903761772630),(1140,572010484829143110),(1141,1126021967331868829),(1142,1139514621251829917),(1143,75566866777478066511241399),(1144,604186074354943536044875022504),(1145,139103723774005),(1146,69827377856604),(1147,76473634987712128990462130),(1148,117661570228358),(1149,9445854497302007029976),(1150,1080989267109322861),(1151,68723033915421),(1152,7584096348),(1153,8301953676907440742550),(1154,108307264618504),(1155,140754200363223),(1156,8389115957),(1157,139104663568484),(1158,8389042224),(1159,2039934),(1160,68727664943149),(1161,75868175800576053846638739),(1162,549700692145365843807141281937),(1163,74357940935341591244529842),(1164,38387896282777701094899756),(1165,1237012),(1166,563017029805252677),(1167,98966516703367),(1168,85770296074268),(1169,1116971880478941276),(1170,68726724927508),(1171,508963939007643716),(1172,4612172464368527114300),(1173,851279847053607069),(1175,41543324325933486137099461942154797190),(1176,11275468809),(1177,596759340739570269703627743372),(1179,16711590056),(1180,53332622745609),(1181,314470321470415540720478142508),(1182,9445872513349582594196),(1183,572019281996005463),(1184,8892344073304956895284),(1185,1153045214162247837),(1186,9261310487120478986302),(1187,574474002033400409435856822470),(1188,65894242622850079749456004),(1189,83018967040070),(1190,314470926043897713438660567044),(1191,1044961022799282309),(1192,1040450275608289415),(1193,3556835333),(1194,508966138433806404),(1195,62870636653085369849487502),(1196,563003283762225181),(1197,563000534983155732),(1198,68725986730013),(1199,756690507694612574),(1200,72845455256526777146785932),(1201,68727664844845),(1202,16913473660),(1203,68727664902197),(1204,1076479072627450006),(1205,134154513055765),(1206,9003056068993060839629),(1207,117659019255903),(1208,8302007728900203405472),(1209,9224480056518695641235),(1210,8389001245),(1211,218262923657225),(1212,9445818464106941358256),(1213,4058752127208035762198),(1214,508963937195270152),(1215,8892267488468502978696),(1216,572024230469492830),(1217,1121523316177813670),(1219,9076811514592278274246),(1220,9150553435095270719608),(1221,131957435981998),(1222,572019281995628561),(1223,468430992404308006),(1224,14966988897),(1225,4686026999605779816518),(1226,563017031214735420),(1227,9076870067985174544455),(1228,8781474434586324025489),(1229,56631157776406),(1230,1031444175932506318),(1231,6510190621),(1232,56630687973398),(1233,4612194982366663966773),(1235,62129386848273),(1236,8523427206779501207699),(1237,73753367367593330296340685),(1238,981897982156251301),(1239,495453140528324646),(1241,8523368657784918950023),(1242,495453140528439334),(1243,1121522765952377038),(1244,98966516506685),(1245,72846082459336082153635976),(1248,1040450275608510599),(1249,138550680191037),(1250,16644374581),(1251,307041169708493860410606764060),(1252,9445818456959444779215),(1253,968376736168444051),(1254,1026919679208005684),(1255,1135032458745421929),(1256,11275280437),(1257,712711),(1258,4169432591651232735311),(1259,72846303851798961763680392),(1260,69825498636367),(1261,8389492795),(1262,37782916828106975730901013),(1263,8412634140247971733645),(1265,4685972948162437439538),(1268,1946222597),(1269,572018182081609791),(1270,139102919516317),(1272,118209647976595),(1273,117659019386977),(1274,1139529467074879645),(1275,1117015317564457080),(1278,1153060606586691772),(1281,62129588469840),(1282,5839044627),(1284,1135032458544029763),(1285,16912310332),(1286,572025879736918076),(1287,8412661156899544367261),(1288,8389484636),(1289,68725651243067),(1291,1117010915222388856),(1292,69827176046639),(1294,1220616),(1295,74962403673991226116571284),(1296,307042983687519092713074475052),(1297,6912925715),(1298,109408386940936),(1299,277331515939669825596911108140),(1300,13429788193594314162225),(1302,8389361709),(1303,8389361723),(1304,495453140528414807),(1305,468430992672219143),(1306,468430992873758767),(1307,60480052568151),(1308,468430992672825423),(1309,486445941273698372),(1311,20605184100368234123130393486312914948),(1312,73749935701164241816518726),(1313,1324115471964553303),(1314,8523702366),(1315,8523595835),(1316,468429893161197645),(1318,468430992873545735),(1319,134154848600212),(1320,544997684701659216),(1321,69827176439887),(1322,8523849787),(1323,468427692862652424),(1325,108312969494662),(1326,57181114761233),(1332,57180443664405),(1333,9076766462650871070886),(1334,38217860739756093822885803305158148162),(1336,69826370846779),(1337,8892262985418631422092),(1338,2271899778577775274351287710793772),(1339,8523218991),(1340,8892375605650314944687),(1342,9076622340864584368188),(1343,614085362838499057492575682680),(1344,2576128491365168170659189658861612),(1345,76473561164678446676459677),(1348,1026906485068472348),(1350,69826572509201),(1351,7674552679528794259592),(1352,161631296610313),(1355,846764701413179405),(1356,122408425186410819356295234),(1357,119688342092277903713206338),(1359,68725987065885),(1360,6510329873),(1361,1842020080779714564),(1363,896315842521899142),(1365,14966071376),(1366,572025879736934462),(1367,10847153946333888954374),(1368,7564011834922329342097),(1369,8892267488468502978700),(1370,6493974569610130817159),(1371,131957436063918),(1372,57181114851396),(1375,68726724976693),(1376,9002857884217955877021),(1378,563007134804754509),(1379,130307430326404),(1380,6979977283),(1381,1040457421293019305),(1384,1842008535035191302),(1387,4026900497),(1388,88255422209552704338296836),(1390,9335178535360469500129),(1391,1153060609606951141),(1392,563012082607030325),(1394,1067410293070250052),(1395,74357424381469331744276614),(1396,4649011904371877331020),(1397,62129319985231),(1398,126455112474729),(1399,62870636653085369849487496),(1401,73753367372096930460377261),(1402,131952670613609),(1404,9003096605238333579428),(1405,1121526065091354820),(1406,100616589467780),(1407,1108004270018969750),(1409,9187519006128649724039),(1411,215426654481617591692678971396),(1412,262471701406067351385574752260),(1415,62129386864657),(1416,131956697145449),(1418,68727060832333),(1420,75566940623003906559590578),(1421,72846599139315178533879943),(1422,3557007382),(1423,69827377520690),(1424,134154915823749),(1425,136903694893189),(1426,7785350246907816067204),(1427,1107986124787589149),(1428,66528037576771),(1429,99516138307731),(1430,1013431976446263441),(1434,5839020054),(1435,131956831363177),(1439,139105000063164),(1441,1099004217589399685),(1443,139103322169477),(1444,163857),(1445,9076770979996205965462),(1446,131951059804241),(1447,9445854496202495418584),(1449,68723033915428),(1450,572025879736934494),(1451,9445854496203099398360),(1452,1153058409308528856),(1454,69826572509251),(1456,72846340682231216505757705),(1458,9076838537839242788999),(1459,9187577559523157352663),(1460,9335137996365948010660),(1467,1139543212782297220),(1469,74357129229057803783684231),(1470,8389115933),(1471,123709084868675),(1472,123705863200796),(1473,563000534513369133),(1474,134154915315859),(1475,1153045214162182304),(1477,6979870728),(1478,1153060607324987597),(1479,1013431976446263453),(1480,62129789796369),(1481,1135039063399170237),(1482,6308945987),(1483,123153825849411),(1484,72845344589573134576918664),(1491,7932955736241568268438),(1493,13503584177088541343783),(1495,98967322140813),(1496,508963937866604583),(1498,68727664771117),(1501,490949539357368390),(1502,572025879535558743),(1504,70126220951341721758015622),(1505,69826371084375),(1506,8302034716959037333646),(1507,2576128491667288936085707345477676),(1508,81917643235364),(1511,544991085618315332),(1514,69825498677335),(1515,15235317908),(1516,6510329933),(1517,756691059061342340),(1518,262463237744553761983627837444),(1521,8855477612800871088297),(1522,1134986279256858705),(1523,596758434119235748101247860910),(1525,3910970977696532979718),(1527,508967238012510256),(1529,262470492037476332790507159556),(1531,999917878961954963),(1532,1067448230181314708),(1533,262472305979671133941301526556),(1535,4686022496006420889679),(1536,103915929854108),(1539,8560329705974398263431),(1540,119687567288493311217205314),(1541,906210496653181138926179958844),(1542,115461875736709),(1544,1071983720276615337),(1545,117661570228361),(1547,309519165997544756919495245870),(1548,508966138500743185),(1549,69825901322327),(1550,269899643983874462136911577092),(1551,4827785482278566801817606686490711),(1552,1139548160517439667),(1558,8449424029661579591814),(1559,572013783833829438),(1561,468429893160902701),(1564,98410317652004),(1565,126457663250599),(1567,279808000370424893023302664236),(1569,69827377856572),(1573,126457663250575),(1575,77380587606847829990662348),(1578,2150158270771006118239077111218180),(1579,9076820505846399418518),(1580,68723436593188),(1581,572024229798355023),(1583,74357498236005667501957255),(1584,123709488234653),(1587,123315119627687931564097602),(1589,7305658333200229924999),(1590,468418346409451527),(1594,9003096605238333579460),(1597,1035947774888738918),(1598,9003096601389706879145),(1599,119860593524904),(1600,10847153946333888954391),(1601,59243416400319521383055493),(1602,68726725247029),(1603,67623992074276),(1605,1819512527668027438),(1606,92369446740029),(1607,468430992873914404),(1608,1153045214564843677),(1614,6494042131851214160008),(1615,69217755492009345446109236),(1619,105015642783906),(1620,10847153946334090280966),(1621,14462715784781162397702),(1626,1008906931979452512),(1632,490925348289396781),(1633,14905541237437054664757),(1635,69827176136751),(1636,572019282331631663),(1638,10773348928149528936452),(1640,1116993323036344440),(1641,74357793388417197140197542),(1643,9335097462319832473769),(1644,136349106503689),(1645,74357830281905344559308966),(1646,9150598490336890331256),(1647,1117016417612955768),(1651,9445872502350774812829),(1657,4169459613796068098093),(1661,4990069519723467428909853051265186),(1662,5838635015),(1663,572025879736918069),(1665,572019281996062807),(1666,16644489269),(1667,1135007721545826428),(1668,76171182140333495109787796),(1672,9445818456959042035872),(1673,986376289861664908),(1674,1121524411662205030),(1676,572019281995980887),(1679,7583793197),(1682,596757225156310956348273868950),(1686,468427692258238472),(1691,117661570228367),(1694,1117024664285020265),(1698,140754468757692),(1699,77380587606848376122130589),(1705,1130507972356915350),(1707,314473646016437503046470615084),(1708,5132071149981424160061995609325730),(1709,67102135271651103980306574),(1710,1116978477548412981),(1711,1153060609606852813),(1716,38387564205351728073662512),(1718,9445746397715132317841),(1719,77380403053821106177941624),(1720,9335174031760842088664),(1721,1842034377115516977),(1722,125355600846953),(1723,1153045214363582624),(1726,1126021967331868859),(1728,126459139006569),(1731,1035926878462746676),(1733,126456051998825),(1734,1035953269560516713),(1735,125355265302633),(1738,131953610137705),(1739,29139474219027),(1740,38387896282777701296357420),(1741,5838635027),(1742,262473816140686350512724017158),(1744,1819524075560075308),(1745,139102717714579),(1750,1044961022799708293),(1757,69827176570927),(1758,846764701413154949),(1759,8301967182756507205777),(1761,1139536614974398628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59201dc6071685 0xf9c2198b23084a 0x43e0ad84ac8107 0x16a2088c0eb16f5) (w 0x166a0a1c54d0a32 0x1145ee414b8432 0x19e20a6c4b7146a 0xe3419e41958192)) (q (w 0xa5c0f6821083a7 0x310c416872883db 0x1394536421191ea 0x103c2e88c80852f) (w 0x1d41c442b7882a 0xd4423140758622 0xdc3ff42e588ce 0xd461f888ce867b))) (q (q (w 0x9f21bcc27b0d09 0x6943b0838d8432 0x39c47c43b18c26 0x1f2427f827d0752) (w 0xfac2fb829d0026 0x182430984b9048e 0x4c06883788027 0x12e430983eb053e)) (q (w 0x34413840138c12 0x7640c384db03f2 0x182412384b9034a 0x52a1bcc0130032) (w 0x76413684db0ace 0x91c05a83b104fa 0xea400980190c12 0x12e41bc84ff0f92)))) (q (q (q (w 0x7e4138426d8c26 0xde6304818709b6 0xde40ec80e30761 0x12e400c801304da) (w 0x18245794013848e 0x16cc3f3801684db 0x9f414e85f707d2 0x91c27d88f900ae)) (q (w 0x29e413681d90c12 0x164430988290972 0x137c4a782fc86f3 0x62456586e687cb) (w 0xde428181a707ca 0x20a425c86090026 0x6241f243798c26 0x13fc27e81a705fe))) (q (q (w 0x20a400986090972 0x5d438243f18c26 0xf94212c1890843 0xec44c544638c12) (w 0x118c0d387c900ae 0x20a400982470972 0xfc41bc83f10c26 0xf940c18c2c86f3)) (q (w 0xf9630484b90026 0x4c1f2800f103d 0x184c1988c5e8027 0x12e41bc801307cb) (w 0x33606687828027 0xd8c14e856f0c61 0xfc61f688f686f3 0x624008831310e1))))) (q (q (q (q (w 0x2e4c27044638c12 0x119e3048269059e 0x4c29185210f4d 0x4242408bc4897f) (w 0x197607182fe89f7 0x61c653827d00ae 0x10e233cc2470312 0x44c1fd814f02b2)) (q (w 0x38c17f831508ce 0xd9c1d5821d0476 0xa8402b88f906be 0x744171827d04d6) (w 0x148c29082470972 0x33427b861309e6 0x197211dc0130a3e 0x15c47c835f1112))) (q (q (w 0x1484123827d04d6 0x238c30484f70c26 0x4c28f80cd0476 0x1ea45be873684d7) (w 0x24ac471826b05b2 0x147c06685230476 0x19e4560423b8026 0x91c1758b7d1242)) (q (w 0x9ae01b87a90c12 0x1841f1838b1839 0x186447c863f0c7a 0x15c2e680f90826) (w 0xb9c13e8c1f01b6 0xdc3d4826b05b2 0x91c25c87950f4e 0x13cc18c85230a42)))) (q (q (q (w 0x4c28f80cd09ee 0x2c1a11dc23b0c26 0x3d4209861900c2 0xb6413e80db01f2) (w 0x1e543d482ef12ea 0xdc18c824704aa 0x184c00984f70a46 0x148c29087a70476)) (q (w 0x4c29187990026 0xde433c84e08477 0x2cac5d38765061e 0x17dc01d82ff01ce) (w 0x8ec19883e7154e 0x91c25c861309ee 0x4c28f80cd0c12 0x914245801a8477))) (q (q (w 0x39c595842f089a 0x91c1f385f70476 0x91630486130972 0x52a0b0c1610e09) (w 0x10bc2838ba7075a 0x9ae30980ef034e 0x912150c0d70075 0x9ac150816101a2)) (q (w 0x147c12384b907ce 0x9c20b0c23b0026 0x9163048187059a 0x7642c081a50719) (w 0x147c06682470c26 0x18c20d2c23b0026 0x230c22681a5048a 0x25cc06882471656)))))) (q (q (q (q (q (w 0x38c25c86130c12 0x18c41b3859a84d7 0xbf40d385070543 0xb2c0fc88bf03aa) (w 0x71c0e5818704e2 0x182412384b90c26 0x8ec009851f019a 0x22240c641f984d6)) (q (w 0x148c0ec863106c6 0x12e412385f7019a 0x148428f86090c26 0x3a41b2418d8026) (w 0x166c138827d0312 0x6340e8829b053a 0x4c28f80cd0a0e 0x91c2fb826b0476))) (q (q (w 0x63630486130972 0x160414d842504e1 0x7e40c684f5034e 0x9ac11d80130a3e) (w 0x184c25c82470bee 0x16cc200418d8c12 0x9142c081d90b2e 0x3340c6862b0c5a)) (q (w 0x17dc11d80130a3e 0x182430984b9048e 0x10e409d8c90831b 0x2e4c0b1838107f6) (w 0x252209dc2d70cda 0x138409d84631b86 0x16cc066860904d2 0x624592413b87d2)))) (q (q (q (w 0x7642cb813b04e2 0x12e43098581034a 0x3342908609048e 0x58411d80130a3e) (w 0x71209dc18d04d6 0x25d45be8223044e 0x310c50587a50e6e 0xa94162854b0f52)) (q (w 0x182425c827109c2 0x7e601b830f051e 0x1e620f2c61303c9 0x584291818903f2) (w 0x9ac12381e50602 0x4c28f80cd031a 0x18240c38572831b 0x12fc653818c83f3))) (q (q (w 0x4c28f80cd0276 0x63625c830f03f2 0x692122c1d10b35 0x69c283824501d2) (w 0x184c0c680d706c2 0x8ec009851f019a 0xc3c0fc835f04d6 0x22543d4418d8972)) (q (w 0xdc3cc41a58f56 0x148c16c87a7034a 0x184c0d385070af6 0x14840b0823b0972) (w 0x58612381e50026 0x9c42b882c70275 0x35c0c481d51112 0x12e40c681610842))))) (q (q (q (q (w 0x148428f8609048e 0x1c52009c26b0026 0x16cc26c413b9692 0x16c3cc41618c0e) (w 0x9f4123828c8313 0xe6421e88d8831b 0x198432f82050b46 0xdec3198a0b05d2)) (q (w 0xad4465862112ce 0x80c1ba889c834b 0x28bc17882eb0c82 0xdec46b41d5945a) (w 0x1884465863d1816 0xe64310863f087a 0x1d6a0fcc89510ca 0x242400e823b8c16))) (q (q (w 0xad411d424585d6 0x2eac440401d803a 0x181c58c423b8e22 0x125c2288796848f) (w 0x13ba134cbd9092a 0x12d44cb426b8326 0x157418583448537 0x14f4369839d0722)) (q (w 0x23d41ba8bba853b 0x31b433d42c786e6 0xf8c44e829d0722 0x223420a840f07c2) (w 0x1acc3568bc70dfe 0x82c446429d8d62 0x41c0a742cb90ca 0xb3643c80cc829f)))) (q (q (q (w 0x236a16bc5f91ae1 0x139401242e78a46 0xba606a8804804b 0x36fa128c2511395) (w 0x199c49e437982b2 0xeb633384d2871b 0x2aa1f1c3ed0b55 0x185453540ab8cce)) (q (w 0x10962fd85008827 0x251a226c0d310d1 0x184432a44638656 0x12fe289877e88cf) (w 0x2452269c5e31ab1 0xc6c3f644e182aa 0x13d65ca880089e7 0x163a27bc0c31b2d))) (q (q (w 0x145c157450181aa 0x141e5088656855f 0x1122b9c5a5106d 0x291431440458a1a) (w 0x75650881d48b03 0x20fa0a6c50d0299 0x7c4099458f8a2a 0x13520f8cbaf09aa)) (q (w 0x13522cbc16317f2 0x152c621407f80fe 0x169615c8ad689ab 0x10822d5c51d10a9) (w 0x42408286198022 0xd7423a858a8c53 0x23d232acc670e0e 0x188460b88c708c2))))))) (q (q (q (q (q (q (w 0x195e35586e506ba 0x23d462182c117f5 0x188c21e863e8583 0x19e60ee84c88cbb) (w 0x19b2327c6690c9d 0x1a165c384ad0796 0x1f42343c0cf1709 0x204257468b8c2a)) (q (w 0x20f43338437170e 0xeb2040c80b006e 0xf2c24f80ab0252 0x204251847b18f6) (w 0x20f421b8667171a 0xc5a040c80b006e 0x4a43f483ad13fa 0x199c04084b301a6))) (q (q (w 0x202c01b883d086e 0x23c68a88868103 0x2ac1c685e70b3e 0x199c21b808107fa) (w 0x202c01b883d0c06 0x1f421c6c4850103 0x31ec1cf842701da 0x2040ab89ed095a)) (q (w 0x120c23f8c7a88f7 0x225a23dc08108f6 0x11ec1c68b8f06fe 0x10c4040438d8102) (w 0xe4c3f84081871a 0xe441c7888c871b 0x93463e81d88723 0x23b459f43938be6)))) (q (q (q (w 0x96012875088f7 0x13ba35fc0370f51 0xd22103c2070416 0x9ca105c34b06e2) (w 0x15843ed43718936 0x1bae2988b668937 0x86447c80570919 0x8564c583a9042a)) (q (w 0x1224217825300a9 0x28ea02ac3ed0c22 0xee4161448d8a1a 0x2114237846b06ba) (w 0x156c6198c428587 0x1c1623882ca8773 0x161c36b86a1056d 0x1f0c3d787bb058e))) (q (q (w 0x13a41f084050e3a 0x1ca628a85d1063e 0x1abc1ff85bd0695 0x16f62c687010e06) (w 0x25d2394c7290f89 0x2a8c07c47398452 0x1ebc3dd82c70caa 0xc1c282834c8cab)) (q (w 0x1d8618d8a568a0b 0xbaa3b2c31107f5 0x8dc3bc47699372 0xdc62ef83708ef3) (w 0x3e21d1c2bb0745 0x274c34145df87fe 0x1e0e1da84968eff 0x1a7c15b446f88de))))) (q (q (q (q (w 0x1e5e0f48c42856f 0x2f6416f84510b02 0x1c145298865092a 0xb7e238862114aa) (w 0xb7a3d6c60715f1 0x1f1216fc7af0f76 0x194c13e425984b2 0x36c3c88527033e)) (q (w 0xe3416c857b082a 0x1f0c3098865111a 0x26e23e4c47700b6 0x15642d78c430436) (w 0x11a43ea86d306de 0x2f0c32f81db0f6e 0x16440ec8393111a 0x9343298cdb0af6))) (q (q (w 0x1d6c2f785e10be6 0x188430987af0f76 0x1f0c0cf85270f92 0x7945e0439380b6) (w 0x13fc2bd865f05b2 0x67c29384050c26 0x5e41bb84cc8b5f 0x1a642ac801f0c76)) (q (w 0x1ab45e380e30ec6 0xb6c16e827d03ca 0x184c3d787bb05b2 0x1952266c62112c6) (w 0x5fc4eb805d139a 0x1f0c3e484e5003e 0x8d413c87c100b6 0x1d9c5f9401f8f7e)))) (q (q (q (w 0x1eec02089cd058e 0x1f0c13c87c10f5e 0x195618c87b700b6 0x7c03f80310069) (w 0xba44a087630802 0x1da40ab88eb0dbe 0x22c418c8a050caa 0x12d4266865f0af6)) (q (w 0x149c2d785eb0be2 0x11d42348393033e 0x1f243db89631232 0x1f0c31084e50f7e) (w 0x17444a5401f80b6 0x197c16c84cd04fa 0x1f8427f83190af6 0x258c48c801f0bba))) (q (q (w 0x188430984e50f6e 0x1f0c0cf85270f92 0x7e3df839300b6 0x188400f84b90b5d) (w 0x1efc1c9805b0f86 0xd603b8960803f 0x7e3da801f0f21 0x1ec18c82c70421)) (q (w 0x1b7c6de876301d2 0x26e4664871702ae 0x26542a68781054a 0x14743da87af0f76) (w 0x9e43e08911073a 0x10fc44e407b8c42 0x15ec0ff82c71786 0x1edc6088be3193e)))))) (q (q (q (q (q (w 0x1eec0cf891100f6 0x14742cf86210f5e 0x7c02d87c3073a 0x9e43e087c504b2) (w 0xcc3d9401f8f22 0xf2200fc7c5003e 0x1c14134407b8722 0x126203fc471148e)) (q (w 0x25d45fd421188b6 0x2f1c1608bb503c6 0xb746c387f9058e 0x22345e1865f08ee) (w 0x1ecc3d787bb087e 0xcc38e87c30c42 0x7c24782790f82 0x1f04394885e84b3))) (q (q (w 0x4543b4427d84f2 0x196c32488cb17f6 0x1fe4163827d08ea 0x123c3d787bb1b0e) (w 0x9e43e0871d0f86 0x161c2c480330f66 0x7e12c801f0f72 0x1c743e182df0f65)) (q (w 0xce13c87c10066 0x7e019801f0f69 0x1262019c4910689 0x96622d82bb03aa) (w 0x13ba00fc01f0f89 0xbbc13ec201040a 0xdd431d42c1840e 0x96216fc4570926)))) (q (q (q (w 0x2bbc0ec42e988d6 0x9e400f82888727 0x18bc63e8cfa803f 0x312a13cc4b90bb6) (w 0xddc48e42898756 0xf8c29b80168793 0x124e313858a88d7 0x9b625c851f04d9)) (q (w 0x2a5a266c6690955 0x2fc4608099054a 0x266114806701f6 0x1082277c34f0ff5) (w 0x264c4c0451f9366 0x34c06784208a6f 0x7ae2da81ea8b5f 0x284a2dac48111d5))) (q (q (w 0x39c21045dd855a 0xafc62140ef81de 0x19563038a4e8c77 0x310c38bc1e704c9) (w 0x2f644e3471d857a 0x1d6e01b880a8e53 0x1e4a3b1c037100d 0x18844b34769850a)) (q (w 0x136c2a587dd0f23 0x335c3ed85fb0302 0xa1400f85210972 0x136c18785788f5f) (w 0x148425c85fb0de2 0xfa45e483fc8f67 0x7c15a81710bf6 0x5823dac7db050a))))) (q (q (q (q (w 0x1f6c31087b50532 0xea43ee8285003e 0x14840d684ff1306 0x58214cc4b90c1a) (w 0x5d44d48da30db2 0xa6402d87cb180e 0x6b44c184ff0752 0xa1429084b90c1a)) (q (w 0x17da0d6c2e70fae 0xf9c0b281750172 0x190c02d87cb180e 0xb9c0d684db0f66) (w 0x148425c85fb0c1a 0x1f5c3d7828516b2 0xfa461c85f68173 0x136c0b0817104f2))) (q (q (w 0xad43ac85b10b22 0x199433587db0f9a 0x1834142801f0172 0x1d7c29084b90bf6) (w 0x62c3d940b996b2 0x166c1d78956835b 0x1e4a13cc1c7156e 0x1da402d40b98172)) (q (w 0x2e421987cb0533 0xebe460871885cf 0x5422fbc4370f99 0x17dc05c46d980ae) (w 0x1da60648c548bef 0x10cc3e58bbd0fb9 0x15ec17387db0172 0x148425c85f70eb2)))) (q (q (q (w 0xfcc48989728173 0xdfc07189ad07ee 0x183426d85c914b6 0x4c14181eb0b22) (w 0x17ec29084b90eb2 0xd461a8801a85cf 0x7641a8831505f9 0x183417385670aca)) (q (w 0x1d642c88a790bf6 0x29f2173c5210972 0xb9c0d38b0300ae 0x4c00f82b50c1a) (w 0x1e4409c42e78c36 0x2bec37883518a96 0xb9e009801f05ce 0x234404d81550e81))) (q (q (w 0xf940278053177a 0x5c409c837f07b6 0x136c2e4855714b6 0x7644c185670cfa) (w 0x8fc127824d04ea 0x123c306861b05ce 0x7ac2c88a790af6 0x148425c87590506)) (q (w 0x13e009801f0bf6 0x183402784331051 0x18c2027c8e50a42 0xfbc3ae84290892) (w 0xf942f68a5b049e 0x72c09c8bbd0f32 0x136c4788169007a 0xa0c5ac85b10cfa)))))))) (q (q (q (q (q (q (q (w 0x17ec30688e5009e 0x12e43ac857b0026 0x12e46d6403d8a42 0x19c45ac404f8a42) (w 0x10820f5c48f007a 0x17ec3068973009e 0xa844b942e78972 0x71c25c85fb0c1a)) (q (w 0xf6e00981ad0396 0xf6c210898b1605 0x4c14181ad038e 0xf429084b90eb2) (w 0xf6e2bc88f0835b 0x85a0f5c43303d5 0x18341af81eb11f2 0x2c01e85210972))) (q (q (w 0xc5447041eb835a 0x17ec29084b903d6 0x1e6201ec1ad007a 0x36b421041ad8506) (w 0x71c478864312e6 0xf941f384630b36 0xa0c2fd8433120e 0x183425c85210026)) (q (w 0xf402d81ac83d7 0x12e43ac81eb0026 0x73405c803d0a42 0x1d7201ec0b9007a) (w 0xf9452d824f07de 0x1e6a0d6c5210972 0x96c0c541cd886a 0x1bc40098afb03ea)))) (q (q (q (w 0x262c0e383da83d7 0x260c195801107e2 0x17ec306827704f6 0x3bc00985210972) (w 0x183407783130942 0x96e0f585210972 0x16cc1f886c50ce1 0x7ac2fd8b5904ea)) (q (w 0x13f419584ff04b6 0x73425c85210c1a 0x71c4c585e884eb 0x17ec26d88f1035a) (w 0x6b600985210972 0xf6c10b81c71315 0x6b41c1879b0cce 0x9d40e68b5912d2))) (q (q (w 0x17ec30681eb04b6 0xf400985210972 0x2c0c17341ad8172 0x71c0e5898b0542) (w 0x17ec33383db039b 0x2d6400985210972 0x201c02d867083d7 0x7ae1c181ea842f)) (q (w 0x199c0f581cd11e1 0x2d6425c85fb042e 0x62a0e6c0130a42 0x4c57d81f5009e) (w 0x199c403404f8de2 0x18c4173418b80b6 0xd7c1b383db0396 0x13fc27e81a711f2))))) (q (q (q (q (w 0x2d640c5804f039a 0x148425c85fb0c1a 0x10dc3cd404f8026 0xf40d6804f0317) (w 0x1d143cd404f8172 0xf42fd804f0316 0x5d201ec0b90506 0x1f3a027cdbd10c6)) (q (w 0x2e600f803d15c2 0x62e06480c30efd 0x13cc1ae81ad81ea 0x115c21987cb039b) (w 0xa1400f80b908a2 0x1f343ed87d30f8e 0x5da05cc2830fae 0xb0a0bbc5190192))) (q (q (w 0x1f2c0bb81eb9546 0x15343e987c70866 0xf43e78285003e 0x2e43ed87cd0fae) (w 0xa1402d40b98506 0x7d654c84a880b7 0xa0c05c805b11cd 0x2aac04140b9886e)) (q (w 0x304c0298a8e842f 0x23042bd823d0e32 0x50c1af837f0342 0x2c8418b838502ea) (w 0x1cec34383c307f2 0x50a12dc7cf0746 0x96c2f887590af6 0x3343ed82b5042e)))) (q (q (q (w 0x2e42fe8285003e 0xf0c01e87cf0a52 0x50e14187cd0fae 0x1f3410bc3c3042d) (w 0x3340a1805b0f96 0x367202dc2830fae 0x33fc3ed40cd99fa 0x17f45a786670fba)) (q (w 0x2e402d8285003e 0x14a414187cf0fae 0x2e63c9805b807a 0x1eaa0a1c2b90d65) (w 0x16c3ce82b5141a 0xa0400f425b807a 0x96e05c825b04eb 0x23c3cc828102d9))) (q (q (w 0x2e401e825b12ca 0x96e02d87a500b6 0x2c8c13bc0ef0a3d 0x16c3d2427b9b46) (w 0xb9e3b088a68543 0xb9c06e80c301e5 0x15340bb83c30a32 0x1b5a079cae108a2)) (q (w 0x30c07883ff09e6 0x5dc0f580f485cf 0x114407982e70a9a 0x243d48ae1162a) (w 0x1e843ca879d0f32 0x7c150805b007a 0x9ea004c0b90502 0x1b9a079c3e70866)))))) (q (q (q (q (q (w 0xbac59182d9094e 0xa1c21589b30176 0x16c30687370566 0xf9c2198281003e) (w 0x2ee05c800901e6 0x9dc06783a30e6d 0xf9c21981651646 0x16c01e879d0f52)) (q (w 0x2e405d80090542 0x2602d825b0f36 0x16e3e682830f35 0x24292866b110d) (w 0x4ca05cc05b0c1a 0xb746ce40bb9256 0x2422079c2b505d6 0x32406186810faa))) (q (q (w 0x3ce4b189d301e6 0x1f3c3e987c70fba 0x1e4c142801f007a 0x5dc31087dc82ef) (w 0x33c54f873a82ef 0x119c1fe870b08d2 0x2c841f389c10ebe 0x5dc3e5843307ce)) (q (w 0x1f6a0bbc0b90bfa 0x1c620f5c1770532 0x7ac473425b9692 0x240bb87db05ae) (w 0x2d5a0f5c28302ef 0x9de00485fd0866 0x5dc0f582810311 0x6260f582770f52)))) (q (q (q (w 0x2d5c21981eb0f31 0xa7213bc0090bfa 0x1e7213dc9190636 0xf43d0879501e6) (w 0x9dc01ec62103d6 0x5dc140801f0312 0x6260f587aa81e7 0xcac11e40f381e6)) (q (w 0x34c17f423d8b22 0x11a454f87370dbe 0x3b40b3842b07fa 0x17f421983e712a2) (w 0x5dc05c860d0eae 0x5dc47281eb0f32 0x2e600480f30cca 0x3cc33281eb0f51))) (q (q (w 0x9d405c803d0012 0x7a004c18902ee 0x197412c403d850a 0xf9c21983f88173) (w 0x4dc09840f38bfa 0x12ca03ec07d0266 0x99c3284131893e 0x4de31583e9048e)) (q (w 0x5de24b843d138d 0x1ea20c4c01106d9 0x5c30c41eb991a 0x1c41ee42478036) (w 0x99e00586290256 0x13fa13bc62708f1 0x62210ac503042a 0xffc4a94189802e))))) (q (q (q (q (w 0xa1648d89b28503 0x2c8422780b705f9 0x1aac09f40b787f2 0xaf4660863c827f) (w 0x17e4333861c850f 0xa861d787d68533 0x1f443e788fd12a9 0x11a404b42d78fae)) (q (w 0x24bc1fe42e78f4a 0xba189c62b0c06 0x24c4696436d8ef2 0x12246be43a38e2a) (w 0x20c4b743af87da 0xf6e3ab849508d2 0x313a1f9cb230dcd 0x28642d6443586c6))) (q (q (w 0x113e36d87a48893 0x7a0d6caa30359 0xc14261839b04c6 0x94c18c8345004e) (w 0x271c31085d707ce 0x11a428e83c30932 0x1b242368473022a 0x1e4c1ff80af0162)) (q (w 0x1e543d08a9b01f6 0x344a057c96f01ea 0x21463f86e701a6 0x29cc052809b07aa) (w 0x1dc05787a5046e 0x29c0aa879302de 0x3ec02e83ff1262 0x2a6c4b784690eae)))) (q (q (q (w 0x35d2057c7a10f2a 0xa2a231caed04de 0x72c1b644678c2e 0x1b7c0aa816f0dce) (w 0x9f40db41cb8eae 0x44a13ec2eb05de 0x1c440e8820b12ee 0x6440d580fd0042)) (q (w 0xb740c68153036e 0x1b5c363827d05b2 0x267c34686ab0da6 0xd9c30b87a10f2a) (w 0x72c39b879f0716 0xcb41cf83ab0746 0x3b412983190656 0x3f61f3848b0c2a))) (q (q (w 0x44e051802f00d9 0x255c04d80511105 0x1b9a04dc28900ee 0x14e20c8cdbd10c6) (w 0xd7446c86c30d72 0x24ac3d4801f08a2 0xed4089808911da 0x1e5446984970766)) (q (w 0x55404987570f42 0x6ae101821f054a 0x1b4c0e5c7970fa9 0x74621e847d138e) (w 0x6ac0e884730f55 0x64415282f105d6 0x1e843ca811502aa 0xc641b983a309ca))))))) (q (q (q (q (q (q (w 0x139a0c8c331080a 0x2a9c00f81ab8566 0x6ac56c41d1817e 0x1b9c2e5803b0f3a) (w 0x1c043d580a70b16 0x1abc51f869d0d06 0x1841e1849106ba 0xd241a28ab900ca)) (q (w 0x1e540e88a4f060a 0xdcc27287570f42 0x114c19884050632 0x1cdc22d87a90c06) (w 0x26440a841918322 0x21402880570146 0xe7c1d581128357 0xb6410f81ab11f2))) (q (q (w 0x103a089c909121a 0xfec1ef83050066 0x7c30580d50d7a 0x116c39b81550226) (w 0x6443cc84390d7e 0x243d383a3091e 0xac06540338632 0x1a241ff834901f6)) (q (w 0x191a065ca051812 0x64601d83111a26 0xf9c3738071181a 0x1e64195833113e2) (w 0x1e5430580d50196 0x12641dd84950f42 0xe8c0aa81150066 0x293a065c01f0632)))) (q (q (q (w 0x6460aa80710322 0x9444bf87790725 0x5543ab86e700da 0x1ea432e81d480db) (w 0x6446de8603054a 0x1e54195833100da 0x1afa036c1550766 0x2f6a089c7990226)) (q (w 0xcc403681ab81a6 0xe8c0aa80cb0226 0x24043d284950632 0x1e9c0198499076a) (w 0xacc299406d8012 0x774267879c8197 0x1f5400983050f12 0x1e4c527846d1532))) (q (q (w 0xbc417580b90f56 0x2e630587a10f2a 0xc1452d89770691 0x287c3d58a4f1536) (w 0xc643d08795054a 0x182c19883bb092a 0x2e400480330932 0xcc4065801f03a2)) (q (w 0x12543ab8795080a 0xed403687370776 0x1afa05cc0330932 0x1cdc05c879905d2) (w 0xed424a879500da 0x243d380330932 0x11f432d827c8067 0x1382036c99f0da6))))) (q (q (q (q (w 0x107c0dc828b038e 0xa341f389f501aa 0xc641d186170eae 0x11a435f87990f52) (w 0x1eac54c827c8173 0x1643c9818d05b2 0x293c20e841f154e 0x185c3ab87a10ede)) (q (w 0x267c18c80330f3e 0x1cdc065801f0c0a 0x2e41f387a90f2a 0x16618286bf0f32) (w 0x1b435282c104d5 0x1843d5846d1532 0x267c02c83491572 0x1e843ca80b90e6e))) (q (q (w 0x1afc18c80330f3e 0x63407e8c3a80b3 0xb643c980db0c2a 0x28fc13e80f50f56) (w 0x1e843ca84530da6 0xcc3cf86170632 0x1e945ec86bf0f32 0x125c1da849511a6)) (q (w 0x2e6030806500b2 0x31fc16c83a7029d 0x87c3bc807905de 0x5544f680a3013a) (w 0x1d5c02e80b90e6e 0xc641d180330512 0x1e9435f87990f52 0x16424b83b311a6)))) (q (q (q (w 0x27605f811a80b3 0x1641a480fb060a 0xc643d486bf0f32 0x1b1c526830c80b3) (w 0x11441ae86ab0d06 0x293419a40b9892a 0x1acc33d874b0dfe 0x28bc5168507113a)) (q (w 0xac05480b90922 0x3e445683c3076a 0xb041a4834b01f6 0x1bfc001855c8057) (w 0xffc43a84430e96 0xeec358889d0d66 0x28bc5168507076a 0x3c403089010932))) (q (q (w 0xb64484801e8007 0x10e420f81510736 0x1cdc18283fb02aa 0xc248845b068a) (w 0x185c144848f017e 0x16401582c10746 0x1e8418c80330f3e 0x1eaa001c4690f2a)) (q (w 0xdcc22d8737015e 0xe00180590632 0x1d2c37f8ca90ab9 0xeec44e86b30d42) (w 0x28bc5168507076a 0xb0400189010932 0x1e7c02c802b00c2 0x1e543d083190066)))))) (q (q (q (q (q (w 0xae42c081c48007 0x1de417882ef051e 0x1cdc0aa80a3043e 0x1e9422883b3076a) (w 0x125424b8bd9153e 0xac02e800311a6 0x1e541d180590582 0x1e7c18c87570f42)) (q (w 0x7a001c0330512 0x35400f402b8d46 0x18cc0f582b50067 0x2be1e884cc80b3) (w 0x98411f8c3b174d 0x3b457f82eb05b2 0x183c1af80090f26 0xff405f87a9056a))) (q (q (w 0x2e621985fd07ce 0xff423480d512bd 0x241af83e7136e 0x2e4219801f0bfe) (w 0x24dc00f40b98f52 0xd2c287879c81fb 0xffc2008491061e 0x173436b83df0c7e)) (q (w 0x1e5427989a1082a 0x288c18f836f0f42 0x1b5c1408aa28227 0xdbc3d0879506ba) (w 0x21841da84088237 0xad42fe81130236 0x504004879f1446 0x46e3ca83fe8227)))) (q (q (q (w 0x1c5403c81550741 0x302424b83b3012a 0xdbc3d087950236 0x1cdc178805d01ba) (w 0x3d407d82b512b2 0x2fc06980cf0dce 0xad44ac87370226 0x2e43cc87a901fa)) (q (w 0x2e615a895a812b 0x59c5a5848918fd 0x1e4a089c3e70c1e 0x44e04a811301da) (w 0x46e0a9812102a1 0x31fa089c4330225 0x11bc1ae41218916 0x274c07d80c90d06))) (q (q (w 0x125422b81cd01ba 0x11bc36b414f8282 0x73406e814f07fe 0x1e540a0849508ae) (w 0x1b520b3c4690f42 0xbac1788203117a 0x7462288494831b 0x1e643d4816701f9)) (q (w 0x1940d641678226 0x62e1ae818b01f6 0xf3c270802f15f9 0x89438a81550116) (w 0x1f540ed82f1043e 0x1e843ca838b0da6 0x1cdc22b84510eae 0x30bc46a87a508b6))))) (q (q (q (q (w 0x2322017c0090f3e 0x53c0e6893101b6 0x1e4c0178c7f0212 0x1eac4b78c2f05b2) (w 0x115c22887a10f2a 0x243cf845b0e6e 0x288c1ff402f8f32 0x25401780fc829f)) (q (w 0xbe3d4811302ce 0xbc04ac2b501f9 0x2ea017c3db0f52 0x181c4d540bb81aa) (w 0x12cc0ac813a81ab 0x161422440fd8cd6 0x59e6b482ee8277 0x14420d6c0371095))) (q (q (w 0x31c45e41cd83ce 0x259c0ee8c8683ab 0x89615881e905e2 0x1e409781ed0141) (w 0x12040a38145048e 0x5160ac8327095a 0x51e1e483bd0699 0x7a0bec17d003d)) (q (w 0x95406c41ed84e2 0x346068801e81b3 0x7a06bc0d7003d 0x182c00f42518bfe) (w 0x9c6304801e84d7 0xb4a13fc27f003d 0x92400f428184aa 0xa2e162801e8493)))) (q (q (q (w 0x7a0c1c183003d 0x95416a4187830e 0xa3e167801e851b 0x7a162c8e3003d) (w 0xe6c00f42cf93e2 0xb5650f801e85a7 0x7a174ca0f003d 0x9546004335914a)) (q (w 0xe1e12a838686db 0x1d521c9c501003d 0x954426439b84aa 0xe9e462801e8747) (w 0x7c20b6c25502d9 0x95448f41f184aa 0x4e009801e8757 0x7a12ac2550b2d))) (q (q (w 0x4dc00f426d84da 0x7e05d801e826f 0x2ee1c8838d0695 0xf6e07480e30e11) (w 0xa2e124828b03d9 0xf7e21883e71339 0x366a0a1c2ab0285 0x197442844098182)) (q (w 0x19e220ac8cb1886 0x2ddc44b441d83c6 0x205220fc64f168e 0x1572221c8250936) (w 0xad431f896706f6 0x9a654c82688893 0x2fba23eca531139 0xfa40c442298452))))))))) (q (q (q (q (q (q (q (q (w 0x15c29f418987d6 0x127e16f85808937 0xdec3ca818f1aad 0x63e310863f1886) (w 0x7fc32486a9056d 0x55c096810703b2 0x1454163807f0f36 0x1e543ab87a1063e)) (q (w 0xae4155863303d6 0x185c02c82d5030e 0x1afc15a8271054a 0x4c3c9407f8f3a) (w 0x28dc03f8414830f 0x11dc3ca87a1022a 0x1fe35f8bbd111a 0x18fc62181e90995))) (q (q (w 0x18cc3ca87a103d6 0xaae16d82dd0c42 0x1afc446847700fe 0x2fac57684ec80ff) (w 0x17441f0818f0572 0x196c18f840b081e 0x1e8416e82db00fe 0x192203fc6bf09ca)) (q (w 0x2bb45be8415058e 0xc7c23884770b12 0x139403f8865112a 0x1fe35f87950f42) (w 0xad40c3826b0725 0x1e7c35f818f854a 0x55c20a82b780fe 0x1afc3ca87a1022a)))) (q (q (q (w 0xe4e238879b08ee 0xe4c0f582ab05d5 0xe4e35f863308ee 0x1eac0e5c1cb05d5) (w 0x1e8415d89d30376 0x1cdc35f84110f2a 0x12866888c7e881f 0x35d423180d518fd)) (q (w 0x2d435a446395da 0xf8c23f8b2107fa 0x118c30886070d8a 0x1d5c5768af51aea) (w 0x1ea05ac43107ce 0xc141a4834500ce 0xb1c07a80bf07f6 0x1eac18983190f52))) (q (q (w 0x10ec1f1847f130e 0x123c3ca87570f42 0x10c4308859f016a 0x17b43c9407b87ce) (w 0x3d405f83fb0eca 0x31fc06d84310eae 0xf9c0d4807b0627 0xff203dc0db0862)) (q (w 0xf9c05f80c704d6 0x318439b41a98862 0x36c07a83cb0352 0x17641b841a98626) (w 0x11fc07a80bf07fa 0x36c03d81a906ce 0x2cb203dc43107ce 0xd1449881a98766))))) (q (q (q (q (w 0x17641fc83050692 0xf9c21384290632 0x121403d80b50862 0xd140d4871480f7) (w 0x17641fc8305134e 0x36c21388dd0632 0x10c41f38485027a 0x4f603d80b50f4a)) (q (w 0x181c18289a30f39 0xff41fd87a904d6 0x10c41f3813d1156 0x1ee03d87a5016a) (w 0x246205ac159064d 0x1afc310807f0556 0x1ce45be85a50f56 0x1ec3cc86bf0716))) (q (q (w 0x2d605a87370e2a 0x2d424381570d09 0x1ec3cc80370c2e 0x4f66bb84a0816b) (w 0x1e746ba896304f5 0x1fc621879f01aa 0x167c3ca87a1056e 0x291c165836f02ae)) (q (w 0x31fc1e88b8f08d2 0x1e6435f8621016a 0x2fc5a441a980f6 0x176c1eb85750e2a) (w 0x6a41f485b50552 0xe4c20741a982ae 0x1eac03d87990352 0x268c303879c8353)))) (q (q (q (w 0xdfc0c483fd04d6 0x35da154c3fb060a 0xf4c0ac82470cda 0xaa405f8b490e2a) (w 0x1e9405a80370c2e 0x1e6435f81a915ea 0xb9c3cf40b580f6 0x8fc087814503ca)) (q (w 0x2d2413087150f26 0x2fc02c80330356 0x1e6435f81a90eae 0x12ca02cc0b500f6) (w 0x269c38a815b0cda 0x185c02c83fb060a 0x6a457a87a5006e 0x16605a807b0f32))) (q (q (w 0x274c0dd81fb0f55 0x1e543d084690822 0x7ac39c8715165a 0x1e9405a80590e6e) (w 0x1e6435f80370352 0xe4c3d5405980f6 0x2d603d8799081e 0xe4c1bd81e904f5)) (q (w 0x1fc4658c4305b6 0x1e8410187ab0c42 0x1ec3cc86bf0f2a 0x188413d410f8b3e) (w 0x43e08782f0828b 0x43c3d5839310c9 0x43e03d87990d7e 0x1eb463a83f703e1)))))) (q (q (q (q (q (w 0x310c0c3854b02ae 0x1ec3cc86bf006e 0x35d43038aed016a 0x1663d58059021e) (w 0x55c02c82b70f55 0x16603d8799016a 0x4a087c18f0f3d 0x28343ce8793138a)) (q (w 0x1eac03f879f021e 0x1afc05a81570c2e 0x1643d2807b0f32 0x227448888d88027) (w 0x2f5403f8a4708a2 0x2ef43ca87a1071a 0x1e6c23882df0e0a 0x16635f86210026))) (q (q (w 0x276424b83c311b1 0x2ef43ca87a100fe 0x188423882df0e0a 0x16447483e10d7e) (w 0x1a0a02cc0130f36 0x1643d5407b808e 0x1fe2318af480b3 0x11440f18a5508f9)) (q (w 0x259c66382f108ae 0x2d631082b51196 0x482087c46d03a1 0x7fc0a141218912) (w 0x41c0f981cb03b2 0x4b4099835d0da6 0xbba0c3c10f08ae 0x22740c7c2dd1432)))) (q (q (q (w 0x23d424c8bb506ea 0x188452a810f030e 0x1eac3ca87570f42 0x4c3cd861705aa) (w 0xe2c4e8803304d6 0x1144369418798fe 0x1eac46581cb08ae 0x31fc1c58187054a)) (q (w 0x4c3cd87950f42 0x28452e8714830f 0xa94178808d043e 0xba46ba86e7003e) (w 0xc3c188838506fe 0x1d5c0c382d3060a 0xb3c009879b07ce 0x7e02c879913a2))) (q (q (w 0xb4c182807f14b9 0x1643cc80130f36 0x274400f81550e2a 0x2bb418c8054803f) (w 0x29741e283470a12 0x1643cc87151262 0x191202ac0130f36 0x5540c886e701d6)) (q (w 0x86c18285eb00aa 0xd9c2448109074e 0x1643cc82cf003e 0x7e4e8803304d6) (w 0x15602c807f0f31 0x126412c838f153d 0x7ac22d863f0c46 0x1e6c3ca801f0e6e))))) (q (q (q (q (w 0x119a00fc6330026 0xc44001812104a6 0x34c01d84011aea 0x4c3cd860307ce) (w 0x1643cc801f0f52 0x15a411b8a8280ff 0x1e941d980a11566 0x484469849700f2)) (q (w 0x214001825308d2 0x27b40aa86e700aa 0x180c1f387570dbe 0x1e6400f87a900fe) (w 0x1fe009879b00b2 0x27b4234805509c5 0x24c430a83e71542 0x1643cc801f0f52))) (q (q (w 0x119c03f8715078a 0x1e4a03fc0130f36 0x234c001846904a6 0x11a40e141878a3a) (w 0x1e4c07c825307fe 0x6a63ca87a10006 0x158c308813709e1 0x180c6ba8aed00aa)) (q (w 0x1e944e8801f0f52 0x1643cc83e7030e 0x21a02ac0130f36 0x6a407880e10096) (w 0x180c05f80c50182 0x1e641f3807f0e6e 0x1e6c3d5805500b2 0x7c3d487950026)))) (q (q (q (w 0x18b40ed81d8810f 0xb1413e86510faa 0x31ac0d381a30f3e 0xcfc03a86d30dce) (w 0xf542b480a7076a 0x11a409080e1092e 0x174032893100c2 0x267c12980ed01ea)) (q (w 0x1e4c346808701f6 0x61c3d280550006 0x1d5c3d089d10f56 0x1643cc83e70f2a) (w 0x1e6c00f87a90c06 0xe03f87370026 0x10ac07580e507e5 0x1e9c307843307ce))) (q (q (w 0x1dd43cf40138006 0xb6424d401f8012 0x192c30f86610f26 0x7c3d286651176) (w 0xfe42d983830f3a 0x122c09087ab066e 0xf9c2fe84690912 0x4c18c860f0866)) (q (w 0x20c00187a70012 0x4e00187a70eae 0xc3d387570105 0x4c089879b090a) (w 0x83a009c0030f4e 0x197c68c847705ba 0x1e643ca8981087e 0x1e7c2be86210026))))))) (q (q (q (q (q (q (w 0x7e00187a70012 0x62418f890507f1 0x5641d983d11262 0x17f43f984af0956) (w 0x4c3cc80090f3e 0xc3d3866b086e 0x25400f87a500ab 0x7e3d580030f4e)) (q (w 0xc8438a898d0f55 0x15425787a502b2 0x1e7c00f89650cce 0xc3d384370012) (w 0x1563328424803f 0x109404740598f4a 0x1e6c00989f280ff 0x1fc3d24087803e))) (q (q (w 0xbc0098799010e 0xc3d3801f0f36 0x1fc332844e80ff 0x7c3cd802f0f56) (w 0xc3d380090f3e 0x1e7a00fc0130f32 0xc3d38009012e 0x4c3cc801f08d2)) (q (w 0x23c00187a700b2 0x3f202cc0130f32 0x128c0ab8737018e 0x2d543d28487027a) (w 0x1e7c3c982750f56 0x1ea400f84690012 0x164017879b086e 0x46203fc0030f4e)))) (q (q (q (w 0xbc3cd807f0cd6 0x1e6400f846900b2 0x1e9c004879f0026 0xf1c04c40038006) (w 0x7e1e18a508027 0x150a017c3b70b51 0x1662be813b1762 0x150a037c06f05d5)) (q (w 0x225203fca190402 0x39c21740878b12 0x367204ac61507de 0x25e17582f10406) (w 0xa04cc4871ad9 0x27f445140c18dd6 0x31630187e90c9a 0xa072c5690b89))) (q (q (w 0x1ff2073c509180e 0x3f6001806b00d2 0x2f1a089c0d30321 0x2d543d1843f05ba) (w 0x1884488857d155a 0x48613f80028233 0xe442c38477072d 0x4f60c08002826f)) (q (w 0x12e43038c7d0005 0x61e29680028303 0x1ea0c8c19f0005 0x8e1a683450046) (w 0x1f2c03dc2830005 0x68e02580e0833f 0x30620d3c03d0005 0x2cc00141a9878e))))) (q (q (q (q (w 0x6ae29380028167 0xd740e5818f0285 0x18841e0810f0da6 0x5f60be80028287) (w 0xa0c7c52f0005 0x60c00141a18342 0x66e0cd80028307 0x70e23b83911481)) (q (w 0xa820e5c29114e1 0x2cc40441eb9386 0x7c628e851b1022 0xbac0ea820302bd) (w 0x3ec07a82f10086 0x20f20eac0c70566 0x91a0f9c5130a3a 0x228400142018656))) (q (q (w 0x674001420f810a 0x91e03c83a0833b 0x123212cc0370e81 0x105213ac5590792) (w 0x21942c485870c92 0x1f2a13ec6210cbe 0x14b4445427f806e 0x152c00e8c428507)) (q (w 0x1be417e88670523 0xc0c2108b690dea 0xa86210818714b6 0x1e1a154c5610e15) (w 0xaae01b808f1132 0x291c14e831f0289 0x51452a8bc6828b 0x744b18c43198e)))) (q (q (q (w 0x1e1a0a2c51b0c42 0x5d4385814500f6 0x1bb41b782f30dc6 0x1c2418782ab0dea) (w 0xbf43c782fd0552 0xa760de8002828b 0xc5a155c1870841 0xa4437a4145828a)) (q (w 0x10842958b6910ce 0x51417e8a5b0606 0xaac26a88668523 0xbf401b86f5003a) (w 0xaac14887868557 0x51417e82a90e12 0x19fa0a2c2fd0f1e 0x288437b846d148e))) (q (q (w 0xdec24c42918abe 0xa5451c829106ea 0x12dc17986e302ea 0x1c342468c8f03ce) (w 0x1cfc37c86ed060a 0x286446c42ab828a 0x1ddc177865f116a 0xc5c30f839506de)) (q (w 0xaac27286110a6a 0xc1417986e302ea 0x51439f87090df2 0xbf46c782fd0f16) (w 0xc5b083488557 0x140c52e83190e26 0x296c18283030842 0x51439f82fd02d6)))))) (q (q (q (q (q (w 0x1c2421086110356 0x74215bc2fd1b1e 0x8ac35b86af0cba 0x297414a801d05e2) (w 0xbcc371817510de 0x323c0f384b705fa 0x51439f8a3b0ab2 0xadc376870d060a)) (q (w 0xaae17e82ab1b1e 0xbf415586390f0d 0xade29880028557 0x43c54042cb910a) (w 0x1e3c310847114a6 0x24a40f182030ab2 0x1bd400e824505e2 0xc1417986e3006e))) (q (q (w 0x51439f86ed05fa 0x19c389401d8556 0x296c02e81bd0472 0xc210853102d6) (w 0x43e17e801d0f0e 0x1c34182831f0691 0xbf400e87870012 0x1c3200ec2ab021e)) (q (w 0x7437680090a1e 0xc39a875e821f 0x1e3c08787fd1b1a 0xbf4155801d0a12) (w 0x7615081450e7e 0x7a4148410f912e 0x11b403689c6828b 0xcec24c849709d2)))) (q (q (q (w 0x29240a284c70682 0x1c3425b82951472 0x17411c81bd0a4e 0x10845a480fb0e26) (w 0x363c0b5816902ea 0x1b8c087873f080a 0x1bb417980030df2 0x27437a801d059a)) (q (w 0x241a036c6f5003a 0x1b43c386650a62 0x1b600186f50842 0x1b42a088910f0d) (w 0x23a036c6f50006 0xdc3d8803d00aa 0x1b41b0836506d6 0x23a01ec6f50842))) (q (q (w 0x1ec401e88910736 0x741818421006e 0x1b41b0836b06ca 0xadc483403d8dea) (w 0xa0c00140558cca 0x23e00e83030842 0x24e204ec60312d5 0x514645848d1532)) (q (w 0x12dc14a8a391492 0x1f84385410f8a36 0x1be40878c7b0a4e 0x3d40018043012e) (w 0x5d404786ed01f6 0xbfc17983030dc6 0x1543fe836106d6 0x1c2444b873f0842))))) (q (q (q (q (w 0xd943be809d007a 0x7437a806d0602 0x1b631783ae807b 0x2752047c0ed07b5) (w 0xd7c06a40978a16 0x43e301843481ab 0x289a04cc1590131 0x14f446c41458a76)) (q (w 0x5ae29d8a7482d3 0x1fa027c155009d 0x143411d407f840a 0x78e3108cc6837b) (w 0x15ca09bc325026d 0x146c28242058aa6 0x2de1f480b68477 0xa022c4b70089))) (q (q (w 0x8d400142338466 0x5fe0bf8002846b 0xa122c5230005 0x8bc00142398472) (w 0x8b61168002845f 0xa0d7c1af0005 0x1a4001406b80d6 0x6c60d8800280d3)) (q (w 0xa0cbc1970005 0x61400141998332 0x6ce0d98002830b 0x16f2001c1b50005) (w 0x61c26c41b58a7a 0x9c40c184de8507 0xa860c885028523 0xa82155c1870521)))) (q (q (q (w 0x2d437c42a18c26 0xb3601e86e305e6 0xaa616682a90e7d 0x5146ce840b1231) (w 0x1be40f18849178e 0x18d41bd85d50482 0x2494130826503ce 0x1b8c17982b50172)) (q (w 0xaa4384803d02ea 0x79e2d28da082eb 0xdec3ea827d0349 0x9f615a88cb1886) (w 0x258c37686070505 0x152c1bd88af04fa 0x1be431088cb1886 0xbcc0ba80c7056a))) (q (q (w 0xc0c00e84210dc6 0xaa4384848f007a 0x74166873e803b 0x5d631c87fc803b) (w 0x48a13ec01d0ef9 0x1ef438341239432 0xc7c14b81bd07c2 0x56c4dd41bd9446)) (q (w 0xa72141c0710472 0x8e414bc1910356 0x273c19c858e8553 0x8d409e829c859b) (w 0x144173cd2505ab 0x273c2c782cd00ae 0x15e3c585ab033a 0xb9e076878b05cd)))))))) (q (q (q (q (q (q (w 0xc69285670f59 0xea447c82e701da 0xb3430984b909fe 0x1e2c2d589cf0b1e) (w 0x8cc03580a4859b 0x1dc409042e780e6 0x21401e86df0ea2 0xf60ac80a105ce)) (q (w 0x7640868a1d0179 0x1bd412783eb007a 0x2243c5806b1a0e 0x29402e80a1010a) (w 0x9ac0f6403d82b2 0xacc3f781d48143 0x15c16640bd818e 0x1ffc42580bc80af))) (q (q (w 0x7560c385c2821b 0x11cc248813b1139 0x76209dc62108ae 0x10020f6c235045e) (w 0xb361f3831101a6 0xc3c26e42f38c06 0xf9c3b542fd8aca 0x2f5c05f86f285ff)) (q (w 0x60c3ad858f02c2 0xd7c17e80d50aca 0xc3c30382ff06c6 0xa42180c5150a12) (w 0x215426c84df06a2 0x204441d80370972 0xbfc28a851d0602 0xc063038509061e)))) (q (q (q (w 0x23e40a58c390935 0x1f6430982a1022e 0x5c40c18859056a 0x12e426c84df0ade) (w 0x14241b1835f01aa 0xc04187860705fe 0x111442c4117886e 0x17ac5eb814b95ba)) (q (w 0x15940b8818302c2 0x45c0f9885305fa 0xd8c1af85090602 0x45e21b830f0c0e) (w 0xbf63968cd912f9 0x60a180c6cd0415 0x17ac5eb81710296 0x15940c3816109ba))) (q (q (w 0xc3c303836306be 0x4843ec414b886e 0xbf666e82fc8607 0x1cb403c89e90e9d) (w 0x37455183ff151a 0x11dc23a835d0dae 0x24fc1b787fb108e 0xe2442d857d12f6)) (q (w 0xc7c0a5885305fa 0x181c17f8813107a 0xd8c21b8117061e 0x216455f830285fb) (w 0x227461f802e8627 0x25d411382230626 0x21643a787fb108e 0xbe2bf802e8627))))) (q (q (q (q (w 0xaec32084550625 0xc0a15dc8590e9e 0xc4e311843712ce 0x1b5c36683b7004d) (w 0x19403083ff0d06 0xa940198132804f 0x2fec0ad8641190a 0x123c0d4802f0e5a)) (q (w 0xc4c08a87fb108e 0x58c21b88590576 0xdbc17e854b0ade 0x52c429883d022e) (w 0x13e4396402f886e 0x23e40288053013e 0x214c25c835f0542 0x21643ec81b3048a))) (q (q (w 0xa4426f856f02c6 0xd7c122816112da 0x35430382ff0972 0xc3c21b802f06c6) (w 0x12e412284da805f 0xa40bd40538c0e 0x90462c82610053 0x45e34b86a9055a)) (q (w 0x11e023804b01ed 0x91425c8185129d 0x2bfc18c87748097 0xf9c57340f78c1e) (w 0x52e156854e8267 0x58e0c882450671 0x21a0d4c0691569 0x152443f408785ba)))) (q (q (q (w 0x24ec32f8881111a 0x336a0d9c621096e 0x2722148c1ab0336 0x2b942e042ad8906) (w 0x164c148822f096a 0x60c26e42bb8356 0x74c0de42fd830e 0xa4c56287670696)) (q (w 0x6f625b8515063e 0x6c00b801104f9 0x73a00bcd110023 0x8cc0fe401b8862) (w 0x136a0e7c13d00ee 0x4f63008571027a 0x1bea0e9cd7306b9 0x1f6a149c17b0d32))) (q (q (w 0x4343a842ff8242 0xc4e0408746821b 0x2492149c2930891 0x22c00843218e2e) (w 0xc9e1048bea864b 0xd060a581451249 0x714312829318b1 0x8ac1e083410192)) (q (w 0xbac10181170d6e 0x45e15a822505e2 0xf620e7c571039d 0x2941d281fd0702) (w 0x8cc05241fd80ee 0x31aa149c15500ee 0xcc40d0806901d6 0x29242bd829a81d7)))))) (q (q (q (q (w 0xa20d0c3bf06e6 0x276c62c814b0a9a 0x894111869d0d66 0xa615a82f10586) (w 0x2c2214dc3831725 0x28cc07042c388d2 0xd1e12489168683 0x11021a8c6171a09)) (q (w 0x1ac210436180ce 0x41400e436380d2 0x1e4034806b0256 0x6a200ec2391732) (w 0x44c008827d00f2 0x60c0c3829c8227 0xd960aa81128257 0x64007801504f9))) (q (q (w 0xa2436c8336801f 0x660c2844c802b 0xdae3e380bd0e75 0x9f418280cf149d) (w 0x10bc18c8331124e 0x1262067c3e701de 0x4d404f417782ee 0x34c01d413585ce)) (q (w 0xe0604d825286e3 0x19521c1c16f02aa 0xdec0fa43898b66 0x2a4666401f803e) (w 0xc9405140a98cf6 0x42051c1551732 0x8e45cc80a3079e 0xe3e09e8a82864b)))) (q (q (w 0x22c01a848b1ab5 0x3c0aa80ed079e 0x22e0aa8324806b 0x2d2407d871900ba) (w 0x158c25c838e864b 0x30821c7c00f0356 0x29c13e43918bde 0x2a0c2f5813c8727)) (w 0x20c448585630ca2 0x9ec00f11da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1351817),(3,1013429776952729726),(4,2040039),(6,1040455223477985427),(7,163),(8,14631420108),(9,87971467239441),(10,8486502186286723874976),(11,77380144799409572608065696),(12,1031410636062523525),(13,140752589611168),(14,72845344517513890667569205),(15,21103948884455279584151224152186437685),(16,32987295203333),(17,123616502338688522714783762),(18,5755942663878540451868),(19,18777495633401678419436921370217431049),(20,37783101304552712722464821),(21,123709487816756),(23,1031448024290271352),(25,10537312308),(26,8892299031259624218769),(27,16979533911),(29,125908510998661),(30,623989789551854771601973280892),(34,66527366520839),(35,4764893191),(37,15504023685),(38,3911029531088892821543),(39,846763051340316785),(41,129757876101284),(42,139104932995287),(43,76170886749221838834835561),(44,4685981958661636489263),(45,16711942240),(47,1476534279),(52,9731907719),(53,9731907717),(54,14698602683),(55,507949),(58,1062963875027230853),(61,2039991),(62,7564025361115448058004),(63,572014334193311791),(64,1139537164662710374),(65,136904097587362),(67,69827377815599),(69,1085487367500996744),(71,100615448461398),(72,69825095983126),(74,999917328065290387),(75,508963389520404559),(76,140752589545617),(77,69520577224711166858862737),(78,139102315380757),(80,846774597487591476),(81,72845824349043035194138760),(84,8052839599858236519689328462446596),(85,1139547611030364308),(87,9335137992517187469517),(89,139104396026081),(90,4686036002956273795125),(91,619043772309027405632782901382),(92,68725651185684),(93,572025879132758024),(94,58278545891357),(96,1121530463808921815),(98,1153060608130351292),(101,47283429613597),(102,262473816915476627055050080276),(103,2743323814890907142225517281863342562363637857),(104,10000425012),(106,1085494519159013581),(107,10000310324),(108,702643465285042229),(112,3173137230899041058820),(114,77380587593335930254631088),(115,1040455773166035049),(117,127008022601863),(119,1080982120351064196),(121,16711868612),(123,616559429491154128340983275621),(126,1116972981668618360),(128,495453140528324615),(134,138548935098421),(135,1153060608935755995),(136,9076798001593970188423),(137,4949447750135499664809177692389521),(139,38085775508340685484597301),(140,314474553079791146386464628802),(141,8191210138977971642510),(142,314468810091798102447963127817),(144,1499188),(145,314473646348532921974772826128),(146,42540184515161372426549391290252247202),(147,626470506182254210363333705873),(149,8892362064610836152372),(152,77380587588826834210062496),(153,9076834030941080043654),(154,515036255462052825211459403909),(155,572025879065714767),(156,1351806),(157,1416267480067650672120021707233110163949305900),(158,626472622171594100417391165540),(159,262473514794756239832709087236),(160,68725987041367),(161,38388006936217795735076881),(162,33853944789819433645621292),(163,4612235519711314026504),(165,68723436593172),(166,20106723626711015559700079660293570564),(167,1787985682753929225),(175,2150098844208105591415719610859524),(176,8707908163813708087502),(177,127008962560183),(178,16711868564),(179,4685981958661099618352),(180,277332120254960645426268094510),(181,277331515718263861816842534956),(182,76473745650163272652611637),(183,67103315912816914985099409),(185,876630),(186,80273342496888),(187,307041169856022777004009472028),(188,1315079681447600132),(189,1315106069726666756),(190,11611185204),(191,11611185285),(192,132506655170733),(193,15369281588),(194,15369281669),(195,16175145189),(196,14161658060),(197,32039855025576994484535349),(198,262470492037476332793326116884),(199,16712016101),(200,15503646887),(201,161631296610310),(202,1769950940997263366),(203,12282355879),(204,11745419399),(205,15503581351),(206,12282290311),(207,16711860310),(208,4990044740971051716575689414778957),(209,3173159772537013551108),(210,4686036000755170132021),(211,2039860),(212,792721505079361671),(213,16175145191),(214,68177841971287),(215,1450151),(216,1908903),(217,172884213733463819398723349341585698930732),(218,20937612838342158098752097203698122770),(219,1819512527667970077),(220,9334836216703174738065),(221,1823994134915072006),(222,311998673296395312063893397570),(225,604159474112627317286327935046),(226,4649056922773817245740),(228,9002979463260986277896),(229,69826370838587),(230,38387859393793699971702821),(231,9335083928977405091985),(232,68725987065947),(233,279806488733480985624857493553),(234,8892402629997059768496),(235,125908578181253),(236,102266259734690),(241,69827377463343),(242,1040435979809603719),(243,14905541237436584525841),(244,892973),(245,1135039059707789456),(246,132503634845858),(247,77380587606819239265419426),(248,9335065928869056684118),(249,136354877808745),(250,314470926044037348120746016821),(252,314474553042897657137050665020),(253,1819524076030214204),(254,39881383598817348051967330852317307016),(256,8855477606755704864967),(258,11954053171846933168177),(259,468430990793498671),(261,11953958589105315053572),(262,131948576833633),(263,7305734894393895223431),(264,68725986951197),(265,2039915),(266,4990067043843388858170196792492192),(267,1121514515587801185),(269,137453853434013),(274,8389042221),(276,508967238012510225),(278,11879702673),(279,16174686383),(280,1463717712080592900),(281,11879686289),(282,16174686381),(284,16174686353),(285,563016480653418504),(286,8892375605649576943782),(290,15638257893),(291,62871706505693199774843015),(292,12550823988),(293,8389484597),(296,16712114228),(297,999917328870719671),(298,76171182140318101745598517),(299,15301640244),(300,1139528363938881564),(301,12214992916),(302,1108009218291196102),(307,594274392832034776989744398469),(308,67294743462148079762474590284626116652),(309,2007092),(310,1085494519158644788),(311,1085494519158989007),(312,16443547700),(313,1103503968993730758),(314,4612235524109293625421),(315,2576170584953502769928000296812610),(316,72544367513273636559757457),(317,778601282009859692592784149917160923178586459736574902316),(318,9798992004),(319,139102583701625),(320,851282595698409525),(321,8892344039765556920453),(322,8523368657784918827028),(323,563017027187785773),(324,15436669071),(325,9002853371271070253108),(326,1135011022429847605),(327,139100905775156),(328,1108018014988288175),(329,936843840786145416),(330,57181517684783),(331,8892371075659052908680),(332,9335174032859749687512),(333,1135039063399112893),(334,1044931881714614408),(335,9076897086833086128283),(336,1044962122311188663),(340,8892371075658247446664),(341,1085493419445878836),(342,9445818456959042117839),(343,314474553374970577862586286109),(347,16712081641),(349,633899657944392071698770075716),(352,57181517430831),(353,552153297376305179599493939204),(354,1139514621251829812),(355,572025879132741702),(356,1139543211977195665),(357,1139547611097399511),(358,1098996520336990341),(359,118208037281844),(361,118210654609460),(362,8892375604547246407816),(363,8855473108651420393540),(367,563017030140936269),(370,1567320846489067548),(371,936843840987472005),(372,8412661156898135056436),(374,8389402701),(377,1139528916983324805),(382,1085497267937902644),(383,16912449588),(384,15053011593488519725060),(385,16643981364),(388,66527634972742),(390,1459221259950268420),(393,1139537164662259740),(395,125358017388676),(400,562982942327283732),(402,1085487369178816532),(403,4095654597812812046342),(404,98531291680774055686422596),(409,126458200178887),(410,140754468184116),(411,126457663250566),(412,8560329707622524969126),(414,68177841807427),(416,257522661627163358180719869956),(419,74357940935341591244529716),(423,14563614787),(424,12214804533),(430,15053020595190753755202),(432,33852358140129020014116873),(433,131951194415241),(434,604180633561462361426700157073),(436,986391683225854100),(437,100066027978805),(438,103915594154037),(440,125908511072389),(441,57180846399558),(444,1013423728363749521),(448,38219808106126034267362915141748498577),(449,4665503919204838167402698864042129),(451,42540427923887282619529670224946315317),(452,1031444175865364628),(454,69827377619015),(455,76473561187227784720007325),(456,139104060145843),(457,8993669139),(462,69826572378191),(465,702644564997996597),(466,7637744768020833730696),(469,85771907293237),(470,1139547610292166844),(472,70126220964835477874401430),(476,4686036001857030864941),(495,1031448024357462222),(498,8560329705974398378119),(504,76473634987712128990503090),(506,125358352932996),(509,14497120404),(511,218257487446025),(513,1153054010859258063),(515,1080933736537448515),(516,5838708755),(518,54981420294173),(521,968378385771675814),(526,468429893160804397),(527,1139543211977138364),(529,563017031214342189),(531,999917878962077846),(534,32988906012701),(543,8523726907),(545,138546787385430),(549,4543789646985258791548578461524104),(565,74357239914028594649202823),(567,6510272591),(572,262472306053458114634320543810),(573,9335178530957926088861),(585,110621398472192531379216462),(590,139103120875677),(591,2576175541549400078894363407040573),(594,3689646084756466712582),(596,1819524076030214197),(605,15436906723),(607,572019281996038231),(608,37782953708079925550268453),(616,2271892345193887405184151401414660),(617,626473528865958842727098843298),(624,67102135271651103778979985),(625,74357129229057796870897672),(627,387345855864545300),(631,16644776003),(634,1787980734951243780),(635,3557064723),(637,8302021207809422663822),(667,4685981958661636603974),(674,131949852041321),(675,4169459613798215843917),(680,4686017992406457950253),(688,15101255863),(699,139102919524548),(710,13503584177088541343790),(711,1135033558257049705),(716,131957436235982),(718,131407076245678),(722,8388976657),(727,131951932645510),(729,125908712800453),(730,1126023616599310493),(732,140754468921580),(733,9445872500154771898583),(735,319495),(750,68725651234869),(751,218257487478802),(758,7932987261437885997188),(795,14496866437),(797,572025879400980509),(804,2576175536713622981926657091674158),(809,1071984270166614182),(811,172884213875445636268416117091897860112430),(812,9335178535360469524668),(814,68725852823612),(826,1751936540138848260),(827,70126220757660545743331415),(829,1787965337157812228),(832,1823994134176776196),(837,135805122830438),(838,69825498669085),(840,1010196854899879905402200621122),(841,3350811),(844,3252517),(848,3252519),(851,3350823),(852,1769972931565568044),(854,1783483730447679532),(856,1819512527466643500),(857,1842030525603495980),(861,12876304794493026664514),(864,1035907085978312785),(869,3318085),(871,3318087),(873,14942340130748496445506),(875,14610298737421724516418),(877,572019281996030039),(878,3318109),(879,12282208403),(880,9224227824150620070045),(898,572025878663061551),(900,963850593599782998),(903,68726725288027),(910,572025875709927444),(916,2515281263461055165612601259868188),(921,544996034964398118),(941,1139537163924217958),(945,1139533865389334624),(946,118761014329477),(948,262470492037476332792856092678),(950,15053034108739421585474),(952,3557007368),(953,136904298873028),(957,9335137996365679403184),(960,68727060865041),(961,6510329935),(962,544994935452770340),(966,139103322169492),(977,4612235519711716900941),(984,1117012568181407864),(990,123616465476733269268643844),(1002,1819524075560099884),(1010,12818817077),(1018,1031446924644434117),(1022,1116972980930379896),(1031,57180980633668),(1045,51133398310982),(1046,563009333156831302),(1052,14647106646730057334788),(1064,269902968640626434001976442908),(1071,56631157776466),(1074,69827377741886),(1077,125352782274665),(1078,180241),(1079,468430992672677956),(1081,1564732),(1082,1823994134915096582),(1083,3557007377),(1085,981885336094474395),(1089,126457864577158),(1091,1153058410315186401),(1094,69827377872990),(1095,29140346839060),(1097,314470926043992296180009852949),(1098,69827377872958),(1099,139103322169540),(1101,74357202849376718119764031),(1102,262470492037476332793191841836),(1107,144297005587169337887797071298041693143044),(1108,572019281996005438),(1109,139102718148756),(1110,57181114834952),(1111,8214690355266556165292224770646037),(1113,100615448461438),(1114,69825498669118),(1115,1139532766213980314),(1116,131407076188334),(1118,3557138452),(1120,7583793169),(1125,69827377725500),(1126,100063947489333),(1129,7584096350),(1130,69826572460119),(1134,1108009218291196054),(1135,125356540371049),(1142,1139514621251829917),(1143,75566866777478066511241399),(1145,139103723774005),(1146,69827377856604),(1148,117661570228358),(1149,9445854497302007029976),(1150,1080989267109322861),(1151,68723033915421),(1152,7584096348),(1153,8301953676907440742550),(1154,108307264618504),(1156,8389115957),(1158,8389042224),(1159,2039934),(1160,68727664943149),(1164,38387896282777701094899756),(1169,1116971880478941276),(1170,68726724927508),(1177,596759340739570269703627743372),(1181,314470321470415540720478142508),(1183,572019281996005463),(1185,1153045214162247837),(1186,9261310487120478986302),(1190,314470926043897713438660567044),(1192,1040450275608289415),(1193,3556835333),(1198,68725986730013),(1201,68727664844845),(1202,16913473660),(1203,68727664902197),(1206,9003056068993060839629),(1208,8302007728900203405472),(1209,9224480056518695641235),(1210,8389001245),(1212,9445818464106941358256),(1213,4058752127208035762198),(1215,8892267488468502978696),(1216,572024230469492830),(1219,9076811514592278274246),(1220,9150553435095270719608),(1223,468430992404308006),(1226,563017031214735420),(1228,8781474434586324025489),(1229,56631157776406),(1231,6510190621),(1232,56630687973398),(1233,4612194982366663966773),(1239,495453140528324646),(1242,495453140528439334),(1249,138550680191037),(1251,307041169708493860410606764060),(1255,1135032458745421929),(1257,712711),(1261,8389492795),(1262,37782916828106975730901013),(1263,8412634140247971733645),(1265,4685972948162437439538),(1269,572018182081609791),(1270,139102919516317),(1275,1117015317564457080),(1281,62129588469840),(1284,1135032458544029763),(1285,16912310332),(1286,572025879736918076),(1288,8389484636),(1291,1117010915222388856),(1292,69827176046639),(1297,6912925715),(1298,109408386940936),(1300,13429788193594314162225),(1304,495453140528414807),(1307,60480052568151),(1313,1324115471964553303),(1315,8523595835),(1319,134154848600212),(1321,69827176439887),(1322,8523849787),(1326,57181114761233),(1332,57180443664405),(1339,8523218991),(1340,8892375605650314944687),(1343,614085362838499057492575682680),(1348,1026906485068472348),(1350,69826572509201),(1352,161631296610313),(1356,122408425186410819356295234),(1357,119688342092277903713206338),(1360,6510329873),(1361,1842020080779714564),(1367,10847153946333888954374),(1368,7564011834922329342097),(1372,57181114851396),(1375,68726724976693),(1378,563007134804754509),(1379,130307430326404),(1380,6979977283),(1384,1842008535035191302),(1387,4026900497),(1390,9335178535360469500129),(1391,1153060609606951141),(1392,563012082607030325),(1396,4649011904371877331020),(1397,62129319985231),(1407,1108004270018969750),(1415,62129386864657),(1416,131956697145449),(1418,68727060832333),(1421,72846599139315178533879943),(1422,3557007382),(1423,69827377520690),(1424,134154915823749),(1425,136903694893189),(1427,1107986124787589149),(1428,66528037576771),(1434,5839020054),(1435,131956831363177),(1439,139105000063164),(1443,139103322169477),(1444,163857),(1446,131951059804241),(1449,68723033915428),(1450,572025879736934494),(1454,69826572509251),(1458,9076838537839242788999),(1459,9187577559523157352663),(1460,9335137996365948010660),(1470,8389115933),(1471,123709084868675),(1472,123705863200796),(1473,563000534513369133),(1475,1153045214162182304),(1477,6979870728),(1480,62129789796369),(1482,6308945987),(1483,123153825849411),(1484,72845344589573134576918664),(1491,7932955736241568268438),(1498,68727664771117),(1502,572025879535558743),(1505,69826371084375),(1507,2576128491667288936085707345477676),(1511,544991085618315332),(1514,69825498677335),(1522,1134986279256858705),(1523,596758434119235748101247860910),(1525,3910970977696532979718),(1527,508967238012510256),(1531,999917878961954963),(1533,262472305979671133941301526556),(1535,4686022496006420889679),(1540,119687567288493311217205314),(1549,69825901322327),(1559,572013783833829438),(1569,69827377856572),(1579,9076820505846399418518),(1580,68723436593188),(1581,572024229798355023),(1584,123709488234653),(1594,9003096605238333579460),(1600,10847153946333888954391),(1601,59243416400319521383055493),(1602,68726725247029),(1605,1819512527668027438),(1614,6494042131851214160008),(1619,105015642783906),(1620,10847153946334090280966),(1621,14462715784781162397702),(1626,1008906931979452512),(1633,14905541237437054664757),(1638,10773348928149528936452),(1640,1116993323036344440),(1641,74357793388417197140197542),(1644,136349106503689),(1647,1117016417612955768),(1651,9445872502350774812829),(1657,4169459613796068098093),(1665,572019281996062807),(1667,1135007721545826428),(1668,76171182140333495109787796),(1673,986376289861664908),(1679,7583793197),(1682,596757225156310956348273868950),(1691,117661570228367),(1694,1117024664285020265),(1698,140754468757692),(1699,77380587606848376122130589),(1705,1130507972356915350),(1707,314473646016437503046470615084),(1709,67102135271651103980306574),(1710,1116978477548412981),(1711,1153060609606852813),(1719,77380403053821106177941624),(1728,126459139006569),(1733,126456051998825),(1738,131953610137705),(1740,38387896282777701296357420),(1742,262473816140686350512724017158),(1744,1819524075560075308),(1745,139102717714579),(1757,69827176570927),(1758,846764701413154949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2710728 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe56007867319cd 0x17ac2ca896d0021 0x1cb21cbc5c90b82 0x11cc3c1439b94ba) (w 0xe863fd8847138e 0x1b7c11c803506c9 0xd96550872c806b 0x10ec23683a7806a)) (q (w 0xe6a1d7c85b0c06 0xddc30189ed006a 0x18cc3ec83af0742 0x170a1cdc85b022a) (w 0x1ec42178595073e 0x8bc4f680ed13ee 0x143c418813d0ac6 0xe7e30a850907ce))) (q (q (w 0x64411e89ed0f61 0xdbc3ec839f107a 0xe7a1d7c39b0a12 0x104c2f9816106be) (w 0x158c0cb88b505b2 0x216c2878831027a 0x11ea1cfc43b0a12 0x9f40e380e70bd6)) (q (w 0xbcc4c486df1a4a 0x64411e87b10ad2 0x10ec3ec839f107a 0xe6c28483af0742) (w 0x3c08a863310b6 0x87c1c1872c81cf 0x198c5f7822908d2 0x8a6007883d0afa)))) (q (q (q (w 0x151c23286dd0951 0x211c08a883d0afa 0x80412943838786 0x11cc07583648403) (w 0xdbc17989c704fa 0x1fec42381150c66 0xbcc4fb820085e7 0xe0c3ec89ed0dbe)) (q (w 0x39c42983e70c66 0x11b424b420190b6 0x39c42983c30402 0x105c45b420190b6) (w 0x5d41fe83890216 0x140c19583310b5e 0x12e41ca86110336 0x142469e81f30096))) (q (q (w 0xf9c07388530402 0x154073c603091e 0x80603d87d68217 0x42c100800f042d) (w 0x6c45f340e781ce 0xbac16c8d53032e 0x1962085c4bb12e6 0x7542f5859d06da)) (q (w 0x83a10bc18702c2 0x85c085420f80d2 0x104a085c74f0566 0x93c085819110e6) (w 0x8e403a820f04fa 0x106c1b2856907aa 0x1064244848b082e 0xacc3ec846913ee))))) (q (q (q (q (w 0x65c5d3410b8e9e 0x76c43d829f03b2 0xbac16c87d502a6 0x3b430a82b30976) (w 0x1b4c1b3874f0fb2 0x3c42387fb0716 0x8d40ae8d5a842f 0x752179c00f0472)) (q (w 0x220c1d482170ac6 0x1f641298289066e 0xb640ae801483ab 0xc5c1c282eb013e) (w 0x1d3c159848f07ea 0xa0432840158512 0xe2416a862b00da 0x293c00a81870ac6))) (q (q (w 0xeac088819d00a2 0xa2417981d50016 0x94c0768615091e 0x2e42d83e70fb2) (w 0xb6413e824f0825 0xd9417583d500ea 0x14654c8da0802b 0x16dc0fb806b0269)) (q (w 0x93c329839102ea 0x1ec41c38413116e 0xd94175801505b2 0x76c11a856b00a2) (w 0x6445b2832b1a4a 0x3b4129800b0356 0x211c3ec810b0c2a 0x216c1f382b30ff6)))) (q (q (q (w 0x52005c00f0e9e 0x11a44fb81910ad2 0x1f6430a8bf70266 0xff450b83ab01b2) (w 0xf9c159800b1642 0x74c178400b8e9e 0x7d446940158482 0x214c42d87fb108e)) (q (w 0x116422986030016 0x4ca005c0e70e9e 0x59459183a30756 0x2430783e70866) (w 0x2e073800b00a3 0x25e203ac905149d 0x65c0d881af0b3a 0x17841d3409f974e))) (q (q (w 0x122448482d9013e 0x3b423489f70916 0x3662df84ec813f 0x65c0d888b90249) (w 0x39e00781ed174e 0xf1407385e100e9 0x4240aa872d19b2 0x54c0a8811b020e)) (q (w 0x10bc18c82890fca 0x1f6430a80ed013e 0x1784527407587ce 0xb6407d8ba7017e) (w 0xdfc1ea866319b2 0x15b44bc85c90af6 0x27e076846913ee 0x1784073c7e50825)))))) (q (q (q (q (q (w 0x5fc14b8031149e 0x27c5b2817501a6 0x1b7c0768d25046a 0x18440d587d90322) (w 0x19bc00783e700ea 0x1d3c247885b0063 0x1d6005885908b6 0x5d204fc2cd0f61)) (q (w 0x2304166872d01d6 0x27c13e40eb93ee 0x94c5b2821b0656 0x354c20985e101d6) (w 0x3b436f861507ce 0x74a04fc8730322 0xbc44c082db08e6 0x27c41e81f30452))) (q (q (w 0x211c42d86210fb2 0x214c1f382b50ff6 0x115c228874f00ea 0x1d6005885908b6) (w 0x12242d9807b05ad 0xc1404180090916 0x215204fc00f01e6 0x20c234809f11a6)) (q (w 0x27e0058075001e 0x2fc39d84890649 0x3c041816500f6 0x259422d809f00ea) (w 0x1fd2005c00b00ea 0x20440d40758916 0x27e0b688188103 0x208407b80ef0f99)))) (q (q (q (w 0x1d40b6809f104e 0x20c07984331646 0x3c004808107ce 0x16a02ac00b00aa) (w 0x1d615b85fd16ce 0x206c4108b55104d 0x121423489650012 0x15403a800f0106)) (q (w 0xb440e740558016 0x9f401c81fc80eb 0x4bc0d4810506c6 0xb440e381550372) (w 0xe600780770466 0xfb4244838102dd 0x42040c00f02aa 0x142041c3cd07a6))) (q (q (w 0x4a400d405180aa 0x6e3c6841f0cd2 0x2c41185610fb1 0x2541b1400b80a2) (w 0x5bc11982930136 0x1a413e4051801e 0x16ec156801080ab 0x334a04ac669015e)) (q (w 0x158c1cb409b8762 0x8b464e409f95be 0xc741918768815f 0x16bc01d827c81d7) (w 0x27e315809e8077 0xea077c02d0619 0xee12284b907ca 0x18445b2804b04f9))))) (q (q (q (q (w 0x18445b240f387ce 0x11fc24183de81ef 0x99c4b882728213 0x12b41f380d31642) (w 0xdc453f40d38862 0x2402085c3e70862 0x208c42981118016 0x8b447681ee8237)) (q (w 0xe40b7848b0226 0x3c0aa860313da 0x384056811e8073 0x1943fd800b080a) (w 0xacc07a80fb0086 0xd2056c74f018e 0x248c01ac60313da 0xc442c41138fb2))) (q (q (w 0x216c411800b0226 0x762018c11b015a 0x3c4764113801e 0x47e00782c48237) (w 0x3492092c00f194d 0x3c269412f801e 0x4d60078ce68267 0x13820a8c00f1a8d)) (q (w 0x3c0dc4153801e 0x49e007812682bb 0x5ba0b2c00f0bd9 0x3c23d416f801e) (w 0x2de00780b682eb 0x1f62007c00f03d9 0x42e01881090216 0xfd4630419d815a)))) (q (q (q (w 0x2b40188b47112e 0x2b84418419d833a 0x2b40ce88590216 0x252085c00b10a6) (w 0xc20cec4310212 0x232c42d40318036 0xc442c82b50016 0x10cc018c10b015a)) (q (w 0x42e03d87d0815b 0x44608882010061 0x1f320d4c18f11f5 0x183c0c7807b0532) (w 0x6bc0b6805a835f 0x2b608880ad0062 0x1f42088c07b1199 0x25920b6c81b0ac2))) (q (q (w 0x2c05681118222 0x2408540ad8062 0x6be43687308217 0x2c21982cb0221) (w 0x337a005c0ad0062 0xc625984af12da 0x10f423b86bb08bd 0x1b6c18f893f06e6)) (q (w 0x7cc40988470ff6 0x204c42c88f3107a 0x23fa056c85b0016 0x10f45fd82b5002a) (w 0x1b6c18f893f06e6 0x211c3fd883d03e6 0x259a00ac00b1026 0x1b4c254411186f6))))))) (q (q (q (q (q (q (w 0x44631081108363 0xc4197802f0f61 0x12c12283390ffa 0xbe0c884b90c0e) (w 0x214c0178a0d1061 0x1b7c0ab86330cda 0x208c3a7885b0fb2 0x6c421d845108aa)) (q (w 0xad442387fb0222 0x214c42d80ad002a 0x160c23b888c802b 0x216c42980ad002a) (w 0x320a00ac00b1026 0x33442d78315030a 0xbe36f836301d2 0xbe017807502a5))) (q (q (w 0x11a4017842d0e9d 0x2a34396893f0fb2 0x204c42988f3107a 0x174c0178d5d0016) (w 0xc7c2be883109d2 0x24fc0f987d908d2 0x23cc41e8a8d0e5a 0x204c429885b10b2)) (q (w 0x20f42be8a370016 0x2c409885911e6 0x18fa017c85b10a6 0xbc15a8621002a) (w 0x177c604401590b6 0x64412284fe805f 0x23e40b140318972 0xf2c6b7407583ca)))) (q (q (q (w 0x47407d40ad86be 0x2c7406e80c708e2 0x211c3fd885b01d3 0x315a088c00b1026) (w 0x2c6c0018b690bca 0xb8c0cb808d043a 0x75c09e8cd104fa 0xe6d184bd030e)) (q (w 0x2945cc89df0aed 0x5541d980fd0146 0x368c0018365092e 0xb8437040038fb2) (w 0x8bc007811b0c5a 0x204c23887d90006 0x62a001c85910b6 0x18845ea8c5b08ae))) (q (q (w 0x28e07e808a811b 0xc0a0808d10b5 0x211c3fd81110e9e 0x20f44118439002a) (w 0x19da001c00b1026 0x6ac3ec80a58322 0x216c0058813002a 0x337a001c8230006)) (q (w 0xb244bf859d01ca 0x5641eb80990472 0x21dc07d872d00ba 0xc334874f018e) (w 0x204c42c88f3002a 0x12743d840e58016 0x28dc418411199be 0xf442e281870af6))))) (q (q (q (q (w 0x8bc08885690ef6 0x180c0728151015a 0x20f400a80030cd2 0x2c409885911e6) (w 0x18bc0fb828c815b 0x28c10d8d1306d2 0x28e00a80bf0dbe 0x188446588510c79)) (q (w 0x4463b8874e81cb 0x1cb4051801d19bd 0x324061868103ce 0x1fec4e980fb017e) (w 0xad43198015108e 0x1f64001811102ae 0x28e0058813015a 0x38c66880fd0505))) (q (q (w 0x28e051885a81c7 0xbac34088bd0fa9 0x1fec3a780c70812 0x19403082b5108e) (w 0x2b400588130146 0x38c2408152815b 0x1f64056808b0526 0x28c66c83d700ba)) (q (w 0xe42d80150006 0x1a0200ac191025d 0x2b5c3ea406380c6 0xc441ec40a385d6) (w 0x1cc0bf83a5007e 0x9f201fc23305ce 0x1ec0014073820a 0x38e00587ca815b)))) (q (q (q (w 0x37415981bb03f5 0x1f4c3ee8b1d01be 0x2b43eb80e30f8e 0xc03d873a815b) (w 0x235442040ad815a 0x38e004881b0012 0x16e07186db00b5 0x63c09a822d0539)) (q (w 0x67c02d87dc81c7 0xc03d800b0006 0x4c202dc0030402 0x38a062c0c50252) (w 0x1dcc1ee84d706c6 0x16e45c384b31abe 0x4a40cc85e30bce 0x3141d681350352))) (q (q (w 0x16bc21b8da30cce 0xc4b280ad0156 0x2c0cf40ab80b6 0x11d407240c58006) (w 0x2d74109893f08ee 0xa071c48f022a 0x31408580e3121e 0xc02d80ad056a)) (q (w 0x16e00182010156 0x30ba02ac06b00a9 0x1a403940ab88e2 0xb64225814900d6) (w 0x1c640aa80890156 0x2c07a8b4901b6 0x243e880e90e76 0x3143e987cd0006)))))) (q (q (q (q (q (w 0x2e02d822f0f8e 0x2b7a039c50f131d 0x64c03987cf013e 0x8bc00581950d3e) (w 0x3a439d815103fe 0x1f1c02d82b713a6 0x17f43e980090fa2 0x3143e684710006)) (q (w 0x232005c7db0fba 0x1f1c039c47103a2 0x1f4c00487d1018a 0x1f3400587dd0006) (w 0x16d420180168017 0x56412d401782ae 0x2da044c0c70966 0xeac1e880110902))) (q (q (w 0x1cec1fe84030112 0x178c2f385fd002e 0xc21b82b7110e 0xc03d800b00b6) (w 0xc00487d08017 0x1f4c03987cc8013 0x199433587db0f8e 0xc062805b0016)) (q (w 0xc03d87dd0012 0x1dc49985c08007 0x260e382370ace 0x13b2005c24d0225) (w 0x77c67940178412 0x184023834a80b7 0x1b3c1bb832880e7 0x234c25481f508e6)))) (q (q (q (w 0x2ca41e1890111aa 0x11a4271407b8006 0x19c046caa10113 0xe43958b4d013f) (w 0x20441f380ab8dbe 0x2f442a874d006e 0x1fdc3eb8613016a 0xc106807b1076)) (q (w 0x104c127803a80f7 0x19dc10c874d1022 0x12e401880bd19a6 0x1fdc42186130322) (w 0x147459b8b111b2a 0x185c339807b0a12 0xe2c0bb403b8006 0x20d408781a10022))) (q (q (w 0x180c0678371059a 0x213c42e88f3102e 0x64430983c31006 0x234c23487530a8a) (w 0xfa03dc8570006 0x5bc1b1827d0b5e 0xf9c07b86df02aa 0xa446088170e62)) (q (w 0x1d4c234807b056a 0x19cc4808b2711a6 0x200c3ee86130322 0xec42b8841109e) (w 0xd2a01dc0030c2e 0x234a01fc32300c2 0xc2be8901003e 0xf9c30a80aa803f))))) (q (q (q (q (w 0x21543a680371022 0x2f4339801f0fae 0x83430b8407016a 0x205a00fc0030a2a) (w 0x1b7c01c407b806e 0x138c03387310073 0x1d4c1e183e70c2a 0x217442b88d308d2)) (q (w 0x1ee001885d00f6 0x3ac4ed86cd0409 0x139c10181c515a2 0x2424014890d162a) (w 0x10f403d82b5044a 0x19cc05e890111a6 0x200c3ee83c3007e 0x1454106801f10ae))) (q (q (w 0x7e00186170076 0x2d24014c0390e41 0x1840e4403b8f9a 0x32406186810c06) (w 0x14743f1803b017e 0x6443098b270e86 0xc3b187cd1042 0xec1e380288077)) (q (w 0x6443098b270e86 0xc3b187cd1042 0x11a413c816e8053 0x91425c8031042a) (w 0x168c40c8155111a 0x310c506821f0e42 0x209415a890d1182 0x209c40e84a90052)))) (q (q (q (w 0x2c9c3a186170ce6 0xc41081910c26 0x1d8a014c01f0f9a 0xa440d40398072) (w 0xe43904029803e 0x1d0c28e857d1722 0x208440e87e3017a 0x1e8c23040398006)) (q (w 0x232c3108b550cba 0x1b7401c8825056a 0x1f8c40e80bd0952 0x20842be80030a3a) (w 0x1f3441380290ce6 0x7e0018617003e 0x8e19480230da1 0x1d42014c75b107d))) (q (q (w 0x83c13e403984b2 0xfe308868a8077 0x1e343b281650fb5 0x4407a80bf07f6) (w 0x97457f848301b6 0xe4a03dc431130e 0x1940b680e10662 0x2fc07d80f500c2)) (q (w 0x110c247878d168e 0x7c247803f00f6 0x25442d7873c80f7 0x18540c8878d164e) (w 0x1f1c3f584ef0ffe 0xc00f861700f6 0x20c123801080f7 0x83c27d832f0157)))))))) (q (q (q (q (q (q (q (w 0x36c152804f010a 0x2b60ab80f509ce 0x2bc02080710e11 0x324061815d0d02) (w 0x1b7c1b180ad017e 0x55c009871f0f96 0x1f7c25480bd0e82 0x1ec40b88151016)) (q (w 0x139a03dc173003e 0x1cea056c0c7057e 0x2b44a180af8ac2 0x169c62140b78862) (w 0xbc405b88031592 0x147430b866d056a 0x223205bc6330006 0x168c359838d0eda))) (q (q (w 0x78c46586cb040a 0x330c4b3890d14aa 0x3163108423056a 0x1ec05b88170fbe) (w 0x1ee03d824b003e 0x64c12189b50151 0x1ab434c86a107fe 0x139c03080650396)) (q (w 0xc28e80fb01ea 0x1e3422140a98afa 0x123c05480b7817e 0x38e05f878c819f) (w 0x33c02d80b709cd 0x15f4001851d091e 0xef413b88a8816f 0x16416e8dbb076e)))) (q (q (q (w 0x123c05b80598a3a 0x1940af40b78006 0x992067c0fb00c2 0x3a6001888f039a) (w 0x266406d83790b31 0x3e411682e3032e 0x2fc06183ff02ba 0x16427280a90d5a)) (q (w 0xc247851d080e 0x2a402d8d1e8153 0x2e443a087cb0e3e 0x2dc40a80bd087e) (w 0xc28e8407003e 0x13aa054c07b0afa 0x3a2026c4e9009a 0x1443ee405b80b6))) (q (q (w 0x2f43a989ed000e 0x13945a4873102b2 0x38c40b84851006 0x7c054885d102e) (w 0xad4273400780f6 0x2a607080f880a3 0xc28e84070189 0x1464018050816f)) (q (w 0xdfc30380d3062d 0xf9c63083fb07fa 0x55c02880bf0862 0x200c05684850ea6) (w 0x2892028c0b7102e 0x10c463084270766 0x14400340ad890a 0x16a003c07b003e))))) (q (q (q (q (w 0x5cc00340518afa 0x914683809a800f 0x334419804b0972 0x98411f85cf1b76) (w 0x644309833d035a 0x2aa02dc00310ba 0x13c683808509f6 0xd8c02d82a51b7a)) (q (w 0x1cbc0ab86df0132 0x1f6c3368b49021a 0x1014014801f0c2e 0x16e0018007006e) (w 0x2faa03dc03710b9 0x172c1308dbb0396 0x1444d781010ba6 0x16c03d857d097e))) (q (q (w 0xc003851d035a 0xffc2d0834c80a3 0x3bc23083591786 0x78c36586dd0d5a) (w 0x92c15a851d1986 0x154c2a685550006 0x216029883480b7 0x5c4206805b1082)) (q (w 0x9942a5854d0486 0xad449280b904c2 0x118202dc14b091e 0xd6c4278a110c76) (w 0x217a04dc53b06a6 0x175457584bf15d2 0x9842a9882b0ba6 0xc7c15a89250172)))) (q (q (q (w 0x7c247805100b6 0x34dc27d4051800e 0x9140b18d0702c2 0x12c202dc04b0972) (w 0x2ae1d983bd0586 0x2de06180c91299 0x20ca055c0ab114d 0x224c04880ab00b6)) (q (w 0x1f6c3978099016e 0x55c009866d04aa 0x185c01b80290ea2 0x32405f851d080a) (w 0x6b402880c3018e 0x7c03d839d067a 0xc02009c003000e 0x4044bd8ad101e2))) (q (q (w 0x4c18f857d1a06 0x1474003833d00f6 0x4e02880c90006 0x4fc36b88390691) (w 0xc28e814700b7 0x147453480c48123 0x10433a40ab8006 0xa943728727009e)) (q (w 0x282c04d8749078e 0x31c06480ab1406 0x147453486330186 0xedc1a5404f8006) (w 0x147411d8bfb0636 0x26c1ff86e88137 0xc1c642862308c2 0x14744d1854d132a)))))) (q (q (q (q (q (w 0x95404282b50006 0xad4460873102b6 0x213c09c88410ea6 0x2fc00f848f009e) (w 0x4c31980c3018e 0x1474003805114d2 0x9c048404f8006 0xe746818c1b058e)) (q (w 0xc7c184851d0c42 0x22cc01d40278006 0xd8c04c80190666 0x185c41a86df0cda) (w 0x1f7420284e50c66 0xc7c58780270e62 0x2fea00cc0030a3a 0x25c56289dd105a))) (q (q (w 0xc2428e84b70a9a 0x82a01dc003063e 0xec00c40858462 0x29a402780270ea6) (w 0x32406380c30026 0x1c00f848f00a2 0x1f3a003c0030a3a 0x1c92009c7d100a6)) (q (w 0x3c404240199692 0x7c2b087d6804f 0x78c42b403b800e 0x5c4029882f019a) (w 0x20ec49282650a96 0x215415a87f71086 0x1d2027c003006e 0x1cac417823f0132)))) (q (q (q (w 0x1f540f3855b050e 0x19b416c837b115e 0x18840d288cb1886 0xad441d848f0c2e) (w 0x1fdc421803710aa 0x1182028c0031022 0x177437784c107c2 0x2a8c1208c59157e)) (q (w 0x19c43684d10476 0x1d615a8003017a 0x13c3eb805110ad 0x1c01d8811003e) (w 0x27b40418c608077 0x1fdc42180bd0e9a 0x20440718b490e56 0x12ba027c007003e))) (q (q (w 0x19b424281570862 0x204405e874d009e 0x210c3fb801f0c2e 0x2252027c003000e) (w 0x1c7449d889d040e 0x145409b8c1b058e 0x146001814b063e 0x17542ee8b830365)) (q (w 0x53c3de8bfb00b6 0x1b5c1ae80c9018e 0x4dc60d82c700a2 0xc511831f0a2a) (w 0x13c01b885510ae 0x210c3fb801f091e 0x1e001803b000e 0x23200fc0590099))))) (q (q (q (q (w 0x1844044403b878a 0x20545f28aa107ce 0x1360338093104a 0xc4a027c3510005) (w 0x27a02cc83f0196 0x1d1c01a87250d82 0x206c3f5883f017a 0x5202dc3e7007e)) (q (w 0x13dc0b88297046a 0x18403280db01c2 0x6ac07d80f500ba 0x4403e8d528107) (w 0x3b44f682d102ea 0x68c1a4407d838e 0x2a6c249408581f2 0x2141ff87030dae))) (q (q (w 0xc1455c80230776 0x20c06480c3013a 0x226c4a240238b3e 0x441c88651059a) (w 0x544f682d10ad6 0x2f4011874301da 0x64411e83e7007e 0x8e02d86030356)) (q (w 0x1cf431b8da304f9 0x174593871b0552 0x2e2c3f18a5d12a2 0x185c01182f509de) (w 0x16c0c8803f0006 0x7468980108047 0x540aa80bf00ee 0x434397808301da)))) (q (q (q (w 0x8f401187ff009a 0x1c02d81ab0322 0x297438f401d809e 0x2fc1fd8127060a) (w 0xc05e80390106 0xa400388150fbe 0x185c00e8439100e 0x16200ec003009e)) (q (w 0x158400e40238fd6 0x1cc6ce4039809e 0xc141d982a5013a 0xaec2e385f11a8a) (w 0x7fc11785930522 0x20243a0860302a2 0x20540598b270cd2 0x64401c86130fbe))) (q (q (w 0x1c00e80230356 0x174154401d809e 0x8e5a480fb0e62 0x297401cc0350e61) (w 0x1d4c011809d060a 0x21744138139164e 0x205c0c8861307ce 0x158440b404d9082)) (q (w 0x1c027801d009a 0x104070401d82e6 0x9f406480c310da 0xd436f80190e4a) (w 0x2f43a383710fa2 0x202c3f580031b02 0xe3a00cc0030b1e 0x237c39d84b90522))))))) (q (q (q (q (q (q (w 0x18440018603017a 0x1f1c003801d0032 0x1b406a8010806b 0x12e40c082910226) (w 0xc01a89cf04de 0x1c00e80190c22 0x12c1548722806b 0x29c27b827d02e2)) (q (w 0x10bc1a7833101c2 0x36c24b84690852 0x17403080650686 0x184428d80fb01ea) (w 0x1060018b4907ce 0x1d0c25c8a79071d 0x2c1f8404d9032 0x12e40c0838914f2))) (q (q (w 0x180c0c8823d0c22 0x542b4807c8017 0x2a244f680ed0022 0x13402080bf0016) (w 0x15c11e8603164e 0x142430880350322 0x7400c80030a36 0x624477400b800e)) (q (w 0x29e409985910226 0xc3c3e586130062 0x12e42b1818118ea 0x2c40a88090c06) (w 0x64001851b0a12 0x3a005c007003a 0xfd456e85c90c5a 0x225c5a3819d158e)))) (q (q (q (w 0x14240f886030cd2 0x121400680f2801f 0x3c40a89cf0862 0x1c00c800b0006) (w 0x1f6a005c173003a 0xc2028029014a 0x1dc6838014801b 0xf5c11c803d00e2)) (q (w 0x884645400f8356 0x76c3ea80a305de 0x36c06f80150d02 0x2d2443689530186) (w 0x1cba00cc1ab00ce 0x1f6c0868019001e 0x6b401b800d104a 0x101401481ab067a))) (q (q (w 0x2174001800b000e 0x2e001800b006e 0x5cc006c0b50f99 0x2d2007c00b0f8e) (w 0x8fc073401982e6 0x1fac3ef85d70322 0x188400c82f905f6 0xc641d98bce8033)) (q (w 0xa840a285c9098a 0x17cc0ed823516a6 0x3b42098015047e 0x232c16c854b06f6) (w 0x69416e82db12ce 0x6ac0c8866f056a 0x643f1881b100e 0x1c2cf8617001e))))) (q (q (q (q (w 0xc00586210c66 0x36c4368718801f 0x121463088dd07ae 0x1f2c01f800706d6) (w 0xd2200cc00f02e6 0xffc28d8d9d008e 0x1ab40a28243098a 0x78c38e826104ca)) (q (w 0x232c310896706f6 0x5200ec003056a 0x6ac0c0804b011e 0xd5c32e89188053) (w 0x258c35986ef08c2 0x2f416d80291012 0x15843ef880b034a 0x259c46581e306f6))) (q (q (w 0x167c00c8173056a 0x123c0058621000e 0x2ef440e400f801e 0x1f1c00640198a7a) (w 0x48c178400d8496 0x92c5a4871d0296 0x32d2018c621056a 0x258c09788190096)) (q (w 0x1f540d5819103b6 0x69405a88af1036 0xad4465837b0496 0x2e5c006862112ce) (w 0x1f52006c59f0062 0xb6c00e88af044a 0x232c1bd824b034a 0xc63108967056a)))) (q (q (q (w 0x11a45938b810959 0x2dfc5ca86130322 0xc43e387eb09de 0x167c30b800d091e) (w 0x2c003800f0006 0x3e033803a801b 0x3c14b80550e61 0x21ac00a86df046a)) (q (w 0xf9c07687530272 0xa440b86130356 0xc420895d0fba 0xf5c0d74015904e) (w 0x1d4c46e8c6101b6 0x12144278803017a 0x210400a88170c22 0x56006800b000e))) (q (q (w 0x30c551802f09e9 0xa61ae86d70192 0x50423782ed031a 0x92c15a87eb1036) (w 0x1f740148022805f 0x50409c846f05da 0xbc1258803104e 0x54006800b000e)) (q (w 0xa602a82a88047 0x37c26880750949 0x21b42d289530186 0xa439880671692) (w 0x2f43a987dd0dbe 0xad42cf88030272 0x92c0118841091e 0x1c00680150016)))))) (q (q (q (q (q (w 0x3621880948017 0x12dc39989e305dd 0x1a6435b8ccd0456 0xc35686a917d6) (w 0x8e03f8a76802b 0xa9c12180b10029 0x2d240b980cf01c2 0x19403088bd01ea)) (q (w 0xc28a802301f6 0x2fac2348a46802b 0x185427683e70852 0x1f1c17d84ef0fbe) (w 0x184011801505ee 0x3d407d88bd01b6 0xc0b985150c2e 0x5600580070b3e))) (q (q (w 0x2140a686cb0619 0xd8416d87d5115a 0x30c06482f105d6 0xc0b985150046) (w 0xc8c022820a8053 0x1ab4365868107fe 0xa41538c8b005f 0x8c06180c902e6)) (q (w 0x27aa014c0030a2a 0x64c55784eb067e 0x145403081950d3e 0xd0407c40318006) (w 0x77412f85d30062 0xa4158806f05e2 0x145401180c30192 0xf9c45540298006)))) (q (q (q (w 0xa427787df0ffe 0xa605f80030c2e 0x1b2c34083230415 0xb6c3ea8361029a) (w 0x145417582f105ba 0x30c06480030063 0x145401786b0806b 0xc28a8023005f)) (q (w 0x5cc01a8023854e 0x3aa01ac0c30192 0xcfc32d837d088e 0x2abc07f84eb0676) (w 0x1a3c07c82e51522 0x19ec07086ef0d3e 0xc28a8ad1032a 0xee06180c70192))) (q (q (w 0x175401d832301b1 0x78412f85cf0ba6 0x1bc17881e903ba 0x6fc0e0851502e6) (w 0xa401a80030562 0x1c2cf800b002a 0x1ffc00d873c806b 0xa401a87e30fbe)) (q (w 0x1c2cf8015018e 0x1a8465440158016 0x1ab40a282f7000a 0x14540a5871d003a) (w 0x232c621837b010e 0xba00dc003056a 0x30c064808714aa 0x5411280030036))))) (q (q (q (q (w 0x1c2cf800b02e6 0x9041128bea8037 0x1417d8b1f09da 0x54043801b05ee) (w 0xc005851502e6 0x8e4040808a802b 0x205c00dc7310ea6 0x13943ee80fb00ba)) (q (w 0x2c00380bd1692 0x174056401d802a 0x6c0768753104e 0x54427801c8037) (w 0x1d4c0078038803b 0x1f7440b861507ce 0x213c40180bd10ba 0x205a014c0030a2a))) (q (q (w 0x2174014882701c6 0x1141b080a88053 0x45c1788225052a 0x213c15a80c30192) (w 0xbe00185151006 0x1d4c41380670159 0x1f7440b80ed0036 0x2f400e8029005e)) (q (w 0x167c00a884f1006 0x2c28a84e5000e 0xdc41240158006 0x2f5423787288037) (w 0x9fc3ed401d88e2 0x9f4481820e8053 0x1c403c81251a0e 0x8e41eb803d00ee)))) (q (q (q (w 0xa401b872f0dbe 0x2d24012801d0036 0x2f460d840500a2 0x6e001831f0612) (w 0x7600180230061 0x1e142ea80271341 0x7a417881dd04be 0x324511801d0562)) (q (w 0xc18f83090a2a 0x82a00dc59f0036 0x1a6c33a86cb00c2 0x124193401d8d2a) (w 0x175451884ed1342 0x14540bd82630ba6 0x8e001831f0612 0x174c518832709d9))) (q (q (w 0xb41328263057a 0x145400080650692 0xc0a5831f0612 0x8c15e83208003) (w 0x52c0de8001003a 0xc5118515063e 0x6c001859f00f6 0xe6400b81b48003)) (q (w 0x26844bd85d107c2 0x288c18f85151336 0x65465540178006 0x32400b80df004e) (w 0xc7c2cf801b0002 0x1632000c0030a2a 0x1a9c5f587070e3a 0x13b4640814b0412))))))))) (q (q (q (q (q (q (w 0xcf459a8a691462 0x41aa800505f6 0x167c00a831f0612 0xc0058515000e) (w 0x2a643c186d28003 0x9ea001c99f0d1a 0x18840a28bc70a36 0x232c0f182db06f6)) (q (w 0x3ea002c1f91886 0x32003c0f50086 0x6b40b9400b890a 0x1c06e8062801b) (w 0x1a42003c0f501f6 0x2ac4008401588ae 0x306c49d401186d2 0xa3c59f4017946e))) (q (q (w 0x41a3401b8002 0xa4415585b30226 0x184425c826d04de 0xbfa00ec00104e2) (w 0x48401440238002 0x9e0008405004b 0x4aa016c0010241 0x4117819900d2)) (q (w 0x40c0108084805f 0xd7436b869307fe 0xbac16d899f0d1a 0x21bc017827d014e) (w 0x1f346c5800f0e32 0x1f1c3e887dd0e76 0x1944152811f005a 0x12d418283150036)))) (q (q (q (w 0x2da417e85e50bd6 0x6742b18187003a 0xf9c0c1803704e2 0x6dc0fd400f8002) (w 0x59c39d82230006 0xf0c3398497066a 0x43eb87c7091e 0xef421d84788037)) (q (w 0x14dc1a285b3101e 0x109c01f8319065a 0x3d413e80db08d6 0x3440848305061e) (w 0x2d1c2188897017e 0x185c00d87cd0f1a 0xdc3ee87c707ce 0xb46ca80010fae))) (q (q (w 0x94011800d001e 0x40d3400d8002 0xb4010c7d9001f 0x4181400d801a) (w 0xc61c681c2804b 0x914029829b09bd 0x60c006863304e2 0x1ac64140358002)) (q (w 0x44c017827d062a 0xb3c14581550012 0x61c0c182710066 0xd468440098002) (w 0x3431984b900a6 0xbe00080330306 0x23d45da837502d5 0x294c22d82110d1a))))) (q (q (q (q (w 0x117447a40358c42 0x145452140378aa6 0x5422886a702d2 0x125423787050032) (w 0x123c2388bbd05be 0x295444e40158c42 0xb0409b8c1b058e 0x114409d4019863e)) (q (w 0x188448088d31222 0x2600e80088073 0x243eb8d950071 0x295452981430e32) (w 0x1f4c3e386330cde 0x1f743e586210f9a 0x240401a4009801a 0x1f74004873b08b6))) (q (q (w 0x1f343e3800d097a 0x11c446980148013 0x1f3400687c70fba 0x7a40a240098012) (w 0x29544658c4308ba 0x1f4404389c3002b 0x18cc25e87d7003a 0x343e5802b0e76)) (q (w 0x12ba00ec0010fba 0x7ac336848502b2 0xac00e859f0c66 0x3400487cb0862) (w 0xae4072401d8002 0x28200ccc1b0032 0x66c2c982a50ca6 0x6042a581131886)))) (q (q (q (w 0x3425e87d10026 0x60c01982710516 0x6401ac001030e 0x343e987c70fae) (w 0xbc3e84019822a 0x55c00c859f0232 0x1f4c3e382710062 0x4019800d091e)) (q (w 0x286400a40198fba 0x1cec31989751386 0x3425e859f0c42 0x232c22a8656802b) (w 0x25d44e1822314aa 0xdc3e987c70c66 0x543eb839d0e76 0x123c00c87dd001a))) (q (q (w 0x310c01a89c2802b 0x3654009854b0fba 0x60c00e80150a2a 0x240068633097a) (w 0x4181802d0002 0x40194009801e 0x4e00080d0801b 0x5e200ac00101ad)) (q (w 0x412840198002 0xbe000826a803b 0xa3a019c0010491 0x408f40358002) (w 0xe600082e8806f 0xaa01dc00104ad 0x4169402b8002 0x106000817c807b)))))) (q (q (q (q (q (w 0x214a000c0010141 0x2ec44e4043801e 0x1f52022c0670b4a 0x48c17782dd04d2) (w 0x29544b18a530286 0x1c62023c62105da 0xe4182815514ba 0x241f38035007a)) (q (w 0x13241858018806b 0x6dc50c85cb098e 0xbbc175806f1452 0x6637e869b133e) (w 0xcc316829f0545 0xfc14880370226 0x107425a84b70fa2 0x1f540db81db05e2))) (q (q (w 0xc00c82d905ba 0x11c3ed80350e76 0x1f3c3e987d711be 0x241f3802f0f8e) (w 0xbb413486b08007 0x1f2c00187d88033 0x5413e40038f9a 0xb400140138026)) (q (w 0x1f6c52a80188007 0x89c11181730036 0xf0c28e88d302ce 0x1f6400187c70b3e) (w 0x44a001c02d0f9a 0xb43e540158082 0xe00780028033 0xb6c1dc82df002d)))) (q (q (q (w 0x11c428684b710ca 0x2401d40178c42 0xc01380248037 0x5c4b18d988067) (w 0x188423887c70f9e 0xcc001802d0012 0x127a00bc00f004a 0x145c5ff8a0d0e1e)) (q (w 0x188431984711412 0x6c01280090a9a 0x3c01980170006 0xc01687cc8007) (w 0x5e00e80c08007 0x2e001800b0045 0x11200ec02d11bd 0x2954091845d08aa))) (q (q (w 0x270c4ba88cb03c6 0xc3e3802b015e 0x6c31089630c66 0x740b9800b005a) (w 0xb43eb80190012 0x6601687d68017 0x9200ec00f1025 0x5e0058003002e)) (q (w 0x5e00b800b0039 0x2e00b800b0085 0x39200bc4050051 0x21c60d8d570c92) (w 0x2c001848f04ea 0x7600d862112c6 0x41c00082910029 0x4b42f385f50be2))))) (q (q (q (w 0x143e882a50072 0x340ab8031003a 0x1f1c0058003022a 0x1f4c00d862112c6) (w 0x17a000c009005e 0x48c003887501be 0x2df44ba82db0faa 0x18844b187c70e76)) (q (w 0x43e9801b0016 0x6016800b002e 0xb4000800911bd 0x600c800f004a) (w 0x7a002c0090f9d 0x15f425b8551087e 0xc247851702e6 0xa1400940078002))) (q (q (w 0x1e341f38431017e 0x1f6c00387d10006 0x163ec87c7000a 0x1f3c157802b0e75) (w 0x1f1c000800302e6 0xb43ec80050012 0x9c01687cb001e 0x1c6404c8010800b)) (q (w 0x270c00681570f02 0x1f3c47e8c43054a 0x42cf866d0006 0x2430b80050c66) (w 0x1f740168021005a 0x5a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h16 h20 h27 h28 h32 h36 h44 h58 h59 h64 h79 h92 h100 h106 h110 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2710728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1130 21),(R (R u106 Z2168 106) u110 110),(R u121 Z2977 121)⟩,⟨Z300,(R u92 Z1424 92),(R u79 Z2412 79),Z3325⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 (R u65 Z1703 65) 101),Z2643,Z3820⟩,⟨Z922,(R u101 Z1934 101),Z2813,Z4009⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4137,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1190 32),Z2206,(R u57 Z3106 57)⟩,⟨Z403,(R u85 Z1493 85),Z2469,Z3501⟩,⟨Z698,(R u36 Z1774 36),Z2675,Z3909⟩,⟨Z972,(R u101 Z1986 101),Z2862,(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z88,(R Z4153 u127 127),Z88,Z88⟩,(R u57 Z1242 57),(R u37 Z2284 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z460 12),Z1520,Z2548,Z3610⟩,⟨(R u79 Z763 79),(R u36 Z1831 36),(R u37 (R u21 Z2720 21) 37),Z3951⟩,⟨(R u21 Z1046 21),Z2026,Z2907,Z4047⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2351 u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),(R u79 Z1591 79),Z2592,Z3694⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2778,Z3989⟩,⟨(R u21 Z1079 21),(R u57 Z2076 57),(R u121 Z2934 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4125,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),Z2183,(R u121 Z2981 121)⟩,⟨(R u79 Z334 79),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R u79 Z2421 79),Z3415⟩,⟨(R u79 Z648 79),(R u36 Z1725 36),Z2647,Z3854⟩,⟨Z929,(R Z1957 u110 110),Z2824,Z4013⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1202 32),Z2219,(R u57 Z3118 57)⟩,⟨(R u1 Z408 1),(R u32 Z1503 32),Z2480,Z3517⟩,⟨Z709,Z1791,Z2682,Z3913⟩,⟨Z983,(R u101 Z1996 101),(R (R Z2880 u64 64) u184 184),(R Z4032 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3199⟩,⟨(R u12 Z473 12),Z1536,(R (R Z2563 u58 58) u178 178),Z3635⟩,⟨(R u79 Z771 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),Z3955⟩,⟨(R u85 Z1061 85),Z2035,Z2911,(R Z4052 u27 27)⟩⟩,⟨⟨Z173,(R u92 Z1325 92),Z2382,Z3304⟩,⟨(R u79 Z555 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3745⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),Z2793,Z3997⟩,⟨(R u21 Z1085 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z2938 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R u79 Z346 79),(R u21 Z1449 21),Z2437,Z3447⟩,⟨(R u79 Z660 79),(R u106 Z1756 106),Z2652,Z3898⟩,⟨Z936,(R u37 Z1961 37),Z2838,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4145,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1218,(R u106 Z2250 106),(R Z3155 u127 127)⟩,⟨(R u1 Z421 1),(R u32 Z1511 32),(R Z2485 u110 110),Z3524⟩,⟨(R Z722 u110 110),Z1811,Z2691,(R Z3917 u127 127)⟩,⟨(R u92 Z1024 92),Z2009,Z2887,Z4037⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4161 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1280 121),Z2332,(R Z3209 u110 110)⟩,⟨(R u106 Z495 106),Z1546,Z2577,Z3651⟩,⟨(R u79 Z775 79),(R u37 Z1875 37),Z2766,Z3959⟩,⟨(R u85 Z1066 85),Z2051,(R u57 Z2926 57),(R Z4058 u27 27)⟩⟩,⟨⟨Z284,Z1339,Z2388,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u12 Z567 12),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2623,Z3752⟩,⟨Z883,(R u37 Z1906 37),Z2797,Z4001⟩,⟨(R u85 Z1107 85),(R u121 Z2109 121),(R u121 Z2942 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),Z2202,(R u92 Z3088 92)⟩,⟨(R (R Z379 u16 16) u136 136),(R u85 Z1481 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3491⟩,⟨Z690,Z1765,(R u36 Z2659 36),(R Z3902 u27 27)⟩,⟨Z968,(R u37 Z1972 37),(R Z2853 u127 127),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4149,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1227,(R (R Z2274 u76 76) u100 100),Z3178⟩,⟨(R u65 Z440 65),(R u32 Z1515 32),(R u121 Z2516 121),Z3551⟩,⟨(R u79 Z754 79),(R u36 Z1819 36),Z2700,Z3944⟩,⟨(R u92 Z1033 92),Z2019,Z2897,Z4043⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1294,Z2344,Z3227⟩,⟨(R Z506 u76 76),Z1553,Z2588,Z3666⟩,⟨(R u79 Z812 79),(R u37 Z1882 37),Z2770,Z3983⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2058 u100 100),(R u121 Z2930 121),(R Z4062 u27 27)⟩⟩,⟨⟨Z288,(R u92 Z1372 92),(R Z2404 u15 15),Z3319⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2636,Z3811⟩,⟨(R Z904 u20 20),(R u37 Z1911 37),Z2803,Z4005⟩,⟨(R u85 Z1111 85),(R (R u106 Z2164 106) u110 110),(R u121 Z2973 121),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4101 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1131 21),(R (R u106 Z2169 106) u110 110),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R (R Z322 u5 5) u15 15),(R u92 Z1429 92),Z2413,Z3327⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 (R u65 Z1704 65) 101),Z2644,Z3821⟩,⟨Z924,(R u101 Z1937 101),Z2814,Z4010⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1191 32),Z2214,(R u57 Z3111 57)⟩,⟨Z404,Z1496,Z2470,Z3503⟩,⟨Z700,(R u36 Z1775 36),Z2677,Z3910⟩,⟨Z979,(R u101 Z1987 101),Z2863,(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4154,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),(R u37 Z2287 37),Z3186⟩,⟨(R u12 Z462 12),Z1525,Z2551,Z3612⟩,⟨(R u79 Z764 79),(R u36 Z1837 36),(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨(R u21 Z1057 21),(R u36 Z2028 36),Z2908,Z4048⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2352 u42 42),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R u79 Z1596 79),Z2593,Z3701⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2790,Z3990⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),(R u121 Z2935 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4126,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1144 21),Z2185,(R u121 (R u106 Z2982 106) 121)⟩,⟨(R u79 Z335 79),(R (R u92 (R Z1445 u76 76) 92) u96 96),(R u79 Z2426 79),Z3417⟩,⟨Z651,(R u36 Z1728 36),Z2648,Z3866⟩,⟨Z930,Z1958,Z2829,Z4014⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1205 u20 20),Z2220,(R u121 Z3137 121)⟩,⟨(R u1 Z414 1),(R u32 Z1504 32),(R Z2482 u110 110),Z3519⟩,⟨(R Z719 u110 110),Z1808,Z2684,Z3914⟩,⟨Z985,(R u101 Z1997 101),(R (R Z2881 u64 64) u184 184),(R (R Z4033 u20 20) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),(R u101 Z2317 101),(R Z3205 u110 110)⟩,⟨(R Z484 u42 42),Z1543,(R (R Z2565 u58 58) u178 178),Z3639⟩,⟨(R u79 Z772 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2753,Z3956⟩,⟨(R u85 Z1062 85),Z2045,(R u57 Z2923 57),(R Z4055 u27 27)⟩⟩,⟨⟨Z179,(R u92 Z1326 92),Z2383,Z3307⟩,⟨(R u79 Z556 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3746⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),Z2794,Z3998⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z2939 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z353,(R u21 Z1456 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3449⟩,⟨(R Z669 u69 69),Z1757,(R u36 Z2653 36),Z3899⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1969 37),Z2839,(R (R Z4018 u20 20) u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1220,(R u106 Z2252 106),Z3158⟩,⟨(R Z429 u137 137),(R u32 Z1512 32),(R Z2487 u110 110),Z3525⟩,⟨(R Z723 u110 110),(R Z1812 u100 100),(R Z2696 u100 100),Z3941⟩,⟨(R u92 Z1026 92),Z2011,Z2888,Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4162,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1282,Z2333,(R Z3210 u110 110)⟩,⟨(R u106 Z503 106),(R Z1547 u96 96),Z2579,Z3661⟩,⟨(R u79 Z776 79),(R u37 Z1876 37),Z2767,(R Z3960 u127 127)⟩,⟨(R u85 Z1068 85),Z2052,(R u57 Z2927 57),(R Z4059 u27 27)⟩⟩,⟨⟨Z285,(R u92 Z1368 92),Z2390,(R (R Z3315 u96 96) u127 127)⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1659,Z2626,Z3754⟩,⟨Z900,(R u37 Z1907 37),Z2798,Z4002⟩,⟨(R u85 Z1108 85),(R u106 Z2145 106),(R u121 Z2943 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),Z2203,(R u92 Z3097 92)⟩,⟨Z400,(R u85 Z1482 85),Z2466,Z3495⟩,⟨(R (R Z692 u16 16) u142 142),(R u36 Z1770 36),(R u36 Z2661 36),Z3904⟩,⟨Z969,(R u37 Z1974 37),(R Z2856 u127 127),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1233 u96 96),Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u32 Z1516 32),Z2537,Z3560⟩,⟨(R u79 Z757 79),(R u36 Z1822 36),(R u37 (R u21 Z2710 21) 37),(R Z3945 u27 27)⟩,⟨(R u92 Z1035 92),(R u36 Z2022 36),Z2898,Z4044⟩⟩,⟨⟨⟨Z139,(R Z4166 u127 127),Z139,Z139⟩,Z1296,Z2345,Z3231⟩,⟨Z512,(R u32 Z1557 32),Z2589,Z3668⟩,⟨Z818,(R u37 Z1885 37),Z2771,Z3984⟩,⟨Z1076,(R Z2059 u100 100),(R u121 Z2931 121),(R Z4063 u27 27)⟩⟩,⟨⟨Z290,(R u92 Z1375 92),(R Z2406 u15 15),Z3321⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2639,Z3813⟩,⟨(R Z906 u20 20),(R u37 Z1913 37),Z2806,Z4006⟩,⟨(R u85 Z1112 85),(R (R u106 Z2165 106) u110 110),(R u121 Z2974 121),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4102 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1133 21),Z2170,(R u121 Z2979 121)⟩,⟨(R u79 Z331 79),(R u92 Z1435 92),(R u79 Z2415 79),Z3328⟩,⟨(R u79 Z645 79),Z1712,Z2645,Z3823⟩,⟨Z925,(R u101 Z1938 101),Z2815,Z4011⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1196 32),Z2217,(R u57 Z3112 57)⟩,⟨Z405,Z1500,Z2471,Z3505⟩,⟨Z703,Z1782,Z2678,Z3911⟩,⟨Z980,(R u101 Z1988 101),Z2872,(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1256 u27 27),(R u37 Z2290 37),Z3188⟩,⟨(R u12 Z470 12),Z1532,Z2560,Z3613⟩,⟨(R u79 Z766 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z3953⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2029 36),Z2909,(R Z4049 u127 127)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3301⟩,⟨(R u79 Z551 79),(R (R Z1601 u96 96) u127 127),Z2594,Z3742⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z2791,Z3991⟩,⟨(R u21 Z1081 21),(R Z2086 u42 42),(R u121 Z2936 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4127,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1154 u151 151),Z2188,(R u121 Z3027 121)⟩,⟨(R u79 Z343 79),(R (R u92 (R Z1446 u76 76) 92) u96 96),(R Z2429 u127 127),Z3427⟩,⟨(R u79 Z656 79),(R Z1737 u42 42),Z2649,Z3868⟩,⟨Z932,(R u37 Z1959 37),Z2830,(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4143,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1214,Z2221,(R u121 Z3138 121)⟩,⟨(R u1 Z417 1),Z1507,(R Z2483 u110 110),Z3521⟩,⟨(R Z720 u110 110),Z1809,Z2686,Z3915⟩,⟨(R u92 Z1017 92),(R u101 Z1998 101),(R (R Z2884 u64 64) u184 184),(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4159,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1274 121),(R u101 Z2322 101),(R Z3207 u110 110)⟩,⟨Z491,Z1544,(R (R Z2566 u58 58) u178 178),Z3641⟩,⟨(R u79 Z773 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2764,Z3957⟩,⟨(R u85 Z1064 85),Z2046,(R u57 Z2924 57),(R Z4056 u27 27)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u92 Z1328 92),Z2385,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u79 Z557 79),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3747⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2795,Z3999⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z2940 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z372,(R u21 Z1462 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3488⟩,⟨Z671,(R u106 Z1758 106),(R u36 Z2655 36),(R Z3900 u20 20)⟩,⟨(R (R Z960 u20 20) u27 27),(R u37 Z1970 37),Z2842,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4147 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1221,Z2255,Z3166⟩,⟨(R u65 Z434 65),(R u32 Z1513 32),Z2488,Z3545⟩,⟨(R u79 Z752 79),(R Z1813 u100 100),(R Z2697 u100 100),Z3942⟩,⟨(R u92 Z1029 92),(R u36 Z2016 36),Z2889,Z4041⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4163,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2339,Z3225⟩,⟨(R u106 Z504 106),(R Z1548 u96 96),Z2583,Z3663⟩,⟨(R u79 Z805 79),(R u37 Z1878 37),Z2768,(R Z3981 u20 20)⟩,⟨(R u85 Z1069 85),Z2053,(R u57 Z2928 57),(R Z4060 u27 27)⟩⟩,⟨⟨Z286,(R u92 Z1369 92),Z2394,Z3317⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2627,Z3756⟩,⟨Z901,(R u37 Z1908 37),Z2799,Z4003⟩,⟨(R u85 Z1109 85),(R u106 Z2147 106),(R u121 Z2944 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4135,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1180,Z2204,Z3099⟩,⟨Z401,(R u85 Z1488 85),Z2467,Z3496⟩,⟨(R (R Z693 u16 16) u142 142),(R u36 Z1771 36),(R u36 Z2664 36),Z3905⟩,⟨Z970,(R Z1983 u167 167),(R Z2858 u127 127),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1234 u96 96),(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z455,Z1518,Z2541,Z3602⟩,⟨(R u79 Z759 79),(R u36 Z1824 36),(R u37 (R u21 Z2716 21) 37),Z3947⟩,⟨Z1038,(R u36 Z2023 36),Z2901,Z4045⟩⟩,⟨⟨⟨Z141,(R Z4167 u127 127),Z141,Z141⟩,Z1305,Z2349,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z516 12),(R u32 Z1562 32),Z2590,Z3670⟩,⟨(R (R Z829 u76 76) u96 96),(R u37 (R Z1888 u5 5) 37),Z2776,(R Z3985 u27 27)⟩,⟨(R u21 Z1077 21),(R Z2060 u100 100),(R u121 Z2932 121),(R (R Z4064 u27 27) u127 127)⟩⟩,⟨⟨Z293,Z1393,(R Z2408 u15 15),Z3322⟩,⟨Z618,(R u101 (R u65 Z1692 65) 101),Z2641,Z3816⟩,⟨Z920,(R Z1931 u166 166),Z2811,Z4007⟩,⟨Z1128,(R (R u106 Z2166 106) u110 110),(R u121 (R u106 Z2975 106) 121),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4124,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1140 21),Z2181,(R u121 (R u106 Z2980 106) 121)⟩,⟨Z332,(R (R u92 (R Z1441 u76 76) 92) u96 96),(R u79 Z2417 79),Z3384⟩,⟨(R u79 Z647 79),(R u36 Z1724 36),Z2646,Z3825⟩,⟨Z927,(R u101 Z1941 101),Z2823,Z4012⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4140 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1197 32),Z2218,(R u57 Z3117 57)⟩,⟨Z406,(R u32 Z1501 32),Z2478,Z3506⟩,⟨Z705,Z1785,Z2680,Z3912⟩,⟨Z982,(R u101 Z1995 101),Z2875,(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1265 121),(R Z2299 u173 173),Z3193⟩,⟨(R u12 Z471 12),Z1533,(R (R Z2562 u58 58) u178 178),Z3632⟩,⟨(R u79 Z770 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z3954⟩,⟨(R u85 Z1060 85),(R u36 Z2030 36),Z2910,(R Z4051 u27 27)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1319,(R Z2355 u42 42),Z3302⟩,⟨Z554,(R u32 Z1608 32),Z2613,Z3743⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),Z2792,Z3992⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z2937 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1156 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3028 121)⟩,⟨(R u79 Z344 79),Z1447,Z2435,Z3445⟩,⟨(R u79 Z657 79),(R u106 Z1755 106),(R u36 Z2650 36),Z3896⟩,⟨Z934,(R u37 Z1960 37),Z2832,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4144,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1215,Z2222,(R u121 Z3150 121)⟩,⟨(R u1 Z420 1),Z1510,(R Z2484 u110 110),Z3522⟩,⟨(R Z721 u110 110),Z1810,Z2688,Z3916⟩,⟨(R u92 Z1020 92),(R u101 Z2000 101),(R (R Z2885 u64 64) u184 184),Z4036⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4160 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1277 121),(R Z2325 u110 110),(R Z3208 u110 110)⟩,⟨(R u106 Z492 106),Z1545,(R (R Z2567 u58 58) u178 178),Z3649⟩,⟨(R u79 Z774 79),(R u37 Z1874 37),Z2765,Z3958⟩,⟨(R u85 Z1065 85),Z2047,(R u57 Z2925 57),(R Z4057 u27 27)⟩⟩,⟨⟨Z247,Z1331,Z2387,(R (R Z3313 u96 96) u127 127)⟩,⟨Z558,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3749⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,Z2796,Z4000⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),(R u121 Z2941 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4132 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),Z2201,Z3052⟩,⟨(R (R Z378 u16 16) u136 136),(R u85 Z1475 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3489⟩,⟨Z688,(R Z1761 u100 100),Z2658,Z3901⟩,⟨Z967,(R u37 Z1971 37),Z2851,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1224,(R u106 Z2261 106),Z3167⟩,⟨(R u65 Z437 65),(R u32 Z1514 32),(R u57 Z2490 57),Z3546⟩,⟨(R u79 Z753 79),(R Z1814 u100 100),(R Z2699 u100 100),(R Z3943 u20 20)⟩,⟨(R u92 Z1030 92),(R u36 Z2017 36),Z2893,Z4042⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4164 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,Z2343,Z3226⟩,⟨(R u106 Z505 106),(R Z1550 u96 96),Z2586,Z3665⟩,⟨(R u79 Z807 79),(R u37 Z1879 37),Z2769,(R Z3982 u20 20)⟩,⟨(R u85 Z1073 85),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4061 u27 27)⟩⟩,⟨⟨Z287,(R u92 Z1370 92),Z2399,Z3318⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2630,Z3810⟩,⟨Z903,(R u37 Z1910 37),Z2802,Z4004⟩,⟨(R u85 Z1110 85),(R u106 Z2158 106),(R u121 Z2945 121),Z4095⟩⟩⟩,⟨⟨⟨⟨Z35,Z4136,Z35,Z35⟩,Z1182,Z2205,Z3105⟩,⟨Z402,(R u85 Z1490 85),Z2468,Z3500⟩,⟨(R (R Z694 u16 16) u142 142),(R u36 Z1773 36),Z2674,Z3908⟩,⟨Z971,(R u101 Z1985 101),Z2859,(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,Z1235,(R u37 Z2281 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z459,Z1519,Z2547,Z3608⟩,⟨(R u79 Z761 79),(R u36 Z1825 36),(R u37 (R u21 Z2719 21) 37),Z3948⟩,⟨(R u21 Z1044 21),Z2025,Z2906,Z4046⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2350 u42 42),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z521 12),(R (R Z1579 u15 15) u27 27),Z2591,Z3689⟩,⟨Z830,(R u101 Z1889 101),Z2777,(R Z3986 u27 27)⟩,⟨(R u21 Z1078 21),Z2064,(R u121 Z2933 121),Z4083⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1422 92),Z2409,Z3323⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 (R u65 Z1698 65) 101),Z2642,Z3817⟩,⟨Z921,(R u101 Z1932 101),Z2812,Z4008⟩,⟨Z1129,(R u106 Z2167 106),(R u121 Z2976 121),Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
