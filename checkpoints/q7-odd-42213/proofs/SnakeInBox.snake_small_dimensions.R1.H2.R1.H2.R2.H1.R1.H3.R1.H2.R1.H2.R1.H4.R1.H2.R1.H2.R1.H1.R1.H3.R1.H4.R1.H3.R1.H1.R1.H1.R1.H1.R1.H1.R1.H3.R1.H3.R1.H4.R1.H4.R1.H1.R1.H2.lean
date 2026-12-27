import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318121824393) (lf 1761367) (lf 3178789)) (node (lf 95117487743109) (lf 132503030849681) (lf 14967070935) (lf 13087408144)) (node (lf 10256777044238822162438) (lf 12819325111) (lf 893035) (lf 126456051843126)) (node (lf 794657) (lf 1679437) (lf 811091) (lf 794657))) (node (node (lf 4630585349) (lf 1925293) (lf 16644776150) (lf 3178801)) (node (lf 927837190414786694) (lf 29140413874196) (lf 123709890961617) (lf 125354795368476)) (node (lf 1269787) (lf 1613893) (lf 132507057823917) (lf 126458199326806)) (node (lf 55528894308389) (lf 6376005711) (lf 1153058409375531192) (lf 55528894308389))) (node (node (lf 2617319431) (lf 15906218125) (lf 794717) (lf 3293515)) (node (lf 5570207763) (lf 104465954168998) (lf 59930162520101) (lf 1335403)) (node (lf 121508719730843) (lf 6912925767) (lf 110620845065368920025317422) (lf 131956697071716)) (node (lf 25841275035655) (lf 1712209) (lf 69826371108926) (lf 25841275035655))) (node (node (lf 73735) (lf 16040583343) (lf 69825364451415) (lf 3244397)) (node (lf 3556941829) (lf 12819341499) (lf 130857454854310) (lf 139649252048936)) (node (lf 14966546575) (lf 5369282568) (lf 62129722499121) (lf 14966546575)) (node (lf 127005875364007) (lf 132505178579089) (lf 3187075) (lf 127005875364007)))) (node (node (node (lf 1204357) (lf 128105521225897) (lf 47834259308566) (lf 3326245)) (node (lf 95118293049477) (lf 132503030800529) (lf 17114587351) (lf 126453501706256)) (node (lf 12282159239) (lf 140200551833775) (lf 1941739) (lf 136351656640566)) (node (lf 15100813457) (lf 6241755205) (lf 2040037) (lf 15100813457))) (node (node (lf 2508919334607006007301) (lf 1053944579064430754) (lf 8255152219) (lf 3309875)) (node (lf 44533509529617) (lf 846777897163456660) (lf 141302345441489) (lf 136349911810076)) (node (lf 10537361555) (lf 827461) (lf 1080994218402152620) (lf 136353804124246)) (node (lf 88255274414894044227608610) (lf 5302181903) (lf 8523833435) (lf 88255274414894044227608610))) (node (node (lf 4765048839) (lf 7449485359) (lf 761885) (lf 3293521)) (node (lf 10134659219) (lf 101717107974313) (lf 55531914428452) (lf 17046986878)) (node (lf 121508719730829) (lf 56630687883271) (lf 140203907735759) (lf 131956831289446)) (node (lf 56627600613383) (lf 6510223437) (lf 140754602934462) (lf 56627600613383))) (node (node (lf 2751602697) (lf 3288719401) (lf 12913288357932669026382) (lf 3211631)) (node (lf 3556941829) (lf 103916399665309) (lf 132506789404901) (lf 123157382692916)) (node (lf 14966841487) (lf 745551) (lf 62129655382064) (lf 14966841487)) (node (lf 8486322024707295297670) (lf 1080978823360118928) (lf 3260675) (lf 8486322024707295297670)))) (node (node (node (lf 1335431) (lf 8560118009301034107016) (lf 122609976533143) (lf 3309863)) (node (lf 9731956871) (lf 3959857203) (lf 53332690051153) (lf 136349106503696)) (node (lf 963870385950048390) (lf 4228259873) (lf 62129722662989) (lf 15302418532)) (node (lf 417827) (lf 14832771277) (lf 2039929) (lf 417827))) (node (node (lf 13221568645) (lf 7315267629) (lf 14967087323) (lf 3211591)) (node (lf 114910844559501) (lf 34088551858198) (lf 9445746397716005191840) (lf 12080930868)) (node (lf 981886983818403986) (lf 5167947781) (lf 69826572574823) (lf 15033262176)) (node (lf 125905692598437) (lf 14027448519) (lf 999516) (lf 125905692598437))) (node (node (lf 11208351879) (lf 11879702695) (lf 123160135155916) (lf 3293535)) (node (lf 1220629) (lf 101717040857256) (lf 61029808136231) (lf 117659019165736)) (node (lf 8117414157133615939724) (lf 127008023044231) (lf 140203773255855) (lf 16108052592)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 141304358969569) (lf 88859811084653856798556166))) (node (node (lf 92918464454791) (lf 3288702993) (lf 15101321435) (lf 3252619)) (node (lf 1237015) (lf 4228341815) (lf 136904835915945) (lf 15772057652)) (node (lf 999903581619568782) (lf 1679555) (lf 9445818464107210014896) (lf 999903581619568782)) (node (lf 26940786647049) (lf 6107619411) (lf 3178765) (lf 26940786647049)))) (node (node (node (lf 873787397950718084) (lf 876603) (lf 118761685827734) (lf 3244331)) (node (lf 13892722831) (lf 92484965266054652776169490) (lf 53332622934048) (lf 98966515908636)) (node (lf 2147663892) (lf 4161142816) (lf 7315693645) (lf 16644595832)) (node (lf 1351717) (lf 15906480269) (lf 16712016057) (lf 1351717))) (node (node (lf 13221666949) (lf 11879686285) (lf 6510321755) (lf 3162443)) (node (lf 7674638256168252850312) (lf 105015777091735) (lf 6913040483) (lf 15033720928)) (node (lf 103914386186389) (lf 125357547602052) (lf 69826572574767) (lf 139653010145376)) (node (lf 125905692565637) (lf 16040714439) (lf 69826438225983) (lf 125905692565637))) (node (node (lf 13356032135) (lf 12819226791) (lf 69825498701915) (lf 3309923)) (node (lf 3556941843) (lf 4228341811) (lf 60480052314150) (lf 11275165736)) (node (lf 10403111055) (lf 4765294601) (lf 1974385) (lf 17047576702)) (node (lf 100616656707719) (lf 123709085573265) (lf 141304291852512) (lf 100616656707719))) (node (node (lf 92368641532036) (lf 7583703057) (lf 140202833862863) (lf 10939924496)) (node (lf 5838659591) (lf 8523341871) (lf 136905372803241) (lf 13087719478)) (node (lf 270365) (lf 1794255) (lf 9445818463007429755056) (lf 270365)) (node (lf 26391030824968) (lf 6174687252) (lf 3195163) (lf 26391030824968))))) (node (node (node (node (lf 155655) (lf 128104984289447) (lf 52232641372183) (lf 3227941)) (node (lf 95118293082253) (lf 97318390276241) (lf 17114587355) (lf 117657408552976)) (node (lf 12282159251) (lf 140200551866551) (lf 909419) (lf 12214689846)) (node (lf 6509830161) (lf 5436448837) (lf 811059) (lf 6509830161))) (node (node (lf 2483200005) (lf 1532079) (lf 16644833497) (lf 3211569)) (node (lf 1187857) (lf 3557064724) (lf 141302345474265) (lf 126454307012636)) (node (lf 1270046982634954770) (lf 630853) (lf 132507057627309) (lf 14362173526)) (node (lf 55528088969221) (lf 7449747535) (lf 1040507) (lf 55528088969221))) (node (node (lf 4764803079) (lf 8707709976289488437388) (lf 6510321741) (lf 3342667)) (node (lf 1812127763) (lf 104465954168982) (lf 59930162274341) (lf 1925283)) (node (lf 103914386137229) (lf 5839052807) (lf 110621361574202983892762670) (lf 136354743648356)) (node (lf 56628003282983) (lf 6510223439) (lf 141304358887615) (lf 56628003282983))) (node (node (lf 2751537159) (lf 16040452239) (lf 69825364418639) (lf 3309933)) (node (lf 172037) (lf 12685107355) (lf 1071984270166769830) (lf 100067638165556)) (node (lf 14966841499) (lf 5369266184) (lf 62129789829200) (lf 14966841499)) (node (lf 127005875298439) (lf 132506252353681) (lf 3195139) (lf 127005875298439)))) (node (node (node (lf 1335429) (lf 6789194545579406164104) (lf 51682885550102) (lf 3211559)) (node (lf 112710479093893) (lf 797232803100295312) (lf 17114587343) (lf 9664552976)) (node (lf 14429642887) (lf 17114325175) (lf 1958123) (lf 139650191573046)) (node (lf 123705863938193) (lf 7315497029) (lf 2039989) (lf 123705863938193))) (node (node (lf 9463472261) (lf 1417261) (lf 6376087635) (lf 3211583)) (node (lf 114908697059469) (lf 1499191) (lf 141302345375905) (lf 139648446742556)) (node (lf 12550643867) (lf 565253) (lf 1080994218401956012) (lf 139652339056726)) (node (lf 88255274378863047984037892) (lf 7449862223) (lf 8523833403) (lf 88255274378863047984037892))) (node (node (lf 10134560903) (lf 4228243495) (lf 6241755165) (lf 3342673)) (node (lf 10403094675) (lf 136901614297269) (lf 59380406452260) (lf 98967321215016)) (node (lf 6936696433977169445004) (lf 12027736550504854511622) (lf 140203907735727) (lf 136354877866086)) (node (lf 56628540203047) (lf 7583965261) (lf 1153061708313116862) (lf 56628540203047))) (node (node (lf 139273) (lf 62125695688745) (lf 12913288357382577635406) (lf 3285391)) (node (lf 99516339626131) (lf 103915996946589) (lf 128108608659625) (lf 125356405981236)) (node (lf 855771900466610318) (lf 876635) (lf 141303419363537) (lf 855771900466610318)) (node (lf 1384489) (lf 712787) (lf 3293443) (lf 1384489)))) (node (node (node (lf 1597575) (lf 385069) (lf 122060287959238) (lf 3326247)) (node (lf 96216999387271) (lf 3557187603) (lf 53332690051105) (lf 139647641436176)) (node (lf 2214780949) (lf 4161142816) (lf 62129722662957) (lf 15436636262)) (node (lf 811043) (lf 15906513101) (lf 17249018073) (lf 811043))) (node (node (lf 10000375941) (lf 7315234853) (lf 14967070875) (lf 3227975)) (node (lf 6493974569610265067656) (lf 30239925518358) (lf 9445746397716005126304) (lf 12215148598)) (node (lf 1286173) (lf 6778560517) (lf 62129856897103) (lf 15772418144)) (node (lf 99517145063557) (lf 14966989007) (lf 8188166236) (lf 99517145063557))) (node (node (lf 13355835527) (lf 12819243183) (lf 121510666272924) (lf 3318163)) (node (lf 1946329107) (lf 136351858475188) (lf 60480052543558) (lf 123156577386536)) (node (lf 8117414157133615890572) (lf 963883583311200390) (lf 8855513644349823500462) (lf 16643981419)) (node (lf 88859811120685952352403462) (lf 7583965201) (lf 141304358904033) (lf 88859811120685952352403462))) (node (node (lf 92918464454789) (lf 7583703085) (lf 123710025162959) (lf 3187075)) (node (lf 3691175955) (lf 8523341883) (lf 136905372803301) (lf 131953475846196)) (node (lf 999903581619536014) (lf 1794253) (lf 8892402629997261095088) (lf 999903581619536014)) (node (lf 26391030841380) (lf 5839151123) (lf 3293453) (lf 26391030841380)))) (node (node (node (lf 1089541) (lf 10994736881380318609442) (lf 122060220711062) (lf 3260715)) (node (lf 11745222791) (lf 1482805) (lf 53332622835744) (lf 100066027552796)) (node (lf 1476558856) (lf 393248) (lf 7315693613) (lf 17047249022)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 16711884985) (lf 29140078370853))) (node (node (lf 7231862348606289805445) (lf 15906250925) (lf 6510321755) (lf 3195211)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 13060772241828668530722) (lf 15301640227)) (node (lf 121506572230805) (lf 1630279) (lf 62129856700463) (lf 126459138850916)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 69827176546398) (lf 6641602578041397330052))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 53332690001999) (lf 3342691)) (node (lf 1946329093) (lf 4228341787) (lf 128108608413863) (lf 15771959336)) (node (lf 12819062935) (lf 5436399625) (lf 62129856946257) (lf 136355548954736)) (node (lf 127005875314855) (lf 132505178595473) (lf 141304291786976) (lf 127005875314855))) (node (node (lf 1155085) (lf 91882494582086001678942224) (lf 15101321423) (lf 92368640737296)) (node (lf 5838921751) (lf 69823216705591) (lf 1117020816129425576) (lf 117659958689846)) (node (lf 53328528777233) (lf 1925327) (lf 1007715) (lf 53328528777233)) (node (lf 97318121824421) (lf 5503483924) (lf 3244315) (lf 97318121824421))))) (node (node (node (node (lf 1161947396767268868) (lf 101716705222821) (lf 51682885648454) (lf 3260709)) (node (lf 112710479126669) (lf 132503030833321) (lf 140202699579599) (lf 123154966773776)) (node (lf 14429642899) (lf 17114325179) (lf 876643) (lf 15772074038)) (node (lf 10805813393) (lf 6241787981) (lf 679987) (lf 10805813393))) (node (node (lf 4630683653) (lf 1925295) (lf 1794139) (lf 3326257)) (node (lf 44532435656713) (lf 103916265447589) (lf 141302345474257) (lf 10469859356)) (node (lf 1270064574820999186) (lf 6778626117) (lf 130307497500845) (lf 15772336214)) (node (lf 55528894275589) (lf 6375989319) (lf 1007707) (lf 55528894275589))) (node (node (lf 2617434119) (lf 3288719399) (lf 6510321693) (lf 3178833)) (node (lf 5570224147) (lf 101167352037526) (lf 59380406698052) (lf 16107462768)) (node (lf 121506572181645) (lf 6912794631) (lf 140203907735783) (lf 139653278580836)) (node (lf 30239321546759) (lf 7583965263) (lf 140754603065566) (lf 30239321546759))) (node (node (lf 2751537157) (lf 8781505959783715618958) (lf 105785658228184424664186958) (lf 3342701)) (node (lf 434197) (lf 12819325083) (lf 127558852591782) (lf 13087703092)) (node (lf 12819030159) (lf 647245) (lf 62129789829168) (lf 12819030159)) (node (lf 6715398561535624495238) (lf 1080987069898670284) (lf 3227907) (lf 6715398561535624495238)))) (node (node (node (lf 1597573) (lf 8560118009301034123428) (lf 122610110881991) (lf 3227943)) (node (lf 112711552966797) (lf 1080961229026328744) (lf 9371954918371161194702) (lf 15771762704)) (node (lf 14429905047) (lf 17114325167) (lf 1941613) (lf 14362894422)) (node (lf 303139) (lf 7315628109) (lf 1876149) (lf 303139))) (node (node (lf 10000343173) (lf 3288703013) (lf 8255168603) (lf 3277119)) (node (lf 114908697059465) (lf 34638307581975) (lf 9445746397716005191888) (lf 11275624488)) (node (lf 14698127515) (lf 6778560517) (lf 1067481769849749676) (lf 125359358771296)) (node (lf 88255274414894044026257412) (lf 7449731087) (lf 8188166236) (lf 88255274414894044026257412))) (node (node (lf 11208302727) (lf 7449468967) (lf 123709890977949) (lf 3211615)) (node (lf 10403111059) (lf 136901614297257) (lf 1062977070777794724) (lf 100066832859176)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 140203773452495) (lf 139653412798566)) (node (lf 56628540137479) (lf 53331750395921) (lf 140203706269886) (lf 56628540137479))) (node (node (lf 2751602697) (lf 7583703087) (lf 123710025195735) (lf 3309935)) (node (lf 99516339626117) (lf 103916332548268) (lf 136905372803303) (lf 126455917625396)) (node (lf 999887088542466190) (lf 1486246157188972620) (lf 141303419314353) (lf 999887088542466190)) (node (lf 26940786663461) (lf 745555) (lf 3326211) (lf 26940786663461)))) (node (node (node (lf 1335443) (lf 483373) (lf 999917878962077846) (lf 3162411)) (node (lf 113809185431687) (lf 3959873587) (lf 53332689952801) (lf 10940022812)) (node (lf 1543675913) (lf 507952) (lf 7584194637) (lf 1597547)) (node (lf 1351843) (lf 15906480325) (lf 17249018041) (lf 1351843))) (node (node (lf 13221601413) (lf 11879686309) (lf 122060556427418) (lf 3293511)) (node (lf 7674566190327676371080) (lf 34088551759894) (lf 9445746397715736690848) (lf 1597603)) (node (lf 414348759850450956) (lf 125907840311429) (lf 62129856897071) (lf 131956428636256)) (node (lf 125906229469349) (lf 16040730831) (lf 884828) (lf 125906229469349))) (node (node (lf 11208417415) (lf 11879702671) (lf 1826911) (lf 3342687)) (node (lf 3556941843) (lf 136351858475176) (lf 60480052543526) (lf 125355600674856)) (node (lf 12819112087) (lf 1035941177349128326) (lf 9372026984762365821102) (lf 16644923512)) (node (lf 100617059377319) (lf 101553901350691461298487312) (lf 141303956250849) (lf 100617059377319))) (node (node (lf 92368171745412) (lf 3288670225) (lf 140202833862871) (lf 3219847)) (node (lf 5838659603) (lf 4228309039) (lf 132506789388457) (lf 136351522422836)) (node (lf 1318945) (lf 1925325) (lf 9445818464107209818288) (lf 1318945)) (node (lf 22542538801160) (lf 6241689621) (lf 3277079) (lf 22542538801160)))) (node (node (node (lf 1409359877) (lf 1433773) (lf 136904298930391) (lf 3309867)) (node (lf 13892706439) (lf 3557179428) (lf 53332488618016) (lf 117658213859356)) (node (lf 2147663880) (lf 1614019) (lf 110016382146554406048989228) (lf 123159664394326)) (node (lf 55528357437477) (lf 1695823) (lf 141303956185273) (lf 55528357437477))) (node (node (lf 1105927) (lf 12684992653) (lf 761947) (lf 3244363)) (node (lf 1204243) (lf 105015642742935) (lf 1876069) (lf 15302156388)) (node (lf 103914386186381) (lf 5839118407) (lf 69826438291535) (lf 15301697636)) (node (lf 1368103) (lf 16040714383) (lf 69827176546366) (lf 1368103))) (node (node (lf 1122313) (lf 16040452263) (lf 69825498701911) (lf 3178861)) (node (lf 3557007381) (lf 8254906427) (lf 131407143297191) (lf 131952670539816)) (node (lf 14966546583) (lf 5369282628) (lf 62129856946225) (lf 139654083887216)) (node (lf 127004935774343) (lf 132506252353741) (lf 141303889133792) (lf 127004935774343))) (node (node (lf 9887797121271134814221) (lf 97318524493969) (lf 17114603743) (lf 98965710602256)) (node (lf 47832446984211) (lf 69823216672815) (lf 1117024664621465768) (lf 123157516910646)) (node (lf 6509830173) (lf 1794243) (lf 1007699) (lf 6509830173)) (node (lf 101716168335525) (lf 50583038361620) (lf 3277083) (lf 101716168335525))))) (node (node (node (node (lf 1106053) (lf 101716168319113) (lf 51682885648406) (lf 3309861)) (node (lf 112711552868493) (lf 132503030833297) (lf 14967038159) (lf 125353990062096)) (node (lf 118209782145171) (lf 12819292335) (lf 1007723) (lf 131953610063926)) (node (lf 15100813469) (lf 7315529805) (lf 67076786634802) (lf 15100813469))) (node (node (lf 4630814725) (lf 1925307) (lf 6376104027) (lf 3277107)) (node (lf 44533509398537) (lf 12685090997) (lf 123709890896033) (lf 131951865233436)) (node (lf 1270064576834273307) (lf 5167947781) (lf 1080994218402152652) (lf 131955757547606)) (node (lf 88253503491431971867082756) (lf 7449731143) (lf 1007675) (lf 88253503491431971867082756))) (node (node (lf 4764917767) (lf 4228259887) (lf 761933) (lf 3211601)) (node (lf 3025491222364862709779) (lf 104465886920854) (lf 59380406698020) (lf 16644333688)) (node (lf 121508719730837) (lf 56630687948871) (lf 132507192058063) (lf 15772467302)) (node (lf 56628540153895) (lf 5436465169) (lf 140754603065534) (lf 56628540153895))) (node (node (lf 73733) (lf 1450033) (lf 12913153249393756520526) (lf 3162479)) (node (lf 3557007381) (lf 104466222637210) (lf 130857387475110) (lf 117659824472116)) (node (lf 14966841495) (lf 745549) (lf 62129789599792) (lf 14966841495)) (node (lf 8486285992611741450374) (lf 1008921229322190992) (lf 3252619) (lf 8486285992611741450374)))) (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 119311441649815) (lf 3260711)) (node (lf 918828892453707908) (lf 3691421747) (lf 1843297) (lf 131951059927056)) (node (lf 118209782145159) (lf 1144019321196298414) (lf 7584194661) (lf 15033983072)) (node (lf 319523) (lf 14027432133) (lf 16644866228) (lf 319523))) (node (node (lf 11074084997) (lf 3288702989) (lf 4501428942933745877018) (lf 3350935)) (node (lf 114908697043081) (lf 34088551858214) (lf 8302034753247350751392) (lf 12080021539)) (node (lf 120407060603027) (lf 6778626117) (lf 1957999) (lf 126458870415456)) (node (lf 99517413531813) (lf 4058707078566841466894) (lf 999532) (lf 99517413531813))) (node (node (lf 13355786375) (lf 7449600047) (lf 123709890863261) (lf 3277151)) (node (lf 84672462880915) (lf 136901614280873) (lf 1892455) (lf 13087604776)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 140203773452463) (lf 16107044971)) (node (lf 88858040197222780681601030) (lf 7584096337) (lf 141304358969585) (lf 88858040197222780681601030))) (node (node (lf 335881) (lf 3288703017) (lf 140202833862875) (lf 3342703)) (node (lf 98966046916740) (lf 1564735) (lf 132506789404841) (lf 12080472116)) (node (lf 999903581619568790) (lf 1695949) (lf 9445818464107210014928) (lf 999903581619568790)) (node (lf 26940786663433) (lf 679955) (lf 3350935) (lf 26940786663433)))) (node (node (node (lf 1597587) (lf 876589) (lf 122060287959190) (lf 3195179)) (node (lf 11745239183) (lf 3691405331) (lf 53332622934096) (lf 92369446043676)) (node (lf 2214780937) (lf 507936) (lf 7584194605) (lf 16107724912)) (node (lf 1368227) (lf 15906611405) (lf 16712016089) (lf 1368227))) (node (node (lf 11074183301) (lf 12685025453) (lf 1810525) (lf 3342663)) (node (lf 7674638256168252850316) (lf 105015777091751) (lf 9445746396616225063072) (lf 14362632278)) (node (lf 86322065875085) (lf 112163408068740) (lf 69826572574799) (lf 136354475212896)) (node (lf 99517413499013) (lf 14966972615) (lf 2089087) (lf 99517413499013))) (node (node (lf 13355901063) (lf 16040468655) (lf 53332690034775) (lf 3228003)) (node (lf 172051) (lf 136351858458792) (lf 56631426072614) (lf 126455112319016)) (node (lf 14966595735) (lf 5436399685) (lf 9372022478413690945710) (lf 17046683755)) (node (lf 127005338443943) (lf 132506252353743) (lf 141304291852528) (lf 127005338443943))) (node (node (lf 92368641532038) (lf 7583703081) (lf 15101321431) (lf 85771570872336)) (node (lf 3691175943) (lf 8523341879) (lf 136904835899561) (lf 139650057355316)) (node (lf 2214830097) (lf 1695939) (lf 9445818464106941382832) (lf 2214830097)) (node (lf 26391030841352) (lf 6174687300) (lf 3162395) (lf 26391030841352)))) (node (node (node (lf 2483101701) (lf 1532077) (lf 15034163414) (lf 3326251)) (node (lf 13892968591) (lf 3557179412) (lf 141302345490641) (lf 123155772080156)) (node (lf 2147647496) (lf 1630403) (lf 132507057823949) (lf 125358687682646)) (node (lf 29139809902597) (lf 5436465223) (lf 141303956054201) (lf 29139809902597))) (node (node (lf 1543577607) (lf 15906349229) (lf 6510321741) (lf 3260747)) (node (lf 1543675923) (lf 855785096552431766) (lf 59930162520133) (lf 15436374118)) (node (lf 121506572230797) (lf 6912860231) (lf 69826438291503) (lf 15772450916)) (node (lf 30239724216359) (lf 8781650092566125265038) (lf 69827176415294) (lf 30239724216359))) (node (node (lf 2751537159) (lf 12819226767) (lf 69825498701903) (lf 3195245)) (node (lf 237589) (lf 549473243359494170) (lf 130857454854342) (lf 136350717116456)) (node (lf 12819062927) (lf 4698177544) (lf 62129856716849) (lf 139654620758136)) (node (lf 100617059360903) (lf 123709085556881) (lf 3162371) (lf 100617059360903))) (node (node (lf 86321394720901) (lf 132503030849705) (lf 140202699612375) (lf 100065222246416)) (node (lf 47832446984199) (lf 11732696719070832541742) (lf 1925227) (lf 125356540198966)) (node (lf 270353) (lf 1053962173398220994) (lf 1007667) (lf 270353)) (node (lf 101716705222823) (lf 6174572564) (lf 3326235) (lf 101716705222823))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa23b0c3410809 0x6de07681b705d6 0x1d8e07681b30551 0x101a3b2c5a30b7d) (w 0x15f41fb476787d6 0xca426547698b5a 0x15c1df476b8a1e 0x94c12b847b02e6)) (q (w 0x1dbe072829e8edb 0x12142094771851e 0x1dce2218498890b 0x16f23bac0fb0231) (w 0x15fc15847778a62 0x11ec238837e8ef3 0x1df62c284068ef7 0x52a3bfc3eb07f1))) (q (q (w 0x183a3c0c12901d6 0x12e4269460f8cd6 0x1e1633a863a8f07 0x105a3c3c30d0451) (w 0xc2c15f47898912 0x1e362c084c88f17 0x105a3c7c30b0585 0x15f42dd479188ee)) (q (w 0x16fa3cac4050f27 0x19d42fc479785ee 0x1e6614782a08bf3 0xdb430e86530c81) (w 0xeb43ca479b8436 0x6bc15443a98752 0x1e5617782c2875b 0x187e10d85ef0c3d)))) (q (q (q (w 0x8a23cec5830991 0x1c6400c4235846a 0xc0c11447198d8e 0x1e7e1f583fa8607) (w 0xfea3d0c5a90b7d 0x187410d47a38b0a 0x1e961dc85568c3b 0x1aca097c12f0869)) (q (w 0xad23d3c197058a 0x11142d847a985ee 0x1eb6147829c8f57 0xaba3d7c5a30b61) (w 0x68414e47b185ee 0xedc219848c8f67 0xb42219c17302d6 0x1e14334448d83d6))) (q (q (w 0x1ede2a087b586da 0x18643dcc6710bc9 0x1ee431e47bb800a 0x131a3dcc36d000a) (w 0xca41fb47bd8af6 0xc623e0c4410f7f 0x160c15747c385ee 0x1f1e14782ae8f8b)) (q (w 0xc3a3e4c1a10991 0x1f2e0b9816d05ca 0x13122f6c5ef0bd9 0x1f361fb85ef8b02) (w 0x7ca3e7c32906b9 0xfac20247d18342 0x1f562d185ac8fa7 0x1eba3ebc3cf0935))))) (q (q (q (q (w 0x12242e247d98882 0xcec3e986e68fb7 0x1f762c5848908aa 0x1bea3efc1810931) (w 0xfe42c283eb055e 0x122407282ef0882 0x1c1a3eec1bd0fba 0x171a3f0c6ff0a1e)) (q (w 0x12723eec4dd0fba 0x1f960c087e3879e 0x1f7626e87dd0b89 0x15ba15bc2b70b8d) (w 0x171a3f3c5770476 0x1f7626e87dd0616 0x1fa62d0840d0b89 0x1fae2b787e70a59))) (q (q (w 0x17143f6c3b706a5 0x1fc620f85a08fdf 0x1bc3f9c3cf06c1 0x1fde07d840a8feb) (w 0x16ba3fcc5170b5d 0x9dc18d47fb8aba 0x1ffe133831a8ffb 0x16ba400c06f06c1)) (q (w 0x3c408e48038a1a 0x201e19483fe900b 0x1bca404c1810f85 0x202e286850f0ae2) (w 0x16b440582671011 0x37c34c48098b46 0x1b8c40486f69017 0x110426e84db0b16)))) (q (q (q (w 0x1624375480983b6 0x16c2404c809101b 0x1794002480f8882 0x1dc438545e58bce) (w 0x162c40487d90bcf 0x16243a2480983b6 0x1b8415181a11023 0x1f6407287dd1012)) (q (w 0x20560c0811e9027 0xd7a40bc12b02dd 0x206e03788198652 0x162c2c486cb0dd6) (w 0x204c3ee88090676 0x1f4e22e87d28fbb 0x1baa404c06f06bd 0x187c33748138652))) (q (q (w 0x207e19486fe903b 0x86a410c38b0b59 0x15fc14f47bb8f76 0x20962d880e51047) (w 0x110441248278d96 0x186630c821a9053 0xdb2415c57b0989 0xba4114463d8c7a)) (q (w 0x15f42d842e985d6 0x1bca417c3f7105b 0x162c37b85cf0fca 0x1f7422088290fb2) (w 0x120c09684348fbb 0x1f4613b87d09063 0x202a419c02f00e9 0x4ac173480b81ca)))))) (q (q (q (q (q (w 0x20de16582c2906b 0x1ec441cc57f0b7d 0x20f621f83f69077 0x177e2f085df0009) (w 0x47a2f0c1810239 0x3ec204483f80de 0x210e18585cc9083 0x472422c4410931)) (q (w 0x4b41bf484781ee 0xd4e18f83529093 0x93c2a082f31039 0x47a40ec5bb0b7e) (w 0xa3c159484b80ce 0x213e0d081f4909b 0xaca428c55f0935 0x472429c4090b0a))) (q (q (w 0x3ec429485580de 0x2166070811e90af 0x16c242dc083016d 0x17da42ec29f0afe) (w 0xa1c05b45f78ce6 0x2186037884e90bf 0x1732431c129019d 0x32c0b64865860a)) (q (w 0x21a628785ac90cf 0x104618f84110fd9 0x1e161b687850c99 0xb8c176446b88d6) (w 0x1fb602e87f285c7 0xc6a3f9c3d10939 0x168c3cb486b84f2 0x1fba437c45d10db)))) (q (q (q (w 0xfac42047e98fd2 0x137423e85c48fdf 0x1bf43fb871c90e3 0xcec2e2845510e2) (w 0x17123fbc4dd0fba 0x1f6c3fb487188ea 0x1fa426e82b709ba 0x137426d8059063e)) (q (w 0x1f6e2c586f6856f 0x1fa615b870b0ee2 0x1fde0d080e50545 0x1bdc2c488738e8a) (w 0x1fa40ed86e10b16 0xeec42442b7856e 0xc7c3bd817302de 0x1b843e888108ef7))) (q (q (w 0x1ce42ea81bd0eba 0x179a3f4c2b70fba 0x10223f4c7e903b6 0x1fa43ed484987d6) (w 0x1fa6037811a8fb7 0x162c39687d10dd1 0x17442e787350b12 0x6f43ee82b70fb6)) (q (w 0x21d60bc831a8fa3 0x1bf42c587710dd1 0x17443e886d303b6 0xade3ee82b70fb6) (w 0x1dfa3e8c4490b61 0x21de07387db8892 0xe4e2bb83930ae1 0x1b9a43cc06f03ed))))) (q (q (q (q (w 0x1604269487b8826 0x37c34d487d8812 0x220606f87da90ff 0x16ea441c0970171) (w 0x11241fc48858a62 0x22260418152910f 0x104a445c54f0451 0x11b4209488d88e6)) (q (w 0xca43c683fa911f 0x224623e85c88f1b 0x1f42449c4b909a9 0x16416248958b46) (w 0x664154489780ae 0x226e1dc85549133 0x227629e853f0f35 0x224a44fc58109ad))) (q (q (w 0x15ec26948a18a62 0x22962d185ba9147 0x229e1f5881307f5 0x22a61eb84730969) (w 0x12c2455c44f096d 0x16ba456c46d089a 0xcec27348af8a1e 0x22ce29785c49163)) (q (w 0x106426dc4db0589 0x175427685a0916b 0x1b41e98362916f 0x22ee19d84e49173) (w 0xaa244fc89f0811 0x226245ec02d005e 0x1540f2489981a2 0x102245fc259057a)))) (q (q (q (w 0x94c11a48c18682 0x230e02784e4846b 0x10522f6c5ed0009 0x13416248c588ea) (w 0x23260f182c4918f 0xc0a465c09702e5 0x11242da43038612 0x233e12e82c0919b)) (q (w 0x234616182590589 0x234e1e985310acd 0x159246ac475082d 0x14bc2e648d78a62) (w 0x9dc13a868e91b3 0xafc12d817291b7 0xf4c2b448dd860e 0x23861f180ba91bf))) (q (q (w 0xd04471c4b909ad 0x239e04c83be91cb 0x23a602680510165 0x1722475c5a30b79) (w 0x23b62bf82b105de 0x151443287870b91 0x8a418285c88f0f 0x22fe0cb88be91df)) (q (w 0x154a2abc50b0aad 0xc7c1aa45538a16 0xcde18e833686ab 0x79218ec31d0671) (w 0x65c0f441e5832e 0x79e0cb81e683d3 0x149a19cc50b0aa9 0x142429545278a12))))))) (q (q (q (q (q (q (w 0x14a628485288a57 0x6ea296c5090a59 0x142c3d241bb832a 0x6560ca82348aab) (w 0x147211ac50b1135 0x63c0e7451d8a02 0x74e0c781d2839f 0xa620e8c18f03a1)) (q (w 0x6340d342998322 0x150e2818542834f 0x12ea2a0c5030a81 0x6340d544bb8a0a) (w 0x6b60c681ac8357 0x1dea0d4c18d0351 0x118c1d4477b830e 0x1e96281889c8753))) (q (q (w 0x123b6c2550ed9 0x178c00245eb8bd6 0x162f480048bc7 0x86a2f4c6150435) (w 0x186c10d46158c2e 0x185e31382988437 0xdb214cc6290531 0x18ec1b6461b8c72)) (q (w 0x18a631f836c8c4f 0xdb231cc64106d9 0x195c25d436d8c86 0x18fe32d84ba8c77) (w 0x199a25dc6590975 0x19cc2f446418ce6 0x186e339861a8bd3 0x178a321c6750cbd)))) (q (q (q (w 0x19d430a45e38cea 0x189e33a86268c2b 0x1832301c6710c05 0x19c4319460d8ce2) (w 0x18ee338863a8c67 0x12302c66b0c09 0x19ac10d40058cd6 0x18a633586288437)) (q (w 0x18d22f9c6530be5 0x194c32446358ca6 0x194632986508c93 0x18e22f5c6530bd5) (w 0x18bc30446398ca6 0x17fe31785fe8c13 0x1892309c62f0c25 0xddc00c46258c5e))) (q (q (w 0x18be38a801886ef 0x6218fc31f0031 0xdf400c437186e2 0x194e367801886fb) (w 0x6232bc7110031 0x1c5c00c46598e36 0x197e38680188cb7 0x62333c6f90031)) (q (w 0x1c3c00c466b8e26 0x19ce37280188ce3 0xdfa00cc6810031 0x1ad41bf4017802e) (w 0x36006837e8ceb 0x19d2009c01306fd 0x1b04317437f8d86 0x18fe0c9863e8c5f))))) (q (q (q (q (w 0x18ea25dc1930975 0x1ab4329463b8326 0x195e35e86568ca7 0x196a32cc6c90cb1) (w 0x1adc32f465b8d8a 0x199e35986668cbf 0x19c2335c6bf0cd5 0x1ac433946718d72)) (q (w 0x6633c80188ce7 0x19d614982910f75 0x19e6151829f033e 0x3400980170e31) (w 0x76c27246818eaa 0x1afe147829e8d6b 0x1b0613c850f11bd 0x1792367c3410dd9))) (q (q (w 0x101c20583f30686 0x1bcc29886ec8dcb 0x1c3619487448df3 0x1382387c2790631) (w 0x15fc3d9471183b6 0x23a41624713915e 0xf0405d4715821e 0xfbc1f687b88e2f)) (q (w 0x1ece06f83fe8e37 0xa7a44dc1990991 0x7243dd47a38f46 0x434161489d8386) (w 0x23a607985e491bf 0x1e82478c1c709a9 0x30c09247a188b2 0x23ce0e388928187)))) (q (q (q (w 0x40600285f50201 0x17d628085030ac9 0x3ac0948105019d 0x3cc14b82b091eb) (w 0x23e606883fa91ef 0x126247dc43907ed 0x172247ec43908b2 0x161415848ff8912)) (q (w 0xfec44c84c89203 0x240e24485cc9133 0x17aa482c1c709ad 0x14c4269490781a6) (w 0x1fc05d49098972 0x24362bf82ae9217 0x1bc487c32906c5 0x24404180b29223))) (q (q (w 0x24561d585629227 0x1312474c0f711d1 0x110424e49178a1e 0x140428385ae9233) (w 0x24762d188ae9237 0x110448fc50f0b69 0x248e0c0831a9243 0x161a492c5070b59)) (q (w 0x169c2d84927852a 0x6b42f586069253 0x41408587189257 0x91c12485bc925b) (w 0x47402281f4925f 0x2434497493180be 0x1912486c247048a 0xc2c2e449338c36)))))) (q (q (q (q (q (w 0x91c12282b4926b 0x24962808924926f 0x63e0c7818d03e9 0x1f3249cc51b0b69) (w 0x63a49dc519065e 0xe0c3e6418f80de 0x16942d8493d8a32 0xe84492879b127f)) (q (w 0x63c494849d127a 0x1f7c0c0893904d2 0x24e602384d6831f 0x250612482451125) (w 0x250e03280e3023d 0xfe41ff832f0e35 0xe941d584d2928b 0x24e60228938928f))) (q (q (w 0x15da47fc30b11fd 0x12e426249498a8a 0x141c28185ba9297 0xbcc2d585be929b) (w 0x25461c684c4929f 0x16ea4a9c4b91271 0x255622f849b0746 0xc5a4abc51b0b5d)) (q (w 0x20ac2d7495985e6 0x63e220818e92b7 0x255a4aec3d106c5 0x211a3dec51b0f7a) (w 0x3141fc495f80be 0x6b4498496181ae 0x187430c85eb0c06 0x1cf414d89611252)))) (q (q (q (w 0x21540c089430d76 0x24c60c0826f04d2 0x3400b80130cad 0x258e28e85ac92c3) (w 0x24c24b2c2310b69 0x17720c7c18f0882 0x24c62e485cd0a8a 0x7e24b3c5450b99)) (q (w 0xc6a4b4c1a300ca 0xb1a0c7c181031e 0x1414262496b821a 0x16ac2de496d8a02) (w 0x25c62a485c492df 0x25ce04c83db016d 0x25d61c183870ed1 0x198e31c86630a39))) (q (q (w 0x15e24bbc66f0a81 0x9bc30e49798a1a 0xbe418c497b84d2 0x34009865e92fb) (w 0xbfa4bfc725002e 0xc0c2e4462d8c5a 0x260e1f683f69303 0x7d24c2c32d06bd)) (q (w 0xe9c26b4987838e 0x26260e384b911e6 0xd7a4c5c3a10931 0x15142e2498d8642) (w 0x117c22c8638931f 0x117c22c863c9323 0x23ee1f688fa9327 0xb124cac10d0f1d))))) (q (q (q (q (w 0xec41f24997837a 0xf361e6849c87cb 0x2666078833b0835 0x7924cdc281016d) (w 0x97627284df04ba 0x17242e282610aa5 0x8a418285c6933b 0x1faa4cfc2870502)) (q (w 0x25c05b49a18a92 0x267c2bb49a38502 0x26961da8338933f 0x126a4d3c6370695) (w 0x26a61e1835d074a 0x13124a0c9410631 0x26b619289ab8a32 0x2194142827f0451))) (q (q (w 0x251c24d49af8ae6 0x26be2a289ae9363 0xaba4c5c98b0939 0xaca4d9c2f50396) (w 0x18642f588e9039a 0xe7c26949b58c3a 0x26c64d889b78746 0x2da4d7c4ef135d)) (q (w 0x15ca015c0b90056 0xc6a4dcc4ef0a8a 0x754160427184e2 0x26f623f84129377) (w 0xffa4dfc233034d 0x13824e0c33301c6 0xade2db84df056e 0xafa208c0570821)))) (q (q (q (w 0x112434b49c381e2 0x5b412f80a0938b 0x97e1bc847102de 0x15924e3c5311149) (w 0xca441749c98a1e 0x13142c083fc9397 0x273628684cc87fb 0xd52461c04d1185)) (q (w 0x273e20c8417076e 0x2746299833f09a5 0x2ea4e9c04b0ca5 0x1f7427049d58106) (w 0xfac3b047dd89be 0x233e13088ce93af 0x276608181090ca5 0x1eca4edc1bd11c9))) (q (q (w 0x1540f347b38652 0x3d407c85ec93bb 0x1b9631e836d0dca 0x14dc19e83a9075d) (w 0xebe25c89168753 0x69c4efc6030c79 0x278e03e802893c3 0x79a4f2c3290991)) (q (w 0x17bc1fd49e784a2 0x55c0ae814c8bdf 0x57622b849882af 0x259418d49e98876) (w 0x109c21583f893d7 0x27b60bc81188857 0x172a3fdc7fb0b79 0x62425749ef8a96)))))))) (q (q (q (q (q (q (q (w 0x27ce1f184b293e3 0x172a4fac09f02e5 0x27d24fbc54908f2 0x11f42e549f588f6) (w 0x27ee2e9889093f3 0x10624fec3d90969 0x1e421dbc417076e 0x60424e49ff883a)) (q (w 0x280e13a83189403 0x12ba502c2f70b79 0x12d2503c3c1086e 0x15c20b4a098312) (w 0xbdc3bb4a0b8826 0x15420e8418941b 0x12c2507c35109ca 0xbdc1584a11830e))) (q (q (w 0x283250ac28f1427 0x1ac08e4a0d8b46 0x1db63b680b8942f 0x12ca50cc179062d) (w 0x1a408f4a1b88fa 0x287e17b8314943b 0x172a510c46f0869 0x12ba1dac3b3076a)) (q (w 0x2852511c44f030e 0x11f45044a2581f6 0x9e41e985669413 0x28a611f852a944f) (w 0x2ea515c2770acd 0x1782516c3e1010a 0x7ac27d4a2f80de 0x28ce0be83169463)))) (q (q (q (w 0xb1a51ac3550825 0xbbc18a4a378616 0x28ee02c83549473 0xc5251ec1db0589) (w 0x12ba51fc2ef04ce 0x19243084a4188aa 0x290e07287748c93 0x174c1b783d71341)) (q (w 0x291618288349343 0xa1c140822905d2 0x113c042814c948f 0xbc405f87ba9493) (w 0x1eee15789b30566 0x292e1c6842706d9 0x134c26b824d039d 0x293e220882e949b))) (q (q (w 0x4c2433c0c910cd 0x1df4158413185ca 0x19d414f477d81f6 0x29461ab84968ceb) (w 0x16d2529c4eb0d69 0xef42a94a558466 0x295414e455384c6 0xacc024840894ab)) (q (w 0x64414e4a5781fe 0xfac4604191831a 0x296e21b87ae94b3 0x6342c689e50d75) (w 0x1e4c203418d8326 0x101e0f582d48327 0xd7235dc5450b8d 0xf3c2b347938716))))) (q (q (q (q (w 0x168c22e85ba94bb 0x298628e85ae94bf 0xd4a531c5d30b91 0x1aba532c4e10772) (w 0xada0c6c18d0322 0xecc25b41918a8a 0x299e2d485868d5f 0x29220c8c4ed0321)) (q (w 0x14045254a498316 0x24ee223893a9497 0x280a4d0c37b1341 0x8b43de4a0382fe) (w 0xea623183a88f7b 0x1de03b800700f1 0x25d203cc3851279 0xf141d4493d888e))) (q (q (w 0x25d60d087988753 0x29a621c843f06d9 0x241a3e4c4b90f91 0x171206dc18d01b6) (w 0xa82483c54d08f2 0xfac3df4a6b834a 0x72402f81f494db 0x27ce2e989f294df)) (q (w 0xfce1f980f50811 0x10842584a718682 0x1f163e284d494e7 0x134a53ac249048e) (w 0x3ec08d4a778682 0x258639f896094f3 0x1ee253dc58107f1 0x1d9c20280f5068e)))) (q (q (q (w 0x19342344347831a 0x29f63ab87b98c4e 0x160419285110989 0x111c41083f68a23) (w 0x2a06126854294ff 0x6b2541c3a106c1 0x18040d64a85845a 0x39406b892a950f)) (q (w 0x7d408d822d01c6 0x24ae0c6806f03ee 0x222a544c54f0b99 0x12c2445c4e70a16) (w 0x110424b46af8d5e 0x2a3623a841a9517 0x2a3e1ee844f0965 0x2a46122824d0acd))) (q (q (w 0x1052138c17f04e1 0x1052549c05500b2 0x5b254ac04b009e 0x1de42de4a978312) (w 0x1184231879a9533 0xa443b74a9b831a 0xf7c1ec800c953b 0x20760c6881c953f)) (q (w 0x19e23d2c18d0f49 0x63444e4679831a 0x177e0c685de913b 0x178a002c18d0009) (w 0x63438d45e3831a 0x17b60c685ec8e37 0x17aa2f2c18d0bc9 0x63430e45eb831a)))))) (q (q (q (q (q (w 0x187e0c6861e8c3b 0x17a230cc18d0c31 0x63430a45e9831a 0x86e0c6821a8c2b) (w 0x4024a2c18d1289 0x6343cd4101831a 0x25ee0c6897a8f37 0x26d2474c18d11d1)) (q (w 0x63437249b5831a 0x1eee0c687ba8dcb 0x1e6a0c6c18d0ce9 0x17ac30e46758786) (w 0x2a8e1a284d69543 0x2a960ed84eb09c1 0x181a553c5570ae5 0x73a554c1ab0bd6))) (q (q (w 0x12620e7c6190c1a 0x4c338460d88ba 0x2aae3998017001a 0x25ea556c5ed06d9) (w 0x2abe18b831b05e2 0x2ac6159858309a9 0x832559c1a10541 0x54a55ac20f005e)) (q (w 0x2aa255bc241047e 0x2aa614e829f0046 0x158a0dcc1b90999 0x2ae629b85bb0742) (w 0x2aee231833d0809 0x3e400f822d0319 0x2af608c811f0546 0x139210dc21b0c59)))) (q (q (q (w 0x18f2316c1dd06a2 0x150255fc45b08ae 0xb341614ac18492 0x1124073885c9587) (w 0x2b161918aac81cf 0xac2458c1bd1161 0x139a563c28f01f6 0x6f42734ac983b6)) (q (w 0x200445888789597 0x133439f48b18a16 0x2b3e27484e0959b 0x137a568c1a103f1) (w 0x2b4e28584e100b2 0x142c0f1889709cd 0x2b5e2d1877695ab 0x46a56cc5311391))) (q (q (w 0xb043824adb81ca 0x2b7e28589f895bb 0x2b8625984370b61 0x159c2dd83c108aa) (w 0x2b7c3ac85310b46 0x145c3cd4adf8ea2 0x2b962c18a7695c7 0xb0a573c1c703ed)) (q (w 0x17924eec2c113ba 0xd72574c63d0092 0xcec2714aeb8682 0x2bbe43c86da95db) (w 0x142c27081bd03b6 0x18ee31d858695e3 0x2b4c0f2826715e1 0x2b4e28584e1044a))))) (q (q (q (q (w 0x2bc602b80530f95 0x142419083291599 0x21e2579c199159b 0xcec40d4af5837a) (w 0x13a439f86db15ef 0x894110828d15a6 0x2b4c57a84e695a7 0x2b4e36d82670a16)) (q (w 0xc6257ccacb03ed 0x2bf61778afb84ce 0x1c423e7c33b0f9d 0x28e42e64aff8a16) (w 0x1d62580c2670a16 0x2c061338b01143e 0x2c0e07d89011081 0xbbc17b85cd0eb1))) (q (q (w 0x10741a94b058a16 0x2c040868704960f 0x1c1457f8209147a 0xd4a584cad31602) (w 0x139c1048b0915aa 0x2c0438281db15fe 0x2b56569837b0a16 0x1c12580ca3d15a5)) (q (w 0x8242058b0101f6 0x104419d845515a6 0x13841a8872515aa 0x287a580c50b00b2) (w 0x12243ac4b0984ce 0x22d2585cad51612 0x2c2c3828aff0412 0x10445808353081a)))) (q (q (q (w 0x103656a8ad306f6 0x1d6245ac50b1591 0x1b0c110888b1612 0x2b4c45a8705044e) (w 0x89c10184de844f 0x89e2068ad30a16 0x14c43bb857b14ed 0x14c41a0887c881b)) (q (w 0x2b72361c2270e8e 0x664102829d051e 0x222e07287a2840b 0x8142668a778642) (w 0x99c284831505de 0xcfc4db835c840b 0xbdc48187589593 0x142c23a85cc9207))) (q (q (w 0x2b56048835495a7 0x1d6450f896b0e09 0xbbc0c0873315a6 0x2b7613383150636) (w 0x3e44498513039d 0x1d44361853111ae 0xc6c0bf868d0512 0x13fc17982f705f2)) (q (w 0x89c3a381eb04ce 0x1b0e23e85cc8a27 0x142c17785130eb2 0x1cca289c267062a) (w 0x1c942898b019246 0x99c102873f15ba 0x99c23e8b00840b 0x99c51c850b0b9a))))))) (q (q (q (q (q (q (w 0x2c0616482c08a27 0x1d6451f8a1f0e0a 0x81437882670a26 0x144e2c6873e840b) (w 0x69a51fc0f11181 0xbbc4814b0b8046 0x142c43849038a16 0x58e0b1814e961b)) (q (w 0x1bc2587c5890e7d 0x2c46382858b0ee2 0x2272589c58b0de1 0x1bc258ac2910526) (w 0x10f42d84b178b1a 0x24f41ea86470c4e 0x2b341af8363067e 0x13fc03781f90332))) (q (q (w 0x89c3a385a304ce 0x28d65058a349633 0x156458c4b1b88ee 0x88414580a3051a) (w 0x28e10286db044a 0x72405f80230201 0x7dc0fc811d023e 0x10040c0806f15ce)) (q (w 0x81411387470db6 0x1b9258cc2670146 0x1dcc08f81f90046 0x16ec29e818100de) (w 0x11743b0857d07e2 0x13fc0518b190e4a 0x1b6c113874704ce 0x3c416340a3840a)))) (q (q (q (w 0xc6408e8b1985de 0x1b6c133818100de 0x174c2b74b1d840a 0x2c7e284850b07c6) (w 0x2c7438281c710f1 0x89c3a386db04ce 0x28c3ac8b1f0e66 0x884102828b051a)) (q (w 0x3fc44f40a3844a 0x142c2e342058692 0x2c760c08318913f 0x227e133889f05de) (w 0x173458fc4550fad 0x2bec17787510a16 0x28c44f856d0302 0x169421e85ac8147))) (q (q (w 0xbbc28586c28adb 0x1ccc1338315113f 0xc2c44840a38146 0x1bc57387051123) (w 0x2bee113874704ce 0x2b42590c2ef13f1 0x1bc279873f04ce 0x2c96086841a9647)) (q (w 0x25aa593c06f03f1 0x28e41634b2985de 0x1d1c13383eb147e 0x28fe56e8725044e) (w 0x1c124e1c2ef1385 0x28c3ac8a3f1612 0x13410081e68147 0x2a4c15e81e88403))))) (q (q (q (q (w 0x28fe28986f0857b 0x1332549c61f0cdd 0x1bc20fdc20303f6 0x1cfc28981fb14ee) (w 0x1c920fdc0a30a12 0x5fc3ff4a778682 0x14c43a882890d1a 0x28c0de81fb1126)) (q (w 0x2bba0fdc2270e8e 0x7ec13380a3037a 0x108451c8ad283f7 0x7ec3ac859104ce) (w 0xaf446247ff8e66 0xd04392847515a6 0xdec11288e31476 0x89c3a380a3037a))) (q (q (w 0x1ffc39981fb0eb2 0xa8c57987a2857b 0x1cfc2c686f101ca 0x174c57d42bd857a) (w 0xaf410186db051a 0x88439981fb0eb2 0xa720fdc0a3044a 0x14d43cd42bd8332)) (q (w 0x7ec13389228fff 0x7ec2c5875483f7 0x89c47287469473 0x162439f80a3037a) (w 0x1cca472c1fb0eaa 0x1c9420e8add9052 0x7ec3aa85a111ca 0x1bc405181ff0406)))) (q (q (q (w 0x16243aa41ff9472 0x22843a8420383f6 0x1ccc2e885d50eb2 0x7fc101873f1052) (w 0x89c3a38a390de2 0x7ec3aa80a3037a 0x7ec591875483ff 0x894110828d0db6)) (q (w 0x2b341ff420383fe 0x15bc1f187330882 0xa3414585090a16 0x79c003829b0376) (w 0x7fc11380a3044a 0x28e07282030442 0x1d5405185d515b9 0x8840ff828d03f6))) (q (q (w 0x110453640a3844a 0x1d540518b128377 0x9dc59340a383f6 0x142c05185710ea2) (w 0x162c37881a10a12 0x7ee58782cd0db6 0x2c420ffc5a30b5d 0xca43cf41fb83f6)) (q (w 0x1c94110c0e50407 0x16844908733083a 0x162439f858b0de2 0x142c05185710ea2) (w 0x1cfa0fdc1fb0a12 0x173c3a88589123e 0x1d62113c1fb0882 0x144a113c2270fb2)))))) (q (q (q (q (q (w 0x24743ac428b915e 0x1ccc2ea87510ba2 0x7ee58781fb044e 0x89e52685eb0c21) (w 0x1b6a308c2ef15ad 0x1d4427c83290f92 0x13123aac74703f6 0x1d1c3e4c4b90652)) (q (w 0x13dc39f850f09e2 0x1b6c0fd84f90ea2 0x162c3aa86f089ef 0x1d44279873f09da) (w 0x1c4c58941fb83f6 0x162427b81fb0e7e 0x13de029835483f7 0xca41fd475582e6))) (q (q (w 0x2c3453b83609143 0xdd434683e700d6 0x26d21bac3c106f6 0x105439243e781aa) (w 0x23960798118882b 0x161a51cc4411395 0x354149811b018a 0x3161b1832d0bca)) (q (w 0x26fe26489bf0989 0xaba53bc2910539 0xbbc2e64acd852a 0x1154285831715bb) (w 0x60424785d90936 0x142c2b983c103f6 0x2bbe3a880a30a12 0x27044f589e10991)))) (q (q (q (w 0x13fc220832911f6 0x12e44d889ad0302 0x1d440f584f50e7e 0x19944b149b18302) (w 0x9a43cd861f0b4a 0x11542e682ef0632 0x110424c89eb1252 0xf241e184ff0a16)) (q (w 0x1b6c27d84bd1232 0x133c57788291362 0x7ec24785d90302 0x26e41e0891892c7) (w 0x26c60c080a30a12 0x137c1e0833b1001 0x28c284850b0ae6 0x9bc148821a9373))) (q (q (w 0xc5c12282ad053a 0x13fc42781a10636 0x1bc2427c06f023a 0x13a439f884f031e) (w 0x1d1c4d886db1372 0x6042ec85b712c6 0x17660fd8751091e 0xd8419d83410829)) (q (w 0x18b405087ca882b 0x2bfc38280fb0e4a 0x47407884150e8e 0xf8c346806b02fe) (w 0xf0424f84ab0952 0xdec112850b0ae6 0x2862e980a30a12 0x1ac08e89530189))))) (q (q (q (q (w 0x186430a862304f6 0x13fc4ac831b125e 0x168c2d7851b0972 0x39419487a2818b) (w 0x14fc3de8aa0844b 0xbdc475831911ee 0x27821bdc95909fe 0x1314264833f0a36)) (q (w 0xca4417843d06ba 0x7ac27f890f00ce 0x69a20ac4b9135a 0x17ac28d849f8c0e) (w 0xca407184c50992 0x47408f80bf12a6 0x2932255c73f0972 0xd6c1bd83d50c92))) (q (q (w 0x26b4033806b00c2 0x1cfc25584b9136e 0x12ae21e898286f7 0x1184202462d8652) (w 0x189a324c34107e2 0x5fc1ea86470c5a 0x89420a89b706f6 0x1d1c39f84b9135a)) (q (w 0x7ac05084ef09ea 0x1ccc2e9875909fe 0x5fc18d40a18ea2 0xdee1f1868d04ea) (w 0x4023dec5e90cb9 0x46c14f884f8526 0xd04072832b0ee2 0x1bc4008363068a)))) (q (q (q (w 0xa4c44e84d6921f 0xd5c195819b0b06 0x222c54e82a3053e 0x1b6c48784ff01ca) (w 0x7ec26784fb162e 0x1ccc36d837b0ae6 0x142428587510146 0x258e2f5897a921f)) (q (w 0x17ac4c1c97b0635 0x20041b18047065a 0x26c605f806f09fe 0x18d40de897b10f1) (w 0x142c200834b09ce 0x18d619d874709fe 0x26de0ce826f03f1 0x18d440e84030e49))) (q (q (w 0x206c27f8047073e 0x256408e811f1362 0x13a439f89b70b46 0x28c1bd85730e8e) (w 0x1bc284850b0ea2 0x13a4488873e8c6b 0x142c05185730e8e 0x1ccc3a8837b0a12)) (q (w 0x24ce49983d4903b 0xca43168809073e 0x5fc40e807909fe 0x1d1c274873f0c6a) (w 0x1b6c1bd8573121e 0x1ccc2e987590142 0x28c284850b0bb2 0x35c08d40a18ea2))))))))) (q (q (q (q (q (q (q (q (w 0x68c19984c88bb3 0x7241a488e28347 0x1ccc1f1868c8c6b 0x15d2346c18102fe) (w 0x28c284850b06f6 0x110c1d2863c86f7 0x1ccc24e849b0876 0x2fc01285e506f6)) (q (w 0xd8c08e811f008e 0xf0427f880100de 0x142428585750d1a 0x31420a437b8146) (w 0xf041f183750eb2 0x1cfc27787470d1a 0x15d41bd86db09ea 0x142428580a30ae2))) (q (q (w 0x246439940c58ea2 0x15d41e0868d018a 0x28c284850b0142 0xbcc4b740a18ea2) (w 0x31621387648147 0x16ec2d7855b1161 0xdd605082770b46 0xdee05082771161)) (q (w 0x10561e08a5b0965 0x5d41ba845506f6 0x2b5c1778ade86eb 0x15640ba83750e8e) (w 0xc6c05086db04ee 0x16dc2ac82770bae 0x7ec05086db0e66 0xdee037836286eb)))) (q (q (q (w 0x1792284c24b03ed 0x15a2346c619038a 0x1f641ba475184ee 0x207613b831486eb) (w 0x1d62361c30b0d85 0x1ccc1ba889f913e 0x28436d8277062a 0x169421385ac9163)) (q (w 0x142c2ee85c6921f 0x123c1ba87590ab2 0xbbc05081fb1162 0x1d9c089877e86eb) (w 0x3d407c85ec9363 0x22c41ba8b1c936f 0x22c62d385ae86eb 0x28436d827706e9))) (q (q (w 0x1d1c19d88b486eb 0x16a41f88885080a 0x135236dc3750142 0x64c2bd80f9039e) (w 0x1e6a0c9c531110a 0x1cfc20283a90a22 0x1d1c45a8aa50676 0x142c17986db0326)) (q (w 0xdd40f580a109fe 0xb2416141938556 0x1c143fc81928a23 0x28443685a305f2) (w 0x1b0a0c9c733113e 0x1d6438286c38a16 0x1ccc0c987650efa 0x1b6e02b83528327))))) (q (q (q (q (w 0x1d1c55288af0e7d 0x2841ba850b110a 0xbbc56987590b46 0x227e0c987250e66) (w 0x1d944dcc6c30eb1 0x1c9244fc89f0e66 0x227c38281931206 0x1dc414586f08327)) (q (w 0xca448b428b8142 0x1384275873f13c3 0x15fc2bd82af037a 0xdd4050850b0516) (w 0x278625c89e095bf 0xc52145c28b0e09 0x1eb451f4aef84e6 0x38c1fd80270666))) (q (q (w 0x15f42d389b3136a 0x28fe14584ff0afe 0x23dc56f874715de 0x64c44f87050142) (w 0x227e0c087d68327 0x21120c9c0a10326 0x60418b4af38302 0x10c020885295f7)) (q (w 0x22d43a34aff81f6 0x21242f6833b0692 0xdd408980d701c6 0x1dfc21b8a72916b) (w 0x118453f836d116a 0x1d642eb85a308c6 0x11542ac84ff0d86 0xfac0fd80a10326)))) (q (q (q (w 0xad245ac1750e4a 0xbdc2308a7f15d2 0x3ec1f584ff0b46 0x38c06b8193074a) (w 0x2c2627f87b895d3 0x64c487850f0a25 0x15fc52b45138142 0x2c243268a7f0bc6)) (q (w 0x21041d28ae908d2 0x38c06b819307d6 0xb6c0934a578a26 0x17b447b8297018e) (w 0x2bfc010836d0bfe 0x1e7c3bf8a79088e 0x21041d28a57110e 0x13fc45a870501f6))) (q (q (w 0x144c1f587330326 0x69c26540c78e4a 0x16b41b683f50c12 0x13fc2d184630ff2) (w 0x38c0c9837503d6 0x144c4dc80a10a1e 0x1bc42c6873f1276 0x93c4b2861c824f)) (q (w 0x158c2b485a70ef2 0x24f428a8a7f088e 0x2bfc2f585e50c7a 0x3ec420811d074a) (w 0x35c07181270e0a 0x144c1f5819309fe 0x1d62093c0a10de2 0x179431e86c308c6)))))) (q (q (q (q (q (w 0x1c1407a80f90042 0x1dd408c811f088e 0x31c093879f0efe 0x1ccc0c984ff0a26) (w 0x182a063c6f10e4a 0xbbc18b41278c2a 0xb6e22a8b04852f 0x2b1a265c8b50e65)) (q (w 0x64c265870505b6 0x158a16dc0c70e4a 0x132e28a85ad070a 0xc6c13680e51579) (w 0x31c050872509fe 0x18443a340c785b6 0x1b0c51e85110eb2 0xdd405082c9021a))) (q (q (w 0x144e4818ade85b7 0x23dc2898a3f0e8d 0xb6c382890315de 0xb6e06387330142) (w 0x277a289c50f0ac5 0x160c0d58747128e 0x1c1414f82a3154a 0x1dc4072888b0656)) (q (w 0x16bc213873f0a2a 0x142c3fc87af115e 0x64c1ba81eb09fe 0x2842d182db0de2) (w 0x49e09381d086eb 0x1afc08987790515 0xbbc18b86c30e0a 0x1bc41ba875915a6)))) (q (q (q (w 0x31e39980c705b6 0xa2e3ac85dd0b95 0xb6e17c82f30c39 0x16e43fc84cb1322) (w 0x2840c984ff0b46 0x156428582ef0516 0x31c247819308aa 0x31c57d81fb0142)) (q (w 0x31e45187768143 0x1dda0c9c3eb14fd 0x25644c141fb8b56 0xdd60de82b48517) (w 0x127227fc57b09a9 0x10ec33a417d82fa 0x110c1e4849c8a17 0xf3622183cc8ceb))) (q (q (w 0x1b0e18a81ed0f8d 0x1352102c1cd0409 0x2a8a378c24b049e 0x7b414e47058392) (w 0x1c9614783150f8e 0x5b2399c3550835 0x3a42f2473f80a6 0x18e40ce861c8e8f)) (q (w 0x17c07c811a8eb3 0x22d602481f69147 0x240e1d583a10acd 0x260e07680eb0cad) (w 0x1022387c17f0e1d 0x277e3b389b9874a 0x102251fc1130635 0x295e4db85ed0692))))) (q (q (q (q (w 0x2af649e85150ad1 0xd240fb803f1091 0x96c0f341c98392 0x28dc185817300a2) (w 0xb6418a4349830e 0x292c2624ac78532 0x10b431e832f07ee 0x28fc3b38409074a)) (q (w 0x2b1c2c3850707d6 0xfac52b85eb0bca 0x12e40e480d701c6 0xcbc4a883f68393) (w 0x1a6c51b86aa92a3 0x86430b8586958f 0xeac44942198a0e 0x132431e834703da))) (q (q (w 0x187449483f5087a 0x12e4134826f07d6 0x35c07185e50bd6 0x38c1f580050432) (w 0x254430bc4b901ae 0xa6c1f584b90c6a 0xc5c08989de8c6b 0x161c21e82d90c7a)) (q (w 0x179430e85a71252 0x35c07183eb0bd6 0xd2623e834885b3 0x27ca4efc3a71149) (w 0x7241014ad388fa 0x72610186350536 0x17b4204805f1169 0x10f41b64635936e)))) (q (q (q (w 0x1e44b68809067a 0x18d448883290f7e 0x22d606b80e307d6 0x2b7e18585d30b95) (w 0xb6c2318ac112dd 0x866282821895d3 0x2b044a8857b0b79 0x189a582c66f06da)) (q (w 0xb7c334858312a2 0x4944b785ab0a82 0x254658285ff0c3e 0x7d42bd84c10b5d) (w 0x182c10c81d305b2 0x45407c85e3000a 0x9bc06b80e307d6 0x10f449444c184d2))) (q (q (w 0x24fa4b7c63d0c32 0x25443dc4b05887a 0x17b432583d492a3 0x1e44048343067a) (w 0x35c07189110652 0x192e45a82750ab2 0x130651f893b0981 0x25b41b648b58ece)) (q (w 0xfac31a83290c5a 0x2c2649d80d701c6 0x4741888b0512a1 0x1d3c4b785e500be) (w 0x2c2413b826f04d2 0x24ec2608409074a 0x22d406b80e307d6 0x80c0e4864b01be))))))) (q (q (q (q (q (q (w 0x10e431e41c98536 0x10143b98499073e 0x127221cc3eb0936 0x2afc534864b80f2) (w 0x1410c843908b6 0xfac07c89b70bca 0x7240c088550302 0x80c06b80e30536)) (q (w 0x22d6316836c8393 0x1b641f58405067a 0x2a0c36c88b492a3 0x26dc49d89510806) (w 0x72410180e3022a 0x22d62f688b492a3 0x10241d2893b0686 0x38c1f589510ece))) (q (q (w 0x72410186d901ae 0x1e44b688b48393 0x38c1d289110652 0xc440fb48b581ae) (w 0x257c0e2805f056a 0xfac4208203116a 0xdb245ac0fb0ece 0x17b43df84271276)) (q (w 0x1d9c1f58841074a 0x80c06b80e301f6 0xd0c0e488b50db2 0x7261f581c91082) (w 0x7d40fc824503a5 0x4644db8a6892a3 0xfac1fc849308b6 0x2a0e17788ea92df)))) (q (q (q (w 0x17c204804903e9 0x85414c4b0981f2 0x10a44a88587035a 0xcf4372860b0c0e) (w 0x178c2f5863f00de 0x3e407a80fb136e 0x1410c8389080a 0x2c3607c80f501f6)) (q (w 0x2982587c3410656 0x186c3cd865d0b4e 0x2c3c1fd4a61887a 0xfac202829b07f2) (w 0x84c0e94b0f8ece 0x254454281ad03ee 0x253c4bd8a3e83a7 0x2c4607a80f90bd6))) (q (q (w 0x85410982ff0625 0x74a109ca85035a 0x17ac30586070682 0x2c3c07181150bc6) (w 0x3d407d81c90536 0xfac202876701f2 0x10141a08b0c842b 0x20041d0836c85ff)) (q (w 0x3ec4db80050432 0xb7a189c40301ea 0x19742fb85e90186 0x160c2bd85af0a3a) (w 0x246c53083ab09a6 0x100c13b826f0622 0x7e40fa8179048a 0xc4c4a18021004e))))) (q (q (q (q (w 0xfec21588a30712 0xfac1fc829b0392 0x22c430a45f7842a 0x86413b826f0a3a) (w 0x2544305860f0c86 0x91407a80fb0bee 0x8401381f903ea 0x228c1fc83890626)) (q (w 0xa6c0e482150856 0x1d3a2fbc3eb07f6 0x17dc3f4460f8ac6 0x4541fa835e8bef) (w 0x25644bd46438806 0x8523f4c469147e 0xf52321c5f70c86 0x84c0fc827504ee))) (q (q (w 0x2afc1b484611002 0x18ac2f284030626 0x181c00282190c8e 0x3ec07c85e30bd6) (w 0x44c3f442138536 0x17ac00282190c9a 0xa6c07d80f90bc6 0xd941b38383093a)) (q (w 0xfac32183f70426 0x35c07182150392 0x84e2fb81150226 0x18d42f68a851611) (w 0x6b458443138c12 0x85c10c8605000a 0x8661c2837a842f 0x35c189821706da)))) (q (q (q (w 0xe9414d81c901c6 0x109c1f582130812 0x85e2fb83f5042a 0x8662fb83f50431) (w 0xdb428385031409 0x10241d284690432 0x35c10983130caa 0xa6c0e485f701c6)) (q (w 0x85c10a842707d6 0x85c248837a842f 0x85e10a85f707ea 0x17ac305860703a5) (w 0x1bc1a083430bc6 0x866191836c83a7 0x38c06b81d30811 0x140c10c41d387d6))) (q (q (w 0xe9423082f71532 0x16ca10cc3eb0812 0x18744bd81f90466 0x24ac2c381bf052a) (w 0xd041a1863f0bd6 0x11a41b5842d00de 0x10241d281d30432 0x84c1898655042a)) (q (w 0x7242fb80e301ae 0xfac10b83f70536 0x1cc20e9c213145e 0x163436a4213895e) (w 0x46a0e4c1d30392 0x47a0e9c40906b2 0xfe44b784930042 0xfea10ac3eb07f6)))))) (q (q (q (q (q (w 0x85e1f581d383a6 0x86654c84d10569 0x1b8c1b2c78f0ded 0x10f448d86e486d3) (w 0xfec1c48405067a 0x1bca1b5c3eb07f2 0x1bdc374867d15a6 0x9dc18887650546)) (q (w 0x250c0fc817502fe 0x10dc1b58021004e 0xdae1f583f907f6 0x1bbc3718b1106c9) (w 0xb5c1b580e501c6 0x7243b380fb01e2 0x84c1b6436b8b22 0x47c1e083a102ea))) (q (q (w 0x26dc03788010842 0x85c22a84010806 0xfec1c484370856 0xdac2c883eb07f2) (w 0x130430b8a3e8427 0x24ec45a80e501f2 0xa662f582988807 0x12fc26185871612)) (q (w 0x10b448783f71252 0x11a2248c3eb084e 0x9bc13b897b15d2 0x295c31a864f0cd2) (w 0xdb431486270c72 0x100c20483a50922 0x35c1f588b51276 0x29ca201c0e50dde)))) (q (q (q (w 0x64c1b64491830e 0x12fe23084630b46 0x109c216c42d0b61 0xe941d088008983) (w 0x12fc32a84c108d2 0xfac06b84030626 0x3940e4836b0dde 0x118c53042138426)) (q (w 0x1e2c13782770dee 0x29e437186ef05ae 0xccc1fc838906d6 0x9140de811b01e2) (w 0xfec01381f503f2 0x16440e483eb01c6 0x9c151821300ca 0xfac10980e307f6))) (q (q (w 0x1d9c10182fe8427 0xbfe1f583f907f6 0xbfe17f81811285 0x10e2199c32f1079) (w 0x38c2f286ef0226 0x1d9c07a80f905fe 0x26dc19e836c85ff 0xfec1ac881486d7)) (q (w 0xfac20282ff01ca 0x26dc02f85e085ff 0x116c55f836d0bca 0x85406b80e308ae) (w 0xfac19982ff0dde 0xfdc1c18a008667 0xccc189836d14d2 0x1bbc10a80e301ae))))) (q (q (q (q (w 0xbfc22b845b07d6 0x1e3a189c2130392 0x46438180f105ae 0x85424987571486) (w 0x117418980e507f2 0x7241f5821305fe 0x1e542df42138b22 0xe2436c836b0852)) (q (w 0x85607d86cd01e2 0x85417fc0270545 0xfec16b878f0dc2 0x101436580e507f2) (w 0x3ec36680f107d6 0x84c2c881c90ece 0xdb417f89b6842b 0x1b343c786e108c6))) (q (q (w 0xb5c10b80f101f6 0xfe41fd83890db2 0x39410a842b07d6 0x16440e482130d96) (w 0x8562e98a728393 0x2ab217fc6090c7d 0x17d2189c32b067a 0x78c272433384ee)) (q (w 0x100e499836286d7 0xa8a214c60b12a1 0x8c40fc44398336 0x141e048805a8927) (w 0x16ce274854509bd 0x17d6223843d0c79 0x16b216ec2dd0b0d 0x29441fb45f78afe)))) (q (q (q (w 0x18161f584050882 0xc4a028c05103cd 0x173230bc3230686 0x24d2314c173077a) (w 0x23642b2462b8ba6 0x190e0cb82c08c6b 0x1362327c545159d 0xccc3a74669838e)) (q (w 0x1bb432786f28667 0xd8a372c6eb0dee 0xe841ae478b803a 0x8a605082288f2b) (w 0x1dea174c0a105d1 0x2843f5477b8142 0x1e1e05087868fd3 0xc0a0cac0a10329))) (q (q (w 0x28447743038142 0x36050800c8fd7 0x5a009c0a10025 0x2844d740178142) (w 0x23be050899e916b 0x291a495c0a11301 0x28454f49518142 0x25be11981ac8143)) (q (w 0x19ca493c5a7124d 0x42415f4981801a 0x26be17a861c933f 0x23aa109c1eb0425) (w 0x25b2517c24d0496 0x5c333496d8652 0xc343f54a3f801a 0xcec2044a478b92)))))))) (q (q (q (q (q (q (q (w 0x1ee41d0891494a3 0x1e5248ac50f121e 0x4c4c04795874a 0x133252bc0171303) (w 0x298627a81b10a42 0x29a600680170ca5 0x8a24f7c30d13dd 0x3943714a85861a)) (q (w 0x24a44f5861c953f 0x15fc15e84cc955b 0x2afe2da85b10a1a 0x6aa526c9391499) (w 0x91c18b4acf8986 0x1022556caad0636 0x26dc08e85ed0086 0x2ba61f5818101ae))) (q (q (w 0x16d2584c58d0dfd 0x15fc14e4b0d8716 0x72616481c8961f 0x2804574838306d9) (w 0x1dfc1f583f7004a 0x2c462c6874495d3 0x115e22d845715d1 0xe84204811506c1)) (q (w 0xe944204ae9874a 0x2aa411683149627 0x2ba43dc4b17853a 0x2c343bf83eb08ae) (w 0x10b621683eb07ee 0xb1a22bc0e50dd1 0x1bb2574c30b03b6 0x2c3c2d84b0d9182)))) (q (q (q (w 0x2c8e0bf8676961f 0x2cae07f83430811 0x12ca596c4b90991 0x3943754b2f830e) (w 0x2a261868a889663 0x10b2599c52f0b95 0x210434d4b358882 0x1c1c48a8b08966f)) (q (w 0x164437e8187042a 0xe9459b884108aa 0x10dc1f584010f72 0x11242168447084e) (w 0x1ee248acb35085a 0xe944244b09888e 0x109c3c780f10f72 0x2cde0e4842d088e))) (q (q (w 0xc2418182e90759 0x245459a8b36875b 0x109c2208b08922b 0x1fbc1d2842d1613) (w 0x2ce60c3880a966f 0x1ee259dc0970165 0x242a59ec42d084e 0x24433980730142)) (q (w 0x5bc0b98129025a 0x9e4078830b0cfa 0xe94481840904ce 0x61c10a86f3167a) (w 0x11542c883eb0802 0x1b8c10986cb086e 0x111c59a86e9166e 0x245421684490d32))))) (q (q (q (q (w 0x134c0ed872e922b 0x3c414f8583146e 0x2c241d283ab0812 0xfac22b8b370dfa) (w 0x84c36989150536 0x6aa584c42d0882 0x177c26182330c02 0xa8c2bf80270b5e)) (q (w 0x3e407a888b053e 0x212459ac21301ca 0x245421387b9074a 0x10b42238b09091e) (w 0xc1c18082289093 0x1d343c18b108603 0xeac20480f1147a 0x1bdc0e48a7d074a))) (q (q (w 0x84c370842707d6 0x1c2c2168441088e 0x294c3a648499092 0x2cf459a89b8922b) (w 0x10b4223844107d6 0x1d9a216cb371092 0x10b4302484981f6 0x26e61dc85c48c0b)) (q (w 0x1bf253ec61707f5 0x2ab2584c0f10f1e 0x101402385eb1362 0x2fc1f583f7004a) (w 0x10b4012c7670efe 0x2ab65848766817f 0x12ec28b826d05b1 0xe9c28985630ace)))) (q (q (q (w 0x17ac1a3836d073e 0x101402380e3136e 0xb663b380f507d6 0x1d9c38380f514fa) (w 0x3c43c783eb080a 0x11f424843478ece 0x12ee2e984010d36 0x111c21e83470f1e)) (q (w 0x3c421b85910892 0x10b405f8aad0ece 0x169421740bf8c0a 0x9b455e82d8868f) (w 0xd1c4d889eb0c32 0x38c2f285fb0246 0x37c4948405008e 0xfac3b380f507f2))) (q (q (w 0xb6418983fa8247 0x10f425d870705b3 0x9421b8449088e 0xfac20280470b22) (w 0x72437e876701ea 0x48c53186f2804b 0xb64379412388fa 0x10f434c8187042a)) (q (w 0x48c21b8449088e 0x1ba407a847d0616 0x1014023802505a6 0xfac20080bf0ece) (w 0x2124302842d0b22 0x2cd43b34025885a 0xfda012c025085a 0x4c53440bf8bea)))))) (q (q (q (q (q (w 0x8560098a3e8247 0x72451e83410e99 0x84c37080f10dee 0xfac20288490e16) (w 0x726012842d0ece 0xcec1a089150e19 0x10140e480e507f6 0x10b41f588490e16)) (q (w 0x9601282130dc2 0x72617a826d0631 0x1e2a16cc32b1589 0xcc42a083fb0796) (w 0x184c31385e30cde 0x134412681d10c16 0x170441d85a9074e 0x84c17b879701fa))) (q (q (w 0x1d9c1f58405008e 0xc044dd4313804a 0xcc63b181b705d2 0xd1e06b80e30bd9) (w 0x102425f834303a6 0xc6a0e9c02507d6 0xb641fd4409845a 0xfac25f8347085b)) (q (w 0x3d4012846308c2 0xd720e9c1d301f2 0x14e42de4385870a 0xdb407189b6885f) (w 0xfdc2d18193087a 0x943b383eb07f6 0x64e01283eb1576 0x26dc14c863f14cd)))) (q (q (q (w 0x3d419583290c2e 0x11c4a783410326 0x74c3b383eb080a 0x64e0e98313004a) (w 0xc4e52982351549 0xb6c2de855d0629 0x12ee2d185af0ff2 0x12fe2de8ac10629)) (q (w 0x8a22fdc3d70965 0xc52302c301102e 0x9c5674617925e 0x18fe2d782a30466) (w 0x17d23c5c5390ac9 0xfdc06c80e90bca 0x180c31f479787f6 0x1e5c2d183f50bea))) (q (q (w 0x101402388a5074e 0x84c3b387af07d6 0x960e98193004a 0x920c9c7a50b81) (w 0x225435440259236 0x1ac42c586c683a7 0x1cdc2c586e88427 0x42408187188c7f)) (q (w 0x20ee18082c28f2f 0x237417482a9035e 0x2126198858b0f2e 0x56c0448a5b0299) (w 0x40c33982c10602 0x76c58648dd8212 0x84c1f580f111ba 0xd7a46ec025030e))))) (q (q (q (q (w 0x2c3407c811505b2 0x118c23083eb0682 0x237451e86ed01ae 0x84c22a81871092) (w 0x139248ac02501a2 0x1aa24d8c4f114ca 0x28fe2c589bb81be 0x18fc01289151016)) (q (w 0x24d248ac45d004a 0x212437a86f70ba2 0xb9a532c213030e 0x6bc38c8229019a) (w 0x76417482a90ec6 0xeb428882c103aa 0x1b3c3c142e78ebe 0x225c27243ad8dda))) (q (q (w 0x2992533c4f11362 0x162c1734a65804a 0x76c52c86ec94d3 0xc2c1b282c101e2) (w 0x941098a690dee 0x202c0128a3e86cb 0xd96068891506ca 0x58a424c1871091)) (q (w 0x113c46882c305d2 0x1e5c23d84710d02 0x84c0c383311092 0x58c579873682c7) (w 0x26ec012836501a2 0x37c34f4331804a 0xcc62c583309093 0x23743b282ef1585)))) (q (q (q (w 0xcc437a836501a2 0x1b3c3e948d1804a 0x237427886b491bb 0x234437487d30676) (w 0x202c01283310dea 0x9453443318662 0x23460688025147e 0x1bdc068847d14c9)) (q (w 0x245657986e891bb 0xd9419888d111ba 0x234440580250426 0xcc601282130662) (w 0xd960c084410c19 0x58e01281630e6e 0x1c640ec87970589 0x58c306c0eb01da))) (q (q (w 0x940e94163804a 0x1834173416382c6 0x58e01281630d8e 0x58c01287db0d51) (w 0x1d9a0b1c58b0662 0x154c0b842e788ba 0x1f6e044814a8c1b 0x9437a8589114d)) (q (w 0x1bd20b1c1630662 0x940b182cd0592 0x1a44360875a82c7 0x1d2a198c27d04fe) (w 0x175c27788d19182 0x1a4246ec02507d6 0x10dc5364a3f80d6 0x29a60cc876a94cb))))))) (q (q (q (q (q (q (w 0xf5c556c44d0d01 0x2aee25a84b1151e 0x2aec46e889b0419 0x16d244dc329004a) (w 0x175c28784b1086e 0xba4198889b0eb6 0xcc62db80250d8e 0x226244dc8f90551)) (q (w 0x1efa44cc32907d6 0xcc444c48dd886e 0xac415a8583037a 0x108407d886d08aa) (w 0x1c240c382f70802 0x21bc39b4331804a 0x940b187090662 0x2aea198c02503a6))) (q (q (w 0xf7c34048998ba6 0x12bc09688f987b2 0xc3404b843702e2 0x143c36382e90b6a) (w 0x61c23e88990eb6 0x1dac0cc889a957b 0x1d6c3608691157a 0x61c23e84211132)) (q (w 0xca43af840107d6 0x2914114476b804a 0xcc6198876a9133 0x1cda3b5cb130f71) (w 0x218a44dc0251472 0xcc444d486381d6 0xfac4dd88868663 0x1124536489b8d52)))) (q (q (q (w 0xcc619880250d52 0x1d0a522c47b0d01 0xcc619880250b1a 0x1682489c0711225) (w 0x21a255ec4f90baa 0xba444c48699056 0xcc62c583309133 0x1e7a560c34706d9)) (q (w 0x17408d479f81be 0x2b3e1398a9a958b 0x244a584c2f90ec9 0x11041fc49138506) (w 0x2b8e28a8ae29623 0x1ea2589c4f11619 0x95c57847a981f6 0x26c427284e1041e))) (q (q (w 0x1a640de8455030e 0x10043cf87a910da 0x296437686e30dee 0x95e37180fb1026) (w 0x1314223851b1535 0x2cd63768a6d0396 0xa5459a88c31361 0x21b40de82b10b06)) (q (w 0x2c4c20082f70f52 0x1bd40b186e301f6 0x1bdc12b83eb004a 0x58c37180fb1626) (w 0x9437a86eb1026 0x84212bc3eb0662 0x143c2b2826714d2 0x58c37180fb1626))))) (q (q (q (q (w 0xcc41f580250dea 0x64415b86f30a5e 0x3ec5898a590dda 0xfac37581630dc6) (w 0xcc437a86e904ae 0x113c00b4a69804a 0x19cc50d8b35889a 0x158c0c580730782)) (q (w 0x1e7c36086990cfa 0xcc437a86e90ba2 0x1bcc297850f004a 0x64415b88c3120e) (w 0x95c2e88a69161a 0x58c37180fb1626 0x9437a86eb1026 0x1f0419886e907d6))) (q (q (w 0x162419883eb0dd6 0x95e19880250dea 0xca45368a0715d5 0x226c0c384010842) (w 0x9407d876708aa 0xb3c01281630e12 0x15c39f42b784ae 0x1a04271812d06a6)) (q (w 0x61c1eb856b07ba 0x138e12685bc8663 0x6f419888dd095d 0x1aa40c38abb0f52) (w 0x100421083290f3e 0x3ec3b3845507d6 0xadc3a584ef004a 0xb3c01281630e12)))) (q (q (q (w 0x175c24842b784ae 0x10dc01284011136 0x16dc3b38455056e 0x1c2407d87430e6e) (w 0x9412b82cf02c6 0x95c167874314da 0x1dac3b342b7804a 0x10f422380fb07d6)) (q (w 0xb3c0b1870914da 0x1592198c02504ae 0xcc2248c5690746 0xb3c0128743056e) (w 0xb3c3a181bb04ae 0x173212bc02504ae 0x163412b42b78aa2 0xdb419e835e84af))) (q (q (w 0xcc61f58b2b068e 0xd1c1b687950ef9 0x10f4223833100c2 0x95c0b186e307ea) (w 0x1bac5368257114e 0x144c379433184ae 0x12cc1e083ad0a8a 0x10dc2248699030e)) (q (w 0x11f401286f50ba2 0x29b429786f70dd2 0x1bdc2e8847d0b96 0x1bac19882ef05ee) (w 0x9437a81630dc6 0x285a0b1c2570dd2 0x16240b1433182fe 0x110412b80250dea)))))) (q (q (q (q (q (w 0xfac3df880c82c7 0x9412b86f502c6 0x95e2278aac82c7 0xeb623784790d01) (w 0x144e2268b351301 0x62c08e806b0cf9 0x8940b1473f82ea 0x1dae01287430ecf)) (q (w 0x22ba30bc2f90c2d 0x1e7e28783291056 0x1e2a3d4c8230b5d 0x18408d478b84da) (w 0x20ae08489b08f83 0x1cec453c1db14cd 0xfac461c4011182 0x184630882c291bb))) (q (q (w 0x23740788a3d0e76 0x17443a285d50e82 0xa3c598829e91bb 0x58c14d88dd0dfe) (w 0xb3451286fe91bb 0x58c3b3874511ba 0x222a3b5c76b0ba2 0x3e446ec46305b2)) (q (w 0xd044608a71080a 0x26060bf8690920f 0xd4a468c3eb11a1 0x2a9402b854d8a9a) (w 0x100407888d114a6 0x5cc2a985cc91a3 0x241e1f589069363 0xcec2b58a410809)))) (q (q (q (w 0x241c3a58a53154a 0xfac3af85d7030e 0x1aa421e84370ed6 0x940b188250892) (w 0x26c22b5c4010842 0x241e185847d030e 0x76c55285c3058d 0x15ac2e988d1120e)) (q (w 0x209422486a90ed6 0x1c622b5c02502c6 0x1dc40b148d18252 0x3fc07e8b16920f) (w 0x3f614782f7142a 0x15ac01289070e11 0x9e01387a281ff 0x22122b5c3011585))) (q (q (w 0x209421e85a311ba 0x3fc2c4876a91bb 0x1dae414873681ff 0x241e07f8163004a) (w 0x281e396879f0e69 0x1cb250ac7710df9 0x20a407f8a418ece 0x225c18f40ff82c6)) (q (w 0x241c2c480fe94a7 0x111c21e879a81ff 0x1ef63de851c920f 0x21aa40bc305102d) (w 0x1d6c348886b82fe 0x11c434083dd07be 0x108425b84b10d5e 0x299e18382c68d5f))))) (q (q (q (q (w 0x1aba534c1db0626 0x10dc22486a9030e 0x3fc2008737104a 0x58c4148163004a) (w 0x20ae0ed882a8d5f 0x155a556c2250d0d 0x11ec20888cf0d6a 0xf8c14484b30aee)) (q (w 0x2ab40bf81188823 0x58c078841101ca 0x13e407f8589059a 0xc5a208c4370d5e) (w 0x5a405b457782fe 0xf8c04184b31577 0x15ac1428577155a 0xbbc21b81630b12))) (q (q (w 0x3fc16684110586 0x104416281970d5e 0x58c41286af059a 0x21dc11286a08823) (w 0x15de0b186af0b12 0x162437f44118822 0x7ac11280fd155b 0x179c20881630d5e)) (q (w 0x1bfa07ec1630822 0x1dc44488589044a 0x3f40b180ff0d5e 0x3f40c3857681fb) (w 0x104616688a681fb 0x1cea2bbc2250e81 0x3d407c8a3d11ba 0x80c3a288c301e2)))) (q (w 0xb3407283eb0aee 0x162407e889102c6 0x284207ec0ff0d5e 0x1dc455640ff88fa) (w 0x3f43b381630d5e 0x58c4148a4081fb 0x3f607e86af0b12 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(18,991319),(19,29139541327877),(21,7674638256168252850309),(40,1035923583082487951),(59,11275468937),(60,6778658893),(80,1013429776952729733),(81,8523726907),(95,1783483732058554436),(97,1270064574820999191),(98,69825230233662),(99,4685981961960171290686),(109,222653050953734),(115,434205),(126,11342266455),(127,9445881507354093748381),(128,3173083187703512612868),(145,981897982156013608),(147,262474118076930293647676858374),(151,999920078253432979),(152,981889732597473426),(171,8228238735114278961292),(174,436899747497435168),(177,92915846799412),(190,53332488618013),(198,32038489781849259799265284),(199,125356473065513),(200,140204444623079),(201,314467903286734918135088365612),(202,105015844151461),(209,55531914207237),(211,10773132750418941878276),(212,10773348927599370633253),(213,10773348923201055662084),(214,10773348927599370608644),(219,828761848849604741),(220,8707908163811694452869),(221,6778789975),(228,62126098341920),(231,262460819745340580137078677510),(232,10847144907794660253702),(233,136349911867512),(242,819750800968704134),(243,1035923583082487942),(244,1035927981531652230),(253,572019281995743291),(255,1040492),(256,1035925232752582793),(257,6778707988),(258,56630687752199),(265,10939727924),(266,981897982156128310),(267,5838651412),(268,4685936904520669257750),(269,38085074311363111413989420),(272,6778708021),(274,827445),(275,255045269358156281734655688708),(276,102266259734690),(282,1144046262788087982),(299,9150598491985956544632),(302,8560329690579020873862),(303,68010157747887788702957702),(312,368657),(325,1819524075559919648),(331,1564704),(332,17531416866987303042596868),(347,1148539964663251119),(350,11073396786),(364,3911115110478472429574),(365,1819524075560099884),(366,441397847687389234),(369,103915929829531),(371,69825498636310),(372,851279847053607069),(383,161085299392611),(384,105015642783906),(385,1148522920622260386),(393,76775645023141753464930473),(398,15302434948),(399,896305396087570564),(408,180241),(409,16107003945),(411,13691822212),(412,1144046262788145326),(419,27447697414),(420,77077507516117049029140630),(425,117661570228358),(426,126457663250566),(434,8523620439),(436,6789212549529869926452),(437,1044962120432017543),(438,1837526928123871308),(440,923326993851793540),(442,91813382119446),(443,932334193106534532),(445,5369266217),(446,986377388634980484),(447,119860593524899),(450,51132458647620),(457,9445818464106941358256),(468,69826572378191),(470,9408956494009484279928),(471,62129320009796),(474,1153061706366836926),(475,118761685901462),(486,53331481591825),(498,1080987069898653895),(499,17614360175956980680733000241349042180),(505,5839044627),(510,486444291267788820),(513,2271892347914856024107295610896392),(515,136351858475049),(516,3020202016),(518,572019281995948094),(520,1121523315171057833),(522,9445746397711977930833),(532,118478493701241618152095750),(533,6376087572),(534,32039855003058992589193222),(535,572024230469156911),(537,628941247698974383220416757902),(540,29140078370836),(555,123157382692885),(565,38085074455495893823635532),(578,1148536666665377990),(582,101717040857129),(584,62129655373872),(585,490917101146767368),(591,14905203422929881440260),(597,745540),(605,222109872562282),(607,110621398517234025747824702),(608,778331),(613,67077793497165),(621,8597223179276330131606),(625,572024227046481959),(635,126457663250575),(639,67627347927078),(643,7305658333200229924999),(644,283753167957860360),(645,262472608211085504101229117484),(648,855784546662424726),(649,68010231742057156204273716),(654,13429734148748914294828),(659,131957302001868),(660,131957302001836),(661,131957301805228),(662,130307430383788),(672,13503521126143398363182),(673,13503584176538181550126),(678,9408915964910768808070),(681,131957436235919),(682,1144045712428294318),(683,1144045712428351662),(693,9187302802008508219542),(694,884827),(699,131956697071669),(729,1148550411634647238),(748,1476550664),(751,213856219611140),(752,6509740040),(753,216055242866692),(754,218254266122244),(755,139650191573045),(756,1751958533056086060),(757,222652312633348),(758,224851335888900),(759,59380406452244),(761,3318029),(762,217710416601166),(763,7248511027),(764,3219739),(765,77380144799411771899764896),(767,3350811),(769,3252517),(770,549700692219197857197966205078),(772,3350821),(774,72544367756494956485935258),(775,1080924390957080656),(776,6789226060328819630183),(777,3350823),(778,1769972931565568044),(779,8523825199),(780,1783483730447679532),(781,1751958535203831884),(782,1819512527466643500),(783,1842030525603495980),(786,3350833),(787,1769972933713313868),(788,9408839390521353044118),(789,1148550411231936695),(790,827483),(791,80273342496875),(793,3252551),(794,9408839381170336399408),(796,1824016129241759820),(797,14647264289761727758386),(798,1783483732595425356),(799,123153356161076),(800,3187055),(801,104465954168995),(804,69825901322327),(805,454916894853013536),(807,1148550411634647206),(808,3318111),(809,756685010740740136),(811,1026900988382969956),(812,1143994578694602878),(813,1080944183911415920),(815,963850593599782998),(817,277331515939669833294834925612),(819,819735405523927094),(820,495452588557656105),(821,1035908187637710950),(824,1008886589873487968),(825,810728206269186100),(826,6510190624),(828,32038489781849261208666118),(832,1117012568181407864),(838,2150079035656061487387155575750660),(858,1044962120432017577),(861,1153061708514517182),(863,3691421716),(864,7584129041),(865,279253417023840293),(871,1035926876180766772),(877,117661570228375),(882,54407786769205916978675764),(888,56631426015279),(892,8855473082259450224692),(898,56631425835015),(902,139653278580805),(903,7583809553),(904,1071984270166646953),(905,62129185398825),(906,532369834232716843631435153543),(907,6493974569610130817105),(908,1116972980930379896),(909,3911083585281550499844),(914,34088551882793),(921,8486502191234995634310),(927,8301845569623447470102),(931,1787958190533656582),(936,62129655382057),(938,69521425910060841983803542),(940,2150185509078721687464053985058853),(944,56631157776466),(945,6936804533563372576901),(946,8523595838),(948,7248511044),(949,136354475212853),(950,4564057206446336809721012212007047),(951,434226),(952,450613),(953,53332622811168),(954,47832447057940),(955,572024230469492798),(956,67624126308374),(957,8301953676907440742550),(958,51682885484599),(959,6174728212),(960,6936791011218812985484),(961,60480052568134),(962,1580821749363753036),(963,77380661380308377741394082),(964,140202229817494),(965,69826572550191),(966,6778290196),(967,140200082071702),(968,123709555400854),(969,59928753053766),(970,6375989316),(971,1116993323036344440),(972,30240126828564),(973,32039854985043497118449708),(974,55529901023268),(975,925797),(976,69825498669118),(977,4563836948),(978,38387490413869084560539692),(979,101166009729078),(980,7248191508),(981,8188076061),(982,3691421732),(983,1040476),(984,69822679760934),(985,6778748957),(986,1652879343401680972),(987,277332120402588647808677019694),(988,38085074460002242498510924),(989,2150190450259744745562835697844228),(990,277331515939669825596911108140),(991,6778749010),(992,1476558855),(993,69822679744544),(994,495452588020785190),(995,34088551882790),(996,7248601189),(997,76774980719648480066453646),(998,59380406648900),(999,13355491408),(1000,999453),(1001,69825498636358),(1002,8523710556),(1003,62128917299232),(1004,1040481),(1005,56825896815999337094086789),(1006,1121527164670107745),(1007,6510329948),(1008,1080989267109191734),(1009,62128917282848),(1010,7584096348),(1011,9445818464106941382829),(1012,77380144857964065150599372),(1013,9445881505701738938530),(1014,75324130598982),(1015,5839044663),(1016,9445854489604888641720),(1017,53332488224785),(1018,62128917102633),(1019,6778429481),(1020,8188207149),(1021,572024230469156913),(1022,7583637536),(1023,2292187139941694766760776815820844),(1024,5369282601),(1025,1941626),(1026,10133700616),(1027,6778748948),(1028,4698177577),(1029,12080873493),(1030,136901278072884),(1031,999521),(1032,139654687866980),(1033,125356405727284),(1034,6509723656),(1035,9408839379524223475862),(1036,6778568712),(1037,6778568745),(1038,7583809577),(1039,125356539945014),(1040,67076383940677),(1041,8254824468),(1042,753717),(1043,98967321542696),(1044,794677),(1045,9187518997881305768087),(1046,753747),(1047,753732),(1048,140202498285725),(1049,92370050818182),(1050,104466222637213),(1051,1121500773102297238),(1052,69825297104947),(1053,828762948294164630),(1054,53331817504836),(1055,2751725588),(1056,47834259308599),(1057,140203706269879),(1058,6510329888),(1059,30238717313031),(1060,123155772080149),(1061,2147647493),(1062,30240126844950),(1063,25993897608793307228454916),(1064,4169464113549619372064),(1065,391851654179504150),(1066,2751725590),(1067,47833453879334),(1068,29139205685253),(1069,62870636653085369849487502),(1070,6174449684),(1071,72845455256526777146785932),(1072,55528894308390),(1073,99516339634323),(1074,140203706269883),(1075,999887088206897294),(1076,508966138299514948),(1077,925713),(1078,8523595831),(1079,69825498636343),(1080,1153061708313141463),(1081,1144039658133823529),(1082,393245),(1083,5838905373),(1084,3221561382),(1085,8191327255110284394548),(1086,495452589698629654),(1087,100066027552789),(1088,712733),(1089,7674638264415596716168),(1090,572024230469492830),(1091,5503164436),(1092,66497856833787026402869393),(1093,557109),(1094,1013428677844263110),(1095,1013430327178879174),(1096,140754602959031),(1097,60480052568102),(1098,1040413),(1099,109413756493959),(1100,9408654724793481052317),(1101,136349911810135),(1102,262474420308376188456381071364),(1103,7584096350),(1104,6778667028),(1105,47831507435527),(1106,8523726942),(1108,77380144799408473029337248),(1109,77379554463061318959366301),(1110,77379554476576516559077533),(1111,8188207205),(1112,884795),(1113,140754602934383),(1114,631422266524079377970911060130),(1115,9187564043226247266488),(1116,62126970707985),(1117,127558852329543),(1118,846777897163235461),(1119,105014636109975),(1120,56630687973398),(1122,9408852906269715513494),(1123,828762946817564807),(1124,1040432681274491015),(1125,8191210148874247389329),(1126,884765),(1127,131403989049519),(1128,9150292210922579591288),(1129,572019281995628561),(1130,1148541614534877334),(1131,572019282331623472),(1132,140202632265839),(1133,131951059410985),(1135,118210252177591),(1136,72846082459336082153635976),(1137,56631627399206),(1138,30238717411347),(1139,8781650092566125265041),(1140,218256749289476),(1141,8523726910),(1142,9445881505698315427862),(1143,633902378027517761154865971345),(1144,495452590436704297),(1145,495452590638030889),(1146,118209647976595),(1147,4161200147),(1148,9150598490336890331256),(1149,6510305348),(1150,69825498669088),(1151,140754602877111),(1152,45633893752854),(1153,62128782958640),(1154,463924642386993193),(1155,3911128621276616572972),(1156,572019281996062790),(1157,62870636594536924620849285),(1158,69822679752751),(1159,7248535643),(1160,6778650665),(1161,6383334645811997974663),(1162,123157382676532),(1163,62129185767492),(1164,6510215200),(1165,107),(1166,8523751525),(1167,7584129116),(1168,7584129121),(1169,794672),(1170,876636),(1171,53881573171255),(1172,753723),(1173,9445881505702342918306),(1174,1117010915222388856),(1175,69827176046639),(1176,9408956497308086419646),(1177,277330608876325199904686833680),(1178,140754602934455),(1179,30239858483222),(1180,56631425687559),(1181,827469),(1182,663629),(1183,753755),(1184,463926291117498400),(1185,2751725573),(1186,32040260876464610472935428),(1187,56631426277455),(1188,77380661380308928101482672),(1189,59380540940356),(1190,8523702366),(1191,8523595835),(1192,77077913146324988097437841),(1193,56631627014151),(1194,572024229395554336),(1195,8188108845),(1196,8523309088),(1197,7248584772),(1198,53330877489160),(1199,30239321489415),(1200,1026940575633997924),(1201,32038674262799146375233540),(1202,6174416941),(1203,1148550411634589886),(1204,55528558764037),(1205,118210252169382),(1206,876645),(1207,10773389486384832880644),(1208,1153061708514443471),(1209,8892262985418631422092),(1210,454893802491289620),(1211,15053047628335000698926),(1212,9445818460806795624557),(1213,1819512527466668073),(1214,69822209974304),(1215,981902380337037398),(1216,136349106503713),(1217,8412530535465772695652),(1218,55530034888709),(1219,463901000940683272),(1220,463926292258414633),(1221,53332488609824),(1222,13221019656),(1223,1153061708514517214),(1224,14942434715138039472204),(1225,14610393321811267543116),(1226,140202162454711),(1227,101167351906343),(1228,122060219670551),(1229,72845455265533976401526924),(1230,9445881515601102094542),(1231,855785096552431751),(1232,9408924972660719100111),(1233,8892267488468502978700),(1234,1144046262788169902),(1235,15053002578593220976646),(1236,53331616104480),(1237,55531914502212),(1238,6778798157),(1239,14905446627756328017964),(1240,77077876473537963310186646),(1241,56628540227631),(1242,2150190451166623604740542028726276),(1243,224855966539780),(1244,1153061707239252167),(1245,136349911810069),(1246,1148538315999994054),(1247,88255311515560969450618884),(1248,6778748933),(1249,828762947890700311),(1250,92369446477864),(1251,69826572509278),(1252,62129789771824),(1253,827484),(1254,1044961020786016365),(1255,1035946675980648582),(1256,62129319985231),(1257,6198786132583686111272),(1258,62870636653085369849487496),(1259,6912983127),(1260,824251100920053800),(1261,91816133959767),(1262,8486358059002946240680),(1263,69825297244231),(1264,7584145509),(1265,44530679490297704124348919910536118277),(1266,6778798116),(1267,1035925232349929606),(1268,53332421566496),(1269,6174384160),(1270,1946337300),(1271,1153061708514443439),(1272,8302034753247350751377),(1273,77077913344508114605703313),(1274,8301967182757513920662),(1275,9445881516150522241214),(1276,1153061708313141438),(1277,140203907621054),(1278,77379554490087314904318097),(1279,136904298913942),(1280,6510313552),(1281,4161085457),(1282,69827176546359),(1283,131956697989216),(1284,9445881507353825247377),(1285,122060287959175),(1286,69826572509239),(1287,9187523510829600923783),(1288,9445746397716005191837),(1289,69822679760918),(1290,123157516910645),(1291,2147663889),(1292,507933),(1293,9445881507354093682848),(1294,22542136016913),(1295,8523276336),(1296,1148541614803345562),(1297,8302034751047790600349),(1298,69824827285557),(1299,7584202769),(1300,131957301805245),(1301,62129789599785),(1302,72845344589573134576918664),(1303,8523210791),(1304,1117020816129425449),(1305,6510067741),(1306,1035949974583173326),(1307,140200014823574),(1308,827489),(1309,126457663250599),(1310,1040432681274646678),(1311,136349106503689),(1313,47832447229984),(1314,9150598493086273863800),(1315,1153061707238965410),(1316,8301958157414907936913),(1317,1837528577726980174),(1318,88859848212345678522023959),(1319,794692),(1320,109407246106646),(1321,7342632904284024488068),(1322,50581092057133),(1323,981897982156111924),(1324,6912925718),(1325,1810559),(1326,62129789739056),(1327,69826371133527),(1328,1085493417432424617),(1329,1148550411231936702),(1330,14831886423),(1331,100617059352726),(1332,76775645023141753464889494),(1333,454892702778163205),(1334,6778749015),(1335,56627600588807),(1336,6912925715),(1337,77380403053828803833544864),(1338,463901001477644326),(1339,3959857188),(1340,47832446959624),(1341,6644531220),(1342,32039855025579193171869714),(1343,8187953229),(1344,13503584176538181550119),(1345,12818833518),(1346,1148522920823586978),(1347,14315123789751604518916),(1348,140203236507823),(1349,6510329936),(1350,1148541614467629206),(1351,77380144799411770892746909),(1352,62127776063527),(1353,1652879341253935148),(1354,999917878961578119),(1355,8302034716959037333646),(1356,572017629976780822),(1357,314468810017979606455237853228),(1358,483381),(1359,100067638165525),(1360,32038674249289996760563716),(1361,56631425810439),(1362,1071983720276615337),(1363,5152328797761643523430703074508974),(1364,30225101070441715888963590),(1365,1008926177124515936),(1367,1819512527265275936),(1368,495452587550883862),(1369,454892702778335252),(1370,8560118009301034123397),(1371,8744747577974843482260),(1372,572024230469533775),(1373,67405289149334536252956812),(1374,9187564039927108141225),(1375,1044961020785426485),(1376,3911115110478942216198),(1378,9194094612),(1379,6125021676485269176348),(1380,56631426146372),(1381,130857387474983),(1382,34088820334630),(1383,2576145826152680132800058975723566),(1384,454892702644117512),(1385,9408924968811890999441),(1386,1035941177348726927),(1387,69826572509246),(1388,572019281996062768),(1389,3556950024),(1390,140203706269759),(1391,9408924975959052632247),(1392,9445746397715199426682),(1393,34156176271752386627190830),(1394,60480052453427),(1395,463901001410486280),(1396,1148544910854791318),(1398,1071984270166507591),(1399,7583809581),(1400,76774980796214072717869191),(1401,794718),(1402,11207573545),(1403,13355491369),(1404,8781690619454541864968),(1405,794686),(1406,12819243040),(1407,47832446869511),(1408,855784546662424742),(1409,47833453936695),(1410,91),(1411,9187491977934352736390),(1412,8523595823),(1413,10773132750418941878293),(1415,6174449700),(1416,6510231572),(1418,262474420123940274566078980100),(1420,100616454529047),(1421,1035951623850614990),(1422,6510067760),(1423,122603130593312),(1424,1153061708313141311),(1425,85771570913308),(1426,122060220711095),(1427,3221561380),(1428,118209782267967),(1430,56631627382820),(1431,9445746397716005126301),(1432,125356405981205),(1433,1153061707239112815),(1434,1013431426018943123),(1436,123707139039253),(1437,6494042131851214160008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2852357c5890e59 0x64438547679052 0x182c17a81d0914f 0x8a20e8c2b10566) (w 0x139a305c28304fa 0xbc44d748c386a6 0x26be18082c691bb 0x28f250ac01f0545)) (q (w 0x13cc39d4a41859a 0x26c1144aad89da 0x2bae02a84e49587 0x220a586c4cd0e85) (w 0x5e434f48838502 0x16ec17987a49627 0xc145424b178b7e 0x2cae1808172950b))) (q (q (w 0x2ec05a82550519 0x2cde31c82da84ab 0xfea0f0c1e114cd 0x14cc3ff4b3d86ae) (w 0xa760cd829c8fff 0x230a59fc06303ed 0x26e04f809b04c6 0x28f204fc2510401)) (q (w 0x62456942018592 0x230e2808ae284c7 0x26a3ffc5030ffd 0x72c53a409b84b6) (w 0x244e0c2891284b7 0x58a53ac06f14f1 0x1ac08f4a798dde 0x2912571c17f15a7)))) (q (q (q (w 0x232c3024a4588e2 0x25c0b848cb8602 0x2b2e2978aca9683 0x5ba549ca930a85) (w 0x67c1504b43825a 0x1a40bf811c968b 0x122c18682b680d3 0x2d1e1ec84b2856f)) (q (w 0x187a3bbc4ff0eed 0x13825a4c27304da 0x2d2e0cb86c90a8a 0xa82189c2610625) (w 0x3d408c42a18526 0x2d3e1ec84ae969b 0x25f25a8c1970589 0x2d4441d497d84d2))) (q (q (w 0x56405080b49077 0x2640b94159825a 0x94c1144b5388f6 0x27b458c831696ab) (w 0xc4c5524b1982f2 0x1fc0c381588627 0x29ac196879c82b3 0xa4414f41a5834a)) (q (w 0x14bc5768b028f3b 0xdd61ba80fb1532 0x1f5a204c4090545 0x4723ebc18108ba) (w 0x178c2144a6b80c2 0x29ae07c8a6a8853 0x2d2576c12f002d 0x19ea01ac0350062))))) (q (q (q (q (w 0x2d213cc27704f2 0x187c4bb4b578122 0x276e4ed82c092ef 0x263a5acc0dd023d) (w 0x5dc50b4b5b88de 0x285e06e8ae282ef 0x215e0e3834110ad 0x2c9a5aec17916b1)) (q (w 0x34408d48db91b6 0xa06140822896bf 0x1d825b0c2370519 0x2372442c8850afa) (w 0x2d8e18d831704e6 0x126a032c06510b1 0x93c2a04b658786 0xf241b645418b76))) (q (q (w 0x1404281860e96cf 0x38406a85ec8c1f 0x2dae46c84d296d3 0x47a58cc0dd1631) (w 0xd044044b6d942a 0x2dc60c484b296df 0x23025b9c109058d 0x86458149019202)) (q (w 0x261603389848433 0x89e1a08a71044d 0x178c193806706bd 0xeac23487b90c9a) (w 0x21f420583f10a06 0xd0407d82051082 0x212c2f5420594e2 0x78c5b9432781b6)))) (q (q (q (w 0x11a60ed8b0087e3 0x18823dcc45d1109 0x1b32310c27b0bd2 0x12ca425c6e105ee) (w 0xf3c3074b018316 0x6844f2460f8e9e 0x2dce19d8a8c9607 0x1352541ca830585)) (q (w 0x27fa282c5050a06 0xbbc46f4b75821a 0x2dde22a8b2491bf 0x2d3a0dfc1bf0d19) (w 0xe2c28e468d88f6 0x103c44b8352969f 0x138427282c50a8e 0x6fc47482b296f3))) (q (q (w 0x2dee14780d501c2 0x138426f805903c9 0x796505835480b3 0xfc033828f109d) (w 0x213e08c811f053e 0x17be40985ef0dd5 0xc3a5bec18914e5 0x11dc259430f84c2)) (q (w 0xec4009835496ff 0x27f623989fc9703 0x7608e801d0231 0x18625c1c26f0635) (w 0x25125c2c9eb1252 0x270408c811f007e 0xfc010871a928b 0x46408f83ff07f2)))))) (q (q (q (q (q (w 0x10402184d68043 0xc625c3c953023a 0x1045504b89926e 0xad400e811d052a) (w 0x10647b8b890562 0x297a550c31f0825 0x224252fc7dd0a5e 0x107455e4b898ba2)) (q (w 0x15fc40184cc957b 0x2e2e151829f0332 0x2a9e1b7838f154d 0x2e36409837b0d95) (w 0x2c0e58185811141 0x1af21bfc44d06fd 0xf7c5114b8f8b12 0xdfe227837e9723))) (q (q (w 0x119a1c2c3890709 0x2e4e31687858f0a 0x1d1a5cac3a50f35 0xd1426c474781b2) (w 0xec41aa4b97839a 0x2b5c4e1887c9733 0x20b41fc487d8a62 0x2e6e22087e49387)) (q (w 0x5417b896b0ccd 0xbbc0cb80110016 0xc8c28a8768973b 0x1dc444886668ed3) (w 0x19cc48e86c90ba2 0x545cd86b90b16 0x2e3e5c780110016 0x221e224882d110d)))) (q (q (q (w 0x65c5cfc10d146d 0x16343cf86569743 0x2e8e00880150016 0x245a50ec17f1439) (w 0x143c2c185f707ea 0x2e9608687a6922f 0x168c17b87fb143d 0x2e3c01287188ff7)) (q (w 0x2e9e00880150016 0x5435f8ba10ccd 0x19cc07280110016 0x2c5d3865f1746) (w 0x19aa5d0c011002a 0x2e7416b831315ae 0x199c08687a7058e 0x168c45787fb0d7a))) (q (q (w 0x1b245d3865f032e 0x2e3c5d18ba10ab2 0xc4e00880150016 0x19aa3d3c10d1195) (w 0x14bc29881bd09ce 0x4343338a99056a 0xc4c18f841b01e2 0x258427586529533)) (q (w 0x46c450806f171f 0x245c0df8b8e9743 0x18bc2728ba101c6 0xdc41bb831f06fa) (w 0xa542c281bd0626 0x19c0718028922f 0x17ac03e81a90656 0x17a430e85f10c02))))) (q (q (q (q (w 0x27840e681cb038e 0xa5453f89170cd6 0xad41588585051e 0x434333877911ee) (w 0xc7c3178a8d01e2 0x2a6432c40298626 0x5fc0bc8aef0052 0x604555402988ee)) (q (w 0xddc1be802900fb 0x1f2014c31306e2 0x199c086841b08ee 0xc7c1be865905ee) (w 0xa4189837106ee 0x1dc42c686728053 0x434333879f12c2 0xa40c08aab151a))) (q (q (w 0xdc41bb831f06fa 0x278433540298626 0x199c2c684690cae 0x19cc31782ef16c6) (w 0x17ac037865301ca 0x35c071811d00c2 0xa454680f10232 0xa418b8313063e)) (q (w 0xc7c58f841a80fb 0x2e6c55545f18626 0xdf41b8837700fa 0x2144555407d8626) (w 0x106c22a84770b82 0xc64139804101e2 0xc7c1be862f05ee 0xa4189837106ee)))) (q (q (q (w 0x1da2020c07d0cb2 0x17c4555407d888e 0xdf4086841b08ee 0xc4c1b88377063e) (w 0xa602086670052 0x10606b80e30bd5 0x3f22f8c5d101fd 0xddc014897f0c5e)) (q (w 0x1de6189837d06e2 0x194c389858912c1 0xddc2c586730ef2 0x1de6189837d06e2) (w 0xa4428c02512fd 0xc4c1be837106ee 0x282a014c7790e32 0x174c4c7477988da))) (q (q (w 0x240c29b88a4922f 0x12e4378894092ff 0x19c03082269283 0x2a6622d840a844f) (w 0x261a58fc17f0d25 0x11408e498780de 0x2bac12e4b8f80c2 0x22361a6888c95d7)) (q (w 0x211a5d0c46d082d 0x3340a5484780c2 0x145c2da40cd8192 0x2e9e125821a9747) (w 0x54a3f9c4450fe5 0x1fca171c14d05c6 0x1754256417b82f6 0x174c4a447f387ae))))))) (q (q (q (q (q (q (w 0x5f6222817c9293 0x10c41d9839114ad 0x2ea628787d4888b 0x2eae1ef83d914ad) (w 0x1baa5d6c2771391 0x26841aa4ba99752 0x1664209898f1416 0x2ebe18586e28b33)) (q (w 0x155a5d8c34715c5 0x43451e4bb392e6 0x42c0828aa0976b 0xf7452b4aa1882e) (w 0x11b45d54bb787ae 0x295a5dcc4b1096e 0x2ee422689fd089e 0x11241fe49fd8316))) (q (q (w 0x19f44fe86991016 0x1bac28788130d82 0x144c25843fd8b12 0x61c289c8a9151e) (w 0x16242cc48a988ee 0x22a4379459988ea 0x112434c48a987fa 0x166437b88a90f5e)) (q (w 0x19f22ccc3fd0de6 0x2e32454c6c11412 0x64437988a90782 0x7ac2e885890dd6) (w 0x16842cc86e69153 0x22a436584f102c6 0xd7a0b1c5d10dde 0x14343e648a9868a)))) (q (q (q (w 0x117443d45798af2 0xf3c2b147cd88aa 0x27f60968a5690f7 0x19ca0f2c1e51379) (w 0x1842f24b8d820a 0x1f943744bb980ce 0x7425ddc6f3086e 0x1842c283ef0bc6)) (q (w 0x202c08d83f91002 0x3c4086844d0dc6 0x104c20b8a570676 0x6c2678437111a) (w 0x2eec25086b11542 0x7461c884450782 0x7442f1c0250dcd 0x2eee3d786f683a3))) (q (q (w 0x111421b84a5131e 0x280437441d183a2 0x7441e08437177b 0x10dc1e08a0083a3) (w 0x183630685cc977f 0xfbc1a2833f05b1 0x1ac1fc83ff06c2 0x144c33e84251016)) (q (w 0x128425383e3176e 0x1bbc5df86e9094a 0x1bb422284370782 0x202c53d44a783a2) (w 0x2eea289c33b09a6 0x2e8c3ff8513137a 0x109422687691252 0x1bb425386f3086e))))) (q (q (q (q (w 0x1be4513442583a2 0x2e0433e84850dee 0xe442128a571756 0x7460e884a70de6) (w 0x11140e883e50825 0x2ef20e8c4a70722 0x10dc1e081d10942 0x202c3bf41d18bc6)) (q (w 0xf963748437089a 0x19f419880fb175d 0xf9452b8bab076a 0x296c37b84a50722) (w 0xec424243b58dd2 0x26f40b18b9887cb 0x1b9c1f28a571416 0x128452d86f7076a))) (q (q (w 0x1bd41c884450dd2 0x60448c416383a2 0x58e0b183c103a3 0x270a063c531018d) (w 0xed622481331016 0xe6a212cb250dc5 0x8c1fd44458116 0x64a242c1ad0656)) (q (w 0xc8c41e4193929e 0x144e2a085be894f 0xd741b180430695 0x1da60c287a68a83) (w 0x242a3bfc3c3092d 0x8f404747a780e6 0x12d40b184b0847b 0x38c38d83f6907b)))) (q (q (q (w 0x246608382c49217 0x2e32505c4f50ae5 0x11cc52b4a5b8216 0xbdc57d4a7b88da) (w 0x5bc04c89fc9703 0x2ee408f49fd82e6 0x1bb456b86f2971b 0x2ebe04880b69747)) (q (w 0x2ede18d823103fd 0xb1a5ddc18b095d 0x7f618182c303fa 0x2ef614481850f4d) (w 0xce25dfc60b0d95 0x143c2f74bc184c2 0x8dc5aa45ef8dd6 0x15fc14e4b5585c2))) (q (q (w 0x7c3cc4bc38ff2 0x2be23ccc85901c2 0xdec1af855f0676 0x2b2c0fb455f80de) (w 0x19f242cc2771456 0x196a0bbc0dd02ee 0xd441b5465b8052 0xc4e18986c486d7)) (q (w 0x1b160968471152d 0x196a565c10f1191 0x28da57cc0eb01da 0x1bd25e2c05703c6) (w 0x2f1432d45e38bc6 0xeac21387b6978b 0x16fc2de82490aba 0x16bc1c6891b062a)))))) (q (q (q (q (q (w 0x28025e3c7af0b46 0xe343da435b86b6 0x168c3d785af097e 0xeac2d185b1084e) (w 0x2c02213c8eb0eca 0x163435844bf87c6 0x62c4f94b0181ca 0xc5a5e4c47513e7)) (q (w 0x142c24d4bcb8226 0x2282285c7730932 0x181c2ef804107de 0x1dce03080670c02) (w 0xcec26888590dd9 0x21e403783611456 0x1344376485984ee 0x10922afc52f0abe))) (q (q (w 0x704020442595ce 0x10f449483f90c32 0x181c301861b07da 0x1bbc119896f0c02) (w 0x150c17983148383 0x6b430086410bd2 0xd1c33746078dde 0x7141568a810236)) (q (w 0x1a643b486e3143e 0x1ff418a817908ee 0x159412686070456 0x16442f186b10382) (w 0x206413b8b2710f2 0xf141af832b0646 0xf4c33e87f50dd2 0x210a0e0c06f06c2)))) (q (q (q (w 0x159437b852f08ea 0x1b8c266850d11ae 0x7042678ae709fa 0x1fd437583210dd2) (w 0x178c2ac881906be 0x66403781eb0b22 0x157a0e0c277164e 0x7162b2856906ae)) (q (w 0xfea156c55b10b1 0x18dc313834707da 0x11dc21243d38c62 0xf141ab83d30696) (w 0x29742b386e90796 0xcec02481c5055a 0x1bbc13b88790382 0x1bc2c885e3004a))) (q (q (w 0x71648583fe8383 0x282156c57b16d5 0x1fec21343d39742 0x109637182f70dde) (w 0x157e18a82310b5d 0xe143ea83870f25 0x181e0958170870b 0x2d4a320cb4b0625)) (q (w 0x122c314466f8312 0x18a628189768917 0x2a9a3c9c1851195 0xcf454c4395872a) (w 0xa8606a82a0867b 0x2e12113c06f044d 0xfd455f47f5924a 0x174c5ad48598642))))) (q (q (q (q (w 0x11342388b2e9197 0x242e23e891691af 0x2f124b7c3d7077d 0x196a4bbc00f000e) (w 0x4b40948a81801a 0xf741eb89609533 0x2afe1ef8960954f 0x47c08e80f7068d)) (q (w 0x264c1b68bb9165f 0xd1c472499388be 0x2cbc03380610bda 0x234291839a9697) (w 0x2d4e11684c68a47 0x1cce00781070e65 0x247e39d891f0e91 0x2d6e56b89e10e89))) (q (q (w 0x2d6c36e881b0e81 0xb1c3f482ef123e 0xd342e2809f09f6 0x163420d833b0772) (w 0x206e1f1899a813f 0x2b8a48fc42b0f09 0xe944ef499b81ca 0xe8c1d088a493bf)) (q (w 0x52c5aa817096b7 0xa325b5c8670252 0xe6a10fc21f0446 0x2ee4454428d863a) (w 0xfbc564863d0e36 0x118c16c48a987da 0xb7447b4b8588c2 0x17a42ef82950182)))) (q (q (q (w 0x8c11989bf0c02 0x8e25c8b2d1296 0x306096844d0869 0x5440b6843108a1) (w 0xd4c02b843285bb 0x8d41dc809b04c2 0x8d6096860c8137 0x290a130c4830b91)) (q (w 0xfbc16c44338302 0xb661ff83f907da 0x24ca06dc0db11c9 0xd1a228c43d088e) (w 0x5fc50e811d008e 0x24441cf836d1266 0xca4404893b0c5a 0x1c8c3cf848380de))) (q (q (w 0x12f43fb86e7031e 0x23961a389a68c1b 0x90612083990a59 0xe6652b8355111d) (w 0x16941278759098d 0x22c445783150af6 0x1e413b89c90746 0x93e377850f0ea2)) (q (w 0xe8e29a81c309a9 0x175420e8599116d 0x146422385ac898f 0x93c37784828a6b) (w 0x93c4064483891e 0x230c2b245998d96 0xbcc1d4888508c2 0x233c4ee475985f2)))))))) (q (q (q (q (q (q (q (w 0xa061438280919f 0x29e436584831019 0x22ae0c388aa8907 0x175453d81871079) (w 0x20f624186e7083a 0x29ec256837908a5 0x120c373841d0baa 0x131c1cc4453907a)) (q (w 0x1b9c20e8a570ef2 0x114e22983998906 0x1b9c20e84c71635 0x114e229836f0906) (w 0x114c1ee83d70731 0x114e22487b28733 0x120c373841d07f9 0x18721fec3990de6))) (q (q (w 0x1f3c44744c78082 0x62425783c11756 0x2ea421b86eb08ee 0x162437586c10cfa) (w 0x1bdc1cc86f3083a 0x120c37383fd0ba2 0xff652d84168733 0x26f2241c4550931)) (q (w 0x1de61bc819106aa 0xf041e88bbd0cf9 0x11043d58699093a 0x1c3bc86f70b46) (w 0x1de61cc86e90302 0x296c20b84410905 0x1de41cc86e90302 0x162449086ea8907)))) (q (q (q (w 0x1bcc3bcc3990dd2 0x1f343ef44838906 0x1ba4220836f06aa 0x19d44c947ab8732) (w 0x1f7c3d0811901ae 0x1bbc1db80f10302 0xe6437482f70882 0x1c24187ab14ae)) (q (w 0x1ba41a687cc8f57 0x2d2c1b647b38732 0x341c086ef0f9b 0x1e8424c845f0f66) (w 0x1ba417b84410906 0x1ba40c087ab0732 0x60437444838732 0x15243f447a18732))) (q (q (w 0xd545cc858906de 0x6442e780070826 0x12243f186f309f2 0x120c37b83990dd2) (w 0x110437444838f42 0x4344e747a18732 0x1c1668bb50f57 0xff43d084830dc6)) (q (w 0x1ba43d087de87fb 0x1ece22a84838732 0x201420b43fd87fa 0xff4365818100de) (w 0xff61cc86e90f66 0x2d8c3f284430c71 0x3ec19e89e90302 0xe640dd86e88f67))))) (q (q (q (q (w 0x162437583fd0dce 0xff62c189048377 0x1eca3e7c4110dc5 0xe6437481810dde) (w 0x1ecc3e785988f67 0x166637381910de6 0x1ece1cc87d70dd1 0x1ecc37984ed14bd)) (q (w 0x1ba437385990dee 0x14bc45245998732 0xa1455a86728f67 0xb340ed856b1232) (w 0x15ae27686b1021a 0x1f3e2d18a050dc5 0xf244c882db0b79 0x1b2c0378b8306c6))) (q (q (w 0x14bc3e7836b0ad6 0xca437984ed0fba 0x168c0c086ef0fc6 0xe6437487a10906) (w 0xdae2cc86f7101a 0xdac0c887e30de5 0xe6437481810f42 0x6045a586e286d7)) (q (w 0x1f9a241c3990dd2 0x164c44b85551732 0xc041838b250b2e 0x120c2db810d0586) (w 0x115422f845906da 0x1f8c379893b0932 0x1bbc3588441083e 0xe6437481810376)))) (q (q (q (w 0x6ec2cd836b0dd6 0xd141a383fe8377 0xb3440486ca87ff 0xdb41ff8b4b0dc6) (w 0x204c49d898b0c5a 0x1ba40c086ef0f42 0xdac37686eb0732 0x2dbc4c289be87ff)) (q (w 0x26ac1b686090972 0x57425c86ef1316 0x107e1cc86e90302 0x472241c45b0931) (w 0x18f44db8a711772 0xc94196848306da 0x604377815d083e 0x17b20aec3990dd2))) (q (q (w 0xdb40c08a7114d6 0x57421d86ef0886 0x5764c283990dd2 0xda2192c45b16c9) (w 0x572196c0f101f6 0x1ba4367832d067a 0x5761b586ed0732 0xcb627c82890af1)) (q (w 0x1b8c42a80f70389 0x19f419686cb132a 0x262c0e883c107a2 0x1bcc409893b0b9e) (w 0x57437387a10ef2 0x1bbc0dd86f707fe 0x1bac1cc86e90302 0x14742b6415d8b12)))))) (q (q (q (q (q (w 0x217a0ddc66506da 0x9437a432d8106 0x434534433d82ba 0xdae23b8b2486d3) (w 0xda4379891d0dd5 0xda637b833d0dce 0x20621ccc4ef0e21 0x10416d43d19176)) (q (w 0x15ec2c085bd1142 0xffc40989be87ff 0xf4403380610ee6 0x14bc08689af0456) (w 0x1bbc35884bd0732 0xe6627781db03d6 0x14bc1e8cb2911d5 0xda41cc86eb154a))) (q (q (w 0x1bdc19e86e703b6 0x13745bb88a486d3 0x1b2a1ccc52f07a2 0x1bd41b486f30382) (w 0xe6437343d182ba 0x6ea1ccc6f7067a 0xcac0d6860916b6 0x20041af822d0646)) (q (w 0x6f419d81f503ee 0x156427484e109be 0x1bac1cc806f07a2 0xda436586f70dde) (w 0x125405483d483eb 0x11c024811d03ee 0x18cc32285130696 0x18e431e861b0cda)))) (q (q (q (w 0x24443168809073e 0x24ec2d1832900de 0x93c26786ef0153 0xcf41b486cb03ea) (w 0xcf437341f58dee 0xcf601881b8849f 0x7d21b4c3310cf9 0xd2a1ccc10d15d2)) (q (w 0xd7c1b18637073e 0x26fa1e8c115068e 0x228403387730b02 0xe642f143ff823e) (w 0x70437a439982ba 0x1b2c20fc6f302ba 0x13742e643998732 0x259c1cc44838836))) (q (q (w 0x93c0fa848903ea 0x1a620fac1f50616 0x289c33e4399876a 0x13761aa8b24892b) (w 0x13d42668a6103f9 0x2e1c14c858683fb 0x7d437682ab0972 0x1b2c0d68a6e8533)) (q (w 0x6ec0fe8609068e 0x143419082990dd6 0x16941f6856d11f6 0x8423580e301ae) (w 0x19d44f583a11252 0x60442281d10882 0x7d437686ef0d62 0x43437a80250ab2))))) (q (q (q (q (w 0x6b60ae85e30dee 0xc2c0d689fb0dd1 0x202c57141ad8dee 0xdbc337877b0cfa) (w 0x2ce4571867c83fb 0xd5402981730312 0x4340fa841b03fa 0x7f60ae85e308ee)) (q (w 0xc844098a610d95 0x1ac18c835f04ea 0x1484505429982fe 0x20643b989be868f) (w 0x1bac40984b9130a 0x187a1aac1eb068e 0x14fc22881bb1252 0x20641c188eb16b6))) (q (q (w 0x1b2c03788011012 0x19f41f1828706aa 0x106c19d85550532 0x178c2ac86ed0dde) (w 0xbbc37485b702ba 0x7f418383010456 0x7d435886e908ee 0x6b40ae85e3021a)) (q (w 0x105c22a819283fb 0x23f424784230cea 0xc04115815d0302 0x178c08686b105de) (w 0x5740fa86ed03fa 0x28ec1634193835a 0x4340fa8419076e 0x123c0ae85e30846)))) (q (q (q (w 0x2b520c9c19303fa 0x31c17781730cde 0x1d520d6c1890676 0x17743bd818706de) (w 0xc2c24485c90836 0x6b424a41fd821a 0xb6c20d89910dd2 0x2b5c22a87f90996)) (q (w 0x1bdc37c89c70b46 0x4341da869903fa 0x1bbc0c986f30bc6 0x64e0ae81f50dda) (w 0xe6a0d6c32306f5 0x266426b41f5931a 0x7f62c285810566 0x16c214cc35703a1))) (q (q (w 0xfdc14c84d70af6 0x1b8c22081c703fa 0x9642e641fd8326 0x1bac37284e900b2) (w 0x15140c985590f7e 0x17a202cc6f70dda 0x20b402c429985ea 0x93c37b848903fa)) (q (w 0x1ba43ec86cb0882 0x1ba202cc6cb083e 0xe7c54541fd8fb2 0x1b8c22d80fb0816) (w 0xfca1aac6e90326 0x2bfc00e85ed06b6 0x1bbc5b380fb023a 0x1b8c37489e906aa))))))) (q (q (q (q (q (q (w 0x280437481810326 0x7637484410dd2 0x17940dd8583170d 0x24a43fa861f136a) (w 0x8406b80e313d6 0xbd412d831886ab 0x1bcc45a86ed06aa 0x11ac2b6850d0fca)) (q (w 0x19d40e883c10742 0x16437786b10882 0x115400e81fd0dee 0x1ba43718181122a) (w 0x1bbc213401d8326 0x64c37182f70ab2 0x23a40d1848480b3 0xa542f486190c02))) (q (q (w 0x8b413485830b0a 0x261c57387b1056a 0x1bbc0378059038e 0x64c36586e305ee) (w 0x11d43be86e68347 0x740c986e308aa 0x68c37b801d122e 0xd56590801c83fb)) (q (w 0x1bdc2e9854503fa 0x1b9a0fec01d0346 0x3ec482835796e6 0xabc15a858301e2) (w 0x64c37181c706aa 0x3ec1ab4355803a 0x14bc55884d901e2 0x1b8c0e3801d06aa)))) (q (q (q (w 0x174c0fe86ed0326 0x7436581a30dee 0x7f60bc83fe8347 0x2b8c21b89f30cf9) (w 0xed401181c50d32 0x1e0c0e5833f1026 0x12f425c8893135a 0x11d40d181eb0dde)) (q (w 0x64c3718b97003a 0x1ac43f540238dda 0xd5600e84750ba6 0x834108804d03d1) (w 0x7a614284f50362 0xd540f480230dd5 0x68c0c9815d05a6 0x812011c54b0a5e))) (q (q (w 0x1b8c376801d091e 0x8c0f4c1930dce 0x16dc0f440238b6e 0x742e9802310e2) (w 0x256442384c68047 0x168c2af817f15c6 0x18b40dd41e985ee 0x19542338367040b)) (q (w 0x189413d8a1e841b 0x14fc29e81e9041a 0x168c47587650abe 0x156400e848f0dde) (w 0xbdc37681a303d6 0x1bdc0c986e30802 0x3ec10c41a38046 0x68c0c986e30dce))))) (q (q (q (q (w 0x1bb401186f705ee 0x162011c1930dc6 0x1bda02cc023099e 0x7401180591216) (w 0x16607b87c08047 0x46434c818902ed 0x5de00e81750e7e 0xe620d1c5150b5d)) (q (w 0xcc433e8bab1062 0x58e00e86f702c6 0x2b820f4c3791339 0x1b8c476816302ee) (w 0x7412784750326 0x21945df41778dee 0x2641dc81c10056 0x1ac4227844d14ae))) (q (q (w 0x8c379815d0dea 0x62437b824f08ea 0x202c4f6420d803a 0x296c10682118d32) (w 0x93c23a88d50826 0x5dc25186f702c6 0x13ac4e64177803a 0x14bc2a985ef0aca)) (q (w 0x21940688039006e 0x99c141860b05c6 0x1fc03987a7016a 0x1b2c37b84750d62) (w 0x1bcc0ae86f50382 0x740c4824f0046 0x2ec0688ac4841b 0x8a40948083029a)))) (q (q (q (w 0x1ac404880970ce6 0x2a1210cc01d0312 0x182c10c817310b6 0x1b2c1068a5b102e) (w 0x6240bb82110382 0x1bdc12784750d62 0x1bd401186f3003a 0x58e1b4816302ba)) (q (w 0x17bc4f080f707a1 0x8c37986eb1026 0x58c0c986e30802 0xcac4f14177849e) (w 0x180c2f285f30352 0x6a637786190c3a 0x6f454b80ad0415 0x10dc15781210966))) (q (q (w 0x270c14a85a705be 0x45c18a826d0352 0xa0c0d88bcb062e 0x1c3c0e0867d0d96) (w 0x61c54282d30456 0x12f403e88f701ee 0x8c37986b102ee 0x64c371813308ea)) (q (w 0x58c078815d0dea 0x172400e86f7049e 0x1bdc127801d08ea 0x4a410686728243) (w 0x5bc22783df0122 0x93c23a89fd02e6 0x61c37b816301e2 0xcec0fa4133803a)))))) (q (q (q (q (q (w 0x264576841b0a4a 0x11d410680b70ce6 0x61c127816301e2 0x4cc5428083003a) (w 0x105a0bbc6b10dee 0x93c00e84750952 0x6a60b180f10dee 0x5dc33980991669)) (q (w 0x244c0d487a7016e 0x182c0998a850106 0x1b2c0c38817022e 0x70433e85ef062e) (w 0x11d4358870f1796 0x1bd409080230de6 0x93c0b180f102ba 0x289a090c01d0dee))) (q (q (w 0x11d4099867d11b2 0x74127812105de 0xe6401186f30dee 0x48623b841a803b) (w 0x1b8c17b80231745 0x1092011c01d0326 0x740c98023099e 0x8e1dd84f6803b)) (q (w 0x2082099c4790bf5 0x3cc4da415d8712 0xa5417d82de82c7 0x4f44d141778b56) (w 0x4f604b818502e2 0x25820c9c54515bd 0xefa0d4c47108f6 0xf643b640af815e)))) (q (q (q (w 0x99405883be8363 0x2ba058c7450aa2 0x115457940af809e 0x70604281a90e5a) (w 0x195c09781491069 0x25c04889610452 0x21404186bd0132 0x2c2097c1c100fe)) (q (w 0x1c7c0d8872d05ce 0x42c025805700aa 0x8a407889610cae 0x181c0b9812d0252) (w 0x61435e812f02e2 0x70403f80850106 0x42c437871e80ab 0xec41ec805b0e5a))) (q (q (w 0x96412980af0172 0xc0437f8229061e 0x16e35e8a850e8a 0xf641df852f0b79) (w 0x1c7c437872d0b46 0x88c57887cb0216 0xc0437f82ef00b6 0x16e35e8a850e8a)) (q (w 0x113409681c10869 0xc0437f886f0e5a 0x20c02a8a850e8a 0x1c7c04289610d7a) (w 0x2584096816d0216 0x704042818500b6 0x2cc202dc08300aa 0x1c7c01287430b16))))) (q (q (q (q (w 0x3c4082871f042e 0x16c32b812902da 0x16e0e0807f030a 0x195c06781450869) (w 0x264048815f12c2 0x70402a805b02ca 0x1cb202ac08500fe 0x2be59a805b9052)) (q (w 0x33e07580b1803a 0xeac3cd842f0cc5 0x2a742d787650b7a 0x4be41284470e7a) (w 0x5a404c80cf15d9 0x8a411f828c819f 0x2cd41ef815105c2 0x526414801c828b))) (q (q (w 0x33c0a281698e5a 0x1540c286bd01d6 0x33e04b80990252 0x52c0a682e90161) (w 0x1af404c8097019e 0x2c60948055030a 0x2dc1c883b312c1 0x52c0a68b550862)) (q (w 0x6a416e40cf8d7a 0x5160c2816d00aa 0x51c0a2844f02d1 0x61402a816d019e) (w 0x1cb41ef81a8828b 0x2cc05b805d102a 0x3ac0a2815116aa 0x2c40b680cf01a2)))) (q (q (q (w 0x4a402a81850d7a 0x33e1ec8b348163 0x17406785e10e59 0x2dac0a680b3016e) (w 0x3c40b281670192 0x1540c286bd0162 0x2d0417440b18252 0x10cc3ef801d08aa)) (q (w 0x33e21b81850d7a 0x2cd404c847b02e1 0x53438f80cf0e5a 0x40c06481050dfe) (w 0x2c40948055030a 0x7404c80ae819f 0x5ac04b82e9015f 0x51635e81850252))) (q (q (w 0x10f41f58a7d0809 0x1cb423b871f104a 0x5140a680d11052 0x115404b82e9003a) (w 0x1cf4067816f02d6 0x2f402a81850d7a 0x5aa05ec0b10252 0x3340a88781015e)) (q (w 0x61409480b1017a 0x115444f40af80aa 0x3bc55b85288163 0x1cb422783df0736) (w 0x1540c2831d0162 0x2c62ac829b015e 0x6a43968b311621 0xb8a058c29b0162))))))))) (q (q (q (q (q (q (q (q (w 0x113c18e852301de 0x20a439681a907c6 0x1540c280b10e82 0x16a057c29b015e) (w 0x2bc1f5871f08ee 0x107404f82d480b7 0x12c21b8a950946 0x162c3a140af8552)) (q (w 0x74057871f004a 0x4ec0958195104a 0x1c40b9816d16aa 0x6a421b86bd0096) (w 0x2641ec80b7016a 0x61c226844f12c2 0x162c412801c815f 0x2c621b80250e86))) (q (q (w 0x43445e858b05a9 0x1cc0b8866f0282 0x6a405b8b6b0cae 0x61c1ec80b50d7a) (w 0x113422789610132 0xc2c2eb40bd80aa 0xa044ff82d5013e 0x52c45e812b02b6)) (q (w 0x209400e80bd16aa 0xb403980b10e3e 0x2dac05a84370cae 0x26402a83d9016e) (w 0x113c0d4844d12c2 0x15405786bd030e 0x5e40bf86a10d0e 0x27e23f81e880ab)))) (q (q (q (w 0x2512057c4710181 0x279c59d40b19316 0x41c32d40bd83ce 0xe5c29640c1821e) (w 0x33e012872a819b 0xafa09dc0250d39 0x1c820a0c04d0096 0x8cc1514145804a)) (q (w 0x1c720b3c1ff02cb 0xef442d4169804a 0x65610e89a50672 0x6c614f80d51551) (w 0xd4a0e0c3b9160d 0x170c2d041f5800e 0xee44158bc1081e 0xb0435a84e1147a))) (q (q (w 0x82e0ed82cd09e2 0x162437f8a9f100d 0x82c37e858b0882 0x107407e86fa841b) (w 0x8461058703041a 0x16842e8891d0e15 0x85e2c486ff09e2 0x12dc45683df0429)) (q (w 0x1a6c37d818b111a 0x209407380fd086e 0x1c0c2ca86c10cfe 0xb3c00e85890dfe) (w 0x1c1c108820d042e 0xf7c25b420b8416 0x846389801c841b 0x84437f42158b16))))) (q (q (q (q (w 0x82c366858b0b12 0x162c00e42118e0e 0x8662be85ae842f 0x1fe431c82db0629) (w 0x1d14111c5a30752 0x111c13b873d0be2 0x105a127c825087a 0x12ba02dc0c100b6)) (q (w 0x30623b810d07a6 0x62c127871f00b6 0x16c21b882480b7 0x88a02dc86b0d0e) (w 0x88e21e844704ee 0x12cc13083d9157d 0x1d142e8830b08fa 0x21ac343818b0446))) (q (q (w 0x1074412871f086e 0x1e7c39e86d500b6 0x85c108820b0b12 0x1a5c38986a080b7) (w 0x16c2c5801d01ce 0x7202dc20b0b12 0x162c36e87410fee 0x16e105858900b6)) (q (w 0x74108c8290e69 0x106a111c05b0b16 0x1a82127c34d090e 0x63c00e42538fee) (w 0x96614d8826831f 0x85a0bec3cf02f9 0x854396428d9052 0x162410582230da6)))) (q (q (q (w 0x1cb202dc28d00b6 0x82e10b8589044a 0x2c1c1b783d70fd1 0x13b42c484df042b) (w 0x88e02d88b70baa 0x55a15fc7d104a5 0x34547844f0116 0xafa0abc0af030e)) (q (w 0xe6a167c01d0b46 0xe41ee844f1006 0x2bc0ab800d0066 0x16241118547059e) (w 0x17542c585a3000e 0x1fdc38f415780b6 0x17540e08214859f 0xfac52884e48383))) (q (q (w 0x55c15d80f1059e 0x16c276858b003a 0x320abc10d0b12 0x168210ac44f089a) (w 0x162c12e81c1091a 0x13b42ea858902ae 0x55e0f5800700b6 0x13942a3810d03e9)) (q (w 0x16c27682bb09c2 0x1b5411086d083eb 0x22dc20e84110443 0x16242c5801d03ea) (w 0x1a6a0abc05b02ae 0x21743e884371422 0x44454f841d08ee 0x168c0ab858b003a)))))) (q (q (q (q (q (w 0x1c004805b0baa 0x444453805a8223 0x76c5bc88b682af 0x13b40c886e1059a) (w 0x55e0ab811100b6 0x740ab819110e5 0x16c2c481110b16 0x55e43986e08223)) (q (w 0xb420e0c0570381 0x162c0fac70301fa 0x70407e8aea84bb 0x1624381825d116e) (w 0x82c37d805b09da 0x283c082866681fb 0x16c276811101fa 0x1fdc32940fd8416))) (q (q (w 0x151c36d81070cae 0x162427284e100ae 0x13b42c5801d0222 0x15e15d82cd00b6) (w 0x40c4ec88610cad 0x20ac27281bd03c6 0x15c45b81c1083a 0x44407e858b003a)) (q (w 0x82c02d84ed0b12 0x88c2978a8280af 0x64452081571192 0x82c2c5801d00ae) (w 0x55a07ec58900b6 0x162c00e85890322 0x8ac097410580b6 0x10f42d182ef0602)))) (q (q (q (w 0x6a45a14111904a 0x4be0c383dd154e 0x444097859b096d 0x10dc2d182bf030e) (w 0x741108105104a 0x162c02b80fd059a 0x82c2c4805b0baa 0x742c482210fee)) (q (w 0x27fc07e82cd0b16 0x1af2082c20b00ae 0xb3408286ad0fee 0x16242c5801d01fa) (w 0x27fc0fa86fa81fb 0x15e07e820b00ae 0x15c55e82030df5 0x7454f87f70d9a))) (q (q (w 0x16c07e85890dfe 0x258a02bc58b0416 0xa3402b405b94ee 0x3f65c7842880af) (w 0x209a082c829031d 0xd0c56041118b16 0x4be488835f078a 0x15a0abc79f1021)) (q (w 0x21a202bc2170ee2 0xbc418b41918a1e 0x7062448aa08353 0x2a4a0f1c5890d41) (w 0x1b520fac2f705ea 0xbdc392420b8b12 0x25c18681708443 0x52c04188988447))))) (q (q (q (q (w 0x8e4047425d8446 0x2a02047c0b9016a 0x2cd422682398026 0x183438f428d889e) (w 0x8e600b8238857f 0x2eea106c18b0419 0x1fc1f442cf87be 0xb460038a99029a)) (q (w 0x1e12169c5a90f09 0x24ec5c942d58756 0x139404d84e085bb 0xb9e2408aaa8137) (w 0xc5c21b81750961 0x175423b82f70f5e 0x1afc5bd861885f7 0x28d2187c28f053a))) (q (q (w 0x2e2a19cc4131372 0x21ac33f43438642 0x5e459143538e0e 0xa66178829886ab) (w 0x1b421abc44f0419 0xd6e22a8477110a 0x4b436280ab0299 0x2e44168812313b2)) (q (w 0x1d62055c68d095e 0x16f405182f9159e 0x2ac20e86d1110a 0x1b644138437088e) (w 0x1b741ad85310b46 0x1b5c2e886e10baa 0x79a1adc58b00ae 0xda616182c5060e)))) (q (q (q (w 0x2764308436f93b2 0x1b742e886e10dae 0x21f21c1c0570baa 0x10dc06086d10682) (w 0xcc01680bd104e 0x1b741c1800701da 0x17542e886e10dae 0x1d6456b403380ae)) (q (w 0x12a405d86d104ce 0x614019802d083a 0x15c36b853100fe 0x15642ed818506b6) (w 0x1fb405e40338b6e 0xc2c2e782c10dba 0x1eac36840bd80ae 0x1b8401987b90b3e))) (q (q (w 0x1b4c00380570dae 0x52616581488707 0x265436883410179 0x15c36b83830292) (w 0x1b4c03f8185000e 0x1b5c1a087d2817b 0x1b742e786e100ae 0xda205ec6d3017a)) (q (w 0x165405e86d1021a 0x1b8205ec00700ae 0x175436e85d10066 0xa340a94033817a) (w 0x2ec04b809916c2 0x61401c8031006a 0x8ec0dc403580fe 0x1334227852a8293))))))) (q (q (q (q (q (q (w 0xbb4419802d02a6 0x2b6436a814904aa 0x1fc0038267043e 0x58405541498dba) (w 0x264016828d029a 0xd40a4802b0176 0x1b5201ac18500fe 0xd045148909099a)) (q (w 0x1b4401c803702a2 0xf7c06082d11532 0x167401a84a507b2 0x1b74019859f0596) (w 0x2f42e885d50dc2 0x61400380570dae 0x1e7c105403380fe 0xaa01ac3e30dba))) (q (q (w 0xf8c33d40378502 0x2f61a087ee8073 0x30602b846f03d1 0x5260e581cd098d) (w 0x6e605c802b00e9 0x216c059804f1731 0x1b42027c0230106 0x2edc16d41cb804a)) (q (w 0x82e23987f283d3 0x291a088c4410221 0x20dc00e421f8912 0xde423f81e48477) (w 0x5c45aa80b283cb 0x4e45aa816a85db 0x54423d8b348273 0x32406588670272)))) (q (q (q (w 0x2dc05a802d0ca6 0x1b52065c1890d5a 0x143428f82191142 0x5bc23881230736) (w 0x2d5404c80c904aa 0x2ec05a8653046e 0x62406886ad16ae 0x1d210cc143028e)) (q (w 0x12c09c42378122 0x62435680b70196 0x32e10c82370286 0x2b4362886713a5) (w 0xf7c09184710312 0x2bb432940ad87b2 0x11c405682ed0122 0x32c1ef83d90246))) (q (q (w 0x62435681470286 0x225406086e0815b 0x1e4436880250dbe 0x11c421a84a50942) (w 0x1a5c04886530192 0xf7c09183e3015a 0x12c17640c987b2 0x219c54b823d0ca6)) (q (w 0xf6409184710192 0x2b40c486ad07be 0x14e449785668097 0xa4448e81b0815b) (w 0x1022064c5a30ff2 0x72065c17901ba 0xf2c1b141398b1a 0x112409a414382ba))))) (q (q (q (q (w 0x6c6175801c828f 0x720d7c1af0039 0xb2c00e41b7836e 0x8de154801c8433) (w 0x3ba11ec7630039 0x3b400e40ef8536 0x3ae075801c81db 0x7212ac29b0b1d)) (q (w 0x6cc00e42a7854e 0xaa6164801c8367 0xb5a0dac1b50039 0xa9400e42c98536) (w 0xb2e174801c854b 0x7216bc8bd0039 0x254400e42e991ea 0xbb6288801c85d7))) (q (q (w 0x115a1b4c9830039 0x80400e43838536 0xe2644c801c8403 0x721c8c8630039) (w 0xa6c171439788d2 0xb8e57c801c8537 0x4e200ec25d0039 0x1d9212ec4cd057a)) (q (w 0xaf62d185bd05aa 0x9e07480270545 0xb5608481030cbd 0x6421ccc0e11689) (w 0x15b4483879b065e 0x22241c441918a1e 0x88c165432f8596 0x2cfc2f5401d803a)))) (q (q (q (w 0x11344f941bf837e 0x34c5a643a988de 0x17ac4c2851c81a7 0x17a430e890f0cba) (w 0x73414a83850f4a 0x14fc15a82b109a2 0x7363b288f711d6 0xaba1c2c187151d)) (q (w 0x8c45a943b187fa 0x63e09c818e8767 0xed6313864d08c9 0x19a21d8c1c70761) (w 0xede1d882ef1666 0x6e21dcc13b0d51 0x66c24941b987c6 0x16bc1c6851c8777))) (q (q (w 0x264428543bd8b62 0xf3e4aa879a877f 0x224a1e8c785162d 0x16d21e9c531132e) (w 0x216452743e98882 0x1c9a1f9c44110ba 0xe8c0c643fd8fc6 0xa7c0cd819f0b06)) (q (w 0x11f431543a38546 0x9c43c9867a8817 0xc5a207c6ad0456 0x11b451a41e983d2) (w 0x104e2e989f68823 0xf3a20cc47d095d 0x110c21d823112b2 0x16bc0c086170636)))))) (q (q (q (q (q (w 0x73a1e7c5a30f5e 0xe42b7441f8092 0x16bc483850d04e2 0x1b4c2ea821704b2) (w 0x13cc088852f0a7a 0x1b7c2d188a505e6 0x1b440128b090eca 0xf8c5b840398db2)) (q (w 0x1b6448387ae84e3 0x16c420789c4884b 0xbe42d18477084a 0x16dc425810d05e6) (w 0x103c57986d2881f 0xe43b288a50a7a 0x24fa01cc9c70dba 0x18d2207c79b120e))) (q (q (w 0x8ac28b8273150a 0x3941a1888a884b 0x1a5c4f984fd0687 0x16244cd867b01ce) (w 0x1b4c26784750272 0xe601c86e115e6 0xe601c89d70da1 0x4e2218ca89065d)) (q (w 0x10d636684338ee2 0x10d409c82c91329 0x10d602b86df0396 0x14e429b8a9d081d) (w 0x394452807d02ce 0x103a0b3c6d90272 0x1b8221dc1ff0a2e 0x1b5c36e843502ce)))) (q (q (q (w 0x3b40a941678072 0xd0c09c444380fe 0x1b5c0b384e908af 0xf142b140398072) (w 0x10d621a86e082cf 0x106a22dc99b0cf5 0x115c01c845509b6 0x4e402b82c9021a)) (q (w 0x133c4258bc688cb 0x10d623284350b6e 0x21ea232c6310a81 0x14c422c845f1186) (w 0x8c430a44598dae 0xf2c32685670ac6 0x100436c878508ce 0x39409c42318a62))) (q (q (w 0x8c422fc0390856 0x10d436b803908b2 0x158c286825c8463 0x251c1e283210b06) (w 0xe427e82310f2a 0x10d436b85310ab2 0x97620e84108463 0x1b5a118c5890461)) (q (w 0x29720fdc2f303f6 0x13fa22cc53104da 0x1b5a056c0ad1522 0x14c4056445988b2) (w 0xf2c22f8784815b 0x100436c80ad0742 0x7ec11884590dae 0x23aa056c039086a))))) (q (q (q (q (w 0x1b5c0fdc53f05f2 0x6f44b54231886a 0xbbc2dc884b09b2 0xf2e2d185b70abe) (w 0x198c3de83ab0145 0x1e141d283ca88b3 0x13043d7844708b2 0x2b411887d903fe)) (q (w 0x100401c84bd0db2 0x13fa056c4350dae 0x198a118c92f048a 0x16d427e8a550ab2) (w 0xfcc2bf85a5094e 0x1624220880f105a 0x10d425e86d90272 0xf2c1e181d08797))) (q (q (w 0xfd414f81388797 0x1e542c1857b0b62 0xeac21a86d709a6 0xed21f9c039074a) (w 0x4e444584c10646 0xf2c20080390db2 0x72c056c3f3015a 0x2e2442086cc8647)) (q (w 0x1b5c36883eb0682 0x1b7c08886d300ae 0x1b5a1dac0ad0646 0xc8c36f8057017a) (w 0x234a056c0ad0da2 0x54213cc67b04f2 0x1e4c09680830096 0xb3c19b89d90246)))) (q (q (q (w 0x12bc019868d0156 0x12e0c386ad0962 0xd6c00780ef0271 0x12c2cf803306de) (w 0x156402b86d704f2 0x1b4c1da86e1030e 0x115419186df0222 0xd425940338072)) (q (w 0x15c36b82790066 0x1b4c1da86e1030e 0x115419186df0222 0x116c10b40338072) (w 0xcc36e85d5097e 0x1b4c22a80ad0d9a 0xe419186df0222 0xcc3e886968067))) (q (q (w 0xce1da86e10b46 0xd602b837904b9 0x4e201cc1070835 0xce019843704b2) (w 0x147424b826d1205 0x17a430d86650786 0x16d40d586010c12 0x16942d38b0f094e)) (q (w 0x3a425e880f0afa 0x15fc52a404b90ba 0x642025c80f0096 0x1fe4458878b1572) (w 0x1192055c50f0b46 0x3a40d240ad8c4e 0xcc3cf86d4820f 0x6463ca877e8247)))))))) (q (q (q (q (q (q (q (w 0x9660198a390da9 0x976019893b0da9 0x9e60718041093d 0xb3e1988ae312a6) (w 0xfec08b83ed0805 0x2cb44a9827907fe 0x22a213cc4b91592 0xc8e1fd811b003e)) (q (w 0x69c4548603017d 0xb3c13c832301c6 0x97412c81230db2 0x2cb411984b91592) (w 0xcc36a83291296 0x41c45483fa817f 0xca436c80bf01ca 0xcc36a84b904ba))) (q (q (w 0x7c1a58818817f 0x182431889bf0002 0x27941f6836d0c4e 0xe7c40c40018b02) (w 0x1dcc0d3410786c6 0x8cc0008107003e 0x1b642c089e5098a 0xcc36a83290802)) (q (w 0xcc20d3c0bf04ba 0x1144319834b008e 0x29c18d434b8bea 0xd2c40c40a5814a) (w 0x191c2a083d5014a 0x12ac2fa86270c66 0x139c45f8a8c814b 0x11d42e985450b96)))) (q (q (q (w 0x29e19d89df0dc2 0x2d6c33d8bc90dc1 0x294053835d078e 0x1b640d383f7086e) (w 0xcc36a83290802 0x96436981230dba 0x29e05f86d704ba 0x29c01982250da9)) (q (w 0xdb43098a4c814f 0x168c23084630a6a 0x23043668b890dc2 0x1b641a08841080a) (w 0x15c36b84b907d6 0x29c36880250dbe 0x1b7a05fc0330daa 0x2fc36981110396))) (q (q (w 0x112441740a7814e 0xca40538697017f 0x7f2019c0330daa 0x11ec5a340a781be) (w 0x48e4b6873c8223 0x9c20d3c1bf0c39 0xbc40d341bf88aa 0x138c3e341a785ea)) (q (w 0x17ac14541cb85fa 0x1cc038871883fb 0x9dc05982598066 0xbe454d40b384ce) (w 0x2b5c4e384cb0146 0x9762d187f90a62 0x77e08781df14cd 0x90a138c5310eed))))) (q (q (q (q (w 0xfd43ce42438a4e 0x2274551428b9252 0xa44149819f0746 0xa4614f82a30b06) (w 0xbf607980f70bbd 0xd06270854d09c9 0x4021a5c0250df5 0x1614450435b808e)) (q (w 0x23f431c81e886df 0xca0c1c183079a 0x11ac24c41b5836a 0x27541c441e98cea) (w 0x214a175c88305d6 0x137c270833b037a 0xe4a1d1c54501f6 0xb9a1dac5c715fa))) (q (q (w 0x24446842e7890e 0x18a21e1c17302de 0x15fc41c8a050756 0x2c741c382d2878f) (w 0x9b43c58a910b7a 0xe9402481cf0496 0x32c123818c8093 0x46418d803f062e)) (q (w 0x221a065c0dd023e 0x75416540df81be 0x73e15486430582 0x5cc10e809103cd) (w 0x92e18584890ed2 0x5cc176809700a1 0xd54563847d0616 0x5e42db81750556)))) (q (q (q (w 0x54c4f982e280a3 0x1461a4805085a7 0x14602882a90f1d 0x92c1a4c1690e6d) (w 0xc2c51b823b05da 0x14434f86b90d0a 0x5e40c0817f02ea 0x4e44ed872c80a3)) (q (w 0x1c74185872f0576 0x9439b423b821a 0xc2c11d82c10432 0x196a11dc10d0e3a) (w 0xaa40e7823d13f6 0x1d417541cf8616 0x104c13183e306fe 0x73c18580190cb6))) (q (q (w 0xe14130800c847b 0x92e23e85d30826 0xcc02a8a6d0c19 0x2240a98139086e) (w 0x2c15b83890596 0x288a15bc17501da 0x1dc01d42bb8842 0x3b415d83df071e)) (q (w 0x94348403b8116 0xa9401d40778d06 0x3410a808b02a6 0x3b40e78219056e) (w 0x40c11e824b046a 0x8ec23e810d0212 0x5d40bf818100a2 0x233c421403b8616)))))) (q (q (q (q (q (w 0x42408181cf0076 0x14411d847d0616 0x85c1dc403b8302 0x5e4028803b021a) (w 0x2a4c12688788077 0x10944588bad0922 0x1a84353850f04ee 0x133c2db81790d4a)) (q (w 0x11f40c983130272 0xec18583970066 0x16d421b843080a3 0x9434887430a1e) (w 0xb8c02b83130272 0xc2c1f8847d0326 0x73e012875a8117 0x11f40c9808b00ae))) (q (q (w 0xcc028817f057e 0x5d4185810d072e 0xd22045c03b0272 0x22c08680570302) (w 0x604589408b8076 0x852028c051046b 0x196c04481530916 0x181416582e30252)) (q (w 0x11f40cb819302de 0xc2c1f881e1146e 0xec04581750327 0x1224306405180a2) (w 0x1cdc39680251262 0x15c028830b0302 0x22c10080330272 0x9416a403b8076)))) (q (q (q (w 0x22e012865e80a3 0x1fc16b81590295 0x22bc4d187268297 0x168c161814b0596) (w 0x6dc03f871f0602 0x65e35b80ed0272 0x197c026c04d16ad 0xb1418080830722)) (q (w 0x1adc0cb82d50586 0x175c2584197804a 0x8e4146842108e2 0x65c1ec83df07c6) (w 0x16440ba80cf00ee 0x2c920cbc03b02fe 0xb0c18081b714a6 0x43423b82e916a2))) (q (q (w 0x6043424197832e 0xa1c138873483c3 0x19c456587150e5e 0x6dc04181810e72) (w 0xb0c0de82ef0602 0x4341748b51058a 0x5fc0f0803b02ea 0x6040b4423b832e)) (q (w 0x18fa0cbc1970476 0xb4211dc1970302 0x206c1ec83df051a 0x25c076807f0056) (w 0xac0dc865a8057 0x40c08481d504a2 0xae18382c1012e 0x1e5a0a5c0ed0295))))) (q (q (q (q (w 0x84c165814b042e 0x8ec0cb81750056 0x5fc10b86908057 0xae0cb802b0297) (w 0x2d5a0a5c1970295 0x1e4c0a08a45010a 0x1b1c048832d0602 0xe4438c414187c6)) (q (w 0xb0c0dcc301036e 0x6e2109c6c70282 0x27220dcc2c30d8e 0x4e404187430166) (w 0x1d2c29882c30602 0x6e400788c90122 0x1b1c3af82130eb6 0x8ec015814b042e))) (q (q (w 0xae01d8175032e 0x4ea059c1790d51 0x3c098816d08ee 0x23a007c0910212) (w 0x1c0078373118e 0x122007c0910212 0x9c42e080a31456 0x1a9c298840d018e)) (q (w 0x12635283c107c6 0xd5435586a3001e 0x8d40ba82ab02f2 0x44180822b05de) (w 0xac08488c90076 0x23e10b80b2801f 0x424161802b001e 0xb0c086813a801f)))) (q (q (q (w 0x2a2098c02b02f2 0x133c09c86a10156 0x1004352803303ce 0xd1c16e86a08297) (w 0x1a8c0248ad70d4e 0xeac0a582010506 0xb1447587650a5e 0xbbc35282ab0802)) (q (w 0x1a54180822b060e 0x1aac098813b021a 0x60401d817906aa 0x23c007802b046a) (w 0x4e4350400f8056 0x1aac35280ab0057 0x8cc3de40498076 0xaf418882f3164e))) (q (q (w 0x1ebc5828617088e 0x168c0bc86a503fe 0xd9c233408f8802 0x2c5c4a383d08157) (w 0x12e449d8957160a 0x168c0bc86a5011e 0x2a4350408f8802 0x1004024808f0272)) (q (w 0x1aac0c082a90066 0x3c0bc86a50076 0x14640ae894a8093 0x5e4024813a811f) (w 0x12600782190166 0x1f542b684470579 0x4c61c381ac8153 0x10ac3168b010d79))))))) (w 0x16fc0548131057a 0x10043648b9d0b46 0x3418f8b248153 0x263))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614340000019590689638055017951166504),(2,220453289377796),(6,119860593524869),(7,101167351103521),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,5172564143276018026594486747013172),(16,3911124117678197047316),(17,15436669071),(18,991319),(19,434181),(20,80273342496881),(21,85768618278940),(25,1376296),(26,136904298946775),(27,596749969941091719748711989381),(28,999917328065290387),(29,140200013889569),(32,27179261958),(36,100615783350305),(37,8449086220651964309544),(38,7674597723771606499463),(39,69520577224711166858862737),(40,963870935705747577),(42,1026944424930476065),(43,2040039),(44,3691151367),(45,262459308403576098715854749700),(50,29139809861637),(52,2751643665),(59,136353804320784),(60,6778658893),(62,925773),(69,963850593599783033),(71,67077122334797),(77,628946084066479762274056978592),(79,9445881515601102069975),(80,1013429776952729733),(81,8523726907),(82,18611342128977106231074826920458289220),(83,454900949249753117),(84,9371914352981648867369),(85,12913153249393488019533),(86,262474119257702078143942721604),(87,15101288605),(88,3911164660521277587476),(89,136349911810081),(94,6912925751),(95,557085),(96,9445881520549575532763),(97,1270064574820999191),(98,69825230233662),(99,572019281995808830),(100,4685981933919269093382),(101,477410699707129860),(102,130307430523052),(103,139652339056761),(105,47830903529491),(109,14942110415278374543366),(111,29),(115,434205),(117,86321663205428),(118,86321663090740),(119,81923415244853),(126,2068939489489641863547187101761540),(127,9445881507354093748381),(128,3173083187703512612868),(130,15301615657),(131,55530639360008),(136,9445746396615620690065),(144,123709488152726),(145,1867883),(147,262474118076930293647676858374),(151,18777495625971015758495137604439285768),(152,4503234738855163041595772449734790),(153,77380661380305079072579744),(156,1876020),(158,596754201993243226928542097553),(160,337600155542941754416681615709785828679800),(161,67077793226760),(162,126458199482470),(163,17594132365324),(164,32040334510305875207708693),(171,139654687866993),(172,68007870329103000978653317),(177,2150190451166623604740542028767236),(178,59926940852244),(179,62129789829199),(180,123159664599136),(187,69822948237338),(189,6509797393),(190,7584096285),(193,572015433302523921),(198,32038489781849259799265284),(199,6509985833),(200,53332488609860),(201,631419243803485764905967206452),(202,628946084324486453285314863249),(209,8188207181),(210,55528894136325),(211,262462330939517593770287841284),(212,3959873568),(213,10773348923201055662084),(215,95119098552372),(216,103915459944500),(217,92919806599220),(218,125905154768936),(219,828757449729155124),(221,123314566148801228077367340),(223,9445818456959309979743),(224,1148536666665009284),(226,3911124117678197342214),(228,62126098341920),(229,572024226576769071),(230,314470623812609447917865238550),(231,136355548889175),(232,794704),(233,136349911867512),(239,118209782341767),(240,123154966257680),(241,136899667460124),(242,1148544363515281623),(244,311992930013218347896875368480),(250,274854729019061315146927759404),(253,8523669551),(254,38387305667173280838107140),(255,1040492),(257,6778707988),(258,123314566148796280275042348),(261,75264524615085071064031439),(262,77379554481080115515334801),(264,131956428636213),(266,1013431426018943109),(267,2039860),(268,136901614297140),(269,38085074311363111413989420),(271,1153061706769203362),(272,69822679785513),(273,9408839372927153684625),(274,827445),(275,463924643527835657),(276,102266259734690),(280,572017632728195119),(283,846777896022474804),(284,131956026753228),(288,15906668685),(289,594280135155818921386615013516),(295,127008023109782),(297,1026906480504545308),(298,16644866101),(299,9150598491985956544632),(300,9150242665829321605160),(301,56628540219439),(302,572019282197405783),(303,68010157747887788702957702),(304,140754602909886),(305,1148550411231920273),(316,1248986027957148580642729018808290019559792656),(320,1085469776657268881),(325,4630994997),(326,1080987620459790493),(328,34156065577756802240815124),(331,1564704),(332,1751958533391704108),(333,66497266479428222669914165),(334,29140413947945),(336,3557064723),(339,12685090868),(340,101717107875892),(342,9408839381171007447110),(350,38387305914903150744666174),(356,136351858360373),(357,851275997957562420),(359,31133566331590963141845009),(361,347125403299978365944941107727243114758196),(364,477432143270805510),(365,1819524075560099884),(369,1080950232232017972),(371,1008928926507565152),(372,118208037281844),(381,75264524615082871972945975),(382,213858702778372),(383,161085299392611),(384,105015642783906),(385,1148522920622260386),(391,3910970982644939341865),(393,1966243),(398,15302434948),(399,896305396087570564),(401,262474421784259844384493846548),(402,53332153065504),(403,1823975443217399814),(406,72845455256526777952116878),(407,5172559195142712144406017662394420),(408,180241),(409,16107003945),(411,13691822212),(412,9445881510103007035607),(414,8707908163810150654085),(416,9408884439713376944262),(417,15571132469),(421,117659958976566),(425,131953610326070),(427,9445746394416463192209),(429,3173159765939943784452),(434,8523620439),(436,8412422444675662381108),(437,123709488152759),(438,1837526928123871308),(439,6778413076),(440,923326993851793540),(442,70126220505415531538866198),(443,932334193106534532),(445,5369266217),(446,986377388634980484),(449,123151745196053),(450,9445818456959444689053),(452,9408623198495906701364),(457,9445818464106941358256),(458,628946386297930151885222052014),(460,29140413915141),(465,9408924972660919296055),(468,9408924968811823866001),(470,9408956494009484279928),(471,62129320009796),(472,463909248687333417),(473,55531914272813),(474,77380661380312226703450144),(475,77380661294669605875671081),(476,136353804419100),(477,490921499461754888),(478,1639377342089166892),(479,8214690358289018238731894535847968),(481,5030587284512937070927060986265720),(483,2576143349062458126700080636739628),(487,8523694177),(489,55617339886213690410459237),(498,1148536666665394383),(499,17614360175956980680733000241349042180),(500,884833),(510,8855400979033330728992),(513,2271892347914856024107295610896392),(515,136351858475049),(516,29140078297108),(517,140203907621047),(519,3911061066182694387756),(520,8486515704233572622542),(521,1148550411231813822),(522,9445746397711977930833),(524,9408852908468805959840),(527,262464748901864310168371920935),(531,572018732441583678),(532,252556090025577527100190015492),(534,32039855003058992589193222),(535,572024230469156911),(537,1876023),(540,29140078370836),(541,38387564214349581211090990),(545,66497856775238581174181940),(546,71334740861516989099909253),(552,33853834091349940271431696),(553,827421),(555,1900773),(556,21103766332864117257644812964867719212),(565,38085074455495893823635532),(577,77077544396111991228653718),(584,62129655373872),(597,745540),(605,222109872562282),(607,77380144799411771899355281),(608,778331),(622,8486502191234995904646),(642,7181492262),(643,7305658333200229924999),(644,283753167957860360),(657,72845898136035275568423069),(673,13503584176538181550126),(683,1144045712428351662),(687,8187789357),(694,884827),(699,131956697071669),(729,1148550411634647238),(748,1476550664),(754,218254266122244),(755,139650191573045),(756,1751958533056086060),(757,222652312633348),(760,9408960997608910422173),(762,217710416601166),(763,7248511027),(764,3219739),(767,3350811),(769,3252517),(770,549700692219197857197966205078),(771,8191210155471317213326),(772,3350821),(774,117654522871849),(775,16107004001),(778,1769972931565568044),(779,8523825199),(780,1783483730447679532),(781,1751958535203831884),(782,1819512527466643500),(783,1842030525603495980),(784,277330607474187983474303238160),(788,33854018585804027250196524),(790,827483),(791,80273342496875),(796,1824016129241759820),(797,14647264289761727758386),(798,1783483732595425356),(800,127558852305022),(804,69825901322327),(805,454916894853013536),(807,1148550411634647206),(808,3318111),(811,1026900988382969956),(812,1143994578694602878),(813,131951194325124),(815,963850593599782998),(817,277331515939669833294834925612),(819,819735405523927094),(821,1035908187637710950),(823,1013423728363749521),(824,1008886589873487968),(826,6510190624),(828,32038489781849261208666118),(832,1117012568181407864),(855,136904230862944),(861,1153061708514517182),(863,3691421716),(864,7584129041),(865,279253417023840293),(888,56631426015279),(898,56631425835015),(902,139653278580805),(903,7583809553),(907,6493974569610130817105),(908,1116972980930379896),(909,3911083585281550499844),(914,34088551882793),(921,8486502191234995904659),(931,218256615055366),(936,62129655382057),(944,56631157776466),(946,8523595838),(947,15033876533),(948,67103315912816914985099409),(949,136354475212853),(951,434226),(952,450613),(954,47832447057940),(961,60480052568134),(962,32040076422541273759072332),(963,77380661380308377741394082),(964,140202229817494),(966,6778290196),(967,140200082071702),(969,67102135271651103778979985),(971,1116993323036344440),(972,30240126795781),(973,32039854985043497118449708),(974,3959857172),(975,925797),(977,4563836948),(978,38387490413869084560539692),(980,7248191508),(982,3691421732),(983,1040476),(984,69822679760934),(985,16040058974),(986,1652879343401680972),(987,277332120402588647808677019694),(989,2150190450259744745562835697844228),(990,277331515939669825596911108140),(991,6778749010),(993,69822679744544),(994,495452588020785190),(996,7248601189),(998,3911115110478942494752),(1002,8523710556),(1004,1040481),(1005,56825896815999337094086789),(1008,1080989267109191734),(1010,7584096348),(1011,9445818464106941382829),(1015,5839044663),(1016,9445854489604888641720),(1017,75264524615086170844102863),(1018,217709476692000),(1019,6778429481),(1020,8188207149),(1021,8523751479),(1022,7583637536),(1023,34156250045217882449068076),(1024,5369282601),(1026,10133700616),(1028,4698177577),(1031,999521),(1035,9408839379524223475862),(1036,6778568712),(1037,72846082454832482526281868),(1038,7583809577),(1039,125356539945014),(1041,8254824468),(1042,753717),(1044,794677),(1048,140202498285725),(1053,101167352086678),(1055,2751725588),(1058,6510329888),(1059,3691249671),(1060,123155772080149),(1062,30240126844950),(1063,47282557026324),(1064,981902380337037433),(1067,56630687752233),(1068,1044961012262281237),(1069,62870636653085369849487502),(1070,6174449684),(1072,55528894308390),(1077,925713),(1078,8523595831),(1081,1144039658133823529),(1082,393245),(1083,5838905373),(1084,3221561382),(1087,100066027552789),(1088,712733),(1089,8892267488468502978696),(1091,237588),(1093,557109),(1096,140754602959031),(1098,1040413),(1101,136349911810135),(1105,47831507435527),(1106,8523726942),(1109,9445746394416664912029),(1112,884795),(1113,140754602934383),(1116,62126970707985),(1121,4169455102501000265774),(1122,9408852906269715513494),(1125,1148550411634614491),(1126,884765),(1131,1153045214363517085),(1133,131951059345444),(1134,1819512527802261548),(1135,118209849516095),(1136,72846082459336082153635976),(1137,56631627399206),(1138,3763523143490420776966),(1139,8781650092566125265041),(1140,218256749289476),(1141,8523726910),(1143,633902378027517761154865971345),(1144,495452590436704297),(1145,495452590638030889),(1147,4161200147),(1148,9150598490336890331256),(1149,6510305348),(1151,140754602877111),(1152,463918594536169494),(1155,3911128621276616572972),(1157,140203907670241),(1158,69822679752751),(1160,6778650665),(1164,968375087236694163),(1165,107),(1166,8523751525),(1167,32040076422539074198929428),(1169,794672),(1170,876636),(1171,53881573171255),(1172,753723),(1173,9445881505702342918306),(1174,1117010915222388856),(1175,69827176046639),(1176,9408956497308086419646),(1177,277330608876325199904686833680),(1178,140754602934455),(1179,30239858483222),(1180,56631425687559),(1181,827469),(1182,663629),(1184,56631627210784),(1185,2751725573),(1188,77077913376038260135559344),(1190,8523702366),(1191,8523595835),(1194,572024229395554336),(1195,8188108845),(1196,8523309088),(1197,7248584772),(1198,53330877489160),(1199,30239321489415),(1202,6174416941),(1204,55528558764037),(1205,118210252169382),(1207,72846562295392469364818062),(1208,1153061708514443471),(1209,8892262985418631422092),(1210,454893802491289620),(1211,9408920468509389414535),(1212,9445818460806795624557),(1213,1819512527466668073),(1214,69822142816288),(1215,69826572312624),(1216,136349106503713),(1220,463926292258414633),(1223,1153061708514517214),(1226,140202162454711),(1229,434193),(1230,9445881515601102094542),(1231,855785096552431751),(1232,9408924972660719100111),(1233,8892267488468502978700),(1236,53331616104480),(1238,6778798157),(1240,77077876473537963310186646),(1241,56628540227631),(1245,136349911810069),(1247,88255311515560969450618884),(1248,6778748933),(1249,753684),(1251,69826572509278),(1253,827484),(1256,62129319985231),(1263,8523472967),(1264,7584145509),(1266,6778798116),(1269,6174384160),(1271,1153061708514443439),(1272,8302034753247350751377),(1274,8301967182757513920662),(1276,1153061708313141438),(1281,4161085457),(1282,69827176546359),(1283,131956697989216),(1284,9445881507353825247377),(1286,69826572509239),(1289,69822679760918),(1290,29138400387077),(1291,3557007377),(1292,507933),(1293,9445881507354093682848),(1294,2751627281),(1296,1148541614803345562),(1298,69824827285557),(1301,62129789599785),(1302,72845344589573134576918664),(1303,8523210791),(1304,1117020816129425449),(1305,6510067741),(1307,140200014823574),(1308,827489),(1311,136349106503689),(1313,47832447229984),(1314,1117016417612955768),(1316,8301958157414907936913),(1317,1837528577726980174),(1319,794692),(1324,6912925718),(1326,62129789739056),(1329,1148550411231936702),(1330,14831886423),(1333,5838733319),(1337,77380403053828803833544864),(1338,47832447131668),(1339,3959857188),(1343,8187953229),(1346,140200551743650),(1347,14315123789751604518916),(1348,140203236507823),(1350,1148541614467629206),(1351,77380144799411770892746909),(1352,62127776063527),(1358,483381),(1366,1121528814003601508),(1367,1819512527265275936),(1369,454892702778335252),(1371,8744747577974843482260),(1373,67405289149334536252956812),(1377,837764099563708551),(1380,56631426146372),(1382,34088820334630),(1384,454892702644117512),(1385,2147647505),(1387,69826572509246),(1389,3556950024),(1390,140203706269759),(1393,163857),(1394,60480052453427),(1395,463901001410486280),(1399,7583809581),(1402,11207573545),(1403,13355491369),(1405,794686),(1408,15369265173),(1409,55528894308372),(1410,91),(1413,10773132750418941878293),(1414,74962108724252676436459620),(1418,262474420123940274566078980100),(1420,100616454447133),(1422,6510067760),(1423,139647641436193),(1426,122060220711095),(1427,3221561380),(1429,67102135271651103980306574),(1431,224853819129864),(1434,1013431426018943123),(1435,38387305887874955239481388),(1437,6494042131851214160008),(1438,45085413138452),(1444,1842034377115516977),(1445,27447975968),(1447,13429734148748914237484),(1452,29139205857288),(1453,8523489359),(1454,3557007368),(1455,9999400968),(1460,224853684822022),(1462,29139205783557),(1463,56630687858729),(1466,136904298913975),(1470,77380403053828803833544849),(1471,9445746396616157954208),(1472,8523620407),(1473,3020234784),(1474,38387305910397900708528134),(1475,463926293533294599),(1476,140204444491959),(1477,1044961020785106964),(1478,218255205761042),(1480,8302034751047588880529),(1482,262472003637472711597468532780),(1483,60480052191239),(1485,925793),(1487,140202162446502),(1490,968375087236669494),(1491,38085074311363111413973031),(1494,62129789771817),(1495,7674638256168252833927),(1496,27447664646),(1497,5152328798668263857952305454391436),(1500,26642366473),(1505,62125964107817),(1507,8523661374),(1509,4160938005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d941c084c10579 0x1da4041814c8277 0x4b41be825f01da 0x11dc174810d089a) (w 0xb2c18089f48297 0x27d4302415d8362 0x13ec2b741978602 0x1f541a684a30a1a)) (q (w 0x4e421b8b25082e 0x5740cb808902a6 0x4c41bb83d701da 0x246c23b813b0296) (w 0x14bc08682e90802 0xd3c4b7408991d6 0xaf204ec477013a 0xf7429183210956))) (q (q (w 0x4b40098381089e 0x2741b5805302da 0x14bc04481df0c0a 0x246c23b810d11d6) (w 0x85422140538802 0x2ec4b9809100ea 0xf8c14381b1065a 0x22623b87690106)) (q (w 0xc4404ecaf512d5 0x246c054805305de 0x12401d82190302 0x3c154803302ea) (w 0x246c05480890d26 0xaa4019803b02ea 0x6040bf8049001e 0x1e4c0d8844280a7)))) (q (q (q (w 0x13438c40898786 0x2144d182cb0886 0x19bc12b8089148a 0x542026c3e3058e) (w 0xcb44b9815f04ae 0xc041658083050e 0x132044c3e3060e 0x13604484430f2e)) (q (w 0x25c40d80851489 0x2a61f182cb027a 0x2643cb8607006d 0x113c12b8a450cde) (w 0x3ac0a7403787c6 0xdc02681318252 0xde34880890152 0x22c028809102d5))) (q (q (w 0x2eba026c1310886 0x4a028c08b026e 0x21404581090cde 0x4ac140805102a6) (w 0x110c1f1804d025a 0x1440a8404d8262 0xc04041828702a6 0xf8c2218131009a)) (q (w 0x5c415c816c809b 0x10dc3d780ce80a3 0x5fc01b82a7009a 0x5d400782190092) (w 0x86403b803b00a6 0xde029817f001e 0xdc36380250d6d 0xde007821900a6))))) (q (q (q (q (w 0x1d743a283af0e99 0x144048814a809b 0x864096847114e6 0xf7c5bf842080a7) (w 0xa340298239041a 0x152029c3130432 0x202421b87d50986 0x1c3402640898066)) (q (w 0xd3401981f90112 0x17409c8b250676 0x108405b80b504ce 0xf6402884b5027e) (w 0x14c23d80990222 0x175c02482a902ea 0x3c10c80370076 0x14609c8686809b))) (q (q (w 0x14e1bd87510986 0x1154452855b03fd 0x236c02983c10966 0x175c0248175051a) (w 0xdc34782a90066 0x5fc026803b0d26 0x1052029c00f0432 0x143c028408982ea)) (q (w 0x14c23d80890ea2 0x175c026868f0d26 0xcc10c803b006e 0xde0bf800f0552) (w 0x1cd409c891d0e59 0x60401b803b0e72 0x1d94177809c809b 0xaa401980250e3a)))) (q (q (q (w 0xdc39b803b0e72 0x1460c0800f0432 0x1ce402883110ec9 0x1460c080370076) (w 0x24400983e10659 0x110c0a88671025a 0xa1c4b987af086e 0xba43b481b10106)) (q (w 0x13402884550d72 0x5d4024817f03c2 0x60401b803b0e72 0x86401b873702d2) (w 0xd82007c181001e 0x2ec41b640379772 0xee0e284ab08a2 0xdec1af839f068a))) (q (q (w 0x19ac03783370702 0x115c27a84e90066 0xc8431780290cb6 0x293a024c31d091e) (w 0x12602486710642 0xb9a026c5d10181 0x174c099405188ee 0x2260c4811080a7)) (q (w 0x1ef204ec0571339 0x15c49840a98a02 0x30628187b6816b 0x7d2067c5010cc5) (w 0x92411841118a06 0x4ce2d186168263 0xcba00ec1850039 0x38c50a4137830a)))))) (q (q (q (q (q (w 0x4f625c8b868277 0xca09fc4f90065 0xa14019414b8506 0x5760d78032829f) (w 0xca0b5c4f50065 0x13bc019417189d6 0x6b61668032832f 0xca0d7c2890065)) (q (w 0x9f401941b984fe 0x786104803283bf 0xca039c0730065 0x6cc019407180e2) (w 0x79e15480328367 0xca0eac1d50065 0x77401941d783ae 0x76e0ed803283bb))) (q (q (w 0xca0fac2070065 0x83c01941d983b2 0x1d60f580748067 0x1420f5c1eb0591) (w 0x10cc33340518fb2 0x1224028865883f3 0xdc418f81f9164a 0x7e61dd81fe80a3)) (q (w 0x195a100c98f0cd5 0x85c38c42079472 0x199c0f58ba48413 0x1442c4829f051e) (w 0x14607287f70cae 0x5ac02480e51715 0x137a024c65b00a2 0x196c2a28641063e)))) (q (q (q (w 0x89432b40518cb2 0x65c02840498092 0x80c32b40518cb6 0x12432f80e50b12) (w 0x126024808a841b 0x126024820d0e31 0x2c0432b408b8412 0x48419d831f1032)) (q (w 0x48608f811d01e2 0xc62104c92f0c41 0x25644ab820911be 0x195c014862f0b46) (w 0x83602481e70272 0x79c10689950cb1 0x484037804900d6 0x18b419f8638841b))) (q (q (w 0x25043c1861d135a 0x14bc4f589290972 0x1442ba84370cd6 0x18bc2db85d304c6) (w 0x62405d82410cae 0x640d783e300ba 0x484037813900d6 0x822107c65b0092)) (q (w 0x168c3e1895912ae 0x834333820f0cb2 0x195c03580290c5e 0x124090806f0272) (w 0x247c22382d88243 0xf1a106c0f70226 0xac415a8295049a 0x157c1d5820d039a))))) (q (q (q (q (w 0x168c17b886d11d6 0x19642e98200839b 0x1240078667039a 0x18bc0148401091e) (w 0x80609084770cb6 0x14bc5648b970e35 0x24ec25c87bf1382 0x4e432b85c50652)) (q (w 0x174c13184370402 0x6423b81cd0cb2 0x18bc007817f0cce 0x1004024865b0052) (w 0x81a00cc121091e 0x6433880490272 0x1262f287f48053 0x22a090c13d1282))) (q (q (w 0x736014865f004a 0x6bc100c18b11c1 0x2464014420780fe 0x2ea014c02f03ea) (w 0x206040814b00e6 0x5e406e8b6d0195 0x28dc18584828197 0x56c0d887da83eb)) (q (w 0x5560768155150a 0x53e0a781b90451 0x82a0adc41d05f5 0x14cc0b341b9883a) (w 0xb6016807482cf 0xa4c58a80450851 0x68455981a50236 0x2d20d2c86100de)))) (q (q (q (w 0x2b0c045420b85de 0x5bc0b981290256 0x76c0cb80328117 0x25ec46e8acc8067) (w 0x193c397412b84de 0x2e520b7c1bd038e 0x16f43c188a50de2 0x8362d184b90f4a)) (q (w 0x24e2107c1c70f89 0x46c1fc82d90b02 0x6d4266421380de 0x3c454641b582d6) (w 0x4c00681cc8433 0x2e6c383400d802e 0xc2c4d840138dfa 0x1e2200bc10d0912))) (q (q (w 0x43c16242318846 0x1772087c1e703b2 0x12c38f42358b22 0x8ee01284411472) (w 0x8f6012844107f9 0x8d6009823511fd 0x8d4124c82902d1 0x9465a4836c8497)) (q (w 0x5a212fc1e71329 0x92c11a800f047a 0x52c54242358026 0x71419481ba847b) (w 0x74433a89eb0742 0x6045a58847108a 0x8d430784411736 0x12242ee83388377))))))) (q (q (q (q (q (q (w 0x6ec012871d0b22 0x1bfa0ddc5910846 0x12e220804b1472 0x7160d586030cc1) (w 0x6d628683210369 0x12c11d810d0f11 0x1644211891b0ee2 0x15b40da86fe8097)) (q (w 0x246c235862d0956 0x12641d08675004a 0x16dc12f8441093a 0x8140f441b58302) (w 0x249401285591696 0x12641d089eb0cea 0x6d40c08441093a 0x18b438f41b58b6e))) (q (q (w 0x11041d081e90272 0x1c8c0c0884503a2 0x16dc012804b036a 0xecc46e404b8376) (w 0x1cb40b58342836b 0x2c2c191416b844a 0xb3c1b682790c12 0x1f244f28ac90a36)) (q (w 0xca449d862d0972 0x1cbc0b581390e5a 0x6ec2ac804b0e62 0x19944e883bc8097) (w 0x6ac30086090c36 0xa8c22382330b06 0x20943d48823053e 0x894582802701ca)))) (q (q (q (w 0x9b429d856682d7 0x180430d85e9078a 0x1ea415182330356 0x1e7c03e80e5153a) (w 0x9c0b58b050e92 0x25411c416b9236 0x2565d780b9010a 0x2541ef83d90471)) (q (w 0x6ee23a89b0812b 0x2e404180930451 0x27c20884a9175e 0xc4c038809506f2) (w 0x7403981588127 0xba423a810b0032 0x6ec11e8092813f 0xd4c0c5810b102e))) (q (q (w 0x11d418982e3021e 0x4dc25088c483d3 0x57c0a5804f10b6 0x27c0dd8a85061a) (w 0xc4c1a9818b003a 0x7612f81e908ea 0x61c0f4c10b0375 0xb94510420585c6)) (q (w 0x2560388093012a 0x17f41b1832b0009 0x15841588125022e 0x169c458829505be) (w 0xda002c8f7160a 0xde12d8619067e 0x1412883c50d12 0x23dc0ba8267012a))))) (q (q (q (q (w 0xbbc5778317062a 0x270c02c8437040a 0x2c1406f80d105c6 0x21ac03e801d1236) (w 0x103c1e2856680b3 0x1f4582891b0ffe 0xab459e8568812b 0x2543fc85170afa)) (q (w 0xbc417781190622 0x1344159411785ea 0x145c2bf82ad0aca 0xbc417780950ff2) (w 0xf1401b420585ea 0x8141398251006f 0x6ec078811701ae 0x246c58284750d12))) (q (q (w 0xbc4177886b00fa 0x15f40b3842c822f 0x145c08980f701e6 0xc6c04a82050ff2) (w 0xbd41788b051236 0x45c04f81ba812b 0x61c02c831305de 0x15745cb4059803a)) (q (w 0x103a002c8b1000a 0x246c06f8005006e 0x23dc18b8aef00fa 0x1cea002c31504da) (w 0x16400280378272 0x1a3a00ec01d0f3e 0x3c41718331013e 0x61c18981bb03d2)))) (q (q (q (w 0x1134050808080b3 0x20c04982d30032 0x6c40bf82670d1e 0x2a141828317062a) (w 0x61c174805905de 0x7623a8313003a 0x237442380410231 0x6ec139831101e2)) (q (w 0x1a6c00282ef012a 0x21ac33b818904be 0x246c00e86a30d4e 0x2e32002c47501be) (w 0x211c30e86190082 0x52415a401d8392 0x1402540598226 0x4e438f400582d6))) (q (q (w 0x514012872713c2 0xef2002c16b000a 0xa8c4118093838a 0x25601380e5044a) (w 0x25604a81650f51 0x27e002855901ca 0x174c20982610019 0x45e443869a81ef)) (q (w 0xcb40a4c0990019 0x5fc33f83e30752 0xe1407b82ef062e 0x37c34d821f030e) (w 0x59635984750ba6 0x120b3c47514c5 0x27c12f804b02ca 0x169c14a82de82cb)))))) (q (q (q (q (q (w 0x188c2fc8615024a 0xdbc157412584f6 0x24dc122873b0226 0xc540bf812504b6) (w 0x4e417788f7062e 0x246c582855902ce 0x59406f821f0456 0x1402585d3013e)) (q (w 0x4964b8800c813f 0x11d42e98385015e 0x2c008801882cb 0x66025809f002a) (w 0x12d422683d710a1 0x174c0c3838501fe 0x37c1dc409f88fa 0x164400c8421013e))) (q (q (w 0xf9a002c0050096 0x248c35f82f104e6 0x1e640e4828f15f6 0x2a43d440198302) (w 0x37c34f404b8f3a 0x270406b8048813f 0x45a024c941027a 0x23341dc40ff90fe)) (q (w 0x440e641178b22 0x442005c0150016 0x1dc4009401185e2 0x4460b88342802b) (w 0xa4c3b7413d800a 0x4ec15584010202 0x60408f8119007e 0x5409e8a0701ca)))) (q (q (q (w 0x1e7c37f40158492 0x1c1a01fc1110ee2 0x1401f813b8ee2 0x4f63cf871e807f) (w 0xfc002810d03e9 0xd0200ac01508ea 0x76c0b884e512ee 0x54393813d000a)) (q (w 0x138200ac025007e 0x76c3b3403f83b6 0x2e7a0b5c0050c9e 0x5ac12a41c583b6) (w 0x320b5c0150b22 0x11d44c741c987ba 0x151401f41e98ba6 0x1dc437d403f832e))) (q (q (w 0x5ac0f48025007e 0x150a00ac005002a 0x52c05d403f8f6a 0x20b5c1850106) (w 0x24ec3df83290322 0x24942008b9b0e82 0x1426781390882 0x5409c4191802a)) (q (w 0x7d43cf872c83eb 0x2c720c8c1910e6a 0x14342b982670416 0x11541d0846b0ada) (w 0x74424c86750782 0x65c2a285b70302 0x10040e8c441124a 0x105a0c8c0050322))))) (q (q (q (q (w 0x12240e080b502aa 0x542c88423013e 0x27e0c8800b000a 0x110401287e50e4d) (w 0x76c18582c08323 0x642105c1e7040b 0x5a604f8169013e 0x140b4802503a1)) (q (w 0x82c1d186fc8323 0x5a40cb81910e3a 0x27e00a8005013e 0x774038810b0a0d) (w 0x2a241c4416986a2 0x1f844ad86fe8323 0x1e7c35341d1903e 0x6dc0eec0df0d42))) (q (q (w 0x43c16080510606 0x7440f381db1232 0x1400a81f50b6e 0x5a434340518016) (w 0x746068836915c6 0x82e11b815d0321 0x82c114ca890595 0x8d63cf81d10417)) (q (w 0xb8c57181690d1d 0x8d4105823b81a2 0x4dc34341dd83ba 0x35c010420b90d6) (w 0x154494839d003a 0x8ac1058437051a 0x37c350807d043a 0x11d435081d10322)))) (q (q (q (w 0x763cf812301be 0x5fc1ce8b2f06d9 0x234347823900d6 0x8610e8153026e) (w 0xa343df839d0001 0x61948025086e 0x1a3a010c0210321 0x2064132806b012e)) (q (w 0x139c270833b03c2 0xb2c542854f03ae 0x8ec00080210362 0x18b43538187015e) (w 0x743a080df1276 0x7740918475099e 0x2c028813908ea 0x604f8015000a))) (q (q (w 0x439381f50279 0x54408b4001804a 0x15bc28683b502ea 0xb9417085d307ba) (w 0x53c06686bb0482 0xf741c987e70ade 0x7a409c89a1001a 0x15140cb88cb0ba6)) (q (w 0x54002800b0002 0x99c38b4001813e 0x992002c5650ac6 0x75c186809703be) (w 0x9439340158a9e 0x863b88700803b 0x69a028c7470319 0xa7440e80d901d2)))))))) (q (q (q (q (q (q (q (w 0x9dc199828f0d7e 0x2362d3880e80ab 0x25e2c881eb1329 0x16dc54e8ba710f1) (w 0x9dc5e1881d1236 0x15600080550002 0x402a80970275 0x25c02a801c812f)) (q (w 0x9dc4598a5c80ab 0x122400085910bba 0x1cb42978bac812f 0x16442ee81390b8a) (w 0x1224000809700aa 0x27e09c86fe812f 0x5c02a870113c2 0x1543cf809e802f))) (q (q (w 0x27c0868192813f 0x3fc02a8097002e 0x21e40de8b9e802f 0x400b8277013f) (w 0x1e7c5738036802f 0x5c13b805500de 0xd4410c40378002 0x33611b82e316be)) (q (w 0x9dc593819900de 0x20742a78adc81d3 0x15400580e90596 0x401b809708ea) (w 0x400b82ab080e 0x37c01540178b22 0x5e02a80170f3e 0x400b81750ff9)))) (q (q (q (w 0x1540c78000802f 0xea015c0170e6a 0x47440c8107008e 0xde03783291222) (w 0x3c09c87411276 0xac000848f0e9e 0x20fa01dc01700aa 0x84a023c95f0082)) (q (w 0xe9c14a8113120e 0x83c1d882af056a 0x9bc09580470622 0x25e0e3887904d2) (w 0x2aba074c74f0e92 0x8a40664047808e 0x42c54640cd88ea 0x48e17481cd06a2))) (q (q (w 0x1fc050802f0175 0x66459382670246 0x11c0bf868f019a 0x2bc2c8840700de) (w 0x2c06f86a7030e 0xec383805501d2 0x5c3a780010056 0x1bec00787fc802f)) (q (w 0x5c02a8001004a 0x159449e803e8057 0xbe13b87510922 0xf141b083a71455) (w 0xbc461803b80de 0x2c1417882f5012e 0xac39185b7103a 0x7400b8001004a))))) (q (q (q (q (w 0x27c38e4017802e 0x449186fd004a 0xae1c580a8803b 0x16d2017c299150d) (w 0x19742208a4f169e 0x14bc478872e807f 0x11e2bd85cd016a 0x16c42d784470151)) (q (w 0x5c2ac83bc80ab 0x27e39882990cba 0xc1f7804107f5 0x1cc446e81a70652) (w 0x248c2448047013e 0x1c7400e800105de 0x11c04f89691246 0x1c7424482ef0002))) (q (q (w 0xe0128923003a 0x1cb4119816f03e5 0x122402389570b5e 0x400b80250e3a) (w 0xbbc00e89230006 0x760b380168007 0x5a04fc00305de 0x1bec050c0030816)) (q (w 0xba04fc025013e 0x160c00f87bb0d7e 0x135447981f30086 0x51457381c7076e) (w 0x11f44fc852f0a8a 0x174c177801d0e46 0x9404f8001002e 0xe2408b401d8006)))) (q (q (q (w 0x71c0f9819b0466 0x11f44f78787028a 0x8ac0b380a10696 0xbbc00185d3003a) (w 0xc5400b80010016 0x17dc53f80a88007 0xfa40158a4e803b 0xcfc1af401f811a)) (q (w 0x29dc1c680cf03e2 0x9bc45889290516 0x15ec382402b960a 0xac30c805500a2) (w 0xae013826f04d2 0x1cba017c4470095 0x12f42ac801f0056 0x246c00b826f04d2))) (q (q (w 0xfa00fc0010006 0xfe22089290bd2 0x4e2021c10d0461 0x1644021401f803e) (w 0x7c00081050dfa 0xfc25e8104803f 0x1c74134826f007f 0x4012891b003e)) (q (w 0x7e00180170ab2 0x25944928269007d 0x5c2ac80030882 0xa5400e403f8002) (w 0x11a00ec57f0b0a 0xbbc17880550912 0x241c00e404384de 0xec415783a7052a)))))) (q (q (q (q (q (w 0x71c3988043041e 0x18e200ec26f04b6 0x7449d89890c5a 0x1cbc38e81c70256) (w 0x1564012803f0e62 0x400f8003002e 0x7e0728974803b 0xd7c0f8806300b5)) (q (w 0x2172023c0d910b2 0xcec0138047005e 0x12f427485b30272 0x156413782690e62) (w 0x24ec3988036804f 0x9c39687f7001e 0x5c2ac80010006 0x1b0a013c03f003a))) (q (q (w 0x9a43d6801f0086 0x1c7400b85590006 0x9c37e8001004a 0x41c31c401f807e) (w 0xca40f681f10256 0x7bc08a82b2805f 0x1e342c180a5020e 0x1564194802f0992)) (q (w 0x24ec3988025099e 0x1cb437e8003087a 0x74013801f0272 0x272c01f8001002e) (w 0xfc00f81390e5a 0x1f245188978803b 0x594351401f897a 0xea42278124804f)))) (q (q (q (w 0x174c33f80ff097e 0x11d449a402f88ea 0xc2e98275005e 0xbe000801d002e) (w 0x9c0e38505012d 0x4017801701be 0x7400b81e9003a 0x1c7c0158138804f)) (q (w 0x99c2ac8591003e 0xf8c2e980250e46 0x413a859100ee 0x9c0a280170006) (w 0x174083401f803a 0x80449d83290f36 0x1c7c08b856d1162 0x15d4274850d0482))) (q (q (w 0x99c00f85451292 0x1c8c13782690ba6 0x9c03b83e3004a 0xc00082750b22) (w 0xc3a000c017003a 0x196a001c2f505e2 0x213200ec07100e6 0x36c193401f91d2)) (q (w 0xe0018724804f 0x9a015c04f1649 0x52405c4027908e 0x32017c185145a) (w 0x6bc516802f07b6 0xfe41185ba806f 0x26419684871655 0x2c0c2810d07b6))))) (q (q (q (q (w 0x20c542808a8087 0xda023c00b00fe 0x6b44ca404b830a 0x341ee88aa80a3) (w 0x10740dc85d5006a 0x18e01a81c880b7 0x11d425683e50139 0x3bc14d408b8ba2)) (q (w 0xe6c1ca8335050e 0x147c1f080851346 0x2360218185001a 0x147c4d185570add) (w 0x25e0c283e1010a 0xb0a04ec7f70d5d 0x1ccc1f080851576 0x43402b808d001a))) (q (q (w 0x1da2046c043030a 0x2c0c284810056 0xc74291883a8057 0xdc04683e100e6) (w 0x614021802b001a 0x6b409f8057035e 0xcac0494037821a 0xdc4cd8684811b)) (q (w 0x1bf201bc5b70e6a 0xe0c01b80938d7e 0x24a01bc09d086e 0xdc39c838300a2) (w 0x1e7c3574037813a 0x3201bc441006e 0x19fa028c3d907be 0x283401a80511336)))) (q (q (q (w 0x11dc257805b0276 0x840c38b75083a 0x179a010c05716ea 0xd620e85f116ea) (w 0xd202dc41d0115 0x8621b80370042 0x94a01ac4490d3d 0x18a01bc4490b12)) (q (w 0x11d402d84ad0fe6 0x1a6a02dc41d0ba2 0x17542d081ad02b6 0x1124355841d027e) (w 0x1a82031c43700b6 0x6b4086858907a6 0x18c3538a0d0d36 0xdc22486a30d56))) (q (q (w 0x110421b803500b6 0x23e2010c02100ae 0xe400e40359062 0x1da40a5816b009e) (w 0x266c34840378016 0x50402184dc8073 0x13e0c38477021a 0x804274833d00e9)) (q (w 0x20c02785210122 0xf8c3b4832d050e 0x1d0c3b886910e12 0x11dc0c387f71336) (w 0x840f584410e6e 0x2bc47c404f8016 0x12cc4cd805b8d22 0x13c2eb8477030e))))))) (q (q (q (q (q (q (w 0x16dc2208737086e 0x1c40e6404f8042 0x1ccc0b5808100c7 0xf8c00580430ed2) (w 0x1c22045c18708ee 0xe404580938ee2 0x8402784410e6e 0xc841948b0c8117)) (q (w 0x4a40a8823f1116 0x2040418029039a 0x11dc3b481db02d6 0x22c0b4819707c6) (w 0x110439b81870072 0x2c0278021086e 0x16a014c0210126 0x11dc0c384b310d6))) (q (q (w 0x1d6c2208737086e 0x16dc01080290bae 0x174c1c2800c8053 0x24a01cc18700a6) (w 0xa43af81eb132a 0xdc049404f8042 0x61c435869111f2 0x11d405780390eb6)) (q (w 0x14c0e2809280a7 0xa43af8437009e 0xa622080210e6e 0x8401484490d51) (w 0xa60ef8b3a8043 0x13e5dc88e90239 0xb12029c33f08cd 0x8c592405b83b2)))) (q (q (q (w 0x20600582ca8047 0xc02045c00b11dd 0x2c1c440938016 0x27e0058604813b) (w 0x1da2050c00b0f25 0x2c49540a58016 0x33600581c08173 0x4da067c00b043d)) (q (w 0x2c0aa40d98016 0x36e23b80a48017 0x20fa010c0211049 0x3a635480b301ba) (w 0x1ce2011c02302e5 0x43401140ef9052 0x70c09881f68047 0x4563fb873a81ff))) (q (q (w 0x1bfa08bc7f70e59 0xa1c05041238fee 0x2912015c4810056 0x1aa43488b7d06ae) (w 0x21dc210886b0e6e 0x1ca42eb84371052 0x27c2092c75b0042 0x4943d74129948a)) (q (w 0x5c427041258ebe 0xd4348412b83b6 0x1d6c210886b095e 0x61c092847d086e) (w 0x8441284490d52 0x28fa01ac8290e6e 0x12a092c05d0096 0x2da441f413184b2))))) (q (q (q (q (w 0x126c32483c906da 0x604192845d14d6 0x18f42258134826f 0x3da09ac46108c6) (w 0x174c05c830b010e 0x2ec03d81350ebe 0x6241f181af1772 0x47c34880f500ba)) (q (w 0xd43a98a170232 0x1dd438484550ed6 0x2cc39486a901ba 0x290c384407b8042) (w 0x47a043c0210e52 0xe1407b40b981ca 0x27a05dc5d30616 0x27e0b588830f2e))) (q (q (w 0x17451f820707c6 0x115401a80870172 0x3de3b5807b030e 0x26459a8421095d) (w 0x2840b5885b04b2 0x39408d80f1026b 0x843948a250e12 0xf8c03d818708aa)) (q (w 0x5fc34881af0ed6 0x282209dc03501ee 0x5161f185d30842 0x1743848207013d) (w 0x5143af813b144a 0x3dc0bf869107c6 0xd40108729030e 0x1ee03d84550ed6)))) (q (q (q (w 0x2d6204fc4210969 0x1ea07bc6a90166 0x111434040e981d2 0x2adc0a68031025a) (w 0x80412b802d00ea 0xa1c42d80830132 0x3c405081410063 0x88438480e50236)) (q (w 0x2e40bf869107c6 0x1dac01a80e9030e 0x1ec0f5806f08aa 0x1dd4448870880eb) (w 0x1ca435480b301ba 0x1ee3af85d30042 0x2ec0a28981010d 0x1d43af80e9010f))) (q (q (w 0x11543b580350042 0x1e5c12c820680eb 0x61c09a40998206 0xa8c119808c81d3) (w 0x2363d487a3044a 0x232060c0c11149 0x2dc0b0814d01a2 0x11ec5228257010a)) (q (w 0xf8c0d7809901d2 0x1c2405c817f0d22 0xd42ac85a310da 0x3dc0c380750042) (w 0x11f404340858ed6 0x84042875f010f 0x21607b876b006a 0x47c07080d503f9)))))) (q (q (q (q (q (w 0x61c01840b794d6 0x61c0a0883b07c6 0xc40788ada8063 0x3dc05b817f0d22) (w 0x1ca43a9886d0e12 0x1d43b58021006a 0x21a018c08503d6 0x1d7c3b580350042)) (q (w 0xb6a018c0f70062 0x34c18b85eb0812 0x1d4c35480b301ba 0x1ca4018806700c2) (w 0x11c405040858042 0x214025816b0132 0x17403a886d0e12 0xc451f83e300de))) (q (q (w 0x1ec03ac0350ed6 0x27a03dc76b006a 0x1ec0c58a2d075a 0x6bc03a875f0ba6) (w 0x17451f806f07c6 0xd4010876b0062 0xd63df87428063 0x1b413a8ae70e95)) (q (w 0x98c01c86911196 0x4cc02a403988fa 0x1d623e80ba80db 0x37401086bf0df5) (w 0x162409e407b90ee 0x2d72042c0310042 0x212043c4b9044e 0x21c3a0409990ee)))) (q (q (q (w 0x15c3a482ab0b12 0x8403d80990e4e 0x1e7c0f1407b8062 0x1ee03d86a70062) (w 0x1cba043c0511435 0x20a435740999052 0x1cea04fc0310f3e 0x40c0e640a18b12)) (q (w 0x2de3c781090f1e 0x28204fc09f0421 0xa7a050c0570f3e 0x2ee29880b995ca) (w 0x1340c380870cfd 0x2f4385886b0ba2 0x209421b80e50176 0x14c407280b8809b))) (q (q (w 0x21c5c48156810f 0xc4050804d0142 0x136042809f00f6 0xc402685890aed) (w 0x15642d1808c809b 0x1624112871e80f7 0x32042c0310042 0x2242388087812e)) (q (w 0x6b43f84089897e 0x18e0398062812f 0x13204fc5490019 0x19fa03dc0e500f6) (w 0x286072826315a6 0x394050843710b9 0x1dc43858767009a 0x2a3c04f40a180f6))))) (q (q (q (q (w 0x11f41f183a90116 0x5e40bf869b0cfe 0x1dc438580a102ea 0x13409f876700f6) (w 0x8404b408b8062 0xc4045804d027e 0x39410187448043 0x21403d80211712)) (q (w 0x86018808b0b12 0x1564045c0e50119 0x175403d80ee811b 0x13401880210b9e) (w 0x15c2c481148043 0x48a03dc0210062 0xc403d88570b12 0x4da04bc021010a))) (q (q (w 0x15c204fc45d129a 0xa1c29080831766 0x27c04c40a1843a 0x84042803100ae) (w 0x1754044409f891e 0x4543518aad0d12 0x13401880570132 0x287458188950b6e)) (q (w 0x84072885d086e 0xfac5c287608113 0x1a2c2ea81be8133 0x3d404c8731129a) (w 0x22452c8b6f1146 0x39450e885d086e 0x84042804d0062 0x19bc0434089813e)))) (q (q (q (w 0xf8c05088d70126 0x13cc2ea81870d26 0x21cc39c86ab1336 0x25c026803100ae) (w 0x296407888290112 0x94a02bc021010a 0xc42c4811700ea 0x20a404b8021009a)) (q (w 0x86073807b00ae 0x7e30c8127003d 0xbdc1788757108e 0x1eb418b822d048e) (w 0xc60c087990636 0xbdc5098bcb053d 0xc614780310e72 0x183c00c8b810eb9))) (q (q (w 0x1cd450687388033 0xf3a00cc0310032 0x2e6c3ae40318c1e 0x65405240318062) (w 0x5c4095809b08aa 0x15743968185114a 0x7fc48e82670d0a 0x1a7c39c831b10d6)) (q (w 0x1bf439a81db1632 0x1eca026c0310032 0x187c4bf812b1496 0x1fe417983110e5a) (w 0x2f1c0ff891d0266 0x1cbc02687af0b46 0x1ce439880190dfa 0x213a00cc0310e6a))))))))) (q (q (q (q (q (q (q (w 0x1cc412e804d81ca 0x25fc23340578e6a 0x12ec26083110ca2 0x15c56b825d138e) (w 0x1cd439c87310032 0xf3c3ae40198062 0x183c0c0831b04ee 0x142421740318032)) (q (w 0xec21d405784d6 0x15c0a180e50f3a 0x1cc401dc06f0b46 0x2d6c40040578e6a) (w 0xc402b873880f7 0x6601080170032 0x1e640e580c9003d 0x7e2d187f9108e))) (q (q (w 0xfbc0d582ff0b0d 0x19c08082930542 0x1e7c08c811f00c2 0x7c2d187f901ca) (w 0x1e7c0888744803f 0x7e00f80318e9a 0xc44179897f081d 0x1fe45e381a30266)) (q (w 0x7e018801f0b46 0x18ea018c21b1039 0x17d438d88230526 0x1141e282d90202) (w 0x2c9c43c819f1522 0x1e7c03e803104d6 0x1dc4072879d0872 0x7c037803b15b6)))) (q (q (q (w 0x16a4029401f9236 0x14c417b8a05018e 0x134c20f84d48063 0xec2c1829e8077) (w 0xfc30e86510062 0xc607285310146 0xc201dc1d50581 0xc62d187f903f6)) (q (w 0x1c2c01b80af00a1 0x5fc35f86ab0d26 0x133c072847702f2 0xc4395804d02ea) (w 0x6600f8019091e 0x6407284390521 0x8200cc91b003e 0x8200bc019002e))) (q (q (w 0x1d0200bc017004a 0x5c3a482250222 0x2a742d1806c8033 0x43ae84390fee) (w 0x5c00c80e50042 0x1d742d1808a8033 0x7e01080170002 0x3c40fd878f0eb9)) (q (w 0x69442e838d0152 0x10e43ce87a90236 0x1d3c001870700de 0x6400f81eb01ca) (w 0x5e0108591002e 0x3ba00cc0010e99 0x1c2a00fc0210002 0xd6c1af40318002))))) (q (q (q (q (w 0x19407e4037823a 0x684150886100de 0x24bc51781f6807f 0x23400b40458b46) (w 0x12f4091404d8b46 0x1ebc1c682f30152 0x246c00185af178e 0x7e42d180170ab2)) (q (w 0xe026806f008a 0x2a45688311007d 0x2f1c3d7838d05e6 0x11400182ab0b5e) (w 0x1564026806f03f2 0x1ce2001c5a3002e 0x1c343d1403f8002 0x7c48580e50686))) (q (q (w 0x7e0108019032e 0x443984e90685 0x7e010801f0032 0x5a022c0010e55) (w 0x58a001c003003e 0x1d5a00fc28f1366 0x1d434e404d8002 0x252029c72b0e3a)) (q (w 0x15e07280170ab2 0x19e414f85831271 0x1bc08d891b01fe 0xe6400f40618872) (w 0xb4524401f851e 0x340118baf02be 0xa1c041885b005e 0x36c021802b08ee)))) (q (q (q (w 0x1aac349873907c6 0x7c01880530002 0x32c571879d0302 0x3c421c8061009a) (w 0x5c41f811b02ea 0x1bc0108003099e 0x8401280e500ae 0x5e000875c8007)) (q (w 0x1aaa00fc09312d5 0x2d6c1ae40218002 0x6f400f402393be 0xc10b401f83e6) (w 0xb600181388057 0x6da017c0030361 0xc11b40438006 0x15e001808080a7))) (q (q (w 0x272030c00305d1 0xc4df40658006 0x1f600180ea80db 0x110a040c00301d9) (w 0xc06c40858006 0x22600181b2810f 0x79a007c003001d 0xc0ae408b8006)) (q (w 0x25600180a6811b 0x2a04bc003021d 0x2c1422c40038006 0x1944055400b83fe) (w 0x157c2d6861d0152 0x20604081cc8133 0x16140898a7f123d 0x239a04dc7b1056a)))))) (q (q (q (q (q (w 0x2e4409482570a8e 0x1d2c348845507c6 0x215c034886d0676 0x10840e987ef01f6) (w 0x24a404c40698e52 0x1e140604099888e 0x81a04ec447087a 0x2c3b2407380e6)) (q (w 0x284a005c5a30abe 0xa540bb85ff0186 0x176204fc79b06da 0xfc39b40a181e6) (w 0x11602287288147 0x192052c02900ad 0x144023816b0052 0x88a014c187003a))) (q (q (w 0x5ac496806502b2 0x11d400e80510052 0x76057818700c2 0x156400e870f0d21) (w 0xbbc40281ba8053 0x28fc348817f0052 0xa62ac8187003a 0x1c40b6812d0095)) (q (w 0x11e0c2810b0122 0xc6417c83bf05b5 0x255c4aa81830412 0x12e2d1867512b2) (w 0x41404582970585 0xaf2028c00f021a 0xbdc038c62d1276 0x29e21f864a8123)))) (q (q (q (w 0x6045c0804b0dfd 0x12e016891b020a 0x24639680910df9 0x12e016891b0096) (w 0x2442ac8b810025 0x4e016891b0096 0x4944ae81310d21 0x73402180928097)) (q (w 0x22c08680610586 0x1440094091812e 0xd6404a4051805a 0x6f40ed872f11c6) (w 0x46408f80f1058a 0x22c048869f1092 0x25e016872d001e 0x8ac137819d003d))) (q (q (w 0x103c4ef807a803f 0x253c00f893b00f7 0xb4007897d0e5a 0x1cb457b8b24803f) (w 0x246c00f8455005a 0x4e0098051012e 0x4c38f8a390e39 0x1f40404013805a)) (q (w 0x14604886fe803f 0x13e02780e315c5 0x1f604581d9133d 0x1cda040c3650025) (w 0x9400940978056 0x2a009c081012e 0x28140fd83ab0132 0x1cf424782f710da))))) (q (q (q (q (w 0x2e01680130b46 0x2434126809b0631 0xeac17b8013091e 0x2062d18a0510da) (w 0x20404e89290c51 0x157c39e800b091e 0x281443683ab05ee 0x2e01685a30026)) (q (w 0x1c7a04bc02b0e85 0x2c06f86a100a2 0x25f402a4051805a 0x3c4ac80511706) (w 0xb400586ff0b46 0x2e0168097004a 0x732028c2ef00e1 0x482023c073008e))) (q (q (w 0x12e4071892700b2 0x109c48f83ed018a 0x2864040893b013e 0x1d941d58013091e) (w 0x168c2af88eb0a06 0x15617b800b11ee 0x20fc19480d7006d 0xde007894300de)) (q (w 0x1c43168023166d 0x246c009848f103e 0xb449d85a312ae 0xbe4011879a80b3) (w 0x43402882c28047 0x4c24780590116 0x14602a891b0016 0x3c4ac897d00f5)))) (q (q (q (w 0x255c028893b00b2 0x168c02a891b0016 0x174133803280a3 0x3c4007811d0632) (w 0x76c16082ef058a 0x18b410640338116 0x1c8c0198721011e 0x168c4ab800f12b2)) (q (w 0x15437d800b0c1a 0x24ec011403380a2 0x2564038862d0652 0x1544ab8707001e) (w 0x1d3c009848f0b46 0x11a011c00b0066 0x47a019c06108ee 0x9401140479376))) (q (q (w 0x8c07d890080a3 0x65c1ba405585ee 0xbdc07d80550e96 0x22c384802300ab) (w 0x14402a405980a2 0x2243cb40558046 0x1f400f80530586 0x1c401d805680e3)) (q (w 0x1e5c02d801e80e3 0x234017804300a6 0x15438480710126 0xbe028805903a6) (w 0xbc20080690025 0x15601180510e12 0x3e407a89430bd5 0x46402f804080b3))))))) (q (q (q (q (q (q (w 0x255c16d8059023a 0x10600580230b46 0x10841f18a65095d 0x280c3b2869108aa) (w 0x3c0e981870082 0xbc028875300aa 0x8c200800b0026 0x73c011400b8056)) (q (w 0x252005c02b0016 0x1fec00540138652 0x15643f081fe8047 0x8e011802d0016) (w 0xb406f80910d41 0x1ff4011800b123a 0x8e011800f0016 0x8c38f891d0015))) (q (q (w 0x1d0a011c025005a 0xb400580230f3e 0x43a2400b8056 0x8e005802d0e86) (w 0x60405388fb0f99 0x110402480b0805f 0x2c011804d0302 0x9c0da8a188083)) (q (w 0x2d2a013c17910ea 0x2b241b68033163e 0x2784194862d002e 0x9c0108001008a) (w 0x134020803f135a 0x2c01184b90062 0x794030804a802f 0x133c3ad84230652)))) (q (q (q (w 0x8c00b87290ebe 0x9e5cd800b091e 0xbd40bd83b30c41 0x5f451988750352) (w 0x12e40c080270d52 0x8c00b87090ea6 0xa40b2875a804f 0x5c3af84cf0e52)) (q (w 0x9e00580270146 0x46403682fd0c01 0x2cc02389bb00ce 0x5c3848329004e) (w 0x9400bc0230972 0x8c05e87088047 0xc2401d4017802e 0x24401040238116))) (q (q (w 0x4012872b01be 0x14a013c00b002e 0x11200fc01f00ae 0x5c3af808b132a) (w 0x2da014c00b004e 0x5c013875f0116 0x7c44d40338016 0xa401980070112)) (q (w 0x22c013875f0046 0x2062003c00b002e 0x1ac571810711ca 0x73401e81690d26) (w 0x1c34009802100c2 0x1d1439580070e9a 0xba00bc02d0016 0x21200fc1811352))))) (q (q (q (q (w 0x1ac349807f014a 0xe74083821500ba 0xb400581870e8a 0x143c00880048047) (w 0xac44ab807f00c6 0x160c2bd86931266 0x180c474806d0662 0x61c011863d015a)) (q (w 0x18b4010801f007e 0x2400d870d0026 0x1d5c003893b002e 0x1c2c016800b0e8a) (w 0x21a002c0250016 0x40024009802a 0xc6c17a8620800b 0x105a008ca330352))) (q (q (w 0x122406680b50006 0x1c3a581e90846 0x2c002875f0e52 0xc6c11780108007) (w 0x1aa44dd817b028e 0x7a405181810006 0x1d2c38487530ab2 0x14394875f000e)) (q (w 0x2e6c3ad40038016 0x1a42008c0050006 0x4405186c1003a 0x1d6c394875f0e86) (w 0x2c01680050006 0xc22986a88007 0xe01680050e86 0xc1f584410069)))) (q (q (q (w 0x1d2a008c02d000a 0x1cdc3af80071216 0x4e00580050022 0x10dc34880d10011) (w 0x1d7c3df86c10eea 0x220435483eb0e96 0xc3a180070e12 0xb400280130eb6)) (q (w 0x20c12140098016 0x15c5c8808d0296 0x1a4400a842100ca 0x4c23e800902fe) (w 0x4439b874b0ebe 0x1c44086a90802 0x2c01680050006 0x1600580188007))) (q (q (w 0xb04177800f062d 0x1c002808b03b6 0x8143a540058006 0xc04580050ebe) (w 0xe015800b000e 0xb400581050145 0x41c20140058006 0x5fc02740078652)) (q (w 0x156431680070c7a 0x244403c848f0eae 0xca403781070142 0xb4001800b0e8a) (w 0x1c3cf875c800f 0x1d7c3a280050062 0xda003c02d0016 0x1d7c01280070556)))))) (q (q (q (w 0xb400580030e8a 0x24b41278a30800f 0xe1400680431342 0x11d420380af019e) (w 0x1c00080050ba6 0x11a004c02d0006 0x400480b300de 0x11a004c003000e)) (q (w 0x24007806f00ea 0xc00380050002 0x243cf875a8013 0xb400380010e86) (w 0xe44b882568013 0x174c000870908fa 0x360018005000e 0x10f4037812f14e9))) (q (q (w 0x343ad87bf088e 0x1d0c19487530e12 0x1141f580070002 0x2c01680030012) (w 0x24441e08418801b 0x10dc03b818b0842 0x1d43ad87bf1172 0x1d0c1948005001a)) (q (w 0x1141f580070002 0xb400580030012 0xc05f83b88007 0x43a183290012) (w 0x15802d000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h30 h32 h33 h36 h42 h44 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1021,Z2170,Z3488⟩,⟨Z285,Z1218,(R u79 Z2421 79),Z3905⟩,⟨(R Z538 u15 15),(R u79 Z1591 79),(R u37 (R u21 Z2710 21) 37),Z4058⟩,⟨(R u32 (R u12 Z796 12) 32),Z1905,(R u57 Z2926 57),(R u32 (R u12 Z796 12) 32)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1064 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3545⟩,⟨(R Z349 u69 69),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2472,Z3953⟩,⟨Z618,Z1712,Z2792,Z4126⟩,⟨Z898,(R u37 Z1960 37),(R Z3103 u123 123),Z898⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1112 85),(R u62 (R u42 Z2341 42) 62),Z3668⟩,⟨(R u1 Z415 1),(R (R Z1389 u89 89) u123 123),Z2548,Z4007⟩,⟨Z707,(R u36 Z1773 36),Z2829,Z4144⟩,⟨Z942,Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191),Z942⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1170 85),Z2394,Z3813⟩,⟨(R u12 Z473 12),(R u85 Z1475 85),(R (R Z2642 u113 113) u123 123),Z4033⟩,⟨(R u79 Z765 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2875,(R u79 Z765 79)⟩,⟨Z980,Z2053,Z3318,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1033,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3496⟩,⟨Z290,Z1227,(R u79 Z2427 79),Z3911⟩,⟨(R u79 Z555 79),Z1597,(R u101 (R u85 Z2736 85) 101),Z4062⟩,⟨(R u79 Z812 79),(R u37 Z1910 37),(R u122 (R u121 Z2974 121) 122),(R u79 Z812 79)⟩⟩,⟨⟨(R Z61 u130 130),(R u85 (R Z1075 u69 69) 85),(R u37 Z2284 37),Z3560⟩,⟨Z373,(R Z1335 u89 89),Z2478,Z3958⟩,⟨(R u79 Z645 79),(R u42 (R u36 Z1726 36) 42),(R Z2801 u126 126),Z4130⟩,⟨Z905,(R u37 Z1971 37),(R u57 Z3117 57),Z905⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1133 21),(R u62 (R u42 Z2348 42) 62),Z3694⟩,⟨(R u65 Z434 65),Z1422,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4016⟩,⟨Z717,Z1785,Z2840,Z4150⟩,⟨Z946,(R u36 Z2022 36),(R (R Z3260 u123 123) u125 125),Z946⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1187 32),(R Z2406 u15 15),Z3820⟩,⟨(R u42 Z479 42),Z1532,Z2674,Z4041⟩,⟨(R u79 Z770 79),(R u37 Z1879 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u79 Z770 79)⟩,⟨Z988,(R Z2060 u100 100),Z3323,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1041,Z2214,Z3505⟩,⟨(R u79 Z331 79),(R u57 Z1242 57),Z2437,Z3915⟩,⟨(R Z562 u76 76),(R u32 Z1614 32),Z2765,Z4088⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z3052,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1080 21),(R u101 Z2304 101),Z3644⟩,⟨Z395,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2484,Z3984⟩,⟨(R Z669 u69 69),(R u42 Z1730 42),Z2811,Z4135⟩,⟨Z922,(R u101 Z1985 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z922⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R (R Z2376 u106 106) u126 126),Z3755⟩,⟨Z459,(R (R Z1441 u76 76) u96 96),Z2613,Z4024⟩,⟨Z721,Z1811,Z2852,Z4155⟩,⟨Z959,(R u36 Z2029 36),Z3296,Z959⟩⟩,⟨⟨Z173,(R u32 Z1196 32),(R u79 Z2412 79),Z3854⟩,⟨Z512,(R u32 Z1554 32),Z2682,Z4045⟩,⟨(R u79 Z774 79),(R u101 Z1890 101),Z2907,(R u79 Z774 79)⟩,⟨Z1001,(R u57 Z2076 57),Z3372,Z1001⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1057 21),(R (R Z2220 u105 105) u123 123),Z3521⟩,⟨(R u79 Z335 79),Z1256,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3944⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u62 Z2770 62),Z4098⟩,⟨Z883,(R u101 Z1941 101),(R u122 Z3093 122),Z883⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1105 85),(R u42 Z2330 42),Z3661⟩,⟨Z404,Z1373,(R u57 Z2490 57),Z4000⟩,⟨Z703,(R (R Z1762 u100 100) u106 106),Z2815,Z4140⟩,⟨Z928,(R u101 Z1996 101),Z3231,Z928⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),Z2385,Z3773⟩,⟨(R u42 Z469 42),(R u21 Z1458 21),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4028⟩,⟨(R u79 Z761 79),(R u36 Z1822 36),Z2859,Z4161⟩,⟨Z970,Z2046,(R (R Z3313 u96 96) u126 126),Z970⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u32 Z1202 32),Z2416,Z3899⟩,⟨(R u12 Z521 12),(R u32 Z1562 32),Z2691,Z4052⟩,⟨(R u32 (R u12 Z789 12) 32),(R u101 Z1895 101),Z2911,(R u32 (R u12 Z789 12) 32)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3443,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1022,Z2188,Z3491⟩,⟨Z287,Z1220,(R u79 Z2424 79),Z3908⟩,⟨(R u79 Z550 79),Z1592,(R u37 (R u21 Z2716 21) 37),Z4059⟩,⟨(R u32 Z797 32),(R u37 Z1906 37),(R u57 Z2927 57),(R u32 Z797 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1066 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3546⟩,⟨Z353,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2473,Z3954⟩,⟨(R (R Z639 u5 5) u15 15),(R u42 (R u36 Z1723 36) 42),Z2795,Z4127⟩,⟨Z899,(R u37 Z1961 37),(R u62 (R u57 Z3106 57) 62),Z899⟩⟩,⟨⟨(R u1 Z92 1),Z1128,(R u62 Z2343 62),Z3670⟩,⟨(R u1 Z417 1),(R (R Z1390 u89 89) u123 123),Z2560,Z4008⟩,⟨Z714,(R u36 Z1774 36),Z2832,Z4145⟩,⟨Z943,(R u36 Z2016 36),Z3246,Z943⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1171 85),Z2399,Z3816⟩,⟨(R u42 (R u12 Z474 12) 42),(R u85 Z1481 85),(R Z2643 u113 113),Z4034⟩,⟨(R u79 Z766 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z766 79)⟩,⟨Z982,Z2057,Z3319,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1036,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3500⟩,⟨Z291,(R Z1229 u96 96),(R u79 Z2428 79),Z3912⟩,⟨(R u79 Z556 79),(R u79 Z1598 79),(R u101 (R u85 Z2742 85) 101),Z4064⟩,⟨Z818,(R u37 Z1911 37),(R u122 (R u121 Z2976 121) 122),Z818⟩⟩,⟨⟨(R u65 Z62 65),Z1076,(R u37 Z2287 37),Z3608⟩,⟨Z383,Z1341,Z2481,Z3960⟩,⟨(R u79 Z647 79),(R u42 (R u36 Z1727 36) 42),(R Z2803 u126 126),Z4132⟩,⟨Z906,(R u37 Z1972 37),(R u57 Z3118 57),Z906⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1140 21),(R u62 Z2349 62),Z3696⟩,⟨(R u65 Z437 65),Z1424,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4017⟩,⟨Z718,(R Z1791 u33 33),Z2841,Z4151⟩,⟨Z954,(R u36 Z2023 36),(R Z3261 u125 125),Z954⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1189,(R Z2408 u15 15),Z3823⟩,⟨Z491,Z1543,Z2677,Z4042⟩,⟨(R u79 Z771 79),(R u37 Z1885 37),Z2893,(R u79 Z771 79)⟩,⟨Z989,(R u57 (R u42 Z2067 42) 57),Z3325,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1044 21),(R (R Z2217 u105 105) u123 123),Z3506⟩,⟨Z332,(R u57 Z1245 57),Z2439,Z3917⟩,⟨(R u12 Z566 12),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2766,Z4090⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R u122 Z3090 122),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1083 21),(R u101 Z2317 101),Z3645⟩,⟨Z400,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2485,Z3986⟩,⟨Z671,(R u42 Z1732 42),Z2812,Z4136⟩,⟨Z923,(R u101 Z1986 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z923⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1157 85),(R (R Z2380 u106 106) u126 126),Z3756⟩,⟨(R u12 Z460 12),(R (R Z1443 u76 76) u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025⟩,⟨Z723,(R Z1813 u100 100),Z2855,Z4156⟩,⟨Z962,(R u36 Z2030 36),Z3298,Z962⟩⟩,⟨⟨Z179,(R u32 Z1197 32),Z2413,Z3866⟩,⟨(R u12 Z515 12),(R u32 Z1557 32),Z2684,Z4046⟩,⟨(R u79 Z775 79),(R u101 Z1891 101),Z2908,(R u79 Z775 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z3378,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u21 (R Z1059 u5 5) 21),(R (R Z2222 u105 105) u123 123),Z3522⟩,⟨(R u79 Z343 79),Z1288,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3945⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u62 Z2771 62),Z4102⟩,⟨Z894,Z1957,(R u122 Z3094 122),Z894⟩⟩,⟨⟨Z87,(R u85 Z1106 85),(R u62 Z2332 62),Z3663⟩,⟨Z405,Z1375,(R Z2511 u33 33),Z4001⟩,⟨Z704,Z1765,Z2816,Z4141⟩,⟨Z930,(R u101 Z1997 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z930⟩⟩,⟨⟨Z139,(R u85 Z1167 85),Z2387,Z3774⟩,⟨(R u12 Z470 12),(R u21 Z1461 21),Z2630,Z4029⟩,⟨(R u79 Z762 79),(R u36 Z1825 36),Z2862,Z4162⟩,⟨Z971,Z2047,(R (R Z3314 u96 96) u126 126),Z971⟩⟩,⟨⟨Z247,Z1205,(R u79 Z2417 79),Z3900⟩,⟨(R u12 Z522 12),Z1566,(R Z2697 u100 100),Z4055⟩,⟨Z792,(R u101 Z1896 101),(R u57 Z2923 57),Z792⟩,⟨Z1016,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3445,Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1026,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3493⟩,⟨Z288,Z1221,Z2425,Z3909⟩,⟨(R u79 Z551 79),(R u79 Z1595 79),(R u37 (R u21 Z2719 21) 37),Z4060⟩,⟨(R u79 Z805 79),(R u37 Z1907 37),(R u57 Z2928 57),(R u79 Z805 79)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1068 85),Z2276,Z3551⟩,⟨Z371,Z1325,Z2475,Z3955⟩,⟨(R (R Z640 u5 5) u15 15),(R u36 Z1724 36),Z2798,Z4128⟩,⟨Z903,(R u37 Z1969 37),(R u62 (R u57 Z3111 57) 62),Z903⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1130 21),(R u62 Z2345 62),Z3689⟩,⟨(R u1 Z421 1),(R (R Z1391 u89 89) u123 123),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4010⟩,⟨Z715,(R u36 Z1775 36),Z2837,Z4147⟩,⟨Z944,(R u36 Z2017 36),(R (R Z3258 u123 123) u125 125),Z944⟩⟩,⟨⟨(R u12 Z155 12),Z1180,Z2403,Z3817⟩,⟨(R u42 (R u12 Z475 12) 42),(R u85 Z1487 85),(R (R Z2644 u113 113) u123 123),Z4037⟩,⟨(R u79 Z767 79),(R u37 Z1873 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u79 Z767 79)⟩,⟨Z983,(R Z2058 u100 100),Z3321,Z983⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1037,Z2201,Z3501⟩,⟨Z293,(R Z1230 u96 96),Z2429,Z3913⟩,⟨(R u79 Z557 79),(R u79 Z1599 79),Z2753,Z4084⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),(R u122 (R u121 Z2981 121) 122),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1077 21),(R u37 Z2290 37),Z3610⟩,⟨Z386,Z1358,Z2482,Z3982⟩,⟨(R u79 Z648 79),(R u36 Z1728 36),(R Z2804 u126 126),Z4133⟩,⟨Z908,(R u37 Z1974 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z908⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),Z2359,Z3752⟩,⟨(R u65 Z443 65),Z1429,(R Z2590 u113 113),Z4018⟩,⟨Z719,Z1808,Z2849,Z4153⟩,⟨Z956,Z2026,(R (R Z3263 u123 123) u125 125),Z956⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1191 32),Z2409,Z3824⟩,⟨Z502,(R (R Z1548 u96 96) u126 126),Z2678,Z4043⟩,⟨(R u79 Z772 79),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2903,(R u79 Z772 79)⟩,⟨Z990,(R u57 (R u42 Z2070 42) 57),Z3327,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1046 21),(R Z2218 u105 105),Z3517⟩,⟨Z333,(R u57 Z1248 57),Z2444,Z3942⟩,⟨(R u12 Z567 12),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u62 Z2767 62),Z4093⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1937 101),(R u122 Z3091 122),(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1103 85),(R (R Z2325 u105 105) u125 125),Z3649⟩,⟨Z401,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2486,Z3992⟩,⟨(R (R Z697 u30 30) u142 142),Z1757,Z2813,Z4137⟩,⟨Z924,(R u101 Z1987 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z924⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1158 85),Z2382,Z3757⟩,⟨(R u12 Z462 12),(R (R Z1445 u76 76) u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4026⟩,⟨(R u79 Z756 79),(R Z1814 u100 100),Z2856,Z4157⟩,⟨Z967,Z2035,Z3307,Z967⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1199 32),Z2414,Z3868⟩,⟨(R u12 Z516 12),(R u32 Z1558 32),Z2686,Z4047⟩,⟨Z777,(R u101 Z1892 101),Z2909,Z777⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u42 Z2135 42),Z3427,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1060 85),Z2255,Z3524⟩,⟨(R u79 Z344 79),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3951⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2776,Z4124⟩,⟨Z896,Z1958,Z3096,Z896⟩⟩,⟨⟨Z88,(R u85 Z1110 85),(R u62 (R u42 Z2335 42) 62),Z3665⟩,⟨Z406,Z1384,Z2541,Z4002⟩,⟨Z705,(R u36 Z1770 36),Z2823,Z4142⟩,⟨Z936,(R u101 Z2000 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z936⟩⟩,⟨⟨Z141,(R u85 Z1168 85),Z2388,Z3810⟩,⟨(R u12 Z471 12),(R u21 Z1462 21),Z2639,Z4030⟩,⟨(R u79 Z763 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2863,Z4164⟩,⟨Z972,Z2051,(R (R Z3316 u96 96) u126 126),Z972⟩⟩,⟨⟨(R Z271 u5 5),Z1214,(R u79 Z2418 79),Z3901⟩,⟨Z528,Z1571,(R Z2698 u100 100),Z4056⟩,⟨(R u32 Z793 32),(R u101 Z1898 101),(R u57 Z2924 57),(R u32 Z793 32)⟩,⟨Z1017,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3446,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1029,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3495⟩,⟨Z289,Z1224,(R u79 Z2426 79),Z3910⟩,⟨Z554,(R u79 Z1596 79),(R u37 (R u21 Z2720 21) 37),Z4061⟩,⟨(R u79 Z807 79),(R u37 Z1908 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z807 79)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1073 85),(R u37 Z2278 37),Z3559⟩,⟨Z372,(R u122 Z1327 122),Z2476,Z3957⟩,⟨(R (R Z642 u5 5) u15 15),(R u36 Z1725 36),(R Z2800 u126 126),Z4129⟩,⟨Z904,(R u37 Z1970 37),(R u62 (R u57 Z3112 57) 62),Z904⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1131 21),(R u62 (R u42 Z2346 42) 62),Z3690⟩,⟨(R Z429 u137 137),(R (R Z1393 u89 89) u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4012⟩,⟨Z716,Z1782,Z2838,Z4149⟩,⟨Z945,(R u36 Z2018 36),(R (R Z3259 u123 123) u125 125),Z945⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1182,(R Z2404 u15 15),Z3818⟩,⟨(R u42 Z478 42),(R (R Z1496 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z4040⟩,⟨(R u79 Z769 79),(R u37 Z1875 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u79 Z769 79)⟩,⟨Z985,(R Z2059 u100 100),Z3322,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1040,Z2205,Z3503⟩,⟨(R Z298 u69 69),(R u57 Z1239 57),Z2435,Z3914⟩,⟨Z558,(R Z1601 u96 96),(R u62 Z2764 62),Z4086⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),(R (R u122 (R Z2998 u106 106) 122) u126 126),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1079 21),(R Z2299 u173 173),Z3613⟩,⟨Z392,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2483,Z3983⟩,⟨Z651,(R u42 Z1729 42),Z2806,Z4134⟩,⟨Z920,(R Z1983 u167 167),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z920⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),Z2370,Z3754⟩,⟨(R (R Z455 u89 89) u105 105),Z1435,Z2594,Z4021⟩,⟨Z720,Z1809,Z2850,Z4154⟩,⟨Z957,(R u36 Z2028 36),Z3295,Z957⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1193 32),Z2411,Z3825⟩,⟨(R (R Z509 u76 76) u106 106),Z1553,Z2680,Z4044⟩,⟨(R u79 Z773 79),(R u101 Z1889 101),Z2906,(R u79 Z773 79)⟩,⟨Z995,(R u57 (R u42 Z2074 42) 57),Z3328,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1048 21),(R (R Z2219 u105 105) u123 123),Z3519⟩,⟨(R u79 Z334 79),(R u57 Z1251 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3943⟩,⟨(R u12 Z570 12),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u62 Z2768 62),Z4096⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),(R u122 Z3092 122),(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1104 85),Z2329,Z3651⟩,⟨Z403,Z1372,Z2487,Z3998⟩,⟨Z702,(R (R Z1760 u100 100) u106 106),Z2814,Z4138⟩,⟨Z926,(R u101 Z1995 101),Z3211,Z926⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1159 85),Z2383,Z3769⟩,⟨(R u42 (R u12 Z463 12) 42),(R (R Z1446 u76 76) u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4027⟩,⟨(R u79 Z757 79),(R u36 Z1819 36),Z2858,Z4160⟩,⟨Z969,Z2045,(R (R Z3312 u96 96) u126 126),Z969⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u32 Z1200 32),(R u79 Z2415 79),Z3896⟩,⟨(R u12 Z520 12),(R u32 Z1560 32),Z2688,Z4049⟩,⟨(R u12 Z788 12),(R u101 Z1894 101),Z2910,(R u12 Z788 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3441,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1062 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3525⟩,⟨(R u79 Z346 79),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2469,Z3952⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2791,Z4125⟩,⟨Z897,(R u37 Z1959 37),Z3097,Z897⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1111 85),(R u42 Z2340 42),Z3666⟩,⟨(R u1 Z408 1),(R Z1388 u89 89),Z2547,Z4004⟩,⟨Z706,(R u36 Z1771 36),Z2824,Z4143⟩,⟨Z941,Z2009,(R (R (R Z3234 u59 59) u64 64) u191 191),Z941⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1169 85),Z2390,Z3811⟩,⟨(R u42 (R u12 Z472 12) 42),(R (R Z1470 u30 30) u157 157),(R (R Z2641 u113 113) u123 123),Z4031⟩,⟨(R u79 Z764 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2869,Z4166⟩,⟨Z979,Z2052,Z3317,Z979⟩⟩,⟨⟨Z284,Z1215,Z2420,Z3902⟩,⟨Z532,(R Z1579 u15 15),Z2700,Z4057⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),(R u32 (R u12 Z794 12) 32)⟩,⟨Z1020,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3449,Z1020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
