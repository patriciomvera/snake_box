import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2732981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772336214) (lf 57349) (lf 57349)) (lf 3288637449) (lf 13758931085) (lf 1153051262549885104)) (node (lf 40133852274697) (lf 97318457409680) (lf 120960373522580) (lf 1153061708313116862)) (node (lf 10268876947) (lf 499757) (lf 17114603743) (lf 3162443)) (node (lf 10805764239) (lf 98531217821735768159698950) (lf 16712016103) (lf 13422362659))) (node (node (node (lf 1597587) (lf 139653278580836) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 14966989007) (lf 141303956185273)) (node (lf 112709673787525) (lf 103915996995749) (lf 6376104027) (lf 3227907)) (node (lf 1253527) (lf 1564859) (lf 53332622835744) (lf 3178861)) (node (lf 270353) (lf 40136939708425) (lf 2056427) (lf 16912769148))) (node (node (lf 11074117765) (lf 15906250925) (lf 12396644407632502292496) (lf 17114816699)) (node (lf 97316511015049) (lf 104465954128038) (lf 8389369947) (lf 3326235)) (node (lf 13745371906056) (lf 565315) (lf 59380406698052) (lf 98965710602256)) (node (lf 811043) (lf 745549) (lf 69826438291535) (lf 13423370312))) (node (node (lf 10134610055) (lf 12819243183) (lf 1728595) (lf 1153060609606910172)) (node (lf 10403094675) (lf 12685107355) (lf 53332690001999) (lf 3227955)) (node (lf 14698373275) (lf 13490495621) (lf 60480052543526) (lf 109961363914776)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 16040960209) (lf 16913031292)))) (node (node (node (node (lf 286727) (lf 125359358771296) (lf 286727) (lf 286727)) (lf 3221520392) (lf 8707854109071898083468) (lf 811091)) (node (lf 84122371432583) (lf 3959840787) (lf 47834326425623) (lf 141304359002337)) (node (lf 12147957909) (lf 8389107765) (lf 140202699579599) (lf 3293515)) (node (lf 12819062927) (lf 127008023060679) (lf 15638241481) (lf 15033172003))) (node (node (node (lf 2483101701) (lf 138553901154406) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 16040714439) (lf 16712007864)) (node (lf 9731956871) (lf 103915996881045) (lf 6376087579) (lf 3318163)) (node (lf 14429659287) (lf 17114325167) (lf 1013431976714698912) (lf 3162479)) (node (lf 53328528744465) (lf 43985364631560) (lf 13429720636300764741676) (lf 13087703092))) (node (node (lf 13221798021) (lf 12684992653) (lf 15101206735) (lf 68727732019293)) (node (lf 7674566190327676371080) (lf 104465551376534) (lf 8389369933) (lf 3211559)) (node (lf 101715631349911) (lf 1614019) (lf 128108474425509) (lf 117657408552976)) (node (lf 1859747) (lf 745539) (lf 17114718439) (lf 15033983072))) (node (node (lf 13355901063) (lf 12819226767) (lf 1761491) (lf 1153060608667254972)) (node (lf 14161207443) (lf 12550824091) (lf 69825364418639) (lf 3277119)) (node (lf 6241394709) (lf 15369543813) (lf 131407277777063) (lf 126454038577176)) (node (lf 1368103) (lf 7315529805) (lf 15906709713) (lf 123158724870216)))) (node (node (node (node (lf 1106053) (lf 136354475212896) (lf 1106053) (lf 1106053)) (lf 385059) (lf 7449747535) (lf 2056419)) (node (lf 110510650499205) (lf 12148170899) (lf 47834259308566) (lf 17249050873)) (node (lf 47830433718291) (lf 103916332548268) (lf 9371954918371161194702) (lf 3244369)) (node (lf 999887088542466190) (lf 118211393151111) (lf 1925227) (lf 15435874339))) (node (node (node (lf 2483200005) (lf 16912449643) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 8781650092566125265038) (lf 8389615707)) (node (lf 13892706439) (lf 846776247694688404) (lf 14832853147) (lf 3211529)) (node (lf 1237127) (lf 4228358177) (lf 1153045214430625952) (lf 3309935)) (node (lf 15100813465) (lf 1044949476249747652) (lf 15906676909) (lf 125356405981236))) (node (node (lf 4764803079) (lf 1433647) (lf 14027432137) (lf 563017030879117372)) (node (lf 7674638256168252833928) (lf 136901614280857) (lf 15101305037) (lf 3326247)) (node (lf 720660063086346376) (lf 1613893) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 3557072901) (lf 1679555) (lf 17114718383) (lf 15436636262))) (node (node (lf 1677795335) (lf 1450033) (lf 14430134419) (lf 69827176546366)) (node (lf 1677893651) (lf 4094124085) (lf 123710025195735) (lf 3227973)) (node (lf 6241624077) (lf 56630151028807) (lf 1071984270166999238) (lf 138548666662936)) (node (lf 11745419399) (lf 7315628109) (lf 17248886961) (lf 15772221512)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 7449862223) (lf 1859763)) (node (lf 900803497552822404) (lf 32988906012708) (lf 122060220809366) (lf 1157564759124410592)) (node (lf 10268893331) (lf 1564735) (lf 53332689952801) (lf 3195219)) (node (lf 1318945) (lf 8486430125394151096454) (lf 1007723) (lf 1335403))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 7315234829) (lf 53331750395977) (lf 17114833147)) (node (lf 44533509398537) (lf 12819308695) (lf 9224371956933029675162) (lf 3211543)) (node (lf 1253401) (lf 4161241120) (lf 8634112179769926238370) (lf 3219847)) (node (lf 1335331) (lf 1044949476249747592) (lf 139104127590605) (lf 136351522422836))) (node (node (lf 4765048839) (lf 4228243495) (lf 15101206729) (lf 141304224653533)) (node (lf 3422724115) (lf 4228341811) (lf 1135030266232520908) (lf 3260715)) (node (lf 828750302635262088) (lf 11953940561512599404548) (lf 1062977070777794724) (lf 10939990040)) (node (lf 55528894275589) (lf 1794255) (lf 131407143362735) (lf 1925315))) (node (node (lf 1677795333) (lf 3288702993) (lf 14832672917) (lf 141304358985919)) (node (lf 3556974613) (lf 8389107771) (lf 140202833862871) (lf 3211591)) (node (lf 414364153214615564) (lf 56630687948871) (lf 1071983720075411622) (lf 548899)) (node (lf 1035923583015338118) (lf 14832771277) (lf 1153052362330144944) (lf 123159664394326))))) (node (node (node (node (node (lf 155653) (lf 136353804124246) (lf 155653) (lf 155653)) (lf 3221536804) (lf 15906611405) (lf 1007715)) (node (lf 4899086345) (lf 1466419) (lf 14765555860) (lf 1148555359906676926)) (node (lf 12147925139) (lf 8389107757) (lf 140202699612375) (lf 3195211)) (node (lf 12819112079) (lf 118211393167559) (lf 15638257865) (lf 13423108168))) (node (node (node (lf 873787397950718084) (lf 15435915366) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 16040730831) (lf 17181909224)) (node (lf 112711552868493) (lf 103916265447589) (lf 6241869907) (lf 3252619)) (node (lf 14429659287) (lf 17114325179) (lf 53332488618016) (lf 3195245)) (node (lf 6509830161) (lf 44535120453641) (lf 1941613) (lf 17046683683))) (node (node (lf 13221601413) (lf 12684992677) (lf 123709085573321) (lf 16846119099)) (node (lf 97317584773263) (lf 104465954128022) (lf 68725987057741) (lf 3178789)) (node (lf 17593863946248) (lf 581699) (lf 59380406698020) (lf 9664225296)) (node (lf 1351843) (lf 876621) (lf 69826438291503) (lf 14362001475))) (node (node (lf 11208351879) (lf 12819226791) (lf 6107619411) (lf 1153060609606910140)) (node (lf 12013707411) (lf 16845873339) (lf 69825498701911) (lf 3277107)) (node (lf 119859250946194) (lf 125907571875973) (lf 56631426072614) (lf 117657945423896)) (node (lf 810742502000967812) (lf 1679437) (lf 17248936169) (lf 17046683715)))) (node (node (node (node (lf 548871) (lf 126458870415456) (lf 548871) (lf 548871)) (lf 385069) (lf 1695823) (lf 811059)) (node (lf 110510650499207) (lf 11289668610479358230546) (lf 52232641372183) (lf 17249067257)) (node (lf 12147925125) (lf 8389107757) (lf 14967038159) (lf 3342667)) (node (lf 14966513807) (lf 118210990497927) (lf 136904835899593) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 139653412798566) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 13893165199) (lf 140754200363192)) (node (lf 11745239183) (lf 846777897163571364) (lf 4501428942933745877018) (lf 3326211)) (node (lf 1237139) (lf 2089151) (lf 1153045214564941984) (lf 3211631)) (node (lf 6509830169) (lf 43985364615176) (lf 13429788191944845393964) (lf 109963242962996))) (node (node (lf 1105927) (lf 15906349229) (lf 123709085573265) (lf 68727664902236)) (node (lf 7674638247921714299016) (lf 12416622745) (lf 15101305051) (lf 3227943)) (node (lf 101715631349909) (lf 1630403) (lf 130307766132901) (lf 123154966773776)) (node (lf 1351717) (lf 876635) (lf 16040911055) (lf 15301640259))) (node (node (lf 13356032135) (lf 16040583343) (lf 1794259) (lf 2089087)) (node (lf 14161240211) (lf 16845856923) (lf 12913153249393756520526) (lf 3350935)) (node (lf 6241624097) (lf 8412634141899923931268) (lf 128108608413863) (lf 10201423896)) (node (lf 6912598055) (lf 5436448781) (lf 15906709681) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 483375) (lf 6375989319) (lf 2056403)) (node (lf 110511187370117) (lf 1532083) (lf 51682885550102) (lf 141304224751841)) (node (lf 47830433718279) (lf 138551150198964) (lf 1843297) (lf 3260753)) (node (lf 999903581619568790) (lf 127007486173319) (lf 893035) (lf 15436374118))) (node (node (node (lf 4630683653) (lf 16913358972) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 1712209) (lf 8389615675)) (node (lf 13892968591) (lf 846777897163456660) (lf 16846151899) (lf 3244301)) (node (lf 14429642887) (lf 4228259873) (lf 1859683) (lf 3342703)) (node (lf 15100813457) (lf 936859236700815496) (lf 16980484301) (lf 126455917625396))) (node (node (lf 2617368583) (lf 3288719399) (lf 15101206733) (lf 68726725247036)) (node (lf 1204243) (lf 136351858458776) (lf 16980386013) (lf 3162411)) (node (lf 828750302635278484) (lf 55530505183301) (lf 1062977070778040484) (lf 138548129792016)) (node (lf 6778429477) (lf 1794253) (lf 16040714415) (lf 876611))) (node (node (lf 40133852209159) (lf 401455) (lf 14832787653) (lf 69827176415294)) (node (lf 29138736029715) (lf 499771) (lf 140202833862875) (lf 3293509)) (node (lf 270233571573268492) (lf 56630687899719) (lf 1071984270166999206) (lf 139648178307096)) (node (lf 15503581351) (lf 6241755149) (lf 15638077617) (lf 136352864600136)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 7449731087) (lf 1728691)) (node (lf 5167521805) (lf 32988906012692) (lf 118211594469526) (lf 3162371)) (node (lf 10268893331) (lf 8523341883) (lf 53332555735073) (lf 3211615)) (node (lf 2214797329) (lf 8486466157489704943750) (lf 1941739) (lf 1925283))) (node (node (node (lf 11074084997) (lf 139654620758136) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 53331750395921) (lf 16980599003)) (node (lf 2951695242168969052168) (lf 12416508055) (lf 1810525) (lf 3277079)) (node (lf 13745439023113) (lf 4161142816) (lf 1876069) (lf 83572547584016)) (node (lf 303139) (lf 1044949476249731208) (lf 139104127590573) (lf 138550545711156))) (node (node (lf 10134560903) (lf 7449468967) (lf 123709085524113) (lf 141304224653501)) (node (lf 1812127763) (lf 4228341787) (lf 1826911) (lf 3309867)) (node (lf 1270064576834265106) (lf 13758963909) (lf 1892455) (lf 98966247473176)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 9372022478413690945710) (lf 16643981379))) (node (node (lf 40133852209157) (lf 401425) (lf 14765670596) (lf 1153061709118554334)) (node (lf 29138736029701) (lf 4094074925) (lf 15101321431) (lf 3227975)) (node (lf 414364152811913228) (lf 56630687883271) (lf 15638257893) (lf 1597475)) (node (lf 3288653861) (lf 15906513101) (lf 1071986469257216176) (lf 125358687682646))))) (node (node (node (node (node (lf 286725) (lf 138552827412566) (lf 286725) (lf 286725)) (lf 2550431752) (lf 14832738445) (lf 1007699)) (node (lf 4899151881) (lf 3959857203) (lf 1761367) (lf 141304359002361)) (node (lf 99516071190661) (lf 1024061) (lf 14967070935) (lf 3244363)) (node (lf 14966595727) (lf 127007486189767) (lf 136904835915977) (lf 14362001443))) (node (node (node (lf 1089541) (lf 15772467302) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 14027448463) (lf 140754200363192)) (node (lf 112159850864772) (lf 103916265447573) (lf 8255152219) (lf 3260675)) (node (lf 10268893319) (lf 17114325179) (lf 141302345474209) (lf 3309933)) (node (lf 794657) (lf 43985364631620) (lf 68726792429645) (lf 17046986878))) (node (node (lf 11074183301) (lf 11611185293) (lf 14027448521) (lf 9372081034554964132026)) (node (lf 97317584773257) (lf 101167016493206) (lf 6510321741) (lf 3309861)) (node (lf 17593863929864) (lf 680003) (lf 55531914428452) (lf 13087408144)) (node (lf 1368227) (lf 647235) (lf 13503516619794991923246) (lf 14362894422))) (node (node (lf 13355835527) (lf 11745419407) (lf 5839151123) (lf 1153060609606779068)) (node (lf 14161191059) (lf 12819325083) (lf 69825498701903) (lf 3309875)) (node (lf 4093911067) (lf 15369609413) (lf 60480052314150) (lf 123155503644696)) (node (lf 1026915284114751620) (lf 5436448837) (lf 17248936145) (lf 17047249022)))) (node (node (node (node (lf 548883) (lf 15033262176) (lf 548883) (lf 548883)) (lf 368675) (lf 5436465223) (lf 679987)) (node (lf 110511187370119) (lf 1482931) (lf 51682885648454) (lf 141304358969569)) (node (lf 810731505810817156) (lf 139100906021045) (lf 17114587351) (lf 3178833)) (node (lf 14966841487) (lf 127007083520135) (lf 16712016073) (lf 15301640227))) (node (node (node (lf 1409392645) (lf 16643981419) (lf 1409392645) (lf 1409392645)) (lf 3288703013) (lf 16040845519) (lf 2056315)) (node (lf 13892722831) (lf 846777897163571348) (lf 14967087323) (lf 3350935)) (node (lf 14429642899) (lf 17114325167) (lf 9445746397716005126304) (lf 3244399)) (node (lf 6509830161) (lf 128106595147973) (lf 16980484325) (lf 117659824472116))) (node (node (lf 1543577607) (lf 15906218125) (lf 14027448465) (lf 68727664902204)) (node (lf 7674638256168252850316) (lf 16711622837) (lf 139103322218715) (lf 3260711)) (node (lf 101715631349897) (lf 1728707) (lf 128108474179749) (lf 125353990062096)) (node (lf 3557138469) (lf 12175328519692063703106) (lf 16040911023) (lf 15302418532))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 1728659) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 12913288357932669026382) (lf 3178821)) (node (lf 4093812749) (lf 1630279) (lf 127008828350631) (lf 15771828248)) (node (lf 6912532487) (lf 6241755205) (lf 17248919761) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 876603) (lf 7449731143) (lf 2056371)) (node (lf 110511187435657) (lf 1466515) (lf 118211661586583) (lf 17249050849)) (node (lf 1252013892092182534) (lf 138551150198956) (lf 53332690051153) (lf 3293521)) (node (lf 999903581619536014) (lf 127008023044231) (lf 909419) (lf 876579))) (node (node (node (lf 4630814725) (lf 17046683755) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 53331750412361) (lf 8523833435)) (node (lf 927837190414786694) (lf 12416606375) (lf 14698569883) (lf 3326221)) (node (lf 1761431) (lf 4094042145) (lf 6913040483) (lf 3252619)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 16980484269) (lf 12080472116))) (node (node (lf 2617434119) (lf 4228259887) (lf 123709085556881) (lf 141304224768221)) (node (lf 1543675923) (lf 1531963) (lf 139103322218701) (lf 3195179)) (node (lf 828746454143238280) (lf 55530236715013) (lf 1044961022799544484) (lf 139647641436176)) (node (lf 6778298373) (lf 1925325) (lf 140203773452495) (lf 1925187))) (node (node (lf 4899020807) (lf 401453) (lf 14832787605) (lf 69826371108926)) (node (lf 3556941843) (lf 8389107771) (lf 15101321435) (lf 3342661)) (node (lf 414348759649124364) (lf 47833655336967) (lf 1044962122311188646) (lf 12080021539)) (node (lf 127005338427527) (lf 7315496973) (lf 17248690353) (lf 138551887888456)))) (node (node (node (node (lf 1597575) (lf 136354743648356) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 4058707078566841466894) (lf 137454121795762)) (node (lf 9887797121270329483268) (lf 29140413874196) (lf 122060220711062) (lf 3187075)) (node (lf 118207768879251) (lf 8523341871) (lf 53332622934096) (lf 3318163)) (node (lf 270361) (lf 1646665) (lf 1958123) (lf 16644333688))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 53331750363153) (lf 16980598971)) (node (lf 2951695242168969035784) (lf 12819259559) (lf 68725987057755) (lf 3293463)) (node (lf 18143619768329) (lf 4026925088) (lf 59930162520101) (lf 9663963152)) (node (lf 319523) (lf 647245) (lf 9298226494919463764140) (lf 139650057355316))) (node (node (lf 11208302727) (lf 7449600047) (lf 14027399313) (lf 141304224522429)) (node (lf 3025491222364862709779) (lf 12819341499) (lf 53332690034775) (lf 3326251)) (node (lf 12550627475) (lf 125907840344261) (lf 61029808136231) (lf 10201096216)) (node (lf 125906229502117) (lf 1794243) (lf 16040960233) (lf 16644595832))) (node (node (lf 4899020805) (lf 11879702673) (lf 14765670548) (lf 1153061709118554302)) (node (lf 3556941829) (lf 499765) (lf 140202833862863) (lf 3293511)) (node (lf 414364153214566412) (lf 98530627489893313900199942) (lf 136904835916005) (lf 1335363)) (node (lf 2617548809) (lf 14832738501) (lf 1153052362329948336) (lf 126458199326806))))) (node (node (node (node (node (lf 155655) (lf 139652339056726) (lf 155655) (lf 155655)) (lf 3221536776) (lf 15906480269) (lf 1007667)) (node (lf 79791760533807327459983364) (lf 3557187603) (lf 52232641470535) (lf 17249067261)) (node (lf 10268876933) (lf 68723570810925) (lf 17114587355) (lf 3260747)) (node (lf 14966841505) (lf 113812943986823) (lf 16712016101) (lf 14362632278))) (node (node (node (lf 1409359877) (lf 136354877866086) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 14966972615) (lf 17181909176)) (node (lf 112161729912964) (lf 101716973625493) (lf 8255168603) (lf 3293443)) (node (lf 118207768879239) (lf 1564847) (lf 1153045214564942032) (lf 3342701)) (node (lf 2214797329) (lf 40136872591368) (lf 68726792429613) (lf 12080144436))) (node (node (lf 13221666949) (lf 15906218149) (lf 114912858284177) (lf 2072701)) (node (lf 6493974569610265067656) (lf 104465954029718) (lf 8389402717) (lf 3162407)) (node (lf 88520954929301) (lf 811075) (lf 59380406452260) (lf 109960827043856)) (node (lf 1466531) (lf 876623) (lf 13503584176538449985582) (lf 15033172035))) (node (node (lf 11208417415) (lf 16040452263) (lf 12470404365078690807826) (lf 1139548160517701820)) (node (lf 12013723795) (lf 16845889723) (lf 69825364451415) (lf 3211583)) (node (lf 6241624091) (lf 13758931077) (lf 131407277777095) (lf 125354526933016)) (node (lf 1026919682161262724) (lf 6241787981) (lf 17248936113) (lf 117661166649416)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772418144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 6376005711) (lf 67076786634802)) (node (lf 84122371432581) (lf 12550840499) (lf 51682885648406) (lf 17249067233)) (node (lf 1237015) (lf 139100905971885) (lf 17114587343) (lf 3211601)) (node (lf 855771900466610318) (lf 127008023109831) (lf 1117020816129425608) (lf 15302156388))) (node (node (node (lf 2483134469) (lf 16644923512) (lf 2483134469) (lf 2483134469)) (lf 4094042157) (lf 16040714383) (lf 8523849851)) (node (lf 11745222791) (lf 828761849185206420) (lf 16846135515) (lf 3178761)) (node (lf 14429642899) (lf 4228358193) (lf 1153045214564843680) (lf 3285391)) (node (lf 10805780625) (lf 114912455614601) (lf 15906676941) (lf 123157382692916))) (node (node (lf 2617319431) (lf 8707709976289488437388) (lf 123709085556937) (lf 68727664771132)) (node (lf 7674638256168252850312) (lf 16711622809) (lf 16980353243) (lf 3309863)) (node (lf 6789122479188201341064) (lf 1859779) (lf 130307497435301) (lf 15771762704)) (node (lf 6778363941) (lf 1695949) (lf 17114718415) (lf 15435874371))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 14698602707) (lf 69827176546398)) (node (lf 1220629) (lf 1548349) (lf 12913288357382577635406) (lf 3195205)) (node (lf 6241624085) (lf 47834058006599) (lf 131407143297191) (lf 136349643374616)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 17248886993) (lf 13422649416)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 5302181903) (lf 1859795)) (node (lf 684626317392527492) (lf 1482805) (lf 122060220809414) (lf 17249018081)) (node (lf 1252047976952643590) (lf 138551150149804) (lf 53332690051105) (lf 3342673)) (node (lf 999903581216882830) (lf 7896134315035445444742) (lf 876643) (lf 1925155))) (node (node (node (lf 9463472261) (lf 17047576702) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 44535523123217) (lf 8523833403)) (node (lf 1187857) (lf 12819308711) (lf 16846119067) (lf 3162391)) (node (lf 14429642887) (lf 4161241136) (lf 15504023779) (lf 3187075)) (node (lf 123156108083344) (lf 1044945627757707400) (lf 15906480301) (lf 15772057652))) (node (node (lf 4764917767) (lf 7449485359) (lf 14027432081) (lf 139105067049149)) (node (lf 1812111379) (lf 4228358203) (lf 16980353229) (lf 3244331)) (node (lf 828750302635278472) (lf 11953832472922519257092) (lf 1062975421309026468) (lf 10200834072)) (node (lf 55528894341157) (lf 1695939) (lf 140203773452463) (lf 1597547))) (node (node (lf 13745036271621) (lf 3288702993) (lf 14161584277) (lf 141304358985951)) (node (lf 1677893637) (lf 68723570860085) (lf 123710025162959) (lf 3162439)) (node (lf 414364153214615572) (lf 56629748359175) (lf 1071984270166769830) (lf 12080930868)) (node (lf 15503515783) (lf 14027432133) (lf 1153052362330144976) (lf 139651399532616)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 14027448519) (lf 2039929)) (node (lf 95117487743109) (lf 32988905898004) (lf 999917328870719638) (lf 3195139)) (node (lf 10268893319) (lf 1432213954964701230) (lf 53332622934048) (lf 3342687)) (node (lf 6509830169) (lf 44535120453701) (lf 1925347) (lf 16912449571))) (node (node (lf 10000375941) (lf 11879686285) (lf 12396576851988690042896) (lf 17114816731)) (node (lf 88520417992845) (lf 12819161239) (lf 6510321755) (lf 3277083)) (node (lf 17593863946260) (lf 1597507) (lf 59930162274341) (lf 10939924496)) (node (lf 417827) (lf 630851) (lf 1957999) (lf 13422362691))) (node (node (lf 13355786375) (lf 11879702695) (lf 15101206673) (lf 139104127525053)) (node (lf 10134659219) (lf 12685107379) (lf 69825498701915) (lf 3195187)) (node (lf 14698111123) (lf 15369576645) (lf 60480052543558) (lf 13087473688)) (node (lf 125905692565637) (lf 1925339) (lf 17248936173) (lf 16912449603))) (node (node (lf 1677860873) (lf 11879686289) (lf 14094467220) (lf 1153061709118423230)) (node (lf 99516071190675) (lf 8389107765) (lf 15101321423) (lf 3342663)) (node (lf 12819112091) (lf 98531217785703672605851654) (lf 128108608659657) (lf 1597603)) (node (lf 3288653833) (lf 15906480325) (lf 1153052362061512880) (lf 14362173526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123241fc3730919 0xb0a420c37909c2 0x18bc3394843851a 0x211e3028672908b) (w 0x124a424c373074d 0x130c28f484b86e6 0x1c403c800e909b 0x214630c8572909f)) (q (w 0x11f42d6804706d5 0x11ac31d866108f6 0x2156040814290a7 0x215e27f84f507c1) (w 0x11f242cc60d091d 0x198242dc6610c26 0x48c24c485d8c72 0x46408f802290bf))) (q (q (w 0x13dc1c1849c90c3 0x42c1b0847e90c7 0xbf407c829a90cb 0xa4c0b148678c1a) (w 0x1cbc3664869852a 0x21ae0d881568d9b 0x11f2436c5350abd 0x1ce4381486f8212)) (q (w 0x21ce31c866490e3 0x21d6234850d0931 0xb1a43bc7ad0f7a 0xcac0c748798656) (w 0x21f619582c290f7 0x126243fc3890935 0x1814337488189f6 0x11ea442c48d1107)))) (q (q (q (w 0x18e4331488786b6 0x1ae635c81149113 0x120a315c58d0c55 0x1164298488b86b6) (w 0x223e286849c911b 0x19a2448c1090f71 0x1aa435e48938b5a 0x1af608487bc8d53)) (q (w 0xf3436d871d0e11 0xa441564895842e 0x40c01148978206 0x105c20d88849133) (w 0x12ec1778664882f 0x1b7220dc17502e6 0x11f236ec2170d5a 0x182c2a2488588d2))) (q (q (w 0x2276286885e9137 0x1f763ce87dd0045 0x148244fc38b0935 0xc8c11448a189c6) (w 0x22962d186689147 0xb12453c6350ce5 0x135429348a98c36 0x1b6e36d82169157)) (q (w 0x6c4456c5010a5d 0x12b41fe83e0915f 0x1e1c3e288609163 0x71c16248b38246) (w 0x1f9443048b5838a 0xe3c1c287e690c3 0x22e617e829a916f 0x11a445dc2bb0931))))) (q (q (q (q (w 0xc2432748bd8c52 0x14343fb48bf898e 0xa7a460c8bf0c5e 0x42c44c48c383a6) (w 0x11fc46087ab1133 0xf8426b83fd0fea 0x7143f88469095a 0x231617e88c29183)) (q (w 0xf841b288c78fd6 0x38c3d5861d0966 0x3bc02380230206 0x22f4460847d08f6) (w 0xd2c3f8839708d2 0x15b42b5806b038a 0x2306263864e917b 0x120c235840307c1))) (q (q (w 0x91c0f1804508fe 0x1fec1af85510aaa 0x1eb407c82fd1186 0x542464c801038a) (w 0x66419e48cb812a 0x1bc0ac48cd84e2 0x1bc1dd48cf8332 0x11a424c48d18866)) (q (w 0x11fc458847c91a7 0x12cc33b86449163 0x193a33bc2230442 0xb343ad48d58c5e) (w 0x18b432748d7859e 0xad430e84c711b3 0x11a4167877105fe 0xd943b348db91ae)))) (q (q (q (w 0xa6246ec47b1186 0xd7c2aa48df83a6 0x72c0e9876711c3 0x2384461876691c7) (w 0x135c24180ef008a 0x3bc14f48e586b6 0xa62474c47f11cf 0x1dc447188eb8612)) (q (w 0x193a476c2fd11ca 0x131c47688ef8c0e 0x1d6c17e88e50ee2 0x23b6166862891cb) (w 0x2394011846d11d1 0xd2c1ad82fd11c6 0x238e3ad806b038a 0x18b431d88bf0ee1))) (q (q (w 0x23a615a861c91cb 0x238c1f0846b11ca 0xe1431488ed0eb6 0x1db42b6856b0696) (w 0x2396271848c91c7 0x118415b86830ee6 0x23c6314836d11d2 0x1dc2479c6910c45)) (q (w 0x23c431688f31182 0xd2c2428397084e 0x8a460c2fd00d6 0x11f424c804701be) (w 0x11a425784b308f6 0xe3c23483e111d2 0x7141a588c10ec6 0x1db42b6856f00d6)))))) (q (q (q (q (q (w 0x1d6c2b5862911c6 0x236c26b88dc9183 0x18a43b688b101de 0x22ec23483cf05fa) (w 0x23041e7839708d2 0x238c2b6806b0696 0x22ee3ad856b0c52 0x23061e688710e55)) (q (w 0x72c10148db8b8a 0x238e1a883a491bb 0x11ea474c46111c9 0xc1419e48f18976) (w 0x22ec14b88d691eb 0xcf245dc56b0c52 0x6b429048f785fa 0x23ee31c867a91f3))) (q (q (w 0x1a8247ec0830e75 0x3c36b88ff8e6a 0x240e18782289203 0x1202482c1d30405) (w 0xc3448149078976 0x23fe47f8704861b 0x240e1618869032d 0x1912484c5a30c99)) (q (w 0x1854341490b85d6 0x243e2638522921b 0x65a488c2ff0c99 0x23fc1e6491382c6) (w 0x2456301854291ff 0x154248bc28d055d 0x74c2a245b98b72 0x1aae35686aa9233)))) (q (q (q (w 0x8a2356c29101d9 0xabc15683210486 0x187248dc28d1086 0x2441dd491d8526) (w 0x24861498228923f 0xa72491c63b0c39 0x9042fb49258396 0x15ac31142418bfe)) (q (w 0x17dc12085bc924f 0x24a632082288b7b 0xea2495c2ff0679 0x9c419e492d810a) (w 0x242e485861c925f 0x50a498c0f90289 0x10cc2914933821e 0x1a8c350800e926b))) (q (q (w 0x1a8e21985fe8d43 0x50a49bc53f0409 0x2141d3493980fe 0x24f636e87329277) (w 0x192a49fc10f027d 0x2484161494187de 0xaaa490c1c503e6 0xb9c30e4943851a)) (q (w 0x71411489210526 0xa343db494583e6 0x24064808216928f 0x148a4a4c2cd122d) (w 0x1b5c10b494b887a 0x253630185408daf 0xf324a7c1990289 0x1a4441e47058e0a))))) (q (q (q (q (w 0x11415649518d16 0x255612182ac92a7 0x250a4abc1ab0a41 0xb344214959859a) (w 0x2576303867292b7 0x1a6e34e869b001d 0x124a34ec19f0a3d 0x1684494495f821e)) (q (w 0x258628386829253 0x3bc09f49638c7e 0x259e31c867c92cb 0x9742e2831b1279) (w 0x51249ec66f0ce6 0x1ec0a2496981f6 0x3bc25d847c92d7 0x25be474861c92db))) (q (q (w 0x1b0a4b8c691124d 0x15ac47649738e6e 0x25de1b4855492eb 0x1a0a4bcc0850285) (w 0x74c102497b8656 0x25fe477829a92fb 0x18744c0c2830535 0xa6a4c1c46b0c7e)) (q (w 0x261647780f905fe 0x257a4c3c2ff098e 0x3e409f498986da 0x263630688e49317) (w 0x147a45fc62f117d 0x10f4290498f89c6 0x2140d589309323 0x23e621e88f89327)))) (q (q (q (w 0xaf4190864512dd 0x2014419836d1206 0x25be1b48482857b 0x65c485836d11d1) (w 0x43c15e82b7056a 0x21434589510286 0x10ac1c284270fea 0x22ec0d5856d07b2)) (q (w 0xaf64b888051066 0xeec1af88c3103d 0x1bc03f875308ba 0x3e417e81ab028a) (w 0x1ac1a582bd072e 0xaf64b888bb0ad6 0x1fd4474c0851261 0x6ac4b882bd0712))) (q (q (w 0x2140a242bd9176 0x168445880ef1217 0xaec15a84990c3a 0xe3c23488bd0c52) (w 0x15b42b5834b0712 0x1fda458c8bb0356 0x17ea45ec1ab11d2 0xbfc19e82711212)) (q (w 0xe1445e862f0356 0x15ac2b788bb083e 0x187245ec68b057a 0x263a474c46d052a) (w 0x242634587bd098e 0x6ac45e87ad0f76 0xe3c4ba89711176 0x26561928682917b))))))) (q (q (q (q (q (q (w 0xe5a45ec8bd124d 0x1ac45e834b1162 0x138c34587bc9163 0x6ac48449978a3e) (w 0x188c4ba88bb0f5a 0x24262b588b10712 0x1e8c3f188ff109d 0xd6c1f08983106a)) (q (w 0xfac21984e10776 0x147c03781110952 0x4fc0bb817d0a46 0x131c46488bf028a) (w 0x25d42b6834b01f2 0xbfc45d81ab0712 0x24242b588b1117a 0x23943458836909f))) (q (q (w 0x1684400861d08c2 0x188c2b6836d109e 0x22c431482b50712 0xaf43dd456d8ad6) (w 0x25c44ba86230ada 0xb3c31442bd8ad6 0xaf615e856b0adb 0x18722b5c0e10321)) (q (w 0xcf2174c2eb05d2 0x43c24842eb84f6 0xf34438871a909f 0x2652277c4ef10e3) (w 0x90c18a48b18c82 0xc4c10e83169177 0xc5e16686248627 0x81a312c4fb0a51)))) (q (q (q (w 0x1a5c40a48bd810a 0x1dca464c927057a 0xd4424148ff8ada 0x25c620f85289213) (w 0x23224bac19d0679 0x11fa464c9270d16 0xc144ba492788d2 0xb3c09082c29307)) (q (w 0x26663058542932b 0x18242af499b853a 0x2ac067499d8922 0xa344a98958933f) (w 0x76c4b986d292a7 0x11c424d4973842e 0x126a4d1c12f1343 0x11ac0b149a588d2))) (q (q (w 0x26a61b2847a934f 0x26ae042807f0e8d 0x1bba4d6c5350ac1 0x26be38786ef8e72) (w 0x26c6034806b0589 0x26ce2e085c31129 0x22624dac6090ac5 0x1240f248998696)) (q (w 0x26e629b8572936f 0x7e22c2c5850c51 0x186c45482c304c6 0x56401d82ae9377) (w 0x16fc2b249bd820a 0x270608482ae937f 0x270e26a844f0a61 0x19ba4e2c58d0fe1))))) (q (q (q (q (w 0x1edc42b49c78c5e 0x112429748578f52 0x272e27d852e9393 0x273622484f70a5d) (w 0x273e0f4810f0589 0x27460ab803902a5 0x120a4e9c03d08fd 0x15f431449d58976)) (q (w 0xab416e88ba93af 0x42415648bb855e 0x9ba4edc2ef13b3 0x7cc16049dd8156) (w 0x2786269866893bf 0xaca4f1c3510a89 0x198a4f2c0390076 0x198c41949e78b5a))) (q (q (w 0x27ae02f857493d3 0xaba4f6c10908fd 0x11a44f649ef8c32 0x101e20380a693e3) (w 0x192a355c6ab001d 0x15ec2ba49f38c5e 0x20c1d549f58a6e 0x27e61b9856493ef)) (q (w 0xb042e885c903f1 0xca445149fb8cfa 0x27f611083149147 0xb024ffc1e1055d) (w 0xca433e8a0184ce 0x98c16243298c72 0x8a4501c28d1086 0x25541574a058c7a)))) (q (q (q (w 0x281e27c849892ab 0x158a504c8a31085 0x28361b98a0b8a6a 0x10c248dca031235) (w 0xca41864a03815a 0xd7c0f24329851a 0xee2507c2af08fe 0xb02508c4590b06)) (q (w 0x134c23e4a1380ce 0x16bc1ae8550942b 0x286629b8570942f 0x19c250dc12102a5) (w 0xe345084a1d8c5e 0x19fc2e88928943f 0xc144144a218d02 0x289618287f49447))) (q (q (w 0x16d42d689b7055d 0x21bc241885b0c36 0x21f24dbc10909a6 0x155a513c28d0242) (w 0x28ae3308a298c22 0x24a411483250cfd 0x10412281e4945b 0x16843224a2f8386)) (q (w 0x176e2ce85da8c8b 0xe621cdc34b0735 0xd3c29c43998696 0xe5e1a583968a73) (w 0x7e21b5c34906d5 0x70c0f241f9838a 0x78e0e181e283cb 0x289a0f3c1c303cd)))))) (q (q (q (q (q (w 0x1a5c3154a278596 0x16ae2c985aa9463 0x7ba2d4c5930b51 0x6fc14541ef837a) (w 0x119e1a284668517 0xdf21acc34106b1 0xd0c1c0437d8686 0xdfe1a1837e8703)) (q (w 0xd5a2e3c5950b8d 0x16542e243578682 0x76e0dd81da8b8b 0x254a430c7a510c1) (w 0xf744294953859a 0x105e274841690a7 0x3a4d9c5951365 0x1a7c00746a78d4e))) (q (q (w 0x3e352800e8d3f 0x85a352c6d3042d 0x1b6410b46d38daa 0x1b56370828a842f) (w 0xa2a36cc6e30515 0x1b9414546df8dbe 0x1b8638083cc8517 0xf32371c7030799)) (q (w 0x1c241e646e58e0e 0xf3638583cc8e03 0x1ada233c71908cd 0x1cdc36346b78e6e) (w 0x1bde39b86f68d8f 0x1a92381c7370e51 0x1cdc37046a58e6e 0x1c1e39c87228dc3)))) (q (q (q (w 0x1b4a34fc7390d3d 0x1ce436f46d38e72 0x1b8e39c86e28dbf 0x1b2a233c73908cd) (w 0x1cd437846cb8e6a 0x1bee39a86fa8de3 0x1c4a36ac7350da9 0x1cbc00747098e5e)) (q (w 0x85e3978216801f 0x1bca372c72f0dc9 0x1c7437e46f38e3a 0x1c2e38e87148dfb) (w 0x1c02353c71d0d4d 0x1bac36047018e3a 0x1b4637586d08d83 0x8a35ac6eb0d69))) (q (q (w 0xf5c01146eb8fb2 0xd361a6802287af 0x8a1a4c3490045 0x1f5c01147138ef6) (w 0xcfe19f80228e2b 0x8a1a5c34b0045 0xf44011434f869e 0xf761ee802287a3)) (q (w 0x8a38cc7cd0045 0x1f84011471d8f82 0x1ca63f280228e47 0x8a397c7c50045) (w 0x1d7c01147358fa2 0x1ce63e480228e6f 0x8a3afc7a90045 0x841f040238e8a))))) (q (q (q (q (w 0x1d163bf83e08043 0xf8200bc01707c1 0x1e6c3a2401d803a 0x1bae3cd86ea87c3) (w 0x1c4a29cc1c90a71 0x1e6438a47138372 0xcfe3be833e8e2b 0x1c621a7c1c9069d)) (q (w 0x1e0c38e47198f1e 0x1c8e3d087228e3b 0x1cba394c7a50e51 0x1e4c39a472f8f0e) (w 0x1cde3ac87368e6b 0x1d7a39cc78b0e71 0x1cfc01147458eee 0x1cfe49082c68047))) (q (q (w 0x266a3afc3d310a5 0x168c2ab477b83a6 0x11fc25d86170ca6 0x74c2a3477f8906) (w 0x74c44d82988f53 0x11b41b0834c8f83 0x1f16269847d0906 0x1f2614382851201)) (q (w 0x1f3614f829b03a2 0x11642c4835f0775 0x255401d81e48fa3 0x843ee47d7855e) (w 0x1f664178017003a 0x162422c83630775 0x49408d83488fc3 0x49408d87dc8fcb)))) (q (q (q (w 0x214e4cc8298905f 0xab2490c24b0cc9 0x228c1614999862a 0x11841a8847e9337) (w 0x8c41f788949467 0x28d62a185450b26 0x28de3d583730f65 0x124c23283750d41)) (q (w 0x11242934a39891e 0xd2251ec4fd1477 0x28fe241886f08da 0x2906092811b0e89) (w 0x19c2521c3510901 0x184431685790b7e 0x291e177833c948b 0x192a524c0450555))) (q (q (w 0x1512525c5430c06 0x7b44804a4d8396 0x18e433f490183d6 0x294603780d0949f) (w 0x512453c4df114d 0x6ec1014a5381ee 0x3c35d4a55837a 0x15452cc11714af)) (q (w 0x297626f851e94b7 0x297252fc63d0cc9 0x10040534a5d897e 0x3c407b8a5a94c3) (w 0x296e0a28143040e 0x15042a181d506ad 0xdaa532c60314c7 0x136c3394a678092)))))))) (q (q (q (q (q (q (q (w 0x1262534c4990c5a 0x11a42868a6b826a 0x29be26b888694db 0x29c628585050fb1) (w 0x11a453781350932 0x29d607886a694e7 0x20dc00b801d0e51 0x7042a1878c94ef)) (q (w 0x19344184a798376 0x11f253dc5930b32 0x16643254a7d81de 0x227e099889e94ff) (w 0x8242a3807906ad 0x2a0e319864e9503 0xc1432742f985f2 0x4b409987dc950b))) (q (q (w 0x95412b8670950f 0x2a2e07781449513 0x812546c28d0561 0x2a3e038814300aa) (w 0x2a4637087210b55 0x2a4e2c9823107d2 0x2a4254ac0790409 0x2a5e1188a918b26)) (q (w 0x1c3254cc0330a8d 0x2a6e21f870d8dc2 0x1bbc371834714c5 0x125a54ec43f0e1e) (w 0x8c42d54a9f8712 0xd5c35586f49543 0x298a551c3410066 0x1c1c5508a9d0b2e)))) (q (q (q (w 0x2a7621f870f0dde 0x234a4eec32713b9 0x8040a18aa5821e 0x2aa61958a4e954f) (w 0x136c555c13511a5 0x2abe0198144955b 0x2ac60d58aad0a3d 0x2ace1a183411275)) (q (w 0x293a55ac5970a85 0xd5452b4ab78d0e 0x2acc5478547022e 0x2140a1814501aa) (w 0xb6436a86d694af 0x2aee2e286709573 0x219409b812f0e45 0x81255ec46911a6))) (q (q (w 0x164c53f4abf83aa 0x19c42df85fc94ff 0x191c138832f0d32 0x812560c62f0cd6) (w 0x2b02561c1bd0376 0x18bc46a864b0b46 0x2b0629184330a26 0x17ea562c22f0ca5)) (q (w 0x2b262e48ac78b06 0x192a36fc6df0c1d 0x25362d283e5129a 0x2acc44a86311509) (w 0x29fc36d870b087e 0xbe4291894d081e 0x26be4d7843e9597 0x2a32566c53d0c1d))))) (q (q (q (q (w 0x15c2b14acf8396 0x95c12989ac95a3 0x2b5629a854295a7 0x104c56bc4190abd) (w 0x2abe03c8aae95b3 0x5140a180d50d55 0x2b4256dc20103aa 0xcc2a24ad180aa)) (q (w 0xf941ab4add83aa 0x2b86286883c95bf 0x1502571c5c90bfd 0x2141024ae58a6a) (w 0x2a660ea8a9895cf 0x1c9c34d8adb1529 0x10d43824a958e42 0x83c1f88a9095b7))) (q (q (w 0x151a574ca350a86 0x1a82575c3ed07e2 0xb22576c70501e2 0x18543324aef826a) (w 0x1adc08b4af18562 0xfc454b46b78e42 0x136c0d58aa695e7 0xc6c3958aba954f)) (q (w 0x180c2cb88950dc6 0x2aee575854315aa 0x13945798a79154e 0x9d41398ab10942) (w 0x2bd636e8726954f 0x19ba57bc5931542 0x19ba57cc5990b2a 0x10d42088a630c06)))) (q (q (q (w 0x1b7437a84bf112a 0xbbc19c831b15ee 0x8040a280ef151a 0x9d413981cb0376) (w 0x2be40d5852107ce 0x2bcc18d88a695f7 0x180c49e4af395ee 0x2be4579854315aa)) (q (w 0x180c57b854295e7 0x104433a866f0636 0xd5a579c3e715e6 0x21455087250de6) (w 0x7045618a790a8a 0xf9c57d8af3000a 0x6ac5588aa70a42 0x298a553c27504e6))) (q (q (w 0x19c41d485c50a6a 0x1bc418d863700ae 0x1c1444a8aed0e56 0x18dc3394a638dc6) (w 0x2bec5794ac38636 0x1adc0a14af38a42 0x15142a082011542 0x341a08347077e)) (q (w 0x2e0d58aa70016 0x2a8a35bc4a109dd 0x12ec4424aa781e2 0x14d45684afb81de) (w 0x51457d8ab095fb 0x1a0a57dc1ab0402 0x11a42404aff8a1a 0x1adc2cb8ae89603)))))) (q (q (q (q (q (w 0x151a35bcaeb0942 0x1bbc38383571542 0x1adc290843f0e1e 0x3c454a46b795d6) (w 0x7fc55385471542 0x2a3c0a1813f010a 0x2b540f74a9595d6 0x1c9c3648aa1154f)) (q (w 0x51406a86ab0d3e 0x11741da4ae9840a 0x20ac3aa85830712 0xbcc0b94b038fee) (w 0x2bdc39386b5013a 0xbbc19c4b059542 0xd442868b02960f 0x2bac5558b050a8e))) (q (q (w 0x10345058a5901b6 0x4ec35b8aad0a42 0x2ba4037808503fe 0x2a545758a8f04ea) (w 0x1ade0d5827b04e6 0x14d439086c703dd 0x8142a385451542 0x2bac35b8079155e)) (q (w 0x2c5588afb151e 0x198235bc2730356 0x1b1e34386390b46 0x2a563cf87a314f2) (w 0x1f7c3f186c70a81 0x2a5435b8341068e 0x2e55884bb0016 0x19ba35bc6a9022d)))) (q (q (q (w 0x139429086c78822 0x2aae2c98ab4952b 0x2abe2d3822f0c99 0x2b3255ac31b0671) (w 0x10d41d446498c92 0x2ba60248348959b 0x2bee09f80ef1109 0x2e55884c70015)) (q (w 0x2aba558c43d0755 0x1c62581c5a7122a 0x219423e838b0206 0x2962582c4690936) (w 0x2140a280d501ee 0x1e340878b050fd6 0x10d43704b098f96 0x1fac0ed83a90d86))) (q (q (w 0x40388057151e 0x2bec0878b09160a 0xa5c13a84bf098a 0x67c25d87cb1032) (w 0x21943f54b098016 0x4bc0a18719010a 0x234c234810f026e 0x2c3601882049617)) (q (w 0x147c26d81ab1615 0x7438c4b0b8356 0x2c2a587c0170042 0x192a005c00b1612) (w 0x8c45624b098b52 0x80c5478aa6958b 0x1b4c36681cf046e 0x1b3652a86e70dd2))))) (q (q (q (q (w 0x16ac0428a651529 0x12fc2628a5b0e02 0x1a9436d86ed0e42 0xb5c366831f14aa) (w 0x1bd2366c33b067a 0x2b5454081ef0da2 0x80c5758a8f14ae 0xcf436681cf046e)) (q (w 0x1e410446cd94aa 0xd4423d46e783aa 0x164c2cb854108d2 0x2b8455e87f494af) (w 0x18e4343841a94cb 0x2a06234887e8837 0x299420d882b0fee 0x26b40b78167127e))) (q (q (w 0x964103808502e2 0xcf419d825d063a 0xc0457a85aa82cf 0xd041a383bf0a82) (w 0x131c52b81670d9a 0xcec16b8a550976 0x81a0b3c00b067a 0x15da20dc2c903d2)) (q (w 0x7dc164493f8b92 0x8240778ace94af 0x6ac0b34a65828a 0x2a3e18c867282cf) (w 0x1272553c1c315d1 0x147c55ec10f09b6 0x2acc52d4ae1827e 0x171252dc08514aa)))) (q (q (q (w 0xf944d74ae98e5a 0x1b2c0f749af95be 0x96436b853515d7 0x29541018aab0a8a) (w 0x1ad438b4af58676 0xfae1f5809d087e 0x1c2400783bf087d 0x36c254815b0d7e)) (q (w 0x3bc09f83eb02ea 0xc0457a81cb151a 0x2994038807f135e 0xcf419d82ef05ae) (w 0x147c20786e714aa 0x59c005800f8a46 0x19c20b3c00b14b6 0xff426c41758c6e))) (q (q (w 0x173c47d43eb88fe 0x1afe2da88888953 0x6ac0b34709861e 0x172c1c7843082cf) (w 0x1c5e28580ad089a 0x26be57d810f1609 0x26ba439c68710e5 0x7a416449af8356)) (q (w 0x2bee010834a95eb 0x207a582c1ab11e9 0x147c26d8b05156e 0x2143f589af0976) (w 0xc6419e82ef14ca 0x59c00581ab0676 0x80c1198972935f 0x2994164807903d2))))))) (q (q (q (q (q (q (w 0x208418e828d026a 0xcec18c82d7135e 0xa5c0d5833d05de 0x59c3c688190016) (w 0x1c0439285a88017 0x25ce39985c482cf 0x26be34182bf093d 0x1be40f48abf0d3d)) (q (w 0x156c2e483810af2 0x18c43274a6586da 0xf3419e8aa1097e 0x2a3435582ef0e4e) (w 0x15042a281cb03aa 0x10e453287fd0a6a 0xe9c1d58057081a 0x120c23e83510c2e))) (q (q (w 0x3bc3ff87c30f0a 0x29741e64a6581aa 0x2a4a550c0d50d56 0x24f428a8ac109be) (w 0x151413a86030a6a 0x2a840ea86e71532 0xeac02b840d0872 0x29941a88807074e)) (q (w 0x50c0a280ef0906 0x1f0c3c287e7010a 0x299600587fb0ffe 0x174419c831912cd) (w 0x21cc343830d05de 0x1e1c40084c7100a 0x23ec2e8830c9543 0x2b2a55fc8730d0e)))) (q (q (q (w 0x147c13d827304ea 0x2afc40288f591ea 0x2004550851f09b6 0x2ad2550c7850f0e) (w 0x9d436d4ab585ea 0xc7444a4abf84e6 0xcf4565c33b0606 0x2a543808ab5157e)) (q (w 0x2c1631784c3097a 0x2bce13a827315e5 0x7540a18a630289 0x9cc54b8abb0402) (w 0x145425084e504ea 0x1b32531cb0515e6 0x1314531833b063a 0x1ffc3e18785160a))) (q (q (w 0x298e18e833a8d9b 0xbe44a68ac11595 0x1ffc3e1878511aa 0x147c26f8523081e) (w 0x15ca55dc00b0ff6 0xc34560c5cd03e6 0x1ff40778583151a 0x8042998535028a)) (q (w 0xf942a385410396 0x3c13d8a93153a 0x103c26f8abb100a 0x201c366851f0a46) (w 0x1f0c3c388011542 0x29941ce800b0ff6 0x23d63c288f48d9b 0x1e1c40088a3149d))))) (q (q (q (q (w 0x201434387090d0e 0x12ec28f84db11ea 0x23d600587fb0d9a 0x1712532c6870e11) (w 0x1cc418d817515fa 0x225406a80f70d42 0x50c0a287050e02 0x9d413980850872)) (q (w 0x197c32e86009543 0x1ff40778583151a 0x72c1008535028a 0x2a741f285470a82) (w 0x9ec5498aa10fce 0x1ffc3e1878504e2 0x137c2918433081e 0x2a4e40284bb0a3e))) (q (q (w 0x12ec5498a5b001d 0x12ec47a88071576 0x3e00587fb0d9a 0x8400b801d0e5d) (w 0x67c00746cd9002 0xc7e374831e801f 0x172424f86170ae1 0xeaa374c5830712)) (q (w 0x184434148f5810a 0x1ba42b882bf14b7 0xafe1c485c9127e 0xa440818955141d) (w 0x228c33f46e990ca 0x283e31c86870e12 0x2252549c2f30671 0xd541d34a9d9586)))) (q (q (q (w 0x2aee29a85449543 0xafa565c4d70fb1 0xfa432542bf8b06 0x2a7e2348a9e95e7) (w 0x1f62582c5bf0cdd 0x18a2585c44508a2 0x2c4e1668b118b02 0x11f423f83fd06d5)) (q (w 0x2c5e1ec84d8962b 0x2a6a58cc63d0cc5 0x79258dc4bf098a 0x2c76166894312a6) (w 0x8a418685b50cc5 0x2c8625d851e963f 0x147a591c01d154d 0x5c1b54b25898e))) (q (q (w 0x11f423f83fd164f 0x2cae2638a849653 0x2cb627284df0e01 0x2cbe27284df0e09) (w 0x15da598c4350a41 0x29da45bc5cb116e 0x2caa53bc8370042 0x14343f14b338c5e)) (q (w 0x2cde3428888966b 0x1a0a59cc4db0a41 0x19ec41b4b3b8852 0x70c1554b3d8b42) (w 0x167459e42ab838e 0xe0c1c58afa967b 0x2cfe182833895f7 0x192a5a0c46910c9)))))) (q (q (q (q (q (w 0xc0c19e4b438c62 0x2d1e2858496968b 0x248c1f04b498706 0x248e1a7834b038e) (w 0x2d2e22e80910771 0x2d36045845d0771 0xec229cc59f0a71 0x11fa5a7c3b9007a)) (q (w 0x29241564b518206 0xeb45a8834a9493 0xeb65a084690716 0xd325a9c4af0c89) (w 0x4cc3944b5588e2 0x31e11d80c696af 0x13ba2dec5cf0b79 0x147c29184350872))) (q (q (w 0xc14263864f0c62 0x1ffc3e188050356 0x2d6600587e70cd6 0x2d6e2d984d710b9) (w 0xc5e007868b062d 0x2d7613e80ab0199 0x2d7e2e8832d0cf9 0x2c7616683291639)) (q (w 0xc9459b85dd0cf9 0x18e45af8b1f061a 0x1a2c3c3880116b2 0xc5e007800b062e) (w 0x201a2eec32713bd 0xc5e00583171666 0x20144efc6910c4d 0x2c00782cd062e)))) (q (q (q (w 0x198c12389588017 0x1a1431c8329163a 0x16340054317859a 0x3c1668629001e) (w 0xca634586228017 0x2ac258ec4790561 0x1cc0a14ab18102 0x2d66569833a966f)) (q (w 0x150256bc37115ad 0xdaa5b0c3530b4a 0x104c1d24b6387fe 0x2d9e1b883a496cb) (w 0x157a56ccad90a41 0x2b645b4c411081a 0x2dae39585c695b3 0xd0c1a083a50f7d))) (q (q (w 0x33c01b80cc96db 0x9e613c833c96df 0x15825b8c503092d 0x18143274b738b7e) (w 0x15c4464857296eb 0x10a41cc48c98cd6 0xb9c32245678ace 0xd7c0f246798cf2)) (q (w 0x2de60cf8b2496ef 0x29a08ac6bb0229 0xde06680cf006e 0x14ba35dc0a701a1) (w 0x189a5bdc4ff0886 0x1a343134b7d8d26 0xfc20280a696ff 0xfe06480cf047e))))) (q (q (q (q (w 0x19825c0c4270735 0x136c2464b838d2a 0x2e1e2698482970b 0x27b25c4c5ad0cc1) (w 0x2e2e4de803d0c36 0x22025c6c05f0731 0x1744f548818246 0xb1402e815493d7)) (q (w 0x2e462d18540971f 0xe625c9c08d0699 0x2e5624d8499084e 0x47c0ab4b9788e2) (w 0x7925ccc089035e 0x2dda5cdc0490a9a 0x25540f24b7786c2 0x199a5cfc2af173b))) (q (q (w 0x11ac2404ba18b76 0x26d64da883e9747 0x2e962d881dd0aa5 0x2e9e2b882bd0ae5) (w 0x28025d4c5370aa5 0x2ddc2414a0184d6 0xa34509895a9757 0x2eb603381f89427)) (q (w 0x2e9a5d7c1e9058d 0x1aaa5d8c57d0a6e 0xf3451c81110226 0x105c20e4bb38e0a) (w 0x1076234847a882f 0xaba5dac35f08f5 0x4dc4d24bb79756 0x2eee09882c49773)))) (q (q (q (w 0x12f45dec4dd0a3d 0xc0c562833c977f 0x2f0629b861c958b 0x2f0e23d804708f9) (w 0x262a5e2c19f0a45 0x69428f498b833e 0x2f262e88680978f 0x14a25e5c55f0f9d)) (q (w 0x117c2964bcd8366 0x183a5e8c695179f 0xd0c4274bd38c5e 0xe142b84bd5868a) (w 0x19ea5ecc5d517af 0xd0c4724bdb8b92 0x11a444e4bdd868a 0x25c627b8970913b))) (q (q (w 0x2f7e1a283430921 0xf6241803d02a1 0xd041a1806f074d 0x173c27e868097c3) (w 0x8400b833e97c7 0x22be34788ae97cb 0xe9a5f3c30511a9 0x24625f4c3410686)) (q (w 0x78a5f5c3470682 0xd7c3bf4bed848e 0x2fc61b4848097df 0x1a025f9c35f08fd) (w 0x143c3404bf58a02 0xbf419c4bf78b9e 0x2fee31c8b5e97f3 0x2ff624c84270935))))))))) (q (q (q (q (q (q (q (q (w 0xca25ffc1af1195 0x1a145274c018b1a 0x30165ee87c69807 0x301e23e83fd08fd) (w 0x17ea1f5c3eb08f9 0x9ec19d4c098b9a 0x30362df855e9817 0x189a607c4691101)) (q (w 0x16043114c118d2e 0x30562be86229827 0x120a60bc4fb0f85 0x1a343114c1989a2) (w 0x30760d9852e9837 0x126260fc469092d 0x1272610c49700d2 0x30960998c238722))) (q (q (w 0x188a613c4691841 0x16b42a94c298d2e 0x30b6033849a9857 0x30be1a283430919) (w 0x149a618c4db0a4d 0xd7c2a84c3389fe 0x186c32e82ac986b 0x30de08489ed0906)) (q (w 0x127a61cc46914dd 0x184c33243918722 0x12d4258847c9877 0x30f61c683b6896b) (w 0xc1461fc19d0671 0x310e2198b6c9883 0x310a622cbdf0f85 0xd7c2414c4388b2)))) (q (q (q (w 0x2f92624c109188f 0x68419e4be5803a 0x2c662d68b189897 0x1f825f2c7d517c9) (w 0x11b45f947e18126 0x313e27f8528989b 0x305a628c06f02a1 0x1f0a60bc4db091a)) (q (w 0x108c3404c53891a 0xd0c60b4c558842 0xd145e94c17868a 0x184c3304bd3868e) (w 0xfee1fb83fb08f6 0x308262bc5011839 0x40419f4c5988de 0xfee1fc83fa98b7))) (q (q (w 0x1efa62dc10718b5 0x1a1c5fd4c5d9566 0x514468852297f7 0x317e1af83b091a3) (w 0x31861c184450b12 0xce2631c1a511ed 0x2340a84c65834a 0x31a61cc849698cf)) (q (w 0x221262acc550bf9 0xd7c20e4c6b8212 0x31be18c82c898db 0x552638c46f0931) (w 0x4a44694c73820e 0x31d421389a498eb 0x12b423d4c778252 0x31dc5f2846f0932))))) (q (q (q (q (w 0x235459a4c778252 0x12ec26b87df0612 0x27c424c87a708f6 0x154259ac12908d2) (w 0x2cd463b4c798c2e 0x155401d833e966b 0xb1c30c829500ba 0x2fb42a84c778586)) (q (w 0xeea5f6c6170aaa 0x318c3e34c7b88b2 0x1f7c2b184d303f6 0x168c29b86510f9e) (w 0x181c0e585590aaa 0xd1c1a1829b053e 0x3bc328c2fd0976 0xb2c3d3847f08f6))) (q (q (w 0x1f7c17e865298c7 0x136263ec4bb09a6 0x1f8c451867f0cb2 0x136c63e87c711ca) (w 0x168c2418403091a 0x15542a8810703be 0x184c30b846b17da 0xd0c16587a718c6)) (q (w 0x1f0c1a287d50efa 0x3bc49241df966a 0xa0c30c81550aaa 0x1f8c195887d18ee) (w 0xd0c24888e5021e 0x2cd43e181df068a 0x138c51387e2924b 0xd0c49287a7091a)))) (q (q (q (w 0x249659a87c3068a 0x1f1a631cbe90f7d 0x2f544354925924a 0x249459a87c303be) (w 0x2fb4328847a90d7 0x6c40a989d101de 0x19460ef8925052e 0x6d419e827b0e85)) (q (w 0xab40a982ef0332 0x19443d3828d0212 0x318a0efc92503be 0x16c08d833f0126) (w 0x77e435806f03be 0x55a328c1011899 0x2e3a435c125011a 0x16240ef4925824a))) (q (q (w 0x55c0d7874283bf 0x1efc5f4806f0106 0x2cd43e1884f03be 0xb22427c3450686) (w 0xc6419b4b358656 0x158c3e781f70592 0xa7c14181fd0402 0xcfc17e8b8f8536)) (q (w 0x5440778101020e 0x1bc0418743035e 0xd0c0ef87bf17d2 0x213c16587a7068e) (w 0x43c0948c4483bf 0x224a0efc1df109f 0x1a1c3304bd58d2a 0x171a622c6390b5a)))))) (q (q (q (q (q (w 0x2fac3e54c6384b6 0x1f0263ec1df18ef 0x134c23d4c7f85fe 0xb2c52689c09903) (w 0x1f2c63e87a7051a 0x77e1a3834103be 0x1f94526c1b102a5 0x1df408489c10092)) (q (w 0x55a63ec28d03be 0x31fc3d34be197c2 0x246a641c3410596 0x2fac3d38c858212) (w 0x320e64187d50efa 0xc643d389810585 0x55419c80ef0212 0xd7c3df8be900de))) (q (q (w 0x1efc5f0819903be 0x1f2c18281df06be 0x136c2944be19906 0x295e18c8a56990f) (w 0xd0c0778b8f18b5 0xb2c3d382ff068e 0x1f2c1af87bf17d2 0x5445f081df1906)) (q (w 0x20c3a181af00de 0x1f2c1af87bf17d2 0x31da3a1c1df1906 0x14a42198b6d06be) (w 0x305c26981df0362 0x31f25b6c7430fbe 0x2db43d34b8f8596 0x140c6294b6d971e)))) (q (q (q (w 0x136c21683ff17ca 0xd0c527867d0cc2 0x1a1c31c81df068a 0x2e3e19587430fbe) (w 0x1a0c2df85d51795 0x147c19c84db0632 0x133c5f281a505fa 0x18e45c784bb09ae)) (q (w 0x2db43e383470686 0x31da3a1c7430fbe 0x14142858be506ca 0x23943e184690932) (w 0xd141a187430fc6 0x77e5b687c703be 0x77c3d382cb1909 0x77e42787d50efa))) (q (q (w 0x259a3a1c7d702a9 0x13f4254484f8b7e 0x2db612281e28953 0x2ace0ef8ab30eb9) (w 0x7a42df890d1669 0xeca486c5630abe 0x11242de4b8f8122 0x2d522dec68f079e)) (q (w 0x2d5624e8499072a 0x233e10388cf0679 0xeec214805f0735 0x12841e64bcb8762) (w 0x1240f14be187e2 0x2fa62a8824317cb 0x1482223c4471405 0x1cda09ec3a9027a))))) (q (q (q (q (w 0x1db400b801d0042 0x15ae06f856a9407 0x7260bc2e502c5 0x259a629c443089e) (w 0xb741144c5b9146 0x31de33286610496 0x2dc23e4c7c90535 0x305c0c84b7188de)) (q (w 0x31f6183864e982f 0xdfa443c4d1110d 0x6bc0a74c83881a 0xb342c68628990b) (w 0x6ec0de8ae69913 0x322c64487809917 0xab408487571913 0x6e43cb8327061a))) (q (q (w 0x1d5a646c2cd051a 0x32344ad8c890242 0x3224513875692b7 0x11841a889ec991b) (w 0x6ec0df860f0a8a 0x1d5c2c3878d0382 0x256c3cf862f1912 0xb343148c8d0f46)) (q (w 0x3226094849a92b7 0x1204646c4bb11a9 0xab42a68c8f85de 0xb2c14681091382) (w 0x704317860f08c2 0x323c1564c91837e 0x15141a88c8f8212 0x183c2308c910f1a)))) (q (q (q (w 0x7040dd81bf0596 0x1e02648c62f051a 0x32562c48c939916 0x1704370846306f9) (w 0x1bdc3c885610ac6 0x16941ab86ed0b06 0x183c3c68a790a8a 0x140df81bd192a)) (q (w 0x1de40e081bb0012 0x1d5c1ce862f0f2a 0x32443ab8c931922 0x2eec033887c8dc3) (w 0x236430e4067851a 0x79424085490976 0xabc4aa82ef1736 0x1c4c081846d055a))) (q (q (w 0x1b843d1828d00ce 0x1bb438185c680cf 0x282c4d6835706f2 0x29e43c885450b4a) (w 0x1e042c485830f1a 0x6ec00281bd1916 0x268a108c2110382 0x227c38943ad875a)) (q (w 0x322c2348781075a 0xb2c3ab82110f0a 0x19e37081b900ce 0x1b8416582110ead) (w 0xd5c37786b0875b 0x8142a285a5010e 0x1d5c4678a4b04f6 0x6f424184bb0422))))))) (q (q (q (q (q (q (w 0x7040dd8009000a 0xbbc1b0839d0dc2 0xeb44ff878d1492 0x42c1468b410f0a) (w 0x694592400580ce 0x136c34787890013 0x8a449488b113f6 0x163c160856903e6)) (q (w 0x6e44aa89ff1146 0x444ad828d0f2e 0x1b843d180670216 0x322c3ab4067800a) (w 0x143c080670596 0x19e09a82c4800b 0x6e408481211235 0x1d5c108c2cb0f2e))) (q (q (w 0x316c5b98790875b 0x1e0434385830e12 0x1e5c0dc81bd1916 0xeb4002879f0382) (w 0x1c2c56c843e8a93 0x16ac2c187250f22 0x8340e081ab0a42 0x81403f8c8b0f02)) (q (w 0x138c1f781bb037a 0x1e3400785450a86 0xeb42a487a3192a 0x144ad81c10376) (w 0x1e445b985fc801f 0x1e042a185830b46 0x6f464a8c8b0f1a 0x1d5a106c1c10376)))) (q (q (q (w 0x1cf422f820d136e 0x1a5452a827104f6 0x1e24002879f0372 0x1a5410641b9801e) (w 0x322c138878108b2 0x6e4165875714aa 0x3c3c480050f3e 0x3e4f18480800b)) (q (w 0x150a0dcc1f31371 0x6d4067420d8b46 0x220c24743ad88be 0xd7c2a2878c8a93) (w 0x7040dd83bb06a2 0x1e04037800508ba 0x1d5c03f873d1916 0x6ec0de82050422))) (q (q (w 0x6f65908666800b 0xaba0e0c07f0289 0x11a45f942118c36 0x1b8630b88e08d63) (w 0xe92377c5c912cd 0x136c34046f787de 0x189a384c5bf0e07 0x138c337471385a2)) (q (w 0x11b4374473d8c5e 0x1d5e0cd81448dd3 0x1de62b98429072d 0x22923c0c5c91191) (w 0xbbc473478585de 0x1e3630984808f13 0xa623c8c0ef1211 0x1dd40dd879585fa))))) (q (q (q (q (w 0x2852002c1bf000a 0x14c20ddc4d31876 0x138c34e41bf8842 0x103430288e48eeb) (w 0x6ac19e4797952a 0x1e062c087808f3f 0x1e8e2d984530c01 0x220e0da845f0a5d)) (q (w 0xeaa452c4691429 0x77c3ae48c980de 0x1d761668a1283bf 0x28f2377c6870ddd) (w 0x164c5f048cf8d1e 0x1d7e267875e91b3 0x2e5a374c01f0dd1 0xf6c2de49098032))) (q (q (w 0x256e0848a3e8b7b 0x2c0a4dbc1a71815 0xf3c58b49b9845a 0x284e4aa8bb693c7) (w 0x26824a6c3e71299 0x14d448c49a181be 0x1407b8a749233 0x28fe0108b22947b)) (q (w 0x23f64d588fd0ec1 0x812525c1d90539 0x23ea52ac1ed00e2 0x1a3c5e74a758d12) (w 0x16d413f860094f3 0x2c5e21983a89607 0x25e2591c2cd0c4d 0x16fc3514b738356)))) (q (q (q (w 0x119408884908d47 0xdaa5dbc373172f 0x157a5ddc0490a9a 0x2f8629a8bcf86e6) (w 0xe9461dc4611485 0x206c5874c8b891a 0xce418d8abe961f 0x28f415882ef067a)) (q (w 0x140ce814501de 0x324e31c861c9923 0x32562da830f0cd1 0x2a8a64bc4590a4d) (w 0x140a2814301aa 0x326e088848e9933 0x3276093811d0e51 0x1c6e371871b09d9))) (q (q (w 0x124264fc7e3106a 0x226423e4ca186e6 0x329611681da9947 0x2e760848b9d1381) (w 0x148a653c4e31095 0x131c654c43d0346 0x32b626386529957 0x15142a082350b55)) (q (w 0x6fc2954caf8c12 0x32c634288fa837f 0x2e3a13cc1a704f1 0x139c3374b8f86c2) (w 0x6cc0c84cb38c6a 0x32de37f837e996b 0x1427384e91129 0x115422580169973)))))) (q (q (q (q (q (w 0x32f63448aa89977 0x147a65fc6170901 0x24f2660c52107ce 0x144d9493d800a) (w 0x1f3600287cc9367 0x28d2480c0051201 0x1434d4a35800a 0x1a7e002869e8d37)) (q (w 0x1a82355c0050d55 0x1435346a1800a 0x1b6e00286da8d4f 0x1b5a36ec0050db9) (w 0x1435246d7800a 0x1b4e00286d28d4b 0x28e210bc005042d 0x1452c4a39800a))) (q (q (w 0x2a760028a9c94b3 0x2ae244ac0051129 0x1455f4ab9800a 0x2a8e0028aa2957f) (w 0x2bda576c00515d9 0x145d94af7800a 0x1600287c89767 0x158a3e4c6a70db5)) (q (w 0xb3c2c24cc386ee 0x331e0e987fa998b 0x33263fa843d0ea5 0x17ea665c5db0bf5) (w 0x1aba666c2470476 0x7439c46af8d36 0x333e4078021002e 0xe92668c6ab0799)))) (q (q (q (w 0x280a669c43506de 0x4bc24c4cd5899e 0x3ac4d3447188e2 0x2d541cc849c81d7) (w 0x13a41b7848c934f 0x1ae634f86b899af 0x1c1218fc217063d 0x171266cc4e109ba)) (q (w 0xb2c4ff4cdb84ae 0x41c2414cdd820a 0x42c2404cdf86c2 0x338e0e9820899c3) (w 0x16843314ce5810a 0x7a42bc4ce78b36 0x33ae271884499d3 0x15ca676c6a50dd9))) (q (q (w 0x1ac2b84cef8af6 0x33c62cf859d0ae6 0x16740fb89b10af1 0x3943754cf38b3e) (w 0x168452482ad0c3a 0x2143f84cf58b3e 0x33e6673883299ef 0x33ee0ab80df02b1)) (q (w 0x30d62cf859b1869 0x31a6613846918d1 0xb0267ec4d310b9 0x2eb41614cff83f2) (w 0x4d41634bad8582 0x1684234861c9a03 0x34161468d038b3e 0x50a671cce30f6d))))) (q (q (q (q (w 0x7a445e4d078332 0x34262cf859d0ae6 0x32da685c0a70191 0x26241644cb78d56) (w 0x1eda686c5791313 0x74c3db4d0f9286 0x166c2d086609a23 0x154c5f285509a27)) (q (w 0x167c2cd821f1a2b 0x34661b485569a2f 0x3fe07f81050dd5 0x203c34b845f0bed) (w 0x167c2cd859d174e 0x3476230861c9a37 0x136c27d8801091a 0x193c0cc84bb0a52))) (q (q (w 0x9c42cf85a1067a 0x168468e4d1f8c5e 0xc1468f4d1d8b3e 0x20cc347883706da) (w 0x166c22f85f70d2a 0x88c10f82810b3a 0x16742cf8573056a 0x6d409481569a43)) (q (w 0x81c684806f0eda 0x33d2684c3890fe2 0xdb41468d1f05de 0x118453e829a99eb) (w 0x14a426d848d0c1a 0x1edc17f864f0976 0x342440081b319ea 0x15cc67881e91a42)))) (q (q (q (w 0x20cc31782710b3e 0x17dc34788370d2a 0xa042ce859b08be 0x33d61b68223043e) (w 0x15c2684c305066d 0x33d468fc59d0b3e 0x168426d897a99eb 0x3841a54d218b3a)) (q (w 0x345c40d4d23808e 0x349616587b703a6 0x1db409481af02ae 0x81c101806f010a) (w 0xa0413883890fe2 0x7a468f8223043e 0x349e2ce859f0ae6 0x55c69182b70325))) (q (q (w 0x4840d783bb17fe 0x16840de4d23812a 0x9c452381ab0b36 0x1e6c691876d0356) (w 0x87c140845d09c6 0x11742fb86990446 0x349c4008511072e 0x167441b857319e2)) (q (w 0x167c2cd83df07b6 0xa0468d8cf5101e 0x6f668f8223043e 0xc6437783051065) (w 0x6f40d2833b067a 0x6f61388cf5101e 0xcf4177830519f1 0x13ec4414a4784e2)))))))) (q (q (q (q (q (q (q (w 0xa0452381a5101e 0x88c10f81bd0be2 0x9c40058ce299eb 0x13ec60e4ce39036) (w 0x1db40428ce3101e 0x17cc2f8828119ea 0x6f42bd85830fe2 0x30762428223043e)) (q (w 0xa34671c2cb1381 0x72c0e987b719eb 0x4446684d1b8406 0x103c1a9883709ce) (w 0x1a459a848d0922 0x3474496893b0096 0x1edc1b68397051a 0x8240f481d30af2))) (q (q (w 0x167404286e7040e 0x1f542cf859107b6 0x20042c187f104e2 0x6f42bd881b183a) (w 0xa341658b9c9a3b 0x8240e987b71a3f 0xbfc67c4d239036 0x1ae42484cf985de)) (q (w 0x33e414c860d050e 0x1db43ea8d1f0f6e 0x348c03e8d1f1a22 0xdb41cb80110096) (w 0x206c3f8827107b6 0x346a688c76d1002 0x1db4688857903d2 0x167c2ce8c1d1a3a)))) (q (q (q (w 0x206c2c185f104e2 0xcea0dec1bd0af6 0x1eda60ec319034a 0x11a46404d1185fa) (w 0x134c2348bc29a37 0x22a645484989a3b 0x348e41982ff0f6d 0x150a693c5010d05)) (q (w 0x2252694c233046e 0x211c41f4d2b84ba 0x34be27189569a5b 0x34c614282871201) (w 0xcea699c6a1165d 0x14d45b44d358356 0x1564388881b0882 0xd41a883e50d42))) (q (q (w 0x8241d381ed0396 0x2145db892d040e 0xdcc13887d50b36 0x31a201ac1bd104a) (w 0x34de0de83db09f6 0xbfc69cc1d10531 0x2b4435c87b71a77 0x182423282c70596)) (q (w 0x124c24683190c1a 0x6f441287d5108a 0x12ec5f34d3d8eda 0x136c6a0c5291a7f) (w 0x1db40d7845f1a7a 0x484111821f0502 0x20041b980350eda 0x1fc40de88251a6e))))) (q (q (q (q (w 0x117c2fb86951066 0x2dc407859d0b36 0xd6111821f0502 0x2d2c4d18b4d0691) (w 0x13ec23840b78762 0xe2c1b086ea88e3 0xe2c23886eb123e 0x117c01a879b016e)) (q (w 0x203c111821f0502 0xe6c1b083b4816f 0x6f41ed80110122 0x246464887b688e3) (w 0x7b40e58c351036 0x25410382090eda 0x16441a883b900de 0x6f441282710faa))) (q (q (w 0xe6c37582950762 0x1e6e23881bd07b6 0x1e6c04580a91a15 0xd405b81b308e2) (w 0xa041ea880f08be 0x240201ac223043e 0x16444728a0b08ca 0x4c403640b78faa)) (q (w 0x1b5a238c08b0152 0x240435089ad0b86 0x11c41bd86eb01a6 0x73c0ea80b706da) (w 0xd8440d85350a8a 0xa043ea8591186a 0x138c5618223043e 0xd4401a81bd104a)))) (q (q (q (w 0x11b42b58906816f 0x2443b686eb0eea 0x11c404a80c1018a 0x87c140845d076a) (w 0xf6c33585110446 0x2dc01a851307be 0xc6448940b79002 0x239400c80a9108e)) (q (w 0x2dc1b6839b00d2 0x89c400851109c6 0x87c14083df07b6 0x144c0de866b0446) (w 0x251c16440b7806a 0x30619d831911ee 0x31609a82710332 0x4d413881a50181))) (q (q (w 0x2de05b80c1806a 0x7b406a803114b1 0x81c1048143028a 0x34421efc1ab010a) (w 0x7441044471851a 0xb2c03e87b70f37 0x241e3ea876d0d72 0x51410480311765)) (q (w 0x241c0d580851982 0x19bc18c85c1058e 0x1194423810f15a2 0x124c302860908c6) (w 0x20042718373107e 0xd405b87f10182 0x209413887d50b22 0x43c1644035837a)))))) (q (q (q (q (q (w 0x50c23880b78632 0x6ac042833d0676 0x349416340c184e2 0x11c414c87b6920f) (w 0xb1c16482cb0506 0x1db41958121120e 0x30601a88370182 0x167422f868f0bed)) (q (w 0xdcc4da44718b36 0x11c4060880e920f 0x87c1408035106e 0x1abc04340c18446) (w 0x1a0c26d8008810f 0x1a1c41985a10656 0x16742cd845d0bee 0x11c440780c10fe2))) (q (q (w 0x87c1408035106e 0xcac33e40358446 0x19f41388c1c8183 0xd42f8859d0b42) (w 0x1abe2f8803488e3 0x2fd248fc2ef12e9 0x12324a3c59d0632 0x67419d49a38c1a)) (q (w 0x33f46848832936b 0x1abc4a382710b36 0x19ea238c471101e 0x33943db46af8a02) (w 0x9c416782cd0eda 0xd44e285871036 0x271601a85f10c4e 0x8225a5c3191a01)))) (q (q (q (w 0x198c6914b4d810a 0x166c2d088a90596 0x21144f4466385de 0x6ac3b6866309b6) (w 0x168409a89cb101e 0xd42f985f10b36 0xcdc177833b0332 0x198e238883704e2)) (q (w 0x22a624d8b8d02a1 0x33e414d80ef1196 0x186c14687b705a6 0x4d406282c90506) (w 0x17c433183191696 0xf6c111821f0502 0x3164e281bd006a 0x198e13889db066d))) (q (q (w 0x794104858919ed 0xbbc4a18a490396 0xc64331876d066e 0xd4138821f058e) (w 0x4844da876c8cc7 0x9c433182c10632 0x17c40ce8a468cc7 0xd433182cb0eda)) (q (w 0x232e0d2880e8cc7 0x12ec26988d51065 0xcf40cc88cb0a62 0x33e4238883704e2) (w 0x198c3db85f10be6 0xc4433345f3806a 0x354425466389a6 0x1d42b286a10cda))))) (q (q (q (q (w 0xd441b983a703fa 0x1b5c2c485570fe2 0x73418d831d1036 0xcdc0e581d103a6) (w 0x1edc67c82990536 0x166c2c885f1051a 0xd413887d50b3e 0x11c441b81bd104a)) (q (w 0x17cc14180c51002 0x31602e81f8806b 0x11c60fc806b1771 0x26ba2f9c06b1859) (w 0x16842f983990a1a 0x6f401a83db0b3a 0x348448345f388d2 0x6f4412803503d2))) (q (q (w 0x17ce3f885f31002 0xbf40e582b71a1d 0x80c031819505de 0xa040fc81b3066e) (w 0x43c26d866d101e 0x1824650848d11ca 0x87c1b985630aca 0xd40f482710446)) (q (w 0x20943f885f3106e 0x11c440045f3837a 0xd40de82230be6 0x232e0d58a468be7) (w 0x232c40781b31a15 0x24643db8d1f0eda 0xd441af85f11036 0x3141ea83b30772)))) (q (q (q (w 0x4410f828108ba 0x17cc0fc806300d6 0x6f441280350446 0x31636e8732806b) (w 0x2a420dec06b0731 0xb3c31345f38faa 0x26be0e98ad49197 0x1abe2ce85a10d5d)) (q (w 0x26624e2c62f0c99 0x2666113821f0212 0x272e40d88ed1a2d 0x20dc2b68d2f0ed9) (w 0xd419485fb0866 0x237a4edc59b0b3a 0x27a6234861d0506 0x1edc17f89db1002))) (q (q (w 0x167c41985a111da 0x203a4e5c9cb11e6 0x272e31189cb0d2e 0x2f3a4edc1cb053d) (w 0x31a2523c83f0c12 0xd542a24b399672 0x1c143508b8d83aa 0x1a442638832983b)) (q (w 0x2f1c3138697101e 0x20dc34b880f09c6 0x27a2616c6270d16 0x168400587b705fe) (w 0x20cc34b880f0b3e 0x161c40d86270d22 0x27a661688011396 0x127430d89b10731))))))) (q (q (q (q (q (q (w 0xf6c26d81230932 0x11c45a58672986b 0x20044f4876d186a 0x20dc419862f185a) (w 0x1634313868b0d22 0x27a64e582230b02 0x21ba3cac1d30f29 0x2e74159861b0cba)) (q (w 0x42461b83611736 0x255e26d8956973b 0x2cf2346c68d0d5d 0x166c2fe843312ae) (w 0x16744f48621006a 0x1a3440746af9396 0x1db2346c8370d5e 0x1a364f4868d059e))) (q (q (w 0x2002357c35113a9 0xf6c0d588a11672 0x16742fe84330b1a 0xd42cd89e90c42) (w 0x1a344e585810eda 0x1edc67c833c8d1b 0x1d3c13d81a7059a 0x17f4346880f08be)) (q (w 0x188401a859b0b3a 0x1a363b689cb13d2 0x1a324abc0650731 0x155a346c9e9059e) (w 0x341440049cb8396 0x27a602281e293ab 0xa6259cc1e91359 0x17043374b3d850a)))) (q (q (q (w 0x6ac4874c2d89ca 0x1a646908008921f 0x30d634686470a26 0xdcc23184e70919) (w 0xc406a87c898d3 0x5141818059063a 0xcec1048ab50286 0x9ec0d3833d117a)) (q (w 0x10cc22f892d0e9e 0x324604287d50b22 0x2a24672c6a50e41 0xcf41f882310b52) (w 0x18bc2c888d50c9a 0x15741d34cf7956a 0x24041978033143a 0x2a340e582050412))) (q (q (w 0xbbc17f83030f6e 0x51406a80ef19ee 0x1f542c88ab50286 0x33e629d876d010a) (w 0x158a67ec28714b1 0x67467c4d019202 0x1a341ce855b0b1e 0x203c41b8c910bf6)) (q (w 0x166c2ce80350eda 0x34263538abe99f3 0x1a9c1828abf0679 0xeac02b83551a17) (w 0x2143ea8591125a 0x2afc45e4d0f81aa 0xe042bc86fd03d2 0x167c2c8859d090a))))) (q (q (q (q (w 0x8221c0c36d104a 0x2002688c1cf04ea 0x10341c0893d0916 0x342a1c0c59100ae) (w 0xd5449388010226 0x343c1c0893b06a2 0x50c0a280d501de 0x18bc3ea8591156a)) (q (w 0x20942bd881b1a22 0x167401a8c910bf6 0x11021c0c0850b36 0x6741c0470d8e1a) (w 0x203c347883719f2 0x203a1c0c76d186a 0x81a67cc459121e 0x16443538901157e))) (q (q (w 0x2bf406a8add0faa 0x14d40a181451a22 0x2d2e5a5833895bb 0x34143db82d305fe) (w 0x3416346822308e2 0xf5410f8b8f014d 0x34406780a90736 0x1fc3a78d050366)) (q (w 0xf6c55a8add00de 0xf563b68825006a 0x2e3e0f6837b1415 0x1db4407819d07a9) (w 0x20dc2c485831036 0x203c22c868f0bf6 0x16741c087f1186a 0x1d3a1c0c0350b36)))) (q (q (q (w 0x6ac0d3880f08be 0x10cc67c87f087ab 0xd42cd859d0bfa 0x9ec4a3833a986b) (w 0x117c648874f106e 0x166c2ce85fd07aa 0x1c124a3cc35006a 0x148425e84c30826)) (q (w 0x1a844a3880f0a46 0x51402b80d50066 0x24b404283ab0286 0x10cc3ea8591186a) (w 0x166c2ce85fd07aa 0xe063b68381006a 0x148456e807f1635 0x164427187751586))) (q (q (w 0x206c29a8ad90faa 0x17ec2c188250b12 0x1fc42cd859d006a 0xbf45a549478356) (w 0x2c3db82d308e2 0x16242c189471002 0x166c111859d0bf6 0x6ac3438837006a)) (q (w 0x20cc34a880f0fe2 0x88e3b6868d0702 0x14c01683f315d9 0x2ec05e8207028a) (w 0x1284272827b00fe 0x117429185210e9e 0x1f542c882230866 0x203c0d58687106e)))))) (q (q (q (q (q (w 0x1db41c088330d2a 0x12ec61d402d8fe2 0xdcc3ba883f074e 0xc6c549405389c6) (w 0xeac1f685228177 0x2afc1ef42238872 0xf7e3ea8591165a 0xe9c55f83770d6d)) (q (w 0x12041778351067a 0xf7c28f84bb0cce 0x14c40084690176 0x20dc2cd85910b42) (w 0x51406a80ef0d0e 0xb404282230286 0x1a54407876d0356 0x25f2029c3811066))) (q (q (w 0x2a643db86a100aa 0x138c5978a910016 0x1f542c884df09ca 0xf7e40d80d5010a) (w 0x1c0454e8abf14c5 0x148421a893d0c6a 0x206c68883df1586 0x164402988250af6)) (q (w 0x50c34388370faa 0xb40428223028a 0x1a54407876d0356 0x34ca029c3811066) (w 0xeac29080570066 0x14c2fd8433125a 0x50c0a280d50446 0x203c0d5802d010a)))) (q (q (q (w 0x16743438695106e 0xd43ea859b0b22 0xb61c088330eda 0xcf40a2816d0179) (w 0x117c3a788fd04f6 0x17f41ea843308b2 0xd42cd859d005a 0x12ec68940538eda)) (q (w 0xf54029880f0a46 0x167401685fd0866 0x20cc3b680350b36 0x2a9409f402d8702) (w 0xa0c681880080a7 0x1294251860f107e 0xc6c0ba416d8a3e 0xe060f482c082eb))) (q (q (w 0xf564d681fb15a9 0xf7e0a280790d4d 0x1a821f9c32b1a4d 0x1284325447188ca) (w 0x44c35546b78c62 0xbdc326476d8222 0x13ec46949478c66 0xfca54cc13514c7)) (q (w 0x3021f9c59d0b42 0x30641b859d0b42 0x20da552c3e51129 0x2d9256ec4e31a42) (w 0x1b6a58dc351081e 0x210a5a5c31d0636 0xb416583190242 0x1d3c0d0833896cb))))) (q (q (q (q (w 0x17f4673845f05de 0xd42cd859d0d2a 0x210a5b2c83316ca 0x30d601681210596) (w 0xa3416586471331 0x198a4cccb65005a 0x166c11385a1043e 0x89e419880f1332)) (q (w 0x106a331c1010059 0x163a20dc3370632 0x33dc29d897d19d2 0x14a426d88450666) (w 0x2ffc22f83970bf6 0x1bc20d827b0e9e 0x1bac14a866302a2 0x167c2cd83db0b3a))) (q (q (w 0xbfc46a84bb006a 0x1edc0d88121090a 0x106e016868d1332 0x198e14f81cd0f99) (w 0xc740b487d50b22 0x1bae025833d066e 0x3bc5b2c08902a1 0x2a2413d87cd0e9e)) (q (w 0x106c02586eb04ea 0x235431787d50b22 0x1edc0d8812105fe 0xf220dc02d1332) (w 0x235425d841b020e 0x1edc0d8812105fe 0x203c113802d1332 0xf46078800807b)))) (q (w 0x159201ec80f005a 0xfcc407422783d2 0x1d3a01ec03d106e 0x10cc22e8521035a) (w 0x16245ce43f3807a 0x167410f83f30bf6 0xf427180350b36 0x10fc02d0596))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,8389402718),(5,1026920227353051161),(7,8117513229724589768740),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(22,1925272),(26,1925297),(27,62871669684270893737582734),(30,1925216),(31,66800826099900788803485832),(41,999917316923924500),(51,118209849475238),(67,178283313818643190094904737796),(91,97867675459607),(93,8523309088),(96,17181794430),(98,1652879341253935148),(99,52292129844532700460974216),(117,14161494171),(127,1058445428503257222),(138,1801453046631383046),(158,29319919473868721944207383),(179,269902968788186869195566759980),(182,581862951919982545197918134304),(186,8523726907),(220,1071984270167023791),(221,1153060607928795284),(222,1035941177416278183),(223,1153045214430617760),(224,17593863929873),(237,10773348927599370608644),(239,548888),(241,98967590576260),(242,125355869642884),(243,125356406513796),(247,1324114368627269638),(252,126455515504774),(262,130298906689572),(264,950360688592978068),(267,1806001728584532012),(271,77682819021197647006392407),(273,436891499951816712),(275,91816603738182),(288,1153052362061512877),(316,32988368936977),(325,1819486138784964626),(341,103366442524835),(350,1121523314164293729),(351,1148544913472413897),(372,124258908332187),(373,4026794001),(380,8389361723),(390,9335106447525834768546),(393,16912982196),(395,77078356174458872298643618),(399,4649056922773817245740),(404,17114800360),(415,80273342496835),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(427,1459208065542299652),(428,1459221259950268420),(437,1026932878649892996),(446,12027664488512367419398),(447,12027736546106405347334),(448,104465954127911),(456,8191322758109539254407),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(470,8301827550826086908040),(486,15053020595190753755202),(488,923326993851793540),(490,495455339551694897),(491,932334193106534532),(494,986377388634980484),(495,122406174350327866913341446),(496,119860593524899),(501,1135030266031128724),(505,129206643662942),(509,140754468610253),(515,130303671771268),(523,38387453479846891496267846),(526,14765711556),(547,8781650092015966797969),(563,1769964137351897106),(568,14647106653327127003140),(596,1153061709319774415),(602,14698111124),(631,311992929939422362203222278210),(668,15436906723),(676,572017632124526614),(691,1076488417469587590),(693,999887088206897294),(694,16712007833),(706,136904701452472),(724,1639370194458083372),(725,1639378441399271468),(732,9335097462319832735940),(734,9408974512256620175567),(738,1648378493358686254),(739,1648386740299874350),(749,1144045712428351662),(750,127005942497455),(761,71028967185831586624536620),(786,1013430876867526816),(789,140754200109240),(802,1144052860663316666),(804,37782953708079925550268453),(808,125907571515539),(817,32038969460250520578064390),(827,1157563659545469103),(828,1157563659545428159),(838,2040043),(845,1751936540138848260),(846,53332622934041),(847,1769950938648330244),(848,1787965337157812228),(849,1153049059767738449),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(853,1842008532686258180),(854,7748447747163028619411),(855,9932873797),(856,125908511432852),(858,3350797),(859,68726725271643),(860,2435078316766309433348),(861,515044718053547161498277707908),(862,1143998427991883828),(863,1153061709319471277),(864,3350811),(867,572024229194244175),(869,3252519),(870,981902380337037398),(872,3350823),(873,1769972931565568044),(874,1787960941393371154),(875,1783483730447679532),(876,1801471740275482642),(877,1819512527466643500),(878,1842030525603495980),(879,118781463224089148897263634),(880,1044961021792952484),(881,14499618272979467206722),(882,14794766178158820032578),(883,55528558632965),(884,110513268105363),(887,140204712976574),(888,3252549),(889,3318085),(891,490936345016475718),(893,3252551),(894,3318087),(896,14942340130748496445506),(897,1153061708312854623),(898,14610298737421724516418),(899,3219821),(900,1153061705090981983),(901,3318097),(902,262472305868950137102397882384),(905,140754199945369),(906,80273342496875),(907,127008023109777),(908,1026900988382969956),(909,311992929976338370547801489474),(910,900800198816596040),(913,1134987379439861884),(916,1143994578694602878),(919,963850593599782998),(922,1035908187637710950),(923,684627416702812184),(924,1008886589873487968),(926,572025879535558743),(927,8634116662475946819734),(929,68915560935102387431063700),(930,810728206269186100),(939,13745237663752),(942,136901949825159),(943,140754468692168),(950,15089828501747556081668),(954,572010485164728345),(956,574474002033391393989526339718),(957,59380406329364),(959,8449491581455825870908),(960,140204444541154),(962,1153060607592603709),(964,103913848479780),(966,138003474841748),(968,14764515349),(970,6778429490),(971,4685909891720273322016),(973,29140279427077),(975,53330340872217),(977,9445872504003465158832),(980,59380406452277),(992,55529901097013),(994,9335065921724982919302),(996,262463237744553761983627837444),(998,262463237818372264577114210310),(1000,125909182521480),(1003,8412544059460740612233),(1004,1117012568181407864),(1006,1116972980930379896),(1008,1031448023216103557),(1010,887298197302730884),(1047,1116976830361927800),(1055,463922444504809545),(1056,463924093772251215),(1057,104465954152598),(1058,69827377741886),(1059,69825297276990),(1060,463918595274473480),(1061,463922444504735766),(1062,563003286044123168),(1063,1153061709319487599),(1064,1071984270166614182),(1065,486444289120182308),(1066,328780366661992465),(1067,1013432525396541492),(1068,51682885394454),(1069,1153060608667254932),(1070,1153061709319864540),(1071,122060220809369),(1072,1143998428126150782),(1073,1013428127551529110),(1074,115462211281029),(1075,5570469913),(1076,14631198875),(1077,905324690909896839),(1078,60480052568134),(1079,120960373399705),(1080,12950091770787864870978),(1081,140204712886460),(1082,17114521750),(1083,810730404755193908),(1084,140200081932438),(1085,1148505876245692558),(1086,140200082030742),(1087,1040449725517078678),(1088,123709488251033),(1089,1153045214564393105),(1090,14765711508),(1091,123709152665801),(1092,1153061709319864508),(1093,120960038019220),(1094,1153045214430568608),(1095,140202162569366),(1096,1116976830227611700),(1097,1153060608197492924),(1098,262470492037476332793191841836),(1099,103366442524819),(1100,896315842521899142),(1101,55529901023268),(1102,17114521753),(1103,118211594494087),(1104,572010484829126688),(1105,1148546560659128482),(1106,139103322169492),(1107,69825498669118),(1108,4665486586532983400160371099746452),(1109,9445872500154973159629),(1110,1153061707440586912),(1111,140202833739929),(1112,140203706269883),(1113,84122774044758),(1114,12349366422),(1115,8560329695525748785224),(1116,3557179412),(1117,9298019301845659697300),(1118,40135395950617),(1119,69827377766453),(1120,13540387581146570522690),(1121,55529364168724),(1122,6778429460),(1123,1026930671035523092),(1124,75321915809860),(1125,17181909145),(1126,11879587900),(1127,140202833838287),(1128,574464933982412659306904363028),(1129,14899929238),(1130,69827377725500),(1131,136901613223960),(1132,15053034108739421585474),(1133,274854729019115366590001463342),(1134,11073355814),(1135,55529364168754),(1136,1044961022799585444),(1137,108307264643142),(1138,572010484829143110),(1139,81917643235364),(1140,16779067539),(1141,68723033915428),(1142,16712007861),(1143,68725651243059),(1144,14094467165),(1145,16980582632),(1146,43985364615193),(1147,3557163040),(1148,53332622778385),(1149,1153061709319880926),(1150,109961364504585),(1151,1144051210120052760),(1152,262474420603587145679784525828),(1153,8191336257911761584270),(1154,55528894365734),(1155,463922444504735782),(1156,1035946125218201747),(1157,40134322102292),(1158,77077212210567736413929542),(1159,68725986951193),(1160,68727664902197),(1161,67103426624814250410000526),(1162,67627213692964),(1163,101167217803412),(1164,56631627382837),(1165,8633904988344181506196),(1166,137454121795771),(1167,12683968537),(1168,9445872513899875238061),(1169,626461136084909589234153734276),(1170,828760198239912071),(1171,14430011540),(1172,1148555905367113890),(1173,68723033899040),(1174,43985364631577),(1175,11878760480),(1176,29139205824520),(1177,83015275585544),(1178,114905475416096),(1179,490947889351409672),(1180,17593863946257),(1181,40136872591385),(1182,38387896255756103330676780),(1183,1148545463832068262),(1184,563017029805252677),(1185,103366442524836),(1186,579425762190514891892708401302),(1187,68726724976693),(1188,136901345706132),(1189,436899746289025041),(1190,68726255394893),(1191,88512363921416),(1192,141303955308668),(1193,136901815607429),(1194,828761849185280148),(1195,1035941177416278159),(1196,136901815607460),(1197,8117382633035467374724),(1198,69825297104947),(1199,83019436843078),(1200,1148555359906652350),(1201,140203706245310),(1202,81915763957782),(1203,1153061709319880894),(1204,238708374114467845),(1205,328780366661976069),(1206,14093623317),(1207,125908846542981),(1208,8302025743298712887456),(1209,1837529677708247086),(1210,4026925081),(1211,1044961022799282309),(1212,40134322102294),(1213,140204511707358),(1214,55528894283784),(1215,563000534983155732),(1216,98410317651988),(1217,8389001241),(1218,563000534983155737),(1219,68725986730009),(1220,7342659923133277651031),(1221,53329870921750),(1222,572010484829044787),(1223,572010485164728352),(1224,436900845800652817),(1225,53331213328409),(1226,136901949800601),(1227,636376442466221238246942605344),(1229,77077654905419305472770198),(1230,495452589698629654),(1231,7674638264415596716168),(1232,118210788761747),(1233,51682885550131),(1234,14430027926),(1235,549710364806472495737670254724),(1236,125908847050957),(1237,109960826658825),(1238,60480052568102),(1239,59380540940341),(1240,109413756452999),(1241,314470321470415540720478142508),(1242,4161142809),(1243,4160954385),(1244,68726255132717),(1245,8486452634593711538310),(1246,6789217068524942598277),(1247,131398552305702),(1248,828761849185206425),(1249,9445872500153832251552),(1250,69827377856572),(1251,69827377872990),(1252,1153045214564835488),(1253,1062975421309026341),(1254,1153045214095073440),(1255,101167015452695),(1256,828750302635278469),(1257,115458654150789),(1258,15772065878),(1259,136904701681848),(1260,846777897163571353),(1261,90713736257556),(1262,1071953480082833553),(1263,16980582584),(1264,1153060608667295932),(1265,138553499295951),(1266,846777897163235461),(1267,1153060609606852796),(1268,98967590576277),(1269,1044962122310688903),(1270,115461875736729),(1271,1022418282630906004),(1272,118210654806169),(1273,69827377856604),(1274,127008962560166),(1275,43985364615185),(1276,495452589698654246),(1277,633902378359342955309231784070),(1278,138551150108844),(1279,8449437547608159715461),(1280,131403989008559),(1281,981897982155882520),(1282,626473528607488225424522363030),(1283,1148541614467727510),(1284,77077654905420954740211862),(1285,56631627399206),(1286,463926292795432998),(1287,9408979016955356160162),(1288,1040455222471213192),(1289,8117472717124522098836),(1290,139103322128532),(1291,1044961022799618249),(1292,1071984270167023814),(1293,101165808427156),(1294,69827377872958),(1295,1040455222470705287),(1296,9445881505702812680354),(1297,138553900974141),(1298,138551887462461),(1299,17114243225),(1300,1130533264211607716),(1301,77380587570812985120686244),(1302,77380661348778229326250146),(1303,15302172813),(1304,136904298799288),(1305,9932791877),(1306,2048766033420227578026672261546020),(1307,8486403092793753395252),(1308,119989355976491107170304004),(1309,1153045214564942031),(1310,1823994134646661126),(1311,8634058124478226407589),(1312,810732055700734004),(1313,120960373129285),(1314,9261305965378909757502),(1315,495452590168531017),(1316,846777897163571333),(1317,454892702778163205),(1318,1013411081497002132),(1319,1153061709319749822),(1320,7674638256168252833801),(1321,17593863831557),(1322,56627264954375),(1323,1040429380524892223),(1324,3173137230899041058820),(1325,1148548762098712766),(1326,69825498669088),(1327,1153060607593251003),(1328,108313439215748),(1329,15101255830),(1330,140204712566957),(1331,1026932878649893029),(1332,9261233914380867854398),(1333,14899929298),(1334,2089175),(1335,139102315454665),(1336,1117015317564457080),(1337,1139547059596632184),(1338,1148557009174143198),(1339,1144034165945630846),(1340,9408852909568585629841),(1341,16912310332),(1342,14765670421),(1343,8389484636),(1344,127008023060630),(1345,68725651243067),(1346,8389607516),(1347,1117010915222388856),(1348,69827176046639),(1349,81915763957768),(1350,103366241058964),(1351,105011884277854),(1352,37480722203628425615786028),(1353,4161232928),(1354,572024229395554336),(1355,37480722203628425615786033),(1356,1843415),(1357,262470492148165809933201719312),(1358,2576128491365168170659189658861612),(1359,127008492937417),(1360,454903699236519941),(1361,2804229396311583113222),(1362,2150158271677774283444292021501996),(1363,108312969494662),(1364,140754603188446),(1365,7181475876),(1366,1761375),(1367,563017030409003053),(1368,436889300592959505),(1369,598083),(1370,69827377455136),(1371,140204712902846),(1372,32038858743756181790359570),(1373,56631627382820),(1374,118210788319255),(1375,222108462825521),(1376,127558852821167),(1377,8523595835),(1378,68725651120160),(1379,8781713155605359304880),(1380,9408902454111484059824),(1381,9335169515515287289976),(1382,436892599463755784),(1383,103366240927781),(1384,56631425687559),(1385,56631627227183),(1386,59380540940324),(1387,463924644064911433),(1388,463924644199129120),(1389,980480551227314684194674253890),(1390,129199126601815),(1391,1459210814321369092),(1392,64987068151839250660401172),(1393,9445881511203122577584),(1394,59380540940356),(1395,40134724845593),(1396,1783486482179801134),(1397,1787985130246430726),(1398,2150158270771006118223683948429316),(1399,118210252128422),(1400,77380587498732848476881044),(1401,563017029805285453),(1402,104465551245351),(1403,37480722140567033904218156),(1404,8523702366),(1405,579421832775745762476176982148),(1406,56631627014151),(1407,1148555359906619582),(1408,120960709066900),(1409,9445872504002324045969),(1410,131400163344478),(1411,12684083232),(1412,110016861820443818581393452),(1413,1117012568382709880),(1414,20892130279429),(1415,1026940575633997924),(1416,16711999672),(1417,16711999669),(1418,1026936177184374916),(1419,114903864623112),(1420,1153060608197230779),(1421,108308271325257),(1422,8154348193072454975652),(1423,633901773896631307477961785506),(1424,121502545199136),(1425,17181909173),(1426,68725987065888),(1427,70730573144651400432124101),(1428,70730573144653599589597332),(1429,8389607521),(1430,122408425186410819356295234),(1431,119688342092277903713206338),(1432,436900846203641888),(1433,8523849825),(1434,140199679279254),(1435,328780366661992455),(1436,91816603738213),(1437,9408965499558397796542),(1438,32989308690468),(1439,8389115936),(1440,118210990350469),(1441,68726725247067),(1442,68722698330144),(1443,118211594543302),(1444,118211594543305),(1445,1819524075560099884),(1446,40135395934233),(1447,1044949476249747589),(1448,115461875736723),(1449,1144052860663341242),(1450,8523395679379461947524),(1451,9371914346387263750270),(1452,463926291117498400),(1453,140754603188429),(1454,936844940499099788),(1455,140754603163823),(1456,563005485335814217),(1457,1067478469435760772),(1458,5903647236803349586055),(1459,463914747386470468),(1460,56631426162767),(1461,1765480330611507246),(1462,98967120617604),(1463,7674638256168252850309),(1464,140202431144134),(1465,53331213099030),(1466,68725651431484),(1467,110514140446885),(1468,68725987065881),(1469,1153045213558153376),(1470,139104932864184),(1471,140204444491960),(1472,1035950524204638342),(1473,1139548160517742812),(1474,122601385640006),(1475,139103322013844),(1476,1153060609606852828),(1477,6789217058628868055173),(1478,55531914469381),(1479,56631627538439),(1480,130298906689604),(1481,63778253305456582278062212),(1482,8486470663288422318214),(1483,47833453633555),(1484,101165338599559),(1485,128106326491301),(1487,8412544059460740612228),(1488,9335178527112722612397),(1489,120960977502356),(1490,1044961022799421613),(1491,9187550532977523703905),(1492,1062977070912282788),(1493,990902430484177044),(1494,1035932380249342126),(1495,104465953898535),(1496,1121527164602982497),(1497,17614177713508382658974751463701684228),(1498,125908847050953),(1499,463918595274121235),(1500,14430027911),(1501,1049450876786745509),(1502,436899747497435168),(1503,563003285842878496),(1504,1126026915805282482),(1505,14765670533),(1506,53332488618009),(1507,6510329948),(1508,1153061707239112879),(1509,72241878047169870420320452),(1510,1013431976714698897),(1511,495452590436966473),(1512,9335065933273747423377),(1513,69827377520690),(1514,1139536614907412668),(1515,8781695141208057831625),(1516,9408884439714182586569),(1517,1153061709118496990),(1518,69825498636355),(1519,5839020054),(1520,495452590638293065),(1521,1153061707440578750),(1522,108313976340645),(1523,8523849820),(1524,71335183677961894706446501),(1525,6778544181),(1526,8560320690527531335812),(1527,8449514099453962723388),(1528,1031445275040972933),(1529,125908175888532),(1530,1153061708313141438),(1531,140754602811582),(1532,4161183776),(1533,17114833071),(1534,118211594543254),(1535,905307647808536721),(1536,17114800329),(1537,1148557009912316094),(1538,123153825849411),(1539,14094540948),(1540,8707908164912011411631),(1541,4161011729),(1542,131398552535110),(1543,15101255833),(1544,16711950520),(1545,17181909223),(1546,140754200355045),(1547,67103426629303556386209934),(1548,123708817047700),(1549,140204444549345),(1550,17614319710183555543598514464727646214),(1551,14899929286),(1552,122060220809351),(1553,999917328668999815),(1554,122060220784775),(1555,14899929223),(1556,16712007905),(1557,1139538264443338916),(1558,572024229798355023),(1559,6308945987),(1560,1153045214430625887),(1561,1153045214430625999),(1562,15772139701),(1563,9482765972356923302041),(1564,139102650998985),(1565,120956211847237),(1566,8560329692229227577479),(1567,4161241113),(1568,8389115929),(1569,15101206595),(1570,140204712960220),(1571,125908846977172),(1572,1031445274437263513),(1573,4026925073),(1574,125907571474579),(1575,1013430876397756576),(1576,720660063086346249),(1577,8634089656273023344775),(1578,77380661366800326631866544),(1579,1153061707440586897),(1580,122060489285767),(1581,77380661434355422365843618),(1582,13422321689),(1583,1044961021591625926),(1584,125908511482057),(1585,1648386740299874343),(1586,6510067772),(1587,7416311777694326096007),(1588,572013783632502857),(1589,120960708944025),(1590,125908847091913),(1591,97867676172351),(1592,122060489285782),(1593,828746454143139973),(1594,14899929241),(1595,633901773896631326170330546338),(1596,1062977070777917636),(1597,1044958822098567304),(1598,563017029805056045),(1599,68726255288373),(1600,139103322128580),(1601,12027736547755672788998),(1602,6789090952341408063624),(1603,1013430876397371487),(1604,118211594469529),(1605,66496380738436621734060102),(1606,121504558719036),(1607,519994060654237900811665399933),(1609,1148557008368713906),(1610,1153060607593193645),(1611,1153045214564942025),(1612,22972247214590536647245830),(1613,423386199231766547),(1614,9371914347487110922366),(1615,76771438557433324471173196),(1616,463918595878494230),(1617,8117513257767505510534),(1618,10773348927599706152964),(1619,4685936918815998287894),(1620,53332488560657),(1621,68725986893841),(1622,68726725287996),(1623,13429788187545255379012),(1624,1148557009912447198),(1625,69826371084375),(1626,8302034716959037333646),(1627,252563344724350999821138575364),(1628,2576128491667288936085707345477676),(1629,8634089656273022886021),(1630,140204712927454),(1631,124809335308436),(1632,53332622811168),(1633,463924642588180487),(1634,136904701452441),(1635,1026938368556441637),(1636,9298059812248247607377),(1637,628944875140655635248625090734),(1638,1071984268623061157),(1639,1008926177124515936),(1640,262470492037476332790507159556),(1641,436896997912944708),(1642,9335047910078071111704),(1643,572004986935435337),(1644,119687567288493311217205314),(1645,1648378493358686257),(1646,1031423832416788613),(1647,120959769190533),(1648,990907379897245829),(1649,99517749035161),(1650,1643872141999194156),(1652,1071983720075411495),(1653,572025878663061566),(1654,1463728156904374316),(1655,1071983720276967590),(1656,129208187412615),(1657,1058472918374563975),(1658,12148048025),(1661,828750302635253896),(1662,25994340330651076257693700),(1663,8486358059002610696326),(1664,2150190463256435275273236170031108),(1667,88512363937800),(1668,32038969451241120420904964),(1670,589329282504707858800415850583),(1672,6778363912),(1674,8707908163813707776172),(1675,129208187396276),(1676,1062975421308764293),(1677,139103322169540),(1678,139103322169477),(1679,125356473524356),(1684,55531914371117),(1685,2251609936497372893390938420232236),(1686,4685936917166730846270),(1688,262474420603564631530274086916),(1690,53330475089945),(1692,32988906012677),(1693,68723033915397),(1695,14832099453),(1696,8302034746646522224765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732981,get4 s2732981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc20dc7d7029d 0x20942b88cf30af6 0x211c472883f06da 0x16740908c350632) (w 0xf441b84e30b3e 0x3fe146802d0596 0x6bc290843d0e9d 0x87c3f880ff0332)) (q (w 0x138c289802d0d32 0x87e346803d106e 0x14843f8819901fd 0x87c2fe843307e6) (w 0x138c01a859b0b3a 0x21a07fc03d106e 0xa7c10482870066 0x6b419883330532))) (q (q (w 0xf401681390faa 0xcf413a8af6843f 0x2b0c18e821f05fa 0x2b541f78b8f073a) (w 0x162440d891903a6 0xfcc2fd8583104a 0x166c2ce803509c6 0xbec2f9421f807a)) (q (w 0x257445388410532 0x2b541f7821f108e 0x209440d81d31232 0xfcc2fd85830b12) (w 0x138c01a859b0b3a 0x69401e421f807a 0x118c41f893c8663 0xcf413a88950c6a)))) (q (q (q (w 0x1484660843505fa 0x1f542c8831d0662 0x1fc401e84e31586 0x3fc3db8647043e) (w 0xe842a245f3906e 0x7a440d897d03a6 0x20942b885790af6 0x239441f860306da)) (q (w 0x167c2ce88470ce6 0x1fc42f9803d09c6 0x1edc41b8647043e 0x2441940ff81fe) (w 0xf441b84e301fe 0x87e13d88f681ff 0xb40cc81af0e9e 0x17ce30185608743))) (q (q (w 0xa1c42c80330d71 0x74c48c8299053e 0x1624412881b171e 0x16741f985fb0b06) (w 0x4e401a87d50b36 0xd601e8add005a 0x268c42c83750d71 0x1f0414c8355050e)) (q (w 0xb409c87d503a6 0x1ae21f9c03d15ba 0x7b430684651a72 0x1f5441f884b120e) (w 0xf456e802d0272 0x15c467883968b37 0x206c2cd88250af6 0xbfc01a87f107e6))))) (q (q (q (q (w 0x3042cf86871066 0x167451387b70cd6 0x3fc016848507b6 0x3060d28522806b) (w 0x158207fc3190e05 0xce21f9c25904ba 0xd44ea43318662 0x80c1418af48b37)) (q (w 0x186c454459f8532 0x4a41ed81e90592 0xb21edc0ef005a 0xf32346c0ef18a2) (w 0x14846608435097e 0x1a3410383330a3e 0xb409487d507b6 0xe8418c80351002))) (q (q (w 0x1edc01e8ac30dba 0x1fc42c8831d0b36 0x182c0f68cc28743 0x1fc41d0829b0f9a) (w 0x345c2bd8589104a 0x16440e981cd1036 0xc742cd87b70faa 0x5b421f43a1906e)) (q (w 0x1b74385893d079a 0x2afc54a85211982 0x182c199827b04ea 0xe8414c859f0c0e) (w 0x164441b8ac3063a 0x200401681290faa 0x1edc01e8319006a 0x16742d08aff0b36)))) (q (q (q (w 0xcc418c80351002 0xcc60fd829882db 0x31ac1d0c4bb178d 0xf401a8801005a) (w 0xf60b682fd0f6e 0x302a0b6c4330765 0x136c63a43db835a 0xb401a88010b23)) (q (w 0x1940c8402d807a 0x1c40898140806b 0x1961808b4a807b 0x12422cdc5011979) (w 0x16763b686ab06f6 0x167e031826503f1 0x1b6430745a1832a 0x282c20a85c68d1b))) (q (q (w 0xf342738ac28db3 0x1296252860e8dd7 0x14c2381c415138d 0x320c246474f8366) (w 0x1f562808a788f6f 0x1404195868f0d01 0x1bba400c5c90fe3 0x169c326480f8656)) (q (w 0x82412981ee9037 0x1641024825840a 0x20f41468b349067 0x2106319864c906f) (w 0x26661028ca5040d 0x1ef24d1c87d0f79 0x27563dd87af0b36 0xa2a53cc2fd053d)))))) (q (q (q (q (q (w 0x75c14f428b8d4e 0xc0c40d4add85f6 0x2bde0fd89ac9037 0x160c57fc4590761) (w 0x30d60468722973b 0x1b5a628c2f51081 0xb45024aeb95d6 0x320e0fb8574940b)) (q (w 0x32463168a8f0585 0x822586c0271619 0x1dc2013c0270062 0x165c3074cbd8596) (w 0x160c49f4cc38b32 0x339e3648824927f 0x33c60e682fb053d 0x822679c6350799))) (q (q (w 0x2a40364cf78462 0x18dc16b867299f3 0x15ec2e48a1885af 0x20242cd88208c6f) (w 0x16b42c485589a07 0x2cf617b8b3c9a0b 0xdcc1e686d103dd 0x141c1f046d186de)) (q (w 0x1ec462287ba9a17 0xa1455f4d0f8f7a 0x345e3438aa89a27 0x28aa690c06303f1) (w 0x16b444982ef13b6 0x20ce02888329a47 0x124402a804d0409 0x1045b648339066)))) (q (q (q (w 0x1aaa692c55716db 0x172433e4d27850e 0x14dc2e48cee9a5f 0xdd403a83a699df) (w 0x283e50788349a67 0x82269bc6950f5d 0x2740b94d39846a 0xb43cc8a0e82e7)) (q (w 0x34f65138764941f 0x154253ac5d714e9 0x16ec0f14d438af6 0x5bc0b483389a8b) (w 0x350e29b8d4282df 0x1cfa114c02d0451 0xb44a2473f805a 0x246e016891a928b))) (q (q (w 0xc32451c02d1145 0xb4516430d805a 0x28260168a08945b 0x5a4cdc02d1335) (w 0xb400e4017805a 0x860168020803b 0x2ca258fc02d163d 0xb45934b29805a)) (q (w 0xc5e0168316964f 0x31da57dc02d15f5 0xb462d4c77805a 0x314e0168c5298b7) (w 0x28fa65dc02d1975 0x29fc418402d805a 0x77c06a86b8947f 0x46608c87229a8f))))) (q (q (q (q (w 0x20526a4cbaf0409 0x1d1269ec7af1a7a 0x17344ee4d4b802e 0x3536010872293bb) (w 0x5c010801d0e69 0x8400e8d4a9a9f 0x354602683a89a97 0x13b61de83c109d9)) (q (w 0xc345e4c32d1791 0x305e60b81949aa7 0xa62058c11f0162 0xf941e64d558c0e) (w 0x5c00e8d4c9aaf 0xbc417d86da9a9b 0x356e6aa864e9ab3 0x35760e381c3055d))) (q (q (w 0x354e3438d5310e5 0x8a26afc2f50671 0x5b26b0c3270642 0x5b60a2852100de) (w 0x358e283850f199d 0x359609581310e71 0xcda6b3c2350531 0x14b26b4c67119b6)) (q (w 0xcda6b5c6950892 0xf9c1d24d6d9512 0x29360908a4c87cf 0x21b23bcc7790ae9) (w 0xe743d98d6f946e 0x35ce4178a089ae3 0x14c26bac5cd0ae5 0x13fc3ec4d7788be)))) (q (q (q (w 0x35ee27f8d6a9af3 0x2e226bec5070fb1 0x136c41f4d7f8d2a 0x360e0ce813e9b03) (w 0xd26c2c5a71971 0x69c42a403580d2 0x16bc1ae855890ab 0x35f62878d7c9b0f)) (q (w 0x362626684d51a95 0x4626b6c31d1ad9 0x107c1cd4119823e 0x33426c5c3b70776) (w 0x26c41a54d8d86ea 0x339667285a89b1f 0x1f626c8c4e3107d 0xc9c1644d938892))) (q (q (w 0x365e22985309b2b 0x366608d81250e39 0x366e1bd837919a1 0x1f626cec19d0289) (w 0x15e26cfc4cd09aa 0xcb44b34da1872e 0xa414f4da38bae 0x138c554883a8053)) (q (w 0x2c145d34da589b6 0x27de21e89f69b4f 0x36a62c08587102d 0x18e433e842d149d) (w 0x24e60d489389b57 0x2e9a0d4c1a90381 0x1e143bd41c18b7e 0x172c2bb4785853e))))))) (q (q (q (q (q (q (w 0x36be12280cc9b5b 0x15526d8c5cb0bfd 0x15526a2c5511a8a 0x21a21b1c36303c2) (w 0x36ce0ca818f09ea 0x1d5a6dac04503cd 0x7438e4db780fe 0x36b26dcc021002e)) (q (w 0xd742dc4dad870a 0x36c62228db08b73 0x36ee2e485cb14ed 0x2b0433485b50451) (w 0x36f633286110c7a 0x1fca6dfc3250451 0x267a6e0c5810b06 0x172c5eb499f84fa))) (q (q (w 0x370e12f85f897af 0x17fa6e2c5b314ed 0x3584164826704be 0x174462d4dc78452) (w 0x372e2e985f69b93 0x2aa26e1c2671b85 0x8ec2a94dcd9afa 0xa146804dcf9a2a)) (q (w 0x26ca680c60b050e 0x3746339866f0636 0x8a26e9c8fd074d 0x3756308863d1582) (w 0x2ea26ebc12102a1 0x18b46d34ba98af6 0x136c5544da78c22 0x376e2218c329bb3)))) (q (q (q (w 0x55a6eecd610e7d 0x286a6efc2cf0242 0x358c5544de1859e 0x379602b8d469bc7) (w 0x215a6f3c0710285 0x1a9a4e1c52b1386 0x36244e14de98222 0x6ac48549c396f6)) (q (w 0x37ae2838d4e96f7 0xc426f6c2851129 0x7cc6ca42dd85ba 0x37c612185569bdf) (w 0xa622ebc5d70371 0x2243ee4df3839a 0x2bc1368da09beb 0x10c53040af8166))) (q (q (w 0x9b61468cdc8087 0x36b2530c5891b0d 0x1a242544cdd8b06 0x1e8e34a87a28953) (w 0x2f5a3eac1b30fa9 0x77c0434bd78b06 0x1ae60ef86b8810f 0x378a65bc343196d)) (q (w 0x357448d4d878b36 0x2c600c80b09b5b 0x2ba6cdc3431b35 0x185464840af84ca) (w 0x1b461ba86d084cb 0x2c249ecaf91279 0xd0c36840b187b2 0x1b460ce890a8687))))) (q (q (q (q (w 0x29d65278a7518ed 0xcb4648c325163d 0x149a196c6390f1e 0x15c26f1c4f5099a) (w 0x162c4104df7883e 0x2f2c2fb4df98fee 0x37ee30a82c89797 0xa026bcc4f51af1)) (q (w 0x36c41208281888e 0x2341dc4dfd870a 0x368c64886ee9bff 0x111a648c6870c72) (w 0xbb2223c50f0baa 0x12c3ee4da382c2 0x50c03783b49c03 0x17441f08a2c876b))) (q (q (w 0x1a1634288fb0b9e 0xa3413689551ae5 0x106a6b9c79d0596 0x106e165828d0242) (w 0x13546cf8d791391 0x14ac2298d7889ab 0x13560d884d50a62 0x26742b280550d71)) (q (w 0x380e3488c129b3f 0x381626684f50a55 0xb0a627c443189d 0x2fa45d44e078c32) (w 0xc6433a4be98a6e 0x15dc30c85bf0592 0x123c1b6810f0aea 0x1ae2704c4e311ca)))) (q (q (q (w 0x138c472848f00ae 0x383609887289c17 0x297e1868a5f0451 0x7243d285c90ae5) (w 0x5c1a74e0f838a 0x1992708c01d0042 0x231440e4e138c22 0x160c3118e158f72)) (q (w 0x385c3488e149c2f 0x2dec46387aa9c2b 0x385e5bd87f2918f 0x1b4470cc6230fe5) (w 0x1a4434a88109c37 0x1e12463c8c71c36 0x1a54269878583a6 0x1ee440e8b7b1022))) (q (q (w 0x385446385811b82 0x1d6c4628766918f 0x231441048c7918e 0xa76143829c9b83) (w 0x34d43538cf11695 0x385603c8071053a 0x4fa70dcb4b0675 0x7640024e1d8222)) (q (w 0xc7456ecadd053e 0x2d2c19c4e1f8672 0x388e48587f29c43 0x3862712c6930c45) (w 0x1eaa70cc7e90d26 0x38145874e2796f6 0x66429881bf07f6 0xfec42b4e0589a6)))))) (q (q (q (q (q (w 0x134c0cc85310a56 0x38a602781ee87f7 0x15fc1af85ad0aa1 0x6ac7118e2b8a6e) (w 0x35140228b869c47 0x14dc2bf835f11c2 0x16b45f48bd49c5b 0x43c51c4e2f8af6)) (q (w 0x38ce22585289c63 0x204471686d10fe5 0x231e4638e031c46 0x231e4638e030edd) (w 0x1cea67cc08b19f1 0x17342ff4e238346 0x38d602284829c5b 0x377271bc36912ee))) (q (q (w 0x36ec2c182411c1e 0x38e447d87f69c73 0x10cc26784d71b76 0x1dd428f852309b6) (w 0x2afc70d4e398976 0xcf4100829e9c37 0x2f5c2d983e09c77 0x19a470985831b7a)) (q (w 0x99271ec6650c76 0x38f43fb4e3f89c6 0xbbc33286391c7e 0x2140878e391c76) (w 0x377271cc145027e 0x1d04087845d1606 0x160c3bb81a9027e 0x242c71c87ab1c72)))) (q (q (q (w 0x18e4490885c9c73 0x187c1698e389243 0x7cc4ee4e39918e 0x38e60d58e3893bb) (w 0x136c16188690325 0x21a609f851f021e 0x1a0c0f385691a89 0x93c53b8017005a)) (q (w 0x240c05f80c3015a 0x21a470382c7036e 0x136c09f810f0a26 0x2fe43de40bf8a3e) (w 0x1cfa061c3190656 0x133c27180c3017e 0x195432c851f09ae 0x43c16984bb0cba))) (q (q (w 0x1c6205fc61f027e 0x2afa061c7450ef6 0xce469a86a705e2 0x38fc4d188350fc6) (w 0xbc619583190c2a 0x168c2dd8bc30185 0x1ef43538e208187 0x1a1c14d87b50f4e)) (q (w 0x7dc061866705de 0xa0c30a861b052a 0x30e11582c3058e 0xbc42da8b070ccd) (w 0x2fc6ee80c30632 0x51403c803d1c72 0x4fc08788b50222 0x2fe463861f05a6))))) (q (q (q (q (w 0x33e2061c7970a41 0x32da178c1f7071a 0x6ac05f4569882a 0x2ea40e98766817f) (w 0x199c1778243053e 0x104454e45bb8b6a 0xcec453867504e6 0x12ec2dd873f0632)) (q (w 0x38fc28f85211982 0x1dac0ef877309c6 0x2c8449045bb99e2 0x1bbc5ed88a309b6) (w 0x1a1c3ac86598c72 0x16ee0d285bb0e7f 0x118c42384151a55 0x330424784930a92))) (q (q (w 0x1dca3bdc4e31586 0x1dac0ef877b0e7e 0x33c42dd810f034a 0x2fc30f875b05a6) (w 0x116c3a740bf918e 0x20543fb875509a6 0x51417e8e3a8b77 0x1d3e34388148e7f)) (q (w 0x34dc4e1477b8d2a 0x51403f87410366 0x1cfc3d7890b0f56 0x377239fc19d017e) (w 0x104c65b4869916a 0x183414388590922 0x231e056819490b3 0x15fc470490389fe)))) (q (q (q (w 0x38bc3b349a38a6e 0x1d94269829f03a6 0xbf439f875b017e 0x2b2a05fc73f0eb6) (w 0x10d45d9473f899e 0x360c05b83389387 0x141c6a54acb833a 0xbf44c08aca960f)) (q (w 0x15dc42889889303 0x211c33783190b7e 0x21462718e090c0a 0x1b6a4c4c3930039) (w 0x226a565c2f30602 0x7660ec8a4b06aa 0x16cc53786131705 0x1a242808a749137))) (q (q (w 0x68439d4a6f8c72 0xa1414d4a7597a2 0x29be2698a6e97f3 0xa7c67cc22d0679) (w 0x2c146864d2b85f6 0x2a3c30886150c5a 0x6cc5e84a8f8c5a 0x214e0e98852960b)) (q (w 0xd22703c27b0411 0xd941f0801d0042 0xd342404e0986d2 0x7400b8b270042) (w 0x3e405f4b2787c2 0x38ee0d583389c73 0xeac1d483531b19 0x30ee61d83a69b1b)))))))) (q (q (q (q (q (q (q (w 0x152451c841515d1 0x74c4124ae98926 0x39060288cb69c7b 0x123a673c69f19cd) (w 0xf941d34e4388c2 0x1db424583cd1c8b 0x1eac0428d8d0286 0x136c27384e9192e)) (q (w 0x15a2723c7a70f6a 0x124c2a4808500e2 0x16d45c145698286 0x15a4087886904ca) (w 0xb4c71787b11c8e 0x156c0ce80f101ee 0x391e71c84d3017e 0x21a471f85b50cc1))) (q (q (w 0x15a43ba810f0976 0x156c07880f705a6 0x1ebc0d584e3017e 0x379a71fce391c8e) (w 0x44c59b4de78226 0x28f41158b4a966f 0x43c089816f10d2 0x3dc16985690eea)) (q (w 0x1ed405f855b01e2 0x34dc0d584e30f4e 0x2a3a71fce391c7e 0x9744234a8f83e6) (w 0x15265748549091e 0x2afa423c3511721 0xcf419c8ae98636 0x38fe7018e3e9723)))) (q (q (q (w 0x3902723c46b1c11 0x3906247849109c2 0x1ef2658c50f1961 0x38e671c8e3f101e) (w 0x143c71fc4d71a95 0x2f6c5af8c770a0e 0x18e43bb86870dde 0x38fe2678e3e96bf)) (q (w 0x1341ba8c3b0919 0xf3438286ab1472 0x13fc27a8a0307c6 0x30ee3b581df09b6) (w 0x1cea53ac19914e9 0x134c5e88e4984f6 0x2f440d98e4897a3 0x134c61d8a75067a))) (q (q (w 0x15246f2848c97a3 0x30ee0ef84e708c6 0x335c64586050d8d 0x134c5e884e906de) (w 0x3f407a82fd1876 0x1d6c05f80ef0ab6 0x185c4f546c79c72 0x1f142c1847d143e)) (q (w 0x2fc07786c70ec2 0x1d9426987730eb2 0x268c3b346c79c72 0x23923e2c1cb03a6) (w 0x1ae402b8d331466 0x156c07e80f50a92 0x27ae27181df01de 0x33042908a5d15b5))))) (q (q (q (q (w 0x28ce3068298943f 0x3f407a82fd1c16 0x2fc4f587610f8a 0x1dcc3638e390eb6) (w 0x36ca05fc80f1c72 0x74435c46c78152 0x2b6e3f28b6493d7 0x1ce25b2c12118dd)) (q (w 0x3225e8c101020e 0x108c00e4c8b8152 0xd246404db387ee 0x5c01083e1069a) (w 0x6fc3af8453003a 0x1a54269888d0a62 0x2fc6f2c1b1037f 0x20242d188529c17))) (q (q (w 0x290a429cb890cc2 0x290e3c287c101de 0x30ec66b883319a1 0x1834143803306a6) (w 0x74c46f87c1053e 0x1e4414f4c3b83be 0x20243c8c1d30f82 0xa7c3098a7c9c73)) (q (w 0x2ea45f481cb0cce 0xbf471c85ad0af6 0x20cc35c885894fb 0xa7c30682870066) (w 0x74c46f87c11876 0x17ea42cc80d1012 0x16b42bd8dcf1bee 0xbf42e588590a6e)))) (q (q (q (w 0x29f426784d7199e 0x216605f81390ab6 0x1d2a4b9c6dd12e5 0x29f619e81af04f6) (w 0x205261dc5ad1751 0x1eba42cce0b10b2 0x320242cc8591c16 0x31e45f94df786d6)) (q (w 0x31e62d6835f0b12 0x2a8a525c0fd1495 0x11ea71cc29f050e 0x241a724c4cf08d6) (w 0x109c1cb47098e12 0x72470785790b06 0x2072725c01b038a 0x15ec5f44e4d9186))) (q (q (w 0x18242464e4f8b5a 0x3e408986629ca3 0x1d5422685fc9ca7 0x3e4729813e9cab) (w 0x1184304800e9ca7 0x2c7658e8556801f 0x8a4192c32517ed 0x35f46a98bc90e7e)) (q (w 0x395e3ce8b5b14ca 0x7241f0846b0c39 0xa4c6494e59838e 0xb7e16f861c9cb7) (w 0x39762da823d0bf9 0xd3416f4e5f8842 0x8400b801d0452 0x2fdc283853907c2)))))) (q (q (q (q (q (w 0x2fec31c8c030dde 0xf64287868485bf 0x199416f8c771cb2 0x2d6c31c8c451242) (w 0x161c6a242df97f6 0x187414188df161e 0xd341a4834f05fa 0xf840108017003a)) (q (w 0x133c5ad863917ee 0x173c658468585be 0x1a16195868497f7 0xb04601c1e91419) (w 0x39862c686229963 0x2d6c16f8bfb19a9 0x335638987730e26 0x398e0e487810f25))) (q (q (w 0x214e521861310a5 0x168c24083510f51 0x199433487a98c26 0x1e14077885305de) (w 0x182c1068b8290a7 0x134c52188df0c26 0x1ea4332420d83a6 0x3bc10682ef13c2)) (q (w 0x24b2106c4d30f0a 0x1ecc51b8be10d46 0x1a8e3d587b10b1e 0x1ea624080ef1a45) (w 0x1202521c42d0bf9 0x361a4f4c55713d2 0x397c47d4d2396b6 0x1d7a6c3c5cf18b6)))) (q (q (q (w 0x20842798e5f992e 0x2f6a732c4d3041a 0x8345874e6789e6 0x39ae10688209cd3) (w 0x16cc7328e690952 0x134c42e8e6a9ccb 0x6d40df4e659cca 0x21404187730eaa)) (q (w 0xdcc3d48351074e 0x31143de882b0fee 0x2e243098bb51c5e 0x143c5e44e2f89a6) (w 0x17f4226874a9cd3 0x2592735c27104f6 0x134c4468a150332 0x347c02489c092cb))) (q (q (w 0x21bc5c3861b0596 0x297a736c4d30212 0x1dcc3ac8dc99b92 0x39be2698c951cda) (w 0x32542548e591b91 0x12a65ad863909a6 0x37260878def1055 0x21426d8c970fed)) (q (w 0x65a738c143091e 0x35846e280b309fe 0x3ac5c18e71021e 0x134c309846108d6) (w 0x16ea6e2c2210f4a 0x3bc0a2808500fe 0x67452f8dc5142a 0x134c64a84a90f4a))))) (q (q (q (q (w 0x37160fd8a348b77 0x16cc5098a67055d 0x285442d8b870c36 0x21244154a1389a6) (w 0x11242e985f70af6 0x1fdc24083511c12 0x2145458613176a 0x1dcc3fb8a5f033a)) (q (w 0x16b46228c950f4a 0x184c5da886f0c76 0x2832424c4d31712 0x273e1b98493139e) (w 0x299e26784d7199d 0x39c63b48be10ec1 0x1d7c42d85b3164d 0x134c5e18df6964f))) (q (q (w 0x7d41c985789bef 0x37c08641f58bb2 0x176622785268727 0x37da739c19d1261) (w 0x184c6404df78c26 0x42c4f0866516c6 0x36042934c81854a 0x285459384610892)) (q (w 0x11246194d8189a6 0x2c9e2698b271867 0x3602640c4d31901 0x38140428d819516) (w 0x188c6d48de50ece 0x161c7124da98fd6 0x39d61f0834c9c0b 0x2b541a98d291521)))) (q (q (q (w 0x14d40e9891911be 0x39e664a8a5e9cef 0x36fe5fb8e691b7d 0x1cac0f58ad70b8d) (w 0x1a7c5068be1107e 0x183406c80331546 0x222417788df053e 0x2fac56a83ef0b46)) (q (w 0x19ac0e98b8f1232 0x213c5f04e7b8a6a 0x141c587484f8656 0x2d6c73d8aa90a1e) (w 0x353c6c388889cf7 0x324c2a1846b0b46 0x1e540e982830c16 0x1e565ad85390f26))) (q (q (w 0xcc55f88330d4d 0xa7c3068285050e 0x74c55588df0f82 0x39ec40787949927) (w 0x205c0d286588f2b 0x39ec3ca88090f1e 0x1e562878dea8cb3 0x133c58f83251a9d)) (q (w 0x1ecc3ca8d531792 0xc965ad86390f26 0x17247258c9116bd 0x354a3cac32517b6) (w 0x2fdc58784cf0a0e 0x1eaa196c7b1065a 0x299462d480f909e 0xa4c1918da2909f))))))) (q (q (q (q (q (q (w 0x2f8458f830d1b72 0x213c2df85d10b9e 0x143c72c43238c72 0x18e440783231552) (w 0x12143ca865916b6 0xc8e32c86390cd6 0x228c3af8dab161d 0xc8c3c787b114ca)) (q (w 0x39da191cb5b0cb2 0x2f8430684630b82 0x349c73b4659907e 0x23da3cac4e7079a) (w 0x694407c2fd1926 0x2c7a5afcbdd163f 0x1c0455f4bc98fc6 0x2d7c5e44c5b886a))) (q (q (w 0x324c19b4b5f8646 0x19645f082fd0cda 0x1fa440a88591016 0xc8c3238b5f0f8e) (w 0x297462d4b5f852e 0x69447b85211982 0x20845e4c4e31586 0x202440c87cb0fd6)) (q (w 0xda5afc32316be 0x324610c8c5b84fa 0x148a693c19f0ed1 0xcea6a7c439098a) (w 0x19419e4d5384e6 0x29743808abf0676 0x1484660843500cb 0x138c56187b51b47)))) (q (q (q (w 0x37ae3de81a50f4e 0x171c5f089dd1055 0x1cac52f825104fa 0x12fc3718755192a) (w 0x147c21a843d0976 0x1e9441a8ab30a42 0x1d5252fc1a51a9e 0x9c413d882b13ba)) (q (w 0x2b2c2e3833d17c2 0x106a4eec83504a2 0x1db220dc109035e 0x214485814301ee) (w 0x10f43aa841b0ee6 0x277473c84bb0a46 0x1b8c38083cd0e56 0x353c52f84e109ba))) (q (q (w 0x2acc41a87a5034a 0x138c5598da293bb 0x138c57c8ac3034a 0xc8c5af8deb13ba) (w 0x14843cb806493bb 0x69452fccc100cb 0x1fbc3fb84e31586 0x277619189dd0f7e)) (q (w 0x72c6d1c0831c0d 0xb2c20d89c10e96 0x28f470d441b851a 0x242c0a181131a22) (w 0x1f1c20d8765010a 0x67405d8deb901a 0x1ebc40a841b0eca 0x2d7c19189dd0fd2))))) (q (q (q (q (w 0x2776565833c8837 0x1c0473c8abf04a2 0x147c52e84350976 0x6945618cc10a42) (w 0x1fac3d8882109c6 0x202440c878f0f96 0xc8e1918b5f0836 0x11f40a8846d1725)) (q (w 0x3bc3c6441b99be 0x120a330c7850cc2 0x106e66f841b0fca 0x347a3c2c19f0eb5) (w 0x2fac58f4b5f99be 0x386e084841a9c0f 0x1ddc6c38b071551 0x213c68586809553))) (q (q (w 0x2b540fd89ad0b7e 0xc643778bf7064a 0x21742d18339067a 0x18e43328aa905de) (w 0x147a0fdc1a516b6 0x7ec25d81a51bb2 0x21b46e4849283f7 0xbaa192c411081a)) (q (w 0xc943808a9b1596 0x148428f8cc1097e 0x9440d287e3106a 0x20ac2c18e2c864b) (w 0x2a5c3aa845d07aa 0x171c19e827104f6 0x1b8c380872b1596 0xf5612887e3106a)))) (q (q (q (w 0x14d441585831581 0xf941f485410a66 0x13741ea84c50a46 0x6941ce832509c2) (w 0xcf41f98aca864b 0x1c0454d827b07b6 0xfa42a043d5834a 0xf6e29a83d507ca)) (q (w 0x20ac2c18dbb1bf9 0x138426e843307b6 0x147c2918a7709b6 0x39e425d84cf09ae) (w 0x1ef414681a5064a 0x7ec41a87e30f4a 0xc8c1ce86471c0e 0x2254180827883f7))) (q (q (w 0x344213cc7971536 0x2f7452f432580f2 0x6942718ac315f2 0x248402141fb83f6) (w 0x2c3c06884cf1c92 0x1d9c04a8bf7035e 0x9ec3a6845d1ca6 0xcf418c827104e6)) (q (w 0x206419182fd0672 0xcb45ad81fb0f96 0x7ec0d2878f16b6 0xcf413d8a9a865b) (w 0x33043cb82fd14ba 0x1f2c40c839d0a42 0x9e23cbc4e3034a 0x2b0c2908cc114ba)))))) (q (q (q (q (q (w 0x2d7c3b3825109c6 0x1f2c3c788191cf2 0x1e5c3d8839d034a 0xcb441084e31642) (w 0x7ee19181fb034a 0x38741ef42799a46 0x2afc4ee432d947a 0x2e3c089856887bf)) (q (w 0xf7c19680070002 0x2bdc51a40019586 0xcf419c831b0cda 0x7f4505432d8a6a) (w 0x4fc0a28ad50916 0x2b2c3348a3d0b46 0x13a45c7832d05de 0x33822b4c00109ce))) (q (q (w 0x359430b879786c2 0x202c2c18def1582 0xa345af87650ad2 0x214c3d78e7904a2) (w 0x1e2c40687c70646 0x7ec13c88151012 0x4841658742909f 0x354a42ec109051a)) (q (w 0x122c09f49dd863a 0x297e5c7886d147a 0xe1412081f30501 0x160c2e58db119ba) (w 0x80451a4281888a 0x28f433681450676 0xcb41798acb14be 0xa044058535171e)))) (q (q (q (w 0x277400084db09ce 0x203c3d7885d0eca 0xc8c4278a670816 0x2054404880d0f8e) (w 0x1d92100c1fb04f2 0x214c3d7819d1c36 0x375a13cc1990f16 0x1d2c0568095007e)) (q (w 0x11140ce81a10eca 0x8040cc827914ce 0x7ee19181fb1012 0xde0668249006d) (w 0xc4416e82e1031d 0x63e0f48dfa819b 0x241c41f81fd1465 0x2b413880ce8403))) (q (q (w 0x80428c833d035e 0x10cc03780850ee6 0x27dc1d283a70eaa 0x80641587f706e6) (w 0xcf421982710bf9 0x4840ca42798a42 0x1094210844d0e76 0xa0472e83108503)) (q (w 0x9e40cc81ab035a 0x19cc33783190b7e 0xd7c704820109c6 0xa5c72787a906a2) (w 0x18b430985ad188a 0xbbc5c4863b0c7a 0xaa424042dd9126 0x9ec72a43239456))))) (q (q (q (q (w 0x38242e9833d04e2 0x1e9473c81a50646 0x184c62285ad0f7a 0x224c1778b890c76) (w 0x16fc0d282788843 0x2e2431685ad0cde 0x1084271889305de 0x19fc53b42dd85ba)) (q (w 0x394c0d787728843 0x20d43f18755006e 0x17f421085cf085e 0x9ec18c84db0866) (w 0x147c291827104e6 0x694177833d0672 0x135c26785ad0cae 0x155a210c2dd0976))) (q (q (w 0x1dcc1a881af1b5e 0x16241148e530402 0x180405685cb0ba6 0x9ec21987550bfa) (w 0xcf4291827104e6 0x1f8c53b81a505fa 0x222430888350f4a 0x16b421089e71632)) (q (w 0xb7425d84d7099e 0x10862718bc68403 0x80616e84bb0402 0xce4138831918a9) (w 0x1ef46a585cf067a 0x9e2212c2ef0b5a 0xc342e8833901fe 0xbbc2d68a7707c2)))) (q (q (q (w 0x173c3d2830c81ff 0x24d42fe42798ba6 0x9e42e8c33d04e2 0x12ec2d6842501fe) (w 0x80417784d7099e 0x16243fb40ff85ba 0x10cc44a85f70872 0xbcc28f852309ba)) (q (w 0x1f8c41a85d10602 0x77411482510ba6 0x29dc3de8b1d0816 0x222430886150f4a) (w 0x69407f89e71632 0x135c26784bb0b5a 0x12ec210820105ba 0x299a07fc1fb05ba))) (q (q (w 0x16b462288891b0e 0x80607f878b03f6 0x8f413cc27d0451 0x1d2c05681af019e) (w 0x1bc04280830eca 0xdcc1d283a70866 0xd441af8e090fd2 0xa5c727880b0f52)) (q (w 0x18f430980ff0f16 0xb760fd8b890c76 0xc641408b5d0e95 0xcdc0cc81a1033a) (w 0x38242e98e6b067a 0x325418683230086 0x184c31d82dd0f5e 0x1e2c0fd85ad1712))))))))) (q (q (q (q (q (q (q (q (w 0x1d92140c2ef01fe 0x10bc01b81af1ca6 0x9ec735874b0846 0x1f1c47b89dd04e2) (w 0x33216ec2ef101a 0x2b40908037047a 0x6743a58765089a 0x1ebc16e81990342)) (q (w 0x113464840cd8b5a 0xcf40cc81a10e96 0xc342e98e6b0166 0xa0426b8a67019a) (w 0x1e2c0fd85ad05de 0x33607f8201102a 0x2f3c2b2860b0661 0x18042c487e906e6))) (q (q (w 0x16fc2e584231016 0x8f619e82711cd6 0xe9c18d831d1549 0xdcc3388cb30752) (w 0x1fa440585bf00de 0x16242bd85fd019e 0x8a41158b0304fe 0x1d2c22680ad1922)) (q (w 0xbf411e81990342 0x1e2c40687c70b5a 0x3594164423d8816 0x113462d42818632) (w 0xcec0cc81a10e96 0x80c0f480b30502 0x77411485d31cd6 0x1ebc58e81cb03c2)))) (q (q (q (w 0x18b426b8a67047a 0x2c6444986110c2a 0x80440a80cd13ce 0x7ec2d680ff0f16) (w 0x82471482028167 0x3fe0fb82c0819b 0x54a0fdc2ab0eed 0xc6452242018596)) (q (w 0xb2c090891a847b 0x16fc5f042ab8212 0x5ac0b4829e85bb 0x237c71c87c082d7) (w 0x2240a7442183a6 0x109603c876c8847 0x4fc0a1807115d9 0x1e4529442f8eda))) (q (q (w 0x195e03c89688ba3 0xf6c5f08c631419 0x947188dac901f 0x2c7c3de8d1f0596) (w 0x37fa427c13903be 0x337c2c1895b071a 0x203c415884f0fee 0x330437187050e56)) (q (w 0x10cc28f84bf0976 0x2c7c3de81a50a42 0x1e9441a813903be 0x1234230886e901f) (w 0x1af43de880f081a 0x148409c81df163e 0x203e0d2851f0976 0x2be4032cac300c9))))) (q (q (q (q (w 0x203a427c1a51982 0x213c28980b30d0e 0x20d2407c13903be 0x4845ff485395f2) (w 0x1ef43d282aa90bb 0x1a1c09c81df163e 0x203c27185130166 0x10be21783cc901f)) (q (w 0x1bd43938adf195d 0x10d424684930eda 0x12fc2e8842f081a 0x147c29088530ee6) (w 0x694617884f1982 0x22260558c90909f 0x360c394810f05e1 0xbc607781030216))) (q (q (w 0x196c186827d1811 0x160c0e582f1151a 0xf9441587550a8e 0xf6c219843b07d2) (w 0x13146a785230fee 0x174458f87bd085e 0x1dcc3f188350f4a 0x213c27184e109ba)) (q (w 0x144c05986470d0e 0x10ba178c1a5101e 0x138c03243db8ba2 0x1f2c40c8065834a) (w 0x144c05986871042 0x138c061442f85e2 0xc0413a833c8187 0x138c0d28cc08877)))) (q (q (q (w 0x2cc3438821085e 0x1712178c2f10a26 0xd62217c66f04ba 0x32da2e2c3a500fa) (w 0x50c07880710b3a 0x17443b68491027e 0x1bb2407c3cd00e3 0x7ac2e3484f8d36)) (q (w 0x241c304855f126b 0xbc24b4c83f06e6 0x18ec6dd49f7988a 0xd945f48ccd0cce) (w 0x2ea42a882ab17ca 0x1e94415857b0a6e 0x1c04398806512d2 0x10d44fb88530b5a))) (q (q (w 0x147c29084bf0866 0x353c09c81df05e2 0xa14198856492d3 0x23dc1398abf0b8e) (w 0x1ef2198c73105fa 0x20d41b983310556 0x344c14c43318f4a 0x72c68782fd11ee)) (q (w 0xcc44158ba90556 0x20d43d285ad0e02 0x138c27084dd13ee 0xbc429d864712d2) (w 0xcc66a7813903be 0xce419d82731595 0x6bc09081950632 0x29dc3aa8701015a)))))) (q (q (q (q (q (w 0x138c26e8687106a 0x147c21e843509b6 0x12ec26784d70a46 0x144c0598d4f0662) (w 0x147a198c13903be 0x25a626e84bf897e 0x1944fbc6870fed 0x27da515c7ef1982)) (q (w 0x2cc1988a2b09c6 0xcc609c81df0a26 0x2ed4624858917d9 0xd7c28f84bb19be) (w 0x34ac13987cc93ef 0x29e435e4a5391ee 0x31e40e580ef14bf 0x138c343835f1a0a))) (q (q (w 0x144c059833113ee 0x7dc036433185e2 0x17444e18a2a80db 0x1a1c42980650ee6) (w 0x30bc660852112d2 0x20ac56c83d49387 0x154403285330a6e 0x1a1c2d6858910a6)) (q (w 0x30bc4e1839d06be 0x144c05985211982 0x1964b4833105e2 0x17441e6876d0285) (w 0x1dcc41a8d4f010a 0x25a434387f70fc6 0x33621eac4e109c6 0x1744270880f08e2)))) (q (q (q (w 0x158c399893488e3 0x119424386ab0abe 0xdb424583b4901f 0x24d649a8562876b) (w 0x1c439983b50abe 0x13142918433101e 0x14dc4158a5508e2 0x15440e585d10a66)) (q (w 0x34143f18773106a 0x25a434385ad0b12 0xf541ce84e109c6 0x2cc03283d506be) (w 0x69419882f10a26 0x1c607e81d880cb 0x71c0e281211669 0x20d4377882283b3))) (q (q (w 0x16545f0882285e3 0x1b8c12d8b6a8663 0xf561988be1141a 0xea2238c2710c01) (w 0x3cc35544c58b8a 0x121c2af45c581f6 0x16fc5e744878c12 0x121e49a84868c03)) (q (w 0x3832407cded0535 0x133c6a549358256 0x27de1af8d049387 0x2602515c0170699) (w 0x1e24333498181f2 0x5123c4c611197e 0x72c3c440298052 0x1d9a3c4c5510ab2))))) (q (q (q (q (w 0x1faa552c695041a 0x2b7e34a8aa9841a 0x325c26d8e4312c9 0x2a943ad496589a6) (w 0x2bb61b9893a954b 0x19641aa84e90f29 0x2e3c40687c70fd2 0x24640e98ad507de)) (q (w 0xe7417e84208cb3 0x2e3c56a83ef0cb2 0x19432381d31232 0x212c23286b88cb3) (w 0x34c39c4795907e 0x19b40ca8d9f0152 0x17ea57bc4db0632 0xcdc13881ff137e))) (q (q (w 0x20c3a5879515ee 0xe941d3843300fa 0xdcc1a883691a66 0x20242d687890fd2) (w 0x64a3c4c0650cb2 0x2ac6b0822905c2 0x2bde06880cf0492 0x20c3ca874b09b6)) (q (w 0x34cc1d3806f00fa 0xa62581c3730f16 0x18242328ad113d6 0x27ae41f884b0c1a) (w 0x11041ac827b0f35 0x1b8c382870f0de2 0x1d2a387c3a907ca 0x1c3c037808315ee)))) (q (q (q (w 0x1e242f885ef1606 0x19643c5880d0f8e 0x13a426d812106e6 0x4e417789eb09ce) (w 0x1e6e032877b0fd2 0xbbc3cd819914f9 0x28c667479b80ca 0x33c05580ad0452)) (q (w 0x1bc041874b01a2 0x1c3c1d34a7d8f16 0x17c42f78a7c8e1f 0x20c3a581af0f12) (w 0x27ac27484e70e1e 0xdcc32c880d0f8e 0x4e4032877b0fd2 0x199c31e863b05fa))) (q (q (w 0x196440485ad0f36 0x2cc3d7877b0242 0x9fc6b0463d80ca 0x113405680cf032a) (w 0x1bc041874b035e 0x27ac26d84e70e1e 0x18f4533840b05fa 0x20343e381390242)) (q (w 0x1fa41b986590f16 0x194059877b0f5e 0x13a4273870e8c7b 0x1c3c433883e8e1f) (w 0x18f43b28789810a 0x20343e387e906e6 0x2cc3bd87af0cb2 0x3bc63c463d80ca))))))) (q (q (q (q (q (q (w 0x34140e582fd053e 0x1964404863d06be 0x194059877b0f5e 0x1943c582aa8c7b) (w 0x1e6e07786d08cb3 0x139c08985d119a1 0x335c41f8ca1033a 0xd443cd847f08c2)) (q (w 0x2edc49683a707ca 0xdcc32c8765010a 0x1dec40687c70fd2 0x196631e80650166) (w 0x270461b895516ed 0x219e14682cb0212 0xce419e8a3d15d1 0x1a9a53ec19d028a))) (q (q (w 0x2afc574ca3d1c3a 0x67419c833d0636 0x20240e589f695ef 0x27de0328b8f14aa) (w 0x277457b8ae91595 0x1d944fb819d0ba2 0x1dec31e865910ce 0x1f1c406880b0166)) (q (w 0x153c42d463d80ca 0x4244e08b871426 0xa3434a84d30596 0x1d04106874c8cb3) (w 0xdcc3c4477b8d2a 0x2b7c73287cb1032 0x1e2634a8065041a 0xcdc4ea831b1201)))) (q (q (q (w 0x344449d827106aa 0x1a8c0428bb71416 0x1ed43d58a370f62 0x187c32387890f4e) (w 0x3794552869500ca 0x205a351c2ef0c7a 0x1e2634a87b3041a 0x278433285b31bed)) (q (w 0x134c3c486a310b7 0x23f2351c63d0d2a 0x38246b587898366 0x1ea41b984db0e1e) (w 0x1d843b4876b13d6 0x1a5403281df0eb6 0x184c5ea82ef0a76 0x1c3e2698d7f0c76))) (q (q (w 0x6cc19e827b0e8d 0x38245768d7b0332 0x18ec5ea82ef06a2 0x27a23d4c4d31afe) (w 0x34cc53e48679be2 0x1f3c41187ed010a 0x219c1a887a98f52 0xbbc30886130e1e)) (q (w 0x16b45ea8d7f1c5e 0x1a542698de50d46 0x29d419646a38c7a 0xcb60ef84db09ce) (w 0x29d419d82f31b89 0x136c273866d065a 0x9442e08b8d0f2a 0x14d45c78e71141a))))) (q (q (q (q (w 0x1da43b38e6f1cf2 0x134c0ef87590ec2 0x18f435186590d2a 0x240435586ea865b) (w 0xcc4688835516d2 0xf9429a8b8f141a 0xd64089884e8663 0xcc40ce85d10286)) (q (w 0x2edc576892d07ca 0xcc65598373010a 0x39e40ce82510ad1 0x1efc3f587830fde) (w 0x355c49d43318662 0x139c245876d1b1a 0x40a180d509d2 0x6742e882511216))) (q (q (w 0x1fb440b8e79010a 0xcc43e788230f26 0x134c032832d0b76 0xcb631e86a30d2a) (w 0xdcc6bd8789074d 0x38243d487610ed2 0x184c31d832306a2 0x2f546bf884905de)) (q (w 0x1a8c32c832d0b5a 0xcb631e869509a6 0x16b41af85891795 0x52c0a382c28663) (w 0xc6433281bb0c2a 0x9ec19e833b05de 0x1a5426981b50ef6 0x83468141478332)))) (q (q (q (w 0x52e34a864713aa 0xcf413d81b30ef5 0x52c132866505de 0xb4c5528965021e) (w 0x664032861f028e 0x1a5464b84db111a 0x134c44d414789a6 0x6ee6f18a028297)) (q (w 0x99634a84d31866 0x30cc6f18001161d 0x16ec4ee8c2f10a6 0x12a432c814b04ca) (w 0x66426d8331028e 0xcb422c888d192e 0x121431e84d30d2a 0x1a9c1ef414780ca))) (q (q (w 0xd643b686f484cb 0xcb60ce85d10286 0x2b2a198c10717d9 0x17c1d844a9947a) (w 0x1af43b945698776 0x196609882c88c7b 0x52c22c8ddb0375 0x1a8e08587368377)) (q (w 0x6ee34a84d30375 0x1bae2228451002d 0x1c3e6218c31185d 0x326a3bdc07b1541) (w 0x180c5e7478988ca 0x1a7c51e896a8f53 0x2ca411c6c90d9e 0x21623a7c0650e9e)))))) (q (q (q (q (q (w 0x51c032874f0cd6 0x1943c582ab1093 0x72c36580cc909f 0x247c1808a8d0dae) (w 0x1d940ce880d067a 0x196c604830c819b 0x18244198af68603 0x28d43018671065e)) (q (w 0x336c1808a8d0396 0x1b4c3a5872b08ba 0x334138827504f6 0x174405f878b0ab6) (w 0x277400084e709d2 0x67405d87c7101a 0x37a2000c5830eca 0x40778d83007a))) (q (q (w 0x2ec6f583df0fd2 0x1f1c0ce89dd0ba2 0x2fc3a780b3101a 0x20244278765028e) (w 0xc7419b400180ca 0x33670581468167 0x473683018002 0x1942dd8e6e865f)) (q (w 0x50a1efc0010d2a 0x6741778a7d0226 0x211c65f465b810a 0x37545608b830a66) (w 0x60429646d389a6 0xc64164826f0316 0x684444873a8e9f 0x17ac3a783390332)))) (q (q (q (w 0x1d3e34a85b30bd2 0xdb41a88b051ba5 0x2a3c2bc848109b6 0x173426986110c26) (w 0x1d3a423c76103e6 0x211c5c1866505de 0x325419787670da6 0x51c0f985cd051a)) (q (w 0x426986951cf2 0x233429646d38602 0xe5c22484270bfe 0x32fc1778b630022) (w 0x2b046de85771706 0x1a5426984851baa 0x9ba423c1f30b9a 0x7cc6f783270316))) (q (q (w 0xb240c0826e8317 0x6060cc83390632 0xbbc0c0818b0a59 0x2e0c33285e90bd6) (w 0x6060f985cd0d2a 0x2bc19e827104dd 0xbbc0f9819d064e 0x184c2408b9b151a)) (q (w 0x1b4c42381810c22 0x32542428e790b9a 0x1a541ef828d028e 0x2be180800109a6) (w 0x1d643c1865b1519 0xf7c05781c30f32 0x26c2057c301065e 0xa346de8577054a))))) (q (q (q (q (w 0x60673c85cd03ee 0x3fc4d8823d1705 0xa3417782a50e9e 0x60473c85cd03ee) (w 0x280a07fc6950eb2 0x384c31d85b303ea 0x39e407f86650cd2 0x3fe34a87590e6e)) (q (w 0x60614682a50bb9 0x16cc2bc89890695 0x19943348e130c76 0x39e42e681f30302) (w 0x60436887828303 0x40c08583df01fe 0x51c34a80af01de 0x4197830109a6))) (q (q (w 0x28f44b586a6815f 0x1a5438780ae81ff 0x77a057c00109a6 0xcbc0dd418198ba) (w 0xc320c5c0af0002 0x2bc45608bd707c2 0x28545d5861708d6 0x134c64a85830296)) (q (w 0x1e413241bb8d2a 0x6ec0778145007a 0x27743c488531586 0x136c0c585bb0cd6) (w 0x1a544468c970332 0xc04269814700ca 0x1962057c001015e 0x277436b418b83ee)))) (q (q (q (w 0x67405d86d50377 0xc34333862d0c1e 0x37bc2d18235193e 0x15042a28c2f14de) (w 0x1f2c1468bdf021e 0xd041a383bf0792 0xf141a287d3001a 0x19405781df0efa)) (q (w 0xa5c00084d3028e 0x88473c40018602 0x153c15840af844a 0xc34567423d8cce) (w 0x44c4118def104a 0x242c0a180f1021e 0xa34042855b033a 0x1f1c0a3884f0eca))) (q (q (w 0x1943f488490f16 0x4243cd876484cb 0x1943f4884904ca 0xd240fa830c80cb) (w 0x7d41658d5c83eb 0x11ac1b48e09047a 0x2e1c309861b08da 0x134c29b810910de)) (q (w 0x16b46e18d7483eb 0x1a5411ec5370af6 0x51c11e800084cb 0x8f603280cd061a) (w 0x8f2137c1e11a31 0x2f5211ec0650d2a 0x19411e800109a6 0x1b14652833c847b)))))))) (q (q (q (q (q (q (w 0x208c07f82ef104a 0x3bc07881130562 0x67448585d10286 0x70c3be8759010a) (w 0x14ec2ad823d038e 0x19406681f5052e 0xc3207fc1470002 0x3fc5ea878304ca)) (q (w 0x134c0008147019a 0x40a38e2b00ca 0x1965ad8dcc8003 0xe8433040cd8002) (w 0x151456a83510b46 0x209c0e985351b4a 0x2ebc48340ff8002 0xbf45198d90828f))) (q (q (w 0x3fc343883b03a6 0x1fcc40e88270f72 0x3fe2b680011022 0x102c19e8463152d) (w 0x232a0fac1a51b22 0x3fc2c7823d8d22 0x33634280cc81ff 0x1d94132c0851ce5)) (q (w 0x280c17e81f4854b 0xd4c33084cf09ae 0x2b542a285a306a2 0x1d9c3b9853503a6) (w 0xea20fac64703be 0x264c0fa43018872 0x1a9c3678e3c83eb 0x3cc07d85490226)))) (q (q (q (w 0x1da45bd84e3010a 0x7d43e788171056 0x33607f80cd054a 0x44c986910edd) (w 0x20420fac0cd01fe 0x406681f50d22 0x1a9c6ac8e20819b 0x385414e827304ea)) (q (w 0x1fbc739807901f2 0x1d840d581d30f7e 0x1a146f387e90fee 0x1d840d580010fe6) (w 0x33407f87eb0fd2 0x406687f30d22 0xb7c5fd89c2819b 0xf320fac69116b6))) (q (q (w 0xa9607b876d097e 0x50c21a8439028a 0x1ef427182df8a42 0x1ed400087b903ea) (w 0x1eac04281ab0f4e 0x3fc06687af0eb6 0x4106881c819b 0x8346d440ff8d2a)) (q (w 0x3fe06680ff0d2a 0x235c04283fb1b01 0x1ecc3d5869316fa 0x406680ff0f72) (w 0x3fe0008e56819b 0xb2c0fac28d139d 0x1dbc07f883b09c6 0x40668811103a))))) (q (q (q (q (w 0x138c46b81f4841b 0x1c4c3b2876719aa 0x7d60668297041a 0x2140cf8da505bd) (w 0x440887db105a 0x7d60668b2303ea 0x440e82cb139d 0x21416f420d851a)) (q (w 0x138c106876f0356 0x20443ed882d1076 0x7d406686910d0e 0x43c2a441f58002) (w 0x51407780f71236 0xb3418b882b09c6 0x202c69387930f9e 0x209c3898769010a))) (q (q (w 0x1a440fa80cd0002 0x7d600081f5104e 0x3340008b230fe5 0x7d43f9869103ea) (w 0x13543b741f58002 0x371a106c00103ea 0x50c087892d0866 0xa343ce8c95015e)) (q (w 0x41b98085033a 0x163c0fa84d3041a 0x43f98827019a 0x2df46408b26815f) (w 0x1a540fa80cd015e 0x2d6c6be40af83ea 0x336000863917b6 0xe8c0e983751049)))) (q (q (q (w 0x287c3658a3311ca 0xbf427181d30a42 0x156c000882d0fb6 0x43f9881d0f72) (w 0x2bc066883b034a 0x1e7415540cd8002 0x37bc5908e7883eb 0x1dbc0428143021e)) (q (w 0x20ec271828d03ea 0x43ce80ff034a 0x43f980af019a 0xce2066c0011022) (w 0x1c045a589dd1596 0x228421a843914ba 0x1f6c0d2843b034a 0x441d87f3105a))) (q (q (w 0x440880cd0d0e 0x1a4460980ae819b 0x1352066c0cd01ff 0x24cc6f741f58002) (w 0x1e7473c8085051a 0x43b7819d09a6 0x2bc3f981f5017e 0x1a54066800101fe)) (q (w 0xc1453d40af819a 0x20d419582f11062 0x20640e98aaa819b 0x7d62c0832881ff) (w 0x234a106c10b13fd 0x6f416342df89f2 0xc5e0498c7285e3 0x157a197c135140d)))))) (q (q (q (q (q (w 0x125c1b685970b2a 0x1ffa1a2c46909f2 0xc3c4184347826a 0x28240ee89431656) (w 0x20c21d0c5990f32 0xe8e2cc85931222 0x1ed42b081e91301 0x20d42cb85950742)) (q (w 0xefe2c989ae8743 0x1ed41468b390589 0xd1c1d08819077e 0x3341a2880d0b2a) (w 0x3fa1a2c7ff106a 0x1ed434586230b0e 0x131c51f40ff859a 0x12ec43943479062))) (q (q (w 0x279c40c43a185de 0x148c1cf868715ca 0x157c31c85930742 0xd1c17785970b2a) (w 0x20621d0c0cd106a 0x12ec1cf8b8915ca 0x2adc26d851f0a42 0xe8419c83190d0e)) (q (w 0x165c2ca85930abe 0x33441a83470c72 0x119c07d86de873f 0x24e40d480d50d3e) (w 0x165c1e582150b32 0x283c16941a98fa6 0x6a421f852109b6 0xdf437c86fb0e22)))) (q (q (q (w 0xf1c2af856100b2 0xd1c2cb85950786 0xd14066883501fe 0x1dac0d5839f0ed6) (w 0x33616f880c80b3 0x13e460f8495065d 0x1ffc02c880d019a 0x1ffc41a889d106a)) (q (w 0x33648887b480b3 0x246a07fc5cb1431 0x2ab442941a9821e 0x1663ff80590cd6) (w 0x333210ac59510d9 0x8641e784510bb6 0xcbe2d1891085bf 0x11f21a2c6971025))) (q (q (w 0x132c29443478996 0xcc423d437d89ea 0x13fc71943318906 0xe861fa809c873f) (w 0x1fd21dfc1290591 0xf0e409881f0fa2 0xf165b4840f1ca1 0xeb4172827f0451)) (q (w 0x267c48180ad0322 0xe62172c1b50892 0x397a1d6c49b0a16 0x1ec67e43c7899a) (w 0x4fc0a2829b009a 0x87e0d0821e8793 0xf2e0e381c90c39 0x1e1a1efc06b0591))))) (q (q (q (q (w 0x13d41e343f58002 0x10fe2f9867087f7 0x2f2233c4290bf9 0x13c41e340bd82e2) (w 0x234c2568afa82e3 0x4bc1a443c79342 0x9d45a24495826e 0x32e2266c1ab097f)) (q (w 0x1b5a26ac30305ea 0x1eaa296cac505f2 0x33ba2a0c741012a 0x11ea035c63700d6) (w 0x16ce704859789a2 0x29a22ddc3071be5 0x186c60345cd8c26 0x13c02885628bd3))) (q (q (w 0x14a2028cafd0286 0xcdc25d81ff162e 0x227439445eb8c9e 0x196e17580228cb3) (w 0x271a330c1a705d5 0x3bc6d6468589b6 0x1a4e0a18145021e 0x72c303832f0ab1)) (q (w 0x1b2e17f829f0536 0x1b4e1e783f71995 0x3bc30b89cb053d 0x12ec2d18c47176a) (w 0x1b7e1af864f0c9a 0x1be60e281c90ae9 0x352a37dc7870712 0x1eb2284c5090a06)))) (q (q (q (w 0x1a5c609470f8002 0x383c2c886748e23 0xc641a785730b7e 0x16460e381c5077e) (w 0x73c56a82310405 0x19d623483ca839f 0x1e7416781211169 0xdcc38485648e27)) (q (w 0x1c4e38987588e13 0x6c00a801f0b21 0x5400f80010e5e 0x19d22c8c7a10036) (w 0xc641df474f8c72 0x1f3e0e281c70f37 0x16fc3e78a1d1c1d 0x16440e481c50ae6))) (q (q (w 0x6c3bc45918f26 0x16443bcc1c9038a 0x107c6a045918f26 0x138c3c581b10af2) (w 0x7240e2884509b6 0x12322bcc0010f42 0xf9a423c4630942 0x76439443e787da)) (w 0x5400f801b03b3 0x1093 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(2,2150098844208105591415719610859524),(4,8389402718),(5,1026920227353051161),(7,990873288660639780),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,3221397509),(20,2213847997219260760069),(22,981897982156251301),(26,999908529421893767),(27,62871669742819887916654734),(30,47830433693703),(31,66800826099900788803485832),(33,13221855373),(40,3800484196624749502471),(41,999917316923924500),(44,876630),(50,1153061709319962744),(51,118209849475238),(53,140203236565127),(54,8523287557252934860935),(56,55530236583941),(67,21761550277852453192908804),(87,139103523373143),(88,999912927468396679),(89,69823015288879),(91,97867675459607),(93,8523309088),(94,28110477059837889536466952),(95,1139537711398584407),(96,6510313552),(97,572010484829118496),(98,1652879341253935148),(99,52292129844532700460974216),(102,810716660591591531),(117,14161494171),(127,1044962122512588998),(138,1801453046631383046),(140,1134991228871409788),(158,29319919473868721944207383),(163,57430765509110586176888905),(165,139103322087625),(179,269902968788186869195566759980),(181,51130847756321),(182,497711744852354372390789259284),(183,6241632277),(184,1153060607929049303),(185,5435873958800129803247055141994500),(186,8523726907),(192,1638467),(197,127006345150599),(199,138001461198887),(212,828761848111333399),(220,1071984270167023791),(221,14610393321808649879584),(222,1035941177416278183),(223,16980385952),(224,9187523510829667180641),(231,56631627194406),(236,6014327699045644009598),(237,10773348927599370608644),(239,548888),(241,98967590576260),(242,125355869642884),(243,125356406513796),(247,1324114368627269638),(250,17114800359),(252,126455515504774),(253,103366442377268),(256,815239503753166996),(262,1031425481885761669),(264,950360688592978068),(266,58830785126470),(267,1806001728584532012),(271,434193),(273,436891499951816712),(275,91816603738182),(276,102266259734690),(286,16980582553),(288,1153052362061512877),(306,4899381273),(310,125906229338245),(311,1062975421308903557),(316,837766849014022289),(320,8264943077023875334207),(325,19949416080169151068422148),(334,29139474219027),(338,144295842370688728500380153070191718359061),(341,12148031641),(350,1121523314164293729),(351,1148544913472413897),(363,69825297096763),(366,1076416942569087049),(367,76775349870719781553152165),(370,557140120699091449401897525384),(372,124258908332187),(373,4026794001),(376,69520835587228885514125462),(380,8389361723),(384,436891499952128008),(390,1139514621721690274),(393,16912982196),(395,905324690440110213),(399,4649056922773817245740),(401,5192923327529778987905855465693365),(402,55528357306373),(404,17114800360),(406,30226355566146064090341384),(407,130300517498933),(408,8560320695475333660825),(415,80273342496835),(417,262470492369517729969126883367),(418,1157563659410440288),(419,123709756686484),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(427,1459208065542299652),(428,1459221259950268420),(433,8560320698774204096645),(437,1026932878649892996),(446,123709756670112),(447,12027736546106405347334),(448,104465954127911),(456,8191322758109539254407),(457,810731505945059460),(459,963883583378350214),(460,1035941177416278150),(461,1035945575865442438),(463,1013430876330262673),(464,9887945740058032709636),(465,16912310325),(470,69521462844087434034200710),(474,4706034071859284243751928628248601),(479,968378385436033177),(481,9297771570875368996936),(482,463918595811434566),(483,4482944898286544998339881313919108),(484,212947752088533837111596621844),(485,16778936483),(486,15053020595190753755202),(488,923326993851793540),(490,38217860717472568246997265673957744706),(491,932334193106534532),(493,262470492369526738817313407001),(494,986377388634980484),(495,896320791397974151),(496,119860593524899),(499,51132458672198),(501,1135030266031128724),(505,56631426015279),(506,139102583545977),(509,140754468741339),(515,130303671771268),(523,38387453479846891496267846),(525,8117472705028484702356),(526,14765711556),(528,3726584616047455150086),(529,55616491349509745386070151),(530,15089828501747556081673),(535,110621398517228527652814911),(541,368672),(543,572017632728301606),(547,9408879922918737887377),(563,9445795929614452318384),(568,1153051262549884977),(579,7423673906959867135798915797467206),(586,968382232652865668),(594,441403896880578610),(596,32038969464750270505459718),(602,14698111124),(607,8388976672),(610,11953940563712092479558),(614,68725986664473),(618,2576175536713622981926657091674158),(630,1576329145255452749),(631,311992929939422362203222278210),(644,9408843898519966613556),(662,14610384314611676856352),(668,15436906723),(672,6641516992599805034512),(676,314467601055266502029913276420),(691,1076488417469587590),(692,1044949476249731207),(693,999887088206897294),(694,16712007833),(700,4827785476535172899332108403269694),(706,136904701452472),(712,8560190059747172360294),(715,123709152665796),(717,17114833121),(718,1012666085185398941849200246788),(719,15436406927),(720,8486502177488483123350),(724,1639370194458083372),(725,1639378441399271468),(729,8449622215535994978509),(732,9335097462319832735945),(733,68723033915437),(734,9408974512256620175567),(738,15089733919008555704326),(739,1648386740299874350),(742,1130521714037350462),(744,2147688453),(747,1148545463832322223),(748,9445746397716005101769),(749,1144045712428351662),(750,127005942497455),(756,13758783636),(757,37389040472561365600772690234596360231),(761,67627347927078),(768,1076416942367760457),(786,1013430876867526816),(789,140754200109240),(795,140203236565190),(798,1143996227424518168),(802,1144052860663316666),(804,37782953708079925550268453),(808,125907571515539),(811,29139205824517),(812,7932789082711437377662),(813,5387097861545668345888),(816,4026736657),(817,32038969460250520578064390),(826,16778977443),(827,1157563659545469103),(828,1157563659545428159),(834,122604070346862),(838,120897083408414749952999442),(841,828761839386173448),(845,1751936540138848260),(846,53332622934041),(847,1769950938648330244),(848,1787965337157812228),(849,6678405983749633261592),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(853,1842008532686258180),(854,7748447747163028619411),(855,9932873797),(856,125908511432852),(858,3350797),(859,68726725271643),(860,108099036648620036),(861,515044718053547161498277707908),(862,1143998427991883828),(863,1153061709319471277),(864,3350811),(867,68009087922303205003894919),(869,8560320682276428357652),(870,981902380337037398),(872,4899151892),(873,628944875140655633598753669294),(874,1787960941393371154),(875,1783483730447679532),(876,110621361574201334557949990),(877,1819512527466643500),(878,1842030525603495980),(879,8449514078011740618805),(880,1044961021792952484),(881,14499618272979467206722),(882,14794766178158820032578),(883,55528558632965),(884,110513268105363),(885,119860794826885),(887,140204712976574),(888,3252549),(889,3318085),(891,490936345016475718),(892,127558852591779),(893,1044962120633180246),(894,3318087),(896,14942340130748496445506),(897,572025878461669447),(898,14610298737421724516418),(899,3219821),(900,77380661150554418940813350),(901,3318097),(902,262472305868950137102397882384),(903,1139528365549494324),(904,16711999713),(905,10939727896),(906,80273342496875),(907,127008023109777),(908,1026900988382969956),(909,311992929976338370547801489474),(910,900800198816596040),(913,1134987379439861884),(916,1143994578694602878),(919,963850593599782998),(922,1035908187637710950),(923,684627416702812184),(924,1008886589873487968),(926,572025879535558743),(927,1139547059999326328),(929,68915560935102387431063700),(930,810728206269186100),(935,140204712845475),(939,13745237663752),(942,136901949825159),(943,140754468692168),(950,15089828501747556081668),(954,572010485164728345),(956,1044962121505898659),(957,454903699236659205),(959,8449491581455825870908),(960,140204444541154),(962,810731502320386081),(964,51682885181459),(966,138003474841748),(968,120953057542197),(970,31133308234815860010696708),(971,990907380232790149),(973,968371787560853567),(975,53330340872217),(977,1139538264174731440),(980,554003234219024457),(987,807167736690847856388574085126),(992,55529901097013),(994,8523301069145355100184),(996,262463237744553761983627837444),(998,262463237818372264577114210310),(999,118208439984191),(1000,125909182521480),(1002,140202833838225),(1003,8412544059460740612233),(1004,1117012568181407864),(1006,1116972980930379896),(1008,1031448023216103557),(1010,887298197302730884),(1016,17114710241),(1024,17114652897),(1031,17614096554156082120646062487361650708),(1037,68727664844845),(1041,89160972718468832499482630),(1042,1324114367955927046),(1047,1116976830361927800),(1049,47834259030023),(1051,9297974255951700541564),(1055,463922444504809545),(1056,68726724984891),(1057,104465954152598),(1058,69827377741886),(1059,51133398310982),(1060,10939998334),(1061,463922444504735766),(1062,563003286044123168),(1064,8560329672983143260247),(1066,40133852315665),(1067,1013432525396541492),(1068,9372085527155850346583),(1069,77380587534781989078499516),(1070,110511187460241),(1071,122060220809369),(1072,1143998428126150782),(1073,1013428127551529110),(1074,115462211281029),(1076,127005942448278),(1077,905324690909896839),(1078,60480052568134),(1080,12950091770787864870978),(1082,17114521750),(1083,810730404755193908),(1084,140200081932438),(1085,1148505876245692558),(1086,140200082030742),(1087,1040449725517078678),(1088,123709488251033),(1089,1153045214564393105),(1090,14765711508),(1091,123709152665801),(1092,936860884424458385),(1093,120960038019220),(1095,140202162569366),(1096,1116976830227611700),(1097,1153060608197492924),(1098,262470492037476332793191841836),(1099,103366442524819),(1100,896315842521899142),(1102,17114521753),(1103,118211594494087),(1105,140200551743650),(1106,139103322169492),(1107,69825498669118),(1108,4665486586532983400160371099746452),(1109,9445872500154973159629),(1110,1153061707440586912),(1111,140202833739929),(1112,140203706269883),(1113,84122774044758),(1114,12349366422),(1115,8560329695525748785224),(1116,3557179412),(1117,9298019301845659697300),(1118,40135395950617),(1119,69827377766453),(1120,13540387581146570522690),(1121,55529364168724),(1122,6778429460),(1123,8191286718314249896081),(1124,75321915809860),(1125,17181909145),(1127,140202833838287),(1128,574464933982412659306904363028),(1129,14899929238),(1130,69827377725500),(1131,136901613223960),(1132,15053034108739421585474),(1133,274854729019115366590001463342),(1134,11073355814),(1135,55529364168754),(1136,1044961022799585444),(1137,108307264643142),(1138,572010484829143110),(1139,81917643235364),(1140,16779067539),(1141,68723033915428),(1142,16712007861),(1143,68725651243059),(1144,14094467165),(1145,16980582632),(1146,43985364615193),(1147,3557163040),(1148,53332622778385),(1149,1153061709319880926),(1150,109961364504585),(1151,1144051210120052760),(1152,262474420603587145679784525828),(1153,8301967182756507205777),(1154,55528894365734),(1155,463922444504735782),(1156,1035946125218201747),(1157,40134322102292),(1158,77077212210567736413929542),(1159,68725986951193),(1160,68727664902197),(1161,67103426624814250410000526),(1162,67627213692964),(1163,101167217803412),(1164,56631627382837),(1166,137454121795771),(1168,1153061709319733421),(1169,626461136084909589234153734276),(1170,828760198239912071),(1171,14430011540),(1172,1148555905367113890),(1173,68723033899040),(1174,43985364631577),(1175,11878760480),(1176,29139205824520),(1178,139648111247486),(1179,490947889351409672),(1180,53327991848977),(1181,40136872591385),(1182,4686022489958167199788),(1183,1148544912062988454),(1184,563017029805252677),(1186,69823804956923239918264470),(1187,68726724976693),(1188,136901345706132),(1189,436899746289025041),(1190,68726255394893),(1191,88512363921416),(1192,141303955308668),(1193,136901815607429),(1194,828761849185280148),(1195,1035941177416278159),(1196,136901815607460),(1197,8117382633035467374724),(1198,69825297104947),(1199,83019436843078),(1200,1148555359906652350),(1201,140203706245310),(1203,1153061709319880894),(1204,53332421566496),(1206,14093623317),(1207,125908846542981),(1208,8302025743298712887456),(1209,33551602663459632861003820),(1210,4026925081),(1211,1044961022799282309),(1212,40134322102294),(1213,140204511707358),(1214,55528894283784),(1215,563000534983155732),(1217,8389001241),(1218,563000534983155737),(1219,68725986730009),(1221,53329870921750),(1222,572010484829044787),(1223,572010485164728352),(1224,436900845800652817),(1226,136901949800601),(1227,636376442466221238246942605344),(1228,10773348927598967717892),(1229,9408668237791386419350),(1230,495452589698629654),(1231,936844940499099784),(1233,127008962584740),(1234,14430027926),(1235,549710364806472495737670254724),(1236,125908847050957),(1237,109960826658825),(1238,60480052568102),(1241,314470321470415540720478142508),(1242,4161142809),(1243,4160954385),(1244,68726255132717),(1245,8486452634593711538310),(1246,6789217068524942598277),(1247,131398552305702),(1250,69827377856572),(1251,69827377872990),(1252,1153045214564835488),(1254,1153045214095073440),(1256,828750302635278469),(1257,115458654150789),(1259,136904701681848),(1260,846777897163571353),(1261,90713736257556),(1262,8523210784),(1263,16980582584),(1265,138553499295951),(1266,846777897163235461),(1267,1153060609606852796),(1270,115461875736729),(1271,1022418282630906004),(1272,118210654806169),(1273,69827377856604),(1274,127008962560166),(1276,495452589698654246),(1277,633902378359342955309231784070),(1278,138551150108844),(1280,131403989008559),(1281,981897982155882520),(1282,76473819184912146277613718),(1283,1148541614467727510),(1285,56631627399206),(1286,463926292795432998),(1288,1040455222471213192),(1290,139103322128532),(1291,1044961022799618249),(1293,101165808427156),(1294,69827377872958),(1295,980486898419940586668629180448),(1296,9445881505702812680354),(1297,138553900974141),(1298,138551887462461),(1299,17114243225),(1300,1130533264211607716),(1301,65894242622850079749456006),(1302,9445881505701738938530),(1303,15302172813),(1304,136904298799288),(1306,2048766033420227578026672261546020),(1307,8486403092793753395252),(1308,119989355976491107170304004),(1309,1153045214564942031),(1310,1823994134646661126),(1311,16912310364),(1312,810732055700734004),(1313,9445795937860856701104),(1314,9261305965378909757502),(1315,495452590168531017),(1316,846777897163571333),(1317,55528894382085),(1318,123707407409300),(1319,1153061709319749822),(1320,7674638256168252833801),(1321,32038969460250519638540294),(1322,56627264954375),(1323,1040429380524892223),(1324,3173137230899041058820),(1325,1148548762098712766),(1326,69825498669088),(1327,9371635122109512187924),(1328,125907840344228),(1329,15101255830),(1330,140204712566957),(1331,1139533865859792992),(1333,14899929298),(1334,2089175),(1336,1117015317564457080),(1337,1139547059596632184),(1339,1144034165945630846),(1340,3557064724),(1341,16912310332),(1343,8389484636),(1344,127008023060630),(1345,68725651243067),(1346,8389607516),(1347,1117010915222388856),(1348,69827176046639),(1349,81915763957768),(1352,37480722203628425615786028),(1353,4161232928),(1354,572024229395554336),(1356,1843415),(1357,262470492148165809933201719312),(1358,2576128491365168170659189658861612),(1359,127008492937417),(1361,2804229396311583113222),(1363,108312969494662),(1364,77380587534781987735273525),(1367,563017030409003053),(1368,436889300592959505),(1369,598083),(1370,69827377455136),(1371,140204712902846),(1372,32038858743756181790359570),(1373,56631627382820),(1374,118210788319255),(1375,222108462825521),(1376,127558852821167),(1377,8523595835),(1378,68725651120160),(1379,8781713155605359304880),(1380,9408902454111484059824),(1381,222108462850094),(1382,436892599463755784),(1384,56631425687559),(1385,56631627227183),(1386,59380540940324),(1387,463924644064911433),(1388,463924644199129120),(1389,487797342877781456495467094148),(1390,262473816140686350512724017158),(1392,64987068151839250660401172),(1393,9445881511203122577584),(1394,59380540940356),(1395,40134724845593),(1396,122406949266705198671249412),(1397,32040297616812779986280454),(1398,463918595274473497),(1399,118210252128422),(1401,563017029805285453),(1402,104465551245351),(1403,314468809722737116885402304516),(1404,8523702366),(1405,65894390187793823386845316),(1406,56631627014151),(1407,1044958822098583748),(1408,120960709066900),(1412,110016861820443818581393452),(1413,1117012568382709880),(1414,2550308869),(1416,16711999672),(1417,16711999669),(1418,1026936177184374916),(1421,108308271325257),(1424,121502545199136),(1425,17181909173),(1426,68725987065888),(1428,8412697197792869286036),(1430,122408425186410819356295234),(1431,119688342092277903713206338),(1432,436900846203641888),(1433,8523849825),(1434,140199679279254),(1435,391853301903335431),(1437,9408965499558397796542),(1438,68723436593188),(1439,8389115936),(1440,118210990350469),(1441,68726725247067),(1443,118211594543302),(1444,118211594543305),(1445,1819524075560099884),(1446,40135395934233),(1447,1044949476249747589),(1448,115461875736723),(1449,1144052860663341242),(1450,8523395679379461947524),(1451,9371914346387263750270),(1452,463926291117498400),(1453,140754603188429),(1454,936844940499099788),(1456,563005485335814217),(1458,97867676196927),(1459,463914747386470468),(1460,56631426162767),(1462,12080947341),(1463,7674638256168252850309),(1464,140202431144134),(1465,53331213099030),(1466,68725651431484),(1468,68725987065881),(1469,53331213099028),(1470,139104932864184),(1471,140204444491960),(1472,1035950524204638342),(1474,122601385640006),(1475,139103322013844),(1477,6789217058628868055173),(1478,55531914469381),(1479,56631627538439),(1480,1819524075560075296),(1481,63778253305456582278062212),(1482,8486470663288422318214),(1483,47833453633555),(1484,101165338599559),(1486,1040455222471213252),(1487,8412544059460740612228),(1488,9335178527112722612397),(1489,120960977502356),(1490,1044961022799421613),(1491,9187550532977523703905),(1492,129757876101284),(1494,1035932380249342126),(1496,1121527164602982497),(1497,17614177713508382658974751463701684228),(1498,125908847050953),(1499,463918595274121235),(1500,14430027911),(1501,1049450876786745509),(1502,436899747497435168),(1503,563003285842878496),(1504,1126026915805282482),(1505,14765670533),(1506,53332488618009),(1508,38387305919405100232097845),(1510,1013431976714698897),(1511,495452590436966473),(1512,1008890439170834528),(1513,69827377520690),(1514,1139536614907412668),(1515,127008761307337),(1516,9408884439714182586569),(1517,1153061709118496990),(1518,69825498636355),(1520,495452590638293065),(1521,1153061707440578750),(1523,8523849820),(1525,6778544181),(1526,8560320690527531335812),(1527,8449514099453962723388),(1528,1031445275040972933),(1529,125908175888532),(1530,1153061708313141438),(1531,140754602811582),(1532,32989308690452),(1533,140204713124047),(1534,118211594543254),(1535,905307647808536721),(1536,17114800329),(1537,752157769398411337),(1538,123153825849411),(1539,14094540948),(1541,4161011729),(1542,131398552535110),(1543,15101255833),(1544,16711950520),(1545,17181909223),(1546,140754200355045),(1547,8191336241416805433486),(1548,123708817047700),(1549,140204444549345),(1550,17614319710183555543598514464727646214),(1551,14899929286),(1552,122060220809351),(1553,999917328668999815),(1554,122060220784775),(1555,14899929223),(1556,16712007905),(1557,1139538264443338916),(1558,572024229798355023),(1561,140752589652175),(1562,76169742915970285777748092),(1564,139102650998985),(1565,139103724937380),(1566,8560329692229227577479),(1567,4161241113),(1568,8389115929),(1570,140204712960220),(1571,125908846977172),(1572,1031445274437263513),(1573,4026925073),(1574,125907571474579),(1575,1013430876330598560),(1576,8389492795),(1577,1013429776953188487),(1579,1153061707440586897),(1580,122060489285767),(1583,1044961021591625926),(1584,125908511482057),(1585,1648386740299874343),(1586,6510067772),(1587,7416311777694326096007),(1588,572013783632502857),(1589,120960708944025),(1590,125908847091913),(1591,97867676172351),(1592,122060489285782),(1594,14899929241),(1595,77380587633858430155210914),(1596,139103590490260),(1597,1044958822098567304),(1598,563017029805056045),(1599,68726255288373),(1601,1044962122311188615),(1602,6789090952341408063624),(1603,1013430876397371487),(1604,118211594469529),(1605,7674566190327542120583),(1606,121504558719036),(1607,519994060654237900811665399933),(1609,3726634152344821342257),(1611,1153045214564942025),(1612,22972247214590536647245830),(1614,9371914347487110922366),(1616,463918595878494230),(1617,8117513257767505510534),(1619,4685936918815998287894),(1620,53332488560657),(1621,68725986893841),(1622,68726725287996),(1623,13429788187545255379012),(1624,57430765635211376213024841),(1625,69826371084375),(1626,8302034716959037333646),(1628,2576128491667288936085707345477676),(1629,1013429776952729733),(1630,1135008823070654488),(1632,53332622811168),(1633,7181320242),(1634,136904701452441),(1635,1026938368556441637),(1636,9298059812248247607377),(1638,1071984268623061157),(1639,1008926177124515936),(1641,436896997912944708),(1644,119687567288493311217205314),(1647,120959769190533),(1648,990907379897245829),(1649,99517749035161),(1650,32947139744644019507281964),(1651,30830043532530256342728708),(1652,1071983720075411495),(1653,572025878663061566),(1654,1463728156904374316),(1655,140203236565158),(1656,3557138452),(1657,123315119627687931564097602),(1658,12148048025),(1659,59926403907592),(1660,32988369035296),(1661,828750302635253896),(1663,8486358059002610696326),(1664,262474420751197132015087747076),(1666,1139536613296603300),(1667,88512363937800),(1668,32038969451241120420904964),(1670,589329282504707858800415850583),(1672,6778363912),(1674,8707908163813707776172),(1675,17114833118),(1677,139103322169540),(1678,139103322169477),(1679,125356473524356),(1680,126455515504783),(1682,8707894651363544957069),(1684,55531914371117),(1685,29140078297108),(1686,4685936917166730846270),(1687,1153061709118496958),(1688,262474420603564631530274086916),(1689,47833655312391),(1690,53330475089945),(1691,1157564204535513140),(1692,59926605307912),(1693,68723033915397),(1694,1008875592206417944),(1695,14832099453),(1696,8302034746646522224765),(1697,129757876101316),(1698,76473118411324069168709764),(1699,108099036849946628),(1700,855785094336774152),(1701,981897982156111924),(1702,1135026966690889852),(1703,53331481927712),(1704,360328107061862407),(1706,67623992074276),(1708,1819512527668027438),(1709,563000534983155748),(1711,68723637968928),(1712,12819202210),(1713,1148541065248735328),(1714,123155436830816),(1715,490925348289396781),(1716,110621398517228526578942012),(1718,69827176136751),(1719,569512871003578977038409326644),(1720,69519875951159203171213364),(1721,77078171616917000564146296),(1723,1153045214430232721),(1724,1117016417612955768),(1726,1148554259388268664),(1727,1139548160047980764),(1729,1677901844),(1730,172884213794315999365151217887529065201710),(1732,9335065932723052249140),(1733,70126184003803232857030790),(1734,144296506903556983148246651605430898327556),(1735,7342632901535245418628),(1737,9150598490336890814584),(1738,97868280283286),(1739,1153045214430601376),(1740,900804048248143944),(1741,262474421489161483201370275844),(1742,1677885448),(1744,589329282504815960586917822598),(1745,4899242001),(1747,75869282704328803736100958),(1749,1153061709319626942),(1750,101167217688724),(1753,1076480171736342663),(1754,125356406513813),(1755,1677885457),(1756,981897982156275784),(1759,1153061706232332450),(1760,1144039658133823508),(1765,9445795942808659026095),(1767,8707908163813707776177),(1768,314473646016437503046470615084),(1771,87971199090824),(1774,1040432680536391830),(1775,136899936329864),(1776,136899936329876),(1778,16980385945),(1779,47830903496711),(1783,127005539819670),(1786,74959046177398833338679416),(1788,9372067513853228646472),(1789,138001461330070),(1791,8560226109437932413063),(1792,1116972980796063751),(1793,16980582631),(1794,139104932896993),(1796,125908712800453),(1799,127558852305022),(1800,124809201172684),(1803,9150485846462619131924),(1804,76473745614119075423453256),(1806,391830761445163027),(1807,2576128493479902830191812697817094),(1809,684626314707345432),(1810,139104932921569),(1811,7379508330746551148564),(1818,120959433744517),(1819,1044961022799741061),(1821,53330475188249),(1823,1139532215585505332),(1824,2069045966237253913933491984211972),(1826,364833905914200072),(1827,125908243038405),(1828,16980336836),(1829,8781690633209578283134),(1830,9150611947249702707220),(1836,137452779569315),(1837,1148557008368713915),(1840,17181909193),(1841,140204443983974),(1843,9445881521098727366875),(1844,140754602811567),(1849,3556974600),(1850,65894242622850078675615876),(1852,9445872497403442348194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c4248b650af1 0x1e1c6d08793038a 0x6c3c981c9038a 0x19d409485cc8af3) (w 0x6c00f80150cb2 0x17360e281c70f36 0x15e2275c87109d5 0x1e6c50e45798b9a)) (q (w 0x1ca22e6c1c5038e 0x5400f85cd0b92 0x19d22e6c5bf0036 0x1e4c3d281c5148a) (w 0x6c2bc85910ace 0x17343d0874f0f9e 0x39622c8c7930af2 0x2d9450e45cd8c7e))) (q (q (w 0x43d085c90f4a 0x15e42df85910f0e 0x15e63c981c5038e 0xc7432683f11b09) (w 0x18bc46a89c70636 0x268c38c8e0f143a 0x7c2c186fb060a 0x1df40e1801b002a)) (q (w 0x16462bc87930f32 0x432cc5830df5 0x1e4c2df85910f42 0x12ec32945918af2) (w 0x160c2b946fb8906 0x7143c985790b22 0x74c38c45798392 0xa6c14f86070dbe)))) (q (q (q (w 0x7c07781090e8a 0x1dda2c8c01b002a 0x14d42a281d31a3e 0x311c241871906a2) (w 0x5400f864f0976 0xc5415846df8036 0x8940e181c70436 0x237c38c47878002)) (q (w 0x181c3c3874517de 0x70c18285910dbe 0x7c00087a10af2 0x1dda2c8c01b002a) (w 0x70c2a946df99c6 0x6642f547878392 0x138c3368d5f0f16 0x170454e89b309b6))) (q (q (w 0x2f8450685a70b86 0xfc42d187870e32 0x18bc46a864d108e 0xc141b987990efa) (w 0x7c00d80010f42 0x7c00d81d9002a 0x1cc42e341d9802a 0x123412d84190e02)) (q (w 0x18c41f38bcf0ac6 0x194c30186050c5e 0xdcc3cc877d0c9a 0x1ca22f5c0010f42) (w 0x1e543368121166a 0x71c0ff807d066e 0xd441d3804f038a 0xc142f585a30aae))))) (q (q (q (q (w 0xdcc3c781c90386 0x1c7400087a10af2 0x543ac87130b22 0x14a2027c01f0036) (w 0x145426d878b0362 0x1824327848d0976 0xe94219855f0c06 0x17ac2d1855706a2)) (q (w 0x1e3c0e481c3060a 0x1f61b980010f42 0x20c42385150e19 0x180c304864f091a) (w 0xf1403e804f0ac6 0xd441d283a707d2 0x1e3c2f585a30aae 0x1e643be81c90386))) (q (q (w 0x43d0830506e6 0x1c4c2bc85910e3a 0x1d6400d8015003e 0x13c29d858e809f) (w 0x7c2c8871d03b2 0x156c30f801b002a 0x13e38987590af2 0x11a409483ad18e9)) (q (w 0xd4429f86fa80fb 0xeb65b48b6683b3 0x1cbc2c8c39d00f9 0x6c2ad801f002a) (w 0xcc69845eb8af2 0x246446f89b91416 0xc6424d833706da 0x7140e383bf0252)))) (q (q (q (w 0xc1423487990efa 0x6c00f80150e5e 0x248a1dfc3051186 0x6c00a801f0706) (w 0x1df628583e08df7 0x19d431d86fb092e 0x1e0c1df87a11872 0x1cbc23485790bd6)) (q (w 0xefe00d801f002a 0x1f21e5c62d0795 0x162447045eb8036 0xefc3c785eb0df7) (w 0x15e42ad81c90386 0x6c00a801f0e5e 0xefe0e181c70dbe 0x15e631c868713cd))) (q (q (w 0x7240e185ad0aad 0x13ae2e084ea8bd7 0xefa36fc4131129 0x13e3ac8713009e) (w 0x1bea1dfc5050ef9 0xe620e4c1c90386 0x1d3c39746fb883e 0x7ee18a81fa8e27)) (q (w 0xc640e281c715dd 0xf641e985cc8efb 0xefe1df849687a7 0x7ea1ecc4bd1685) (w 0x14aa0fdc2250436 0x4d459a421b8996 0x1e3e1cf83e08b9b 0x1e4e26884cb07c1)))))) (q (q (q (q (q (w 0x26123cac1351501 0x50a3ccc4bb0612 0x1adc246479b833a 0x6c405847cf88c6) (w 0x181424840b189fe 0x9dc69c864c9093 0x41c23f42778616 0x14d41f98b588617)) (q (w 0x301c5dd847e909f 0x237a433c2b310a7 0x6b4175486f91de 0x112c22a8a76835b) (w 0xdec1b9808690e3 0x20d44808563040e 0x3872043c82b0fc6 0x1634433437b81e2))) (q (q (w 0xb444ec861b0c52 0x163465087f690cf 0x201c58886291056 0x11fc4f8810f08c2) (w 0x2e7c3eb804902aa 0x1f5e43382a105a2 0xb443eb85870c51 0xb12168c7bd0d7a)) (q (w 0x6a40a146bd926a 0x1e942c687f7010a 0x1dcc0ce87730c52 0x6a641d82a30552) (w 0x148a151c10f12f1 0x3fa154c4390986 0x2aec41540ff871e 0x219e16687bc8faf)))) (q (q (q (w 0x1d5402e80630195 0x17c451789b70d7a 0x1d7418c85870bde 0x254c59186290e52) (w 0x219c44b8773051a 0x20ec3de82d10352 0x1242a681e680c7 0xb461af81e68353)) (q (w 0x153607c8309053d 0x1dcc07c82fd13b5 0x1af617f8d5a8bdf 0xb4623d8bc305a1) (w 0x6a42c58db50905 0x219e0248e348353 0x6a4439c35f17d9 0x6a643381e705a2))) (q (q (w 0x161c168c5af0aa1 0x189c35e8950911b 0x226e0e588670976 0x37e4439c87317e5) (w 0x26ea450c53b0fee 0x15b4429861b124a 0x1e94450839d10c2 0xa5c44d81e713ae)) (q (w 0x22860d787549137 0x226c461c0ef14f1 0x1414638489b8396 0x23be17e81ac919b) (w 0x232a44dc2cf1135 0x226c2f7491b8d2e 0x4b45ab45ef9076 0x226e022847e825b))))) (q (q (q (q (w 0x248e234891f8092 0xa7a031c5ef00c5 0x17be17f8d5b12da 0x17bc41e88c31429) (w 0x29dc09688628bdf 0x230e23488870996 0x13c4704859714ed 0x4fa2cbc46909ee)) (q (w 0x5b60cf816d157a 0x1dcc328889f0e51 0x24ce358804508d2 0xf1c26b83091079) (w 0xa7c44f872901be 0xf1e07784690f4a 0x40c394838b02d9 0x230c40a83c70f7a))) (q (q (w 0x31b41af81cb1266 0x5b6358804501de 0x3bc0b686d10fed 0x72c0778a5f0ee6) (w 0x32742cb8498878f 0x11a41e3847f0092 0x148c21e88a08da3 0x11f425d81510332)) (q (w 0x11a423f8049193a 0x20540b683c70fee 0x12b4016443d8da2 0xdb42fd849d085a) (w 0xeac1d382710866 0x301c23e81cb0412 0x32742a7835110a6 0x1fdc234847f0092)))) (q (q (q (w 0x10f4037816d078e 0x12b42138e08805b 0x10b62348b550936 0x11a423f80490259) (w 0xdb449d443d878e 0x147c26d849d0a9f 0x1fdc1a884bb033e 0x10f40b6802d0ee6)) (q (w 0xf1c234847f08fa 0x20542cb88d2805b 0x50a016c43d005a 0x4b20b6c07300aa) (w 0x1f5a096c469123e 0x27c458a835110fe 0xa5c005863d0ee6 0x11a424281cb03ce))) (q (q (w 0x248c016812d1042 0x10f6234889a878f 0x29dc39484f71845 0x11fc26884cb0206) (w 0x11a421e81e708f6 0x1e945aa87d6887b 0xd4441081cb09f6 0xf1c40a843d0092)) (q (w 0xd1a016c02d025a 0x614068412d88d2 0x13446cb41858196 0x8dc118833c868f) (w 0xf1e2368b50846f 0x108221ec46b08fd 0x1b4617f8c93169a 0xd5c12c82d919d9))))))) (q (q (q (q (q (q (w 0x2d3410183370dce 0x1a94144869a8faf 0x3672144c3570dda 0x20d414480790066) (w 0xb440388330fc6 0x30fa144c60d0396 0x4443cd46ed9572 0x9cc14480850dda)) (q (w 0x182c2a288350fae 0x20f430688330da2 0x18c01688070002 0x169418287e30396) (w 0x201c000883d0b4e 0xc7a144c063005a 0x80c4da82d904b2 0x30fa368c1cb106a))) (q (q (w 0x1c8435282f505b2 0x441e88350b52 0xa24031802d100e 0x1e241da849085eb) (w 0xd7c22e85890222 0xbfc19a87f70daa 0xbe432788f50dae 0xbd41f883ef07d2)) (q (w 0x1b4413d82730eaa 0x201c000883d106a 0x20843068607005a 0x205217ac0630512) (w 0x6ac3fb806f0fa2 0x9d411b8b4d0412 0xa2441081cb05ea 0xbd612a831e8513)))) (q (q (q (w 0x193219ac33d0672 0x20f43038289060a 0x18c01688070002 0x4182883c8513) (w 0x25d4031802d100e 0x16a40078832876b 0x209234fc7070d3e 0x183c068853500de)) (q (w 0x16a429d800f145e 0x1a7c3648a3d0e4a 0x1acc0b981cb01de 0x3c406e400f8d42) (w 0x379c007811108ca 0x131c40a81b308be 0x210416d84bb07e2 0x1d5418f82f90c66))) (q (q (w 0x20d413d82750ba2 0xce412a82710fc6 0x441e8305033a 0xb44038289076a) (w 0xa7c31e400f80c6 0x37600781cb01de 0x1f843e8808d0e51 0x25406841738ca2)) (q (w 0x9c413d8755036a 0x11640b98a2f067a 0x13841f48a9a82e7 0x18c432980090a46) (w 0x131c19e864f04f6 0x20d41ce8173102a 0x441e83050fc6 0xbe4207889482e7))))) (q (q (q (q (w 0x148c6a789690012 0x103c2464289898e 0xb6e1f48441081a 0x14ec1d48a2f14a1) (w 0x1c9c44a85a906de 0x1bc35d43b58dba 0x20841d581e103ba 0xed41f18b6107de)) (q (w 0x1ef455f870b05b6 0xbe432986030c62 0x20d43278d5b16ea 0x9cc13881cb0fc6) (w 0xb6e13d875504ea 0xe9a122c2450085 0x34403782050686 0x13042418351048a))) (q (q (w 0x117c16d84bb0992 0x3741448815036a 0x9ec13982750eaa 0x5cc3fb833d04e2) (w 0x72c3f18835060a 0x40078773107a 0x376031802d100e 0x12ec265887105b5)) (q (w 0x11b4080820908fa 0x25404487f70e52 0xc140e5806f0076 0x5ce40a8001107a) (w 0x32411d8041014d 0x29dc43880ad019e 0x31a11dc4d10996 0x1ca45b681e30152)))) (q (q (q (w 0x21840a881010212 0x20540b9823b10ce 0x18c0d081a50eaa 0x3c3b9802d100e) (w 0xd62007c0dd0332 0xc14625402d87ca 0x31e430820080c7 0x6d43aa830505d5)) (q (w 0x376000883d0332 0x1c140a883e91191 0x1a84318840b10c2 0x744327865314ee) (w 0x11f42f784bb0996 0x2b6c39480d308da 0x1fdc1a883651a66 0x20d43d28bef0efe))) (q (q (w 0x20f417f800f0fc6 0x1ef410f87550002 0x1f020b9c0dd018e 0x5cc410886f0d5e) (w 0x20f406387bd05fe 0x21a063c00101ba 0x2184139833714ae 0xa0c3058285050e)) (q (w 0x12c10f866303a2 0xbfc394829f0536 0x3bc31e810119e2 0x20d4000883d018e) (w 0x31d2043c1390fc6 0x3bc31e8dc10b2e 0x31e04388070272 0x301c53b84f718e9)))))) (q (q (q (q (q (w 0x201c063812d08d2 0x13c46384087810e 0x3762828e08818f 0x23ca096c3610615) (w 0x40c23e41738b0e 0x1634479420188da 0x114071834a8477 0xb6e27d89a6848b)) (q (w 0x2b8a175c1b102b1 0xe4c063430b8d1e 0x11bc265847d1786 0xd6c6b787b08687) (w 0x193a1dac7b306ca 0x118c31884ab02ca 0x131c66c87050a3e 0x11be00487ba82cb))) (q (q (w 0x165e24284ab8e1e 0x5e432982390139 0x1b0435a815b060a 0x165c26e8519079a) (w 0x10d426382f91956 0x1ed4242870f0f76 0x56c0bd409d8f4e 0xf34018802f0d82)) (q (w 0xbe1aa8cd30a8a 0x272018c4c70181 0xbe3da87a7005e 0x2760be80d702f1) (w 0x28e406d8d4702f5 0xe8404e8519033e 0x1ad40178003000e 0xc421a8165079a)))) (q (q (q (w 0x180c31885a50b4e 0x32ac17c864f0ca6 0x131c3d887b50f4e 0x1e2c58c5e8007) (w 0xbe57d8383002d 0x352a018c3651831 0x189a04ec4550896 0x352a06bc13911ae)) (q (w 0x59627b815b89a2 0x1d120bcc1b51aed 0x188a08ec127023a 0xbc24d417b8b0e) (w 0x11a461c88d30a0a 0x8ec3d54239826a 0x1ddc11c43838f76 0x12ec34e875a8743))) (q (q (w 0x1eec0b980ae8897 0x43222ac383073a 0xe6459485198022 0x11a424d8bfd1212) (w 0x380c0b9875f0546 0x1eec09c819f0d22 0x11543d68383073a 0xa8c46b89de8547)) (q (w 0x365c6a542a38f76 0x11560b889cd1b12 0x165e22484531a95 0x17be09b812f0e89) (w 0x2bc3d68a631a3a 0xa8c3d78383073a 0x1eea1c1c53b0f76 0x1ec415187af1c0a))))) (q (q (q (q (w 0x161c60d42a38706 0x18f61ca8bb88707 0xba430e84b70c89 0x16ce2d98d4a896f) (w 0x1264259c4b30c39 0x1872071c0df01c6 0x11fc257842d01ce 0x14dc23480e308fa)) (q (w 0x10b62d78d4281cf 0x4c073469f9c12 0xe5408e849a81cf 0xe6208ec745021a) (w 0x1abe2848b7118b2 0xdb424e87770929 0x1ace0428351074e 0x1ad603d80730d41))) (q (q (w 0x1aee31b806b072d 0x302360c4cb0b2d 0x1b043d784bb0866 0x1b062d88d428183) (w 0xe92364c6f10989 0x6c422a46d1946e 0x1eec15187b90e1e 0x1bb62848bda88ab)) (q (w 0x199633385df0cc9 0x1c1e282850b1a95 0x1c3a3afc12317fd 0x191c15187b90742) (w 0x1dfe22d8c568743 0x3fa3ebc0931725 0x10bc33940ff8af6 0x19bc20a83a4885f)))) (q (q (q (w 0x322a20ac4e5086a 0x68c3a0866f8112 0x8d45488a5d0332 0x14d457283ad0a8a) (w 0xf8c1fb84010f66 0xd441b5811d0e8a 0x11f423d8bc30202 0x1eac3d384691c7e)) (q (w 0x1ee438787b10742 0x115208ec6470546 0x191c08e87af1a6e 0x68e3438b5a823b) (w 0x1aba1d6c11d0f7a 0xe841d68d4b0dda 0x191c15187b90e1e 0x4743de86870c72))) (q (q (w 0x139421a851c823b 0x151c1198cf8875b 0x14aa119c1ab046e 0x126a1fbc52f0182) (w 0x4bc1624455872a 0x41c4e944e5852a 0x121433588768a57 0x26a408e45458246)) (q (w 0x6c426c411d89ae 0x544603847d096a 0x474383454781da 0x2ccc3dd411d88d2) (w 0x48c2348bfd023a 0x4762a287bd18ea 0x11a408e88810f5d 0x1516471847a823b)))))))) (q (q (q (q (q (q (q (w 0x309c46980df0695 0x47422546af983e 0x5943d7444b89b6 0x59644284ad0896) (w 0xd7c1b486b30f55 0x1262225c11d0eb6 0x11a43d583610bde 0x8cc54846b382ca)) (q (w 0x10e438b87b315ca 0x38fc5e2819f14ba 0xeb43a08be70f76 0x112c3d886b31562) (w 0x1d6c3d787a70976 0x11f41a88165023a 0x596234847f08d2 0x11a450a8be70f75))) (q (q (w 0x11a423e81650976 0x147c26d8a6a82cb 0x12ec26887af033e 0x8ce08e875b08d2) (w 0x97416b83031129 0xb5e3178673138e 0x11a424c84db16f1 0xeb63d7811d0eb6)) (q (w 0xeb43dd83a11c4d 0x3bc08e875b0f5e 0x6416d43ad82ca 0xf3c3bb8047021a) (w 0x59408e847b073a 0x11e23483ad0466 0xb6e23488870759 0x11e16d80470f55)))) (q (q (q (w 0x8ce11984530c49 0x1d6c1198199027d 0x11c08780ef023a 0x4743c2423382ca) (w 0x43c11987af027e 0x3bc08e875b008e 0x6428c404782ca 0x1d6c0cf80528467)) (q (w 0x1c1c08e816501de 0x13dc6a54053808e 0xfc31242db89e2 0x1bc3a0809d015a) (w 0x4fc0a081990336 0x276077811d0eb6 0x1d040d9803f12e1 0x10ac20f806f0102))) (q (q (w 0x6642b58c16807f 0x10ac3d5803f028a 0x274087849d10c6 0x352c077811d0eb6) (w 0x14c3d782db02ca 0x4741a1403f808e 0xfe02987af007e 0x1ef2023c22f0675)) (q (w 0x23ea029c03f0a1a 0x18e433f8c7704d6 0x2f0c3578884813b 0x1a1c04e416588d2) (w 0x4ce0998390845f 0x1ddc25d805302c9 0x56e265815a85b7 0x159c31082b90d01))))) (q (q (q (q (w 0xfc19487bc8573 0xae434586268687 0x307c61388d30686 0xae601f87bd0f72) (w 0xd0e1b084951501 0x1b6046838d00d9 0x14d456980510f91 0xeb620683c48723)) (q (w 0x1d8a1e2cd250811 0x156c1ea440981f2 0x1036015835687ab 0x112e1cb84271675) (w 0x1f7a24ec0f91189 0xe34641450d8002 0xab415d86ac8a33 0x9ac1644567851a))) (q (q (w 0xe5a0dcc1f30372 0x10a40978021142e 0x642ba85730592 0x11b430e82e70c86) (w 0x159a135c537051a 0xba4171826b0206 0xa3429b846d0c3a 0x92c08182b084d7)) (q (w 0x7cc11481dd0aa6 0x9ac00f828d0a6e 0xa9c2d8855285d3 0x37c0dc82c50452) (w 0xba4135801f051a 0x92c15845678a6e 0x822b5c1dd0aa6 0x328a310c5b90c76)))) (q (q (q (w 0xe5c30e862116a6 0x175c0dc812f01d2 0x10a42b3856b0452 0x9ac17485750ae6) (w 0xa3429b8019003e 0x6e60e18c3a81d3 0x72135c1c90ef1 0x18742358e0905a2)) (q (w 0xe5c03482c905ce 0x2e94114828d0ade 0x172c13585371582 0xb2c573873685a3) (w 0x78438e834d128a 0x7dc0f485370396 0x15544bb834885cf 0xab40778d8285d3))) (q (q (w 0x43c15d8c8f0e6e 0x2a9c2d682e70e46 0x187417185c9001e 0x7dc17481e1069a) (w 0xa3407482d10aea 0x14dc5608ba50452 0xba4553855104d6 0x14dc168857503ee)) (q (w 0xba2168c26b01d2 0x15c40fb834b03c2 0x9ac07485370ae6 0x15442f083b085c7) (w 0x14641b1835f0696 0x14dc13582e305a2 0xb463ca826b81d2 0x27d439b81e915cd)))))) (q (q (q (q (q (w 0x2a9c1a5871d13e2 0x3a417481cb03c2 0x3a6168853704d6 0xd44635893b0eb1) (w 0x15546778b5306da 0x89437c81b90f06 0x187407481c3038a 0x14dc146826b08d2)) (q (w 0xe5464140e985a2 0x3a629b826b01d2 0x6e60ee830f0561 0x1542074c57b01d1) (w 0x128446d42259c12 0x19cc33882570832 0xfc43238a7b066e 0xbfc46a862f1222))) (q (q (w 0xb460af80ec84d7 0xb8e080810707ad 0xb9e34b8ceb0ec9 0xe45d3861708fd) (w 0xedc22e85e5012e 0x1a8a174c5830762 0x9ec031430f8206 0x21ac0c182c6872b)) (q (w 0x14420c1c1f700da 0x58c5ce819110f6 0xd2c1ee8349016a 0x274408082e3012a) (w 0x60c540815302ae 0x2d66ee821d0432 0xa54076817f0585 0x196a0bfc46d0202)))) (q (q (q (w 0x352c0cc81af05fe 0xf741e882ab016a 0x54a05ac31707ae 0x2d20bfc10102fe) (w 0x146205ac17f0306 0xc642c182c90c32 0x12e20bfc1f70672 0x11e40c58189031a)) (q (w 0x184430c86171b66 0x14646ff8577076e 0x160c04681f7071a 0x2340cc815100da) (w 0x1f72036c30502fe 0x1b020bfc101020e 0x6c41be418386be 0x6360d080228313))) (q (q (w 0xccc437816f1189 0x1d342a081d30412 0x2540c686510342 0xb2c1ce806f0126) (w 0x6945088cce831b 0xb8c1a583d107ba 0x6340a88101020e 0x160c1db418d8332)) (q (w 0x1baa171c34b0692 0xd842c183bb087a 0x11441dd4317820e 0xa542a3433386b6) (w 0xc5c171846d0202 0x4e402781210c8e 0xc140c6833c85c7 0x9c40908139009e))))) (q (q (q (q (w 0x120c2028403049e 0x79c046815306b6 0xc4c0a880930ca2 0x57411486470556) (w 0xa546f7846d01da 0xe5e09c804f0242 0x1a3c25d88d5010d 0x1114120841b07d6)) (q (w 0x160c1cb80210b96 0x8a405a82e3029a 0xc146f7815f02ba 0x11b4080829501da) (w 0x48432380130032 0xc5a043c139009e 0x634043865b0126 0x48405a806d060a))) (q (q (w 0xb8a043c139009e 0x4840368087012a 0x1d4413d8c4a810f 0x1b417f817f17fe) (w 0x331409080870f72 0x1b609c804f0556 0x21e12a83e91129 0xbe419e83390ca6)) (q (w 0x3e43ab40b5958a 0x17446f386a0829b 0x35a41f888c082ff 0x128431788d50c9a) (w 0x211420c862f0c9e 0x47c211418d943a 0xb8e1828e3a823f 0x5400f80010e25)))) (q (q (q (w 0x318c43643178036 0x31043d043979416 0xc5e18c804f062e 0xc2c5ed82611251) (w 0x276344809c84c3 0x18b43018c0d0d05 0xcdc118864c8617 0xd541d243038606)) (q (w 0x165438084110b52 0x27cc1f486f68807 0x3544350440587ce 0x119444a84030822) (w 0x271c249848d08c6 0x1b7436b8cb90e4e 0x9744e344038db6 0x13443ec441b908a))) (q (q (w 0x134c53344238996 0x11e62808d62887b 0xc3a0e1c1c30489 0x6cc48142458212) (w 0x12e626885d8861f 0x25ca288c6870d7d 0x187c70c45198b2a 0xffe1ff86d28a83)) (q (w 0x1b1a14ec0f30539 0xc8c33445478262 0xb9627f82e48647 0x14b22b3cbfd1151) (w 0xd04196452d94fe 0xb5e57c82d6865b 0x2d2152c19f0549 0x164c06640b594fe))))))) (q (q (q (q (q (q (w 0xd761ae842c819b 0x10b6347863f1ccd 0x28822b5c5a31389 0x330c1e6456f9146) (w 0x44c088876d0516 0x15de07487aa8ae7 0x1ccc1e684e7085d 0x8644fe45d999e6)) (q (w 0xd2c1a68c888c43 0x18c4250864e8c4b 0x132c2688db88cb7 0x19ce0d08c0a8cd3) (w 0x271a344c4130e05 0x1592351c411081e 0xe9a357c25904ba 0x25ea016c3a9005a))) (q (q (w 0x63e2df8563031e 0x1eea10dc4f50435 0x21459186b39ce6 0xd143fa891b0ee2) (w 0xd1473046bf8a26 0x24621a2c6bf0a26 0xb342c246bf86a2 0x1b061b489268b0b)) (q (w 0x1b1e23584cb1769 0x1d4c369c1af02b1 0x1b4e08286d28ddb 0x1fd44ec861b10c9) (w 0xcf410482ef0106 0x72c369875304f6 0x6640ac42098f76 0x8263dd81050412)))) (q (q (q (w 0xacc17781ad0dd9 0x41608282970412 0x27943a982ef0359 0x2652082c105011e) (w 0x24c61a4209852a 0x18fc283867e8da7 0xb8431082288ddb 0xa44356889712aa)) (q (w 0x2e2c08c42e188da 0x5660a981590d5b 0x9ec0d680bd0a45 0x1c8c04487531992) (w 0x1bc3d082e1034a 0x23c0448722817b 0x190c2358bc08113 0x2f5c1148d4d0526))) (q (q (w 0x60c29b87a11582 0x1ab40a942e186ba 0x204c08481b105d6 0x4240ac42eb8596) (w 0x1ba436941598596 0x462321c10902aa 0x5641758149020a 0x14ac01d8210820b)) (q (w 0x55432180bd0212 0xbac0848139197a 0x6bc08f40bd820a 0x147c26d88d2820b) (w 0x46616d810f0356 0x47e09f84250289 0x5263d58c010f71 0x1ec41cb884f0189))))) (q (q (q (q (w 0xdb409f80ef0d62 0x126424b87b3021e 0x147c26d840f153e 0xfc5e28ac505f2) (w 0x6ac3da82db08d2 0xc1405a40c58f56 0xe8426387ba82b3 0x21a212c7ab05d7)) (q (w 0xce45628523081e 0x2419e86530cb6 0x1ed417c8305034a 0xbac1d087bb0f4e) (w 0xbae22c88ae810f 0x1eac17580870f5d 0x169c69489c4810f 0x106e271841a8a57))) (q (q (w 0x1c04398839702cd 0x121e30484868c87 0xfbc325862d12f5 0x1b8c2618439074a) (w 0x136c3d387b50e56 0x138c3de84dd09c2 0x34c69089128d5b 0x1ae4458863f1bf6)) (q (w 0x43c09c832b12f6 0xea41d2804d0056 0x1ef426d87b306e6 0x190c325402b89c6) (w 0x1eec01584390a2a 0x12143d387b50e1e 0x156c26e84e109c6 0x180c105825106e6)))) (q (q (q (w 0x16c46e785f88057 0x1ee43458587145a 0x1ef426d87770056 0x1ec4299825109c6) (w 0x7ac2b1402b8a6a 0x21f2015c02b06e6 0x1a0430a868b05a6 0x136c015832b12f6)) (q (w 0x328408784e30f7a 0x16fc0f585648057 0x21e2015c3730056 0x16fc2b281e905a6) (w 0xdcc650810f0c3e 0x37ea069c4e30f7a 0x1ab44bd85c7044e 0x43c195802b01a6))) (q (q (w 0x121438787bb1942 0x1ef427084db06e6 0x1ad4180402b89c6 0x121c395872d0dc6) (w 0x138c27084dd0056 0x2edc1b987a70f6a 0x146c34e402b8eb6 0x2ecc1d380331216)) (q (w 0x4f41d68439010a 0xac41f849308c6 0xdcc3ad87a70f6a 0x1c3413b81668057) (w 0xb5c1d4877b138a 0x1c1408986b50d42 0x1ed420285c11096 0x121438787bb0f4e)))))) (q (q (q (q (q (w 0x157c23284630c0a 0xea2069c60906e6 0x1cb437186b51c8a 0x24b209ec5c70e56) (w 0x1ed4069813d0822 0x96c23284630f4e 0x18241b985630abe 0x1704372811481a7)) (q (w 0x11942318373080a 0x4f628083f6822b 0x6c43d7420b8d1e 0x165c1208260844f) (w 0x1ddc2e4842d0d02 0x1a3c1fb42518d1e 0x1a3c64b425b8f5e 0x47c37a840c84c3))) (q (q (w 0x9de6f38aa31932 0x18c43198573091d 0x66409e42d78c0a 0xc061ca8740827b) (w 0xd1c42b44118366 0x145601f87ac890f 0x281c105810f1a0d 0x146e01f84690f7a)) (q (w 0x1fc42df85c91ae1 0x157e042851b0f5a 0x14ac48045738f7a 0x14d45db8a0d0ef6) (w 0x1e9c3da87b3146e 0x25346c64603873a 0xf0635585d90782 0xeae1a9894d0755)))) (q (q (q (w 0xf043b680f10281 0x24b447a837506aa 0x50604283ab0bb2 0x152427381a70e19) (w 0xeac2ec876d0286 0x1b720d3c7a70f6a 0x69c3738a89155e 0x180c2ad85d90282)) (q (w 0x1e9c3da85730c5e 0x146c3d683ab0a26 0x1f543de4141810a 0xea421b86a30e82) (w 0x504205836f02b6 0x506042851b0f5a 0x20920d3c36f1599 0x1b3c30783d90a7a))) (q (q (w 0x1a9c1458bb305ae 0x4e401587a70f6a 0x5043d781a70756 0x33a410241a7810a) (w 0xa2e5c681d50a66 0x4442458489034d 0xdb41ba828b16e6 0xac3d985c9010a)) (q (w 0x5060a087af0272 0x1d043de815b0fa9 0x10d421b86a30f5e 0x123423187050816) (w 0x1c3c3dd87a70f6a 0x139c2b9415b890a 0x103c66c87050f5e 0xea43d387b502b6))))) (q (q (q (q (w 0x56e49d8353010a 0x66c20784630e19 0x44c2498491033e 0xd4c0ad86a11bce) (w 0x2e5c49d877b0752 0x56e04287a70f6a 0x2eb20cdc3670905 0x9fc13c41a79402)) (q (w 0xa8c208848684f3 0x1044151428b8d2e 0xa2e34b828b07ee 0x1d6c1ce80c50545) (w 0x31614587af023a 0x314029861f0571 0x4440bf8cd880a7 0x1ed40a28979054a))) (q (q (w 0xa2c3d781ab0f4e 0x148c21c8435010a 0x1ebc02987ad0356 0x2a2c24140c58516) (w 0x21406284bb054b 0xa2c3d783510356 0x1e9c70e8276818b 0x3bc26187ad0356)) (q (w 0xa8c02983510906 0x12ec062828b0f5e 0x11ec0d486e084ef 0x2fb401d88e08353) (w 0x263c3de42b98c2e 0x1eac2c682770652 0xa2c3d781ab018a 0x2112062c0530f5a)))) (q (q (q (w 0x12f454a87011696 0x21343d387b50eea 0x6ac317881b09c6 0x1eb4151828b0f5e) (w 0x28dc49d427780a6 0x1ef40fa8c010292 0x187c3d680c504ee 0x133444a40c580a6)) (q (w 0x138c0d585210872 0x6a20a4c8e508c6 0x5243d5835f1642 0x6ac4ee87a70f6a) (w 0x1ecc61688450636 0x138c4e385bf1762 0xca43de862f0f5a 0x14c06287b10b0e))) (q (q (w 0x52614587af0546 0x1c1af80c10351 0x2ec40a4836d146e 0x1ef427189c70b7e) (w 0x3143d885870652 0x1eb414587af0546 0x265c313400780a6 0x131c0d280530f5a)) (q (w 0x235c14587af0546 0x13845984007800e 0x14cc300867c80a7 0x8dc4e240c58c22) (w 0x17446f38af68293 0x1e9c3da8305033a 0x4e43de80bf0f76 0x1c3a05fc7bd0a2a))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c00387b9023a 0x117c29441a9817e 0xe5446a87410976 0x6a43dd81b1060a) (w 0x7d605f875b0f7a 0x40430d818b0e89 0xc42d98319020e 0x215c27f84f5108a)) (q (w 0x1eec3de81f509b6 0x1ebc05f875b0352 0x544047830083eb 0x34fc2414277820e) (w 0x14a426d893c8517 0xe9c268845306de 0x1bc145835106d6 0xb22145c62f02a2))) (q (q (w 0x1d040fb83190a8e 0xc141ca8745031a 0x1eac13b828b0202 0x4840d8881b00da) (w 0x1e9c3da811d0f5a 0x2fc3ad862f0ab6 0x6a43dd81f50f62 0x11ba0d4c7bd0f5e)) (q (w 0x7d63d6870f09c6 0x1c3dc81a9023a 0x2fe05f875b0f7a 0x157c3d781ab0511) (w 0x56c68881410426 0x1eec3d387b5010a 0x1eb400387b90e1e 0x136c00487ae8283)))) (q (q (q (w 0x18644fd86830d1e 0x24fc2b881f70c22 0x160c16985c90eee 0x1eec3ad81410f56) (w 0x2fc00387b90e1e 0x136c12887ae82b7 0x44c6f384930356 0x17ec2d18c508353)) (q (w 0x1d041388abf08ba 0x1ed435383951306 0x1eac2c185c90f4e 0x1ee438787bb0282) (w 0xe02109c0bf000e 0x7543a28205052a 0x6a4109802500f2 0x56c1b6838d172e))) (q (q (w 0xb4c0a087ab0b06 0x1c3d680bf0eb6 0x1c3c03687ba80f3 0x1b603c80070f72) (w 0x184c2308b850d05 0x1ebc113820a8283 0x1eb4182800282b7 0x1c3dc870f0f76)) (q (w 0x56c29d806d0f56 0x2472001c0bf00f2 0x14dc0c182291252 0xdb40a0857f0bae) (w 0x2fc3bb85c90c6e 0x1b600187b10f5a 0x24a42d88ccd0aa5 0x1aec0f9844b083e))))) (q (q (q (q (w 0x33bc035857b0c6e 0x1b405f87770a6e 0x2fc2e480030f62 0x6ac08c89788007) (w 0x1d6c042851b0f5e 0x11445a7406b823a 0xafc2c183890a12 0xc05f806b0f56)) (q (w 0x1ac2f7887480d7 0x2fc19580bf0006 0x1ae06c860e8007 0x452036c1db14a9) (w 0x20fc30480d315a2 0x1ee43d387b51096 0x20c3a04079800e 0x14a4219845f0752))) (q (q (w 0x12ec620875b0362 0x136c33684d511aa 0x1eac51b840500f2 0x1eec28987a70f6a) (w 0x1eb400387b90e1e 0xc3d985c3007e 0x6c4620875a80f3 0x1eec42284db1a82)) (q (w 0xfc00387b90e1e 0x1ee401f81f4817f 0x32e46e840d3800e 0xc6c18e823101b3) (w 0x1e9c3da8c411306 0x221c03c41158c5e 0x12ec3d6847b076a 0x34c3d7830511aa)))) (q (q (q (w 0xfc38787bb0006 0x1eaa03cc0070f72 0x14a421984590da2 0x11ec1a8807910ae) (w 0x132408a875b0362 0x23544e284bb0982 0x1ecc06987af060a 0x1c3c3dd87ad0006)) (q (w 0xfe00387b9007e 0x148c5de84350169 0x131c0d28305010e 0x1c3c3dd87ad0f4e) (w 0x1d6c00387b9023a 0x2f1203cc03f0f7a 0x1eec0d587a702b2 0x1eb426e84e10742))) (q (q (w 0x1ebc3de87ab14da 0x1ebc01f8079084a 0x4661d683cc822b 0xe843dd81150011) (w 0x148a08ac7ab0f5e 0x131c18280b5816a 0xb6c01587ac823b 0x50600387b90a3e)) (q (w 0x2adc2538a850f75 0x1e9c3da832b09de 0x50426d803f0f7a 0x148c21a84390272) (w 0xc3d987ad05b6 0x4543d780790356 0x1e409c81150056 0x1ecc00387b90f5e)))))) (q (q (q (q (q (w 0x128438d402b8006 0x2043ea874080f3 0x1ed403c83ad0752 0x144c01f87bd0f4e) (w 0xdcc1f384bb0056 0xc3d982db0f5a 0xcf405c874080f3 0x10cc2948305036a)) (q (w 0x23c41a883a5074e 0x136c01580790eb6 0xdcc38787bb0976 0x1c3dc82db0f5a) (w 0x151203cc0030f66 0x1e40cc85290866 0x12ec16d87ad06e6 0xc3d984db0056))) (q (q (w 0xfc12d87bc80f3 0x66426d802b0a26 0x276269809c8103 0xdb451b8c1f0f59) (w 0x94c12b85648173 0x14d456b8396822b 0x1adc207871a8283 0x50439385a9098a)) (q (w 0xbe456286dd0e66 0x1c7c276852d0de2 0x144c3d387b50dba 0xcea0a0cac505f2) (w 0x50408ac6af022a 0x1ddc04e87bb0102 0xe7405c80790f66 0xfc3de802b09b6)))) (q (q (q (w 0x2b1419a40798006 0x664105408185f2 0x1ed425d83050102 0xac26d809d0f76) (w 0x9843bb803f0f7a 0xac26d80790f56 0x19fa03cc03f0f7a 0x18b419c83190d1e)) (q (w 0x27654c802a8103 0x43c195818f179d 0xdcc41f884b0c12 0x193a05cc0030f66) (w 0x4f425d83050102 0x1eac3dd868f04c2 0xac01f87bd0172 0x27438787ad00f2))) (q (q (w 0x1ef428080070f72 0xeca015c02b007e 0xfe66f83610182 0x11dc63381b50601) (w 0xfc1d98a410e8a 0x1ddc1b68a370fae 0x1eec3d6846d0006 0x1c3dc84690e1e)) (q (w 0xfe015846b0b2e 0xc6410580bf0f79 0x7a43a082c9036a 0x1f443d88a0b072a) (w 0x11b430d87770fae 0x1ecc01f846b0b2e 0x11a438787bb0006 0x1e600387b90056))))) (q (q (q (q (w 0x6d40a884750a51 0x1c3c3dd83950e82 0x20600387b908d2 0xc141ca865b0e19) (w 0xea41d3840f07ca 0x20fc26d808100de 0x1e9c3da80790f56 0x1eb423080030f66)) (q (w 0x1ee4234870f0f76 0x11ac2cb8513000e 0xfe090803f0056 0x352c2f180610861) (w 0xd841ad85270e8a 0x165c1dc83b308e6 0x123c26d846b08da 0x32843d5849106da))) (q (q (w 0x118423487ad021e 0x18600187b30056 0x43c030806f0f35 0xb0a030c03f0eb6) (w 0x186c620831905a6 0x11a438787bb0eb6 0x1c3dc803f0056 0x7a44df403f80c2)) (q (w 0x1ef426d8b3512f6 0x328408780d3107e 0x184c00187b306e6 0x11a43d684610c36) (w 0x18601f87af0056 0x1ebc01584690955 0x1e600387b9007e 0x25ec0d3808705a5)))) (q (q (q (w 0x136c27187bd0656 0x186c309800300f2 0x1c01584690f5a 0xe030803f0f5e) (w 0x1e2618af30a39 0x101a015c1a50239 0x10ac4ab403f849a 0x1e627e89c880c3)) (q (w 0x20625684d70d99 0x1b32043c3ed1281 0x22aa04ec4f309fa 0xb2c6d640b98d2a) (w 0x30600087e6817f 0x1152069c4d10335 0xbdc541411d824e 0x4f625d886e824f))) (q (q (w 0xec20a0c4d11115 0xc244e24159870e 0x17402d82c682b7 0x176155800280b7) (w 0x1ff20c1c0bd0ee1 0x43fc418f8002 0x69e00087fa8337 0x10320d4c07f0299)) (q (w 0x76e56a8abb07de 0x7d623588e708f9 0x82e4ee8d591721 0x15f417042138d4e) (w 0x9360778b7a844f 0xc11382650fe9 0x15f42b6877101d2 0x12ec0fa8224844f))))))) (q (q (q (q (q (q (w 0x3a400182ff0d7a 0x177c29b85530396 0x2e9c2e58227182a 0x1dc20fac57d0a6e) (w 0x380c0fa42278ada 0x94615d849a83eb 0x204a12dc6071221 0xcbc68a4277868a)) (q (w 0xa2607480030a6e 0x15441af82650fd1 0x1d9431782890b62 0x9dc29b8781102a) (w 0xc2be856d1c06 0x7d60fa871101d2 0x1e4212dc25b0535 0xa2617f813d827a))) (q (q (w 0xa2e1c7850b093d 0x1d92151c00b0005 0x20242c0856d093a 0x2c4c00142ab83ea) (w 0xaae2c08c290556 0xafe167873d0ec5 0x94615582bd04a1 0x2144be816d19cd)) (q (w 0x24f41b78402858f 0x7de0fb885085af 0x2ca216dc5810ad9 0x74c09a88cd11ce) (w 0x94400188b705fe 0x1f9c2348629059a 0x9462c081f50fd6 0x3cc07d8beb058d)))) (q (q (q (w 0x2140d581d3028a 0x2ff41268b28858f 0x7d42348135119a 0x4f446b42e18556) (w 0xb843b38629060a 0xb86128858103ea 0x1fec3b182c70545 0xaac0fa855b05c2)) (q (w 0x1aca128c2db04a2 0x1dc40fa800b010a 0x304c34887f505b6 0x339a005c2510556) (w 0x74c14e8b7b01f6 0x2cdc58882cd0006 0x1fd411381ab010a 0x7d42ad881f0fbe))) (q (q (w 0x2c60986910b02 0x138c00442278556 0x89c155800b04a3 0x1d8a113c5850017) (w 0xd0c174429d8ada 0x12141c4863d0cb2 0x16042b68c130556 0xb6e3308748858f)) (q (w 0x201414e8cc70a99 0xc609869103ea 0x2c1638581044e 0xa742c081f6853b) (w 0x160442841f78556 0x8a2170c2ab053a 0xc4c05282ed049e 0x17b401082d101c2))))) (q (q (q (q (w 0x11b4222845d0bea 0x3b425a83ea814b 0xd24236851305a3 0x15b40fb82e906c2) (w 0x71431482bb056a 0xb8415e8c130d22 0x2a2c00585810556 0x369c05283b900de)) (q (w 0xd841ad81e70692 0xadc15d82b505d2 0xb840e281f3057a 0x1a440fa81ab03ee) (w 0x18a42b682271826 0xaac271800b0b02 0x70415f40a5853a 0xb1c155847f0c2e))) (q (q (w 0x1dc417f829f01de 0x2943e28c130d22 0x16042b6800b0c52 0xb420e0c2270006) (w 0xd8439b846d0256 0x3bc141818b0382 0xb9c18c829f11be 0x1dc43b387c505fe)) (q (w 0xc2b6829d014a 0x144c2c081f5044e 0x2c60986910556 0xc14489508017) (w 0x20842c08629059a 0x2c609868b03ea 0x29617f892e8017 0x111a0e0cb0d0d4d)))) (q (q (q (w 0x6bc33741f5870a 0x89e2f380d083ef 0x2442084c1090005 0xa84333429d922a) (w 0x18ec267846b1782 0x110c6298a2a8543 0x5c73a42ab889e 0x32411f80a6856b)) (q (w 0x7415a40c9819e 0xc1c6b3864c847f 0xade27d87fa856b 0x235215eca990fcd) (w 0xd41cd42bf85fe 0xb1e704841c806b 0x231a168ca490005 0x184c23f42e18a1e))) (q (q (w 0x5260a48b4a85cf 0xba617f8d551221 0x2e2176c35f0661 0x131c4bf40b988a6) (w 0x1a2c465430185fe 0xa461488002865f 0xcf412a8d2b101d 0x12f428f43318672)) (q (w 0xd1630682b4866b 0x34a1b3c68b17ed 0xcac37640d3820e 0xdd6000883086df) (w 0xe160ce80f91a55 0xcf4488822d1aa9 0xa116c2fb046e 0x210c00142af855e)))))) (q (q (q (q (q (w 0xab61568002870f 0xa166c2cd0005 0xacc00142b18562 0x43614b810c8567) (w 0xa081c1030005 0xa9c001410b8216 0xb2e1658002854f 0xc42146c28d0005)) (q (w 0xa3c0014311852e 0x7760ee8002851f 0xb4a0f0c1e10005 0xa5c0f142d3852e) (w 0x79e14b81e683c7 0xa189c2970625 0x36b4001438d92b2 0xe864a48002871f))) (q (q (w 0xa1d2ca270005 0x255400143b593da 0xf0645d80028773 0xa186c30d0005) (w 0x27bc00143d9937a 0xfbe4ad800287db 0xa1fbca650005 0x1d74001440790ca)) (q (w 0x10466248002881b 0x2fb2212c7430005 0x2d040014431852e 0x10de48b8002886b) (w 0xa221c8990005 0x9b4001444799c2 0x112e502800284db 0x3512227c8370005)))) (q (q (q (w 0x35cc0014455852e 0xd8e1b1800288df 0xa239c29710b1 0x9bc00143238646) (w 0x11d673c800284df 0xa23bc6930005 0xa5c1c944879646 0x122e4ec80028727)) (q (w 0xa100c2010005 0x225c00143c7878e 0x3a607480028937 0xf12066c2970199) (w 0x6e400143c5852e 0x91612280028373 0xa119c2970465 0x2f4001420d841a))) (q (q (w 0xae614b82b8817b 0xa108c2110005 0x23b4001449d99ea 0x60e0c18002894f) (w 0xa05fc0bf0005 0xa5c43944ab8f2e 0xe1508002896b 0xea214bc29705d9)) (q (w 0xa7a150c6a30d12 0x41c4b742ed839a 0x1a8451e8e1c899b 0xc6c5a586d71bce) (w 0x10ec26ac9dd0ba2 0x5fa276c1a518ca 0xe4a1bdc37b0fb6 0xc244bf44ef9786))))) (q (q (q (q (w 0x13f646a818289eb 0x287442284c109d5 0x132446a44eb91aa 0x19ea275c30509d6) (w 0x2712281c63f0a06 0x73418382030462 0x204c54c88048a13 0x146e0e68cf68a2b)) (q (w 0x1a9a123c24703c5 0x3ec079820b14aa 0x16a2105c085028a 0x193c488851d87e2) (w 0x1b74393852785fe 0x82c0e689dd156a 0x1fea105c62f0356 0xeea29ec587027a))) (q (q (w 0x200a2a2c5890dd6 0xe543a445479236 0xb3c4014549835e 0x200c2a4880513be) (w 0x157e11e88028a93 0x22fc403832f1005 0x151c3fc855f100a 0xb3c2a483d88a8f)) (q (w 0xf662a3828d1006 0xf644598109071d 0xe3e4018547059e 0x4143f38da30e91) (w 0x78430d872f17e6 0xacc156849b0396 0x6b43a442ad8212 0x54c0d881af0ff2)))) (q (q (q (w 0x22cc15682ef0212 0x252c3fc42b383c2 0x11f40cc81b10976 0x1cbc082874902a6) (w 0xc52082c7e71166 0x9bc223824b0cbe 0xa3c148810506d2 0xfb410882af17e6)) (q (w 0x41608482ad0566 0x2cf44a381d30a39 0x16241dd4153841e 0xd7c32881c90fae) (w 0x92e1fc84d88423 0x92a137c41f002d 0x11ac0e482110556 0x162414b428f8ca2))) (q (q (w 0x16e4137428f851e 0x162430b83b70862 0x8443eb835f051e 0x9be328846b0392) (w 0x8fa082c2cb0209 0x9bc20883f9088a 0x846328846b0422 0xc02137c57f1879)) (q (w 0x2341a5428f81de 0xd2148c3bb0762 0xf0a01ac5230332 0x133c1c5803509ea) (w 0x9bc1db84ad0962 0xe7429d808d003a 0x10cc25d8bf301de 0xa442228bb507f2)))))))) (q (q (q (q (q (q (w 0x724328812d0b12 0xd61af8211076a 0xf741a7845509b1 0xa441fc8459006a) (w 0xed45da812d0b12 0xd7c0e486510422 0x38442d68224806b 0x5343b8412d89b2)) (q (w 0x5343b242118ea6 0x388c291414d8e96 0x84401a898704df 0x133c0a6806f006a) (w 0x116422e8445025a 0xec4037843307f2 0x162401a835f076e 0x70c5e0414d8976))) (q (q (w 0x136423584af17e6 0x278c1cd89a306ba 0x144c0a684850002 0x30e4724812c8387) (w 0x846630858906be 0x1dc4148c19f11a1 0x1ac4077828f0422 0x12ec2c4803506be)) (q (w 0xa443b1428f8a26 0xd7c0e1828f0812 0x70e25d8589006a 0x1532147c4d30335) (w 0xe6c4d182918396 0xd4409876513c6 0xa5e0e1828f029a 0xd2a0c8c5250321)))) (q (q (q (w 0x268c5eb803b0042 0x14ba155c1c90a6e 0x1bc22c8191129e 0x313407080df01de) (w 0x10ac5c081c90696 0x1b1c26882ab0736 0xaae0a682970fa2 0xd7c01c82b917e5)) (q (w 0x1dc407786ca855b 0xab41a582ab189a 0x72414782970fa2 0x5342c4803506be) (w 0xa44530428f8386 0x234c148c4ad09b2 0x1ac42c482ad0726 0xd43b282111026))) (q (q (w 0xa5e0e1828f1532 0x37e35880df11a5 0x17b4281815b1029 0x1142ac85a30bc2) (w 0x92c25680df07ba 0x84440982970776 0x70c14786b11532 0x37e2c4835f0392)) (q (w 0x140c41c815b1075 0x168c2f085ed0c46 0x1142a283bb0ab2 0x1ac42c4835f0072) (w 0x70c1c984988387 0x70e23486b1006a 0xa3e54c82110521 0x162460082df03c5))))) (q (q (q (q (w 0xa3c41c429194c2 0xeec01d82910ede 0x12b426c824b14c2 0x2a641c482110386) (w 0x5342c4803506be 0x15343b741c381be 0x37c41c81cb006a 0x10a466681e28423)) (q (w 0x31e439f8b0b008a 0x16241af82111c92 0x17fa022c0df029a 0x3840ce8191014a) (w 0x10a45f9834b0726 0xebc156842b13c6 0x2e041cd88390c2e 0x268c68288e11b16))) (q (q (w 0xd7c0e4876f008a 0x37c0a68589006a 0x1a5c73040458386 0x16b434885f6814b) (w 0xebc21480a513c6 0x1140058d8b0736 0x16241af814d0386 0x4411984b4808b)) (q (w 0x462c48035008a 0x185c2368e370219 0xd7c008847b0906 0x562008c589006a) (w 0x4b2022c01d088a 0xd341d8847b08b2 0x7241a583d107ae 0xd7c00883c70b12)))) (q (q (q (w 0x114228856881bf 0xd8c30b8406808b 0xd7c02280de81c3 0x1162c4801101c2) (w 0x1d2a06fc26f0ec9 0x117406f8bc51b6e 0x3bc25d85690866 0x11ac1ee8bf308f6)) (q (w 0xf1c07080450d8e 0xd41af81c90022 0x11ac11f40118b12 0x177c4b0404588da) (w 0x1a41ef40df8dda 0x3862878a5a80d3 0x4b632e8dcb0619 0x1dba0a6c2ff04b5))) (q (q (w 0xe5441c4159833a 0x5fc078811e8323 0x47c6f385c48387 0x5260a48338823f) (w 0xb5a108c68f17c5 0x137c19a423f8c5e 0xac20780088497 0x131c32786310a46)) (q (w 0x188c2c380ae84b7 0xce2137c6910476 0x10640ba4047808e 0x17ca0bac16719ca) (w 0x2872129ca8904a6 0x2d2c36d828f8b86 0xa5e5a58c648523 0x2fa155c4d310b5)))))) (q (q (q (q (q (w 0x42443384830fca 0xb2c21242ad893a 0x84a157c109051a 0xdf450142138cae) (w 0x8fc3b042b38282 0x1cec22f81b30566 0x62c2058245072a 0x2d2c3b287011972)) (q (w 0x130426483190636 0x23544e2818d098e 0xa343b581df060a 0x3a43b3881b0ab6) (w 0xc146b642458c5e 0x321a122c62f048a 0x13043b28dd10366 0x18bc0ef845d098e))) (q (q (w 0x2ad406c42b38976 0x1cec31781a10982 0x27146b685a50566 0x14d4295830509fa) (w 0x1dac0ef80110ece 0x3663b487710c5e 0x1c3450581ff0751 0x8c46e884e902ea)) (q (w 0x1c34364417586e6 0x13a420b41ff8e0a 0x2d2a118c6a30b82 0x5d40ff83371036) (w 0x8c438081490342 0x27146b68847098e 0xdcc202830511aa 0x1dac0ef80d90ec2)))) (q (q (q (w 0x1dc412287690c5e 0xa5a06cc0010ee6 0x7c46ca41499596 0x231406c4175826e) (w 0x59c28b816f09d6 0xc1419c89c507e2 0xc0c2e08be70942 0x1dac0ef8845143a)) (q (w 0x5be317866b0632 0x1dac0ef83050319 0x1dca0b7c31902de 0x1e420b7c16f0656) (w 0x134c16682ab05de 0x161c2c687fb16fa 0x29620f8c6911c4a 0x9943f3405780ae))) (q (q (w 0x1fe42c3858d0546 0x187c1c7876303e2 0xb6c3b141f191e6 0x224c1778de50366) (w 0x9160df869509a6 0x32b2159c1af118d 0x16c42fe42b98612 0x135c267801c85b7)) (q (w 0xa760e9829c85bf 0xc062858505199d 0xce41c282550009 0x51409f833d009a) (w 0x2dfa002c0f905fa 0x32ec62b4303859a 0x68439d868f0436 0x664098812b0e6e))))) (q (q (w 0xb22095c1a50eca 0x1404195812b0b42 0x6943b28199051a 0x2ac690412b874a) (w 0x6740954131832a 0x6743b2412b9002 0xe9409581a1834a 0x72c6b08d488257)) (q (w 0x1bc14684370772 0x53c1658139009e 0x4240cc81210596 0x2a6406c8762829f) (w 0x68409580d9833a 0x315829e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,76473265994285508910686260),(2,3911007010341037219844),(3,563017030140936269),(4,8389402718),(5,2040039),(7,17047003262),(8,1876169),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,3221397509),(20,2213847997219260760069),(21,563003285775695938),(22,11953940559863398596612),(23,8043748802220925706402),(24,125909182554260),(26,15369576601),(27,62871669742819887916654734),(30,47830433693703),(31,15905955972),(33,13221855373),(34,14161658060),(35,4161118240),(39,1335320),(40,3800484196624749502471),(41,436896997912944672),(43,3173159772537013551108),(44,876630),(45,104465953792135),(46,10872889396),(48,126457260597391),(49,8389001233),(50,1153061709319962744),(51,118209849475238),(52,109414159106183),(53,549493036112060435),(54,722988116472100183355804409860),(56,55530236583941),(60,1153061707440578720),(62,1035946125218226310),(64,9335056925524334592086),(67,68727664648261),(68,9297848144166682435708),(78,9408852910117939150934),(82,16711950537),(87,139103523373143),(88,123708950913159),(89,69823015288879),(90,309514329667076999896671682592),(91,97867675459607),(92,139103322226893),(93,8523309088),(94,138548733771828),(95,84122707066932),(96,1139528366891671624),(97,572010484829118496),(98,77380661317235434983186505),(99,123709756727446),(100,62871669612198455084646532),(102,68727664894005),(105,123708816695429),(107,140754199715892),(108,9371959382931614892065),(110,1031446924644434117),(111,1148555359839543486),(112,1148548762098589886),(113,8338914727846705537171),(115,8523427206779433664659),(116,15504023604),(117,14161494171),(127,127008962699471),(129,10000425012),(130,1031441972680376372),(132,10268876852),(133,10000310324),(134,684629066775560245),(138,56629546836000),(140,1010191112391524742975638306882),(142,1040449725516685447),(143,15089828501749435203609),(147,68725651234869),(149,17113186337),(150,5132034007548267252140013348208692),(152,69521425837985653746483345),(153,999917328870793351),(158,68726255222837),(160,123708817088660),(163,57430765509110586176888905),(164,14905541226990619967532),(165,139103322087625),(166,68726724927508),(167,10268082209),(169,1639378990081204277),(172,136349643374625),(173,69827377856565),(178,122060556394658),(179,269902968788186869195566759980),(181,51130847756321),(182,328784215422476295),(183,860271100101074968),(184,1153060607929049303),(185,16980582629),(186,118209446797447),(188,1153045214430175377),(189,17181909221),(191,14647106643978996621330),(192,1638467),(193,138546787024920),(194,8228184702363708260488),(196,123709756670105),(197,127006345150599),(198,38388006936220543708807228),(199,1139537163924217958),(200,138555109081105),(205,1139533865389334624),(208,15033630753),(209,17114833101),(211,1139536064412590180),(212,3556974609),(214,6510051345),(220,9335083923479846879284),(221,14610393321808649879584),(222,1035941177416278183),(223,16980385952),(224,14942159958172273623046),(225,15091224629179664564249),(228,15369576611),(231,56631627194406),(236,5460799251301416796197),(237,11953954086055577944073),(238,125905692565556),(239,548888),(240,125905155432500),(241,94569074032693),(242,125355869642884),(243,125355399610421),(247,1324114368627269638),(248,139104932773974),(250,1148544912465666193),(251,936832844864520327),(252,126455515504774),(253,138550814466100),(255,17614299422822191734786569418148691984),(256,14765154356),(260,136901949595795),(261,21104029996760417799292329510593536025),(262,1031425481684066356),(264,140202833731774),(265,314468808947915303601282629638),(266,58830785126470),(267,1806001728584532012),(269,140752589643936),(271,434193),(273,436891499951816712),(274,8707908163813708087502),(275,77682302390743850795761800),(276,102266259734690),(278,68723033874464),(279,1148557008100360354),(280,4686036001306335371334),(281,83572884037685),(283,7315234848),(284,139102650966178),(285,16980582601),(286,16980582553),(287,11602063191269676394699953144221686525662385782828),(288,1153052362061512877),(290,1139536614907363414),(291,130303201935413),(293,572025878663094304),(294,81920126427161),(296,69827377766487),(297,572017632728195119),(301,563003284164935712),(304,1148541614937571529),(306,4899381273),(309,4686036000755170132021),(310,125904350126132),(311,16980582487),(315,138555176222816),(316,102266460979345),(320,8264943077023875334207),(324,8389435445),(325,1040449725517127830),(326,1466420),(327,572025879065509935),(328,122106193817080503321706540),(331,14905541226990620082220),(334,68726725320757),(336,572025877454987272),(337,1026874047126208537),(338,990899672308719624),(339,101715899752500),(340,563003284903239712),(341,9445872501804441862332),(342,120957151944756),(343,125354594451508),(344,846774597487591476),(345,8191286718313780134033),(346,563017027187785773),(347,1026944425064693846),(348,68726725287989),(350,123708480602184),(351,69827377725493),(355,1031445275578392782),(357,12416393268),(358,16711622708),(360,846777896961876020),(361,136351858229301),(363,95044101807840116869010392342780141812283020809715756),(365,9445804948358646071469),(366,1076416942569087049),(367,139103053660295),(368,9408771827179080302737),(369,68725986803737),(370,68009715035036669172654216),(371,16845930644),(372,68726724927524),(373,140202833682585),(374,32988905971732),(376,69520835587228885514125462),(378,4649056922773817270316),(380,8389361723),(384,1008928926507565152),(385,140204444491828),(389,9408839381171007447110),(390,1139514621251829812),(391,1013423728363749521),(392,103916332482613),(393,16912982069),(394,8120598561),(395,140200551669881),(399,4649056922773817245740),(401,633901773380099974109601497140),(402,55528357306373),(404,17114800360),(406,3689740669695564128264),(407,17114800281),(408,2150158270771006118242927549612052),(409,127557107785864),(415,80273342496835),(417,1040449724913066146),(418,563017029201076269),(419,140752589529248),(420,887298196832829572),(421,896305396087570564),(422,950348591616016516),(423,124804368744580),(427,1459208065542299652),(428,1459221259950268420),(435,140204444344510),(437,1026932878649892996),(439,17181958363),(442,68177841971287),(445,14647831753209508266009),(446,123709756670112),(447,12027736546106405347334),(448,104465954127911),(449,140204444524769),(451,104465953898548),(454,136901815468084),(455,117658012811350),(456,144296839433610434885571216589253932892164),(457,684630166488514613),(458,1024017),(459,13503584172140067930182),(460,1035941177416278150),(461,1035945575865442438),(463,1013430876330262673),(464,136900204724276),(465,16912310325),(466,17114013748),(469,563005483926495240),(470,56630687965263),(476,828760199582089268),(479,968389382297403555),(480,9298019301845458124852),(482,584376917884791654870345613365),(483,13154541620),(484,212947752088533837111596621844),(485,14094196859),(486,15053020595190753755202),(488,923326993851793540),(489,17114554531),(490,2555838656236901012812690897838146),(491,932334193106534532),(493,262470492369526738817313407001),(494,986377388634980484),(496,119860593524899),(499,51132458672198),(501,1135030266031128724),(503,8117297059693469925428),(505,56631426015279),(506,139102583545977),(507,140204712501300),(509,140754468741339),(511,76775349870719781284741294),(513,1416267479403036632131254762764965254745407532),(514,572025877320769606),(518,136901949448244),(522,4686022487208381456452),(525,572025878663061551),(526,14765711556),(528,3726584616047455150086),(529,1117016417478754424),(534,140203236532443),(535,13503588686185123004494),(538,118210989957172),(541,368672),(542,139103053660256),(543,572017632728301606),(545,896305396288897076),(549,76473819184907197804101684),(551,9297906693159586332724),(563,9445795929614452318384),(567,77078171616901607065583668),(568,1153051262549884977),(569,9372085527150213128245),(570,9445872497402972487732),(571,828690920886181896),(572,140202699489376),(579,17181909044),(581,846777896962039860),(586,968382232652865668),(589,103366442246196),(590,11007107124),(594,441403896880578610),(595,16712007732),(596,32038969464750270505459718),(597,990907380232396852),(601,1017936126030790834),(603,9372081020809457844379),(604,1153045214564819145),(607,8388976672),(610,11953940563712092479558),(614,125908846583941),(618,314468809722737118535945027609),(626,118209849376915),(630,38387305919405099762286617),(631,8117513231926968885301),(644,572025875709927462),(646,68177841807427),(648,140204712624301),(650,138546787385430),(652,4095636594410358423596),(653,59926940852232),(659,13429792702690895503404),(662,1783494178089844768),(668,15436906723),(670,75264229417588060282388533),(672,9335174025161019752520),(678,68723033800729),(679,109406306467865),(691,569517405582612531626422485140),(693,130300651741244),(694,16712007833),(695,1153061707238965410),(699,1040457421426327604),(700,140204712960188),(712,1035946122063953993),(717,17114833121),(718,1012666085185398941849200246788),(719,15436406927),(725,1639378441399271468),(733,68723033915437),(734,9408974512256620175567),(738,15089733919008555704326),(739,1648386740299874350),(742,140202162405542),(744,2147688453),(749,1144045712428351662),(750,127005942497455),(756,13758783636),(757,139103590449315),(784,16912982191),(786,7932829618957179732100),(789,140754200109240),(795,140203236565190),(798,15503908999),(802,1144052860663316666),(804,37782953708079925550268453),(811,29139205824517),(812,127007083225174),(813,68725852823612),(816,4026736657),(817,32038969460250520578064390),(818,1139548160719028412),(820,1013431426019295304),(825,507921),(826,16778977443),(827,1157563659545469103),(828,1157563659545428159),(834,122604070346862),(836,69827377619015),(838,120897083408414749952999442),(845,1751936540138848260),(847,1040457422635385037),(848,1787965337157812228),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(853,1842008532686258180),(855,56629546967087),(858,14647043593583743614985),(860,108099036648620036),(861,9408879935014238273736),(863,108308808376373),(864,125908510998661),(870,981902380337037398),(874,1787960941393371154),(875,1783483730447679532),(876,110621361574201334557949990),(877,1819512527466643500),(878,1842030525603495980),(879,2150170653798176453410861072367660),(883,55528558632965),(886,140754602909886),(887,140204712976574),(888,3252549),(889,3318085),(893,1035942826683719814),(894,3318087),(896,14942340130748496445506),(898,14610298737421724516418),(900,77380661150554418940813350),(901,3318097),(906,80273342496875),(907,127008023109777),(908,1026900988382969956),(909,311992929976338370547801489474),(910,900800198816596040),(913,1134987379439861884),(916,1143994578694602878),(919,963850593599782998),(922,1035908187637710950),(923,684627416702812184),(924,1008886589873487968),(926,572025879535558743),(927,1139547059999326328),(935,140204712845475),(943,968384431072116881),(950,15089828501747556081668),(954,572010485164728345),(958,14429741119),(959,1153061707440529553),(963,129757943210147),(964,51682885181459),(966,138003474841748),(967,68010194902612203172790417),(968,120953057542197),(969,123709890871459),(972,121504423911449),(975,53330340872217),(977,1139538264174731440),(980,554003234219024457),(987,807167736690847856388574085126),(992,55529901097013),(998,262463237818372264577114210310),(999,563009333156831302),(1002,140202833838225),(1004,1117012568181407864),(1006,1116972980930379896),(1024,17114652897),(1037,68727664844845),(1041,89160972718468832499482630),(1047,1116976830361927800),(1049,47834259030023),(1055,463922444504809545),(1058,69827377741886),(1059,51133398310982),(1060,67625804152854),(1061,463922444504735766),(1063,56631627210784),(1066,40133852315665),(1070,110511187460241),(1071,122060220809369),(1076,127005942448278),(1078,60480052568134),(1079,563005484933021749),(1086,140200082030742),(1089,1153045214564393105),(1090,14765711508),(1092,936860884424458385),(1094,1121522216464916676),(1095,140202162569366),(1096,1116976830227611700),(1098,262470492037476332793191841836),(1102,17114521753),(1103,118211594494087),(1105,140200551743650),(1106,139103322169492),(1107,69825498669118),(1110,1153061707440586912),(1111,140202833739929),(1114,12349366422),(1116,3557179412),(1118,40135395950617),(1119,69827377766453),(1122,6778429460),(1125,17181909145),(1126,14698602646),(1127,140202833838287),(1129,14899929238),(1130,69827377725500),(1131,136901613223960),(1132,15053034108739421585474),(1133,274854729019115366590001463342),(1134,11073355814),(1135,55529364168754),(1138,572010484829143110),(1140,16779067539),(1141,68723033915428),(1143,6509994001),(1146,43985364615193),(1147,3557163040),(1148,53332622778385),(1150,109961364504585),(1151,1144051210120052760),(1154,55528894365734),(1155,463922444504735782),(1157,40134322102292),(1158,77077212210567736413929542),(1159,68725986951193),(1160,68727664902197),(1164,56631627382837),(1165,16711950489),(1168,1153061709319733421),(1169,14429757573),(1170,828760198239912071),(1171,14430011540),(1172,1148555905367113890),(1173,68723033899040),(1174,43985364631577),(1175,11878760480),(1176,29139205824520),(1179,490947889351409672),(1180,53327991848977),(1181,40136872591385),(1182,4686022489958167199788),(1187,68726724976693),(1190,68726255394893),(1192,141303955308668),(1198,69825297104947),(1199,83019436843078),(1201,140203706245310),(1203,1153061709319880894),(1204,53332421566496),(1212,40134322102294),(1213,140204511707358),(1214,55528894283784),(1217,8389001241),(1219,68725986730009),(1221,53329870921750),(1222,572010484829044787),(1224,436900845800652817),(1228,10773348927598967717892),(1229,9408668237791386419350),(1230,495452589698629654),(1231,936844940499099784),(1234,14430027926),(1237,109960826658825),(1238,60480052568102),(1241,314470321470415540720478142508),(1250,69827377856572),(1251,69827377872990),(1252,1153045214564835488),(1256,828750302635278469),(1262,8523210784),(1265,138553499295951),(1274,127008962560166),(1276,495452589698654246),(1281,981897982155882520),(1285,56631627399206),(1286,463926292795432998),(1290,139103322128532),(1293,101165808427156),(1295,980486898419940586668629180448),(1297,138553900974141),(1298,138551887462461),(1300,1130533264211607716),(1304,136904298799288),(1306,2048766033420227578026672261546020),(1309,1153045214564942031),(1310,1823994134646661126),(1311,16912310364),(1313,9445795937860856701104),(1315,495452590168531017),(1317,55528894382085),(1318,123707407409300),(1319,1153061709319749822),(1321,32038969460250519638540294),(1324,3173137230899041058820),(1326,69825498669088),(1334,2089175),(1336,1117015317564457080),(1337,1139547059596632184),(1341,16912310332),(1344,127008023060630),(1347,1117010915222388856),(1348,69827176046639),(1349,81915763957768),(1352,37480722203628425615786028),(1353,4161232928),(1354,572024229395554336),(1356,1843415),(1358,2576128491365168170659189658861612),(1363,108312969494662),(1364,77380587534781987735273525),(1369,598083),(1370,69827377455136),(1372,32038858743756181790359570),(1373,56631627382820),(1375,222108462825521),(1377,8523595835),(1379,8781713155605359304880),(1380,9408902454111484059824),(1381,222108462850094),(1388,463924644199129120),(1390,262473816140686350512724017158),(1392,64987068151839250660401172),(1394,59380540940356),(1396,122406949266705198671249412),(1397,32040297616812779986280454),(1398,463918595274473497),(1399,118210252128422),(1402,104465551245351),(1403,314468809722737116885402304516),(1404,8523702366),(1406,56631627014151),(1407,1044958822098583748),(1408,120960709066900),(1412,110016861820443818581393452),(1414,2550308869),(1421,108308271325257),(1424,121502545199136),(1426,68725987065888),(1428,8412697197792869286036),(1430,122408425186410819356295234),(1431,119688342092277903713206338),(1432,436900846203641888),(1434,140199679279254),(1435,391853301903335431),(1438,68723436593188),(1439,8389115936),(1443,118211594543302),(1444,118211594543305),(1445,1819524075560099884),(1449,1144052860663341242),(1454,936844940499099788),(1456,563005485335814217),(1460,56631426162767),(1463,7674638256168252850309),(1468,68725987065881),(1469,53331213099028),(1470,139104932864184),(1475,139103322013844),(1478,55531914469381),(1479,56631627538439),(1482,8486470663288422318214),(1483,47833453633555),(1484,101165338599559),(1486,1040455222471213252),(1488,9335178527112722612397),(1489,120960977502356),(1492,129757876101284),(1499,463918595274121235),(1500,14430027911),(1503,563003285842878496),(1504,1126026915805282482),(1505,14765670533),(1508,38387305919405100232097845),(1510,1013431976714698897),(1512,1008890439170834528),(1513,69827377520690),(1514,1139536614907412668),(1515,127008761307337),(1516,9408884439714182586569),(1518,69825498636355),(1523,8523849820),(1525,6778544181),(1528,1031445275040972933),(1530,1153061708313141438),(1532,32989308690452),(1533,140204713124047),(1534,118211594543254),(1535,905307647808536721),(1536,17114800329),(1537,752157769398411337),(1538,123153825849411),(1539,14094540948),(1543,15101255833),(1544,16711950520),(1550,17614319710183555543598514464727646214),(1552,122060220809351),(1554,122060220784775),(1556,16712007905),(1557,1139538264443338916),(1558,572024229798355023),(1561,140752589652175),(1564,139102650998985),(1565,139103724937380),(1568,8389115929),(1570,140204712960220),(1575,1013430876330598560),(1576,8389492795),(1586,6510067772),(1588,572013783632502857),(1590,125908847091913),(1591,97867676172351),(1594,14899929241),(1597,1044958822098567304),(1598,563017029805056045),(1599,68726255288373),(1602,6789090952341408063624),(1606,121504558719036),(1611,1153045214564942025),(1616,463918595878494230),(1619,4685936918815998287894),(1620,53332488560657),(1623,13429788187545255379012),(1624,57430765635211376213024841),(1625,69826371084375),(1626,8302034716959037333646),(1628,2576128491667288936085707345477676),(1632,53332622811168),(1644,119687567288493311217205314),(1647,120959769190533),(1650,32947139744644019507281964),(1651,30830043532530256342728708),(1656,3557138452),(1661,828750302635253896),(1663,8486358059002610696326),(1664,262474420751197132015087747076),(1668,32038969451241120420904964),(1670,589329282504707858800415850583),(1672,6778363912),(1675,17114833118),(1677,139103322169540),(1678,139103322169477),(1686,4685936917166730846270),(1687,1153061709118496958),(1688,262474420603564631530274086916),(1689,47833655312391),(1690,53330475089945),(1693,68723033915397),(1694,1008875592206417944),(1695,14832099453),(1697,129757876101316),(1703,53331481927712),(1709,563000534983155748),(1712,12819202210),(1714,123155436830816),(1718,69827176136751),(1724,1117016417612955768),(1726,1148554259388268664),(1727,1139548160047980764),(1729,1677901844),(1735,7342632901535245418628),(1737,9150598490336890814584),(1740,900804048248143944),(1741,262474421489161483201370275844),(1749,1153061709319626942),(1755,1677885457),(1756,981897982156275784),(1759,1153061706232332450),(1771,87971199090824),(1775,136899936329864),(1776,136899936329876),(1778,16980385945),(1779,47830903496711),(1783,127005539819670),(1786,74959046177398833338679416),(1792,1116972980796063751),(1794,139104932896993),(1796,125908712800453),(1799,127558852305022),(1803,9150485846462619131924),(1806,391830761445163027),(1807,2576128493479902830191812697817094),(1821,53330475188249),(1824,2069045966237253913933491984211972),(1827,125908243038405),(1829,8781690633209578283134),(1830,9150611947249702707220),(1837,1148557008368713915),(1840,17181909193),(1841,140204443983974),(1844,140754602811567),(1849,3556974600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732981 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68418a8c1102b1 0x21c5724315829e 0x3640ac40878b4a 0xb340a7812b0342) (w 0x70c1e640d9862a 0x147c1f484e119b2 0x148c32786310ca6 0x199a095c4c7033e)) (q (w 0xc144e2414f9452 0xc5c10841c38b46 0x100c1b9823e862b 0x67455a423f9586) (w 0x27146b6823f1972 0x13c31783051036 0x13c5768734866b 0xcfc38a833486bb))) (q (q (w 0x2bc391871907c6 0x1cbc1ad83650e3a 0x398a19ac3491532 0x8a1afc04f15da) (w 0xb2408788550faa 0xd441af87dd062e 0x1e941fe81c5038e 0x1c741a4804f066a)) (q (w 0xcd654c872f06b6 0xd241a8857b06b9 0x6cc1be878e86bb 0x235425d86610046) (w 0x11641a4804f060a 0x1f72011c33506d6 0x1e4c6008211062e 0x13cc1f0435f8692)))) (q (q (q (w 0xd241af8261119e 0x39843ce4261866a 0x8c3d086950002 0x1cbc1b582610e52) (w 0x8e1a483351532 0x30ac3c381c30e45 0xd24553834f0b0e 0x15ac3c341c38046)) (q (w 0x4391830506ba 0x9861a481c90e3a 0x1cbc13081c30f39 0x70e01183491532) (w 0xc5c10883d307c1 0x70c3d283830fba 0x8e1a483350046 0x1c8426f8ac30d49))) (q (q (w 0x148a0e1c5ab1522 0x2b640e183e907e2 0x2aec11a81ab109e 0x1c5439a853515ca) (w 0x1ca438c8351067e 0x8c39c872f0e9e 0x236a0e1c3490f42 0x34d433888a71512)) (q (w 0x18b420a83e30efa 0x196433a871d06d6 0xcfc38a81c30ab6 0x1cbc3a7872906a2) (w 0xd243d080230e72 0xd3c2a785748387 0x8d61a481c506a2 0x1c641a88c7f0545))))) (q (q (q (q (w 0x13c01187390386 0x13c1a441c38692 0x2a541258a9c84c3 0x1c8c182812a8497) (w 0x70c19f87150002 0x4ae13080230e72 0x163439a8919094d 0xd44095879d0016)) (q (w 0x25e2095c7190692 0x71c0d582e3016e 0x1c740578723038a 0x8c39c83490256) (w 0x1e9205bc2610386 0xcfc38a820b0652 0x13c29d80230e72 0x30ac391800b0e6a))) (q (q (w 0x1c74553834f0b0e 0x4ae05b83490392 0x30ac09582cd03f5 0x2dc2c3834f154e) (w 0x15ec11a412b8692 0x2dc1a481c90e3a 0x8c26387388387 0x82c1e5864e8417)) (q (w 0x71c55382b105de 0x2c22105c4690692 0xf3425e863118fa 0x3cc07d86ab0e4e) (w 0xdc41bb84390416 0x2bb449d88f50e5e 0x3bc02781c30e6a 0x1c741a8833f0e2a)))) (q (q (q (w 0x14ec01187390392 0x1c7207dc349016e 0x2dc1a481c916f6 0x3ec02780230e72) (w 0xdb41df40238692 0xfd402784691276 0xd941a880230f42 0x2dc1a481c90e3a)) (q (w 0xa8a011c12b0fba 0x121468d873904ca 0x2de01185eb009e 0x1e0c11d82d300cd) (w 0x346c39c82a3016e 0x4e40e281c7090a 0x19e01185eb009e 0xfd4057823b0f39))) (q (q (w 0x19c01185eb0e5e 0x2be31280678e46 0x1cbc000823d0fb1 0xf441ee83d7015e) (w 0x1f62057c72300ce 0xf44391800104de 0x2de03383d707ba 0x11ec07784bb15c1)) (q (w 0x1cdc0d5834b124e 0x1ce4033834d015e 0x1cbc39180231a36 0x6741e44067816e) (w 0x13e404e40af85fa 0x2de2858c24813b 0x33207dc4fb0601 0xf3c34f40cd8b32)))))) (q (q (q (q (q (w 0x70e0d9839e8257 0x37a0e2c59319c9 0x39407140df8c7e 0x3962c9816681c7) (w 0xaba0b3c25704a5 0x18bc6b641c7806a 0x4b632f812c8393 0x142105c3790461)) (q (w 0x22d44cd40518a6a 0x8d60d5837a8463 0x2c0407d84db1641 0x242c08780ef093e) (w 0xd341a580230286 0x1ce2129c08507a2 0x94e12981ab1532 0x95e183851b1389))) (q (q (w 0x1c7403e82530e6d 0x3ea129c57b0b12 0x1cdc24b84db16f2 0x19c1e8834d0696) (w 0x125a130c55b0b22 0x15c439485bf0d0a 0xd2c033834f0c6e 0x1c72129c253069a)) (q (w 0x94c39a82610022 0x1544123855484a7 0x138426e802a848f 0x131c19f81ab0a3e) (w 0x19a015c73900ce 0x13c12942618512 0x1cbc09c82610e32 0x33c40e88d0084a7)))) (q (q (q (w 0xc24077829f0536 0x1cd41a6837308fe 0x1c74123857b009e 0x8c38a833f0022) (w 0x94c0338139069e 0x91c1308718848f 0x94e03a8d08848f 0x98614682cb0915)) (q (w 0x424027834d08fd 0x13e09c8023048e 0x1724707834b0ae1 0x120a123c729069e) (w 0x8c033810d0f32 0x20ca137c04f0e6e 0xa6e14c84210c1a 0x1a8455f81530a59))) (q (q (w 0x1c9c3e680f30d4e 0xbfc08f8de70cae 0x1ce40d5847681e7 0x18ac38e80851822) (w 0x13c39b826f059a 0xb0411081f8823f 0xf7430e86790c8a 0x47c34581fb069a)) (q (w 0x191c1a7828d059a 0x9bc3ee800b00ce 0x103c32d80b4823f 0xcfc28f83050a46) (w 0x1ce40d58067098e 0x2d602787371532 0xe5c231859d0e65 0x7ee5db837307aa))))) (q (q (q (q (w 0xac2de839b15fd 0x13c39b86470046 0x91c05a872f00ce 0x2da40fd42e38e52) (w 0xdcc5b08b8d125a 0x1cd429a82e30e3a 0x13c39b833f048e 0x1c6405a872f00ce)) (q (w 0xd34725897a83f7 0x1ce4126847f05ce 0x1c742c785c91002 0x13c39b861f0046) (w 0x91e394811f016a 0x1cbc027802b0e6d 0xc541cd402b816a 0x93605a811f0696))) (q (q (w 0x9341d9877f012d 0x160c01584590d1e 0x8c39481fb048e 0x1e24346402b809e) (w 0x21c3808cb908c6 0x1b6c31785350416 0x1e4c1524087842e 0x2e7463d834b00de)) (q (w 0x160c02787370046 0x138c061842e8047 0x1cd45eb80230e72 0x206c36e8733010e) (w 0x1c7406c89dd156a 0x9bc1a78715067e 0x2d4397804f0e6e 0x1b6a011c0670c5e)))) (q (q (q (w 0x2ad440d8aeb0382 0x242c0a1811113ba 0x1cbc38a833f1bce 0x214033862f016a) (w 0x156c02787370046 0x3072043c26f01b2 0x2e3c5db820b18d2 0xeac04387350a6a)) (q (w 0xcfc0158023010a 0x19c02787370e2a 0x8e38c80b50e5e 0xf94015c0850659) (w 0x1cd41b98aed0752 0x1c74042853b01d2 0x1cdc13780230022 0x8e05a872f009e))) (q (q (w 0x3e417e80290009 0x1f7c4188005833a 0x19e2e0886c8053 0x21e4be82531209) (w 0x25e2d783650ab1 0x8a05ac6f50059 0x49667d8157024a 0x16e092805b0045)) (q (w 0x280a092c0010ee1 0xbc20abc4cb09a2 0x70623489a517fa 0x7ee21a83c70e71) (w 0x14e414a84b3005d 0xd0c24c8739134a 0x1e2c1b0835b092a 0x702017c469113e))))))) (q (q (q (q (q (q (w 0x188467f41c18252 0xa3413089250782 0xe6210bc1090596 0x91e1e78c070466) (w 0x2f42017c02f03f5 0x22e20fdc6630096 0x2ee408f424d81de 0x248c1d042539b1e)) (q (w 0x44017426f8216 0x2e52017c469113e 0x17c4d242a588d2 0x17e0058469172a) (w 0x98e161826303f1 0xb0e14a812f09ca 0x46c14a82630589 0x2c04680930e72))) (q (q (w 0x23140e3408d859e 0x2024090815501de 0xb3c04686290b16 0x1763c5805c811b) (w 0x2024049c5870ad9 0x17417e805d11be 0x48460182c48237 0x1fa4167800b1016)) (q (w 0x24c4048283011a 0x54c06c408d8236 0x7fa049cab505f2 0xa4455f881b00c6) (w 0x101438087250126 0x82c317837318d2 0x66c409880d0f8e 0xa241574063890a)))) (q (q (q (w 0x18c3f480351012 0x20440cd88130242 0x350a031c485011a 0x18bc48885a306d2) (w 0x12140cd881300ba 0x18c405808d1022 0x11b425b80ec8127 0x14dc049802317a2)) (q (w 0x9ac18c818b0cd6 0x202c3e3805d0242 0x12140cd881300c6 0xa6a049c08d1022) (w 0x74c40d8cb9047e 0xbfc327891107e2 0x16ec0e2411b8c5e 0x46c40480930506))) (q (q (w 0xc6c32781c907e2 0x17417f826b1222 0x204c317880d0f8e 0x121404688110336) (w 0x4e469e405d80c6 0x37c704406380ba 0x202a049c5550aa6 0x24c29985370ac2)) (q (w 0x1fa4041874b05c2 0x237402e8815006a 0x81c49581991012 0x204c17f83370632) (w 0x23440884850336 0x27e42bd880a81bf 0x202406f80350fd2 0x96412e8121120a))))) (q (q (q (q (w 0x18c17f8273066e 0x2044242819b1026 0xbdc5fc40df811a 0x1244209848e8237) (w 0x18640fc8b3482ab 0x24c35d80ab0152 0x11e40d782e1032a 0x1d2c04b80350242)) (q (w 0x12140cd8813072a 0x234408805d102a 0x17419588148127 0x155c58d871a812f) (w 0x193c29985a307e2 0x196c185890d1222 0x328441f810f09b6 0x24c2bd880b06e6))) (q (q (w 0x204c17f880d0f8e 0x17440a84850336 0x23440880350fd2 0x7140b5822c8127) (w 0xba46ad8b3d07e2 0x14ec04b80930396 0x66c40982ff01be 0x24e04684851022)) (q (w 0x20440cd82891025 0x202204bc485011a 0x1312049c0970126 0x1fa44058b6906f2) (w 0xd45d487010de6 0x20242d183f10e4a 0x244432785270396 0x118c47585bb11be)))) (q (q (q (w 0x24c30686050c12 0x204c17f880d0f8e 0x121404688110336 0xc74147406380c6) (w 0x271c1f986de811b 0x14d44d9867110da 0x75c2a140938c5e 0xc11240978b4e)) (q (w 0x30ec29b857b01fe 0x107c23340038b5a 0x37c521849e81bf 0x66e27b8a3a82d7) (w 0x8400e80170045 0x17f200ec449002f 0x17a2010c4530b6e 0x5a0e3c295021a))) (q (q (w 0x1fe20ebc21b09fe 0x128c252423f80c6 0x976014877084b3 0x1a3c10886ed002d) (w 0x46c0e2814c84c7 0x5360d289688237 0x16a135c23f0ec9 0x3c40bf405b93a2)) (q (w 0xa463bf873a851f 0xa6a079c27301e5 0x8b4079429b83a6 0x1312079c1ab0f3e) (w 0x133c00b422d8de6 0x96e182825a855f 0x7c00a801b0045 0x6e4c387f4802b)))))) (q (q (q (q (q (w 0x1d9400fc1a504b5 0x83c072894684b7 0xb9e0ef801e85c7 0x13a174c7bf003d) (w 0x31bc4ae404f820e 0x7b410242f18506 0xd6420a407580ea 0x1c940e880e50de6)) (q (w 0xbdc0a98b3d11be 0x18bc1078285128e 0x47a0e8c4bd0986 0x83e2348101023a) (w 0x38e00b853901c5 0xa945fe8c3918da 0x11a41c98233021a 0x3fc09587d885ef))) (q (q (w 0x37628580dc8603 0x385a185c9191039 0x13bc540431581f2 0x11a409c8315110a) (w 0x207435f847a862b 0xc544138e170022 0xc5625d846901f2 0x207423480dd10bd)) (q (w 0x83c41383511232 0x11a423e8bc308f6 0xc5618a876f0976 0xbf43e080dd102d) (w 0x2c0b2841d06a2 0xc5e18a84bb002a 0x1072194c6bf0839 0xcb640f816501ba)))) (q (q (q (w 0x11a44428bc305ed 0xe4c15243358016 0x22145e180110466 0x2c19a881f08d2) (w 0xcd411e832c866b 0x131c25d8329002a 0x202218ac317062a 0xc5e405891901ba)) (q (w 0x6600580190585 0x2ff4636835b01c5 0x8cc1c9810d054a 0x11a420e88851786) (w 0xc5a071c4bb0016 0x59420e83510016 0x12ec0718c0f002a 0x66c00b40e3862a))) (q (q (w 0x2e634a80b902e2 0x20420b2c4ef08f9 0x38e07183151532 0xbb20b8c89d1075) (w 0x13dc163419b860e 0x36c0bb423389e2 0x1f6c071848514b2 0x360c0a2804d00f6)) (q (w 0x1dbc07c82fd0356 0x2c92026c7f31022 0x29cc469883909b6 0x1340d5807b826a) (w 0xb22026c8110ede 0x18424b861b0b3e 0x5de00a822881b7 0x228a114c0151251))))) (q (q (q (q (w 0x5418642c3802a 0xbb600a8442858f 0x3582183c0150895 0x5423a430d802a) (w 0xb9600a82e4862b 0x8ba073c01501cd 0x542b7422f802a 0x9e600a8278862f)) (q (w 0xfba11cc0150471 0x540964329802a 0xcb600a8dbe825b 0x94a156c0150559) (w 0x2a640264015802a 0x134c11980b8809b 0x39e073811e84a7 0x47e5948bc3041d))) (q (q (w 0x132107c0db0329 0x41c3604335913a 0xcd619a883a867f 0x47a1a1cc0f0099) (w 0x39a08fc4690e7e 0x11a408e8301067e 0xd4406e830a81cf 0x47623482df08f6)) (q (w 0x2ff408e88bf1071 0x1f463a812908d2 0x1340b88827009a 0x109c08f407d9022) (w 0x31d407389a5119a 0x136026812900fa 0x13441c80e3057d 0x69403d8343066a)))) (q (q (q (w 0x83a026ca991022 0x59c103407b826a 0x91c00b407d83d6 0x39e54c880a81c7) (w 0x13dc11984d1002d 0x47e54c8764823b 0x26944668bfd01c5 0x38e0058469026a)) (q (w 0x1320b3cbfd1651 0x7e416440e381c6 0x71c47486790cee 0xfac1998039021a) (w 0x2d2446988cd002e 0x14e4730823b026a 0x163444f800b0022 0x1340718a9908d2))) (q (q (w 0x377c0c381c08073 0x2c469805f059e 0x16342b6405f8246 0x13401c805f01c7) (w 0x13615d81308073 0x2f3202fc17f0e09 0x1a1c032410d9af2 0x242a091c83b00cb)) (q (w 0x31a421c83cd0b8a 0x14c2718b370a42 0x56449841318356 0x1fcc04281718ede) (w 0x13240be41c18ede 0xbfc27384e90e0a 0x134c34a8c9682fb 0xf3404d817c838f)))))))) (q (q (q (q (q (q (q (w 0x139c03b876d0d42 0x44c07c814509d2 0x2b421140778222 0x1d440d9810d0192) (w 0x31ec199836100ee 0x51403784591b06 0x138c40881c71072 0x1f6c41681c109b6)) (q (w 0x200c3b7815901f2 0x162472640778072 0x3e417e81c100ee 0x136c68b40778ede) (w 0x1d4204dc0771076 0x7040b8807f0efe 0x204403fc68f0ede 0x20ec04d8839130e))) (q (q (w 0x387a03bc76f00ee 0x2074091809b85fa 0x70441687db0022 0x262c08980f902b2) (w 0x3263b780391006 0x3240b8c0091071 0x52c6bc407780ee 0x2b7440e40c9838e)) (q (w 0x20ec19c831d0022 0x44c0e0882d0fb6 0xbf40ac80f9027e 0x1fc3b780391006) (w 0x13a03bc0771022 0x1fe054804f8202 0x20ec41687db1791 0x44e01c88030fe6)))) (q (q (q (w 0x26a0bec08f1be9 0x3bc08081071c02 0x2074477875117fe 0x20b43ed81a50022) (w 0x1dc09081131076 0x8bc25d8ca88137 0x44e01b8510820f 0x1f64055816102ed)) (q (w 0x6bc15981950326 0x35f4590822e8383 0x44a0b8c1710346 0xcb422680ad04fe) (w 0x8bc3a8873f035e 0x41e34381a3020e 0x28422b822712f5 0x2ac18b81c10452))) (q (q (w 0xcac09081af032a 0x17944b140a1811e 0x27c0b180d106de 0x23c050821d04fe) (w 0x4840d781930026 0x79c12740138656 0x13405185b70d76 0x2cd40bb82790fb2)) (q (w 0xa540ae815f10fa 0x2ac05480130046 0x6bc17081950326 0x41c18981ad0ea2) (w 0x26c17e81210656 0x4e01c87f300ee 0x26c00984db02e1 0x1fc0674013834a))))) (q (q (q (q (w 0x13609081af02a2 0x74c17e84c71ab5 0x20e40098011103a 0x364a009c09b00ca) (w 0x1a3c45783470436 0x6c403b407f8362 0x642047c0131022 0x23c0098811037e)) (q (w 0x1e4440e409b8ea2 0x10042f881e30ab2 0x7dc026803f0146 0x5e4080804f02fa) (w 0x1dc22f810d01a6 0x9e201fc0131022 0xffc23680ed02ba 0x10042c7817d16ba))) (q (q (w 0x120c01881510bd2 0x26c22f810d007e 0x23c0df88390612 0x323403b80131022) (w 0x6fc41c83090242 0x4c408883b011e 0xe543a8403f80ee 0x200c00984731072)) (q (w 0x4f440e408f8072 0xc241be810d0256 0x200c239883908be 0xfc04781b50072) (w 0x323403b80131022 0xfc23988390612 0x4c01c88031076 0xfc03f8076807f)))) (q (q (q (w 0x108a01fc0131022 0xfc04a812105ca 0x1dc00988110136 0xccc2f8804c80ff) (w 0x116c03f8531021a 0x26c0da803f012a 0x4e03b80131022 0xfe3b88035103d)) (q (w 0x2012026c38f0ec5 0xe44c3807783e2 0x14f4311407f8026 0x1fe434b807705fe) (w 0x1de01c801300fe 0x5a03fcc33002d 0xd1c10d81d71392 0x2df431587e8811f))) (q (q (w 0x223204dc2770d22 0x208204fc0171c12 0x1532050c7f70022 0x8ec40b882903a6) (w 0x2c13287ed0022 0x2be409840cf8026 0x84a069c4e317ba 0x21459b81430222)) (q (w 0x115c00b40ed80ee 0x3b60ce80ec8203 0x2bb2083c1c90f99 0x5ea089c0770682) (w 0x203410a88190d2e 0xdcc069811301da 0x33e06780770026 0x2be403b82fd09d9)))))) (q (q (q (q (q (w 0x1de03b84e317ba 0x15043f485871551 0x33c00986910476 0x30a43f440d380ee) (w 0x2022076c0110b0e 0xa2407687eb014a 0x1dc0698277019e 0x1db405a40778026)) (q (w 0x344469888de816b 0x173c12082c2819f 0xa2441e40d38422 0x9943fb80a10476) (w 0x6a076c01300ee 0xdbc1b380170346 0x3b43458e610656 0x1fda00dc2650026))) (q (q (w 0x39ca052c815014a 0x398404781b31356 0x39843f480130d16 0x1dc13280a50d16) (w 0x16a00dc01b0026 0x2c9418c81990412 0x9e202dc121108a 0x16fc16485f90526)) (q (w 0x124c52381e9021e 0xbf46328319120e 0x1cec1b985870b5a 0x2c3b484e311f2) (w 0x1a4400d8039009a 0x292c35c40778026 0x124c57e860d08ca 0x1341b984e311ca)))) (q (q (q (w 0x4c00587690072 0x6c03b87670036 0x6c653804c80ef 0x34ec35c408f8072) (w 0x2940f68906814b 0xdcc27188e508ca 0x23c01c801b009a 0x1dc3b8808f931a)) (q (w 0x4c005876906e6 0x1de01c801b009a 0x16a052c013047a 0x2c0528829059e) (w 0xe400d804d09c6 0x378202dc01300ee 0x1d4c0d78b99009e 0x4c46582cf0d22))) (q (q (w 0x6c02684e311f2 0x16c1b9808f0072 0x1dc01c801b009a 0x1dcc4a888ca80b7) (w 0x208203bc0130036 0xbfc47f8587027a 0x6c009805b00ee 0x2c465876880b7)) (q (w 0x4c02d868b0036 0xd9c062809e80ef 0x6c026832b06de 0x23e009868b0072) (w 0x1a2c1b78bfb002d 0x296009809f8346 0x77c26e84e107a9 0x19ac01c801b009a))))) (q (q (q (q (w 0xd9c00b83e30012 0x4c345832b06de 0x2943b8808f0ece 0x16c34588cb0036) (w 0x1d9a004c0770026 0x1fd2026c7610022 0x8ec3b8403f807e 0x16e009801b0ec2)) (q (w 0x1de0098009047a 0x16c03b80e30fe9 0x13202dc0090026 0x1de00d82ff027a) (w 0x15b42c3858d0fd5 0x16c17f8077027a 0x1d9a004c0090026 0xaac177801b0f22))) (q (q (w 0xe7434b84d31c0a 0x4c13b8de50026 0x16e01c801b04d6 0x188c2c3813d0ecd) (w 0x4c00d869705fe 0x9ac009805b1236 0x16e01c801b0012 0x1d8203bc2dd17e9)) (q (w 0x1a5c02d891b1cc2 0xe400d800904d6 0x1cc1d440098026 0x63c414401386ee) (w 0xe6000825c8037 0x2d202dc0011079 0x3e4057408f8276 0x50c02b83a6814b)))) (q (q (q (w 0x20f4536880480af 0xe740c080a4815f 0x7a41b689f4814b 0x72c1a882051276) (w 0x2142d68c3b1a86 0x2401c80a4816b 0x1cb4597842e8073 0x3160e88126814b)) (q (w 0x3b62ca873d1019 0x44e3fc8a6d1029 0xe40c080cd0009 0x134c05c4039873a) (w 0x76229801c8173 0x1ad41bb80510059 0x4ae36b86f30d4e 0xb41a980670881))) (q (q (w 0x1a9c1bb8013074e 0x1b6a009c6f30e16 0x440940678256 0x1bcc039802c8257) (w 0xb636186c50d36 0x29745968b310e01 0x2bba039c1a51a9e 0x1cc14b41318506)) (q (w 0x32e416b413b85fa 0x347417b415d8c5e 0x2ad20afc8a509a6 0x12f454e88950a2e) (w 0xfc408f862f185a 0x25a08fc8d51222 0xb9c09240978a6a 0x18bc1a288e482e3))))))) (q (q (q (q (q (q (w 0x133c31d8ba082f3 0x15ec61d82250486 0x21a0bdc5b50a6e 0xa1c01982c503d2) (w 0x1f0414f8283050a 0x5ec3b381d311be 0x1cec38b813510d2 0x1dac30f82d3035a)) (q (w 0xbf401c81df0012 0xe43b88a990eca 0x1dcc3b488bf02f7 0x234a0bec03914da) (w 0x11a40ab81650466 0x1da43b380ff0072 0xa2401c817d0eca 0x3fe01c876902f6))) (q (q (w 0xaba06fc0df168d 0x77c09d415789ae 0xe453687730ed6 0x5940af876482cb) (w 0x1dc401c80ff0ab6 0x47a0afc0390ec6 0x1dac0ef82ff011a 0x1dcc0af862f01fe)) (q (w 0x23601c876314da 0xa6418c81e90261 0x9d417d83370406 0x2340e680390ec6) (w 0xc6c1f8815c811b 0x6344e288d50392 0x2340b8800881ff 0x1124069411f8072)))) (q (q (q (w 0x34e34786bb0af6 0x3bc0b7878d1a5d 0x21bc14f83510976 0x34c3b381d30f82) (w 0xe7408f87650d1e 0x49417f8769090a 0x34e04680090072 0xc6428482830701)) (q (w 0x18bc0c680ff056a 0xbfc16980d30ee6 0x4943b581df0c3e 0x34e004808d0072) (w 0x31620d80c50db5 0xb8c041807d1129 0x24a03ec40503fe 0x31403e81d3167a))) (q (q (w 0x31a410584050e02 0x1f3c08c407d86e6 0x1bd41b981c5098a 0xeb411640c58dba) (w 0x211c0a980e50e4a 0xdcc093894707ce 0x5e404181fe81cb 0x101403e809704ae)) (q (w 0x1f61b98c690416 0x20e13986af066d 0x1ccc32785c70f51 0x31436e83bd07ce) (w 0x1f603e837301ca 0x283446f83551a61 0x328203ec07d1232 0x183414380270d72))))) (q (q (q (q (w 0x66c2dd827500ea 0xbfc041807d039a 0x23409280d306e6 0x2401c81df0ed6) (w 0x2f642ea80e0804f 0x1d61868aee8073 0x162041c7c70009 0x8e43df408d86ea)) (q (w 0x24013808d000a 0x3161ba87fe812f 0x43e18009000a 0x10fa04bc009012e) (w 0x34e2e181eb063a 0xa2070c2530fd5 0x39c3fe4029812e 0xa2400887fa812f))) (q (q (w 0x9c15e80291532 0x1644c3808281cb 0x1fa2041c02901ca 0xbfc08340e5930e) (w 0x4660cd811a820f 0x145f580110f95 0x66c08340cd819a 0x3343df87ef007a)) (q (w 0x9c014808301f2 0x12e41088016807b 0x1a3c280836f0656 0x1dfc0d4874c819b) (w 0xa2400888210d1e 0x21bc1f8829a81f3 0x1efc0024107853a 0xa401380f90fde)))) (q (q (q (w 0xbfc0834005807a 0x20243e580f2807b 0x9c01e801105fe 0x20e00280830052) (w 0x20c2c982b91019 0x9c07280050052 0x1dca002c0050052 0x143b18a6d117e)) (q (w 0xa411c87708053 0x9c3b08a990eca 0xf2014c0050ec6 0x240148125004e) (w 0x14013804d000a 0x8fc6f28804800b 0xd1c03c8db8804f 0xa634781b10436))) (q (q (w 0x86c1a38079002d 0x396a01ec68f0362 0x311449083110a72 0x36ac0408665008a) (w 0x319418c8a4f12ce 0x18e40d1868705fa 0x69421d813a80f3 0x1d3414487528103)) (q (w 0x8e43af82fd035a 0x11a401a889f009e 0x61c0344083800a 0x269463a85670bd2) (w 0x2ff44668017054a 0xbc4126812908d2 0x11a45fe89a5037a 0x1463a84db0252)))))) (q (q (q (q (q (w 0x301c00b40838106 0x18f402788cd01cb 0x4a42348bfd0106 0x77c0404083800a) (w 0x3ea040c0050272 0x142348c75180e 0x2ce13980b281e7 0x7ea079c08301e5)) (q (w 0x3cc07782fd0166 0x1409c81df0106 0x392041c48500b2 0x14094846917fa) (w 0x2ce0028129119a 0x77c027804b14a5 0x121402c80050272 0x2cc0d282fd01de))) (q (q (w 0x2a645368083102a 0x1fdc01a88208107 0x20c01380048167 0xd404087e681e7) (w 0x14041823f0ffe 0x3bc42e874881f3 0x204462821f0fce 0x69c04187ff000a)) (q (w 0x8fc402800901f2 0x1e2040c083000a 0xbf419c83190dde 0x20140408807034a) (w 0x1e60028083047e 0x2065c38e471429 0x1e603c851301e5 0x1e4002813905cd)))) (q (q (q (w 0x3bc01886cc81e7 0x132408c81c30312 0xc2446a81c90976 0x1d2422f853b00f2) (w 0x14079823f043e 0x6d41a340f98106 0x201c3478883013a 0x8fc10f874901f2)) (q (w 0x276041800501e6 0x1e404e82890ff5 0x1a3c45640798106 0x182c1428a34813b) (w 0x74c14d88df077a 0x7c47b803f04e6 0x77c0a682fd034a 0x1e400080050272))) (q (q (w 0x14041823f0012 0x237c1ac8d3281e7 0x3f407a82850d56 0x1c1419888950de2) (w 0x10ec0298273079a 0x6941d188f71a9e 0x4e40ef814d05fa 0x14041823f0002)) (q (w 0x3ce079800900f2 0x3e64108ba91055 0x3bc0da80951bad 0x1fd410f88c50ea6) (w 0x1e40008139007e 0xfe0798009000a 0x5a421d8ab50389 0x23540e484c90232))))) (q (q (q (q (w 0x2ca04ac30902b6 0x3cc09e8095007a 0xfe002803f0612 0x16bc23d86170789) (w 0x3ee00b8e0909a2 0x2f041d383730035 0x3ac14a847f06a2 0x2d4c0378089196a)) (q (w 0xb94056804f0642 0x2c418781c309fe 0x48401f808301f6 0x117c0da809d0312) (w 0x1e4000821f0ea6 0x13e00280f30012 0x20cc03780cf19cd 0x18341428151010e))) (q (q (w 0x231446f80ef01ea 0x13c40f81d300e2 0xbf43a981b50242 0x409c81df043e) (w 0x1e401f800501e6 0x13e0048083018a 0x16c4139807d01f1 0xc6418683370456)) (q (w 0x29ec01f813903be 0x254410800f0002 0x1e41848005027a 0xc3a004c04f0012) (w 0x62407d80090242 0x87c3aa882108be 0x14079813d012a 0x3cc01e804f0612)))) (q (q (q (w 0x4a405f4005800a 0x55a004c0050212 0x15e462282c71cd2 0x13e403803f8d0e) (w 0x133419480b10101 0x2f4000810480df 0x35a038c0050012 0x1e600287f30d22)) (q (w 0xb2c6328319028d 0x3a4413826d105e 0xbbc03ec00509c6 0xd403c823d04c2) (w 0xfc41d4079800a 0xe3c0028079047a 0x8fc269806e807f 0x1c40028109007e))) (q (q (w 0xfe00280bd0012 0x1cc52c86c500d9 0x50c06a85d10876 0x3a441480851216) (w 0x6ac41887df0a76 0x1fd4057803f0ee2 0xaa036c0050022 0xdcc042893b0446)) (q (w 0x443fa80e90036 0xfc3b881ab0a76 0x1454002806d090a 0x50c019808e8057) (w 0x214576890b06e6 0xcc00887f48067 0x121407480d90036 0xfc3b8853b0056))))))))) (q (q (q (q (q (q (q (q (w 0x55a00dc0050fbe 0x14001402b816e 0x10c06581b68007 0x1bec04c81f904be) (w 0x125c03d80db00d2 0x4d4234836901ba 0x141468075061a 0x5ac32a88e88087)) (q (w 0x88412f853302c6 0x1840fc8563032e 0x142c099843306da 0x133c0ab8523168e) (w 0x7a40218b010976 0x11a40dc830d00ea 0x1409a85ad051a 0x11a406e8c2080c3))) (q (q (w 0x14081810b0046 0x42c015802280db 0xc1a015c0050206 0x53c33381dd054e) (w 0x5d4163806d0056 0x184081810b0046 0x1fa42d680d9026a 0x14ec070828d0fda)) (q (w 0x6c01f80110aee 0x10ec0a4402b800a 0x3644ee806d80e6 0x29b43b9876b03be) (w 0x1be01f802b000a 0xfc03782530ec9 0xfc030406f8036 0x6c05a8513073a)))) (q (q (q (w 0x1bc0d5890b01de 0x2d2c71d40618056 0x604039843b1596 0x1c60d589dd073a) (w 0x1ce015806f011a 0x2d403980611055 0xac0378a6d0036 0x10ec05d806680c3)) (q (w 0x242c0a180d50ba2 0xe740c0808501b2 0x2d44058a6d102a 0x202c069800504a6) (w 0x16412980b5102a 0x29b4015806f00c2 0x1d8a015c01b0002 0x304062800100e2))) (q (q (w 0xfc01580110036 0x6c000802b009e 0x9143fc404f800a 0x6c000802b009e) (w 0x9bc00c80148037 0x20e400ac28d059a 0x1b0200cc0050036 0x5cc3b7402b8216)) (q (w 0x13e00c801b007e 0x7e40db827d0195 0x1ec06d86fb0132 0x29c40538b470266) (w 0xc3424084d702ae 0x784543804300ea 0x11a401f82b10372 0x6400185130022))))) (q (q (q (q (w 0x186002801b051a 0x97c0ab865d01bd 0xb1c02180750902 0x51407781b900c2) (w 0xfc2d68003051a 0x144c042801908d2 0x443f9804f0356 0x2042001c0050036)) (q (w 0x6400d800304a6 0xe002801b002a 0x20b42718235143d 0x1fcc09181ab0fb6) (w 0x200c01f876f0022 0xe00d88390006 0x11242e9892f0bf9 0x184c31d83231c12))) (q (q (w 0x35fc18a815905de 0xfc2d6869517aa 0x20e4001881109a6 0x129a001c0050036) (w 0x1400180158b0e 0x6600284a68007 0x47200dc0050055 0x2662015c8d3018e)) (q (w 0x4143b1403f8d8a 0xb2c12d404f800a 0x18600281df0006 0x19e09781370e6d) (w 0x834004816f070e 0x13c001828d00c2 0x19c0154061800a 0x13c030801b0012)))) (q (q (q (w 0x8c446a80b2809f 0xab40ee82ef0976 0x9b46cc82610596 0xc29d8035093a) (w 0x9aa01ac005051a 0x13c24281df003e 0xd402640618006 0x191c10b40358a76)) (q (w 0x2ad444a404d800a 0x4541058c69080a 0x1a3c384406786e6 0x19c3b982c903d2) (w 0xa340ef80d9097e 0x1da4002816f0ed6 0x7fa033c00501d2 0xc141ca864f0992))) (q (q (w 0x1064231876b03be 0x212c650899d1092 0x1da41b98067021e 0x1842898035009a) (w 0x13c001853b01d2 0x8dc0e24035800a 0x13646a89c50992 0xaf2027c28f1215)) (q (w 0x1efc00f87e90022 0xba030c0030022 0x2662017c0051532 0x29640b68377005a) (w 0x35400f85d1012e 0x21406c890b0286 0xb6002839d0302 0x6c09781370045)))))) (q (q (q (q (q (w 0xb4030401b8056 0xd407480030a76 0x44174402b800a 0x19a43ea402d8006) (w 0x1d1c57b80a10422 0x31041ca85d10632 0x1efc3f78a250fd2 0x379c323853b0022)) (q (w 0x1406c8003005a 0xfa016c02b006a 0x174451e827303de 0x444511833d1046) (w 0x242c6f381430066 0x2acc042864701b2 0x28fc66c4033800a 0x2de40cf804f1a9e))) (q (q (w 0xfe5598647098e 0x14ec01580330059 0x1401a80e90006 0x4403e87f28057) (w 0x200c13082ef1076 0xac084846f0012 0x2934135402d800a 0x42400482cb005a)) (q (w 0xb6002802b0ede 0x9fc16d816b0bb5 0x3a40fc80750b62 0x17f2019c005051a) (w 0xac413385ff0a96 0x864310827d00ea 0x12c29184330066 0x3bc0788a59021e)))) (q (q (q (w 0x5142e889790ea2 0x1a6418284c7035a 0xa343ed86470cd6 0xb423487f3010a) (w 0x6c40880d90022 0x14001802b1006 0x8640218b008067 0xe6417681f913c6)) (q (w 0xcac2e6888f00d2 0x440018647026a 0xb409c828d01d2 0xcc41d80050036) (w 0xf6a00dc02b1006 0x20b43ed82a9177e 0x6c016800300a6 0xac06c80110fe6))) (q (q (w 0x5843ec401b800a 0x35e40d98193061e 0x262019c30d02ee 0x344211804517e2) (w 0xdc12480a9015a 0xcc0ee827f0562 0xa3400880311112 0x117c01681390056)) (q (w 0x43c54580050366 0xc1ca87510286 0x443f9802d010a 0xac00d881101b2) (w 0xe0028015000a 0x4604580910045 0x40a00ac0050561 0x14085401b800a))))) (q (q (q (q (w 0xb6002828c8057 0xe32018c0051121 0x1446b4033800a 0xde00283a0806b) (w 0xee2021c0050749 0x141634045800a 0x13e00286d48097 0x2ae2030c00507ed)) (q (w 0x141514067800a 0x1c6002840c80df 0x113a039c00505a1 0x141c34075800a) (w 0x1ee002831480f3 0x121a03ec00508ed 0x141004081800a 0x21e002849a8107))) (q (q (w 0x60a044c0050939 0x14255408b800a 0x2460028108811f 0xb3204ac0050595) (w 0x140964097800a 0x28600280d8813b 0xab2053c0050605 0x1413040a9800a)) (q (w 0x1d940318112800b 0x32c226810080c7 0x2be18c8070815b 0x272058c62103f1) (w 0x24442e409d889a 0x21c03980228167 0x8e4036876080e7 0x28400489dd03be)))) (q (q (q (w 0x21e00f808a80db 0x8a036c1df00da 0x1b200dc01b0056 0x8e001805900de) (w 0x9ec0908c850e91 0xbbc0f2833d0076 0x2240028095008a 0xc050802d0122)) (q (w 0xac03787628057 0x12a2011c0030046 0x540e5820500aa 0x3bc04287c705de) (w 0x546f7804a8057 0x81402881cb01ce 0xa0435481e9022e 0xb401583391696))) (q (q (w 0x344407789dd00b2 0x2140a180d5021e 0xbc3f480a11216 0x1fe400487651012) (w 0xa2c21e402b8006 0xd440288b0101ce 0xac012805714b2 0x43c07784690f8e)) (q (w 0x242c042814301aa 0x202401787e90142 0xc3fc80090eca 0x271446c893c804b) (w 0xc142e8801311aa 0xa8436d86dd072a 0x9428a862f156a 0x27740a18d1101aa))))))) (q (q (q (q (q (q (w 0x1d943f4890b010a 0x1fe43e38009005e 0x16405080231012 0x404540098006) (w 0x32c418c8d2c8027 0x965908cde8047 0x2e8c05682691961 0xae13e8095005a)) (q (w 0x1d44015809d02ad 0x20742ad89910b1e 0x43f980050096 0x1774413402b8006) (w 0x10401d80250056 0x11402581e50092 0x25405080050112 0x43b78031005a))) (q (q (w 0xc00484e30116 0x15740e78066800b 0x229c6598259091a 0x9629a84e308c6) (w 0xae0d58cc100bd 0x29428c83250d41 0xac31a8cb3004a 0x2b0c06187751982)) (q (w 0x1f7c4ee8de70f12 0x6ac271881f1062 0x6ac21d40258006 0xc7418d86d68057) (w 0x6ac54981ba805f 0x8d4015802f0056 0x240128001105a 0x12fc1254005800a)))) (q (q (q (w 0x138c31780070836 0x2407680a1000f 0x1a012c00503be 0x6ac0048c0501da) (w 0x1d82002c005004a 0xb40114007847a 0x8f43b38769006a 0x138c045823b000e)) (q (w 0xc002800b0012 0x662c68018800f 0x25c011c08500f9 0x202012c1ab0fea) (w 0x1c00c80250d22 0x9440044005800a 0x4943b74005800a 0x20740d3881e800f))) (q (q (w 0x8c04d40258006 0x121413581a1012e 0x24095881100ba 0x118c51a4023800a) (w 0x13c0ea86e70c1e 0x1ac09f402b8d4e 0x82c015811108ca 0x9ac6f387c70a6a)) (q (w 0x277436b86db090a 0x2034404862f1036 0x2400280a1156a 0x2141bf402b8006) (w 0x11945cb814302aa 0x5fc017cde70222 0x1b6c36b86fd0056 0x206c0508ab513ba))))) (q (q (q (q (w 0x1f1c242826b1012 0x14011862f101a 0x2e2002c0030012 0xc3fd8005056e) (w 0x2df2004c003103e 0x242428025012e 0x260018005103e 0x132011ca990009)) (q (w 0x240508ab5060a 0x2600483050392 0x144c54c80270ec5 0x1d8c69f80a8804f) (w 0x9e00280270046 0x1fa015c6970101 0x1a541fd84d30296 0x1ff2018c005100a))) (q (q (w 0x43c52c8def00a2 0x50c07b80f100f6 0x1f9c042890b09a6 0x1440286950062) (w 0xb43e18009004e 0xcca018c0230142 0x5c3fe80110b06 0x70c049808306fa)) (q (w 0x12ec26484c10366 0xc141ca88d50e92 0x1f0c0048ab51036 0xc431780a10ffe) (w 0xd600284590046 0x15402b89371389 0x3dc0788305147a 0x277448581430db6)))) (q (q (q (w 0x1f9c55a881b010a 0x284018862f006a 0x1ffc3e18009004e 0x24450d40238046) (w 0x4c01140278362 0x12a470e83908027 0x11c19d85d105e6 0x379c28683750672)) (q (w 0x2ba45a540318142 0xdd4018843b0ba2 0x27740098de70a1a 0xc601180090142) (w 0x2b2c37e802f0d4d 0xdd401885d115ee 0x27740098de70a1a 0x1d82009c0230142))) (q (q (w 0x1da407f85bf158e 0x168c138845f138e 0xcf439d8cb90126 0xe5426484c1138a) (w 0x277455a8be7060a 0x1404a80a10ed6 0x8c009862f1036 0x1e2017c1df0012)) (q (w 0x32e41e6868912be 0x1b745f384c90982 0x2840b789dd156a 0x1401780270ed6) (w 0x24009862f1036 0x2f4a017c1df0046 0x29ec57b800d00ce 0x191c1828c410ba2)))))) (q (q (q (q (q (w 0x206c05089dd1bce 0xbc01180090c5e 0x254013400d8026 0x4e006876f000a) (w 0xd6c1d980690035 0x20c08680110282 0xe543a88c8d005a 0x20e41828b3f0632)) (q (w 0x1405084590192 0x62c2c74027801a 0x267c5b787a30132 0x6cc13e80ab1112) (w 0xc193802d08be 0x2d2c51e8db6805f 0x19cc6888023166e 0x134c03d802f0ea2))) (q (q (w 0x4e43ed882d0d2a 0x21400480050142 0x4c00680270fe6 0x206c26a8b3e804f) (w 0x2401388390c5e 0x4c3ed882d0046 0x14015800d0142 0xb040588072800b)) (q (w 0x25c016800b00e2 0x1d8c53687728013 0x1436c89ac8017 0x2e002800a801b) (w 0x55c00b8507045d 0x68c3438061065a 0x1451888148027 0x411c88068047)))) (q (q (q (w 0x21c00280e31076 0x77c3b988150fee 0xcbc3b04027800a 0xc6021800a805f) (w 0x1a01ac043004d 0x18c0188035003e 0xc6002802703be 0x25c314858d005d)) (q (w 0x1d52013c0270062 0x20ec02d83950166 0x1fdc54c80e3100e 0xbe00280270ee6) (w 0xa401782eb004d 0xa42014c02f004e 0x1d8c003868f072a 0xa43b08c011532))) (q (q (w 0x3362003c027005e 0x5fc5bc890f129a 0x20f2014c0f1004f 0x1f8c0378001003e) (w 0x20ea017c003000a 0x1fdc003802f0032 0x28c0bb4019800a 0x4400b8185133e)) (q (w 0x12ec0418c4f0a52 0x6cc16a82f906fa 0x9543aa8271063e 0x12fc59f83951306) (w 0x116441a805b0142 0x143fb8a99100e 0x20ec04b80228023 0x1fdc00c88150022))))) (q (q (q (q (w 0x2042008c005000e 0x213c00640199802 0x148465787b6801b 0x5c1f18cd906ae) (w 0x17242c189630072 0x1ccc0f4800d1052 0xcac37a86ff0e4e 0x4443b6807502fe)) (q (w 0x17440468de7021e 0x94003806f0356 0xc002861f14da 0x340fe81da8047) (w 0x11844b180e4801b 0x20a472085c903ea 0x1cc437a832b001a 0x3c451e87530d56))) (q (q (w 0x4fc0a1893901de 0x187c01285d10046 0x6ac6f3801114da 0xc003806f0002) (w 0xbd459f400d803e 0x12fc26382f91306 0x6ac00687d30a1a 0xc002800700de)) (q (w 0x359457a8a0a801b 0x1184232808f1b36 0x2b2440585350c1e 0x12ec26084c90b46) (w 0x18cc16c82f918a2 0x9cc3a5845d063e 0x260c1ca831904e2 0x28425f8b3f0ba2)))) (q (q (q (w 0x202440681130256 0xb40088007001a 0x20e2006c003000a 0x9a011cc0100ca) (w 0x20743ed882d0222 0xc0d58c0100de 0x94014813e804b 0x1bc40e87db105a)) (q (w 0x1c0018c010356 0x22003c0110046 0x3400340098656 0x1e008800d0032) (w 0x29b406082e90fe9 0x3600387e90022 0x1fcc004c09f0011 0x1e0088007001a))) (q (q (w 0x3600380cd0021 0xe5433487d50e8d 0x166c3fa832b0422 0x1e0088007001a) (w 0x1bc000803f1079 0xc00280890ee6 0x6c05783388003 0x20ec019803705de)) (q (w 0x205400280a10002 0x60028007001e 0x10c005801f0249 0x3600281df00c6) (w 0x3402180090edd 0x5341e640098002 0x1bc02982230eda 0x2c3404281430302)))))))) (q (q (q (q (w 0x36001839d1216 0xbe449d84890c91 0x44c40981d918a2 0xc7c033800d1012) (w 0x54177833914f6 0x81413a82730396 0x4c59a81e9117a 0x3bc0a1810f01aa)) (q (w 0x1c04280011216 0x14050802d0012 0x2243b940018006 0x81a004c005001e) (w 0x84138827911fa 0x34340f481f302ee 0x5c308864109b6 0x17242168d2f0d02))) (q (q (w 0x36108868f005a 0x2c00680770ed1 0xf43b3876f02de 0x1a3c2cd80a70116) (w 0x4003839d0012 0x31c0b340098006 0x24ea005c00308d2 0x814324853f0912)) (q (w 0x314417c82c903d2 0x2c403805b063e 0x35418c827300ce 0x344419c833d021e) (w 0x3bc00a82ef0286 0x20d4042839d028a 0x14050802d1042 0xac41d400b8006)))) (q (q (w 0x4003800f0016 0x81a002c0050012 0x740f485b708e2 0xdbc59a831704c6) (w 0x1a3c2c785010656 0x50c087839d005a 0x200400180850142 0x1405380070012)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h20 h27 h28 h32 h44 h52 h58 h59 h64 h78 h79 h91 h96 h106 h108 h120 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4128,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u20 Z1001 20),(R u101 Z1938 101),(R u120 Z2911 120)⟩,⟨Z159,(R (R Z1229 u84 84) u96 96),(R (R u106 Z2168 106) u122 122),(R Z3262 u123 123)⟩,⟨(R u106 Z489 106),(R u32 (R u14 Z1514 14) 32),(R u79 Z2418 79),Z3661⟩,⟨(R u79 Z755 79),Z1791,(R u120 Z2678 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u101 Z1986 101),Z3096⟩,⟨Z286,Z1319,(R u37 Z2278 37),Z3321⟩,⟨(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z1591 79) 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨(R u32 (R u14 Z791 14) 32),Z1822,(R u101 (R u85 Z2746 85) 101),Z4014⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),(R Z2035 u56 56),(R u121 Z3144 121)⟩,⟨Z385,(R (R u91 Z1389 91) u123 123),(R u14 Z2339 14),Z3449⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2823,Z4080⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1157 85),Z2064,(R Z3205 u122 122)⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),Z2387,Z3557⟩,⟨(R u79 Z660 79),(R u106 Z1753 106),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3928⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4133,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z1957,(R u57 Z2926 57)⟩,⟨Z172,(R u57 Z1254 57),Z2185,Z3293⟩,⟨(R u106 Z501 106),(R u14 Z1519 14),Z2425,Z3668⟩,⟨(R u79 Z764 79),Z1799,(R u120 Z2685 120),Z3999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4152,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1996 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u79 Z331 79),Z1331,(R u37 Z2291 37),Z3326⟩,⟨(R u91 Z548 91),(R u91 Z1597 91),(R Z2483 u108 108),Z3818⟩,⟨Z795,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2776 u56 56),Z4037⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1110 85),(R u120 Z2045 120),Z3166⟩,⟨Z401,(R (R u91 Z1393 91) u123 123),(R u14 Z2349 14),Z3500⟩,⟨Z597,(R u101 (R u65 Z1692 65) 101),Z2571,Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1882 37),(R u120 Z2837 120),Z4086⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),(R u121 (R u106 Z2093 106) 121),(R Z3210 u122 122)⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2399,Z3610⟩,⟨(R u14 Z684 14),(R u106 Z1758 106),Z2627,Z3933⟩,⟨Z936,(R u37 Z1908 37),(R u120 Z2897 120),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1049 21),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨Z180,(R u121 Z1271 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3301 120)⟩,⟨Z516,(R (R Z1547 u78 78) u96 96),Z2429,Z3691⟩,⟨(R u79 Z772 79),Z1809,Z2700,Z4003⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4158,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),Z2009,(R u57 Z3111 57)⟩,⟨(R u79 Z344 79),(R Z1339 u122 122),(R u101 Z2311 101),Z3352⟩,⟨(R u91 (R u79 Z555 79) 91),(R u32 Z1609 32),(R Z2487 u108 108),Z3824⟩,⟨(R u79 Z810 79),(R Z1865 u108 108),(R u120 Z2792 120),Z4042⟩⟩,⟨⟨(R u1 Z92 1),Z1129,(R u120 Z2049 120),(R (R Z3183 u58 58) u190 190)⟩,⟨Z405,Z1436,(R u106 Z2366 106),Z3506⟩,⟨(R Z613 u108 108),Z1712,(R Z2588 u122 122),Z3915⟩,⟨(R u20 Z897 20),(R u101 Z1890 101),(R u120 Z2841 120),Z4090⟩⟩,⟨⟨(R u20 Z149 20),Z1182,(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z460 14),(R u32 Z1501 32),Z2409,Z3635⟩,⟨(R u14 Z691 14),Z1771,(R Z2641 u123 123),Z3938⟩,⟨(R u91 Z979 91),(R u37 Z1913 37),(R u120 Z2903 120),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨(R Z191 u84 84),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2219 u108 108) u123 123),(R Z3313 u96 96)⟩,⟨(R u79 Z539 79),Z1553,Z2444,Z3699⟩,⟨Z777,Z1814,(R u37 (R u21 Z2720 21) 37),Z4007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4165,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1086 21),Z2022,(R u121 Z3132 121)⟩,⟨Z372,(R u91 Z1373 91),Z2325,Z3424⟩,⟨Z565,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2537,Z3868⟩,⟨Z830,(R Z1869 u108 108),Z2796,Z4047⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1140 21),(R u120 Z2054 120),Z3198⟩,⟨(R u1 Z414 1),(R u21 Z1458 21),(R Z2379 u78 78),Z3522⟩,⟨(R Z617 u108 108),(R Z1737 u42 42),(R Z2593 u122 122),Z3921⟩,⟨Z903,(R u101 Z1895 101),Z2851,Z4094⟩⟩,⟨⟨(R u20 Z155 20),(R u32 Z1196 32),(R u106 Z2161 106),Z3241⟩,⟨(R u14 Z471 14),(R u14 Z1510 14),Z2414,Z3644⟩,⟨(R (R u14 Z695 14) u142 142),Z1782,(R Z2646 u123 123),Z3989⟩,⟨(R Z985 u84 84),(R u101 Z1933 101),(R u120 Z2907 120),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4130,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨(R u20 Z160 20),Z1235,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3263 u123 123)⟩,⟨(R u106 Z495 106),(R u32 Z1515 32),Z2420,Z3663⟩,⟨(R u79 Z758 79),Z1796,(R u120 Z2679 120),Z3994⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4148,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u101 Z1987 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z289,Z1325,(R u37 Z2281 37),Z3322⟩,⟨(R u79 Z545 79),(R u91 Z1592 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3811⟩,⟨(R u14 Z792 14),Z1825,Z2753,Z4015⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1107 85),Z2042,(R u121 Z3150 121)⟩,⟨Z387,(R (R u91 Z1390 91) u123 123),Z2343,Z3488⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1876 37),Z2824,Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R u57 Z2076 57),(R Z3206 u122 122)⟩,⟨(R u65 Z440 65),(R u85 Z1482 85),Z2388,Z3559⟩,⟨(R (R Z669 u69 69) u78 78),Z1754,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3930⟩,⟨(R Z930 u84 84),Z1905,(R u120 Z2890 120),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4134,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1044 21),Z1958,(R u57 Z2927 57)⟩,⟨Z174,(R Z1256 u27 27),Z2188,(R u120 Z3295 120)⟩,⟨(R u106 Z505 106),(R u14 Z1520 14),(R u79 Z2426 79),Z3670⟩,⟨(R u79 Z768 79),Z1800,Z2687,Z4000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4153,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1997 101),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u79 Z334 79),(R Z1336 u122 122),(R Z2299 u173 173),Z3327⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z1598 79) 91),(R Z2484 u108 108),Z3820⟩,⟨(R u32 Z796 32),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2777 u56 56),Z4038⟩⟩,⟨⟨Z88,(R u85 Z1111 85),Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z402,(R u91 Z1423 91),(R u106 Z2356 106),Z3501⟩,⟨Z603,(R u101 (R u65 Z1698 65) 101),Z2580,Z3909⟩,⟨Z883,(R u37 Z1885 37),(R u120 Z2838 120),Z4087⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R u121 (R u106 Z2096 106) 121),Z3211⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R Z2404 u15 15),Z3613⟩,⟨(R u14 Z687 14),Z1761,Z2630,Z3934⟩,⟨(R u20 Z943 20),(R u37 Z1909 37),(R u120 Z2898 120),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨Z182,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3302⟩,⟨Z521,(R (R Z1549 u78 78) u96 96),Z2435,Z3692⟩,⟨(R u79 Z773 79),Z1810,(R u37 (R u21 Z2710 21) 37),Z4004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4159,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),Z2011,(R u57 Z3112 57)⟩,⟨(R u79 Z346 79),(R Z1340 u122 122),(R u101 Z2316 101),Z3375⟩,⟨(R u79 Z556 79),(R u32 Z1614 32),Z2488,Z3825⟩,⟨(R u79 Z812 79),(R Z1866 u108 108),(R u120 Z2793 120),Z4043⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1130 21),(R u120 Z2051 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z406,(R (R Z1446 u84 84) u96 96),(R u106 Z2367 106),Z3517⟩,⟨(R Z614 u108 108),Z1724,(R Z2589 u122 122),Z3916⟩,⟨(R u20 Z898 20),(R u101 Z1891 101),(R u120 Z2842 120),Z4091⟩⟩,⟨⟨Z150,(R u32 (R u20 Z1187 20) 32),(R u106 Z2148 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z462,(R u32 (R u14 Z1503 14) 32),Z2411,Z3639⟩,⟨(R (R u14 Z692 14) u142 142),Z1773,(R Z2642 u123 123),Z3939⟩,⟨(R u91 Z980 91),(R u37 Z1914 37),(R u120 Z2904 120),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u37 Z1974 37),(R u121 Z2944 121)⟩,⟨(R u14 Z262 14),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2220 u108 108) u123 123),Z3317⟩,⟨(R u91 Z541 91),(R u32 Z1557 32),Z2450,Z3752⟩,⟨(R u14 Z788 14),Z1817,(R u101 (R u85 Z2736 85) 101),Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4166,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),Z2026,(R u121 Z3137 121)⟩,⟨(R Z378 u136 136),(R u91 Z1375 91),Z2329,Z3427⟩,⟨Z567,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2541,Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1870 u108 108),Z2797,Z4048⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1142 21),Z2055,Z3199⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),Z2382,Z3524⟩,⟨(R (R Z644 u5 5) u15 15),(R u106 Z1749 106),Z2594,Z3923⟩,⟨Z908,(R u101 Z1896 101),Z2858,Z4097⟩⟩,⟨⟨Z156,(R u32 (R u20 Z1199 20) 32),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3258 u123 123)⟩,⟨Z473,(R u32 Z1511 32),(R u79 Z2415 79),Z3645⟩,⟨(R (R u14 Z696 14) u142 142),Z1785,(R u120 Z2674 120),Z3990⟩,⟨(R u20 Z990 20),(R u101 Z1934 101),(R u120 Z2908 120),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4131,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨(R u20 Z161 20),(R u57 Z1242 57),Z2170,Z3291⟩,⟨Z499,(R u32 (R u14 Z1516 14) 32),(R u79 Z2421 79),Z3665⟩,⟨(R u79 Z759 79),Z1797,Z2681,Z3997⟩⟩,⟨⟨⟨Z35,Z4149,Z35,Z35⟩,(R u85 Z1069 85),(R u101 Z1988 101),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z295 u69 69) u78 78),Z1326,(R u37 Z2284 37),Z3323⟩,⟨(R u91 Z546 91),(R u79 Z1595 79),Z2477,Z3816⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2770,Z4016⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1108 85),(R u120 Z2043 120),Z3155⟩,⟨Z396,(R (R u91 Z1391 91) u123 123),(R u14 Z2344 14),Z3495⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1878 37),(R Z2829 u56 56),Z4084⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),(R u57 Z2080 57),(R Z3207 u122 122)⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2390,Z3560⟩,⟨(R u14 Z674 14),(R u106 Z1755 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3931⟩,⟨(R Z932 u84 84),(R u37 Z1906 37),(R u120 Z2893 120),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4135,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1045 21),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨Z176,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3296⟩,⟨(R Z506 u78 78),Z1533,(R u79 Z2427 79),Z3689⟩,⟨(R u79 Z770 79),Z1801,(R u120 Z2690 120),Z4001⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4156,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z3105⟩,⟨(R u79 Z335 79),(R Z1337 u122 122),(R u101 Z2304 101),Z3328⟩,⟨(R u79 Z551 79),(R u79 Z1599 79),Z2485,Z3821⟩,⟨(R u32 Z797 32),Z1847,(R u120 Z2790 120),Z4040⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),(R u120 Z2047 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z403,(R u91 Z1424 91),Z2358,Z3503⟩,⟨Z608,(R u101 (R u65 Z1703 65) 101),Z2583,Z3910⟩,⟨(R u20 Z894 20),(R u37 (R Z1888 u5 5) 37),(R u120 Z2839 120),Z4088⟩⟩,⟨⟨Z139,(R u85 Z1171 85),(R u121 (R u106 Z2100 106) 121),Z3231⟩,⟨Z455,Z1496,(R Z2406 u15 15),Z3632⟩,⟨(R u14 Z688 14),Z1765,Z2636,Z3935⟩,⟨(R u20 Z946 20),(R u37 Z1910 37),(R u120 Z2899 120),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨Z185,(R u121 (R u91 Z1277 91) 121),Z2211,(R u120 Z3304 120)⟩,⟨(R (R Z533 u15 15) u27 27),(R (R Z1550 u78 78) u96 96),Z2437,Z3694⟩,⟨(R u79 Z775 79),Z1811,(R u37 (R u21 Z2716 21) 37),Z4005⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4160,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),Z2016,(R u57 Z3117 57)⟩,⟨(R Z349 u69 69),(R u91 Z1369 91),(R u101 Z2320 101),Z3380⟩,⟨(R u91 (R u79 Z557 79) 91),(R u32 Z1620 32),(R u57 Z2490 57),Z3854⟩,⟨Z821,Z1867,(R u120 Z2794 120),Z4044⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1131 21),Z2052,Z3187⟩,⟨(R u1 Z408 1),Z1447,Z2369,Z3519⟩,⟨(R Z615 u108 108),Z1728,(R Z2591 u122 122),Z3917⟩,⟨(R u20 Z899 20),(R u101 Z1892 101),Z2849,Z4092⟩⟩,⟨⟨(R u20 Z151 20),(R u32 (R u20 Z1193 20) 32),(R u106 Z2150 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z465 14),(R u32 Z1504 32),(R u79 Z2412 79),Z3641⟩,⟨(R (R u14 Z693 14) u142 142),Z1774,(R Z2644 u123 123),Z3983⟩,⟨Z981,(R u37 Z1915 37),(R u120 Z2905 120),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4145,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R Z1983 u167 167),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z270 u5 5),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2221 u108 108) u123 123),Z3318⟩,⟨Z542,(R u32 Z1562 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u32 (R u14 Z789 14) 32),Z1818,(R u101 (R u85 Z2742 85) 101),Z4012⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),Z2029,(R u121 Z3138 121)⟩,⟨(R Z379 u136 136),(R u91 Z1378 91),Z2332,Z3428⟩,⟨Z570,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2548,Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),Z2804,Z4049⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),(R u120 Z2056 120),Z3200⟩,⟨(R Z429 u137 137),(R u85 Z1475 85),Z2383,Z3525⟩,⟨(R u79 Z656 79),Z1750,Z2613,Z3926⟩,⟨Z927,(R u101 Z1898 101),(R u120 Z2886 120),Z4098⟩⟩,⟨⟨(R u20 Z157 20),(R u120 Z1218 120),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3259 u123 123)⟩,⟨(R u14 Z476 14),(R u32 (R u14 Z1512 14) 32),Z2416,Z3649⟩,⟨(R (R u14 Z697 14) u142 142),Z1787,Z2675,Z3991⟩,⟨(R u20 Z992 20),(R u101 Z1936 101),(R u120 Z2909 120),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨Z163,(R u57 Z1245 57),Z2181,(R u120 Z3292 120)⟩,⟨(R u106 Z500 106),Z1518,(R u79 Z2424 79),Z3666⟩,⟨(R u79 Z760 79),Z1798,(R u120 Z2684 120),Z3998⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4151,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u101 Z1995 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R (R Z298 u69 69) u78 78),Z1328,(R u37 Z2290 37),Z3325⟩,⟨Z547,(R u91 (R u79 Z1596 79) 91),(R Z2482 u108 108),Z3817⟩,⟨(R u32 Z794 32),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2771,Z4036⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1109 85),Z2044,Z3158⟩,⟨Z400,(R (R u91 Z1392 91) u123 123),(R u14 Z2345 14),Z3498⟩,⟨Z592,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3906⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1880 37),(R Z2830 u56 56),Z4085⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R Z2086 u42 42),(R Z3209 u122 122)⟩,⟨(R u65 Z446 65),(R u85 Z1488 85),Z2394,Z3608⟩,⟨(R u14 Z681 14),(R u106 Z1756 106),Z2626,Z3932⟩,⟨(R Z933 u84 84),(R u37 Z1907 37),(R u120 Z2894 120),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4136,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z178,(R u121 Z1268 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3298 120)⟩,⟨Z512,Z1544,(R u79 Z2428 79),Z3690⟩,⟨(R u79 Z771 79),Z1808,(R Z2697 u84 84),Z4002⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4157,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R u57 Z3106 57)⟩,⟨(R u79 Z343 79),(R Z1338 u122 122),(R u101 Z2310 101),Z3351⟩,⟨(R u91 Z554 91),(R u32 Z1608 32),(R Z2486 u108 108),Z3823⟩,⟨(R u79 Z808 79),Z1851,(R u120 Z2791 120),Z4041⟩⟩,⟨⟨(R u1 Z91 1),Z1128,Z2048,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z404,(R u91 Z1430 91),(R u106 Z2361 106),Z3505⟩,⟨Z612,(R u101 (R u65 Z1704 65) 101),Z2586,Z3913⟩,⟨(R u20 Z896 20),(R u101 Z1889 101),(R u120 Z2840 120),Z4089⟩⟩,⟨⟨Z141,Z1180,(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z459,Z1500,(R Z2408 u15 15),Z3633⟩,⟨(R u14 Z690 14),Z1770,Z2639,Z3937⟩,⟨(R Z962 u27 27),(R u37 Z1911 37),(R u120 Z2902 120),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨(R Z188 u84 84),Z1288,(R (R Z2217 u108 108) u123 123),(R u120 Z3307 120)⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1552 u78 78) u96 96),Z2439,Z3696⟩,⟨(R u79 Z776 79),Z1813,(R u37 (R u21 Z2719 21) 37),Z4006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4161,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),Z2018,(R u57 Z3118 57)⟩,⟨Z353,(R u91 Z1372 91),(R u101 Z2322 101),Z3422⟩,⟨(R u91 Z558 91),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3866⟩,⟨(R (R Z829 u78 78) u96 96),(R Z1868 u108 108),(R u120 Z2795 120),Z4045⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1133 21),(R u120 Z2053 120),Z3194⟩,⟨(R u1 Z411 1),(R u21 Z1449 21),(R u106 Z2372 106),Z3521⟩,⟨(R Z616 u108 108),(R Z1734 u42 42),(R Z2592 u122 122),Z3920⟩,⟨Z901,(R u101 Z1894 101),Z2850,Z4093⟩⟩,⟨⟨Z152,(R u20 Z1194 20),(R u106 Z2152 106),Z3240⟩,⟨(R u14 Z470 14),Z1507,Z2413,Z3642⟩,⟨(R (R u14 Z694 14) u142 142),Z1775,(R Z2645 u123 123),Z3984⟩,⟨(R u91 Z982 91),(R u101 Z1932 101),(R u120 Z2906 120),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u101 Z1985 101),Z3052⟩,⟨Z285,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2222 u123 123),Z3319⟩,⟨(R u79 Z543 79),(R (R Z1579 u15 15) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u14 Z790 14),Z1819,(R u101 (R u85 Z2745 85) 101),Z4013⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1105 85),(R Z2034 u56 56),(R u121 Z3143 121)⟩,⟨Z381,(R u91 Z1384 91),(R u14 Z2333 14),Z3446⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1659,Z2560,Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1874 37),Z2806,Z4079⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1156 85),(R u120 Z2057 120),Z3204⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),Z2385,Z3555⟩,⟨(R u79 Z657 79),(R u106 Z1752 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3927⟩,⟨Z928,(R u101 Z1901 101),(R u120 Z2887 120),Z4099⟩⟩,⟨⟨(R u20 Z158 20),(R u120 Z1224 120),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3260 u123 123)⟩,⟨Z488,(R u32 Z1513 32),(R u79 Z2417 79),Z3651⟩,⟨(R u79 Z753 79),Z1788,Z2676,Z3992⟩,⟨(R u20 Z995 20),(R u101 Z1937 101),(R u120 Z2910 120),Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
