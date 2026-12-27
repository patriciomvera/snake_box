import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2652808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659824472116) (lf 57349) (lf 57349)) (lf 10847144907794660253730) (lf 13356277897) (lf 7449927727)) (node (node (lf 10268778631) (lf 15772467302) (lf 10268778631) (lf 10268778631)) (lf 15906218149) (lf 16040714383) (lf 139105067180221)) (node (lf 99516071190675) (lf 103366241173668) (lf 119311441764505) (lf 3326257)) (node (lf 14966841505) (lf 12953575599) (lf 1062977070778040516) (lf 9664552976))) (node (node (node (lf 873787397950718084) (lf 15772155968) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542538801160) (lf 630851) (lf 811091)) (node (lf 13758505101) (lf 16040468655) (lf 5704933395) (lf 17249009856)) (node (lf 1237015) (lf 4094124083) (lf 16846151899) (lf 3178821)) (node (lf 1319065) (lf 141300197728433) (lf 131407143297191) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 1925315) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 1679437) (lf 16712130775)) (node (lf 7674566190327676371080) (lf 35737416605713) (lf 46734747664404) (lf 3211535)) (node (lf 14429642899) (lf 35738221977645) (lf 14832853205) (lf 3178833)) (node (lf 1368227) (lf 1859779) (lf 1117020816129425576) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 14362173526) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 8707854109071898083468) (lf 8389615675)) (node (lf 12013723795) (lf 1466419) (lf 47834259308566) (lf 3309861)) (node (lf 972865490711134356) (lf 139101174472885) (lf 1859683) (lf 3252619)) (node (lf 125905692598437) (lf 56630687883271) (lf 68726792429645) (lf 105564391079976)))) (node (node (node (node (lf 286727) (lf 12080472116) (lf 286727) (lf 286727)) (lf 11342766215) (lf 14027366537) (lf 7449976913)) (node (node (lf 9731907717) (lf 16644923512) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 53331750412305) (lf 1153060609606910140)) (node (lf 117110136283283) (lf 103366241058964) (lf 16711885013) (lf 3178813)) (node (lf 855771900466610318) (lf 35738356260913) (lf 1062977070777794724) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 876635) (lf 2056439)) (node (lf 9731956871) (lf 12819226767) (lf 14430150867) (lf 3227907)) (node (lf 1252047976952643590) (lf 8254906427) (lf 1810525) (lf 3342661)) (node (lf 12953329817) (lf 1153027620231151776) (lf 9076870068535266164902) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (lf 876591) (lf 6241755205) (lf 2023639)) (node (lf 7674638256168252833928) (lf 3288670225) (lf 117112149942421) (lf 3326229)) (node (lf 14429642887) (lf 11658630518499585720364) (lf 16980353237) (lf 3244381)) (node (lf 29140078370853) (lf 11953868503918561476612) (lf 876643) (lf 15301640227))) (node (node (node (lf 1122313) (lf 15301640288) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 7449731143) (lf 16980598971)) (node (lf 1220629) (lf 1482931) (lf 119311441748119) (lf 3227943)) (node (lf 155035032051730) (lf 12685058221) (lf 8634112179769926238370) (lf 9663963152)) (node (lf 99517413499013) (lf 14430101703) (lf 139104127590573) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 15638143113) (lf 7382859856)) (node (lf 92919001391241) (lf 7449485359) (lf 6510223377) (lf 8255299647)) (node (lf 99516071190661) (lf 104465551376534) (lf 1117012018962530456) (lf 3326269)) (node (lf 999903581619536014) (lf 35738289143856) (lf 61029808136231) (lf 105563317338136))) (node (node (node (lf 10000343173) (lf 1597536) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 1794253) (lf 2056419)) (node (lf 11745222791) (lf 1450033) (lf 14430134419) (lf 3318163)) (node (lf 10268893319) (lf 16845889723) (lf 53332555767885) (lf 3293511)) (node (lf 12953329809) (lf 1597507) (lf 128108608659625) (lf 12885426211))) (node (node (node (lf 4764917767) (lf 126458065109076) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 14027432133) (lf 1153058410315186392)) (node (lf 3422724115) (lf 97318524493969) (lf 990910679573217428) (lf 3277079)) (node (lf 18143619768329) (lf 106115557187765) (lf 14967038159) (lf 3318163)) (node (lf 55528088969221) (lf 13758931077) (lf 1925347) (lf 876579))) (node (node (node (lf 22541666164741) (lf 16643981408) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 14027448519) (lf 68727731888189)) (node (lf 29138736029701) (lf 1466515) (lf 9076798002144061571270) (lf 3162411)) (node (lf 12550627475) (lf 1564735) (lf 55531981545509) (lf 105562780467216)) (node (lf 6641602578041397330052) (lf 14430036103) (lf 1135037413930401964) (lf 11275165736)))) (node (node (node (node (lf 1335431) (lf 12885688384) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1044953874094915720) (lf 7248412720)) (node (lf 1155085) (lf 7449600047) (lf 114912791199888) (lf 901182)) (node (lf 14295408773) (lf 135252682260630) (lf 549489738181656602) (lf 3277119)) (node (lf 53328528744465) (lf 106115691421857) (lf 60480052314150) (lf 117657945423896))) (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 1925327) (lf 1859763)) (node (lf 2951623176328392572936) (lf 4362477615) (lf 46734814781461) (lf 3293449)) (node (lf 118207768879239) (lf 1548349) (lf 12839366271999406669900) (lf 3244363)) (node (lf 319523) (lf 811075) (lf 16712016101) (lf 1335363))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 15906480325) (lf 140754200363224)) (node (lf 10403094675) (lf 106114751766673) (lf 1761367) (lf 3178785)) (node (lf 17593863946248) (lf 139100906021045) (lf 53332488618016) (lf 3178861)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 7315693645) (lf 16644333688))) (node (node (node (lf 84122371432583) (lf 15772450916) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 16040714439) (lf 68727664771132)) (node (lf 10182836929063844724740) (lf 32988906012692) (lf 9076798002144061472918) (lf 3309867)) (node (lf 990895282853200020) (lf 12953575611) (lf 55531914428452) (lf 117657408552976)) (node (lf 1368103) (lf 8486466157489704943750) (lf 7449927727) (lf 105565196386356))))) (node (node (node (node (node (lf 155653) (lf 12080382004) (lf 155653) (lf 155653)) (lf 10847144907794593103878) (lf 14564335815) (lf 131407143362735)) (node (node (lf 11342520455) (lf 136354877866086) (lf 11342520455) (lf 11342520455)) (lf 12684992653) (lf 8781650092566125265038) (lf 141304224653533)) (node (lf 117108257235091) (lf 103366241173652) (lf 16711885015) (lf 3227955)) (node (lf 10403111055) (lf 1564859) (lf 1062977070778040484) (lf 15771762704))) (node (node (node (lf 1089541) (lf 136352327729216) (lf 1089541) (lf 1089541)) (lf 26391030841352) (lf 745549) (lf 811059)) (node (lf 13758472325) (lf 12819226791) (lf 6107619411) (lf 3162371)) (node (lf 47830433718291) (lf 8254890043) (lf 14967070875) (lf 3227973)) (node (lf 1319057) (lf 141300197630113) (lf 9076870068535266394310) (lf 15771828248))) (node (node (node (lf 7231862348606289805445) (lf 16643981379) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 368675) (lf 5436448837) (lf 2040055)) (node (lf 7674638247921714299016) (lf 4362477613) (lf 50583239688212) (lf 3178773)) (node (lf 1237127) (lf 68723839311925) (lf 16980353243) (lf 3293521)) (node (lf 1466531) (lf 1613893) (lf 1925227) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 15772336214) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 1695823) (lf 1007707)) (node (lf 14161207443) (lf 3959857203) (lf 5839044630) (lf 3326245)) (node (lf 972861642219094152) (lf 12953559213) (lf 6913040483) (lf 3187075)) (node (lf 99517145063557) (lf 12027736550504854511682) (lf 68726792429613) (lf 11274838056)))) (node (node (node (node (lf 286739) (lf 15772057652) (lf 286739) (lf 286739)) (lf 15503532199) (lf 15638143173) (lf 7449976881)) (node (node (lf 92919001325701) (lf 16912449643) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 5436465169) (lf 1153060609606779068)) (node (lf 10268876933) (lf 12013854871) (lf 14564368537) (lf 3244349)) (node (lf 999887088542466190) (lf 35738356260897) (lf 1892455) (lf 10939990040))) (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (lf 128104447402149) (lf 12175328519692063703106) (lf 2023651)) (node (lf 96216999387271) (lf 16040583343) (lf 14698586323) (lf 3252619)) (node (lf 10268893331) (lf 3959840795) (lf 53332555817045) (lf 3162439)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (lf 483363) (lf 7315497029) (lf 2039929)) (node (lf 1204243) (lf 4362477585) (lf 121510599237781) (lf 3162391)) (node (lf 1253401) (lf 11658900736126696767540) (lf 16980353229) (lf 3277149)) (node (lf 55528357437477) (lf 11953940561512599404548) (lf 1007723) (lf 15302156388))) (node (node (node (lf 13745036271623) (lf 15435874400) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 5302181903) (lf 1135045110511911098)) (node (lf 29138736029715) (lf 12550840499) (lf 119311441649815) (lf 3260711)) (node (lf 1269907) (lf 139100905971885) (lf 1876069) (lf 10939924496)) (node (lf 125906229502117) (lf 15503843527) (lf 130307497500845) (lf 11275075624)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 127005338427527) (lf 1044953874766020804) (lf 7382859824)) (node (lf 10268844169) (lf 4228243495) (lf 12396644407632502292496) (lf 999534)) (node (lf 117108257235077) (lf 135252682358950) (lf 1794139) (lf 3162431)) (node (lf 999903581216882830) (lf 35738289143840) (lf 60480052543558) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 15301640259) (lf 11074084997) (lf 11074084997)) (lf 128104447385737) (lf 1925325) (lf 2056403)) (node (lf 927837190414786694) (lf 35737416622121) (lf 8043744303020015894674) (lf 3326211)) (node (lf 1253527) (lf 12550824091) (lf 68725987057749) (lf 3342663)) (node (lf 106113677861009) (lf 565315) (lf 16712016103) (lf 12886237248))) (node (node (node (lf 4765048839) (lf 14227955796) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 14832771277) (lf 140754200477928)) (node (lf 3422740499) (lf 106114751783057) (lf 972894631594852500) (lf 3293463)) (node (lf 18143619751945) (lf 12953559227) (lf 122610177982670) (lf 3162467)) (node (lf 29140078338053) (lf 15369674949) (lf 2056427) (lf 1925155))) (node (node (node (lf 22541666230281) (lf 16912449632) (lf 22541666230281) (lf 22541666230281)) (lf 3984766962290204639244) (lf 14966989007) (lf 68726792364093)) (node (lf 46730922074117) (lf 1482805) (lf 8191327264458147414166) (lf 3195179)) (node (lf 14832328845) (lf 4362592315) (lf 59930162274341) (lf 9664225296)) (node (lf 8412490009117514285188) (lf 15503777927) (lf 1957999) (lf 15771959336)))) (node (node (node (node (lf 1597575) (lf 125357211287616) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 1044953874766020744) (lf 1007715)) (node (lf 1207006482650996740) (lf 11879702695) (lf 1728595) (lf 141304224751809)) (node (lf 14295670933) (lf 1107989973884518550) (lf 14967087323) (lf 3309887)) (node (lf 53330676293657) (lf 141300197744817) (lf 131407277777063) (lf 10201333784))) (node (node (node (lf 13221601413) (lf 876611) (lf 13221601413) (lf 13221601413)) (lf 1044928033423917192) (lf 1794243) (lf 1728691)) (node (lf 2951695242168969035784) (lf 35737416605737) (lf 51132995510293) (lf 3326217)) (node (lf 14429659287) (lf 35738222026805) (lf 12839492374438441861196) (lf 3260747)) (node (lf 417827) (lf 1614019) (lf 136904835899561) (lf 1597603))) (node (node (node (lf 13355786375) (lf 14362083414) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 13758931085) (lf 2056315)) (node (lf 12013707411) (lf 106114751733905) (lf 47834326425623) (lf 3211553)) (node (lf 17593863929864) (lf 16980091067) (lf 6510313504) (lf 3309933)) (node (lf 88255274414894044026257412) (lf 8412670172895966150788) (lf 7315693613) (lf 16912449571))) (node (node (node (lf 92918464454791) (lf 136354743648356) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 13893165199) (lf 563017030879117372)) (node (lf 10182981044251920580612) (lf 29140413874196) (lf 9076798001593970114710) (lf 3326251)) (node (lf 990895282853200012) (lf 12953575611) (lf 59380406452260) (lf 9664462864)) (node (lf 56628003282983) (lf 14027382981) (lf 909391) (lf 12080144436))))) (node (node (node (node (node (lf 286725) (lf 125356405981236) (lf 286725) (lf 286725)) (lf 11745435815) (lf 14564253833) (lf 131407344877774)) (node (node (lf 84122371432581) (lf 138553901154406) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 1712209) (lf 139104127525053)) (node (lf 12147925139) (lf 99517749035156) (lf 14564384921) (lf 3277107)) (node (lf 12819062935) (lf 1564847) (lf 1044961022799544484) (lf 136349106503696))) (node (node (node (lf 1409359877) (lf 138551351017536) (lf 1409359877) (lf 1409359877)) (lf 26391030824968) (lf 745551) (lf 679987)) (node (lf 918828891648401540) (lf 11745419407) (lf 5839151123) (lf 3187075)) (node (lf 47830433718279) (lf 4228341811) (lf 14698569883) (lf 3260741)) (node (lf 1581217) (lf 869299194305052832) (lf 9076870068535266394278) (lf 136349643374616))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 385059) (lf 6241787981) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 35737416572945) (lf 119311307530389) (lf 3227925)) (node (lf 14429642887) (lf 68723839311917) (lf 139103053717709) (lf 3162451)) (node (lf 1859747) (lf 55531042086981) (lf 893035) (lf 786467))) (node (node (node (lf 13356032135) (lf 136353804124246) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 5436465223) (lf 1007675)) (node (lf 14161240211) (lf 3557187603) (lf 122610110882003) (lf 3162407)) (node (lf 972865490711134344) (lf 139101174472877) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 125906229469349) (lf 12027664488512300269574) (lf 110016824868412175078228012) (lf 13087604776)))) (node (node (node (node (lf 9518817198302440767492) (lf 136351522422836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 14564237449) (lf 7449747505)) (node (node (lf 10268778629) (lf 16913358972) (lf 10268778629) (lf 10268778629)) (lf 3288719399) (lf 6510223437) (lf 1139548160517701820)) (node (lf 12147957909) (lf 12819161239) (lf 136903762026649) (lf 3277117)) (node (lf 999903581619568790) (lf 35738356162593) (lf 61029808365639) (lf 92369177608216))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 97318121824393) (lf 1695949) (lf 2023635)) (node (lf 11745239183) (lf 16040452239) (lf 14295916691) (lf 3260675)) (node (lf 10268893331) (lf 12819341499) (lf 68725987057755) (lf 3211591)) (node (lf 10805780625) (lf 1153027620231053472) (lf 136904835916005) (lf 12080021539))) (node (node (node (lf 1543626759) (lf 14227865684) (lf 1543626759) (lf 1543626759)) (lf 876603) (lf 7315628109) (lf 141303956300009)) (node (lf 1543675923) (lf 91880723694654925561987088) (lf 121510330671253) (lf 3211543)) (node (lf 18143619768341) (lf 11658900736126696767532) (lf 1135028616763703500) (lf 3293533)) (node (lf 29139809902597) (lf 14295867589) (lf 1941739) (lf 15435874339))) (node (node (node (lf 22541666164743) (lf 876640) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 7449731087) (lf 2072701)) (node (lf 46730922074131) (lf 12148170899) (lf 122609976631447) (lf 3309863)) (node (lf 1532059) (lf 16980091061) (lf 59930162520133) (lf 92368640737296)) (node (lf 125905692565637) (lf 13893165191) (lf 139104127393965) (lf 125355600674856)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (lf 15503515783) (lf 972891882010476680) (lf 60480387940400)) (node (lf 11342585993) (lf 7449468967) (lf 14027448465) (lf 8188182590)) (node (lf 117110136316053) (lf 135252682358934) (lf 6241869907) (lf 3211583)) (node (lf 1318945) (lf 35738289045536) (lf 60480052543526) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 15302418532) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 1695939) (lf 2056371)) (node (lf 1187857) (lf 26941189333009) (lf 1744981) (lf 3350935)) (node (lf 14429659287) (lf 16845856923) (lf 68725987057741) (lf 3162443)) (node (lf 1335331) (lf 581699) (lf 136904835915945) (lf 548899))) (node (node (node (lf 2582715319200744800263) (lf 15772319828) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1532077) (lf 15906513101) (lf 140754200477912)) (node (lf 5570224147) (lf 106114751766697) (lf 990909030104334484) (lf 3326231)) (node (lf 17593863946260) (lf 139101174472891) (lf 53332555735073) (lf 3309923)) (node (lf 55528894341157) (lf 14295801989) (lf 1941613) (lf 1335403))) (node (node (node (lf 9739988966106397196292) (lf 126459138850916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686309) (lf 16040730831) (lf 68727664902236)) (node (lf 46732801155093) (lf 33538661720085) (lf 9076798002144061571222) (lf 3244331)) (node (lf 846764701211852940) (lf 4362592303) (lf 59380406698052) (lf 13087408144)) (node (lf 8412526037914533249156) (lf 118211393151111) (lf 909415) (lf 136350717116456)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 1044953874766004360) (lf 1007699)) (node (lf 9731940485) (lf 12819243183) (lf 5839167571) (lf 17249042680)) (node (lf 117110136283269) (lf 1531963) (lf 14832853203) (lf 3326271)) (node (lf 53330676293649) (lf 141300197744801) (lf 128108608413863) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 1925187) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957384) (lf 1925339) (lf 1126035161941164210)) (node (lf 97316511015053) (lf 26941055115281) (lf 50583239802948) (lf 3326221)) (node (lf 1237139) (lf 68723839311931) (lf 12839492372788973043788) (lf 3293515)) (node (lf 811043) (lf 1630403) (lf 15638241449) (lf 14227767331))) (node (node (node (lf 11208351879) (lf 125358687682646) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 15906611405) (lf 1024123)) (node (lf 14161191059) (lf 864788446912544936) (lf 5839142982) (lf 3178789)) (node (lf 720660063086346376) (lf 106115557138605) (lf 6510215200) (lf 3342701)) (node (lf 99517413531813) (lf 1630279) (lf 8389501005) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 138553766936676) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 16040845519) (lf 68726725247036)) (node (lf 10182981059645083369476) (lf 32988905898004) (lf 14564384981) (lf 3178801)) (node (lf 990895282450497676) (lf 12953575599) (lf 128108474179749) (lf 125353990062096)) (node (lf 56627600613383) (lf 14564253893) (lf 909359) (lf 13087703092))))) (node (node (node (node (node (lf 155655) (lf 126455917625396) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 14564335813) (lf 131407344681134)) (node (node (lf 92918464454789) (lf 16643981419) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 6510223439) (lf 1153060609606910172)) (node (lf 14295408787) (lf 846776247694688404) (lf 136903762043033) (lf 3309875)) (node (lf 14966546575) (lf 1581121) (lf 1062975421309026468) (lf 138548129792016))) (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 745539) (lf 67076786634802)) (node (lf 1216014783430656015) (lf 16040452263) (lf 102157552558725185994768402) (lf 3195139)) (node (lf 1252013892092182534) (lf 4228341787) (lf 9224371956933029675162) (lf 3293509)) (node (lf 10805780625) (lf 1153027620231151792) (lf 9076843046387410583718) (lf 138548666662936))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (lf 483375) (lf 7315529805) (lf 2023655)) (node (lf 7674638256168252850312) (lf 4362477609) (lf 121510330785941) (lf 3277077)) (node (lf 1761431) (lf 68723570810925) (lf 14832804045) (lf 3178845)) (node (lf 1351717) (lf 55531042021381) (lf 909419) (lf 1335392))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 7449747535) (lf 16980599003)) (node (lf 7748434236364146507923) (lf 11289668610479358230546) (lf 119311441748167) (lf 3211559)) (node (lf 972865490711117960) (lf 16980123837) (lf 15504023779) (lf 83572547584016)) (node (lf 125905424130181) (lf 12027736546106338197510) (lf 139104127590605) (lf 116559507521576)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 15638143185) (lf 7315529777)) (node (node (lf 11342520453) (lf 138555109113976) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 53331750395921) (lf 1153060608667254972)) (node (lf 14295441557) (lf 16577257623) (lf 16711884953) (lf 3309885)) (node (lf 999903581619568782) (lf 292768064666468384) (lf 56631493189671) (lf 98966247473176))) (node (node (node (lf 4630814725) (lf 786499) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 1679555) (lf 2023603)) (node (lf 13892722831) (lf 8781505959783715618958) (lf 14698602707) (lf 3293443)) (node (lf 118207768879251) (lf 16845873339) (lf 68725718605909) (lf 3227975)) (node (lf 12953329817) (lf 1153027620096835744) (lf 15638257893) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 125358553464916) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 6241755149) (lf 141303956185305)) (node (lf 1812111379) (lf 106114751783081) (lf 990910679573217476) (lf 3227927)) (node (lf 13745439023113) (lf 11658900734477227950124) (lf 14967070935) (lf 3342685)) (node (lf 55528894308389) (lf 15369609413) (lf 1958123) (lf 15436374118))) (node (node (node (lf 13745036271621) (lf 1925216) (lf 13745036271621) (lf 13745036271621)) (lf 7315234853) (lf 495439944778039310) (lf 68727732019293)) (node (lf 46732801122323) (lf 1532083) (lf 118211661586583) (lf 3326247)) (node (lf 1794203) (lf 16980091053) (lf 59930162520101) (lf 98965710602256)) (node (lf 125906229436549) (lf 15503909063) (lf 1067481769849749676) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 117660629778496) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 1044949476048404616) (lf 7382630448)) (node (lf 11342651529) (lf 4228243471) (lf 14027432081) (lf 999486)) (node (lf 12147925125) (lf 135251876954262) (lf 8255152219) (lf 3244351)) (node (lf 35736342700049) (lf 35738154827808) (lf 56631426072614) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 15435874371) (lf 10000375941) (lf 10000375941)) (lf 1044931881915957412) (lf 1794255) (lf 1859795)) (node (lf 44533509398537) (lf 3288719401) (lf 51132995624981) (lf 3178761)) (node (lf 10268893319) (lf 9224227824150620029082) (lf 68725718556749) (lf 3195211)) (node (lf 303139) (lf 680003) (lf 15638257833) (lf 1597475))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 14832738501) (lf 136905708339416)) (node (lf 10134659219) (lf 97318390276241) (lf 990910679573102740) (lf 3277083)) (node (lf 13745371906056) (lf 12685107381) (lf 6510313552) (lf 3342691)) (node (lf 55528894275589) (lf 15369543813) (lf 8389501029) (lf 1925283))) (node (node (node (lf 9740061023700435124228) (lf 15301697636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685025453) (lf 14966972615) (lf 68727664902204)) (node (lf 46732801122309) (lf 32988906012708) (lf 9076770979996205891734) (lf 3260715)) (node (lf 990879889287708812) (lf 1432179870104240174) (lf 59380406698020) (lf 116557896908816)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 7449927759) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 12885778496) (lf 1597587) (lf 1597587)) (lf 26391030841380) (lf 647245) (lf 1007667)) (node (lf 11611021453) (lf 11879702671) (lf 6107603027) (lf 17249042624)) (node (lf 7822230218758660702340) (lf 4228358203) (lf 14832853147) (lf 3350935)) (node (lf 1297089473536073744) (lf 106115557105825) (lf 127008828350631) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 1597547) (lf 13221666949) (lf 13221666949)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 16712130791)) (node (lf 6493974569610265067656) (lf 3288703017) (lf 50583239802900) (lf 3162383)) (node (lf 14429642899) (lf 68723570860085) (lf 139103053766869) (lf 3342667)) (node (lf 1351843) (lf 1728707) (lf 16712016041) (lf 14228414548))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 15906480269) (lf 8389615707)) (node (lf 10403111059) (lf 797232803100295312) (lf 5839142934) (lf 3227941)) (node (lf 7969714099905612644488) (lf 12953559221) (lf 53332488618016) (lf 3285391)) (node (lf 95119098552453) (lf 56630687948871) (lf 8389500973) (lf 98967321215016))) (node (node (node (lf 92919001325703) (lf 15435915366) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 14966972559) (lf 141304224768237)) (node (lf 10268876947) (lf 103915996881045) (lf 136903762043093) (lf 3211569)) (node (lf 990895282853150860) (lf 1581247) (lf 130307497435301) (lf 126453501706256)) (node (lf 10846892702916925472774) (lf 15637995717) (lf 7449927759) (lf 116560312827956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a32448c3df09b9 0x18bc18c48938a92 0xda418443118622 0xc520f4c11703d2) (w 0x78c184431985d2 0x197434b4895822e 0x226624e84de912f 0x226e33a861d0979)) (q (w 0x105a44ec61d0d2d 0x116c052489f8b6e 0x228607a82f888b7 0x156a451c35f0605) (w 0x1c400648a58a6a 0x8b41d248a780da 0x18bc31c85a4845b 0x22ae2fa86949153))) (q (q (w 0x82456c62509bd 0x133c268803f020e 0x22c631984d0915f 0x127425f48b38d0e) (w 0x5ac0828174916b 0x4ac0988020916f 0x13cc31684f89173 0x13e61ea84d289e7)) (q (w 0x1d7c37548bb823a 0x21cc34d88188dd7 0xdec1c08262917b 0x23062b18592917f) (w 0x230e40685090ffd 0x2316287850b10ad 0x23143d285090f2d 0x1e6c2878870918f)))) (q (q (q (w 0x232e28587fe9193 0x206a466c50b1099 0x2052467c7e10b7a 0x16f42c048d18a16) (w 0x191410585a691a7 0x205c3f0881d07de 0x235e1f785a691ab 0x1f8446a85b71039)) (q (w 0x23661f784f691ab 0x1a4a46dc65d0d25 0x237e26e88dd8c3a 0x1302470c3cd099d) (w 0x197434a48e3893a 0x79443c826291cb 0x13ca473c1bf03ba 0x19a419b48e987e2))) (q (q (w 0x23b6366812691d7 0x572477c62f0605 0xb5413148f18342 0x23d6287880c91e7) (w 0x57247bc3cd09ad 0x6840c548f9835e 0x23f61b8839491f7 0x1a3247fc6830b01)) (q (w 0x1a4a480c5290baa 0x190c32b49038c3e 0x1b4a483c5bf120b 0x17d430b46b18d62) (w 0x1be43a8873c8da7 0x1952484c24f0856 0xbb4181490b8c86 0x237a487c109121b))))) (q (q (q (q (w 0x195a235c46b08da 0xfc4010446d8b7e 0x244e1b883149223 0x1bee12786b50df5) (w 0xc4248ac6410cad 0x24661bf89178412 0x15e248dc2f10629 0xdb4345491d8c46)) (q (w 0x24861ee84dc923f 0x57a491c66904c5 0x249e08789258342 0x1ffa367c7610d9d) (w 0x1a62494c10d021e 0x1524268492b8bea 0x15042a3843e925b 0x24c61748302925f))) (q (q (w 0x49c36ac6b50da9 0x24d613a82629267 0x21163ec88450041 0x24de282850f10c9) (w 0x16a249cc3f109ed 0x24f6105893b8c8e 0xc4249fc36d0605 0xba449f4941840a)) (q (w 0x1e9a4a1c11b127f 0xef448849458a66 0x251e31d84f69223 0x25260df81c10475) (w 0x1a5a4a5c5d50d1d 0x18ec18b494d8cc6 0x187c34b494f8c5a 0x254e2a1843e92a3)))) (q (q (q (w 0x93a4aac6250981 0x83411e46f98df2 0x227426f49578b6e 0x6bc086816692b3) (w 0x1f0c41688b892b7 0x192418b48b9826a 0x257e0e081c312bb 0xbf2457c92f115d)) (q (w 0x46426b492f839e 0x10fc0108547079a 0x22be45784ab095a 0x57a4b0c54711ed) (w 0x197433c49638126 0x1214034841c92cb 0x25a632e867692cf 0x73c17b496b8baa))) (q (q (w 0x25be085816692db 0x11dc291c5230aa5 0x16124b8c1910312 0x73c3ce897387a6) (w 0x189417c4975838e 0xfac28488ae92ef 0x1e8c03281c1077a 0x25e63b086a8915f)) (q (w 0x17c24bdc00d0dea 0x25f62c085850502 0x17c413d8281047d 0x26061b5826292ff) (w 0x26024c1c1cf043d 0x1ce21acc30306b2 0x25e6215800d12f2 0x15da4c0c7610e71)))))) (q (q (q (q (q (w 0xba418249858c36 0x5bc2a18526930f 0x262e2f385809313 0xd6e1ad836f04c5) (w 0x11824a9c54b12a5 0x98c01085ed007e 0x5bc0b680d9087e 0x254c1ad817f02f6)) (q (w 0x263e0e78578931b 0x15d2359c6b50d65 0x98a35ac4bd0c42 0xc14181838304fa) (w 0x824c8c2e90632 0x127426e4993820a 0x1e5c1f78799132b 0x2432457c3dd115e))) (q (q (w 0x41449f490d820a 0xdc432d8696932f 0x266e17782629333 0x5a24cec117127d) (w 0x19d2067c4bf019e 0x199c31e41698cba 0x10fc2f68262933f 0x1a3c34586670cd2)) (q (w 0x24824a9c95306b6 0x73c2bd49a1893a 0x26961a183969347 0x19da4d3c5091095) (w 0xb1c4d249a98bbe 0xeb41b188be9357 0x26be0d289ad875e 0x212a4d8c2b11305)))) (q (q (q (w 0x12442ae49b387de 0x26de31f8652936b 0x175433a49b98b3a 0x1aac354800c9377) (w 0x26fe31284be937b 0x21724e0c533097d 0x19d42ea85d70b02 0x197429989c1093a)) (q (w 0x26fe4df82fa9387 0x20024e2c16d0319 0x1cc0ac49c7932a 0x272e1a186789393) (w 0x19d24e6c12102a9 0xf44c949cf8896 0x8444cd83149327 0xba418049d18382))) (q (q (w 0xbbc198863c93a7 0x8440e0826313a2 0x275e0b6817a93ab 0x274a4bdc97b049d) (w 0x3d44df49d983d6 0x71c1e1858493b7 0x277607a89db0986 0x3d44efc61f05f1)) (q (w 0x1f7c4e5c9cb0686 0x1bd412749e18fc2 0x12fc30e867493c7 0x279e30f867493cb) (w 0x10aa4f4c61b0ae9 0xd4413149eb8e72 0xda41ab826286a3 0x19e24f6c82106af))))) (q (q (q (q (w 0x27c625e89ef8c3a 0x27ce48f8635060d 0xbea4fac2c71305 0x68c06449f792aa) (w 0x27ee01e830293f3 0xbea4fec27d0605 0x2740bf49ff81ea 0x280e17083069403)) (q (w 0x1302502c5e90b05 0x1a8c0064a078786 0xdfc1d246a38d4a 0x274c4c983028d4b) (w 0x264e10882e906ae 0x28261f789a110cd 0x14cc505c0f51169 0x283e09084e2941b))) (q (q (w 0x1974508c5d70ce9 0x6dc0dd89fe9427 0x195c1fe89c2942b 0x3d42cf859d0c7e) (w 0x264a4e1c8af07de 0x264e03281c1077a 0x26844e1880110c6 0x12f24e1c3ef1412)) (q (w 0x1c541bb4a098786 0x10ac39b8765142f 0xfbc4d088169433 0x217250dc9c30d36) (w 0x3d44ee89bf039e 0x167c2ce820b0fd2 0x10fa4eec0f5116a 0x26340bd849702de)))) (q (q (q (w 0x8404e835b0346 0x15724c6c8630196 0x1ce42158a1d890e 0x263445386a90d56) (w 0x21841de80730ef2 0x1aa60cd882b0f82 0x56a355c2ef066d 0x8443f483eb0d52)) (q (w 0x14c429589a10416 0x70407a89dd0a52 0x271a354c19b00ca 0x2674010473987ba) (w 0x1940e083bd132e 0x270c50d86a90e72 0x156a354c8af07de 0x1aa44dc47398a52))) (q (q (w 0x229e1f789a68d53 0xfac284885512a5 0x18fc0e08651077a 0x254e10886a90b3a) (w 0x15724c6c5090ca1 0x8c4de49a1890a 0xbc412780210dea 0xdd44ea831504ca)) (q (w 0x484092837106e6 0x138c44e849b094a 0xf741de88a709ba 0x1ef42cf80650382) (w 0x195c42a8853104e 0x1a6c40a859d0c7e 0x142445786a912a6 0x229e24d84dc8deb))))))) (q (q (q (q (q (q (w 0x167431f86f50cad 0x70417483588deb 0x254e284865686b3 0x26e62ce89a78c7e) (w 0x228a4e1c3d90b09 0x21544c949c781d2 0x195a4c9c6a91372 0x175c427858107fa)) (q (w 0x1bd442c863f0baa 0x2756354859d0b3e 0x7c401e81a502fd 0x16144be845f0502) (w 0x18fc32b83fd0b02 0x82c2cf859d0382 0x27760d887768b3f 0x1cc24882c90175))) (q (q (w 0x6944b840bb8332 0x1cc0ac812106fe 0x13643bb80b30332 0x6c44d883a49437) (w 0x1941f58a1b06fe 0xd0c40a859f109e 0x19d429486770672 0x82c3f3885513aa)) (q (w 0x1bd442c89930ffe 0x197435481f9115e 0x167e35486f510b2 0x167a37ac0f102b5) (w 0x167e35489b30422 0x312354c16b02f1 0x187c33c48af813e 0x167a4d8c2f91327)))) (q (q (q (w 0xbc431e459f9372 0x5ac07349b3895a 0xbc44eac1071373 0x82c3f04a1b895a) (w 0x19ee32e867a943f 0x143c32b4a218baa 0x289604280c09447 0x62a513c50d0cad)) (q (w 0x18fc5114a2981b2 0x16762cf859d1457 0x13d22cfc1a10321 0xccc31e4a2d8952) (w 0xd1c33b4333866a 0x27451243358bbe 0x2ce15280b2944b 0xa96287809702cd))) (q (q (w 0xe5a517c12109c1 0xd741a84a31858a 0xd7607184b286a3 0x28ce1a9836304c5) (w 0x135a51ac5fd0d25 0x17543094a378786 0x4f40b881929473 0x4cc18a41718706)) (q (w 0x28ee31185768327 0xd7431e4a3d85f6 0x174c21e85d11082 0x28fe310859286bb) (w 0x9d41804a4189c2 0x290e13d86890c6a 0x1a4a522c0ad018d 0x159c2d34a478bea))))) (q (q (q (q (w 0x274a524c63f0b5a 0x292e17489fb93f6 0x504526c4b109ed 0x186c33a4a4f8c92) (w 0x1652529c57514a3 0x16e432b4a558ac6 0xbac0f9830094af 0x19418b4a5984aa)) (q (w 0x71c1844a5b80c6 0x297e23c860694bb 0x29862ff86011211 0x195a531c5670b49) (w 0xa8c10b4a658b66 0x13dc18b831514b6 0x17d452a4a678276 0x29ae2fa859494d3))) (q (q (w 0x4440b380330609 0x29be2fa859294db 0x164a538c5f50c25 0x4ec4af4a738c36) (w 0x25ba533ca6714eb 0x175c33b4a77811a 0x29ee1ee85aa94f3 0xc40b04a7d8be6)) (q (w 0x14a426b4a7f82ca 0x18fc2d686569503 0xebc16c88be9507 0x2b41574a858752) (w 0x2a1e1088312855f 0xc22544c16d066d 0x5e2545c0310066 0x1a244464a8d82da)))) (q (q (q (w 0x2a462fa8850951f 0x169a49ac29d1269 0xbac49a4a9380b6 0x2a561d783030612) (w 0xc0252eca5d0af5 0x19142d54a978c72 0x1ace359800c9533 0x64254dc215062d)) (q (w 0x2a40634a9d815a 0x2a860f78304953f 0xc5a551c2a70625 0x2a9617483190546) (w 0xc62553c647150d 0xfcc20d4aa98c8e 0x27f64fe83049557 0xc421c7c2c7071d))) (q (q (w 0x1a64556c1f906e2 0x2ac614d8310955f 0x165a559c03902fd 0x196c3464ab58ac6) (w 0xb7255cc5d5156f 0x2a944c84abb84ea 0x2af616487669323 0x1dda55fc0af0905)) (q (w 0x17405f4ac18592 0x1841894ac380b2 0xd941aa8262958b 0xdf455883ac958f) (w 0x2b2601a84d29563 0x1dc2565c37f0621 0x4cc0b04acd8592 0x10ac4c08722959f)))))) (q (q (q (q (q (w 0x18c42c349818796 0x17343444ad18d0e 0xea41818a950c6a 0x9fc0f94a9586c2) (w 0xec22d4ad38072 0x2ce02e80b288b7 0x19aa569c1bf15a5 0x173c302466b8ba6)) (q (w 0xfe61de83f88c0b 0x12ca2b4c3c10ad1 0xeec1ed44b3877e 0x85e0e0821687b7) (w 0x17ba303c5cf0c0d 0x17342f845ef8b9a 0x7ce0df81f28be3 0x7d20f8c1bf03e1))) (q (q (w 0x6fc0fb41f5837e 0x2b56321831883ef 0x24d256bc6430ca5 0x173c52f4935837e) (w 0x228e08688a294bf 0x7fa2f2c5c50bc9 0x6e410141ff8372 0x8060dc82008407)) (q (w 0x129a173c1bb05cd 0xecc1e544a7876e 0xf961da83e48797 0xf9a1f1c3b507c5) (w 0xecc1e443e7876a 0x15962e485648793 0x76a0ecc1b703b1 0x50c48c41db836e)))) (q (q (q (w 0x255e04189569233 0x64a4f6c7b313d9 0x6b451241938c86 0x24562818914944b) (w 0x2742521c36b1485 0x17344bf49d18c8e 0x97e12f8a5892ff 0x298252cc1ab1509)) (q (w 0x1abc0064a618b8e 0x1a9e353800c8d5f 0x93a006c6ad0019 0x1bcc12746ad8de2) (w 0x93e37b824e8de3 0xb9a379c70305cd 0x1c1c17346f78e0a 0x1c0e39a842a85cf))) (q (q (w 0x10aa382c7370855 0x1cf421547078e76 0x10ae39f842a8e6b 0x1592253c745094d) (w 0x1d542b247378eae 0x15963a985648e77 0x1afa389c7630e25 0x1d8c36546bf8ec6)) (q (w 0x1b963b186e48d97 0x1ab2395c7630e55 0x1d8c38146ad8ec6 0x129e3b184a68e07) (w 0x1a9a2b2c7630ac9 0x1d9437846a78eca 0x1c163b287048de3 0x1b7a362c7610d89))))) (q (q (q (q (w 0x1d8437446df8ec2 0x1c8e3b087228dd3 0x1bca397c7610e5d 0x1d7c39246f38ec2) (w 0x363af800c8e4b 0x1c1a127c75f049d 0x1d4435c47078ebe 0x1c9e3a887268d73)) (q (w 0x1d0a398c7510e61 0x1d443a6473d8ea2 0x1abe3a886ae8e7f 0x1c7239ac7510e69) (w 0x1c7c371471d8e3e 0x1bbe38f86ee8dc7 0x1b2235dc71f0d75 0x1c7c38846c98e3e))) (q (q (w 0x1af638f86bc8e23 0x82380c71f0e01 0x10d4010471f9082 0xefe1df8020886b) (w 0x821ddc3bb0041 0x20fc01047438f6e 0xec61d880208e8b 0x821dec3bd0041)) (q (w 0x10bc01043c18782 0x10ee21d8020885f 0x823a6c7e50041 0x20a40104751906a) (w 0x1d5640980208ea7 0x823abc8490041 0x20e4010475f905a 0x1d8e3ca80208ec3)))) (q (q (q (w 0x823b2c8310041 0x1dd401047958ffa 0x7e00f843e8043 0x10fa3bac7bb087d) (w 0x6c21f4015802a 0x10fe3eb87748037 0x15a238fc7d70e3d 0x6d43a14569838a)) (q (w 0x1d163ea87448e87 0xf021d8c7b90761 0x6f439b43c1838a 0x1cee0de873a8e6f) (w 0x1d322b2c1bd0ac9 0x1f2c3a8474d8f56 0x1d4e3df87528ea3 0x1d5a3aac7b30ea9))) (q (q (w 0x1f0c3af47578fba 0x1d863e787608ebf 0x1d923b1c78b0ec5 0x1ebc3ca47658f8e) (w 0x863b580208eeb 0x299a3b5c9d10621 0x73c51e47958c92 0x1eee2ea85868f6f)) (q (w 0x14a431b87d78cfa 0xbda3f2c4d709a6 0xefa3fec1cf123a 0xb8c4bd481387aa) (w 0xbf417c81cd05ca 0x27f401981f29053 0x7c422482d860a 0x20c644480150036)))))))) (q (q (q (q (q (q (q (w 0x20d609b812d0775 0x169a41cca3b05ed 0x2106105883f8c8e 0x21262fa8aaf14a9) (w 0x24762f782850d15 0x134426b84590c66 0x9d40fb48b39166 0x8342db89570476)) (q (w 0x9ac225890893a3 0x28f62bb85790b8a 0xe52533c5f5100d 0x78c1824aaf8596) (w 0x247648e868695b3 0x2b6e09b812d0e99 0x89256ec20b0b49 0xeb256fc2c900e6))) (q (q (w 0xf0c26a4ae186fa 0x29e430f896c95c7 0x524561831695cb 0xf41804ae78c92) (w 0x98c12fc25f05d6 0xebc1d48a43053a 0x1c841e44a95952a 0x15dc2ba870303a2)) (q (w 0x2bae163839695d3 0x2bb61848ad302fd 0x25e2528ca510aed 0x157a577c4a1093e) (w 0xa042f74af1891a 0x2bd60cd8aea95e7 0xce457a835f102d 0xc0422e8af295eb)))) (q (q (q (w 0x18a431786890d16 0x2bde57784be95e7 0x248a57cc95505f1 0x248e347868b04f6) (w 0x2bee0fd81fd12f5 0x2bcc1b881470631 0xb1c1ca83970672 0xd8454a4af38336)) (q (w 0x157c24889dc952b 0xa040f94afd832a 0x18d41808303007a 0x2bf4294868f0d16) (w 0x2bcc40a8361152a 0x2a5642a87bf0432 0x2bce0e381f9043d 0x2bf617489d30626))) (q (q (w 0xc0a57fc3870d41 0x98a12fc2eb04be 0x24c2580c2d905a6 0x27c1314b0381d2) (w 0x97c06480c70552 0x2c041d289a10432 0x56c03480730eee 0x97c42a87bf1606)) (q (w 0x2fa4d0c21906c2 0x22dc3a980a900fa 0xe9445f809f03d2 0x26840cc87771602) (w 0xd8412f88550f7e 0x86454a8aff102a 0x268603989dc916f 0x3a418481c7044a))))) (q (q (q (q (w 0x27744d0815a93bb 0x6c456049a1832a 0x20541b088b71342 0x16aa45bca9515fe) (w 0x123421549a187de 0x4143a949dd890e 0x2c0e3318692952b 0x18d43464b0593ba)) (q (w 0x27c05083070bde 0x1842583c17f15a6 0x18cc27b4b098bb2 0x157c48086189617) (w 0x2c361758a889203 0x1a5c294865b0d15 0x1c241a74b0f8aae 0x22dc4254b118d5a))) (q (q (w 0x121c2468af6916f 0x33c28c4af78aaa 0x1b5c4ee849f0cc6 0x2bda067c24f0df6) (w 0x1b5e038806d02a6 0x2bde2e285c70c25 0x2c4e0dc81b7043d 0x12f40748529160d)) (q (w 0xedc1d987730982 0x153c25789888ee7 0x4fc07349898cce 0x4140b582ed0962) (w 0x2c5e03e8844962b 0x1f644448b010f09 0x4a400686d09633 0x3cc076804f1637)))) (q (q (q (w 0x2c4c0ad81590446 0x2bf63248afc963b 0x2c7e39a875b0bc9 0xf2a590c9dd0ab9) (w 0x1c8c06780f30396 0x199425f84bd0bfa 0x227434c89eb044a 0x121c24686d70d2e)) (q (w 0x2bf2067c94d0aaa 0xdfc18a4afd86fe 0xba4592c1471647 0x72c1394b278c92) (w 0x17f430486fb0696 0xf2c34b86990cca 0x1c8c04d8aef0982 0x1244243848d13d6))) (q (q (w 0x3b435e8711129a 0x15b4313409b8d66 0xc440ca89cc84e7 0x87c13a81f9074a) (w 0x71c01e81f301d2 0xdc417489d30606 0x654352434b8432 0xc5c31489008adb)) (q (w 0x55459081210136 0x1c403681f90ada 0x3a4112821f04ea 0xc0c0e3803d03e6) (w 0xd2c4a682e913a6 0x2c4c57b8afd1056 0x22dc336821905e6 0x14ac25e409b870e)))))) (q (q (q (q (q (w 0x15b6295855a8697 0x15c435ec203043d 0x28d431385f515fb 0x1a2c2ea865b0c26) (w 0x34c29483cb0d1e 0x3b40aa84bf0982 0x1c40368aef137a 0x27ac3778b1d0e46)) (q (w 0x15b424684871642 0x2cae294894a9653 0xc1a596c55f0c32 0x15e417480e9038e) (w 0xecc1dc88330982 0x2bbc2604b2f876e 0x185c2ec85730bf6 0x1b40a986d70c32))) (q (q (w 0x1b5e10f8223004e 0xc6c1b880cf161d 0xba40a386d703f2 0x1dcc40b881b0c92) (w 0x8640ca819b0332 0x2cbc5948b2c819f 0x2c4c57b86a1019e 0x89204dc09b116e)) (q (w 0x19a434540cf80d2 0x1dce2988af08daf 0x1354583828708b5 0x152408d868d02fe) (w 0x12a40ca82190c6a 0x5fc569830688b7 0x86422d85490236 0x46c583445b832a)))) (q (q (q (w 0x66422d87790a92 0x1b1a22dc219032a 0x13f426846c7801a 0x7ca578c11b116f) (w 0x1d1c29e4b0f84ea 0x68c3b84b298e06 0x2cbe0d18778965b 0x121426584cd0839)) (q (w 0x191c480868d0b82 0x1a409083170c52 0x894140815503f2 0xf40f980e9043e) (w 0x8644e98303038e 0x26e04d82e908b6 0x238222dc3ed0829 0x47426844cd8a8a))) (q (q (w 0x15442a788309663 0x2cd62b18a6e9667 0x5400d801f0ea9 0x26e1b6809a966f) (w 0x184455ccab90d25 0x199429889089673 0x1a6434b85570bf6 0x61c0624b3b929a)) (q (w 0x27404480c8967b 0x2a7e03e8a9e967f 0x1a345a0c529097d 0x2d162ea86109687) (w 0x1c745a3c66506ed 0x5424a80c89693 0x2c1a5a5c09d0112 0x2c1e08b8b4b0a96))))) (q (q (q (q (w 0x51c5a6c6490631 0x2d4604f80be969f 0x98c03e8b538152 0x2c1c1c283830eaa) (w 0xdfc3b887b31042 0x8644c48b15169e 0x2c1e16382c90562 0x2c9c16382c91659)) (q (w 0x15dc3e44b07960e 0x26a5a7c1b7037a 0xac43524b07960e 0x1de40d882c7102e) (w 0xb1c1648b07102e 0x13d204dc36d0136 0x1842583c4a909fa 0x5144744b558bea))) (q (q (w 0x2d5e299816891d3 0x211c5acc5d70ae9 0x2d6e1d983b91066 0x2d5a5aec65d14f1) (w 0x206c40a8b5f8bae 0xb1c5938b61904a 0x2d96384834896c7 0x27725b3c3230d5a)) (q (w 0x157c32f83230df6 0x29425b4c67d0cea 0xa225b5c5d70a66 0x26c5b1428988ba) (w 0xc8c3818b6496c7 0x19d4243848d0cbe 0x175c0e586190cfa 0xc8e2998af716d6)))) (q (q (q (w 0x2ba25b6caf71641 0x225a574c61b0cbe 0x158c1014b6f863e 0x176c0e5821f0aee) (w 0x2c741a7806d0482 0x14ac5b686ef0e22 0xe5418f82f30ab6 0x21f4412819b072e)) (q (w 0xc8c40d434f96b6 0xa645b44b1d8336 0xc8c0e58613072a 0x14cc57b8b6b0bae) (w 0x14cc58e855a96e3 0xd3e5ad82f3069e 0x1bec5b4852d16d9 0x184c19e83450532))) (q (q (w 0x175c0cd8397072a 0xd3c42c884f102a 0x2d8c5898af7164e 0x20921a7c09b16b6) (w 0x2d9a58ec2c7164e 0x2d8e33e86750b96 0x14a4578c4a915e1 0x175c5a78b6316cf)) (q (w 0xbcc16382b7057e 0xc7c34a4b69963a 0x2d8c307855696e7 0x1f2415f82b705e6) (w 0x2c745b48b67058e 0x24e258ec34f0136 0xf543ab8939828a 0x12a408d8b1509a6))))))) (q (q (q (q (q (q (w 0xf225b3c64909fa 0x2da6112857b00e2 0xd225b7cb6f0df5 0x2dbc1238299072a) (w 0x1c443908b690396 0x14b42aa8b6d0e06 0x12345748a790cea 0x175c30c8613090e)) (q (w 0x13ca574caf71626 0xfc400d8b698aa2 0x151c1ea8751028a 0x13f426884d30a82) (w 0x46c58a88790952 0x2dbe330867896db 0x2c745b38ae916d9 0x26c5ad834f096a))) (q (q (w 0x2ac063434f85e6 0x98c3af8407081a 0xbac17684d109aa 0x27404f83070c76) (w 0xd7c0d8817f15a6 0x14a4299884b0236 0xafc3bc881716c6 0xac416482c7056e)) (q (w 0x1f0c431821905e6 0x2ae42e85d70f82 0x2ba45b8819b0645 0x1f0442e88670156) (w 0x26c1798b5b069e 0x2cfc54f88448137 0x17e40fd85948157 0x4fc0a288448647)))) (q (q (q (w 0xa3c1488694869f 0xedc1d984bc880f 0xa3c14886988bf3 0x2ba6174830695a7) (w 0x2c7632283ef09e1 0xb41e486b30e51 0xe141574b678766 0x280a5b6c211055f)) (q (w 0x6dc1104a03838e 0x9a433e4b718372 0x17841e286b496eb 0x2de619e8b6e96ef) (w 0x17862f0844314a5 0x165a363c6c701f9 0x3cc0ad4b7b80a2 0x158c2bb4b7d80e2))) (q (q (w 0x130c1e28aee96ff 0x7ca5c0c5f9097e 0x13c5bd4b83807a 0x2e1622183c896f7) (w 0x274a5c3c5630ae9 0x11342bd4b8986c2 0xddc34a4b8b8892 0x2e3e0a3831a971b)) (q (w 0x12a445b4b918c92 0x2ba61b68ae8916f 0x2e4e2e585c70d25 0x2e561b986650d2d) (w 0xc225cbc4bb16cd 0x11342ba4b9986be 0x2e761f785a29737 0x1a1a5cfc56316f5))))) (q (q (q (q (w 0x119c3494ba18baa 0x9a433b4ba38aba 0xdcc1c94ba58bc6 0x15be2b78626974f) (w 0xeea4f4c9e90ced 0x158c3134ba98082 0x178c4c28ba49757 0x2eb60158220974b)) (q (w 0x2ebe07680d5097d 0x5400f801b0ea1 0x2dd61358b749763 0x2ece0e880710449) (w 0x2ed625484fd11b1 0x2e6607481c71731 0x1a5a5dbc11b09a9 0x6fc5d44bb986e2))) (q (q (w 0x2cde4108b369753 0x2eee22184470d69 0x1a525dec3951021 0x7c1de4bbf8cca) (w 0x110c223889a9783 0x25ee1a2897a9137 0x1be25d3c33d174d 0x219a5e1c2b30576)) (q (w 0x6c3af4bc58a92 0x2f1e431801f002a 0x2f261af811b1261 0x31a5e5c5331096) (w 0xdfc1d34bcd8362 0xe9c5218b82874f 0xe9e1b0893f1712 0x24e2055c1a30155)))) (q (q (q (w 0x150c4184b838c92 0x19a43464bcf8a96 0x2f4e0d583aa97a3 0x2c7627e84a91639) (w 0xf925eac5f30d25 0x2740624bd78e66 0x19ac197825e97b3 0x2f6e294891e84bf)) (q (w 0x2f764e98a4b03e5 0x168a5efc11b09a5 0x127c1a54be18c62 0x12a427f84d08697) (w 0x153c2a88b3697c7 0x2f9e0fc822297cb 0x156a0c1c1830181 0x123c2af4be98a66))) (q (q (w 0x70c0df8300891f 0x13ec31b85a697d7 0x14cc2eb86b497db 0x2fbe1af8bea8d6b) (w 0x2f061f483f11781 0xef25f8c4430ae9 0x12a445d4bf38212 0x2fd632f86749177)) (q (w 0x2fde1f4855109e1 0xef40e1899f087d 0x17442b4499f8782 0x106c01a84128ad3) (w 0x2fee1ed841297f3 0x274a5fec10909a5 0x152c3464bff86da 0x95c13e82810036)))))) (q (q (q (q (q (w 0x12bc2a88bff03e6 0x3c5c184f30c66 0x2a9418b821700ca 0x864174869f028e) (w 0x140c32086570b66 0xa043464bff8136 0xf4424b84149803 0x197445543d18112)) (q (w 0x19045ff86549807 0x184a5ffc09b0a06 0x86e2bb8a550436 0x2a1a5ffcb2717fd) (w 0xd5c1814a87870a 0x175c5384c058236 0x23f456a4c07858e 0x1d7c57a8a4a91fb))) (q (q (w 0xb1c47e8143027a 0x2ffc04d88170336 0x158c2fa821a91fb 0x2f2c509885c8437) (w 0xe9a57acbff11fa 0x2bd443383a78d36 0x2ffc04d88fd0432 0x23f623a86068137)) (q (w 0xf9257ac11b060d 0x1c9c3ad4bcb80a6 0xfc41df4bff8796 0x119c23285929813) (w 0x2743aa4c0b8aba 0x303606380c90152 0xc4a160c2c1072d 0x3cc2614c0f840a)))) (q (q (q (w 0xd0c33b4c11878e 0x305607184b29827 0x305e32085070ca9 0x49a60cc3d303e5) (w 0xc4260dc00d0da2 0x17d446d4c1d8242 0x30862eb8612983f 0x59407f80810e99)) (q (w 0x308e53b8adb02c2 0x59a612c3ef149d 0x2a6a613c08d0222 0x4ec0b04a9b8c8e) (w 0x2a4e02c8a929853 0x19415385a1042d 0x195634d86548b43 0x13da615c08515b5))) (q (q (w 0x1db2616c13b129e 0x1862611cc23035a 0x2041df4c2f8922 0x30ce248855e9863) (w 0x59261ac2ed0e99 0x30de03c81a70262 0x30e60b0805702cd 0x105a60cc3d51831)) (q (w 0x1c841e54c3b890a 0x27f40f94c3d8d46 0x17a43464c3f860a 0x17f433289089883) (w 0x137434c869708d2 0x168c2ce85a49887 0x42c042815c8b3b 0x16b42b38580988b))))) (q (q (q (q (w 0x2b414d80be988f 0x2a8e1558aa29893 0x1d32625c4a909ed 0x306426b4c4d820a) (w 0x4243a64c198a12 0x8545244109823a 0x190c5628ad4989f 0x18410b4ac585d2)) (q (w 0xd4c58089ae98a3 0x35c030874c98a7 0x167262ac3150626 0x315e31f85ad0ace) (w 0x194a62cc0f5097d 0x1a4a62dc63f0b5a 0x11ac2374c5d8bf6 0x11be34d865288d7))) (q (q (w 0x317e0d88b01075d 0x195a630c4a9099d 0x31962dc8c638a06 0x299252ccc5314b1) (w 0x2c041d24a658a06 0xda44ec4c538356 0x319e08b8aa086d3 0x156a626c1171899)) (q (w 0x2dd41cb4c698a5a 0x53c2704b75868a 0xecc1db83b511c6 0xedc07a84c098d7) (w 0x159c31e4c6d8766 0x31c61a18ae498df 0x31ce267803f09a1 0x135a63ac5330bf1)))) (q (q (q (w 0x15d263bc11907aa 0x137263cc3b90766 0x2e7263dc3b7076a 0x31fe2b38c7d8c8a) (w 0x32061db83b509c1 0x320e00f80150761 0x263a642c64509ed 0x134a643c3b90766)) (q (w 0xa040f84c8987a6 0x1f961e987e49917 0x582646c3670d1d 0x6bc0b34c8f8352) (w 0x324e04b81629923 0x236264ac4e11055 0x79418448d98c8a 0x32662bf84d4992f))) (q (q (w 0xc1a64dcab5106d 0xfbc20c4c9d86be 0x2fee5fc8bfa993f 0x13da650c6df03b1) (w 0x13d2651c4f508ee 0x258a652c64109fe 0x2440ae4ca7834e 0x18fc3284091834e)) (q (w 0x134422b84d29953 0x32b616283949957 0x13d2654c5ad1951 0x592031c4f100c6) (w 0x13fc0314caf8102 0x181a031c6410952 0x51427d4cb188fa 0xee41da8a6e9967))))))))) (q (q (q (q (q (q (q (q (w 0x32de1e98580996b 0x1332236c50f08d9 0x26d265cc4a909fa 0xfd427d4cbb8332) (w 0x32fe087892c997b 0x1a2a660c4a90a02 0x15444744cc38c66 0x331e1e984d6998b)) (q (w 0x12b42684cc9822a 0x20f400d8c829997 0x333614385f09907 0x1612667c4ad1911) (w 0x23420a4cd18ace 0x19141f785a899a7 0x26a61a289a88b53 0x281266ac1030761))) (q (q (w 0xb1c30b4cd784ea 0x336e25888d899b3 0x20b266ac11319a9 0x1b143854cdd812e) (w 0x56c4b3855e8d8b 0x259e1e984128e17 0xec266fc4730829 0x8ea670c07f0116)) (q (w 0x142c664420d841a 0x31861e98c609993 0xc540c0c18102c9 0x12c409d864909ea) (w 0x10641f883b105e2 0x12c446c879499c7 0x25c04083b105e2 0x2aba671c13b19c6)))) (q (q (q (w 0x153c27a4aaf833a 0x42c0b14ce5895e 0x338e09d8ce3011a 0x18dc2c28c8b0b01) (w 0x339e63d882a9917 0x40c6674ce399c6 0x33ae09b8cae99d3 0x338c2d78cb5106d)) (q (w 0x48409d8c9499c7 0x33b60ce8396992b 0x338c63d85051055 0x6bc1b88bbc99c7) (w 0x2ef60ae8311032a 0x326a677c6490635 0x151c6414c9b8416 0x13dc23b84d70a36))) (q (q (w 0x192409d84a909ea 0x320e63d882b0a02 0x19402d81810621 0x13d427b8c8319aa) (w 0x4ec32485010952 0x1fea032cc7b1056 0x321c0748847127e 0xecc1db84c118ea)) (q (w 0x326c3f14181904e 0x320e0fc83b50302 0x71c11a82b11779 0x3384260857901d2) (w 0x320c3f1831705e2 0xee41d983b70302 0x4ec3248065104e 0x338c4198c7b1056))))) (q (q (q (q (w 0x82c18b4065905e 0x2ef608a83048303 0x192513c643144d 0x19b45ad4c8387a6) (w 0xac41c84c839906 0x19245164c9b86e2 0x1374660882a945b 0x320c42383b7076a)) (q (w 0x33063218a569907 0x14a43464cd58a1e 0x584206815c99c3 0x32540d0806519c7) (w 0xedc1da84c101d2 0x19664188270766 0x58a641c09702c9 0x1ba41014c9599ba))) (q (q (w 0x33c613f81f099bb 0x261a679c4fd19cd 0x31d44174cf583ca 0x15e40e38ae9108e) (w 0x3a463687fb0772 0x1e4c1db83b30982 0x33de679882700ca 0x31d41088359108d)) (q (w 0x16bc1f7882f0b4e 0x20dc67b88330ace 0x1fec26080e9196a 0x1924679882718da) (w 0xecc1db883d19ce 0x271a1acc0650f26 0x23c11d49c785d2 0xd0c1c94c758b6e)))) (q (q (q (w 0x33ce044841499cf 0x104c5fc845907b5 0x5400f875299ef 0x1d4a67cc8550036) (w 0x181a67dc0ff0216 0xbac1804cfd8542 0xf7c4ca4cff83ca 0x23ce16788f29a03)) (q (w 0x1382681c6470625 0x19145da4d05893a 0x341e02081f0976b 0x164c2cb829503fd) (w 0x342e2b388409a13 0x157255fc495157d 0xd6c5e84d0d82a2 0x7c3b14bd184c6))) (q (q (w 0x343e3d180150036 0x98a514c0d71451 0x4cc1884d11865a 0x249268ac0b31a27) (w 0xd1c33c49258262 0x25c28581669a2f 0x346e049815c9a33 0xbf4172802f1835)) (q (w 0x342a60dc4bb05f2 0x9bc33e4d0b8b62 0xf9a68ec34705ee 0xb1c1ca4d1f88ca) (w 0xc0c06b87429a43 0x34960a187429a47 0xd5a693c1170e85 0x1ec2694c7d3036a)))))) (q (q (q (q (q (w 0x6e45354d2b86fe 0xb1c5894d2d837a 0x34b669687cc9a5f 0x2d3a511c6431445) (w 0x13da698c7c90bae 0x29ac3e64d338276 0x6f40dc85af14d7 0x2b6269bcd311a6b)) (q (w 0x13f445d4d39823a 0x348e4fd8d229177 0x6f40dc85b714d5 0x34f60a383169a77) (w 0x2ada69fcd2f0f51 0x182c2ab86930a52 0x34bc3d883610c1e 0x1f2458985770baa))) (q (q (w 0x6dc69d87a91a6a 0x1f1469b87db037a 0x34be034815a956f 0xc5c10481051a4d) (w 0xc411d4d3585d2 0xc3469dcd2503c6 0x349a186c0d7156e 0x35c186831300c2)) (q (w 0x34ea186c2e91a6a 0xc3455b80d7061e 0xba46948300861f 0xc4414e82369a4f) (w 0xc3c55b8d27040a 0x34d61c283109a4f 0x3643a14d3b840a 0xe0c18883370412)))) (q (q (q (w 0xbfc0ee8d3b04c6 0x18a41878d27007a 0xba43e981b5061a 0xc4409e8d2485ff) (w 0x78c6948205070a 0xbfc1748303060a 0xc361088a6285ff 0xba4187c647150d)) (q (w 0x17542bb47439a5a 0x1ec417f8d3e94c7 0x26ee29489ba950f 0x6b43b482c51a55) (w 0x2c4c18c810d02ba 0x6dc0dc822100d2 0x29aa692c2ff0f52 0x6e40de8d250c8e))) (q (q (w 0x237426f4a6b8266 0x1ec616387b09a4b 0xdc4693c1b10749 0x1da458982b10d2e) (w 0x884535878900e6 0xbfc3d481b70372 0x6d43a187d306a2 0x34a639c868c8ed3)) (q (w 0x197426f87db02a2 0x1f143b4865b0c3a 0x1f4c0da8a8706a2 0x88453587890e86) (w 0xbfc3d481b70372 0x15fc61d855c950f 0x137c4e983dd02a2 0x1da430e8b4f09ba))))) (q (q (q (q (w 0x1f4c0da83510f8a 0x1e240348743156e 0x6dc0dc822114d6 0x2a1c2ea82ff0f52) (w 0xbfc3d48b130f62 0xc640a48d228ed3 0x274c0f5826306f2 0x1f4c0da87b106a2)) (q (w 0x1d0c17f87a905d2 0x26c3e241b58c92 0x1e243b487c1036a 0xbfc3d48b1314d6) (w 0xbfe039815a836b 0x2dc23a1c63b0609 0x13f4644476980d2 0x1aec03a47b18952))) (q (q (w 0x175419c868c8fa7 0x157c30c83970a52 0x29ae1658491033a 0x297a543c5671739) (w 0x12743134ab78542 0x22d2589c1bd0376 0x19745894b718a66 0x165430485569627)) (q (w 0xf4c2c085670f9a 0x1f142ea85d70f92 0x6f40dc85290cea 0x1f361e984d48373) (w 0x126c69b81b91a62 0xbec07481bd0c4e 0x1eb40db81bb0f7a 0x28ba0dcc65d036a)))) (q (q (q (w 0x11542c04a2f87ba 0x30ee38e842a973b 0x1eb20dccb130371 0x2822589c1b5142a) (w 0xce44a54a098a52 0x117c14385ee9297 0x34ae099815c9a47 0x25c0ae4d2d812e)) (q (w 0x1ea43b48d2a9a63 0x1da658987891a5a 0x1eb40db81bb05f5 0x1da407487a9836a) (w 0x1da658987890342 0xd341e587250e19 0x190c2df86528e4b 0x11b6321846c9a5b))) (q (q (w 0x135269bc5490d15 0x3a451b4d3f8c66 0x29161688a44946f 0x3506319850b197d) (w 0x141a686c501f5 0x6e412582430016 0x198c31346c58ed2 0x6f40dd84a31a87)) (q (w 0xe2c0938958837b 0x2c004855d1a8b 0x3526222853c9a8f 0x351c6a48d450ab5) (w 0x1b24365874f037a 0xbdc36280fb0d86 0x140dd87c50f52 0x6e40db800b0012))))))) (q (q (q (q (q (q (w 0x160da87ad0ed2 0x1f14004c19b0ab5 0xddc44e400b800a 0x53438484df0e26) (w 0x1ea417b855b069a 0x6dc0dd800b0f8a 0x6e412582450486 0x2e00281b50f5a)) (q (w 0x15740a6837712b1 0x1c3c389873f1a92 0x914121834d0e12 0x3ee3b481b90496) (w 0x2e8c232861d09b9 0x11143a387030487 0x3ec0cd855d1a92 0x6ec3d481bd05ee))) (q (q (w 0x6e43e887b5036e 0x140da87ad0ed2 0x191c18640058016 0x1600287c48017) (w 0x349207dc2ef1511 0x48431c84e314fa 0x6e632383110626 0xe5a0dec27b0bdd)) (q (w 0x14cc33c42458336 0xc3629989b08497 0x582362c12f19b5 0x4cc0d087a901d2) (w 0x1b2e00287c10a0a 0x23623b4ca150f79 0x152445b47a98a0a 0x13f43b487888f6b)))) (q (q (q (w 0x1eb400287c10a0a 0x175c3ed4769836a 0x322449687c9169e 0x1e2458987bd0952) (w 0x6ec17d80e90d96 0x1da400287c1036e 0x1e4a002c1b50f5a 0xee439d406580ca)) (q (w 0x6de1dc8736836b 0x33320ddc3b90ac9 0x12a4652456588be 0x1cde63680648d97) (w 0x33a239dc4fd18c1 0x141436247698a16 0x167631f859c8d8b 0x1923c4c63f14c9))) (q (q (w 0x18fc637479398d6 0x1ef62d98a2a8f5b 0x30b23e0c53716ed 0x3c4e847c58c92) (w 0x1f262e28b1e801f 0x30323e8c2671749 0x20c00747db8346 0x25662228bba801f)) (q (w 0x226a2f0c4450bc1 0x35c526489b8a6e 0x28560ee8b8893a3 0x28ae29585310855) (w 0x32624c7c563131d 0x1a2c34789f30c66 0x293608d836d0a92 0xa0426a84590bdd))))) (q (q (q (q (w 0x247c4f9868f0c66 0x29962a4811b06da 0x1a3c53ecd2302fd 0x2c7e0eb82fa9627) (w 0x2d3e0fe806d0441 0x247a5bbc0051879 0x13825d2c6670a86 0x1be25ddc4a50246)) (q (w 0xb8c34986af0bfa 0x15cc17d861f05ca 0x2ec2606c0050bb6 0x3345b34bb190f2) (w 0x30b6002815b02b2 0x8ea61ec12309bd 0x25e2630c07f0412 0x226426e812307be))) (q (q (w 0x4745f94979800a 0x10ac29784bc97e7 0x31ae00286b316ee 0x31b629b89cf0979) (w 0x12f433c802d12f5 0x3e24bdc005097e 0x3e600286a30d86 0x582361c26703b5)) (q (w 0x29e2637c12f0202 0x256a4c2c5d7130a 0x824adc50b012e 0x1e0c00d8015003e) (w 0x329629985569933 0x185a666c5150aad 0x317266dc28d052a 0x3d43db4ce98c3a)))) (q (q (q (w 0x185c13587c89a8b 0x65c1604d478c22 0xaa41418d108583 0x63447d817702f2) (w 0xaa61ea8cf28507 0x228247dc73307cd 0x18dc26a48a185c6 0x1574222855a99e7)) (q (w 0x29860028a609a23 0x20a259dc0051675 0x1457d4829800a 0x28f60028a3c95f7) (w 0x32351c0050d45 0x14353400d800a 0x2bbe0028aee8d4f 0x26f2359c0050d65))) (q (q (w 0x1435749bd800a 0x1be600286f88d5f 0x278a37dc0050df5 0x1435649e3800a) (w 0x1bc600286f08d5b 0x2e02127c005049d 0x145b14b81800a 0x2c6e0028b1a96c7)) (q (w 0x2f0a484c0051211 0x145884bc3800a 0x2e5e0028b969623 0x2d9a363c0050d8d) (w 0x146214b67800a 0x160028c1a9887 0x259260dc1070e99 0x16ec4824d4b8686)))))) (q (q (q (q (q (w 0x1e9428088649a9b 0x13fc28687989a9f 0x82411e4d4f9a9e 0x141c3cb4d5180fe) (w 0x42c4224d539096 0x48426f4d5581fe 0x3524383874a9aaf 0x2a1e2d78a869ab3)) (q (w 0x354a6adc6af0df1 0xc5a6a7c64b1a9e 0x16c42d24d539152 0xc5a6aec5670416) (w 0x2f443148635040a 0x8141314d5f8d1a 0x18a431a8669062e 0x1ade35186b69ac3))) (q (q (w 0x1abc3704d6380ee 0x1ba40ff4d6583b2 0x16fc48a4d6793c6 0x5400d87649ad3) (w 0x10aa6b5c86f003e 0x150c6874d6d8d66 0x50427a4d6f8a96 0x35ce25886491ae3)) (q (w 0x14a4299868d0f4d 0x35de0e782fa9aeb 0x35e611e8033046d 0x18e431785b70b49) (w 0xa1c142817e9af7 0x18b409d83149afb 0x4ec5164d7f8c76 0xbe40158d64945b)))) (q (q (q (w 0x1a9c4764d6585ee 0x258e282896291db 0x266a07cc0cd01f1 0x190c1888315040a) (w 0x36060888aa09337 0x135a0c0c6470301 0xf540898d838a16 0x18c431c83369b0b)) (q (w 0x362610585aa9b0f 0x24c06f80a502e9 0x30e40b381610e3e 0x3a407a87a314ee) (w 0x1a22052c43304ae 0x357206fc5cd0ba6 0x1a3c4464d8b8c8e 0x36362e685290a66))) (q (q (w 0x17442e685af196d 0x89c1fe893a996f 0x17342e785830b02 0x37438f4d8f8ba2) (w 0x174c4fd83030c7a 0x4343d14d918ba2 0x27ac39783e69b27 0x365e31789fa9b2b)) (q (w 0x36660b280d702cd 0x366e09681370e3d 0x18f26cec1cf137d 0x3d40ab4d9f85d2) (w 0x368e0fc83129b43 0x1c7a6d2c3c30985 0x369e6cc81650272 0x165c35985f717ad))))) (q (q (q (q (w 0x130431084a10b2a 0x2f1c6d38d0f00da 0x10f421c843311c6 0x202a5ebc069107a) (w 0x2f5c07480a50612 0xf4c20583d710aa 0x160c2c383c30fe6 0x87c11181c7004e)) (q (w 0x2963f985d10b9a 0x4845ebc5f51a49 0xc440a388630622 0xdfc15880a503f2) (w 0x2961d183a110f2 0x37a632c64118c9 0x307c4464da786ce 0x2960528da71b53))) (q (q (w 0xc4a6d3c5df1211 0xf7459a4dab842e 0x19241748da29b5b 0x36be34d80de9b47) (w 0x36c61898c510629 0x7e46d9c1470621 0xdfc15881cf043e 0x10f45e387f3014a)) (q (w 0x29a26dac4330872 0x10e421e8bc71b46 0x36d44054da38866 0x368e052837f1b46) (w 0x190c56282e91b55 0x36d628787a29b57 0xc026dbc5d716fd 0x31441894db986be)))) (q (q (q (w 0x365a628c2e90632 0x7cc6dc4d9786be 0x95c1748c511b2e 0x15ac2c5837f04ba) (w 0x2f5c6d14c51814a 0x87c0fc83110242 0x2940e7837f0562 0x296628880b0fe6)) (q (w 0x185a628c3671b5d 0xac46b58d978922 0x10f421c82db1932 0x29605285f50866) (w 0x174c25486490c79 0x2ec264cc2e90ba2 0xc6465b880b1306 0x138c4ca812110aa))) (q (q (w 0x7e410583dd0fe6 0xac432385a50b46 0xdfc21e84390866 0x173c2e88c7d10c6) (w 0x88a6d1c0a51102 0x1acc47d4daf80e6 0x173c32289a091f7 0x268605288810ba2)) (q (w 0x274c446833916b9 0x260c0e3880b1712 0x7e40dc4db9843e 0x29444082b11b72) (w 0xf745074db986fe 0x191c2d58a0f8636 0x36f609088989b77 0x16bc3f98db91761)))))))) (q (q (q (q (q (q (q (w 0x10f421c84330b6e 0x202a6dcc0a51102 0x16bc5d8809b1306 0x26840fc822f0fe6) (w 0x10cc1588db9178e 0x294440843d0872 0x10e421e8d0f10de 0x26a4d0cda30866)) (q (w 0x1a346b58529116a 0x10f421c84330ba6 0x224c4464da38b9a 0x36fe32385a49b73) (w 0x2b762e785d115b9 0x17342c04dc18c8e 0x36346b54dc38ba2 0x3a40b383a3073e))) (q (q (w 0x370c1e184c1097a 0x32dc42a80971b1e 0x10f405288811342 0x16021cfc4330872) (w 0x21521d1c5831a0e 0x32dc1cf8863093a 0x22042e885cf18fa 0x341442a439f814a)) (q (w 0x6a40ae8d190242 0x8ec1ee81f7007a 0x25c17982571276 0x173c2e88c7d10c6) (w 0x3466085871e8867 0x26841cf820b0865 0x21e21cfc0a51102 0x87c4c181c70b06)))) (q (q (q (w 0x17443f985cd03f2 0x173c158839f1b7e 0xe7e05288810ba2 0x21e2219c4a50c4d) (w 0x344a6c7c9830b5e 0x370e4d08dbf86fe 0x246a6e2c10b02b9 0x363a48dc71f1b36)) (q (w 0xac43f98dc303f2 0x363e1cf80a51102 0x363a6cdc5290abd 0x294440839f0b6e) (w 0x191c0998318873f 0x2684052888106fe 0x1c7a052c39f1016 0x167a1cfc1010222))) (q (q (w 0xb724d0c06100ba 0x29412e82570b6e 0x370e44b888c9b1f 0x974052825705b9) (w 0xfc06c83bc9b8f 0x372e19c83969b93 0x37362e685d30d0d 0x97443c88e70b05)) (q (w 0x9862e885cd04c2 0x239e6e38d8f1b81 0x17442e786471b11 0x1a846018a8e9b1f) (w 0x192c05285cd0ba6 0x2202547c8e71102 0x2a3a6e7c8e71256 0x208415883910672))))) (q (q (q (q (w 0x2f5c4404dd1814a 0xdc460e8dd391ce 0x19244318dd1183b 0xce41a18db89ba3) (w 0x1a326dcc5cd0ba6 0x215424e85811412 0xce41a18db9111a 0x37562e885cd0ba6)) (q (w 0x71c17b82e10625 0x375e1c883710b06 0xac42e885cd1baa 0x375605288211ba2) (w 0xac42e885cd1bad 0x1c7a6ebc0a51042 0x14140b18139025e 0x130c07480f50f46))) (q (q (w 0x8c40f383c30a52 0x21542c185810d1a 0xce41a18db9111a 0x174c6ea88631bae) (w 0x20846e885d10b9a 0x12142ab4dd5814a 0x1e8c2828097083a 0x14a46dc885501ea)) (q (w 0xd0c446886f0d1a 0x20842e983390b9a 0x18626ebc3c3014a 0x1c2a6ecc2b1090a) (w 0x107404b87a30336 0x302c5cf8aee8e17 0x14143d1819b02aa 0x26fc2b98dd90e16)))) (q (q (q (w 0xf1c1e28dd7097e 0x158c41e85c30786 0x36e442a88e71102 0x2234437868d0a52) (w 0x174c19c85cd0686 0x130a385c0a51042 0x14a4385857905ea 0x158c2e685d30d1a)) (q (w 0xce4473888110f2 0x36e442a8343111a 0x1c2e6ea80a51042 0xdc40cd8d130f45) (w 0x1c2c1c8839710de 0x1c2e05288210562 0x49452a85db1acd 0x1e8c6e985f514e2))) (q (q (w 0x170c1b983751a26 0x29441082190562 0x373c1b888e71102 0x375443c870b10c6) (w 0x29464d88208e17 0x326e174831295df 0x1c2c4058dd115de 0x1314264841895df)) (q (w 0x18f4118835d14b6 0x24c44e983171b22 0xce42e885d305d2 0x1c2c4058dd115de) (w 0x9b413885768463 0x8c41748d3c94b7 0x8c66e8870b1016 0x2422385c33913a5)))))) (q (q (q (q (q (w 0xd7418b4aef8532 0x1bea1aec64305d2 0x28ac69ec33b0682 0x156c17c86010bfe) (w 0xc5c1b882e10d32 0x3d40aa81210622 0x66c281835d1016 0x239c440883d0b86)) (q (w 0x2154052882110de 0x36d411888890c86 0x222428482311112 0x8c444489050462) (w 0x3646049841a8463 0x36d617182e515f5 0x272a6e8c19b1349 0x8c416e49cb8a66))) (q (q (w 0x8c612e80a504ae 0x1f4054814300cd 0x36462828d9084af 0xe5235bc6b700e9) (w 0x1b7c4f14dd38336 0x197c29786749bab 0x8c42df8dc69baf 0x36ce1b88db28463)) (q (w 0x258a180c62f0601 0x22226ecc2f901d2 0xe4419c8231151e 0x29441082b11b66) (w 0x8c607788ec814b 0x2944318c1d1b9d 0x8bc1138582814b 0x89e05285d10b9a)))) (q (q (q (w 0x21e2444c6731621 0x7e46e3822714d2 0x2964738881014a 0x352a113c1231131) (w 0x66c6c948e78a66 0x59c6cc8d18951f 0x346617a8396983b 0x16746c9cc1f1101)) (q (w 0x223443785d10b9e 0x9826cccad70d36 0x12cc00b821714d2 0xba41ae863d03f2) (w 0x220421e825d0ba6 0x17442e7886f0b3a 0xf1c4bc42618c86 0x554090884886bb))) (q (q (w 0x281c2c04dc781ea 0x202c07a8dc710f2 0x254c42a849d04c2 0x22042e684d90c86) (w 0x66c2e885cf0b3a 0x36644108a230f46 0x2454431426190de 0x1abc376426184c2)) (q (w 0x281e2968a60922b 0x300a511c5b304c1 0x288c6c94d9986e2 0x1fca511cc51111a) (w 0x7e46d94c518b7e 0x9826c9ca550d32 0x143c4854c5198a2 0xce412287a31b67))))) (q (q (q (q (w 0x208462882c701be 0x16cc4408da91446 0x30dc60e4da984c2 0x6540ce87830126) (w 0x21546dc82f6983b 0xb8440581cf1b8e 0x1a641b88db11b56 0x314410c825d0336)) (q (w 0x16e443c8a231042 0x9842d988810bea 0xc444d08216986f 0xce41c783710266) (w 0x30742ad85290d1a 0x1a7c2a98c370f46 0x174c6d4864d0c9e 0x173421e843904ba))) (q (q (w 0x288c4108c510432 0x21e21c7c2610b66 0x16cc44085f51b26 0x9861c782610b72) (w 0xe3e2ed85d91211 0x161a130c26110dd 0xf40f8464d838e 0x32c054871e8c9f)) (q (w 0x288e17182f68197 0x88260ec5ff0d25 0xaec1124c378b22 0x32c3594c518396) (w 0x1a4038806d018e 0x2752065c0a5107a 0x275625682f1027a 0x364e09180ed02ad)))) (q (q (q (w 0x36a60e883c70af1 0x36ae0fe83e11569 0x2efa6d8c0f515f1 0x14c6824dc786e6) (w 0x26f406581250446 0x20f42e189eb0856 0x119467484dc9b9f 0x373c0658d929bb7)) (q (w 0x364e41e85c30856 0x8926e7c645150d 0x71c4718ddd82a6 0x16042c188630786) (w 0x17342e785af18fa 0x1bc450b48e38ba2 0x31f62fd8616942f 0x22042eb8cb710f1))) (q (q (w 0x157c37d89dc996f 0x9c46c6837306ea 0x1a841ca856d0672 0x170c1c3819b072e) (w 0x363613087a3107a 0x174c3048ce10aad 0x15cc6ee4ce18b9a 0x155430e84bd097e)) (q (w 0xd9c67086170d26 0x33866c688210f46 0x12f425f80f31301 0x1824349861d0cc6) (w 0x170c2ab848d090e 0x14a46eec7a3107a 0x174c1b38ce10d1a 0x33866c688210b9a))))))) (q (q (q (q (q (q (w 0x1a326efc2930445 0x378e2948de186ce 0x33842e685d30ab6 0x33866c68821111a) (w 0x285a6c6c0f51b39 0x170c59d86930cca 0x182c307886f107a 0x338416382b7057e)) (q (w 0x224a307c7f310de 0x174c0cd882106ce 0xd9c3504ce18b9a 0x156c2948dcd0d1a) (w 0x338413085cd0ba6 0x37363d1888d19c3 0x21526f2c5490e75 0x183e437860f1b9a))) (q (q (w 0x26c6d1814d1131 0xd9c2b58d451016 0x368e446819b1042 0x238e6d188e310f1) (w 0x88c066804f0251 0x364c065815902b6 0x277436a81a3167e 0x170c471856d16fa)) (q (w 0x29c444080a5107a 0x123424286130bf6 0x1e8c30c84910f06 0x198c33289088197) (w 0x1234243860d0d26 0x155a471c83d0b86 0x17342e988e31bc6 0x208415f82b7111a)))) (q (q (q (w 0x2152065c0cb058e 0x1e8c44680cb19c2 0x32e3f9886f0c1e 0x183e2eb85331bb9) (w 0x215432e8a47196d 0x6c43c1460f8c1e 0x9b44108adf0756 0xdc418f8909068a)) (q (w 0x20f42e18897146a 0x3174336869d014a 0x19dc19c85350a5a 0x19743d1860f0cea) (w 0x1fcc43780cb04c2 0x183e16383908197 0x156c2ae852d13b9 0x48c09286b291c7))) (q (q (w 0x338603889bc996f 0x364e330833f0ced 0x37026d1c5351211 0x17d44408dc18b6e) (w 0x22041ee8d8e9b9b 0x128c5238d8f89ba 0x1a1a6eec0cb0cc6 0x111c2f24de38a52)) (q (w 0x14a419c868e9bcf 0x37ae6b385949bd3 0x37360658dcd0d31 0x2b7606585b715b9) (w 0x2c826f6cdc10195 0x7fc41086ef0336 0x4940fc82931596 0x186c69285950242))))) (q (q (q (q (w 0x37b44408a470bea 0x86441e85c31bba 0x1e8e43787a30196 0x277430b826b0c21) (w 0x14c6b381ff0dde 0x19942ca85930526 0x291c2fa861b0cc6 0x218c3248add1102)) (q (w 0x86441e85c30f46 0x2422065c86f0196 0x32c6e647a38a62 0x2b760cd8ce68197) (w 0x1d2e383874b0a75 0x177c0ec4ce78892 0xbf453c8677005e 0x373622286108bbf))) (q (q (w 0x1be26eec5dd0cea 0x22aa6f6c37506e6 0x24410b4def94e6 0x191c4d080b3073e) (w 0x97418c83110322 0x24606581330872 0xe92059c49d18d9 0x42c065439f86be)) (q (w 0x31b6234842a9343 0x32a03cc0791249 0x69c0484df18266 0x26d41ca878306e2) (w 0x370a6f9c86f0196 0x2a3c048893f06e2 0x21bc1638df3032a 0xba445180ca9b87)))) (q (q (q (w 0x154c6e188211be7 0x1fcc26c843d0872 0x29ac0d387829b87 0x24ac44683710122) (w 0x21bc06585d3183e 0xba46f881811102 0x136421e84390aa6 0x43469840919b86)) (q (w 0x226409081af034f 0x244410895b10aa 0x155a048c0cb1b86 0x1c7c59f84851bc6) (w 0x6743c1816b0152 0x21bc05285cd0ba6 0x156c6f4839692b7 0x6326e1c86f0b9a))) (q (q (w 0x2cea4adc19112b6 0xd0442a8c43091a 0x25341c885fd1b72 0x20f42e1889d0d32) (w 0x256c6e14b3b90de 0xcd42fd8da292b7 0xd0c46d89650a5a 0xdd44ad888d0cba)) (q (w 0xb1c3508b3b06e2 0x10e42a9883d0b86 0x24440584d9087a 0x21bc1308b95070e) (w 0x24606581330fe6 0x24604881a10195 0x291c130c61b0b29 0x7e444085c38bea)))))) (q (q (q (q (q (w 0x20f60658d131b82 0xdc444e892b1b1d 0x246048883d907a 0x85c3238c451235) (w 0x6441888d1500ba 0x10e412e837f0266 0xd3212ec0cb0352 0x9724adc6ad0e12)) (q (w 0x136421e84390aa6 0x24641e80911042 0x371212ec52d1211 0xa642ca44398116) (w 0x2c5438f443d8526 0x5743c18059010a 0x32c0ca819d151e 0x24fc446455390de))) (q (q (w 0xdc42a98392907b 0x4ec1748319062e 0x24443186490196 0x218c6ec80ca951f) (w 0x2a1c43c4b3b8122 0x291c0fc888113ea 0x2cec170861f0636 0x1924065813b0b9e)) (q (w 0x6541b8809110c6 0xb1c1cb819d0f06 0x173e547880b10de 0x3a4045850502c5) (w 0xbc410482f90e3e 0x1fcc18a831105c2 0x1924065813b0b9e 0x2a3c405809110c6)))) (q (q (q (w 0x44c0b145cf86e2 0x173e2e788209103 0x32c09d89511bb1 0x1e0c0ca809110c6) (w 0x173c4378393033a 0x173e4108a8f1016 0x160c28283ff09ed 0x71c0e788790b0e)) (q (w 0x32c2e885cd05ee 0x202c170809110c6 0x19246bf8b4d062a 0x24443180cb0276) (w 0x6541cf43ff8fe6 0x174643789b5014a 0x17443c181b3073d 0xdc41ff439f814a))) (q (q (w 0x32c1b8839e8ba3 0x3a447c439f8b9e 0xb8448d808b05f2 0x192418883150412) (w 0x24443183710276 0x202c2e780cb0ba2 0x37cc2e7439f873e 0x1fce28281608ba3)) (q (w 0xe7406f48798196 0xbe407488790732 0xffc44b888d12a2 0xe7c2e7809110c6) (w 0x32c09d85d11016 0x246a06fc09110c6 0x32c18882090216 0x23e21ccc37f0c92))))) (q (q (q (q (w 0xc44104891b0116 0xe641bf80cb0c92 0x173c06f809110c6 0x24443180cb0276) (w 0x14cc086883c81bf 0x215418b85530ab6 0x4ec3248c9905d2 0x1e0a1ccc86f0196)) (q (w 0x32c0ca819d12c6 0xe64405439f90de 0x2d0a1ccc09110c6 0xffe2e685d30936) (w 0xffc06585051705 0x3a44d080ff0e3e 0x34a2065c8550196 0x218c2e685d3073e))) (q (q (w 0xd0c44683390122 0x32c1cc886f01be 0x223419c809110c6 0xe6406f8db90686) (w 0x20840488863028e 0x2940d286a48123 0x24604880df0672 0x26e2052c5051905)) (q (w 0x67465640cb85e2 0xe66234861681bf 0x1a9c3968d1f07ce 0x226426e8123024a) (w 0x4940ab439f893a 0x14c11143ff80da 0x17361f3804b0aa7 0x127426e83b5073d)))) (q (q (q (w 0x173e19c8306873f 0x13742e8c05101f1 0x174e032849d1132 0x2c0c31385fd15f9) (w 0x1c1437780d30cc6 0x173439687330d4e 0xe622e6c0510766 0x137457b85cd1bb6)) (q (w 0x173601782248733 0x1be238fc6af1bd9 0xa4c18f878384da 0xe5c11182250d5e) (w 0x5340a78125072a 0x1acc1f084e09017 0x11c6824821996e 0x20f60fe83e10446))) (q (q (w 0xf2c3938ded0d31 0xc94190839090ab 0x202c44c432185ce 0x189c2e580ed01e6) (w 0x3cc24e86af0642 0x20f62b1883d01da 0xe541cb831f1111 0x2ad40a68c5103f6)) (q (w 0x17e4640879318f2 0x20f641e83b51076 0x12f2195c32b0a31 0x189a431c3c51736) (w 0x9362e5824d0dee 0x14ec37bc5170c4d 0x2084357874f0642 0x11241d982f3044e)))))))))) (q (q (q (q (w 0x127426083c7097e 0x25e2437cdab0ac6 0x1abc19086270b96 0x72c5304321893a) (w 0xc8243cca55043e 0x36ac2b1852f044e 0x11241d982f310de 0x127426083c7097e)) (q (w 0x21be23488da8643 0x1274006824d12f1 0xf1c190839e9113 0xc86163849d0982) (w 0x14ea446c74f0a75 0x347c26e48f9884a 0x28aa4b1c55d1237 0xb1c57b839f1122))) (q (q (w 0x12fc0cd8155196e 0x127426083c70766 0x1da190c321073f 0xc843f549a18d76) (w 0x10ac44889629373 0x5540928cb70e66 0x1fc44dc819b0a56 0xecc22483c70642)) (q (w 0xc8624e84bf0982 0xc8417982c71079 0x80c124880a907b 0x49411186a70dce) (w 0x3b40798899029e 0x258e2e4824c8493 0x202e4058b951785 0xc8441e82c70491)))) (q (q (q (w 0xa4c18f8b108493 0x31441118395072e 0x1e4c0a682c716b2 0x20ec1d983b91902) (w 0x92619082f30492 0x156c232852b13d5 0x12742ae84dd1a22 0x20ee4ac855e8f27)) (q (w 0x26f400689630f25 0x20f60cd849d024a 0x1faa4acc5e30ced 0x20f444c49b98492) (w 0x3b412487e31372 0x926179832101e6 0xdfc18882b117cd 0xc86412835f0d4a))) (q (q (w 0x189c173832512a1 0x48c17984bf0a2e 0x26e624e85631132 0x145c2bc8a030c4d) (w 0xb9a501c0e90976 0x350c195c61f0656 0x1274179836d1406 0x20940d283209407)) (q (w 0x197c19586268643 0x53c50183210a5e 0x218c35788891372 0xbcc24e85631b52) (w 0x49409181210492 0x32b9132 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1886474563802689492889026456379398),(4,53332488495129),(5,1071984270167023791),(6,1805979735667294212),(7,1040456870329131143),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(49,1121518367436087431),(50,548888),(60,972861642084851847),(72,235),(77,8412530502476195242009),(82,968366839355875478),(85,9150521906049252991096),(89,563017029469773901),(93,436871705521168396),(101,115458788458643),(103,75319768064036),(111,436884902143926289),(124,19949194593124084025966596),(125,137451705696443),(132,7859128219301800099880),(180,8389492828),(184,122058341245070),(192,127005539770518),(193,62870046276205269243494536),(201,136901949800601),(211,815244452025278614),(218,222108194734179),(219,224307217989731),(220,127006345052247),(221,213861857525859),(222,130307430383793),(236,10773348923201055662084),(237,10773348927599370608644),(244,12148121733),(248,810742502202318980),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(255,1324083581899038726),(256,1324114368627277863),(257,1324114368627269638),(262,8560329674634894049415),(267,1035923583082487942),(269,59380540940329),(275,47834460266515),(278,58337681405923517195878537),(280,210469755910001258964296187908),(289,436896998047211552),(290,436884902009765913),(292,54710091898482133389811737),(293,563017030140862524),(294,14757877198009343049746),(295,1806001728584532012),(299,108862792409223),(302,20771337609745775615891122542405337132),(303,9298289542015040790696),(304,67627347927078),(313,4501496501875354673202),(321,4746633559128831132590811559149716),(324,66800715545551981398753420),(338,1121489226686472340),(340,7969952820925654245509),(343,1071953480082833553),(352,292766964148019217),(371,1819486138784964626),(383,184665178586120209),(384,135802303979684),(390,4612122914324513988628),(391,15503605935),(392,12752044182),(396,135252682383510),(400,76169005032684438985973768),(401,56631425884201),(405,3671532117247718723746310421553177),(409,1108009767241474203),(410,68727664451629),(421,53332421550148),(423,1117010915222388856),(424,8633945525140149616802),(427,1053946228801650850),(428,1777731),(429,1139539361270186146),(430,1182079708640623532224491059468662737012465670),(436,15369412781),(455,269902968825080357342314709038),(460,16949705685053998817410500390654500868),(463,250093207596888780817777762324),(465,71335183677961894102401192),(467,9335174022961527431336),(472,80273342496835),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(484,1459212463857246212),(485,1459221259950268420),(488,972890232742617221),(493,1026937276964839556),(497,1468229559387799623),(498,1468220762757849094),(499,1468229558850871302),(508,1035945575865442438),(511,391835709247488007),(515,8187682863),(533,15053020595190753755202),(535,923326993851793540),(537,549493036447842323),(538,932334193106534532),(540,761196308224721029),(541,986377388634980484),(542,56631426015279),(543,119860593524899),(557,7969930302377627287687),(565,495443793135919174),(566,16711491737),(567,1139547611433074881),(583,436899746557460497),(595,14351972260597132320786),(601,981902380739747986),(614,1139529467276443853),(633,999917878962077846),(636,972894631594459269),(657,122609909481627),(681,319781964573900807),(690,16913375373),(692,15436906723),(694,53332421550112),(695,4501496501875354517541),(718,9187550532977523703905),(719,999903581149773966),(720,131404995559591),(724,1071984270166909094),(737,843814),(742,310774765319159813),(743,815249400095998013),(744,21460868502577773818322948),(745,3210116303382701580292),(751,722994766375841373051123204116),(752,68726255394893),(754,13429788191944442740780),(759,130307430383788),(760,138554371571884),(764,6174711875),(770,16040902862),(771,16040706222),(775,35738289143849),(806,1062975421309026341),(807,810742502202318997),(810,1139547611432943809),(821,138555311210682),(829,68726725247036),(849,1751936540138848260),(850,106115489988768),(851,1769950938648330244),(852,990895282853150867),(853,1126004373065261210),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,563005485268770884),(859,19948161548430509430849540),(860,3318025),(861,3350793),(862,88859811093664354722414598),(863,3186959),(865,10773348927599706152964),(866,127008022667411),(867,25389877416323669033009156),(868,3350805),(869,1121518367436087446),(871,3252503),(873,6912868400),(874,3350807),(875,1153060607593251003),(879,3252517),(881,3350821),(882,3186983),(884,3252519),(885,3285287),(887,3350823),(888,1769972931565568044),(889,1787960941393371154),(890,238708374114467845),(891,441403896880578610),(892,1819512527466643500),(893,1842030525603495980),(896,3350833),(897,14352044320389790793794),(898,14499618272979467206722),(899,14794766178158820032578),(901,12148047933),(904,3350845),(905,3187007),(910,3350847),(911,262463238002884740209226858500),(913,3252549),(914,2515266401832800720248480370884612),(915,3318085),(917,3187015),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,5704802357),(924,14831853600),(925,125908847091925),(926,3318097),(927,3318109),(929,116010624778388),(930,80273342496875),(933,307041169819187842248950251586),(934,756685010740740136),(936,1026900988382969956),(937,954843394345042004),(938,864771401797632064),(939,1134987379439861884),(943,963850593599782998),(944,1035908187637710950),(945,684627416702812184),(946,80273342496864),(948,125908376821907),(949,1053969319149797526),(953,53332018831392),(954,810728206269186100),(961,14905446626656816316453),(964,16711999703),(969,119687567288488913036394528),(970,69521204589670400624230553),(977,17614238568165740802326436309092384812),(980,1040449725516685462),(982,9224493560170953719986),(984,125908511531156),(986,139102651064468),(987,486444288650321940),(989,1031448572636463213),(990,16711999641),(992,68726255427661),(994,972895730300928153),(996,307042076661112988414421516332),(998,1031445275242807444),(1000,68726255132717),(1001,15089544747482167164932),(1003,69219341984054532276715580),(1005,62871226962398830050476096),(1010,69218973125734253294755900),(1017,968361891083763860),(1022,454900949786730537),(1029,549913918979913770341567652487388440182788),(1033,7859263343234412331142),(1040,1012666085185398941849200246788),(1044,2150098844208105591415721020260358),(1046,8412530547011919970441),(1048,1117012568181407864),(1050,887298197302730884),(1052,486444289120182308),(1053,3726679202636424126496),(1054,16118654228997379007134762639298805764),(1055,1044962122311188646),(1056,1044962122311188649),(1058,1116972980930379896),(1060,10067173477),(1066,272378848866694574402041118724),(1073,454917444139106381),(1079,8389255239),(1084,2089338280267692844179921253507110),(1088,7969952790685863182469),(1094,15053101663283588055116),(1096,56630687973455),(1097,1139548160517644476),(1098,103366241099909),(1099,1024062),(1100,5839167510),(1101,68725181653069),(1102,679998),(1103,8523332619641111781512),(1104,382838957635182617),(1105,106115020243097),(1106,68725986926624),(1107,14160683078),(1108,1071984270166614182),(1109,8188125246),(1110,5838888982),(1111,7674638263316085088398),(1112,1130524467246309524),(1113,77380587534779240031101076),(1114,50583374045204),(1115,120960709206164),(1116,84122774044758),(1117,118211795656837),(1118,1157562001754161216),(1119,1053948428495978658),(1120,60480052568134),(1121,977380083239649332),(1122,119307280253012),(1123,119305065365528),(1124,119305065463832),(1125,977380085454241844),(1126,119307280056404),(1127,1049444273005002792),(1128,977386682524008512),(1129,1062975421309026473),(1130,8338793068526037368872),(1131,9076843046387410722982),(1132,1040450275608510614),(1133,1024110),(1134,901203),(1135,7382687814),(1136,990910679573217485),(1137,15053106172381041803296),(1138,8389509182),(1139,563003285440045109),(1140,122060287959175),(1141,9334908288592877338778),(1142,2435078316766309433348),(1143,135802303979668),(1144,84122707067016),(1145,8633945523490613698722),(1146,977380085454536756),(1147,990910679573176468),(1148,12839492374438441771084),(1149,30830486412040401280090116),(1150,16040730798),(1151,77682819007702244307738820),(1152,76473782309392211704676384),(1153,901171),(1154,16712007896),(1155,16711876777),(1156,262470492037476332793191841836),(1157,17181909208),(1158,12617949331),(1159,117110606307475),(1160,968383332164452484),(1161,135251876823103),(1162,1328598175166021636),(1163,104464947265671),(1164,12953395335),(1165,12027736551054878842886),(1166,9445872513899271258316),(1167,1153060609606779061),(1168,13355376722),(1169,633901773306272447823716139170),(1170,972861642084778119),(1171,972894627769270408),(1172,84122639433780),(1173,843838),(1174,1139529467276443796),(1175,454896551270359060),(1176,12617949332),(1177,1841985443277717510),(1178,1053947328648847525),(1179,119307280253014),(1180,1108004270019068039),(1181,1071984270166769830),(1182,1071984270166769833),(1183,16980025492),(1184,104465350074518),(1185,16980287669),(1186,9297843613625530097688),(1187,9076770979995400429718),(1188,127554691555464),(1189,1153060607592603709),(1190,745534),(1191,14161330326),(1192,507955),(1193,136905708339413),(1194,46733808001044),(1195,127005405552775),(1196,563017030409093165),(1197,37480611406061045989883948),(1198,118209446723734),(1199,14429741206),(1200,118761551667348),(1201,1801498680323637266),(1202,8389361724),(1203,8560320693277451485382),(1204,8389492796),(1205,15905824828),(1206,454896551270432809),(1207,972865490711019653),(1208,7896102784337878106254),(1209,1044961022799683748),(1210,574472490396222225785003745304),(1211,45633759518740),(1212,144296839210555930888519739538871465066500),(1213,1393962650317358500624415881583126218140696582),(1214,76170960756909156876255428),(1215,9298226493818341236872),(1216,262473514794756239832709087236),(1217,454892702644117542),(1218,68726255222820),(1219,12148048020),(1220,16980336855),(1221,9335097462319832735940),(1222,1153058410315186389),(1223,463926291520200745),(1224,9076852026094579269780),(1225,68725651243059),(1226,5839167558),(1227,16980025491),(1228,2056383),(1229,75264266203015660738723990),(1230,16980025477),(1231,5132058759699407531524040141357188),(1232,15089616805076205092868),(1233,486444289657053225),(1234,562985691106377760),(1235,136904768807125),(1236,68727664549933),(1237,562985691106320416),(1238,9445786914166779691168),(1239,1153050160420749474),(1240,563000534983155732),(1241,1126035161941188755),(1242,6509821969),(1243,140754200363239),(1245,130306959974522),(1246,1787965337157812228),(1247,414377898519330836),(1248,563003285440184340),(1249,8560320698775009263749),(1250,999903583431557270),(1251,12953493525),(1252,184665178586136593),(1253,4612122914324849532953),(1254,83015275585556),(1255,563017029805252677),(1256,9076770979995400183955),(1257,12617949348),(1258,1745043),(1259,990895284665188492),(1260,125906699329709),(1261,414377898519330841),(1262,15053020599039849799746),(1263,67623992074260),(1264,475423382946137693177195593753),(1265,1783483730447679532),(1266,563009333223923732),(1267,68726725247027),(1268,563009333827764284),(1269,14610298737421724516418),(1270,864795044452089920),(1271,68725651431484),(1272,563000536661000252),(1273,77380587498732848476881044),(1274,454899300049428518),(1275,382843355278901268),(1276,936845489248239752),(1277,103366241173637),(1278,99517749108884),(1279,382835108740366361),(1280,8117414157133011886213),(1282,9335097462319832473764),(1283,2535576054278599099717986134999084),(1284,121509256011858),(1285,414379000178581529),(1286,4612122915425703338009),(1287,9076694405056497500247),(1288,68727664844892),(1289,8389435484),(1290,1139516820744937641),(1291,3910998008641085620268),(1292,2150158270771006118245127244169262),(1293,14295416979),(1294,6510207008),(1295,1040437078246555688),(1296,130300517253180),(1297,32989308690468),(1298,936832844864536709),(1299,136904768659609),(1300,999887088206897294),(1301,123314344747336099095494722),(1302,999917878962200729),(1303,109411541114962),(1304,292766963879641105),(1305,1053948428361777314),(1306,999471),(1307,990910679572062229),(1308,15905701936),(1309,59380406312996),(1310,2048766033420227578026672261546020),(1311,60480052420678),(1312,495452589698629654),(1313,1153060604975915181),(1314,7674633757517434462344),(1315,999527),(1316,1121523316177813670),(1317,12617949317),(1318,1153060608197435573),(1319,118761685827731),(1320,563009333827960868),(1321,563009333827960900),(1322,60480052568102),(1323,136905708314840),(1324,1153050160420634769),(1325,55531914371117),(1326,6936791004618454507588),(1327,16040648878),(1328,33551491928950896100589612),(1329,130298906689572),(1330,1153060608130326709),(1331,126455917699124),(1332,6913040422),(1333,1139548151188299793),(1334,7969808689242353901701),(1335,6913015878),(1336,7248601136),(1337,67627347927110),(1338,14429741209),(1339,118757994471557),(1340,68727664844860),(1341,9076870067985174544455),(1342,8744783632612264771732),(1343,972865490711134341),(1344,972894630654935133),(1345,136904701681880),(1346,77379886400860856299815057),(1348,1126004373065261234),(1349,103366240837765),(1350,990895284665188500),(1352,126458065182804),(1353,9076843046387410083975),(1354,7822234720708013883476),(1355,124807187701924),(1356,8781690634858913120422),(1357,127005539614855),(1358,8191210148874247389329),(1359,936845490254913671),(1360,1031423832416747653),(1361,135255970693295),(1362,135252078354582),(1363,127006345150639),(1364,127006345175190),(1365,8560329700476370092167),(1366,10066845735),(1367,53330676531217),(1368,1153027619224289430),(1369,8117414159882596286597),(1370,56631627399206),(1371,16040648881),(1372,1139531664621158509),(1373,864788446912512165),(1374,684626311486185496),(1375,1071978770998018193),(1376,954842291477291049),(1377,6494006103054195196039),(1378,136901949825159),(1379,9335106449725394895010),(1380,7969952822021810364549),(1381,12953370774),(1382,864770297587703849),(1383,118757994471572),(1384,77380587570812985120686244),(1385,401455),(1386,136901949825174),(1387,17181909224),(1388,815249400431542405),(1389,756688860172288040),(1390,4612122903329531928601),(1391,22542404493329),(1392,1153027619291521184),(1393,990909030103941189),(1394,563005482785480745),(1395,64986330637898063820193927),(1396,139100368961684),(1397,35738154770464),(1398,68916889132202542184530068),(1399,2251609936497372893390938420232236),(1400,120960709206197),(1401,91820294275113),(1402,959370086871089316),(1403,876592),(1404,382843355748802580),(1405,2150190453584585897409895756611588),(1407,17249009729),(1408,8633945523490613641361),(1409,901211),(1410,15053038618386631368770),(1411,1108007568553975958),(1412,60479918178381),(1413,9261373529272213880982),(1414,1126004373065261237),(1415,1026918033095172228),(1416,37480611392548597437677612),(1417,77380587534779238151618708),(1418,14429888659),(1419,9150242665829321703544),(1420,9150454357554480742416),(1421,3173137230899041058820),(1422,127008492937429),(1423,454892702778163205),(1424,15053020599039849676832),(1425,135252883685526),(1426,135254360203442),(1427,14429986997),(1428,307041169708493863709275947074),(1429,1153060605445120093),(1430,105563921317904),(1431,117658549403664),(1432,8117540287063797440645),(1433,1117015317564457080),(1434,6913040454),(1435,981897982156210240),(1436,1139531664621158480),(1438,67405289081771745413832844),(1439,936845490254913669),(1440,121501739794452),(1442,15905701968),(1443,1432212305764409390),(1444,1842039871855124526),(1445,70730204146703035830247557),(1446,118210252152982),(1447,463893304023654407),(1448,6494033124651959435400),(1449,6494033124651959386247),(1450,7248601168),(1451,68726725288021),(1452,68726255534148),(1453,16913301571),(1454,8389435452),(1455,68726255525973),(1456,9298185950425772728384),(1457,37782916774043436552929324),(1458,14314961665113761153068),(1459,3099395315889445421062),(1460,972895730905170070),(1461,563005485268770852),(1462,1071983716719779985),(1463,68725651243067),(1464,563003285574426644),(1465,67077591769147),(1466,563000535318634528),(1467,30225949706249592599789572),(1468,68725651284027),(1469,56631425687559),(1470,382828510462550021),(1471,59380540940324),(1472,262473817100029646078455365636),(1473,118761685926023),(1474,1459212464192790532),(1475,59380540940356),(1476,139101174407332),(1477,55531578957860),(1478,11732678730511248998446),(1479,1108003718585270438),(1480,118210252128422),(1481,107),(1482,532539),(1483,3431436709216217350150),(1484,106115019087893),(1486,8560320698774741164228),(1487,56631627014151),(1488,1153060609606778989),(1489,67076719501344),(1490,140754468692149),(1491,68723839295520),(1492,108312969494662),(1493,549495786166698034),(1494,184668476852469765),(1495,414377896640176147),(1496,1026940575633997924),(1497,454889953395154949),(1498,127008023158934),(1499,990909030104334517),(1500,1564794),(1501,47833453633555),(1502,959366238378950809),(1503,7382483003),(1504,70730204196258027511496836),(1505,14905446628855839596585),(1506,995413179688255574),(1507,981902380337037398),(1508,14295769269),(1509,1468220762757849127),(1510,7674714826158011170952),(1511,1139547059999326328),(1512,76473266007791356970631330),(1513,9445602264933595480209),(1514,1958010),(1515,6912925718),(1516,7674638256168252850309),(1517,1153060609606459485),(1518,1026924081281597608),(1519,972894631594852533),(1520,9261373541367982907590),(1521,1121517267924459668),(1522,1004420928095387712),(1524,68725986992160),(1525,12617949347),(1526,609136625549340423124380074134),(1527,12953493667),(1528,486444291670548557),(1529,7859209291242790887558),(1530,68726725247067),(1531,1108004270019068111),(1532,1044953874766020741),(1533,70126110225840185393381574),(1534,7969952822025031950483),(1535,1643868844672458756),(1536,9335178522162772680869),(1537,8389451838),(1538,8634035592734449189026),(1539,563006585048670249),(1540,7933050320628762165380),(1541,463924644199129120),(1542,2211045120614283470046801390780420),(1543,1107989973884592297),(1544,454914145603756037),(1545,563017030878896181),(1546,981902380739747991),(1547,140754200223897),(1548,75263749797764388233715860),(1549,7859069662060277170216),(1550,8188125263),(1551,1024103),(1552,68726859538480),(1553,972869888756744208),(1554,127008090284179),(1555,972877036053012613),(1556,972895727750684820),(1557,6198795142532256833576),(1558,25390246427772384673071110),(1559,59380137852945),(1560,7785255666367503343748),(1561,53332488224785),(1562,6678527591384127406120),(1563,4095641094160554164232),(1564,972865490711117959),(1565,11769500150070453567554),(1566,47834258939923),(1567,8412530547011919970436),(1568,9335178527112722612397),(1569,262470492369544753215823134764),(1571,1121526065091354820),(1572,6457112614906776092808),(1573,9076770979996407218326),(1574,815243901531111464),(1575,1121523316177813639),(1576,454899299512557576),(1577,70729281746455554384216209),(1578,74355948470780806523027496),(1579,1121527164602982497),(1580,414377900465627161),(1581,140754200355045),(1582,999503),(1583,77379886400860857910444177),(1584,1044928033289609351),(1585,136905708339415),(1586,16711983319),(1587,125906229543045),(1588,68725987041312),(1589,170158797759864816824706172686144343425028),(1590,123314529255307582965866562),(1591,7969961813278951940243),(1592,563005483121025065),(1593,990910679573217413),(1594,1040424433796546693),(1595,120960776315013),(1597,712771),(1598,5369356336),(1599,1071984270167023831),(1601,972870438983245974),(1602,8523368657784919343254),(1603,55529833930793),(1604,1031443076219551892),(1605,70126147096801536703266948),(1606,1153060608667254977),(1607,972883632652992660),(1608,972883632652976264),(1609,972870438513459348),(1610,68916741526723104842367124),(1611,1031427680908943508),(1613,135252682383526),(1614,869294245831540884),(1615,8560329700476840345736),(1616,14647165178680061501444),(1617,9076770979996205965462),(1618,68725986992208),(1619,972861642219094161),(1620,1153058409308528856),(1621,972894631594926228),(1623,972865490711134343),(1624,16040845486),(1625,9076798001593970114695),(1626,843843),(1627,15089828501747556081668),(1628,139102651064525),(1629,6509764625),(1630,74357129229057803783684231),(1631,1139529467276443801),(1632,16711983320),(1633,1153060607593439420),(1634,118761685901447),(1635,1031445275444158612),(1636,1031445275242569881),(1637,990910679572709523),(1638,53332421533776),(1639,1031443076219043987),(1640,1044962122512498852),(1641,7969930297429825101957),(1642,16711983257),(1643,9335097462319832506541),(1644,60478508769321),(1645,5369094183),(1646,1787985130246430726),(1647,8228220748206714683528),(1648,119988322751631005075972102),(1649,887297097791094932),(1650,1108005919353659542),(1651,307041169819187842248950194242),(1652,680015),(1653,118757994471559),(1654,436884902009765905),(1655,968378385436033174),(1656,810740302977540228),(1657,1022438075987951764),(1658,125906229469332),(1659,71637415128356456358346950),(1660,981901280825409620),(1661,954847243642388564),(1662,16040706225),(1663,1031427681311695017),(1664,56630687998031),(1665,127006345150630),(1667,887308094182588581),(1668,10847149439983603220486),(1669,127008962560169),(1670,436893145997959177),(1671,981897982155882520),(1672,6510190624),(1675,563017029805056045),(1676,2398315446753254703125),(1677,720660063086346385),(1678,563000534513369133),(1679,1468229559052197894),(1680,35738288988192),(1681,15906668685),(1682,7382687766),(1683,869299194305052817),(1685,87971199090824),(1686,17181909161),(1687,75318694191124),(1688,761196308224721044),(1689,9076770979996205891737),(1690,11745411222),(1691,1153060609606721724),(1692,959366238378991749),(1693,11745435798),(1694,15089914069593136472110),(1695,1130524467044843668),(1696,139105066983577),(1697,53882177339442),(1698,3984951630216428855321),(1699,307042378892567893171361120322),(1700,12839492372788973043793),(1701,68725651284021),(1702,136904567357609),(1703,1121515609998917656),(1704,1044931881915850887),(1705,9076870068535265902742),(1706,1116976830227726456),(1707,10134151250),(1708,2515281262251981731508037960171586),(1709,262463237744553761983627837444),(1710,1108016365720871081),(1711,5132034008152693178367945173385366),(1712,76473819410087179642486934),(1713,19948751844240868136501252),(1714,2028404386586195586886435954900998),(1715,32038674249289998237229062),(1716,16711868585),(1717,119860593524832),(1718,262470492037476332790507159556),(1719,1139532215585275928),(1720,9076798002144061571219),(1721,122060287959187),(1722,619041353202707772761577267224),(1723,454892702778335252),(1724,1044931881915957381),(1725,1071983716921057446),(1726,1067474069577007252),(1728,1031423832416788613),(1729,990909029164458132),(1730,120960574496901),(1731,1022421581635739802),(1732,9076870067985174806697),(1733,130857387729065),(1734,3726656680787848798233),(1736,8560257638483614703761),(1737,68726724976693),(1738,262474119257666047147430658054),(1739,60479649480721),(1740,12818817127),(1741,121502545084448),(1742,3726656680787848798228),(1743,1126035161941164213),(1744,382835107062530056),(1746,108308070047764),(1747,2535571103424878000936832075251758),(1748,454917444138770437),(1749,463926292795170823),(1750,13355507813),(1751,216195324652494865),(1752,382843355748802585),(1753,17181909145),(1754,2150190453584401461496005454520324),(1755,68726389776420),(1757,71939609680750471044972631),(1758,10134151253),(1759,12953370777),(1762,720660063086248069),(1763,7382507579),(1764,7342691439533838475398),(1765,103908211294240),(1766,60480388046925),(1767,130857387729111),(1768,4612122903328927907865),(1769,436884902143983641),(1770,1319612968828518444),(1771,68726725238869),(1773,5839134799),(1774,68727664918605),(1775,283753167957860360),(1776,1139548160517701825),(1778,139103590605013),(1779,13429788191944442781740),(1781,2231327530823467925401694684643334),(1782,1819512527936544812),(1783,60480052314174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652808,get4 s2652808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc0a88ad31bbd 0x1a4c34c855d0cca 0x26e6336853b1113 0xc62501c32505cd) (w 0x26e2543c64706fe 0x1d3c25f84490492 0x10943538715196e 0xf1c47d846908ca)) (q (w 0x226409181250982 0x26e624e84dd0656 0x2a1e4428a871049 0x23ec23489b911b6) (w 0x137412484c1078e 0x4940918121093a 0x80a4dcc32b1132 0x2a3e1108225051a))) (q (q (w 0x2a3c0e380e915d1 0x48c07986a70dce 0x49419589b9029e 0x21bc47d4afd9132) (w 0x26e40798afd150e 0x48409181250656 0x92424e889909ba 0x26e665b8a2a8657)) (q (w 0x32dc359806d02ad 0x2cee029822095fb 0x20442608b990af1 0x127419583b30772) (w 0x28ac3f5432b8492 0x12fc26083c7196e 0x271c3f887e3093a 0xc6432387ef07be)))) (q (q (q (w 0x226426e812106fe 0xcac12487e1093a 0x207c581874a8493 0x1f43ed432b8cda) (w 0x2d2434c47db8eaa 0x16441958a2b0d26 0xa4017822103f6 0x49409183df16ee)) (q (w 0x130422484dd076a 0x226440f849d097e 0x4940918b769687 0x112426e8b99876a) (w 0x16bc0fc85a69737 0x2e6c014802f0442 0xf7440e86470ace 0x2f9e40d849d09ba))) (q (q (w 0x127425f84c11686 0x196c3494b439132 0x209263cc68d188b 0x8842c88b4311b6) (w 0x2f9c5bb8029005e 0xed444c81250246 0x12fc260844909ba 0xaec4f14b43893a)) (q (w 0x2a3c112828d0dd2 0x2e6c014802f0442 0x2f9e0928b93172a 0x892640c6610ced) (w 0x2e6c014802f058e 0x127425f84c11686 0x37341954b439132 0x14a45158c790baa))))) (q (q (q (q (w 0xcae24e84dd076a 0x2ddc22185591031 0x16441ef832b097a 0xdb40e38221151e) (w 0x258c35386e715d2 0xbcc26e83b5001a 0x112c0b4432b893a 0x15666358537097a)) (q (w 0x127426e83b507be 0x88c120820295d3 0x31ae54786c303b6 0x258c1958ae91049) (w 0x1abc3708c6b001a 0x13741da86a70dce 0x202a195c2f3093a 0x202e09181250d5e))) (q (q (w 0x32dc00689630656 0x3a4079814d029e 0x48c12482f31686 0x13741da8899024a) (w 0xd84352432b893a 0x8840fc8aca95d3 0x13045cd8029005e 0x127444c8121097e)) (q (w 0x24fc2ac83209687 0x1b844b18c6b07be 0x1a9c357800d0dce 0x2d0c07480f3029e) (w 0x4941da832b070e 0x226426e81210246 0xc8612482f3093a 0xcae11086c30445)))) (q (q (q (w 0x2dda2acc93f10f9 0x26a448446c38892 0x2d0e19087ea92c7 0x2d0a64cc02916ed) (w 0x49464c815b0336 0x1f8c12488990246 0x127425f84c10892 0xa40ad4b438642)) (q (w 0x34160b68188995b 0x313414d805d04c6 0xdfc352831106d2 0xd7c3d581211262) (w 0x1f8444c81a50122 0xc8412487ed1686 0x26f43c987ea80bb 0x1fc43f18125029a))) (q (q (w 0xc8402e80ed01e6 0x296c1a6405d9132 0x1fe40e782fd05c6 0x2c0c2c889828493) (w 0x10a45ca8bc305ce 0x23ec2b186270492 0x1c3c29d84250a2e 0xbf2124c3b50d5e)) (q (w 0x35140e783218ce6 0x344e437842a9687 0x14bc5a1cb431012 0x130422481250492) (w 0xed457e874f097e 0x2264091849d09ba 0x172c609881e8493 0x9245cd4afd8b8a)))))) (q (q (q (q (q (w 0x127425f84c11132 0xb8c134895a8493 0x207c3fc89ff05fa 0x34a62c886989a2b) (w 0x345426e838d17ce 0x127426084bf1132 0x187c5dc4be7851a 0x34563fc89ff0622)) (q (w 0x2f9c68a838d112d 0x2df4110822503f2 0x9241e38029005e 0x2264090849d0982) (w 0x202440587f88493 0x226412480f501e6 0x17424e84dd076a 0x9c4171834c8493))) (q (q (w 0x35140e789ff05fa 0x1abc38783871006 0x49426e83b50246 0x22645cd849d1132) (w 0x202e24e84bf0982 0x14bc22483b51685 0x1304224880b16ee 0x32dc0928123097e)) (q (w 0x127426e83b51132 0xed42978d129017 0xa641bb4b439012 0x236c44b831f17cf) (w 0x3d44014d1392ca 0x14ea405c80b1a2b 0x1c3c356873f0852 0xb8c134834d0e12)))) (q (q (q (w 0xe1c40189ff05fa 0x35fe2c88a8e8853 0x13745a186ef11b6 0x24225a1c221093a) (w 0xed446d8b9308d2 0x368e1ef89089b1f 0xbf417183471b1d 0x10a42978b4313fe)) (q (w 0xbc1108225051a 0x1c425f84c10892 0x494124880b01e6 0x17424e889909ba) (w 0xb9e35782e68493 0xe7c68f84691111 0x25e43998a2b0e2a 0x48c65b86a71736))) (q (q (w 0x202426e83b5024a 0x14c429584c11132 0x35fa1cfc49d097e 0xed42158d470dde) (w 0x11a459c44298442 0x15543fc83670852 0x2df41e3802f0336 0x14cc407839f00e2)) (q (w 0x1304294852b0a62 0x49424e84dd097e 0x1e4a1cfc8991012 0x3cc4de8809029a) (w 0xed40918125073e 0xe7e44c849d09ba 0x25e42328d0d151d 0x1a9c2e28a2b0dce))))) (q (q (q (q (w 0xf1c6a281cf196e 0xed444c81250246 0x14c429584c109ba 0x202e24e80f5097e) (w 0xb8c134828d12b5 0x27fc17e8221044a 0x66c5c98b99005e 0x14cc4058c9902b6)) (q (w 0x3d425f84c10a62 0x48c09283b5073e 0x92424e889909ba 0x75417e424980ba) (w 0x145c636439f8682 0x202e6f686970d32 0xe7c65b88898d5e 0x48c22480f5078e))) (q (q (w 0xa646c74b43824a 0xd1c5cdc8db112e 0x9243f54c6d8a5e 0x1e4e0cd87929a1b) (w 0xddc17c82410699 0x1a4c34c861f0cca 0x1c5438784690f26 0x1a9c35789bd1456)) (q (w 0x137426083c7196e 0x48c24e84bf0a66 0x3d46868899024a 0x1743f187f10fbe) (w 0xa6450c47938492 0x1a4c4a884691433 0x66c4ff861f05c6 0x32645cc815b005e)))) (q (q (q (w 0x137409181250f26 0x1124686852b1132 0x1fc407a84bf0982 0x17412487df0fc6) (w 0x2f0c1cc405d893a 0x189c2b183e70e62 0x1945ca88ed01a6 0x206421284dd00a2)) (q (w 0x226402e849d0a2e 0x2562124c3c70892 0x1943a54793868a 0x80c0e5821e92b3) (w 0x2e54376880b1786 0xe6616383989017 0x1a641b88aa910d5 0x1744ac846907be))) (q (q (w 0x127426e84490242 0x2eac1f34b999132 0x27ac359872f01a6 0x236c32e84690856) (w 0xf7c1cc4bab80a2 0x2eac5cc87f912b2 0x112402e80650492 0xf1c44c84dd097e)) (q (w 0x1d92124c49d0982 0xc5c4fd82150202 0x21ac17489310c8e 0x21cc1b0884912b3) (w 0x1e6c40188990242 0xd7c5764b9980ba 0x14bc5d54aed821a 0x17403282491732))))))) (q (q (q (q (q (q (w 0x12fc22484dd1132 0x92624e84c1078e 0x189c069800d0499 0xf1c12485cb0b92) (w 0x144260805d00ca 0x3644c849d09ba 0x2c0c1f3858d0c4d 0x14ec124c4250a2e)) (q (w 0x1c8c3958749049b 0x2ddc1e580d30e42 0x1374028844900ca 0x365229dc899093a) (w 0x2604014802f186e 0x172629788db08d2 0x20722e5c10d127d 0xc5c1b886471a52))) (q (q (w 0x1fe40fc82e90622 0x1d2624e84dd0242 0x1bcc10182491b45 0x1cc437886e713c6) (w 0x1d245ca82bb1786 0xbc1128221051a 0x19429d80030052 0x127426e80510892)) (q (w 0x112403285c91132 0x226424e84dd00a2 0x17260ed821e8a77 0x13025ccc33d1901) (w 0x3424e84bf0a76 0x163c195453b80ba 0x145c39486270dc6 0x2ddc4c083cb01a6)))) (q (q (q (w 0x124a195c0510892 0x1d0411284290592 0x8842c88b030e06 0x144224832b005e) (w 0x127426e83df1132 0x189c2c68b028657 0x32644c080d30a2e 0x11241ef832b0052)) (q (w 0x226424e84dd00a2 0x1b943718c6a8657 0x10a61e587210e52 0xe1c543836112b1) (w 0x2264090832b1006 0x145e15f8c428657 0xf9a195c0650655 0x2604397802f186e))) (q (q (w 0x14446d846913d6 0x19444c849d09ba 0x174195852f0892 0xa443789808b1f) (w 0x14ec195852f0b1e 0x112402e80650f36 0x127426e84bf0982 0xb1c57b400d801a)) (q (w 0x365c9800c8657 0x247a29dc6b31111 0x14cc3d385290d42 0x2f0c2c888788b1f) (w 0x1a4c23487351b2a 0x192c5ca858f0cb6 0x1e3c3c8852b00ca 0x127426e805100ba))))) (q (q (q (q (w 0x172c41247419132 0x15741c686989113 0xacc484846508d2 0x7ec4844959972a) (w 0x33744f14bab87be 0x11a434c8375186f 0x25641118bab1b2a 0x1444448b9518a2)) (q (w 0x14ac44c849d09ba 0xaec4ac4c6b8a66 0x296c676807492b3 0x21e45158bab0d76) (w 0x14ac032856307be 0x1aec35c880a99bb 0x1a640ce837500ea 0x365423284690aba))) (q (q (w 0x2e544ac807599ba 0x127426e80511112 0x31ac299852b1132 0x2eac1cc46bb80ca) (w 0x13742248c510446 0x2e544ac8075172a 0x112403286bb0ff2 0x226424e84dd00a2)) (q (w 0x1743a083c70a56 0xc09340758892 0xe6651589810daa 0x163c32d869308d2) (w 0x14ac028844900ca 0x13743c7864b0d77 0xe6236ac899093a 0xe66295844900ca)))) (q (q (q (w 0xf2c21487d30e51 0x10a401485cc8853 0x2244232855d033a 0x14ac02889590732) (w 0x226424e84dd0892 0x22243fc45cd80ca 0x1d436a85330b9a 0x11a46ca407580ba)) (q (w 0x7cc1408c791092 0x15ac0328b89133a 0x4843c787a706be 0x14cc29580510a52) (w 0x21e40e58a3c83e7 0x158c2c8860114c2 0x1a640fd83768b9b 0x189c33285cd14aa))) (q (q (w 0x1c74359856301a6 0x14424e8a2b1b2a 0x65457645cd8a56 0x13742e684650aba) (w 0x15ac1c38529093a 0x1dac13d8c788dab 0x201c34c8371074a 0x4842e6889108d2)) (q (w 0xe1c294849d09ba 0x14cc4078367035e 0x1940f986d50122 0x226424e84dd00ba) (w 0x7ce03a8449078e 0x22443cf837f0ed5 0x24409080651302 0x7e445f83108b9b)))))) (q (q (q (q (q (w 0x71c2e680290442 0x1e743d38b8906d2 0x244090878b0f1e 0x9ec14582de8b9b) (w 0xca463c83a506ee 0x1a4c05a819506e2 0x10a4543855d0d32 0x224423284690e26)) (q (w 0x4841e589810e42 0x19426e838700a2 0x10a60d783a485bf 0x1a6423485911b29) (w 0x884158842906e2 0xb7c014802f044a 0x14403285cd06be 0x17a43b542df89ba))) (q (q (w 0x11a44038c7906fe 0x137409089811122 0x145a214c091100a 0x89415883a506e2) (w 0xd9c2148029005e 0x173416f880f035e 0x17403a81f300ca 0x1124294849d1132)) (q (w 0x222a03ac5330a56 0x1d43d088090b96 0x12fc260800d0a66 0x24aa006c05d093a) (w 0x169a03ac5c3155a 0x26641d441f3842a 0x2ee418a42df8d16 0x98a214c6290cb6)))) (q (q (q (w 0xc5c1bc837d0382 0x88228bc091062a 0x2264012802b0e92 0x1374028806501f2) (w 0x1740068899093a 0x1b560128bac8b9b 0x1c4e012802b0449 0x1c4c5e186b1024d)) (q (w 0x2e5407c8051019a 0x17403285cd1726 0x127426e8051001a 0x271c00640f99132) (w 0x173617980f905e6 0x1d0623284690c21 0x174215ac2b513c5 0x226425e84dd005a))) (q (q (w 0xbf22e8c065093a 0x25423a4c1c90682 0xbec17e82250712 0x8c23e9c029005e) (w 0x202e032823181ee 0x1d2422487d30a75 0x9a417e453b8982 0x9ac11247d38392)) (q (w 0x222603288ec90f3 0x226424e84dd00a2 0x159c2d7858492b3 0x2c0c4c049998786) (w 0x20724e3c3df0bea 0x266640d89c71332 0x1a6433184690e95 0x1c9c1e54aed8d2e))))) (q (q (q (q (w 0x26645d6caed1bda 0xbec0e381cf0392 0x1374032895905ca 0x13042248b930cda) (w 0x2a3a4ccc49d097e 0x278c3748c51948e 0x187c1718269051a 0xbec17e82250442)) (q (w 0x13044cc81cd0052 0x226424e84dd00a2 0x17407c880b1726 0x226424e84dd00a2) (w 0x17362e6880281f3 0x1a624ccc37f0751 0x3dc4764c6b8bfa 0xb944ac4cdd80a2))) (q (q (w 0x13040e783c705f6 0x17a42c34ced893a 0x271c43585670ed6 0x1940e381cd06fe) (w 0xf0c26e88990242 0x127425f84c10892 0x2444368ced10d2 0x88455689509a1b)) (q (w 0x343417d82e51932 0x144090806519da 0x1304224889909ba 0x2562556c49d097e) (w 0x173455680ef01ee 0x209207cc05d01f2 0x130422484dd175a 0x2ab65c9849d097e)))) (q (q (q (w 0x2e6e297833f1735 0x256417282f9155a 0x1940e681cf0392 0x12fc260844909ba) (w 0x31b44124aad893a 0xbf417282e30a76 0x1945c98aad05f6 0x112444c84dd00a2)) (q (w 0x2ab624e84bf0982 0x2eb62e388db1115 0x2a3c2c888db0699 0x278c35686e90e12) (w 0x894171828d0fa6 0xa417d82fd0442 0x226426e8051039a 0x21ca2c8c49d0982))) (q (q (w 0xbec17c81c91736 0xe1c2c8895905ca 0x12fc2608449155a 0x8c45d6849d09ba) (w 0x127426e805100ca 0x2a403347d39132 0x3e43e985cc955b 0x24fc3c740f980ba)) (q (w 0x280c23487348b9b 0x2e4c30f89510d26 0x1bac4488a8e8fa7 0x49c36686d10e0a) (w 0xac25e834b0a62 0x1942e98025005a 0x127426e80511726 0x1740068899019a)))))))) (q (q (q (q (q (q (q (w 0x22444c0400d81f2 0x199418f8696804b 0x14ac5c98d948ba7 0x215439246d18a62) (w 0x942e986d108d2 0x7244ac82e505f2 0x13740288065039a 0x14c429584c11132)) (q (w 0x127425f853319da 0x16444ac40259726 0x9417d82e50a76 0x1445c98065097e) (w 0x8c444c849d09ba 0x127426e805100ca 0x3e402e800d1132 0x96232855c801b))) (q (q (w 0xadc11182950c29 0xafc15b89e281f3 0x14ee22685e48463 0x164629b852f13d5) (w 0x88215ac2bd0569 0x278c15a828d0d6e 0x288a15ac065137a 0x107c47c42bd867e)) (q (w 0x2bec15a821e8c2b 0x1b0c26042b580ca 0x12c59d46c3897e 0x13c02382208da3) (w 0x33c2368c6d109c2 0x70418940398072 0x2e2440147258386 0x1d5a42ac8731032)))) (q (q (q (w 0x17a40f848f9826e 0x98e048826292b3 0x1daa45fc091117d 0x2444c8476b8122) (w 0x26be04889ae9323 0xd5a1adc09106b5 0x2444be43578122 0xd46048835092fb)) (q (w 0x26b2501c0911465 0x24449a49ad8122 0x288e0488ac6926b 0x2a1200ac0910029) (w 0x2444914a338122 0x2a160488b009247 0x7a00dc0910035 0x2445a5401f8122))) (q (q (w 0x2c060488c04958f 0x314a59dc0911781 0x24452c4b4b8122 0x2e6e0488c5e94b3) (w 0x2f42479c09111e5 0x2441414bad8122 0x266e048899a8507 0x35825e0c0911abd)) (q (w 0x86400640918122 0x1af613686bc801b 0x2f4603280cd11d9 0xe92602c12b0ead) (w 0x543ba4c538562 0x31b60a1831098bf 0x189a676c2c70c31 0xa4c47240d181a2))))) (q (q (q (q (w 0x19bc1394cf1852a 0x19be3568b6484e7 0x1a3422f8d7d0bdd 0x1743c64b6582fe) (w 0x20842154d0d801a 0x12f42fc80ed078a 0x17e624e8c11097e 0x317a596c1a51659)) (q (w 0xc1262fc01f0036 0x1f5a694c1c3037e 0x23cc1d247d78786 0x1d326afc8bf1a8b) (w 0x23ca6b0c015003e 0x35f61d783a906f2 0xd5451188f315c1 0x2740214ae19afa))) (q (q (w 0x19f61a1867c9aff 0x564359804b09c1 0x12740cd80ed196e 0x368e30f82f69b1f) (w 0x1be2668c5b119a1 0x1e6a6dcc33b0682 0x368c33c4d159a2a 0x370e2b185789b83)) (q (w 0x373640280f50f39 0x1a3404f80a10bdd 0x3cc6c74dd982fe 0x377e2eb857a9b1f) (w 0x5626f1c0ad017d 0x4dc48b4de980d6 0x3fc0858764826f 0x27c0b68262922f)))) (q (q (q (w 0x37c61ad817f02f2 0x145a6f9c1e513a5 0x37d618488ef03ba 0x37de1c2838304c5) (w 0x13026a2c16d1a89 0x12746c78cb7195a 0xf1c4bc881c9b1f 0x37e624e88cf0b6e)) (q (w 0x1374028880b1169 0x12fa6fdc899093a 0x34c26fec49d0ba2 0x22d4074855b032a) (w 0x38062a18b369bff 0x37fe44c81211bfd 0x37f20d3c1a1034d 0x172c3ef4dfb9bf6))) (q (q (w 0x380e0ee89d29bfb 0x381626e80511015 0xa0a703c27d0d1d 0x115420b4e0982d6) (w 0x41408b87629c17 0x383e01786c29c1b 0x3582708c9171a61 0x8bc20c4d618036)) (q (w 0x28aa116c3a5045a 0x8be0cd855b1b1e 0x98a6c7c2e90301 0x2102546c35b151a) (w 0x384e2db81810c72 0x30d22e8c5330ba1 0x574451808d0102 0x2264090810d035e)))))) (q (q (q (q (q (w 0x343ef800d1a1a 0x1e9a61ac00d0fc2 0x119421545cd8b9a 0x15742b68d11196e) (w 0x38561da814d01e6 0xe943b381951369 0x2c4103806700f6 0x23cc1318763117e)) (q (w 0xbac17681dd03c6 0x1e9c1b083030612 0x1e2c3c787910ba2 0x48461a80e91c2a) (w 0x127426e83dd1132 0x25e449f8a8680cf 0xd7c64b8559078e 0x24fc41240b1893a))) (q (q (w 0x4842e680b1040f 0x158c0e38a628163 0x1e745c48a151782 0x363c3c587a70f3e) (w 0x21f2175c35f1be6 0xd7624e8a8706ba 0x115467b82330829 0x2e2450a868d0bde)) (q (w 0x37cc21482eb06ba 0x48425a835f05d2 0x1d52119c3c31132 0x267408284190106) (w 0x8cc3c888251bf2 0x144405883c3001a 0xed425a864b09b2 0x226426e805107ba)))) (q (q (q (w 0x14a4260844916e2 0x127403384bf0a56 0x8b456540b1986a 0x203c1b3837f034a) (w 0x144461a80b10ff2 0x48425a864b09b2 0x2dc426e83dd1132 0x127403384c10786)) (q (w 0xce425d8a5c80cf 0x1e742eb8a791422 0x340a058c0e919ea 0x1974058422d8416) (w 0x8ce0b68d5e8163 0xbae1d282d502f2 0x23aa1aec93f10e5 0x78c3b288f301b2))) (q (q (w 0xdfc1748ae906c2 0x1f1c43988551232 0x31b2288c35d034a 0x164468945cd8412) (w 0x2c407989bd0e2e 0x226402883b5019a 0x137432e869308d2 0x3a41ae40b1893a)) (q (w 0x2c661a80670162 0x9cc313858d0369 0x1a4c2e98c81064a 0xecc50c41b58cba) (w 0x127426e869308d2 0xecc2348735036a 0x14bc26084dd0d26 0x197444b88b50a6e))))) (q (q (q (q (w 0x7e42e14273893a 0x30d4033851086bb 0x23ba058c0b104e6 0xc4418c820513da) (w 0x225c44c83710242 0x98a103c0e9040e 0x1d5410280d9066e 0x37dc04885cd0622)) (q (w 0x1ecc4e989fb03ba 0x4841b6893f05d2 0x81c13988251132 0x19c4018c350162) (w 0x2c60958e0880cf 0x69a103c66904c5 0x19c61a88990242 0x9ce0d787f8834f))) (q (q (w 0x19c1398dbd1a61 0x201a139c1a7186a 0x384c19bc3711256 0x1dd426e83dd026e) (w 0x2264090810b01fe 0x9cc61a8067093a 0x37f43fb4067834e 0x3402e8dfb0a66)) (q (w 0x69e00687eb1a1a 0x1d92139c2e915b1 0x1aca288c13d0286 0x22122e6c0ed01e6) (w 0x21566c785d1927e 0x2c2475c5fd0d29 0xdb46f940b1803a 0x34c24f6c875110a)))) (q (q (q (w 0x25ea50cc1210342 0x49c1ba86cf0b22 0xed45ca865d112e 0x226424e84dd00a2) (w 0x1b3e4998a2a824f 0x4340d38a191131 0x10ac0798cb69267 0x197405981270a5e)) (q (w 0x33425e84dd076a 0x49e44c849d0982 0x49a50ccd8f0f3d 0x127426e88db08d2) (w 0x17444248558824f 0x3a40908cf51b1e 0x69c44c849d0982 0x25ea2e8c067024e))) (q (q (w 0x1f4a4bdc0cd0976 0x36542c6862701a6 0x11a44bd88b50a5e 0x225c46d80b306ea) (w 0x1441da8b950cba 0x19c44c849d09ba 0x158c6a185f881a7 0x33d442a855907be)) (q (w 0x1440908bd1093a 0x137401684bb01d2 0xb41738899093a 0xed45ca81a7019a) (w 0x226424e84dd00a2 0x15662e880d300ce 0x291a2c6cd8f13d9 0xf7c3a585f98cc6))))))) (q (q (q (q (q (q (w 0x11241da83c70b1a 0x1ccc3a7824c8b1b 0xed45ca86b305ce 0x93624e84dd00a2) (w 0x127426e858d034d 0x22d4224824d0242 0x19c44c80d30ab2 0x21244e340d38ba2)) (q (w 0x34c00181231432 0x13741da8121034e 0x11244998899093a 0x34e2e88559116a) (w 0x56a0d3c83d11d9 0xf1c35d824d8336 0x16361c3864b0052 0xe1c17484290b1d))) (q (q (w 0x163e32588990242 0x163c091858d034d 0x17442ac88b501a6 0x137402883b51266) (w 0x34e0338899093a 0x191c6858a5f1ab9 0x200c68086ce834f 0x1fec0a58e13100e)) (q (w 0xf74090800d0fbe 0x130406684dd00a2 0x34c24e84bd1132 0x11342228b548ab3) (w 0x185447d824912f2 0x173417387330e9e 0x15643c78e1501e6 0x130425e8127019a)))) (q (q (q (w 0x1445ca80d30ff6 0x19c44c849d09ba 0x12ec6ff8802819b 0x201a093c00d0fbe) (w 0x4841ee8e131092 0x1f7c24e84dd1132 0x200c1cc80d3001a 0x201c1ef8127116a)) (q (w 0xf74090814b1c26 0x127426e889900a2 0x334069800d0fbe 0x8bc0cd8024819b) (w 0x200c012c49d09ba 0x34c066878f0ff6 0xbda033c0671132 0x182c1c840cd84de))) (q (q (w 0xcd46f680d38d2a 0x49e32e83430cee 0x8be6fb89c504c5 0x4da124ca031a89) (w 0x101c1c842e786e2 0x11161a185de8733 0x101c2acc5fd0c25 0x3dc4de85908b1b)) (q (w 0x163e26084bd01de 0x1c540da844506ed 0x164438287350dbe 0x197405984bb0a5e) (w 0x236c234858f0532 0x127439b84dd00a2 0x3bc07b8d5a8167 0x259425f8d170ba6))))) (q (q (q (q (w 0x236c02882990166 0x225c39b889909ba 0x19c006849d0cba 0x70c0c087ce8167) (w 0x3d40778cdc836b 0x1cdc44c84c109ba 0xbf2222c067093a 0x1b0c0ad802f0716)) (q (w 0x12745a181231932 0x14422484bb0766 0x30343a088fa8b1f 0x2074685881b078e) (w 0xecc03387910246 0x127426e805107ba 0x70456545919132 0x10ac1498b488ba3))) (q (q (w 0x24ac1ef85c3148e 0x112425d83b30b22 0x164624e84dd088a 0x1a622efc55d10d5) (w 0x1235dcded14c2 0xecc39a86bb0682 0x4dc70846bb8892 0x14ac57683710342)) (q (w 0x1441ef86ba8d9f 0xe2c10585de8d77 0x187c1b882f90622 0x119423486930d32) (w 0x2e5436786bb1b2a 0x52c22484bb0766 0x24d22efc0510242 0x31846a886cf8706)))) (q (q (q (w 0xb9c3b047d3826e 0x11a408580ff0d32 0x14ac0d78d951a62 0xf74709881d10d6) (w 0x137402885df00ea 0x19c24e88990242 0x111422483b30166 0x1e6c2c78aec85cf)) (q (w 0x122c7c4490766 0x11a42ae86990716 0x1635d8d9508ca 0x2e542c7852b004a) (w 0x137402884490766 0x21aa012c899093a 0x163e0908e1300ea 0xeb41d28a230d39))) (q (q (w 0x6541b882b11282 0x11a42ae86990c2e 0x1d46ca81b508ca 0x942c7852b0b22) (w 0x11241d980b30c96 0x137402883dd0242 0xb9c0338899093a 0x2e540024025888a)) (q (w 0x14429584490766 0x31647028898800b 0x19c012849d097e 0x2ce40584be804b) (w 0x6d617c826d03b1 0x1a6430b837118a5 0x1d46ca846508d2 0x143f081af06ce)))))) (q (q (q (q (q (w 0x14c429584450fee 0x34343f1805d0a66 0x226426e80510242 0x94033849d0fd6) (w 0x17403380b3001a 0x226424e84dd00a2 0x280a002cb93004a 0x366be89ad059e)) (q (w 0x960df89870f5d 0x303a02ec1331321 0xc0c4fe83571bee 0x2112033c2e90c86) (w 0x1692059c143027a 0xf0c20b42e794be 0x11962b28042888b 0x6540cd8d310f49))) (q (q (w 0x21c413980b317d2 0x3a4139c93f111e 0x36f44c8458f800a 0x942c785918c86) (w 0x11b4406458f81d2 0xaac52f45df800a 0x6046bd83110d77 0x13720c0c20b1c26)) (q (w 0x20f624e88991c2a 0x163c40185df0f1e 0x7746de85168b1f 0xba41af830911de) (w 0x942c880e91046 0x6bc152459181d2 0xa64138866e854b 0x203c34d8d2c8bbf)))) (q (q (q (w 0x1e3c41e88029093 0x20343fc80e9054a 0x163e002858f0b22 0x9ca2c8c19b17d1) (w 0xd5c7014273800a 0xc4442ac3851bee 0x45c42282090166 0x143ec8273020a)) (q (w 0x96012806684e7 0x21541894067821a 0x190c1748357040a 0x642c8876491db) (w 0xdb4476878b0fba 0x3292477c117020a 0x8a420b8511090a 0x2ea41de83130456))) (q (q (w 0x8a632181431bee 0x81a115c1dd05d2 0xefc189863d040a 0x50c6fb83c10eae) (w 0x2fac0ee822b040f 0x41408b88ef13a6 0x19c32182e9004a 0x70442a406784e6)) (q (w 0xba40338ad5062e 0x2ca033c2730c86 0x8ae002835f112a 0x22fa139c2e91be9) (w 0xc44180885583ba 0x4144228209062e 0xd7c44a822b04e6 0xba400287d91046))))) (q (q (q (q (w 0xba411482068457 0x23b44e981dd0c86 0x1eca103c117020a 0x21543aa422997de) (w 0xc5c1ab820913a6 0x8a41038ad5154a 0x190c0128105022e 0x9603382e90456)) (q (w 0x16d445486bb1081 0x190c18b86390622 0x81e1b8892a80cf 0x944068067066d) (w 0x8a66de8311000a 0x2422115c50f1905 0xdcc298899b04ca 0x156c2b6837106ea))) (q (q (w 0x1e3c401819b1256 0x166432b88f507be 0x190c3d787fb0b7e 0x36f40fc8a67100e) (w 0x8a41058005101a 0x27044244229804a 0x8a43fc849d1006 0x142c78025101a)) (q (w 0x8a60f08a04804b 0x2d4a139c3c50e95 0x17d4539407b80f6 0xcde2f482628603) (w 0x8321e2ca0504c5 0x2a5c1e2420d8b6e 0x8fc14d836d19fe 0xd5c18443c58476)))) (q (q (q (w 0x25241e2458f821a 0x99c30943c583ca 0x836041820c8d77 0x369a3a5c2d700f5) (w 0x4143b248498bba 0x22561b387f890ab 0x23b630c84670c25 0x15621ccc3750731)) (q (w 0x4c460248ef8572 0x19e10580669267 0x16f40f383d70b11 0x79c1eb846512f3) (w 0x25ee0178af888cb 0x359a4cdcdf71335 0x67461949c586ea 0x27b61c3869e938f))) (q (q (w 0x1d5a50cc1a10455 0xe9252ec13d0286 0x266c4a082d51406 0xbac0c2817894c7) (w 0xe84119817a830b 0x11ec20a423385aa 0x14dc297890885d7 0x280c1028d7894e7)) (q (w 0xdc11943a18742 0x14a41d08185074a 0xdfc3e38675034a 0x25e443440378a22) (w 0x144401b85d50bae 0x21c440c865d0b7e 0x130201bc9ed000a 0x366418842338ae2))))))))) (q (q (q (q (q (q (q (q (w 0x6941bf8a628743 0x21c43e388190ae3 0xde4f68005006e 0x1401b88bd111d) (w 0xb6c59f403793da 0x34c407484be94c7 0x223c29981af093a 0x27b441180370f4a)) (q (w 0x3162543cdbd000a 0x2a1c24e888f0a66 0x2a1e01b8005004a 0x1e4444c81211431) (w 0x2a1c012849d18b2 0xdc4f688250a66 0x1244531876693db 0x156c6528195090a))) (q (q (w 0x2464099813d0ec6 0x3a41524a198a66 0x2a1c4f6849d097e 0x1e7a152c0370a66) (w 0x2a5e32e8a63948e 0x27b450c82a500ce 0x1e9a152c037150e 0x8aa50cc2a50266)) (q (w 0xa943d38a19035e 0x30ca115ca8713da 0x36f42b842a58332 0x27b41158a0d0fba) (w 0xde0128037150e 0x155a115c00510e1 0x239c11545719236 0x94002888f1046)))) (q (q (q (w 0x27b616583969237 0xc6a50cc5d51825 0x1f644d74a87870a 0x1e142488ca495b3) (w 0xdc4388ad905b6 0x246e48d8005111e 0x34b20bbc16f02ed 0x8f201bc91b006e)) (q (w 0x246e1058841080a 0x35b2006c1a50019 0xc4256cc3e107be 0x82c6c581a70556) (w 0x3fc3e9884495d3 0x4cc0d08d310872 0x2bb605780c68fa7 0xbe417d834103b1))) (q (q (w 0x130413984be9687 0xb5c168826284e7 0x1bec2b68b209693 0x7625a9c3410716) (w 0x339c25f4b559baa 0xf1c4dc4bc18982 0x26e624e84c1097e 0x12fc1e38cb71119)) (q (w 0x107c07a849d0982 0x19b407a889904e6 0x223624e8025006e 0x1abc1cf8ded0d2d) (w 0x3d424e84c1078e 0x2fae33181250246 0x2fbe37c8ded18d5 0x9444c8beb1119))))) (q (q (q (q (w 0x30165238882911b 0x66c50e80f51371 0x92404886aa981b 0xe944a082d511e6) (w 0x552048c37f034a 0x1a92124c0f50336 0x48c64c46a585b6 0x210c0ad8c0f824a)) (q (w 0x208c1b380909867 0xdc44c812115fe 0x30ba048c0050fb2 0x81c09b4c2f8596) (w 0x3fc422800f1106 0x9417984391a62 0x4840d080050ad6 0x3e00287a51132))) (q (q (w 0x3c43d85bd0fa5 0x2232007c0050f4a 0x4de002800f1086 0x3d40cd8c0d02a9) (w 0x4dc0128843040f 0xbf209bc00f000a 0x30ca21ccaf91c1e 0x127425f84c10a62)) (q (w 0x8ac124819b01ea 0x940078005026e 0x4de136895a801f 0x694570422b863e) (w 0x24400788230fb2 0x1652048c037000a 0x158418b824983f2 0x7842fa8a050c72)))) (q (q (q (w 0x484033899b10d6 0x223443485bb1132 0x22f4321846d0f36 0xdc41787c70cda) (w 0x6744da47d38122 0x2b862368090911b 0x5ea606c46d0f21 0x12543b18d6f02d6)) (q (w 0x1ec11f80c903be 0x68c04a809f05ae 0x16fc1b7888d0ece 0xdc570878b1336) (w 0x226409087d30122 0xdc048869b181a 0x130465686c280f7 0x48c092849d040e))) (q (q (w 0x1ec07a819b02aa 0x9439b80250fa6 0x19c03a881c80f7 0xdc34d88990242) (w 0x39a01bc09100f6 0x34b4048407b8c5e 0xf8452047d3806e 0xd6c345499b824a)) (q (w 0xde01b8d2c9483 0x1672570c54b1c01 0x14c425f4c0d97aa 0xea414e89229867) (w 0x21ac62d8868986b 0x320e2d989b698c3 0x143c6474c978f3e 0x13741f0880a991f)))))) (q (q (q (q (q (w 0x187c5234c999132 0x26b661a89ac994b 0x30d626f812100e9 0x337664b8cad893a) (w 0x190c673c50f0ca9 0x36cc3c84cdd99ba 0x30d440e4cdd99ba 0x1a6c3c8849d0f7a)) (q (w 0x6644e44cdd99ba 0x3116622868a9393 0x33d634d85b30ca5 0x1b0a17fc19905fd) (w 0x33de07a849d16fa 0x30d43e78a590efd 0x1a6c66e849d1976 0x1ba41184cf599ea))) (q (q (w 0x8c267fca8f044a 0x340611289ff05c6 0x27fa686c33905f9 0x4841bf831505c2) (w 0xeb41aa8a849a27 0xdfc0d583559466 0x1dec0398156875b 0x21a40e78d13075a)) (q (w 0x194c07a85b90f8e 0xe9a519c7eb0d36 0x1a6c32988030b72 0x337401b8cf51466) (w 0x12745a043a78c86 0x10a631a84289467 0x26e42fd84870c21 0x1a324dcc89901ea)))) (q (q (q (w 0x14a44dc85d51a1a 0x2264090842918b2 0x12743f08811039e 0xe9c66e80f5006e) (w 0x1ba430f8c509373 0x2dda5a0cd0113fe 0x14c46078b41039a 0x49407a84bf0982)) (q (w 0x204424e88990246 0xdc66e87e11372 0x252c3db4037874e 0xdc40c494b85fa) (w 0x265c3aa4037874e 0x206c534881d042a 0x7e44e98a4b03d6 0x2b5418b8df706da))) (q (q (w 0x1ecc44c812105d2 0x190c1d380370ff2 0xeb465d8780806f 0x1a6c3ea8ce70f42) (w 0xdc4368037103e 0x2a2413140378c86 0x181c23e822e874f 0x26e6287878c875b)) (q (w 0x2662544c27d03e1 0x2346e249998352 0x85417888451683 0x4cc3238311062a) (w 0x6bc002888306fe 0x2dde00280370f4a 0x1612607c08102b9 0x21124acc58112b2))))) (q (q (q (q (w 0x7bc2c24c518102 0x79c6684c5987ae 0x32b45bb4cdd87ae 0x6a40998ab096ef) (w 0x2c6433480fa9563 0x2cac3db4ce79976 0xa840054b2b897e 0xb9e17385a699eb)) (q (w 0x340a680c0af0181 0xba41058a15117e 0x344e170830e942b 0x191c18d8211074d) (w 0x20c424a80aa874f 0x5fc0b7816b0142 0x339c1d24d1782f2 0x21c45bb81a506fe))) (q (q (w 0xdec5864b77806e 0x2dde1b38b76961b 0x1b0a673c61b148d 0x1c92696c73705ca) (w 0x145bb4d3186fe 0x262e1e7898a96ef 0xdc5bb80051045 0x2dde39c868a806f)) (q (w 0x354a1d3cdf7074d 0x2346284d438c8e 0x3ee07d826298a3 0x329a5bbc19b16ed) (w 0xb9417d4d4581d2 0x2cae24e8b2a9aa3 0x354e1d182750b05 0x356e33385430d19)))) (q (q (q (w 0x1a5c349837314c1 0x357e3a488289abb 0x137447d80531305 0x329a6b6c065058e) (w 0x36cc3cf4d6f8266 0x35f624a80c09af7 0x2cae0e78d0d1655 0x3036318865b1819)) (q (w 0xb1c6b6848718f9 0x30414f82dc98fb 0x27c680429f8192 0x68c47e82630c0e) (w 0x34366fb876a9a03 0x15e2244c4890ab9 0x2e4c10383b30772 0x2b1c08f43b9839e))) (q (q (w 0xa1c0bd80d902de 0x35b60d185ed04f6 0x68c6ec868d1a1a 0xee44198cf69b33) (w 0x66c0aa8123024a 0x60c0bd43b9806e 0x10bc22f84550062 0x35b40a1813d0bde)) (q (w 0x12d46ba8dd91b32 0x30340d1878b0a52 0x24bc19c888d0ece 0x1ef42d98037116a) (w 0x329417d40318772 0x3fc3b0445f839e 0x143c0b08a7f19d6 0x1e7c0d081330bdf))))))) (q (q (q (q (q (q (w 0xc61dc803108be 0x24c22fc13302c9 0x22343be8c0d8342 0xee4018879d0a1e) (w 0x65c0ad4031806e 0x2fac13943b980e6 0x32dc45a874f0c2a 0x21b4417866d1132)) (q (w 0x127401b82c71766 0x1ef461a886a84e7 0xc443482730f36 0x6845674031893a) (w 0x127440584de84e7 0x326463e461581ea 0x3d407780f7093a 0x345446482728e9f))) (q (q (w 0x3d407480370e9e 0x22346b7877c916b 0x22d44348dcd0a1e 0xc601b803101d2) (w 0x1fb43f187f1040d 0x308a103c0370fd6 0x81c3c689b9111a 0xc601880370fd6)) (q (w 0x3ea103c669066d 0x3ee34685e91bee 0x17cc2fa8c570f3d 0x22d602884dc866f) (w 0x1c7a464ccd50f19 0x1c7e163839516fa 0x10e2567c1251131 0x2fae2b5849d105e)))) (q (q (q (w 0x137a611c3e109b9 0x127430a8c7d916a 0xd045c9871e9933 0x2b3c0aa83970246) (w 0x1c7e16387370336 0xcec39b837516a5 0xcdc34c4b53806e 0xcdc1ba8d5e866f)) (q (w 0x31f439b871f0f42 0x33543d0833716a6 0xcde01b871f093a 0x310c4a8834105f1) (w 0x310c5a984389887 0x55429881250246 0x12740cd80090ada 0x1fc44648737006e))) (q (q (w 0x256219bc56b066e 0x130436183c30046 0x2b3c417856b093a 0x17d4124831a8873) (w 0x3ec4358511070a 0x15842b385290046 0x12fc36186310c72 0x1f1c24e83390872)) (q (w 0x15ac4178227159e 0x1e6c567822717d6 0x89e2dc864319aa 0x89a124c4470f91) (w 0xc60188c99066e 0x28aa113c06d02b1 0x14a465b8c450bf6 0xce40aa855b1766))))) (q (q (q (q (w 0xdc163819b072e 0x2c441328d0c866f 0x10e640487af0cda 0x2c44361c2710c25) (w 0xdcc1ba843914ce 0x5540908395072e 0xb1c404866d0336 0x1dba21cc803006e)) (q (w 0x1e3c47a888d181a 0x10e640180370872 0x23d44468d6f0edd 0x10e4074883d0f1e) (w 0x1f7c40180371012 0x245410140318062 0x1a2c103868e8873 0x844543420786b6))) (q (q (w 0x17a47038a049193 0x98c1778192950f 0xae46dc41939bee 0x125c0508460959f) (w 0x2fae2f383cf0a96 0x3432606c1c905ed 0x28cc621c567150e 0xe1c35087d90266)) (q (w 0x1c7c3d285af006e 0xe1c3508b2b10f6 0x2d4c6af471f806e 0x220c611892b06ea) (w 0x210c443849d0e3e 0x20343fa8871006e 0x42c500471f8062 0x5ec0b5811e9403)))) (q (q (q (w 0x28140f6827f02fe 0xe2c2ad4a3386de 0x17a467185809657 0x169c2d18211075a) (w 0x4cc6218bcf07d6 0x16bc2b387d90c8e 0x3d43d280e90342 0x1d3c43d83870d42)) (q (w 0xdc40687f50e3e 0x308c30a43ad8062 0x1c7c24e83ad1106 0xc44388031101a) (w 0x185632388c8875b 0x149607285250965 0x34e238fc10f19f5 0x1404516474f85d2))) (q (q (w 0x28b61748d809193 0x2fb25a9c449172d 0x19435b4b978c8a 0x23ee1da88fa8d6f) (w 0x1192405c0f51015 0x34a44c84465811e 0x26061d989809323 0x246a5e7c3b51b29)) (q (w 0x1714424491b8b6e 0xe3e2e2838e9093 0xa0a56cc3b515b1 0xed45d542838342) (w 0x6160d28184876b 0x29925d5c1a31a2d 0x68c3a54a4d949a 0x2c607f80b08e97)))))) (q (q (q (q (q (w 0x2f7207dc35b01f5 0x156c62b85291802 0x274c34c84290be6 0x484554837106da) (w 0x299601b819b02aa 0x383410a8143062d 0x172c1748643127e 0x85442a4a6594ca)) (q (w 0x292c1818511062e 0x2994174864306da 0x10a431e48558062 0x2f741408d5b0966) (w 0xdb44e984d90ad2 0xc5c10b84b5002e 0x29963218aa505d2 0x274c53281eb1bed))) (q (q (w 0xc5c56a81c106da 0x190c0cd81550242 0x1e7a532c03705d2 0x29965328cad0b96) (w 0x14444e98af3062d 0xb1c174899d06da 0x215401b8a650c86 0x85462648558062)) (q (w 0x7ac3f68a690fde 0xdb40fc8df713a6 0x4844c8831715aa 0xba43f5819b02aa) (w 0x299601b87ab0c86 0x21545328dfd0f19 0x374a42ac03105e6 0x2e4c3e94a658572)))) (q (q (q (w 0x19a4114826297db 0x92114c0fb0c62 0x1e843e94c019012 0x21565f688548fa7) (w 0x4cc675891702c1 0xed459a49178342 0x1a240de83ae876b 0x18a431a831a837b)) (q (w 0xdc00783ac875f 0x156a5f6c855110e 0x98c14d83af17b6 0x6240b5816d0156) (w 0x2fac4188495015e 0x9945d281a30fb2 0xdc418f83751622 0xe541cb878510f6))) (q (q (w 0x1a841638cbb066e 0x1e940cd81550242 0xe1c42188870cda 0x21544388bed05e6) (w 0x172c5f64337806e 0xcdc00787f4974b 0x215401b8887174a 0x17ec2fa88fa801f)) (q (w 0x37dc54e822e806f 0xcde3578782845f 0xbea3c1c3f31559 0x3a449f4855839a) (w 0xc60188a9d801e 0x2e961eb85b90831 0x221c007883d0f49 0x2f6c2e583ac97b7))))) (q (q (q (q (w 0x35f2018c03110e2 0x98445543ad815e 0x2f6e60080309157 0x3c5ed80f50fa5) (w 0xbbc5a4400f8062 0xc23e9c313047a 0x3e54e800f08da 0x3c44380910061)) (q (w 0xc65c9883c801f 0x169a236c38b13bd 0x14007483d9242 0x18ac31c8314801f) (w 0xc6c1b8869893bf 0x169c49d86390be6 0x137426f83dd0242 0x1b5c1314a9d8c8e))) (q (q (w 0x18c434546d786da 0x69e15581a69693 0x252a5edc35b0d19 0x1f9c39c894b839e) (w 0x66c007884f0ffe 0x20342a4894a97db 0x2fb44c687f510f6 0x18546804bed8c8e)) (q (w 0x18c431a86690b3a 0x1ddc39c89cd1b32 0x56c1dc833900d2 0x215c3ff87e7125e) (w 0x27360cd800f109e 0xd045e18ded1ba5 0x14f42ad4c018676 0x1cfc3578421084e)))) (q (q (q (w 0x56c600806d00e2 0x73c6a8892f1726 0x10860cd800f0cda 0x1abc213c7491bd9) (w 0x1c40368d511ba6 0x308e09181549803 0x37b45f7833b0721 0x1c460081c90d5e)) (q (w 0x66c61182c700da 0xcec1a08bee9803 0x3006600815a97df 0x66c210883310ee) (w 0x347c28a84dc9067 0x137a621c7310e6a 0x310c28a8c7d824a 0x269c3504c998e6a))) (q (q (w 0x121c64c49a7870e 0x2fb44d389cc9933 0x1eac41987ae934f 0x37b41ca4833934e) (w 0x20bc4e6c6af134f 0x24bc1a082c710da 0x35440ad806d00e2 0x17f461b4bed839e)) (q (w 0xd041c589f50d32 0x129401b4cf78676 0xbf2680cd2519f7 0x8940e7806d19ee) (w 0x162c43681cf058e 0x1fac401886917da 0x108443d48339066 0x16cc3fa44218b66)))))))) (q (q (q (q (q (q (w 0x16cc40644218842 0x16cc43844218842 0x80a210c8330842 0x2fb611288338092) (w 0xdd437886e713ea 0x24bc19d8341072a 0x20ca67bc2c7039e 0x1a6414a86f10dce)) (q (w 0xcec1a0838b13ea 0x24bc11287a10b16 0x73c3d0858b19ee 0x1e3c3c6879d058e) (w 0xf460c44218842 0x16044ac82810d06 0x1a0e1e98973131a 0x1a0c41388531801))) (q (q (w 0x16b431f8567001e 0x66c6004c198336 0x159c341884c99ef 0x3c60c85ad0c7e) (w 0x221c67b4c198842 0x18ec1874cf79086 0x306467b88709a2f 0x14fc2a28d609833)) (q (w 0x18fc2d6868299ef 0x30643fa87e71a3f 0x30662108567001e 0x30644068d1f0ffd) (w 0x30662108567001e 0x30643d28d1f0f2d 0x108600784210ace 0x306640a869b136d)))) (q (q (q (w 0x144c1f583cd166d 0x12144ee841b083a 0x1b403886b30aba 0x207c408815b00d2) (w 0x14242d981cf1aa2 0x2cdc33389b28a27 0xfac1ea83cd0eaa 0x33c20d841d07e6)) (q (w 0x73c2848617090a 0x17cc31f898d0d36 0x267a408c5b30b3a 0x169c4d98c7307e6) (w 0x2cdc10886670956 0x142423a849711fa 0x18fc2d9898d0d36 0x41c256892c933f))) (q (q (w 0xac459f87da9367 0x1dc42ce8811133e 0x26cc2a481951976 0x18fc2d9898d0d36) (w 0x1f455647db8a12 0x8541f982569023 0x18dc639875504af 0x144c2a489b30fb6)) (q (w 0x1a6c65d87710a12 0x16cc0078c19131a 0x1a6c40d87f90c7e 0x3c2d98c19131a) (w 0x2132289c63f0842 0x22f431f85b3131a 0x1084007866d0a26 0x1f8434d8c828a27))))) (q (q (q (q (w 0x16b43418c188fb7 0x3c3ed85130ace 0x3232289c63f0842 0x1a6c64b47db8a92) (w 0x10842c585130f22 0x267e3348b188a27 0x2774646c4a309b9 0x1b403886b311f6)) (q (w 0x15740ad84871846 0x1fd42c58843110e 0x1e0a64bc5130f4a 0x41c0598845042a) (w 0x267c5d547838232 0x267e1b387851bb2 0x4640838b170f05 0x215c2a48785133e))) (q (q (w 0xf45594783801e 0x16bc1e9897312b2 0x135a4cfc5670a92 0x267c3c14b17807a) (w 0x32ec64b819506ce 0x208c3d2800f10ae 0x248a210c5130842 0xd9c3c1c3ab05a6)) (q (w 0x325e19c87829757 0x1086289842110e1 0xbf2289cbc3134d 0x2dda68fc397043a) (w 0xdc409083150c6a 0xe5c19c8dd302aa 0x1a1a5bbc647058e 0x14a4214868b050a)))) (q (q (q (w 0x5540908d0d0012 0x2a1a5bbcb770f56 0x206c68685670b5e 0x1ecc0aa81211296) (w 0x1acc4ee4a878ff2 0x23ec26e83b70946 0xede5c9855d090e 0x56c0aa80710246)) (q (w 0xbf2694c58b07fe 0x1db401381ab192e 0x11c2948491076e 0x56c0aa855b0aba) (w 0x1f7c3f0837f1846 0x2ddc2c58d290f56 0x8441c281b896ef 0x15244a5881b040e))) (q (q (w 0x3c40a87f90f66 0x15243a94c978336 0x34e600e80130032 0xd561bf83550eed) (w 0x356e0078d390a92 0x36ea1aac7bf06a9 0x1a2c15082110c6a 0xd9c5a483ab1246)) (q (w 0xd9c4cf87ca9abf 0xd546af87af1296 0x325c6ad800f06fe 0x2eaa1aac199032a) (w 0x1f843b6837f0a92 0x3c1aa87ab0fce 0x2ddc0cc819b032a 0x2dde32586a086ab)))))) (q (q (q (q (q (w 0x2eae0e181c1062d 0x325e2108b7706a9 0x347c6dc82b3134d 0x15724d3c7490d5e) (w 0x2f9c3494d5b8486 0xbec2e9861f12a2 0x310c013871b05fa 0x15740238487076e)) (q (w 0x56c0aa855b1a22 0x1f8c3f887df1846 0x162c64b83871a52 0xd6c68b84d497cf) (w 0x27408c817f07aa 0x345e54280c4992f 0x624242816d02e6 0x1ddc67c80af0aae))) (q (q (w 0x152469c854b0a86 0x1daa0b9c00f0a52 0x213c2b385af1466 0x33fa519c7ff039e) (w 0x28cc67fc2fd0ba6 0x5441ff88530ffe 0x162c1bf812102e6 0x6641aa8b77001e)) (q (w 0x28ce2108be7032a 0x155c2b884a313b9 0x8c42e988288ae3 0x155429d861901f2) (w 0x26f439687590ae2 0x2e4c35386a30d66 0x7340e78c7b01f3 0x19b45c98cff0392)))) (q (q (q (w 0xfcc408453b8b16 0x112429e4811842a 0x137431084a30aea 0x3c3368611006e) (w 0x14f401b8c8c9a53 0x34a42ea85d918f2 0x1cb43a385710aaa 0x19b435386a30d66)) (q (w 0x1dd42b8c023001e 0x1dbc4cf8811100a 0x65429d88090ff6 0xc6a29dca1b0b16) (w 0x14ec5194d2985c2 0x484091815102e6 0xdfc1ff8199032a 0xd545f38b7706ce))) (q (q (w 0x340427141738842 0x11a447d435589be 0x137c2718d25094a 0xdc692453b8b16) (w 0x1c429d4a3389c6 0x5ce1ff817302ae 0x7240e681cf01f1 0x19b4091815119fe)) (q (w 0x34940388cfa81f3 0x3e40ab84df09c6 0x1fb42b8874c81f3 0x6542c5899f1022) (w 0x286c2a487f10fc6 0x48c092800f0fce 0xd9c0cc876d0242 0xcda29dc19b0fc2))))) (q (q (w 0xbe42fe831f004e 0x12c252889d05f6 0x137c27188ad1a4a 0x1fc43ef853b02ae) (w 0x5ce5f381730fc6 0x1a2c34382851a19 0x156c29486a10f16 0x1d8a19bc64b0852)) (q (w 0x286c0bf81191022 0x1d9c04f854906de 0xcdc0ca819d1a1a 0x1e4400787970f16) (w 0x66f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(4,53332488495129),(5,1071984270167023791),(6,140750441750690),(7,16979255381),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,761166616981053492),(24,436896998315204629),(27,499938592508919812),(28,98967322140813),(46,1107985025008345236),(49,1121518367436087431),(50,548888),(51,136904701190294),(58,1228903),(60,972861642084851847),(61,9113637413006729183379),(72,1116985623434682453),(77,8412530502476195242009),(82,968366839355875478),(85,9150521906049252991096),(88,999920074293977235),(89,136349576364152),(93,436871705521168396),(101,115458788458643),(102,490925348289396781),(103,75319768064036),(104,549493036112060435),(105,549499082285498428),(111,436884902143926289),(124,2821188564287322860723524491097578457561989126),(125,9335178527112722497698),(132,7859128219301800099880),(147,1819522976048488501),(155,37480611406061045989883941),(180,8389492828),(184,122058341245070),(185,5132021612429883136213212754812948),(187,990912325283381388),(192,15503532182),(193,62870046276205269243494536),(194,66498041368786706046836884),(201,1121491976270921881),(211,1076487319904051369),(218,722987208043732520057752944644),(219,224307217989731),(220,127006345052247),(221,213861857525859),(222,633901773896604295776607633568),(236,10773348923201055662084),(237,10773348927599370608644),(244,12148121733),(248,810742502202318980),(249,9076843046387410583687),(250,1026919682362613892),(251,1026919682631049348),(255,1324083581899038726),(256,1324114368627277863),(257,1324114368627269638),(259,9445872502353861918882),(262,127004935749767),(267,1035923583082487942),(269,59380540940329),(275,184665178586136583),(276,76473118411320769157341346),(277,37480611406062145702838309),(278,127006345150633),(279,8191129076934129139857),(280,1783483730447704105),(281,3726688205987186515988),(289,436896998047211552),(290,436884902009765913),(292,307042076661112990063823175724),(293,563017030140862524),(294,436884899660726280),(295,1806001728584532012),(299,15503335559),(302,20771337609745775615891122542405337132),(303,9298289542015040790696),(304,67627347927078),(305,102266259734690),(313,14496768148),(321,67103500285672163697148052),(324,66800715545551981398753420),(335,515041091128496350622567727240),(338,53332488167441),(340,7969952820925654245509),(343,1071953480082833553),(346,17614360175953655691944139750933315588),(350,68723436593188),(352,292766964148019217),(367,9445872497404247769248),(371,9076843046387410387110),(373,7969930302377627345032),(383,436871705521192977),(384,8255234118),(390,4612122914324513988628),(391,15503605935),(392,12752044182),(396,135252682383510),(400,4612176961917619044372),(401,56631425884201),(405,7181180969),(409,1108009767241474203),(410,68727664451629),(411,5132021616056070290252737129668632),(421,53332421550148),(423,1117010915222388856),(424,869298644079460514),(426,47830232252420),(427,103915996954786),(428,1777731),(429,139100905914530),(430,1368167),(436,15369412781),(455,32946955232168386186657838),(460,67074571862063),(463,454899300049461268),(464,91269532459111),(465,71335183677961894102401192),(467,75566386968450975256559766),(470,932333093527847048),(471,138001461330070),(472,80273342496835),(474,17614360282430403414693029087583477799),(475,30831187460354104583307268),(476,292756517445337105),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(482,9335097462316812542088),(484,1459212463857246212),(485,1459221259950268420),(488,972890232742617221),(493,1026937276964839556),(497,1468229559387799623),(498,1468220762757849094),(499,1468229558850871302),(508,1035945575865442438),(511,391835709247488007),(515,8187682863),(528,626467481986069718777570451476),(531,122105418783589787022729236),(532,2056342),(533,15053020595190753755202),(535,923326993851793540),(537,549493036447842323),(538,932334193106534532),(540,30830043577577798159613956),(541,986377388634980484),(542,56631426015279),(543,119860593524899),(546,1044949476047913029),(557,7969930302377627287687),(559,118757994471560),(562,1135033011521355909),(565,495443793135919174),(566,4538191810746502094868),(567,1139547611433074881),(580,53331615809553),(583,436899746557460497),(595,14351972260597132320786),(601,981902380739747986),(614,1139529467276443853),(633,999917878962077846),(636,972894631594459269),(648,10134519904),(649,122105418783587037639680032),(651,1107991623152009366),(657,122609909481627),(658,117661972979867),(681,319781964573900807),(684,7248150575),(690,16913375373),(692,15436906723),(694,53332421550112),(695,4501496501875354517541),(710,8188166191),(711,815247201072857241),(712,563003285440045081),(718,9187550532977523703905),(719,999903581149773966),(720,131404995559591),(724,1071984270166909094),(737,843814),(740,722987208006830026910370938884),(741,16980025497),(742,15089819494548301324294),(743,815249400095998013),(744,12953346198),(745,499771),(751,274855635860936928313903366196),(752,68726255394893),(754,13429788191944442740780),(759,9187514464592851026022),(760,138554371571884),(764,843867),(770,16040902862),(771,16040706222),(775,35738289143849),(778,127005539819670),(806,1062975421309026341),(807,810742502202318997),(810,1139547611432943809),(821,138555311210682),(823,32038895677780574549164076),(829,68726725247036),(830,563009333223759925),(833,5132066198220934963634023593050280),(849,1751936540138848260),(850,869298093518225553),(851,1769950938648330244),(852,990895282853150867),(853,1126004373065261210),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,563005485268770884),(859,885524789128048197636),(860,3318025),(861,60480387653669),(862,727939572958922749751106805766),(863,3186959),(865,60477233561645),(866,127008022667411),(867,25389877416323669033009156),(868,3350805),(869,1121518367436087446),(871,12819243173),(872,391858250309730311),(873,6912868400),(874,22542538678277),(875,77380587498728999716487330),(879,3252517),(881,3350821),(882,3186983),(884,3252519),(885,3285287),(887,3350823),(888,1769972931565568044),(889,1787960941393371154),(890,238708374114467845),(891,441403896880578610),(892,1819512527466643500),(893,1842030525603495980),(896,3350833),(897,14352044320389790793794),(898,14499618272979467206722),(899,14794766178158820032578),(901,12148047933),(904,3350845),(905,26391030702085),(910,3350847),(911,84122639843412),(913,3252549),(914,16510337187),(915,3318085),(917,3187015),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,5704802357),(924,14831853600),(925,125908847091925),(926,3318097),(927,3318109),(928,7248404551),(929,116010624778388),(930,80273342496875),(932,292763115857453076),(933,95119098388615),(934,756685010740740136),(935,117110136447109),(936,1026900988382969956),(937,954843394345042004),(938,864771401797632064),(939,1134987379439861884),(943,963850593599782998),(944,1035908187637710950),(945,684627416702812184),(946,80273342496864),(948,125908376821907),(949,127006345101462),(953,53332018831392),(954,810728206269186100),(961,5192923322692747408753945948192913),(964,16711999703),(969,563017030409134125),(970,69521204589670400624230553),(977,17614238568165740802326436309092384812),(980,1040449725516685462),(982,9224493560170953719986),(984,125908511531156),(986,139102651064468),(987,486444288650321940),(989,1031448572636463213),(990,16711999641),(992,68726255427661),(994,972895730300928153),(996,307042076661112988414421516332),(998,1031445275242807444),(1000,68726255132717),(1001,609136624036468691359495233672),(1003,69219341839917901509337148),(1005,1153060608667197633),(1010,69218973125734253294755900),(1017,968361891083763860),(1022,454900949786730537),(1029,382835106928304134),(1033,7859263343234412331142),(1040,1012666085185398941849200246788),(1044,2150098844208105591415721020260358),(1046,8412530547011919970441),(1048,1117012568181407864),(1049,1324114368627269641),(1050,887298197302730884),(1052,486444289120182308),(1053,3726679202636424126496),(1054,74357498236005665353687122),(1055,1044962122311188646),(1056,1044962122311188649),(1058,1116972980930379896),(1060,37782953658532082238308398),(1066,238718270792957957),(1073,454917444139106381),(1079,8389255239),(1084,490917101146767368),(1088,7969952790685863182469),(1092,108099036648620036),(1094,6510092305),(1096,56630687973455),(1097,1139548160517644476),(1098,1139514621653680180),(1099,1024062),(1100,5839167510),(1101,68725181653069),(1102,679998),(1103,8523332619641111781512),(1104,382838957635182617),(1105,106115020243097),(1106,68725986926624),(1107,14160683078),(1108,1071984270166614182),(1109,60480052248614),(1110,5838888982),(1111,7674638263316085088398),(1112,1130524467246309524),(1113,77380587534779240031101076),(1114,47834258923527),(1115,120960709206164),(1116,84122774044758),(1117,118211795656837),(1118,1157562001754161216),(1119,106115691282594),(1120,60480052568134),(1121,977380083239649332),(1122,119307280253012),(1123,119305065365528),(1124,122060220833945),(1125,977380085454241844),(1126,119307280056404),(1127,1049444273005002792),(1128,977386682524008512),(1129,1062975421309026473),(1130,8338793068526037368872),(1131,9076843046387410722982),(1132,1040450275608510614),(1133,1024110),(1134,901203),(1135,7382687814),(1136,990910679573217485),(1137,15053106172381041803296),(1138,8389509182),(1139,563003285440045109),(1140,122060287959175),(1141,8187789359),(1142,7248404528),(1143,7248289839),(1144,84122707067016),(1145,869296994543542434),(1146,977380085454536756),(1147,990910679573176468),(1148,9297848146915528573052),(1149,3763487110841554223108),(1150,16040730798),(1151,77682819007702244307738820),(1152,76473782309392211704676384),(1153,901171),(1154,16712007896),(1155,16711876777),(1156,262470492037476332793191841836),(1157,17181909208),(1158,12617949331),(1159,117110606307475),(1160,968383332164452484),(1161,135251876823103),(1162,1328598175166021636),(1163,14496768096),(1164,12953395335),(1165,1040455773300588713),(1166,9445872513899271258316),(1167,1153060609606779061),(1168,13355376722),(1169,77380587498732848208527522),(1170,972861642084778119),(1171,972894627769270408),(1172,84122639433780),(1173,843838),(1174,1139529467276443796),(1175,454896551270359060),(1176,12617949332),(1177,1134991228871409788),(1178,105015844151461),(1179,119307280253014),(1180,1108004270019068039),(1181,1071984270166769830),(1182,1071984270166769833),(1183,16980025492),(1184,104465350074518),(1185,16980287669),(1186,9297843613625530097688),(1187,9076770979995400429718),(1188,127554691555464),(1189,77380587498685011130130452),(1190,745534),(1191,14161330326),(1192,507955),(1193,136905708339413),(1194,46733808001044),(1195,127005405552775),(1196,626467786025566774630070681732),(1197,37480611406061045989883948),(1198,118209446723734),(1199,14429741206),(1200,118761551667348),(1201,20771662150581448055390039675198980142),(1202,8389361724),(1203,8560320693277451485382),(1204,8389492796),(1205,15905824828),(1206,454896551270432809),(1207,972865490711019653),(1208,7896102784337878106254),(1209,1044961022799683748),(1210,574472490396222225785003745304),(1211,45633759518740),(1212,129757741392005),(1213,3136216737647807332357),(1214,9298203974172413624516),(1215,9298226493818341236872),(1216,32040223973969267557703684),(1217,454892702644117542),(1218,68726255222820),(1219,12148048020),(1220,16980336855),(1221,1139538264443338957),(1222,1153058410315186389),(1223,463926291520200745),(1224,135252078149780),(1225,68725651243059),(1226,5839167558),(1227,16980025491),(1228,140750441906329),(1229,495452589698260999),(1230,16980025477),(1231,626467483794053319779574677664),(1232,15089616805076205092868),(1233,486444289657053225),(1234,562985691106377760),(1235,144290691023930992338615450577582883389444),(1236,68727664549933),(1237,562985691106320416),(1238,77380587498735597725696160),(1239,140750441808034),(1240,563000534983155732),(1241,139102718173331),(1242,6509821969),(1243,140754200363239),(1244,1121515615501484056),(1245,130306959974522),(1246,1787965337157812228),(1247,414377898519330836),(1248,563003285440184340),(1249,8560320698775009263749),(1250,262462935697620342260434788358),(1251,53332488495121),(1252,436871705521209361),(1253,4612122914324849532953),(1254,2150098845719078389479472525000708),(1255,563017029805252677),(1256,9076770979995400183955),(1257,12617949348),(1258,1745043),(1259,990895284665188492),(1260,125906699329709),(1261,414377898519330841),(1262,15053020599039849799746),(1263,15235268758),(1264,475423382946137693177195593753),(1265,1783483730447679532),(1266,563009333223923732),(1267,68726725247027),(1268,563009333827764284),(1269,14610298737421724516418),(1270,35738154696721),(1271,68725651431484),(1272,563000536661000252),(1273,77380587498732848476881044),(1274,454899300049428518),(1275,382843355278901268),(1276,936845489248239752),(1277,103366241173637),(1278,99517749108884),(1279,382835108740366361),(1280,8117414157133347430533),(1281,106115557081250),(1282,9335097462319832473764),(1283,2535576054278599099717986134999084),(1284,121509256011858),(1285,414379000178581529),(1286,4612122915425703338009),(1287,9076694405056497500247),(1288,68727664844892),(1289,8389435484),(1290,9335092938925975871650),(1291,3910998008641085620268),(1292,1067421839351357493),(1294,6510207008),(1295,1040437078246555688),(1296,130300517253180),(1297,1139516821281816738),(1298,936832844864536709),(1299,136904768659609),(1300,999887088206897294),(1301,123314344747336099095494722),(1302,125906229338245),(1303,109411541114962),(1304,292766963879641105),(1305,391825263417147396),(1306,999471),(1307,990910679572062229),(1308,15905701936),(1309,59380406312996),(1310,2048766033420227578026672261546020),(1311,60480052420678),(1312,9445872513898734010530),(1313,1153060604975915181),(1314,7674633757517434462344),(1315,999527),(1316,1121523316177813670),(1317,12617949317),(1318,140754468642997),(1319,118761685827731),(1320,563009333827960868),(1321,563009333827960900),(1322,60480052568102),(1323,136905708314840),(1324,140750441693329),(1325,55531914371117),(1326,138548599619708),(1327,16040648878),(1328,33551491928950896100589612),(1329,126454038741016),(1330,436884902143975449),(1331,126455917699124),(1332,6913040422),(1333,1139548151188299793),(1334,7969808689242353901701),(1335,6913015878),(1336,7248601136),(1337,2535563671855448907461402672087084),(1338,14429741209),(1339,118757994471557),(1340,68727664844860),(1341,9076870067985174544455),(1342,8744783632612264771732),(1343,972865490711134341),(1344,972894630654935133),(1345,136904701681880),(1346,869296994543485073),(1347,348491185248189054646878073782836788404244),(1348,851279296895164548),(1349,103366240837765),(1350,76472675441738631538278548),(1351,10847144905045612494854),(1352,126458065182804),(1353,9076843046387410083975),(1354,7822234720708013883476),(1355,126454038765592),(1356,8781690634858913120422),(1357,127005539614855),(1358,1044962118283747410),(1359,936845490254913671),(1360,1031423832416747653),(1361,135255970693295),(1362,135252078354582),(1363,127006345150639),(1364,127006345175190),(1365,8560329700476370092167),(1366,7305658333200229924999),(1367,53330676531217),(1368,140750441799833),(1369,8117414159882596286597),(1370,56631627399206),(1371,16040648881),(1372,1139531664621158509),(1373,864788446912512165),(1374,684626311486185496),(1375,1071978770998018193),(1376,954842291477291049),(1377,6494006103054195196039),(1378,136901949825159),(1379,8043699247229109936261),(1380,7969952822021810364549),(1381,12953370774),(1382,864770297587703849),(1383,14905446628856040955953),(1384,77380587570812985120686244),(1385,401455),(1386,136901949825174),(1387,17181909224),(1388,262474421489161483201370275844),(1389,756688860172288040),(1390,4612122903329531928601),(1391,22542404493329),(1392,1139532215585603648),(1393,990909030103941189),(1394,563005482785480745),(1395,64986330637898063820193927),(1396,127008962322582),(1397,35738154770464),(1398,7674777876553801015432),(1399,2251609936497372893390938420232236),(1400,120960709206197),(1401,91820294275113),(1402,959370086871089316),(1403,876592),(1404,382843355748802580),(1405,2150190453584585897409895756611588),(1406,105561505751093),(1407,17249009729),(1408,959366238379032738),(1409,901211),(1410,15053038618386631368770),(1411,1108007568553975958),(1412,60479918178381),(1413,9261373529272213880982),(1414,1126006022332702901),(1415,1026918033095172228),(1416,37480611392548597437677612),(1417,77380587534779238151618708),(1418,14429888659),(1419,8117540287062857785477),(1420,9150454357554480742416),(1421,3173137230899041058820),(1422,127008492937429),(1423,454892702778163205),(1424,15053020599039849676832),(1425,135252883685526),(1426,135254360203442),(1427,14429986997),(1428,307041169708493863709275947074),(1429,436899745752408125),(1430,10805051408),(1431,117658549403664),(1432,8117540287063797440645),(1433,1117015317564457080),(1434,6913040454),(1435,981897982156210240),(1436,1139531664621158480),(1437,8043748802220791185540),(1438,67405289081771745413832844),(1439,936845490254913669),(1440,87971199107205),(1441,722987208486467894123423760388),(1442,15905701968),(1443,1432212305764409390),(1444,1153060608063275196),(1445,7121298999747663904913),(1446,118210252152982),(1447,463893304023654407),(1448,6494033124651959435400),(1449,418872699906048006),(1450,262473513614020486333089488900),(1451,68726725288021),(1452,68726255534148),(1453,16913301571),(1454,8389435452),(1455,68726255525973),(1456,9298185950425772728384),(1457,37782916774043436552929324),(1458,76473782489603824013279380),(1459,3099395315889445421062),(1460,972895730905170070),(1461,563005485268770852),(1462,1071983716719779985),(1463,68725651243067),(1464,563003285574426644),(1465,67077591769147),(1466,563000535318634528),(1467,17248551033),(1468,68725651284027),(1469,56631425687559),(1470,382828510462550021),(1471,59380540940324),(1472,262473817100029646078455365636),(1473,118761685926023),(1474,1459212464192790532),(1475,59380540940356),(1476,139101174407332),(1477,55531578957860),(1478,11732678730511248998446),(1479,1108003718585270438),(1480,118210252128422),(1481,107),(1482,532539),(1483,70126220933327874010955926),(1484,68726725025851),(1485,9445602263833949520017),(1486,8560320698774741164228),(1487,56631627014151),(1488,1153060609606778989),(1489,67076719501344),(1490,9187509991782569017477),(1491,68723839295520),(1492,108312969494662),(1493,16510115990),(1494,9335115471767049961634),(1495,414377896640176147),(1496,1026940575633997924),(1497,454889953395154949),(1498,127008023158934),(1499,990909030104334517),(1500,1564794),(1501,47833453633555),(1502,959366238378950809),(1503,7382483003),(1504,2515281263158676100723159224303636),(1505,14905446628855839596585),(1506,995413179688255574),(1507,981902380337037398),(1508,14295769269),(1509,1468220762757849127),(1510,7674714826158011170952),(1511,32040297760945562395926534),(1512,108099036849946628),(1513,9445602264933595480209),(1514,1958010),(1515,6912925718),(1516,7674638256168252850309),(1517,9335178530961013194914),(1518,1026924081281597608),(1519,972894631594852533),(1520,9261373541367982907590),(1521,1121517267924459668),(1522,1004420928095387712),(1524,68725986992160),(1525,139103590523025),(1526,88859811093664354722439204),(1527,1819512527936528437),(1528,486444291670548557),(1529,7859209291242790887558),(1530,68726725247067),(1531,1108004270019068111),(1532,1044953874766020741),(1533,70126110225840185393381574),(1534,7969952822025031950483),(1535,1643868844672458756),(1536,17614238553303206038001818550547980308),(1537,8389451838),(1538,136354877882488),(1539,563006585048670249),(1540,7933050320628762165380),(1541,463924644199129120),(1542,270245118056177705),(1543,720660063086346375),(1544,454914145603756037),(1545,563017030878896181),(1546,981902380739747991),(1547,140754200223897),(1548,76473745614136124027600960),(1549,7859069662060277170216),(1550,8188125263),(1551,1024103),(1552,68726859538480),(1553,391830761445163027),(1554,127008090284179),(1555,972877036053012613),(1556,972895727750684820),(1557,6198795142532256833576),(1558,25390246427772384673071110),(1559,59380137992209),(1560,7785255666367503343748),(1561,436895898602676244),(1562,6912925778),(1563,32040297616812779986280454),(1564,972865490711117959),(1565,11769500150070453567554),(1566,47834258939923),(1567,8412530547011919970436),(1568,9335178527112722612397),(1569,67294317474597231892442090324395311110),(1570,1153060607593250926),(1571,1121526065091354820),(1572,6457112614906776092808),(1573,9076770979996407218326),(1574,815243901531111464),(1575,1121523316177813639),(1576,1116976830026424440),(1577,869299194304921649),(1578,74355948470780806523027496),(1579,1121527164602982497),(1580,1044961022799421573),(1581,140754200355045),(1582,999503),(1583,981897982156111924),(1584,1153058400650428512),(1585,136905708339415),(1586,16711983319),(1587,125906229543045),(1588,68725987041312),(1589,507951),(1590,12752044167),(1591,7969961813278951940243),(1592,563005483121025065),(1593,990910679573217413),(1594,1040424433796546693),(1595,120960776315013),(1596,1139540462862303342),(1597,712771),(1598,47834258939911),(1599,1071984270167023831),(1600,68726724984891),(1601,17181909223),(1602,8523368657784919343254),(1603,55529833930793),(1604,1031443076219551892),(1605,70126147096801536703266948),(1606,6107619398),(1607,1121502420356219028),(1608,972883632652976264),(1609,972870438513459348),(1610,68916741526723104842367124),(1611,626467483462011912157809221765),(1612,67294317474598441039649657085116301337),(1613,135252682383526),(1614,869294245831540884),(1615,8560329700476840345736),(1616,14647165178680061501444),(1617,9076770979996205965462),(1618,843827),(1619,972861642219094161),(1620,1153058409308528856),(1621,972894631594926228),(1622,6912925781),(1623,972865490711134343),(1624,16040845486),(1625,9076798001593970114695),(1626,843843),(1627,15089828501747556081668),(1628,139102651064525),(1629,6509764625),(1630,74357129229057803783684231),(1631,1139529467276443801),(1632,16711983320),(1633,1153060607593439420),(1634,118761685901447),(1635,1031445275444158612),(1636,1031445275242569881),(1637,990910679572709523),(1638,53332421533776),(1639,1031443076219043987),(1640,1040457421158686884),(1641,7969930297429825101957),(1642,16711983257),(1643,9335097462319832506541),(1644,60478508769321),(1645,5369094183),(1646,127008962322565),(1647,8228220748206714683528),(1648,119988322751631005075972102),(1649,887297097791094932),(1650,1108005919353659542),(1651,843875),(1652,680015),(1653,118757994471559),(1654,59378997141545),(1655,968378385436033174),(1656,8388993063),(1657,1022438075987951764),(1658,1044962122512343215),(1659,9335047913926496157736),(1660,981901280825409620),(1662,16040706225),(1663,262474117892440330513055547398),(1665,127006345150630),(1666,855786744276238478),(1667,887308094182588581),(1668,10847149439983603220486),(1669,127008962560169),(1670,127005137059990),(1671,981897982155882520),(1672,6510190624),(1673,15503581235),(1674,810731502253547541),(1675,515041393876433066745964642444),(1676,2398315446753254703125),(1677,720660063086346385),(1678,563000534513369133),(1679,19647258416739891621822473),(1680,35738288988192),(1681,15906668685),(1682,7382687766),(1683,869299194305052817),(1684,1107989973079081011),(1685,87971199090824),(1686,247613700556247612757293187076),(1687,75318694191124),(1688,16510361763),(1689,9076770979996205891737),(1690,11745411222),(1691,1153060609606721724),(1692,139103053307988),(1693,11745435798),(1694,15089914069593136472110),(1695,1130524467044843668),(1696,139105066983577),(1697,1071984270166507670),(1698,972861642219069461),(1699,307042378892567893171361120322),(1700,12839492372788973043793),(1701,68725651284021),(1702,136904567357609),(1703,1121515609998917656),(1704,29139474219027),(1705,71335183677961894102442152),(1706,1116976830227726456),(1707,10134151250),(1708,2515281262251981731508037960171586),(1709,53332153065504),(1710,36876037932891126331088940),(1712,981897982156013608),(1713,19948751844240868136501252),(1714,2028404386586195586886435954900998),(1715,32038674249289998237229062),(1716,16711868585),(1717,119860593524832),(1720,9076798002144061571219),(1721,122060287959187),(1723,454892702778335252),(1724,1044931881915957381),(1725,1153058409240379416),(1727,7231862348606625349765),(1729,990909029164458132),(1730,120960574496901),(1731,1022421581635739802),(1732,9076870067985174806697),(1733,130857387729065),(1734,3726656680787848798233),(1735,127005741097110),(1736,8560257638483614703761),(1737,68726724976693),(1739,60479649480721),(1741,121502545084448),(1742,3726656680787848798228),(1743,1126035161941164213),(1744,382835107062530056),(1745,67623992074276),(1746,108308070047764),(1748,454917444138770437),(1749,463926292795170823),(1750,13355507813),(1751,216195324652494865),(1752,382843355748802585),(1754,2150190453584401461496005454520324),(1755,68726389776420),(1756,14905446628856040955950),(1757,71939609680750471044972631),(1758,10134151253),(1759,12953370777),(1760,563000534983155748),(1761,56631627382820),(1763,7382507579),(1764,7342691439533838475398),(1765,103908211294240),(1767,130857387729111),(1768,4612122903328927907865),(1769,436884902143983641),(1771,68726725238869),(1772,626473226154834526316784681105),(1773,5839134799),(1774,68727664918605),(1775,68726255288356),(1776,1139548160517701825),(1777,6494042131851214160008),(1778,139103590605013),(1779,13429788191944442781740),(1780,144128933447737351),(1781,2231327530823467925401694684643334),(1782,1819512527936544812),(1783,60480052314174),(1784,76472675441733133845823633),(1785,125906699329705),(1787,12819202210),(1797,8744801638765108428936),(1798,815235105438089240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c44e846915dd 0x344426f84e31a4a 0x1e84032853b972a 0xd6c68982f88ae3) (w 0x27408c817f0672 0x4f43b387630a92 0x15c40ca819d0286 0x1e443a483370242)) (q (w 0x1e343c787970f16 0x8446944337801e 0xd9451182f9117e 0x31e21b2c6470672) (w 0xeda2b8c5d50c12 0x8c31282e50da2 0x16bc4ba895905f6 0x1edc3ce856707a6))) (q (q (w 0x156c2ae85290ae2 0x1e3419b83650f2e 0x1e3c3c5800f0b16 0x3c2a487969023) (w 0x1c2414c86ac92eb 0x174c1a6895118f2 0xbf417d85d50bb6 0x286e33681cf0f6e)) (q (w 0x1e3450d899f0f39 0xe1c00787970f42 0x1e3c3c5812106ca 0x4844088975032a) (w 0xcde0b98421066e 0x34942f985af0b45 0xbec0e7879d0ace 0xcdc27188ad07ba)))) (q (q (q (w 0x5cc3c7878d0c8e 0x214c4d3881482e7 0xdc46904337904e 0x191c3458635062a) (w 0x15245438d1f0672 0x4840078071066e 0x1fac0ad81250246 0x2b3c1ca433796ee)) (q (w 0xcda1b2cded0726 0x348219bc42102e6 0x56c03886af1bda 0x1fec3fc8d0d04ca) (w 0x2eac19b87df1012 0x191c0908123024a 0x17543db433782aa 0x252c10388689023))) (q (q (w 0x2eac686854904a2 0x2a3a4bac84d0c8e 0x1a9c37289a7839a 0x25d236cc6db0db2) (w 0x484007817316ee 0x1b6e0b988030842 0x2a1e00781731099 0x1dec2888549192d)) (q (w 0x5cc54389750f8e 0x55c0398337032a 0x3432039c00f0db6 0x213219bc6471756) (w 0x4640bf46db801e 0x2ddc0394975813a 0x1fac0b988030842 0x2bc0c8407382e6))))) (q (q (q (q (w 0x188c1e485788843 0x73c3db82fb0bb2 0x16042f48336950f 0x21a42b383d30b5e) (w 0x1c465b8729150e 0x48441787eb02b6 0x25ca543c803001e 0x31a547c5670b5e)) (q (w 0x2b3e057819108e6 0xe1c2c586d9033d 0x67e401882f0fd6 0xebc101828b01f5) (w 0x1a9c43481f90dce 0xb240e681cf0446 0x5440cf854919fe 0x484091837f150e))) (q (q (w 0x20bc43680730db6 0x162c3f583ff0f8e 0x21a2039c1731006 0x3ee0e381cf151e) (w 0x200c03988ad05f6 0x1ce0b986db0fd6 0x1e6a0a8c211040d 0x2b5a039c07302e6)) (q (w 0x151441841738b6a 0xa74131419f8a7e 0xebe1618dec853b 0x17cc49d88a9141d) (w 0x187444e869306e2 0x362a36cc647153a 0x12c47d41a7834e 0xe4c1d783969153)))) (q (q (q (w 0x2a1e10586d8941f 0x15e2039c0730b6e 0x9046dc4a9d8052 0x1abc1b2c365141e) (w 0xd942438c4295df 0x325e17182f897cf 0xdc42d586391a05 0x349444e83dd0be6)) (q (w 0x33ee32384df09c6 0x22742f98a7b09b9 0x41c3ba4a7b8d32 0x1aa608386a899ff) (w 0xe5a680c1071089 0x34361a082fd04ce 0x26324a9c5b312a5 0x1e724c6c63f0b66))) (q (q (w 0x15245204d13951e 0x22ce2a488b29483 0x18d432d8bd51b75 0x196c5dc8bd58c62) (w 0xf742f988de9773 0x20f246fcd0b1b16 0x135467985b70936 0x1524343891d08b2)) (q (w 0x191c1058bb911be 0x20e241ec07301d2 0x48467d4839839e 0x54c0368aee91bf) (w 0x89268fc0eb01e2 0x1fac1638d1f01f6 0x20f440c886d105e 0x65c4f640fb80e6)))))) (q (q (q (q (q (w 0x3c07d884c907b 0x2e4c64c836481f7 0x29024f6c19b1a22 0x32665dc81b9070a) (w 0x162c459835913d9 0x66c2ae800901d2 0x1b640df81509a3f 0x152468f85af151e)) (q (w 0x4f41ea83ba9a3f 0x2904319842909aa 0x152464c82150422 0x3a468f87b30853) (w 0x244f6855c9483 0x66c1c949ed8336 0x3ec52080729933 0x209c4f688149483))) (q (q (w 0x162c00780fb1482 0x4940a68aee81f7 0x3ea520c0eb01e2 0x11a445440fb8d42) (w 0x3c40a784e31a4a 0x1b447d48a981d6 0x138c692846902b2 0x4940a683b688d3)) (q (w 0x2b2a1dbc0eb01e2 0x1f1c0c2c20b030a 0x35ac0f9843495df 0xf3401d840b07fa) (w 0x18c431984d5125a 0x5bc4cf8a7d0d1a 0x694354817902fe 0x15241b386470f8e)))) (q (q (q (w 0x21341b3854915de 0x3ec03980e9001e 0x102c5f0868c8077 0x135449687cd14fa) (w 0x126c1ee85f3032a 0x137c2718d2502b2 0x3a42c583b71152 0x2bbe1b386470a92)) (q (w 0x2f86105837f0371 0x5fc04e816b0ea5 0x155c2948d1f82f2 0x1ddc0ca82230c1a) (w 0x34940ac804500a6 0x22a41aa89c909c6 0xd9c5f087e7076e 0x162c007803b15de))) (q (q (w 0x3ec03980f101d2 0x1cc07484288077 0x1ebc00787ff01f7 0x49411343558076) (w 0xd563508354844f 0xd9c3d780e90309 0x10a600787ff0a92 0x3764546821117a9)) (q (w 0x267c3b7809f06fe 0xd9c0ca819902fe 0x1ffc3d788030a92 0x8445dc48a9801e) (w 0x29f46ec8bad15df 0x6c40bf899f013e 0x200c45489b50ede 0x3a41b385490852))))) (q (q (q (q (w 0x3c3d787ff00e6 0x135a01dc3550076 0xd5649689b31026 0x10a601d85b5150d) (w 0x11a2409cd190449 0x11a607580f10336 0x70410a854906a9 0x3a42d985090db2)) (q (w 0x12ac21f83bc86ab 0xfcc1ea83cd095a 0x106c20e84d107d6 0xefa454c5b30a12) (w 0x12b42d38a930382 0x135c01a84010c6e 0x16cc28488a909a2 0xd5403940358c7e))) (q (q (w 0x290423443558076 0x214c413858b0db6 0x3062200c00f0fce 0x3c1aa84010b66) (w 0xd5621480730076 0xf342ce847518bd 0x16cc01a86370956 0x192c461892d09ae)) (q (w 0x3c3ff85491006 0x7cc1df440181d2 0xf5431b84ad07f6 0x18fc26b84d1006a) (w 0x100403940358b66 0x2f0a01dc3550076 0xd561cb839306e6 0xd21fdc3cd09a9)))) (q (q (q (w 0x128c26f40358a12 0x10a65a286868803 0x3c3cb878b01f5 0x3ee1c386a10076) (w 0x135410a83d50ec5 0x29f444986331772 0xd9c0c286a9133e 0x1cc0748549034a)) (q (w 0x3c01d87970f16 0x11a65e88a32830b 0x1b6e0e381cf1a25 0xec07d81850f21) (w 0x6160d18df081f7 0x3ec3c585490069 0x1cc074800f0f2e 0x1ce08780358076))) (q (q (w 0x3ee16382cb0ed9 0x22ca454c9711559 0x23343508549198e 0xd4007838700e6) (w 0x40c089876480e7 0x88c164877a9167 0x5840b181b300d2 0x8543f588b3119a)) (q (w 0x4cc56581f90416 0xd400780731032 0x28ce05480c080e7 0x114622884750035) (w 0x1ff4520c0e915c5 0x28dc17e4a879296 0x1daa51bc1cf0ffa 0x33c0b24ae3917e))))))) (q (q (q (q (q (q (w 0x21a416381cf0266 0x289c2da85ad0fd6 0x18fc28686551032 0xd403988030342) (w 0x2d16007884d00e7 0x2eb608785491625 0x1a2c5dc81c102a1 0x12423441518a92)) (q (w 0x89410f82e50e26 0x11a616382f705fa 0x2ee617e82e516cd 0x2f0e29f84ab099d) (w 0x642520ca411345 0x2b456781890a46 0x2f4603480c28a47 0x268a5eac3671a6d))) (q (q (w 0x193c26a4be18786 0x15146b5464f8b0e 0x142c2664c198a7e 0x344e1dd84ce998f) (w 0x64268cc43f077d 0xacc1ca405f80be 0x57c2568c308567 0x34862858d8509a2)) (q (w 0x142c690883509ad 0x29343fc48359b0a 0x34de08788349a53 0x1ebc3c789291069) (w 0x152441a4d5f949a 0x1e746b7c10f1adb 0x35d63e581950336 0x35f60d0810f1a41)))) (q (q (q (w 0x1f82159c3750565 0xd9c3f04d818fb6 0x36561b3881a9b17 0x87a6ccc3391072) (w 0x2252419c2251066 0x362e2ea8d8b1b32 0x1fbc6ccccc70069 0x36526d3cd61148e)) (q (w 0x299a6cac339150e 0x369c6ca8c5f1b32 0x18cc32d86670d26 0x362e1b68d8b0d0e) (w 0x36046ca87db0ff1 0x10b448e86810c66 0x2222340cd8b06da 0x22b40a6802d0da2))) (q (q (w 0x25b417e862505ca 0x1a02444c7fd039e 0x6cc3c146818a92 0x26d40ca8bac915b) (w 0x24763d588ad0eda 0x24746c0ca4d0069 0x1a5c52383710fde 0x1f842a4868b0cb6)) (q (w 0x2906520894a923b 0x21d43be88ad0069 0x196c3e58a47136a 0x22b43b74d8b8d16) (w 0x1ebc53389b5006a 0x1a3c2ea8d8b1482 0x1a5c1b886930c66 0xb7a456c68b0cb6))))) (q (q (q (q (w 0x247452688ad032a 0x34a2456c5490d02 0x1a2c2ea86331482 0x22b42a4881b0d1e) (w 0x1052340c681123a 0x142c049849b1242 0x2c0c39a48ad998e 0xe5c507860d123b)) (q (w 0x157468882431243 0x1e32663cb9318f6 0x654694c7ab1ade 0x36566638d8b8336) (w 0x3c6af88891ae9 0x331c444c19b032a 0x1a042a483391b2a 0x310c25188b49abf))) (q (q (w 0x99429d8ded1212 0x1fbc6dd821104c6 0x1a4c52383710be6 0x18d432d86690d2e) (w 0x90c3458b4911de 0x157468885290ae2 0x1fc43d587e30ab6 0x2eb43c6453b972a)) (q (w 0x18d629d81950336 0x310c58886ed0d79 0x137426f805117ce 0x291c6ac86bd8946) (w 0x1a2c32d86970712 0x157468885290486 0x19b466382b30ab6 0x2e4c63d8635001e)))) (q (q (q (w 0xe2c4444243972a 0x1524345865b0d2e 0x1a046af86350486 0x18d61b688948487) (w 0x1a064958b47148d 0x30d2444c65b1741 0x207444aca470c3a 0x35f245ac2f3006a)) (q (w 0x23be09987b30a92 0x355a45ac367116a 0x22d431a4b478936 0xf4c28584ce916b) (w 0x2eb634586331693 0x1dfc3e781ab0f05 0x1a5c1b88bad1b02 0x14a4345865b148e))) (q (q (w 0x22d4121855b136a 0x6542a489ac975b 0x2f9c69c82de97cf 0x1a0216fc195001e) (w 0xb7a38ec9dd0e3a 0x207216fcbad116a 0x19a4523826315de 0x1a3c34585e90cb6)) (q (w 0x22d416f85490f66 0xfb46b042df8486 0x22b45e1874d082a 0x142c3b48d850126) (w 0x1574294848507a6 0xe5c07d88ad8ab6 0x359a07dc33915d6 0xae416185c306e6)))))) (q (q (q (q (q (w 0xe5c2fa83931336 0x1fc43f187df13da 0x3ec5268aeb0f1a 0x3ee19c82df0486) (w 0x17d45388de70c2d 0x2a3c3e788348573 0x1d7415c8549021e 0x11a40e381c90df6)) (q (w 0x2e5457b856b0cda 0xb1c1c8824306ea 0x3ec0ca819b1a52 0x35b215cc2df0672) (w 0x3c15c87af1252 0xae652680fb032a 0xe4601a88950f3d 0x3ec0cd82b9149a))) (q (q (w 0x142c64440fb85be 0x11a6526899e8573 0x1af229dcd8b0a75 0x121c2b88d5914e2) (w 0x156c688855d0a52 0x3c3368aeb0566 0x2e4c5ca8c7b058e 0x5443e78d368d7b)) (q (w 0x11a43cf4151832a 0x65462285f502a2 0x14ec2a486bd0336 0x3ee12182df01f6) (w 0x546523888914e1 0x18c431983d30c9d 0x90e53885d50d0e 0x2a1c41c86331741)))) (q (q (q (w 0x1cc121886a85bf 0xdbc40182df10d2 0x20641638339149a 0xb7e07d87eb06ce) (w 0xb7a234c07310d5 0x2f4c3bd42df8a92 0x1a5415882c906e2 0x1cc43585f50486)) (q (w 0x1a3c34585e90cb6 0x21a416f80fb0fd6 0x175440186331482 0x15243ed8a4d17aa) (w 0x1ce07d87eb1032 0x11a202ec11500b9 0x1cc16385d514e2 0x1524526868f0fd6))) (q (q (w 0x3492039c2df01f6 0x17d459a8c3509b6 0x29f46a0889281f7 0xd9c2a4810f035e) (w 0x7fc37587188487 0x24ac1f082930d02 0x7fe2fa8b3514aa 0x7fc3f789430069)) (q (w 0x7fe3f687e10486 0x68c59f8a9f0e99 0x11a624b8ac685bf 0x1cc3258aff03fd) (w 0x136e5c58b2883ff 0x142c2688b471a41 0x25b45dc87fc8a77 0x90c35046bd839e))))) (q (q (q (q (w 0x32da121c0730c96 0x1c437a46eb80e2 0x17dc1ef88c08fb7 0x17d455c821a8ffb) (w 0xd9c4a180350f3e 0x3c45c248358a92 0x86c4038a1b1346 0xd42a483670ae2)) (q (w 0x1c844a18b93001e 0x19b459487030aae 0x20d45c98c7b001e 0x1d1a2b8c1ff0486) (w 0xadc15f86650d5a 0x155c30b86930a7a 0x19b42b884870bf6 0x14f65c981ff001e))) (q (q (w 0x15241b383b71435 0x2c0c5c9803514ce 0x198c52384a309be 0x7fc12188351286) (w 0x1440918036876f 0x15d431084dd09be 0x184426d844903a2 0x107c24685d90aae)) (q (w 0x2e4c41a83b70a7a 0x7fc121800f0cda 0x1cc32586a118f6 0x2ce40fd871c806f) (w 0x21d42fa85c31606 0x15241b38943006a 0x31ec01b88771036 0x14ea01bc1ff0486)))) (q (q (q (w 0x2bfc01b41ff835a 0x1a0201bc0730c96 0x90e2e1892b0526 0x291c3f78bc90069) (w 0x1db46ac88ad0cc6 0x356c4da855b0aba 0x1f8c01b800f0cda 0xede68887e10fe2)) (q (w 0x137426f8051179d 0x142c08784d689b7 0x105a29ec3d30a77 0x2a3c2d781c7019e) (w 0x1c411140cf87a6 0x33c3cf8cb70406 0xf9c37687330a7a 0x144523860d1886))) (q (q (w 0x137426f829907ba 0x128c331894d1606 0x12145c98d5b1ab2 0x31ec2ad855d0a52) (w 0xdc1db800f0cda 0x80e1508abe819f 0x3582067cd11019d 0x90a150c497092a)) (q (w 0x17d44488b031876 0xdc2a4853c876f 0x291c30e83b68a7b 0xedc2468b38876f) (w 0x48456745718bea 0xe0416984df0036 0x13540c2849b0956 0x48445443818a92)))))))) (q (q (q (q (q (q (q (w 0x24ac69281f906e2 0xd43f785f50b86 0x1f405483810236 0x1aa45f589750e9a) (w 0x1e340cc83670eda 0xf4c0ca84d90f56 0x84c31685a68d03 0x1d8c54684d507e6)) (q (w 0xd40f781eb0236 0x1aa42b38a8f0b5e 0x84e1e9878b0f3e 0x1f41c080e901f1) (w 0x25d43548761008a 0x1f3c3bf880717d6 0x2e4c63d83d3006a 0x6541b382130332))) (q (q (w 0x1a041b385711792 0x14f401b8b9318f6 0x192c3508549019e 0x6846b7403780e6) (w 0xe1c5bb8072819f 0xf4c6c14037806e 0x1f540ff878080e7 0x4842858c9281f3)) (q (w 0x3e459484a309be 0x43c294814b00ca 0x34442ae84870922 0xdc007866d0ab6) (w 0x137c24d8cbe81f3 0x142c04b815f0242 0x3e40ca810f006e 0x25c2de841c81f3)))) (q (q (q (w 0x288a0ffc3d30a16 0x3ac3594213948a 0x1254576438181e2 0x3e417983908a7b) (w 0x37cc07d879c8723 0x1e3c50a83610f3e 0x3e401b87910f16 0xf4c20b40fb8722)) (q (w 0x17d448e43618b7a 0x1e7c6888d5b06ca 0x1e8403282f3006a 0xf121c8c0fb01f2) (w 0x250c3c743c58b7a 0x5421c8c0f90722 0x1e7c350892b071a 0x15241c3864b006a))) (q (q (w 0x250c07c80fb0722 0x1c54581870481f7 0x344424382430bea 0xe3663d8b930aba) (w 0xdfc0d582130749 0x26d43bf82db012a 0x20743e7855d090a 0x3e401a8037071a)) (q (w 0x1bd40eb8a9c8427 0x1a841c48150871b 0x2e4c6ad89211256 0x157463d83870c96) (w 0x84c2ad85291a22 0x5444f6880682a3 0xd407d821318f6 0xd9c629415181f2))))) (q (q (q (q (w 0x5464a181508427 0x15ea1c8c5bd12e5 0x1a922b8c0270052 0x225440e877f06ce) (w 0x65407c8037006a 0x3ec0a881990336 0x50c18d40379286 0x4941f084e281f3)) (q (w 0x5462528c3c81f7 0xb0c1a080cd14e1 0xf863e780ce819b 0xdc340c89510d5) (w 0xde61bc86aa8d4b 0x250c01b8b450d49 0x3e610a80f8806f 0x161a2bfc57f060d))) (q (q (w 0x1bf2352c1ef07b2 0x4ec3d446ab8d5a 0x1bd604688808ddb 0x13ca38ec19d1461) (w 0x25dc25f4747828e 0x8a62dd82288f03 0x168a41ac0f502a9 0x190c59148398b66)) (q (w 0x18ae315897c90ef 0x22060e181c50c79 0x22263ff800f1001 0x22a601b800f0ea5) (w 0x22b62c1827f0745 0x34ca45acbf9077d 0x3c67c48c18c92 0xb2430b491d978e)))) (q (q (q (w 0x18a458549218bea 0x1a624cdc68712ef 0x5041dd499f8bf6 0x11c5c049ed8292) (w 0x2856608815502b6 0x1dba50dc6a10d1d 0x4ac0104a318126 0x58461c8093011a)) (q (w 0xd1c6064a4182ce 0x2a36296842a950f 0x19745d180091a22 0x165a54ec19b0df6) (w 0x2e7c0ac80490096 0x2ae60028816953f 0x1d7637d875d0bc9 0x1612563c48d1611))) (q (q (w 0x1b646a74acf8b5a 0x52c32185b30cae 0x350a576c71f042a 0x944108876b0556) (w 0x143c576827295df 0xdc41ae831095db 0x2bb44288a910d32 0x2bb634f890a86bb)) (q (w 0x16221aec13306b9 0xbe40e3861f1432 0x213250cc34305fa 0xbf257bc00f006e) (w 0x2d2407486370c9a 0x19dc29485d500e6 0x169a326c3d30cf2 0x19141f781c1038a)))))) (q (q (q (q (q (w 0xdc4444aff8f86 0x1cbc4f14b099002 0x29c43a0826707ca 0x70454c4b0b96fe) (w 0x4cc5d54a99838a 0x1f663c587d90c86 0xc1a440c4a91101 0xce41a187af1252)) (q (w 0x13ca591c1bf0386 0xfbc54c4b458276 0x2d1e53c87509533 0x2d2626b85290cf5) (w 0xbe430f864d168d 0x7407481150eea 0x2d1a326c0190026 0x2c8c285864d0fca))) (q (q (w 0x19740df80050ea6 0x7400c88a90fba 0x7400c87550026 0x19363ec878b0026) (w 0x1f661e185731691 0x19343af8a750f15 0x193600c801d0026 0x161a3f2c3430c1d)) (q (w 0x7140df83cf0bce 0x2c8e2a8843e94eb 0xd325a3c4a1097d 0x2dde5158b498e22) (w 0x36fa591c54f1645 0x2e06326878b0382 0xb325c2c8b909e5 0x184414886ab8d56)))) (q (q (q (w 0x2e862eb833f0c32 0x24246c98af50f5d 0x19dc33a83390a6a 0x1f543dc81bf0386) (w 0x2c8c32484f08cef 0x12a427e8cb907d2 0x7400988a90ebe 0x19244404af58032)) (q (w 0x32e457a843f0cce 0x4c42288a90ebe 0x1d7a440c019003a 0x7400988a91312) (w 0x66c1214af58032 0xe3c3788c0b0e2a 0x1f543dc8b0b0bb6 0x10f433286631702))) (q (q (w 0x186c2c980531256 0x2c2e2e185f50d26 0x1ccc4f585cd1865 0x10fc23183e50e5e) (w 0x14c58587cb14ea 0x186c30e86630b26 0x1f543dc86930b86 0x4c00e80191152)) (q (w 0x10fe57a85f51702 0x17362ca8bcb0b25 0x1dd40e7890313fd 0x1d7c54c85f30136) (w 0x16bc3a885b70e9a 0x10fc3e788a915fe 0x1cce00c8013003a 0x1414303847d1709))))) (q (q (q (q (w 0xfbc54c87330f16 0x22043df843f0f9e 0x211412c88a90ebe 0x96600c801d0026) (w 0x10fe0df81c31939 0x1ca41e4473381d2 0x320429985350df6 0xa3c161802d0cf6)) (q (w 0x66c64c839713d2 0x2e043ea87330eaa 0x175c00c801d0026 0x1ebc2e782590fba) (w 0x173e07481bf0386 0x1ca43e18cb709bd 0x188426b83c909fa 0x15dc29485350786))) (q (q (w 0x1d4c3dc8a510af6 0x15ee00c801d0026 0x2d4c27e8c7d0f85 0x29e433d87d90c3a) (w 0x1d4c2bd82f513d2 0x173c07a80f101d6 0x4c12c87dd0bae 0x2e040748019003a)) (q (w 0x173e2968bf48af7 0x126c44888210856 0x17c4220845d0f9a 0x1f0c3b085870baa) (w 0x1d4c3d88a8f07a6 0x94c07a80f101d6 0x6fc00c8013003a 0x1f743ea87b9038a)))) (q (q (q (w 0x25ac2c3473381d2 0xce43ee81c507a6 0x1e2e0df81c3060e 0x1efc29987d713e1) (w 0x1ebc18383390f16 0x2e042bd87cb0e66 0x7140df81c301d2 0x19d22bdc2590fba)) (q (w 0x130c30e83c30f76 0x7140df8533097e 0x1d4c08d878a8e67 0x4c12c87dd0e66) (w 0x1cce2bd8019003a 0x1e2e30f867105f1 0x184c24382b70ced 0x1e2c19a8a610c22))) (q (q (w 0x11046c981690a5a 0x1d342c385d50be2 0x2a3c1c883d30ec2 0x1ee40e281bf04a6) (w 0x1dd42bd82590fba 0x6400e80130e66 0x26042438556838b 0x12fc261849f005e)) (q (w 0x27942ee87d5137e 0x1dd40e287bf0a66 0x4c2bd87cb0e66 0x9643ee8019003a) (w 0x94e29989e4838b 0x143a9811b087d 0x6400e80130136 0xd1414c8a9c887f))))))) (q (q (q (q (q (q (w 0x2bac1ca8c21067a 0x10fc3aa819b058e 0x1ee43a687b70f5e 0x175c5c0856b0faa) (w 0x9643ee857b038a 0x6400e8013108a 0x363c1d08760887f 0x70400c8013003a)) (q (w 0x1dd41b88adc8743 0x48c3af83a119de 0x11c2b88c2f1ac6 0x66c0aa815b0242) (w 0x2e043dc81c10386 0x1f742bd81c50bae 0x6400e801304b2 0x8d20e1c43f0432))) (q (q (w 0x7040df802105b6 0x10fc00c801d0026 0x71603481c30f66 0x55211ac1210ba1) (w 0x1ecc11a81c50332 0x55c2bd8b810386 0x1ecc2bd8b81046a 0x28ec58f41c38386)) (q (w 0x190c69841c583ae 0x25401042358386 0x7415882cb0472 0x7040df80190026) (w 0x70c16387ab0b7e 0x4c00e87551ba6 0x1c92009c2350032 0x70c321801306e2)))) (q (q (q (w 0x31f2009c7c71702 0x3ac29c86af0946 0x6639f80f101ea 0xc6a0dfc04902ad) (w 0x706324814706fe 0x13da0e1c147045d 0x141468742358a0a 0x51c27b8d6b0336)) (q (w 0x10bc21a83bd0876 0x8e63248013077e 0xefc1de84fd09ed 0x140c27b42598026) (w 0x4c1df83bd028e 0x17cc6c443a18c82 0xf0449586990ec2 0xb1c3a68013077a))) (q (q (w 0x18543b0443f872a 0x9c417486d714e2 0xb0c1b28a0f0eea 0x14a4484873504ca) (w 0x156c2b68757090e 0x1d4c5f487730aba 0x51c6b586a104b2 0x1d1421f837506e6)) (q (w 0x10bc21a843b0762 0xe8411c83870026 0x192427b42398c92 0x4d400983bf077a) (w 0x3cc35742598a0a 0xa9c30343a181da 0x338221fc5a70b46 0xb94171823100da))))) (q (q (q (q (w 0x73c6bb89830442 0x2cdc59387748463 0x10d4217843b0472 0x51c5da457b8026) (w 0x8c407a87530ba3 0x1d8c1d887450af6 0x10fc2d7875104b2 0x4c1de84350c92)) (q (w 0x82c3a681f90782 0x103c2088bcc8463 0x15ec0a384f68af7 0x1d340e78adf0042) (w 0x10ec11c8b37077e 0x33f412c8763085e 0x8c42d58607055a 0x192421f85af0ea2))) (q (q (w 0xf0400983bd086a 0x9640a3894084b3 0x8c42d5860706e2 0x10d41e08649077a) (w 0x326c3ba42598026 0x19241b8823104b2 0x8e45938b368463 0x4c21d842f086a)) (q (w 0x27ac39785cc84b3 0x2cdc0a38aca8af7 0x10bc21d84350472 0x1d842e181f90026) (w 0x9b43d142318462 0x12fc2fe89ff05f2 0x227434c89510cca 0xec43a280f50d2e)))) (q (q (q (w 0x25344cf82590eea 0x10ec21784351ad6 0x8d211cc2310026 0x4c1df83bd0276) (w 0x10d421d82391a1e 0x8d63248013085e 0x1d4c49585d10ec1 0x322211ac231046a)) (q (w 0x2a0211cc7530e3e 0x73c3db8a5101d2 0x1d4c11c87510bae 0x2f1c1df83bb000a) (w 0x10ec2178435046a 0x16e44be42398026 0x3d44e0875684b3 0x1d4c48e8763093a))) (q (q (w 0x8d45e385090a1e 0x10ec21784351ad6 0x73c5b546778026 0x24743ab82590ea2) (w 0x8d41dd83c10ea6 0x10ec21784351ad6 0x279c6bb46d78026 0x19b412c87510bae)) (q (w 0x134c074842f0782 0xeec1df84cf0a52 0x1c7e33b86d70026 0x133c38f85490ead) (w 0xefc1dd86770dae 0x142c11c46778026 0x143a988a90eae 0x8d45e38677108a)))))) (q (q (q (q (q (w 0x4c21d842f086a 0x1b5e2eb87b68473 0x143a983bf1a25 0x10bc21a8235178e) (w 0x1d5a38fc0130876 0x8d45e388a902d2 0x4c21d842f086a 0xbf41a183b68e4b)) (q (w 0x17542ee8587038e 0x25f42d787610e4a 0xf0407486d71762 0x22a43ab83b10e8a) (w 0x211438f85290776 0x10d411a8bc70cee 0xede009843b085e 0x1d442eb81cf14a1))) (q (q (w 0x1c7c29483b71912 0x1d4c4548757077e 0x10d411a8bc7000a 0x2114009843b085e) (w 0xc8c3b043b78cee 0x25f44de85af13c6 0x2ec407880eb0da2 0x347417d861b0c3a)) (q (w 0x14a44f3867514a2 0xeec1d887450782 0x1d5c6c982390ec6 0x10d411a8bc71152) (w 0x2114009843b085e 0x1b445b3471f8cee 0x15dc22480eb0c42 0x1d446ef86d714a2)))) (q (q (q (w 0x1d5c1df871f0f9a 0x2f1c00287531152 0x1d8c33b8845046a 0x10bc21a843b0472) (w 0x27e4010471f8026 0x17c42b2827b054a 0x161c294840f0822 0x73c5d887cd12e6)) (q (w 0xefc1dd83c1038e 0x143a98d6b1152 0x10bc21a8235178e 0x19dc42280130876) (w 0x1c961db82390ec6 0x9d4207841113f1 0x161c4be81f104fe 0x842ea85d71762))) (q (q (w 0xf043928adf0e3e 0x1d5c10c82f30776 0x211411a8bc71152 0xedc11c87630cee) (w 0x4c21784350876 0x27c13a89f884ff 0x27e2327c64f0b0e 0x193c2f8856504f6)) (q (w 0x2ec44be840f0822 0x132c17f86d70042 0x1d8c1db827f01d2 0x143ab87530472) (w 0x35ac33b88451152 0xefc1dd83c10432 0x10d421d8235178e 0x8e61798013085e))))) (q (q (q (q (w 0x12640cc8d2f082d 0x2a74166427b8042 0x1f4414886f10dfe 0x105c24286110c32) (w 0x1d1413d80b5012a 0x1d341de83bb0762 0x1d5c2eb8d931ad6 0x10d411a8bc71152)) (q (w 0x9ee009843b085e 0x55454f81231ac5 0xeaa13fc56302b6 0x32404f88bf0d3a) (w 0x2cdc52282db1406 0x2d413f81950336 0x1d840e28d6b0762 0x8e43a6827b0b6e))) (q (q (w 0x2f1c45487570bae 0x10ec2178435046a 0x9fa05ac8450026 0xe346168d6301d6) (w 0x1d842b18b87153e 0xeec242848d113e 0x32ec0108095077a 0x2f1c45487570bae)) (q (w 0x10d421d83b1046a 0x8e43a68013085e 0x7546d141c58aba 0xbda13dc335068e) (w 0x15dc2aa86231742 0x9fe13d85d714a2 0x18743c5814d09bd 0xec62eb8a790cf6)))) (q (q (q (w 0xbd405ac4850169 0x9ec13f83b11742 0x8404a81c50336 0x1d8c45487571976) (w 0x142428588451ad6 0x10ec11a8bc70e8a 0x1d34009842f086a 0x2d213fc4b50472)) (q (w 0x32ec0108ba1012a 0x8e43a687451ad6 0x10ec217843504f6 0x7141d883430026) (w 0x8d45e38d6b0c96 0x4c21d842f086a 0x106404a8498816b 0x2d43a841c58826))) (q (q (w 0x1d5c08787630b7a 0x7142df88451152 0x8d45e383bd0776 0x4c21784350876) (w 0x3a425a82390e9a 0x4c1df83bb09a6 0x22a42de897c816b 0x142413f88451762)) (q (w 0x2f1c1dd83c1016a 0x10bc21a843b046a 0x2d611c874d0026 0xf045d882590121) (w 0x8e43a683bb0e8a 0x2d448e8bc70ea6 0x10d4217843b046a 0x2d5c6b540918026))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c3a980910bae 0x10ec11a80b5123a 0x2460098435085e 0x16fc1de83bb0389) (w 0x2d6009842f086a 0x2d428480250ea5 0x10ec11a8bc70e8a 0x244009842f086a)) (q (w 0x7162948bb6816b 0x294433d81c70e15 0x25f411cc7510bae 0x943a983bf038a) (w 0xeec04887750e8a 0x2f1c45487570782 0x10ec05a8845046a 0x9fe009842f086a))) (q (q (w 0x71413f85bd0471 0x943a98757077e 0xeec05a88451152 0x10bc21a8235178e) (w 0x1dd43a280130876 0xeec5ef40b58122 0x8e60028753077e 0x1d8c5e480090ea9)) (q (w 0x10d421d850b1ad6 0x2443ba8013085e 0x1d4c04887750472 0x10d411a8bc7000a) (w 0x8e6009843b085e 0x190c174825f0c79 0xf0411c883104b2 0x10d421d83bf0776)))) (q (q (q (w 0x2443ba8013085e 0x133a11cc66d016a 0x97c3ba427f8a12 0xf0433682590122) (w 0x10bc21d80b50776 0x190c6cf40b58026 0x4c1df83c1016a 0x1d4a05ac0910eea)) (q (w 0x2d44228005038a 0x2f1c1df83bb0472 0x10bc21a843b046a 0x2d604887750026) (w 0x2474418850917bd 0xeec05a87571152 0x10ec11a8bc7077e 0x1dd4009842f086a))) (q (q (w 0x2e744be40918122 0x8d60198416816b 0x1604140845503e2 0x17ec46d423992fa) (w 0xbd608a830284bf 0x28ca1d8c0eb0d4d 0xfac5fd43b780fa 0x264c4b6443b8b66)) (q (w 0x19de31f89528c9f 0x98a020c041162d 0x13ca28bc51705de 0x11f4278470b99be) (w 0x13ca38fc6450b46 0x52392c47908fa 0xe5a399c5470a82 0x20fa3a2c27104d6))))) (q (q (q (q (w 0x12b45fe47518ace 0xfcc03e84168ea7 0x2c60d080b08eab 0x13423b0c567159d) (w 0xa6c556478b8a82 0x148e05489710a46 0xbf23d1c50d02c1 0x259a3d9c26904ce)) (q (w 0x28c43c747b98b72 0x523ddc19d0336 0x22d23dfcb3b07d2 0x1c7c23a806101c6) (w 0x159c524843f0e4a 0xfbc281864118ae 0x10b423a843a8e3f 0x157221dc839087e))) (q (q (w 0x4bc3ba47cb8336 0xbac51247cf8272 0x1c12175c08d092a 0xc6a3e8c72d0bf2) (w 0x164c0fc83dd128e 0x190467387d58b2a 0xb1c281839506e2 0x201c533880f1112)) (q (w 0x203c25a8889028e 0x1c7c31b843a8faf 0x1f5c2d983ef11b2 0x140c32087af028e) (w 0x10ee40784b51112 0x15ee3b98c0b0af5 0x222421d8d690fbd 0x1e3a21dc80f096a)))) (q (q (q (w 0x6540cd87bb08be 0x12d444485030876 0x19543fc443b901e 0x222428186410876) (w 0x10ee401880f096a 0xf7424282a90edd 0x24427187cb111a 0x51c0a1813d1002)) (q (w 0x1efc27b46558242 0x12a465c8b070a9e 0x1a6c485471f828e 0x203c32588c30f77) (w 0x19543c747d78876 0x24ac1b883110266 0x192c46185c303f2 0x1f5c3fc8677100e))) (q (q (w 0x10ee21d87ff1006 0x13ac5778a5f1a85 0x19560768b1a89d7 0x236a10dc5d70435) (w 0x99c5bf47d78be6 0x280a133c5db14e2 0x2cd4403482196da 0x36ba41cc3dd07de)) (q (w 0x190c59248818592 0x227e60f88069123 0x190c32b85b30876 0x173245ac80d1153) (w 0x225c21d491d8fa2 0xd8c5a54941901a 0x36f418a8ae305de 0x1dbc4a083710c86)))))) (q (q (q (q (q (w 0x230c299878f054a 0x140c400843b11ea 0x227c45a880d0f5e 0xd8e401880d0876) (w 0x5d2012c0250fbd 0x148431e489f82da 0x36e06b80db09ea 0x133a290c10709a9)) (q (w 0x192427d48b58a8e 0x102426b48f5828e 0x1e3c2828b448813 0x155c40149418332) (w 0x13c24a3c529090a 0x13c632084ff0952 0x32241e9863704b1 0x17d46f749538a12))) (q (q (w 0x267c2fe838e92cf 0x115c20b496b8aea 0x153c2a88c5e88af 0x25ce09f877492e3) (w 0x26024c9c49b11e9 0x18d434649bf805a 0x279e4a3866713cb 0x14c42958a671a8d)) (q (w 0x1dbc40189410abe 0x11cc23a84951b9e 0x1fec62f87bf08c6 0x1ffc242856b0f5e) (w 0x203458489470e76 0x27922afc66d0876 0x279c2af898b0c62 0x373c53349e5928e)))) (q (q (q (w 0x262458449e78be6 0x27e6336843b101a 0x157e4f284550abe 0x25043b9856d1a8d) (w 0x15ac3fd849112e2 0x10ec4068b0913ce 0x5145d449e58cda 0x13ec2c08583027e)) (q (w 0x1a3431486310c66 0x48403481589463 0x22fc1588191018e 0x28c42ea85e90c26) (w 0x25c40d580af06ce 0x10ec4068b090f5e 0x36443c789e70cda 0x200c23189e50ede))) (q (q (w 0x2c2439d87ff0ff2 0x157c336843b101a 0x4fc0a282309477 0xac40c8869917b2) (w 0x17542f48613117e 0xd9c4b880af1462 0x27943b78a3b032a 0x317c3df846313ce)) (q (w 0x1ffc401855f0f5e 0x10ec4068b090e76 0x3782118c7f90cda 0x28c62f3898b0c62) (w 0x1fe451889f90461 0x104a4fcc5430463 0x13f465c83d30f7e 0x28ee09f80909463))))) (q (q (q (q (w 0x5ac514863901cd 0x2446458959027e 0x1034044809500fa 0x12f44df84be881b) (w 0x1234243861d0cc6 0x20244f385570d26 0x28c43ff85290ad6 0x10ec40687af1612)) (q (w 0x8c42af89f90cda 0x51c3ea42319006 0x1a6430d83710c92 0x10ec4068b09148e) (w 0x4d4653455f8cda 0x16bc2af8806937f 0x2c244f382310abf 0x27e6336843b101a))) (q (q (w 0x161c514c6390381 0x2b40548039042e 0x1dbc0d580c70192 0x184415882c90baa) (w 0x1a4a522c7df0c2e 0x1f442e68a758c36 0x1044522848d090e 0x279c4fc840f0816)) (q (w 0x16bc2de88071006 0x20243fd87f90462 0x10ec4068b0909b2 0x29d42bd42318cda) (w 0x111425e440b8ada 0x81c0d18529081a 0x12044f289930ede 0xa9c231855108ea)))) (q (q (q (w 0x16bc2d3843f1316 0x19141f78dcf0ace 0x1fec350840b100e 0xe1c26c87af1012) (w 0x8c4282878f0336 0x2c2440184fd0ffe 0x102e336843b101a 0xc2e31d830b09f5)) (q (w 0x203458489e70815 0x2c22205c66d0876 0x19b421d880d13ce 0x16bc15385a6881b) (w 0x181c32283ef0ace 0x20420a44118c0a 0x1dbc2af8d90888b 0x10ec4068b09111a))) (q (q (w 0x103420582310cda 0x201c67385928817 0x103458483dd07de 0x12f6336843b101a) (w 0x125c62f86670851 0x12144a3876f092a 0x1a84206840b111a 0x19b421d8231070e)) (q (w 0x283a205c803097a 0x198c34587350672 0x156c34985290cb6 0x66c2ae848d090e) (w 0x200c350840b0f1e 0x8c41c388090ff6 0x8c6336843b081a 0x10ec40687471611))))))) (q (q (q (q (q (q (w 0x20e4584440b8cda 0x10ec4068231100a 0xf44048440d8cda 0x2e3c44682150ede) (w 0x200c4b888070c76 0x102c52787d509ee 0x186c1b886490a0a 0x103434c81470d26)) (q (w 0x19b421d880d1612 0x1cd452d8a0e8817 0x15744ee84870df6 0x1ffc43188030336) (w 0x201440487fb176a 0x187430d8375172a 0x1a640a386930cc6 0x10ec4068b090462))) (q (q (w 0x102e205878f0cda 0x201c52a81f90621 0x1a641b881470816 0x203411888051612) (w 0x1daa205c66d0876 0x1834132839506e2 0x1dcc2ae856d1212 0x20243fd88030336)) (q (w 0x1e3c5ca85fb0bfa 0x102c5338bb50ffe 0x19b421d880d1612 0x12fc6a2876e8853) (w 0x1bec4018a2b111a 0xb1c0fc821f0396 0x126c31b87df0b56 0x10a428286ed0302)))) (q (q (q (w 0x20243fd8bb50ffe 0x17ec2fe85f3100a 0x299c1f78b950c8a 0x20341188b090816) (w 0x2c240a3866d0876 0x606336843b101a 0x25c2205c08d1861 0x20e4279841508aa)) (q (w 0x14a41e186350d1a 0x57c07484bf0982 0x8c440287af0816 0x12c424d86330302) (w 0x203458484a90ffe 0x10a60ca866d0876 0x125c1e883b7077d 0x20e427989710142))) (q (q (w 0x10a43c781990ede 0x12c411888050f5e 0x19b421d880d1612 0x2a1459f4429832a) (w 0x5ec6ec816d023e 0x12f6050854b092e 0x5b445f8a85115d 0x1254057818b0322)) (q (w 0x1dbc31a84bd18be 0x141427384e51282 0x1fe411887af0852 0x12bc25886330302) (w 0x10ec4068b090952 0xeb2214c1950cda 0x24462f8089013a 0x1ebc31a8145097a))))) (q (q (q (q (w 0x18cc0c087f90462 0x65425484af0962 0x13bc27689410ede 0x10ec4068b090852) (w 0x282450044e58cda 0xf4462f863505d6 0x25043b784e50f9e 0x10a427484ef09da)) (q (w 0x12bc24d8181032a 0x203458484a90ffe 0xf6a1e8c66d0876 0x6bc24a841514ee) (w 0x8c46cd8b648853 0x1f3c38544e58c66 0x1244272810b07b6 0x317c3df84290ede))) (q (q (w 0xf4425484af0462 0x2c24258840b0a0a 0x1ebc336843b101a 0x6043fc81af06ce) (w 0x42c604841487b7 0x1a3453e845908aa 0xd9c0d783db0a96 0x18cc0c087f90462)) (q (w 0x2c24258840b0a0a 0x1ebc336843b101a 0x10a61e8855a87b7 0x10541cd84e90629) (w 0x47c01f8089167e 0x1dbc24281b11bb2 0x1a2c41c89b50aba 0xf6c1b384290a52)))) (q (q (q (w 0x1fe4118880507a2 0x18ec319862d0302 0x203458484a90962 0xe6e401866d0876) (w 0x2afa1e8c56d0af5 0x152c59c43db8e4a 0x158c48e848706ce 0x25c44038a670882)) (q (w 0x20243fd84f311b2 0x10341cd8b0909b2 0x1fe411888051006 0x19b421d880d0302) (w 0x10ec4068b09028e 0x1c54121440d8cda 0x307466d86650de2 0x1654563891d090e))) (q (q (w 0x20243fd8a6704ce 0x158c584818109b2 0x8c44028803100e 0x10a6336843b101a) (w 0x5ec0c3816d1a2d 0x125c31a854b0142 0x25c465d876f0356 0x2c24282878f0f5e)) (q (w 0x203440181810ff2 0x61e206866d0876 0x63c25e80af18bd 0x2a1445f866902da) (w 0x1fe411887af05b2 0x61c27d813f09fa 0x6541cd84290c8a 0x6643b781810c6a)))))) (q (q (q (q (q (w 0x14143c788031312 0x10ec4068b09081a 0x11a459f42318cda 0x6643b789890462) (w 0x14143c78803032a 0x51409f8091081a 0x10a4322818709f6 0x10ec4068b090736)) (q (w 0x251c0c142318cda 0x60e04e817f02ea 0x6940c189b50edd 0x55403480e90c6a) (w 0x4fc048823102b2 0x61c27d8121028a 0x200c1cd81810ff2 0x191420685050f1e))) (q (q (w 0x10ec4068b090852 0x2c2421483ef0cda 0x566336843b101a 0x60627988e912e5) (w 0x70a0c1c4b111e9 0x177c46d41878346 0x225c4b2831f0cea 0xfdc64241c38cba)) (q (w 0xe6e0cd81c28463 0x19241788141062d 0xf4c2568520881b 0x25c41e688b48853) (w 0x12a427e83f109e6 0x44c5644469828a 0x146c2a387be897b 0x40c45b88c9149e)))) (q (q (q (w 0x1ebc234808d0eea 0x140409a89270a02 0x11a408c8cfe811b 0x1b2c06b83bc89cb) (w 0x25c2031c4f100c6 0x5144b944e78a8e 0x139c47b897089d3 0x13d428f807a89cf)) (q (w 0x1dd40c084e90f7e 0x12a43d7846907aa 0x134c25484d109ce 0x1ee2548cab0952) (w 0xdda0c0c39b0ab5 0xa642e98909068a 0x1c6c32e869711b6 0x139403d439b8e6a))) (q (q (w 0x133c6e4852680f7 0x5de2a0817688d3 0x275a272ca0302f1 0x139e1698a851406) (w 0x2f8a03dc4fd00f5 0x12a427f8c7300c6 0x13a6155860680c7 0x13b61ea89ed1769)) (q (w 0xa721d8c0f10761 0xeda13bc32d04ee 0xdec682429d892e 0xf221bdc1a3150a) (w 0xdc41343b78052 0xfcc0f944ef908e 0xaac18d44f78c8e 0x147e32382110016))))) (q (q (q (q (w 0x2aa2196c32d1261 0xcb606e832d01c6 0xcc449880d71551 0x191c196863d065e) (w 0xc1a196c2e90ace 0x7ac2c18285020a 0xba42b3821104c6 0xc6a197c32d003a)) (q (w 0x11e417480d709d2 0x159c19785a5107e 0xa1418340d78c8e 0x147a18dc1eb0b06) (w 0x35c18d8263027a 0xba42b3801d065a 0x35e2b384f6803b 0x10fa18dc0051099))) (q (q (w 0x191c06b83bd086a 0x159c62c801d0ace 0x270c1dd401d8026 0x7bc04840d78b0a) (w 0xfdc0f940d781ae 0x16bc00e41f38c8e 0xcb623e84e8803b 0xcbe33584370c0d)) (q (w 0x3e2198c5450d19 0xd444ec40f98c8e 0x52454d43f7917e 0x1e5c007879888f3) (w 0x1f9c00787e889d3 0x14861638acc8a3f 0x1ffc40680051001 0x215c00788648abf)))) (q (q (q (w 0x297c12d866a8af7 0x19740698c128bbf 0x44c21a40d38686 0xbbc49a46058206) (w 0x1bd628586f48e17 0x1c6e4028b59101d 0x1d1e44b829911b5 0x3223e7c16d031d)) (q (w 0x6b4500483989ce 0x1ee628487b890c7 0x117a1fbc37d07ed 0x17143ae445f8352) (w 0x8be0d1822e8b8b 0x1f4a273c1b109cd 0x3ac6a8475d9292 0x22be0d18d1e8fa7))) (q (q (w 0x1f52114c0130451 0x2e4c1cd47d58c92 0xef40708d028737 0x2ba410581a709ee) (w 0x38600985671a16 0x22d61788cdd0121 0x242464c3d7082d 0x5bc0b588d9802a)) (q (w 0xef41df88c091ef 0x180c47e84129183 0xfae2d9859d07d6 0x249e2df85091209) (w 0x208c4a0cab91029 0x16bc1eb8584928f 0x159c2d788d69293 0x28414e48d78c8a)))))))) (q (q (q (q (q (q (w 0x25c60838cca853b 0x25ce007803710a1 0x33ba4c9c46711b5 0xdc3f349c38292) (w 0xa642cc49d78fee 0x48443b49d98526 0x4421884b293cb 0x16e431b8c8b04b2)) (q (w 0x9660cc87868023 0x246a4dfc505137d 0x18e4177890511e6 0x27b6002888e93cf) (w 0x27e608881010ead 0x1392500ca5d10ed 0x10b421b86030a9a 0xd7c5258a0089cb))) (q (q (w 0x180e4f6843b05d2 0xbbc5a5833905f1 0xdfc44c89e505c2 0x32ec3c389ed0fba) (w 0x2094301887301ea 0x1d5c07f8c8e8c07 0x27b42878a7e8eaf 0x27b42878cea8fbb)) (q (w 0x27b43ee87569403 0x1e9c0d781331402 0x1aca301c8250c06 0x16cc4f64757839a) (w 0x1f7444a88848fbb 0xe1c34f8ad68fbb 0x180e3ee89ed0c06 0x12f625e863b14d9)))) (q (q (q (w 0x12be257854f11e9 0x159c54783d30471 0xf3c70585808fbb 0x59c25e893293db) (w 0x142c0d0811502c2 0x4e42828cae897b 0x2576174895c9267 0x2164301893310cd)) (q (w 0x4ec3f94a01897a 0x180c4338a0113f2 0x12f60d084bd10b2 0x2dd411383a10a25) (w 0x12fc0cd87fb1012 0x1ffc3018b79093a 0x56a289c8011112 0xe5a375c1550dd6))) (q (q (w 0x25a23f9c2bb068a 0x70a2f1c5e314b6 0x32ec3b748898a5a 0x16bc2b38d5293f3) (w 0x308430988050baa 0x2bcc2d24a018562 0x28262d78567151e 0x1acc36480fd07fd)) (q (w 0x173c5d9861913ba 0x3f63fd88090bae 0x89c37587130d65 0x54430c855513ba) (w 0x17ec44488490302 0xb6c3ef8a010bfa 0x1fec404831d13f2 0x2c244078801070e))))) (q (q (q (q (w 0x6063c782b106c6 0x49409187130d8d 0x1dbc4e4800505fe 0x6044798a850fbe) (w 0x20043fd87af0f1e 0x1c6a0c0c2b106c6 0x14ec03986210786 0x14a4296892909b6)) (q (w 0x121c246880f1012 0x187432f84da863b 0x1234243831d0cea 0x1440788090c32) (w 0x136e32e89a8863b 0x200a32fc159101d 0x15642f089090a5a 0x2e6462e8a1319da))) (q (q (w 0x1fec404865d09b6 0x136e163865f0bae 0x144a2acc69f1319 0x200a289c4b50a66) (w 0x119c30c46c98a66 0x1c2415b87031842 0x72c33083490cde 0x1b245288a110cf6)) (q (w 0x1fec40487c11bae 0x72e32f84db0bae 0x74410e86c702b5 0x1bac39483b6843b) (w 0xd261138b67185a 0xd242ba862109b9 0x1d0403d88011776 0x1ffc2eb87fb083e)))) (q (q (q (w 0x87430c44678cbe 0x3234359842b0bc2 0x175c3fd88091776 0x197c11381d10396) (w 0x8740a888fa843b 0x7440e58467044e 0x2e2c0a88348843b 0x1fec10e8a511bbe)) (q (w 0x1ec400865f0bae 0x24210ec1cb0ffe 0xce4354897504ae 0x18743a084dc8693) (w 0xd246408a791212 0xafc5b185290a6a 0x201c3fd8809056e 0x1dbc32f85d70b9e))) (q (q (w 0x65403d88010332 0x136c0e587ff043a 0x8740a880fc843b 0x72c3ff807b1002) (w 0x3f63c788030cbe 0x13642af831d1005 0xd8c32585d70cda 0x3f432f84db0ff2)) (q (w 0x23436487fe843b 0x197c07e821d1002 0x197a10ec65f1426 0x232c3ec431d9426) (w 0x186c33885750aee 0xc7449485d70ffe 0x3f607e81cb0cbe 0x3f453c85d30cdd)))))) (q (q (w 0x87415f82b71012 0x197a07ec65f09b6 0x162207ec0fd0436 0x10dc2a641cb88aa) (w 0x1a7c654421b885a 0x1e3c2898024843b 0x10ec1b187f90a1e 0x200432588c31006)) (w 0x9640488a90a06 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(4,53332488495129),(5,1071984270167023791),(6,140750441750690),(7,16979255381),(8,5111783783478684400491807662047400),(9,163),(10,119860593524869),(12,8214613602077204696530230297436181),(13,119860593524871),(14,15504023733),(15,119860593524883),(16,657604719426961424),(18,16711581748),(24,436896998315204629),(26,1139537711398584407),(27,139102516093015),(28,98967322140813),(29,9335092931777203462169),(32,990910679572848773),(46,1108002618469531801),(47,8191250689517230932103),(49,9187478468785342161058),(50,548888),(51,136904701190294),(57,1031445275242340500),(58,1228903),(60,972861642084851847),(61,118211795648564),(70,968391029953863732),(72,9798992004),(77,8412530502476195242009),(82,968366839355875478),(85,9150521906049252991096),(88,122060555886739),(89,136349576364152),(90,9298203974172413665476),(93,436871705521168396),(101,115458788458643),(102,463906499304243245),(103,139102516428953),(104,549493036112060435),(105,68723839320117),(107,574473397570477072627467960454),(109,609134811717862121814629720211),(111,436884902143926289),(112,1044962122512277636),(124,127006345150599),(125,56630687506439),(126,98962824921129),(132,7859128219301800099880),(147,1819522976048488501),(155,37480611406061045989883941),(168,5838675987),(172,16980017204),(180,8389492828),(184,122058341245070),(185,140754200354985),(187,986405427121127564),(192,571992982802449027366036185140),(193,122060220711059),(194,9335043388883439091857),(195,999917326320287889),(201,1121491976270921881),(207,9335169515514951745656),(211,127008962502825),(218,722987208043732520057752944644),(219,224307217989731),(220,127006345052247),(221,213861857525859),(222,633901773896604295776607633568),(223,175654130839355399),(224,118210453455014),(225,563008233712123956),(226,959382182505652317),(229,8560320689428623818916),(236,10773348923201055662084),(237,10773348927599370608644),(244,12148121733),(248,810742502202318980),(249,1044962122311327879),(250,1026919682362613892),(251,1026919682631049348),(255,1031441426616230041),(256,1324114368627277863),(257,8191286722713437462673),(259,9445872502353861918882),(262,127004935749767),(265,1139516821348810801),(267,1035923583082487942),(269,138553297895631),(270,9298280536465791975616),(275,391835709717291015),(276,9335174023513095127209),(277,37480611406062145702838309),(278,127006345150633),(279,999893686149103761),(280,8523368657784918950023),(281,3726688205987186515988),(282,8560226107788530851973),(284,5111741693517791356361587926827173),(289,21341462592),(290,436884902009765913),(292,307042076661112990063823175724),(293,563017030140862524),(294,436884899660726280),(295,1806001728584532012),(297,563009333559468052),(299,15503335559),(300,9297807599672186118169),(302,20771337609745775615891122542405337132),(303,1024079),(304,67627347927078),(305,102266259734690),(307,6913040429),(313,14496768148),(315,105016045478050),(317,68726255165485),(319,1121517267790217412),(321,67103500285672163697148052),(324,66800715545551981398753420),(334,112710680453255),(335,515041091128496350622567727240),(336,981899629007347752),(338,53332488167441),(340,7969952820925654245509),(343,1071953480082833553),(345,35737282355232),(346,17614360175953655691944139750933315588),(348,1031441426750316692),(350,68723436593188),(352,292766964148019217),(367,7674638260566366494760),(371,9076843046387410387110),(373,7969925792727800356997),(378,959370086871089305),(383,436871705521192977),(384,8255234118),(389,9076798001593164652711),(390,4612122914324513988628),(391,15503605935),(392,12752044182),(396,135252682383510),(397,116556353503319),(400,4612176961917619044372),(401,56631425884201),(405,7181180969),(406,16040845503),(407,1135045110847193262),(408,9335178530960543686844),(409,1108009767241474203),(410,68727664451629),(411,15503556758),(421,53332421550148),(423,1117010915222388856),(424,869298644079460514),(426,14905446628855973748768),(427,103915996954786),(428,1777731),(429,139100905914530),(430,136903425990740),(432,8449568166842102784136),(434,1819512527936462880),(436,15369412781),(444,1126006022332702874),(445,7121240438656440869006),(448,15089733919008555704326),(454,3726683684792017559557),(455,32946955232168386186657838),(456,1031448573777354916),(460,67074571862063),(461,4612091385279905546301),(463,454899300049461268),(464,14942245541958624911366),(465,71335183677961894102401192),(467,75566386968450975256559766),(470,932333093527847048),(471,1819512527936544817),(472,14499438108649850052614),(474,17614360282430403414693029087583477799),(475,1459212463857246217),(476,292756517445337105),(477,887298196832829572),(478,896305396087570564),(479,950348591616016516),(480,124804368744580),(482,1139536611954204808),(484,1459212463857246212),(485,1459221259950268420),(488,2231327530823468101064073136324640),(493,67103352950439494349406353),(496,1139537163857371238),(497,1468229559387799623),(498,1468220762757849094),(499,1468229558850871302),(501,75264155684704996872978529),(507,1031430430359199906),(508,1035945575865442438),(509,990909030104408212),(511,391835709247488007),(512,6107619350),(515,8187682863),(516,8117540287063730061449),(517,950348592085876873),(518,14429765779),(520,131407009210574),(528,8191286718314249896081),(531,122105418783589787022729236),(532,125908847075475),(533,15053020595190753755202),(535,923326993851793540),(537,549493036447842323),(538,932334193106534532),(540,30830043577577798159613956),(542,56631426015279),(543,9076843046387410649286),(546,7969930297429825101959),(552,1076480171736342663),(555,8560284660081849057416),(557,7969930302377627287687),(559,118760209064072),(562,1135033011521355909),(564,340319257460493890709275695937201821098118),(565,495443793135919174),(566,4538191810746502094868),(567,1139547611433074881),(572,127008022872199),(580,53331615809553),(583,436899746557460497),(595,14351972260597132320786),(599,14698602694),(601,981902380739747986),(606,138550613057660),(614,1139529467276443853),(626,41875529935112501601807838456560435348),(627,8117436684477937098892),(628,1139528367697231896),(629,8560329701026596184230),(630,1040449725718372514),(631,558512880086581315),(632,1121518367436087494),(633,999917878962077846),(635,127558852821127),(636,972894631594459269),(648,10134519904),(651,9076667374662237569174),(655,1139528367697362984),(656,105562780344361),(657,529895767247655536754450038919),(658,117661972979867),(669,120960574849177),(670,932341890627543176),(681,319781964573900807),(684,1135044010798915776),(690,16913375373),(692,15436906723),(694,53332421550112),(695,4501496501875354517541),(696,59380405968901),(701,1139547059529613432),(703,71637304308265030409142420),(710,8188166191),(711,815247201072857241),(712,563003285440045081),(718,9187550532977523703905),(719,999903581149773966),(720,131404995559591),(724,1071984270166909094),(737,843814),(738,37480722248663321169739820),(740,722987208006830026910370938884),(741,16980025497),(742,12027772588649064611918),(743,68726725288027),(744,15503909077),(745,499771),(751,1135045110847455431),(753,68726255534125),(754,13429788191944442740780),(759,9187514464592851026022),(760,138554371571884),(764,843867),(769,138546787311701),(770,7859245309593845407878),(771,16040706222),(775,35738289143849),(778,127005539819670),(789,9298271529816292950212),(794,139100905013300),(806,12886237208),(807,4612140932571314167849),(810,212951378865835038518750003204),(815,12080611380),(821,138555311210682),(827,16711999701),(830,563009333223759925),(832,15435825239),(833,5132066198220934963634023593050280),(849,1751936540138848260),(850,8707894651364685815941),(851,1769950938648330244),(852,990909028627644563),(853,262462633281657466569179332624),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,563005485268770884),(859,885524789128048197636),(860,3318025),(861,60480387653669),(862,30528476340580330452099078),(863,3186959),(865,60477233561645),(866,127008022667411),(867,25389877416323669033009156),(869,1121518367436087446),(871,12819243173),(872,391858250309730311),(873,6912868400),(874,22542538678277),(875,563005482315620372),(876,127558852329559),(877,69823325080296518278488088),(879,3252517),(881,3350821),(882,3186983),(884,3252519),(885,123615875086324776118198292),(886,127008023134361),(887,3350823),(888,1769972931565568044),(889,1787960941393371154),(890,117108257243269),(891,441403896880578610),(892,1819512527466643500),(893,1842030525603495980),(896,3350833),(898,14499618272979467206722),(899,14794766178158820032578),(901,105015374389413),(904,3350845),(905,26391030702085),(910,436884902009708561),(911,9335160505567052210338),(913,3252549),(914,1076479072627450006),(915,3318085),(917,3187015),(919,3252551),(920,3318087),(921,121510330744965),(922,14942340130748496445506),(923,5704802357),(924,14831853600),(925,125908847091925),(926,3318097),(927,3318109),(928,7248404551),(929,116010624778388),(930,59927746158624),(931,1024047),(932,292763115857453076),(933,95119098388615),(934,756685010740740136),(935,117110136447109),(936,1044962122512515238),(937,972894630655205523),(938,8560329696077518348423),(939,123615100264526885496700934),(942,74357498051326744550580360),(943,963850593599782998),(944,1121523316177797284),(945,684627416702812184),(946,80273342496864),(948,125908376821907),(949,127006345101462),(953,53332018831392),(954,810728206269186100),(960,414377898989232148),(961,5192923322692747408753945948192913),(964,16711999703),(965,986407079945846932),(969,563017030409134125),(970,69521204589670400624230553),(977,9187437903399185727636),(980,1040449725516685462),(982,9224493560170953719986),(984,125908511531156),(985,29140346839060),(986,139102651064468),(987,486444288650321940),(988,1121522215592526022),(989,139104932790465),(990,16711999641),(991,981902929958592674),(994,972895730300928153),(996,307042076661112988414421516332),(997,53331683188761),(998,1031445275242807444),(999,999903583431557262),(1000,12064648062396631973954),(1001,29139474259987),(1002,65289927214908070496624738),(1003,1958013),(1004,534854477731978009061391564837),(1005,238713322386694149),(1006,623991906020796510521049645224),(1010,562985691710398505),(1017,562985690569449504),(1022,56631627538511),(1029,382835106928304134),(1032,1067408640581115924),(1033,19647000139804861551255560),(1040,71939609532131133451681937),(1044,2150098844208105591415721020260358),(1046,8412530547011919970441),(1048,1117012568181407864),(1049,10847144908894574551076),(1050,382835107532316694),(1052,544756488549360165234882478216),(1053,3726679202636424126496),(1054,35738154639377),(1055,1044962122311188646),(1056,1044962122311188649),(1058,1116972980930379896),(1060,37782953658532082238308398),(1066,238718270792957957),(1073,990895282383364229),(1079,8389255239),(1083,136902151127190),(1084,490917101146767368),(1088,22542538711057),(1094,6510092305),(1096,136903627645106),(1097,1139548160517644476),(1098,843863),(1099,1024062),(1100,5839167510),(1101,68725181653069),(1102,679998),(1103,846779545021481100),(1104,382838957635182617),(1105,106115020243097),(1106,68725986926624),(1107,14160683078),(1109,60480052248614),(1110,71335183677961894102368397),(1111,66498742345049960996716628),(1112,1130524467246309524),(1113,959350843269759072),(1114,1040457420017836166),(1115,120960709206164),(1116,84122774044758),(1117,118211795656837),(1118,1157562001754161216),(1119,106115691282594),(1120,65289927088808932613865604),(1122,119307280253012),(1123,119305065365528),(1124,8560320688878397751429),(1126,119307280056404),(1127,1049444273005002792),(1128,977386682524008512),(1129,1062975421309026473),(1130,8338793068526037368872),(1131,127008962699430),(1132,981897982155833478),(1133,1024110),(1134,901203),(1135,127004734316631),(1136,990910679573217485),(1137,15053106172381041803296),(1138,8389509182),(1139,563003285440045109),(1140,122060287959175),(1141,8187789359),(1142,7248404528),(1143,1139527816599248960),(1144,84122707067016),(1146,122060220809414),(1147,113263389139078),(1148,9297848146915528573052),(1150,16040730798),(1151,77682819007702244307738820),(1152,76473782309392211704676384),(1153,901171),(1154,16712007896),(1155,16711876777),(1156,262470492037476332793191841836),(1157,17181909208),(1158,12617949331),(1159,117110606307475),(1160,968383332164452484),(1161,135251876823103),(1162,1328598175166021636),(1163,14496768096),(1164,12953395335),(1165,1040455773300588713),(1166,272378848977474127382822092866),(1167,1153060609606779061),(1168,56630217875473),(1169,77380587498732848208527522),(1170,972861642084778119),(1171,16711852201),(1173,843838),(1174,1139529467276443796),(1175,454896551270359060),(1176,12617949332),(1177,118208238657671),(1178,105015844151461),(1179,119307280253014),(1180,1108004270019068039),(1181,1071984270166769830),(1182,1071984270166769833),(1183,16980025492),(1184,963886881375723584),(1185,16980287669),(1186,9297843613625530097688),(1187,1117010369560707136),(1188,1040457423171911813),(1189,77380587498685011130130452),(1190,745534),(1191,14161330326),(1192,507955),(1193,9298280535365206507668),(1194,46733808001044),(1195,127005405552775),(1196,626467786025566774630070681732),(1197,37480611406061045989883948),(1198,118209648050326),(1199,14429741206),(1200,118761551667348),(1201,20771662150581448055390039675198980142),(1202,8389361724),(1203,6912786494),(1204,8389492796),(1205,274853217714266890215627407418),(1206,454896551270432809),(1207,972865490711019653),(1208,120960776315027),(1209,1139537157682937943),(1210,8117526762517664243845),(1211,1130522268155822230),(1212,129757741392005),(1213,3136216737647807332357),(1214,9298203974172413624516),(1215,9298226493818341236872),(1216,32040223973969267557703684),(1217,454892702644117542),(1218,68726255222820),(1219,12148048020),(1220,16980336855),(1221,1139538264443338957),(1223,463926291520200745),(1224,135252078149780),(1225,8389271631),(1226,5839167558),(1227,16980025491),(1228,140750441906329),(1229,633901773380059439514267467926),(1230,16980025477),(1231,647230),(1232,15089616805076205092868),(1233,486444289657053225),(1234,562985691106377760),(1235,88859811116179601865359365),(1236,68727664549933),(1237,562985691106320416),(1238,77380587498735597725696160),(1239,140750441808034),(1240,563000534983155732),(1241,139102718173331),(1242,6509821969),(1243,140754200363239),(1244,1121515615501484056),(1245,130306959974522),(1246,1787965337157812228),(1247,118207768854673),(1248,563003285440184340),(1249,968378385436033159),(1250,262462935697620342260434788358),(1251,53332488495121),(1252,436871705521209361),(1253,4612122914324849532953),(1254,2150098845719078389479472525000708),(1255,563017029805252677),(1256,9076770979995400183955),(1257,12617949348),(1258,1745043),(1259,6198664521646495924264),(1260,56629546967087),(1261,414377898519330841),(1262,15053020599039849799746),(1263,15235268758),(1264,475423382946137693177195593753),(1265,1783483730447679532),(1266,136902151127063),(1267,75264192600698496165945506),(1268,563009333827764284),(1269,14610298737421724516418),(1270,8560320698774472671368),(1271,68725651431484),(1272,563000536661000252),(1273,77380587498732848476881044),(1274,454899300049428518),(1275,382843355278901268),(1277,103366241173637),(1278,99517749108884),(1279,382835108740366361),(1281,106115557081250),(1282,9335097462319832473764),(1283,2535576054278599099717986134999084),(1284,74357719596936202289545257),(1285,414379000178581529),(1286,4612122915425703338009),(1288,68727664844892),(1289,8389435484),(1290,262473817100029646079260827668),(1291,3910998008641085620268),(1292,70126147029208501911461908),(1293,9335169523761758601404),(1294,6510207008),(1295,1040437078246555688),(1296,130300517253180),(1297,1139516821281816738),(1298,936832844864536709),(1299,136904768659609),(1300,124808999739558),(1301,123314344747336099095494722),(1302,125906229338245),(1303,109411541114962),(1304,626467786025530756280627101858),(1305,7674566190327542120583),(1306,999471),(1307,66498890031566697129222185),(1308,15905701936),(1309,118207634522244),(1310,2048766033420227578026672261546020),(1311,60480052420678),(1312,972865490711117840),(1313,1153060604975915181),(1315,999527),(1316,1121523316177813670),(1317,12617949317),(1318,140754468642997),(1319,118761685827731),(1320,563009333827960868),(1321,563009333827960900),(1322,60480052568102),(1323,136905708314840),(1324,140750441693329),(1325,55531914371117),(1327,16040648878),(1328,33551491928950896100589612),(1329,126454038741016),(1330,436884902143975449),(1332,6913040422),(1333,1139548151188299793),(1335,6913015878),(1336,7248601136),(1337,2535563671855448907461402672087084),(1339,118757994471557),(1341,9076838540034976702526),(1343,972865490711134341),(1345,136904701681880),(1346,869296994543485073),(1347,562979093835259945),(1348,851279296895164548),(1349,103366240837765),(1350,1010196854899879905402200621122),(1351,127008962683044),(1352,126458065182804),(1353,9076843046387410083975),(1354,7822234720708013883476),(1355,126454038765592),(1357,127005539614855),(1358,2535563673063673692250036876181529),(1359,3800484196624749502471),(1360,1031423832416747653),(1361,135255970693295),(1362,135252078354582),(1363,127006345150639),(1365,8560329700476370092167),(1367,53330676531217),(1368,140750441799833),(1369,8117414159882596286597),(1370,56631627399206),(1371,16040648881),(1373,864788446912512165),(1374,684626311486185496),(1376,954842291477291049),(1377,6494006103054195196039),(1378,136901949825159),(1379,60479918317645),(1384,77380587570812985120686244),(1385,401455),(1386,136901949825174),(1387,17181909224),(1388,262474421489161483201370275844),(1389,756688860172288040),(1390,4612122903329531928601),(1391,22542404493329),(1392,1139532215585603648),(1393,1040437628338716822),(1394,563005482785480745),(1395,64986330637898063820193927),(1397,35738154770464),(1398,138555176976576),(1399,127558852403350),(1400,120960709206197),(1403,139096341872727),(1404,382843355748802580),(1405,2150190453584585897409895756611588),(1406,105561505751093),(1408,959366238379032738),(1409,901211),(1410,15053038618386631368770),(1412,1139528365549494324),(1414,1126006022332702901),(1415,1026918033095172228),(1416,37480611392548597437677612),(1417,77380587534779238151618708),(1418,14429888659),(1420,9150454357554480742416),(1421,3173137230899041058820),(1422,127008492937429),(1423,454892702778163205),(1424,15053020599039849676832),(1427,14429986997),(1428,307041169708493863709275947074),(1429,436899745752408125),(1430,10805051408),(1431,117658549403664),(1432,8117540287063797440645),(1433,1117015317564457080),(1434,6913040454),(1438,67405289081771745413832844),(1439,936845490254913669),(1440,87971199107205),(1441,722987208486467894123423760388),(1443,50583239294995),(1444,15089995133836673368108),(1445,7121298999747663904913),(1446,118210252152982),(1447,463893304023654407),(1448,6494033124651959435400),(1450,262473513614020486333089488900),(1453,16913301571),(1454,8389435452),(1455,68726255525973),(1456,9298185950425772728384),(1459,3099395315889445421062),(1460,972895730905170070),(1461,563005485268770852),(1463,68725651243067),(1464,563003285574426644),(1465,67077591769147),(1467,168797668231353642107220548742852884512812),(1469,56631425687559),(1470,382828510462550021),(1471,59380540940324),(1473,118761685926023),(1476,139101174407332),(1477,55531578957860),(1478,11732678730511248998446),(1480,118210252128422),(1481,107),(1482,532539),(1483,70126220933327874010955926),(1485,9445602263833949520017),(1487,56631627014151),(1489,67076719501344),(1490,9187509991782569017477),(1491,68723839295520),(1492,108312969494662),(1493,16510115990),(1495,414377896640176147),(1497,454889953395154949),(1498,127008023158934),(1501,47833453633555),(1502,959366238378950809),(1503,7382483003),(1504,2515281263158676100723159224303636),(1505,1139531116745236676),(1506,995413179688255574),(1508,14295769269),(1509,1468220762757849127),(1511,32040297760945562395926534),(1512,7674638247921714298889),(1515,6912925718),(1517,9335178530961013194914),(1518,1026924081281597608),(1520,887268506998317097),(1521,1121517267924459668),(1522,1004420928095387712),(1524,68725986992160),(1525,139103590523025),(1526,88859811093664354722439204),(1527,1819512527936528437),(1528,486444291670548557),(1529,7859209291242790887558),(1531,1108004270019068111),(1532,1044953874766020741),(1535,1643868844672458756),(1536,17614238553303206038001818550547980308),(1537,8389451838),(1538,136354877882488),(1539,563006585048670249),(1541,463924644199129120),(1543,720660063086346375),(1545,563017030878896181),(1546,981902380739747991),(1547,140754200223897),(1548,1139532216055480416),(1549,7859069662060277170216),(1550,8188125263),(1551,1024103),(1552,68726859538480),(1553,391830761445163027),(1554,127008090284179),(1555,972877036053012613),(1556,972895727750684820),(1557,6198795142532256833576),(1558,25390246427772384673071110),(1559,59380137992209),(1563,32040297616812779986280454),(1564,972865490711117959),(1567,8412530547011919970436),(1568,9335178527112722612397),(1571,1121526065091354820),(1572,6457112614906776092808),(1573,9076770979996407218326),(1574,815243901531111464),(1575,1121523316177813639),(1576,1116976830026424440),(1578,74355948470780806523027496),(1580,1044961022799421573),(1581,140754200355045),(1582,999503),(1584,1153058400650428512),(1585,136905708339415),(1586,16711983319),(1587,125906229543045),(1588,68725987041312),(1589,507951),(1590,12752044167),(1591,7969961813278951940243),(1592,563005483121025065),(1593,990910679573217413),(1594,1040424433796546693),(1595,120960776315013),(1596,1139540462862303342),(1597,712771),(1599,1071984270167023831),(1601,17181909223),(1603,55529833930793),(1604,1031443076219551892),(1605,70126147096801536703266948),(1608,972883632652976264),(1610,68916741526723104842367124),(1611,32989308690452),(1615,8560329700476840345736),(1616,14647165178680061501444),(1617,9076770979996205965462),(1618,843827),(1622,6912925781),(1624,16040845486),(1625,9076798001593970114695),(1626,843843),(1627,15089828501747556081668),(1628,139102651064525),(1629,6509764625),(1630,74357129229057803783684231),(1632,16711983320),(1633,1153060607593439420),(1634,118761685901447),(1636,1031445275242569881),(1638,53332421533776),(1639,1031443076219043987),(1640,1040457421158686884),(1641,7969930297429825101957),(1642,16711983257),(1643,9335097462319832506541),(1644,60478508769321),(1645,5369094183),(1646,127008962322565),(1649,887297097791094932),(1650,1108005919353659542),(1651,843875),(1652,680015),(1653,118757994471559),(1655,968378385436033174),(1656,8388993063),(1657,1022438075987951764),(1658,1044962122512343215),(1659,9335047913926496157736),(1660,981901280825409620),(1661,127004733792278),(1664,9150544409203177455736),(1665,127006345150630),(1667,887308094182588581),(1668,10847149439983603220486),(1670,292763115857379348),(1672,6510190624),(1674,810731502253547541),(1676,65894242622850078675615876),(1677,720660063086346385),(1680,66498779121451115710955668),(1681,15906668685),(1683,869299194305052817),(1685,87971199090824),(1686,247613700556247612757293187076),(1690,11745411222),(1693,11745435798),(1694,15089914069593136472110),(1695,1130524467044843668),(1700,12839492372788973043793),(1701,68725651284021),(1702,136904567357609),(1704,29139474219027),(1706,1116976830227726456),(1709,53332153065504),(1710,36876037932891126331088940),(1712,981897982156013608),(1713,19948751844240868136501252),(1714,2028404386586195586886435954900998),(1715,32038674249289998237229062),(1717,119860593524832),(1720,9076798002144061571219),(1721,122060287959187),(1723,454892702778335252),(1724,1044931881915957381),(1725,1153058409240379416),(1726,990909026882756758),(1727,7231862348606625349765),(1730,120960574496901),(1731,1022421581635739802),(1734,3726656680787848798233),(1737,68726724976693),(1739,60479649480721),(1742,3726656680787848798228),(1744,382835107062530056),(1745,67623992074276),(1746,108308070047764),(1748,454917444138770437),(1749,463926292795170823),(1750,13355507813),(1752,382843355748802585),(1754,2150190453584401461496005454520324),(1755,68726389776420),(1756,14905446628856040955950),(1759,12953370777),(1760,563000534983155748),(1761,56631627382820),(1763,7382507579),(1765,103908211294240),(1767,130857387729111),(1768,4612122903328927907865),(1769,436884902143983641),(1771,68726725238869),(1773,5839134799),(1774,68727664918605),(1775,68726255288356),(1776,1139548160517701825),(1777,6494042131851214160008),(1778,139103590605013),(1780,144128933447737351),(1781,2231327530823467925401694684643334),(1782,1819512527936544812),(1785,125906699329705),(1787,12819202210),(1798,815235105438089240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a218ec1df18e9 0x2a74296839b0e8a 0x1d1c5d1855b1a22 0xd2632e819b174e) (w 0x236c1cd860912d1 0x15745d185350a5a 0xd4407865d0ff6 0xeaa1b1c55b0296)) (q (w 0x1ebc0c0869d1042 0x17cc1bf84d9004a 0x1dbc01a880f11b6 0x1fe41b181950332) (w 0x203c3fd88090692 0x606401814b006a 0x16dc40787d71279 0x604400815907de))) (q (q (w 0x9d45e8876e8693 0xe46838adf0442 0x29ca1b1c7df038e 0x184c132831f056e) (w 0x17542f889690cea 0x19743368463085a 0x25f41b185828877 0x202433688e50876)) (q (w 0x1ec3ff87df0ff6 0x23f4240865f085a 0x7e4108859b0c0e 0x20041a485f30ace) (w 0x60440088d70302 0x20044028dcf100a 0xd243ef80fd0302 0x92c595889680f7)))) (q (q (q (w 0x200c32e87ff0a66 0x14cc0e140fd8cbe 0x200c4048159101e 0x1dd207ec0fd0ffe) (w 0xc4417882150dea 0x191c44b8371062a 0x3f40468b09101e 0x1ec3c78025101a)) (q (w 0x9603d878f0266 0x944038c1f0cbd 0x155c2238674804b 0x16bc3ee407b8a6a) (w 0x185c13586aa811b 0x11244e740fd8c22 0x60636a86c682b3 0x1e0038bcf1775))) (q (q (w 0xdc0e1c005109d 0xd8e31689908693 0x10ee50184e71bc5 0x1f3a233c1a30539) (w 0x136e54282d9117e 0x69e10581a71a05 0x242276c4ed0831 0xc0452342318462)) (q (w 0x144e1748bbc8603 0x2422afc35f0049 0x33ac0b08a7f01fe 0x2422cdc50f035e) (w 0x166c09685e194ee 0x166e28781af19d6 0x197e433860310b1 0x180a328c5b90ca1))))) (q (q (q (q (w 0x3d4330c00f16e2 0x46408380908cdf 0x13e608c84f88ce3 0x242186c0f50619) (w 0x2f8426b467b89f2 0x242339c5290ce6 0x141436283ef088a 0x57c0408090888b)) (q (w 0x11544cd46ab94fe 0x24cc04846c788a6 0x642364cc2718de 0x125445f801b0a9e) (w 0xdec05f80c7013e 0x51403e80a9053a 0x7bc0448d7e8dab 0x4c36a809107ae))) (q (q (w 0x141436446f5962a 0x1c0e17880908d93 0xbc436284b10f29 0x24cc0528a7f0122) (w 0x1c2609d8505014b 0x10ea38dc4fd0e3d 0x62238fc089013a 0x10ca0c6c18d08fe)) (q (w 0x52451d443385ca 0x1d1609e809088ff 0x16602c80570621 0xbf23b7cbc90049) (w 0x1dd61a3896904de 0x197a018c03116e1 0x12f43d3478f9792 0x1e564518024897b)))) (q (q (q (w 0x2ca227dc7bf09f5 0x25cc42f47af9a22 0x1f3e57b885a8f83 0x1c6a3eec12902ad) (w 0x237425f471b8c92 0xd261a4885c8fbf 0x2dfc6e1844b076d 0x1fe629a8a068897)) (q (w 0x941a18a210745 0x1ffe19d88a08ff7 0xd561598db906a9 0x3092400c5030cbd) (w 0x68c05f48038a06 0x201e1ae8796900b 0x202617c80eb1ac9 0xe8a10ec3870439))) (q (q (w 0xa140be480d8be2 0x9f40be42858aca 0x20341428583115a 0x4406e83cf0a9a) (w 0x14242d6856701ca 0xe1c34f8173043a 0x10b44064285803a 0x19ac2ef8255087e)) (q (w 0x7431f82850c7a 0xbc42d685670b3a 0x5ce1c3869f02e6 0x10c421f83fd12f9) (w 0x13dc0488173086e 0x8742d685670c7e 0x1fea0b9c21d0a06 0xb1c6e842858a66)))))) (q (q (q (q (q (w 0xa143cb87e70863 0x140c4a4865f03da 0x5cc287850919ba 0x942d68567043a) (w 0x140c64f4173803a 0x33d41568804843b 0x106452f83eb0932 0x5cc4c5859d083a)) (q (w 0x2cba142c5ad0ace 0x100c14f80f50772 0x3d41dc8779070e 0x1254303429f9096) (w 0xa7c2d384170422 0x3d414283b90ef2 0x87428f84e91096 0x252401c81ed0066))) (q (q (w 0xd42ce863f07ae 0x942b381730b5a 0x68c0624285803a 0x3141dc8778818b) (w 0x98c502803904ea 0x23f423e848102e2 0x3d409e86150c0e 0x159c28f84e91096)) (q (w 0x7401280350026 0xa14048880305e2 0x16b427b81730b3a 0x337407040c58ace) (w 0x13aa062c5ad018a 0x335406240e18b42 0x14246a68682818b 0x159c00e863f018a)))) (q (q (q (w 0x1eb2062c1730b5a 0x7cc5d482f10962 0x15620b8c5ad0ace 0x5ce00e814b006a) (w 0x20940b98a0d1029 0x74012814b006a 0x316c007869e82e7 0x5cc3c88a2706ba)) (q (w 0x319440b41738b5a 0x1dda062c0c502e6 0x30c4ff87e71392 0x15943b08405038e) (w 0xb84090845908aa 0x2bbc1d1880d1492 0x33d410882ad1546 0x1a6c541863f04a2))) (q (q (w 0x19dc00e802518b6 0x30e2d685670b3a 0x37418a839d09c9 0x18f407180e502e7) (w 0x18fc1eb843505e2 0x159c2ce8c5b0d36 0x25f412a832f0b5a 0x297c2168c4f101a)) (q (w 0x7433b80c30c0e 0x4c2d685670b3a 0x30e0628c5b0d36 0x4c2d689e7034d) (w 0x3054292817281c7 0xcbc31e88910966 0x10b421b880d04aa 0x7431f8aa30c0e))))) (q (q (q (q (w 0x167407186770026 0x16b462d869b0ace 0x25241ee823881cb 0x1e643b1899507ae) (w 0x742b38cd509ee 0x316c34d80e30b5a 0xc2a0b9c0e505e2 0x3842d3843f08fa)) (q (w 0x30c072880702e6 0x31454180e30cee 0x16b42b3863f0b3a 0xccc01e817c8187) (w 0x15942f5826303e2 0x1d844be801108ba 0x168c50183fd188e 0x16b42b3863f0016))) (q (q (w 0x1a6c5418013003a 0x28bc571400b98b6 0x1d844be85eb0472 0x4c2d68567188e) (w 0x4600e8c5b0d36 0xcbc31e8c1510ed 0x94412a843705e2 0xf5c406843f0122)) (q (w 0x2c00883cf07fa 0x18fc426849d09ee 0x1a6c54185ad0ace 0x19dc62d885b003a) (w 0xcc10e400b98ca 0x74623828103e2 0x31fa008c5ad0ec2 0x297c4bb403d8b5a)))) (q (q (q (w 0x160c1d1817104a2 0x31600e85ad0ace 0x31422c8ce51ad5 0x51c01e85030e4a) (w 0x46061863f0022 0x216a01ec61f1825 0x1a7c63040c5806a 0x30c005856b0b16)) (q (w 0x386007885a8017 0x2c0628a2706ba 0x30c00e85ad0022 0x69c27b88b48017) (w 0x2e2b385ad0016 0x21042d28ab71235 0x4610585b50c7e 0x834061c13d0781))) (q (q (w 0x37dc105831d04ea 0x31631c822d0026 0x3146bc89570185 0x241400880670416) (w 0x1aa404840118b6a 0x3a4339406792ea 0x30e0e78a510f6e 0x242062ca351211)) (q (w 0x59a071cc7712e2 0x242072c7a31856 0x44408088b91536 0xd1437d417185d2) (w 0xf601e82f882e7 0x30e2eb80c315c9 0x5f651b85290c9d 0x243404881431535))))))) (q (q (q (q (q (q (w 0x4c18783571496 0x4cc4c841a785d2 0x8761be8aa6841b 0x8c211cc69f1905) (w 0x15244d98c7308fe 0x9d637588e28463 0x66c0aa8d511635 0xa16126806d00e2)) (q (w 0x9214fc54917c5 0x8741a842ad8136 0x25b2185c2e91496 0x31b218ec2e30676) (w 0x1ef43ce432f86fe 0x213c007887d141a 0xf22199c67710ba 0x278c3918ddf02b2))) (q (q (w 0x2b940788347067e 0x28d45b588070dae 0xd760e78b930cba 0x197c1cec7bd0069) (w 0xccc33b82f306ba 0x205a1aec00b0f12 0x1e6434d80f5050a 0x73c2d987bd136e)) (q (w 0x212c415800b0666 0x197a142c7890cee 0xd74425828516d6 0x1e2419981cf0cee) (w 0xe743f442858016 0x28343de878c8667 0xccc3fb86770fce 0x4417982850fd2)))) (q (q (q (w 0x2fa43fb42858f12 0x66c33b851f0fce 0xdfc62a43338f1a 0xccc3f0830b187e) (w 0xba4009863f0f7a 0x1e640b8820c8667 0x8e204dc63f0136 0x1b44e6417189d2)) (q (w 0x2f74132815b00e2 0x24fc0748c2306da 0x214c413819b058e 0x2b5c34f800f102a) (w 0x26c3de81710b66 0x15da0b8c3330cee 0x27942eb84df0c42 0x1a6c32f8b71109e))) (q (q (w 0x274c0e385b315ae 0x87461f835101d2 0x19dc04d81710616 0x9419982e90026) (w 0x440058789050a 0x1ef468a87b68137 0x21a40d380250bae 0x1e2442d41718fd6)) (q (w 0x5c60b88873001e 0x440b886771099 0x33e2005c09b0016 0x2a52008c5430a96) (w 0x144405409b822e 0x69e1638c2082e3 0x294a106c89b1211 0x13fc267421d8bae))))) (q (q (q (q (w 0x114420d42398952 0x242142c4191276 0xa7e14f89b30232 0x2da2070c0e11099) (w 0x12ac3c5430b826a 0x27a43ec89848667 0x2a4c55543518bae 0xe7608787e686bb)) (q (w 0x10621d1c10d0049 0x34621e0c3f31526 0x18414243eb802a 0x13242bf405780ae) (w 0x1043a140618c76 0x2362020cb31023a 0x205a00fc01f0036 0x92142c815001e))) (q (q (w 0x6c1f5435786ae 0xfae2fd88488037 0x212a1fec5030fd1 0x2002201c5090a06) (w 0x152c00f441b8a12 0x151400f44358a86 0x3641dd44b38a7e 0x3662678c730a4e)) (q (w 0xeee4d184430c31 0x35c2221cc1f1039 0x14d448e44c98962 0x19742b18c1d1426) (w 0x7545bf44e58bea 0x15441ed44eb8bb6 0x152463b43db8f7e 0x14fc23484d08a4b)))) (q (q (q (w 0x307c3f744698cce 0x1f9a29fc00b0a4f 0x1fdc1fe8509001e 0xd7c58645438a7e) (w 0x153632887ec8a8b 0x14fc3fb85430f75 0x7160e280248a87 0x35843a6816b0319)) (q (w 0x57c4b08a7f0102 0x920c6c10f0a16 0x121416f455993f6 0xfa4282830a8acb) (w 0xc2e1f4830a8aff 0x23a4279813f0e99 0x1fa22cec4fd1176 0x16b63fa85a1800a))) (q (q (w 0x34822d9c5730985 0x1eac6c2810f15b6 0x153c47480d88b6b 0x32e445b8d610cce) (w 0x33dc3f484a909fa 0x1f9c3d587f713ae 0x35842a085b481b3 0x142c0878961035e)) (q (w 0xdc4099818c8bbf 0x6bc2ef8437112e 0x3040578732831b 0x2740bb82a11072) (w 0x95c3a680890232 0x1db43f78b2d13aa 0x6343c68cbb183e 0x3063f583870f56)))))) (q (q (q (q (q (w 0x150c3fa84b501b2 0x1fa427e8cc481b3 0x150c3fa80c113ae 0x13f406c80e3096a) (w 0x1fd406089d70fd2 0x1fdc2a484b50a86 0x12c43a640c18182 0x3663d5847f09f6)) (q (w 0x6360448cbb0ed9 0x9b430e8b730699 0x3d46d884c113ee 0x1c1c49f870d004a) (w 0x1fb435a8ac70fee 0xf0c01f83d70696 0x14143c6818d082e 0x11d406c87eb17f2))) (q (q (w 0x10dc23185f308fa 0x10fc2d181f3085a 0x1f9c1c387f10fc6 0xfe1f786490182) (w 0x358415084571071 0x6c404e85510a9e 0x1eac0c68cbb0eda 0x1fac31b878d11ea)) (q (w 0xfc31b86ed07de 0x5ec16c828881b3 0x358450180a1074e 0x1eac2a8816b0c2a) (w 0x18e431882f303ea 0x23d465d876d0362 0x159c1f7847f0fd6 0x63631b86ed0f1a)))) (q (q (q (w 0x7ce012835f1219 0x1d340f9854f0319 0xfc31b88f501b2 0xcb449d40d987de) (w 0x23d406c82151386 0xfbc01f86390c6e 0x188411989fe807f 0x15da06cc0f50c46)) (q (w 0x1f9a0c6c5db0d76 0x7d625c81f38182 0x1f8c2ab8ccd1651 0x12dc2ab42338fe2) (w 0x15d42ec86090466 0x1fac01282f903ea 0xc943fb86271712 0x19942e9869716ba))) (q (q (w 0xb8c17b81c70bf6 0x155c295838f0ba6 0x1a4c2fe85fb0c12 0x1a444b541f58fc6) (w 0x1d32119c6650cc6 0x11447b816b0146 0x242437c84630d5e 0x5e4119861715a6)) (q (w 0x75c07480ef02fe 0x1f8c17b82f90ae6 0x187c2ed85d90fe2 0x7d41b386650cc6) (w 0x6542ab85290fee 0x2b4c30b40a38aba 0x1fc4051895b0bfa 0x7d433285db070e))))) (q (q (q (q (w 0x3d44df878c8147 0x1c441a682f901d2 0x28c24889dd0eda 0x7d430f86630cca) (w 0x176c1c387f10fc6 0x1fac3fb84b50a3e 0x1f9a051c5d703e6 0x144eb41d78b42)) (q (w 0x277424889a083e7 0x117425683fa83eb 0x1d542c0874d0212 0x159c1e98c5912fa) (w 0xac6ef41098b5e 0x26f42b8815b185a 0x175c2e789eb000e 0xd0c6d18c12800f))) (q (q (w 0x16040e380250baa 0x159c1e98a8f0212 0x1f9c00387ed0b5e 0x1244243876d000a) (w 0x1fc43f1819b091a 0x1fd42c584850cda 0x2bc401240078016 0x46e08d80248213)) (q (w 0x1532119c4d907f9 0x1fc43f1869f09ca 0x13642a1800b0fde 0x8ce3fb82330c82) (w 0x46c144c50912c1 0x4843218990864b 0x2840d18a32865b 0x157424280b70eda)))) (q (q (q (w 0xd0c0cd839700d2 0x1d340ad85430fc2 0xa240748119020e 0x2de2a187e10336) (w 0x2dc3c6810f0511 0x9ca05bc7f7064a 0x1382144c14b1372 0x31a407980ed15b2)) (q (w 0x66c4f0832d097e 0x1f843f882890f1a 0x2c3f784410a86 0x1f9c3fb8533093a) (w 0x3b611987e9016e 0x26c2144c6610fd1 0x43401283258686 0x3b40748288821b))) (q (q (w 0x2de11980b70fce 0x1f843fb85330219 0x3b61ce80e90a86 0x3132086c1451899) (w 0x35842a884f307ea 0x272c012810d19ca 0x3b43c680b70fee 0x43632085430fc2)) (q (w 0x1b2c651854f1ac1 0x1f9c0a384a90c82 0x92086c0b7021a 0x1fe446d432d95aa) (w 0x2b742ad83731a1a 0x1f8c14487e70236 0x66c074800b0fde 0x432144c5430fc2)))))))) (q (q (q (q (q (q (q (w 0x1e3414484d907fa 0x2da2076c7f701da 0x1eac6728d610f7e 0xa262a88d60821b) (w 0x271c3b6435f8a36 0x150c3f082a9073b 0x1f41ce43f58a12 0x134c20a84ad0e9a)) (q (w 0xe7628485430fc2 0x1fb21fdc0090f19 0x11cc23b87b9043a 0xbb61768024843b) (w 0xfd41ce83c30439 0x11dc29480ed0fee 0x2dc28d8d6108e6 0x195c2be8c3e843b))) (q (q (w 0x18b426b80410e86 0x142401284d10c76 0x32dc0788d0c8083 0x14b429a89090856) (w 0x156c56e837306ea 0x66c23187f10fc6 0x1d321cec5430fc2 0x10ac359804518ee)) (q (w 0x156c07580f10a6a 0x66c1ce8c6902aa 0x150c3f087f10fc6 0x1eac6be439d88c6) (w 0xe743c684df0242 0x1fa4268849b095a 0x142426884ab1ac2 0x2dc3fb821d0082)))) (q (q (q (w 0x290210ec23301da 0x1e340d08be9033a 0x26e42a187e11396 0x8ce2a187e11396) (w 0x190c4c8813307f5 0x9429985430fc2 0x1fdc10e87e70466 0xd443f6421d81da)) (q (w 0x3b428484d707a6 0x1fdc29987e70a52 0x1f841a180408467 0x14cc3f385290a86) (w 0x1063fb80ed0466 0x1e34076850d01c9 0x6743b681950336 0x1e2072c5430fc2))) (q (q (w 0x66c3c6874d1372 0x150c3f0819d0eda 0x1e41508a2480f3 0x2bc072821b0162) (w 0x1db4076821d086e 0x1f840cd878d033a 0x9dc05f40798a86 0x1eac0c940b1831e)) (q (w 0x10c1e189f081cb 0x2c405680e504fa 0x21404e81750672 0x2160b7876d0f56) (w 0x14743a682f101cd 0x2b6c0c582830152 0x6543d587e7010a 0x66c3c6819d0eda))))) (q (q (q (q (w 0x150c3f08d6102de 0x2142868332810b 0x66c3c680791ac2 0x2dc2a187e10fee) (w 0x156c020821d01da 0x292c01240418082 0x17f4203861680f3 0xb8c5ae8808810b)) (q (w 0x2c632e8335067e 0x9205bc26f14e1 0xc1401240e583ba 0x3b60f4802481cf) (w 0x920c5c3190049 0x454012418f8606 0x64e1838024822b 0x47a0eec3090049))) (q (q (w 0x45c012411f85e6 0x4160828024822f 0x92080c1010049 0x47401241118222) (w 0x78e0f18024823b 0x920f4c2e90049 0x7ac01241e583ca 0x7be0f7802483d7)) (q (w 0x7da0f8c2f303e1 0xdb401241f785e6 0x8ce1b58024843b 0x9213ec91f0049) (w 0x2644012428393a6 0xc0e4ce802485d3 0x92182ca8b0049 0x27f401243079486)))) (q (q (q (w 0xc6655280248613 0x92199caa10049 0x2c540124351964e 0xdb6416802486d7) (w 0x921cecb4d0049 0x27cc01243f5927e 0xff6580802487f7 0x9220bcac50049)) (q (w 0x313401244379992 0xda61b48024887f 0x92220cc670049 0xbcc6454457992a) (w 0x12c64c38024893b 0x9225bc9310049 0x2fcc01244b9949a 0x13863a7802489bf))) (q (q (w 0x9227dca2d0049 0xbcc68a451b8b96 0x153670680248a3b 0x922becdf30049) (w 0x250c012458f8b1e 0x168e17989588b43 0xea2e5c9970049 0xf14012403b85e6)) (q (w 0x176e3528024878b 0x9201ac2f30069 0xbcc54442f585ea 0x17ae3a980248bbf) (w 0xe2316c90f0049 0xfdc012403985e6 0x17602e802487ef 0x9206bc0d70049)))))) (q (q (q (q (q (w 0x2574012401d803a 0x236179808c8c63 0x92179c7430049 0x1b2401245138a26) (w 0x12f625e80248c7b 0x9231fc78f0049 0xd8c012464f8dea 0x26e04d802486c7)) (q (w 0x92030c0610049 0x167401245458a8a 0xf1c4aa8b1e804b 0x130431289fe8b3b) (w 0xa601480270ccf 0x19ae42b800b10a1 0x59407f80810ebd 0x2522339ca7702c2))) (q (q (w 0x16bc2d186778ace 0x17322d1ccd10ace 0xbf2341c5630bea 0x1d7a348c0f712f6) (w 0x7a352c143027a 0x2152354c5410a8e 0x1f0c00646b581e2 0x16dc10582e6801b)) (q (w 0x19ac007885e8d77 0x1f415488448d93 0x35c31b8c888553 0x104c20e805b09be) (w 0xcf40b9405b8bd6 0xfbc669844481af 0xcf60ea8db682e7 0x161a222cc771a01)))) (q (q (q (w 0x135c31b81130bbe 0x41c2174113899e 0x23043b144df98ee 0x5ac04845df8c9a) (w 0x26f468889ea8bd7 0x2132365c0f1029a 0x21cc3e3885b0e36 0x185c6ed82488deb)) (q (w 0x1dbc4c18b030c26 0x209442c84ef13ae 0x1aea124c6f515ee 0x2214323822d0c72) (w 0x376c22387c914aa 0x92458186130c2e 0x8b637a8af709de 0x117a124c00f0c05))) (q (q (w 0x1284351445f8a0a 0x1e6c28e806d0982 0x1d6c39383cb08be 0x73422385e50eb2) (w 0x87c309861700d2 0x51c1ce89830446 0x924417885b0fd6 0xb540d283a488bf)) (q (w 0x288c32481470a2e 0x92422f87c710b6 0xa6440c822d10e6 0x9041ba828f0526) (w 0x373a116c3710516 0x18bc073445f8822 0x1e1458c8b508a2f 0x72443c460384aa))))) (q (q (q (q (w 0x42c07f842e8c5f 0x1aee1a18bc4885f 0x24220bec34302f9 0x1b411246f59746) (w 0x16f40f285888e0f 0xc5c60981e88e1b 0x17d432e8a5503f2 0x13ec45c47118bae)) (q (w 0x24dc099867289f7 0x1a142f846738342 0x1c96176818e8d0b 0x1d0e19c83a3096d) (w 0x1d3e0f283a30961 0x346a3a9c71d10b5 0x1d4c3bc83a3035a 0x1d0c3a787e909f6))) (q (q (w 0x1d0e45c815c89f7 0x7740f7875f0102 0xe8c3ca855f05da 0x205c0d784fb102e) (w 0x43c15c42ed89f6 0x161c14380428573 0x352c0f9404383da 0x29ba143c7e90fc2)) (q (w 0x370417b88850c46 0xdc2f88587038e 0x111c06685c489f7 0x371c3118a7106ea) (w 0xb1c307896519b2 0x217c40b85f50b26 0x205a27dc56b09f6 0x14a427d84dd0d76)))) (q (q (q (w 0x167a143c529050e 0x223c60183710266 0x126c14388830a92 0x1cc23d842d07ba) (w 0x18141de86370086 0x16e42d783ed08ee 0x7fc1e98415083a 0x142c25487690816)) (q (w 0xfb43028c910026 0x4c205850b082a 0x64a0ffc3d30ed2 0x7fc0f785db0d0a) (w 0x18141de80730086 0x18dc31d842d07da 0x4c205850b082a 0x6a039c3d30ed2))) (q (q (w 0x1da425580730a8e 0x7fe57587f480e7 0x1ce1e980730a75 0x1b4a00ac4710029) (w 0x233c40e82878a42 0x142c6e083431922 0x155c43943bd838e 0x10c2f88587077a)) (q (w 0x14a4242840b0ad6 0x25f424a8013098e 0x11c404683d30c6e 0x1da425584530036) (w 0x24941df404380e6 0x102c28584c70086 0xf4c29d87690026 0x1154238801a8087))))))) (q (q (q (q (q (q (w 0xf4c2de88d30832 0x102c25586370a16 0x23603987690026 0x106424e898b0029) (w 0x44c19840158c6e 0x18cc00d84b308aa 0x44c34643318956 0x1862089c6330a92)) (q (w 0x1fa43bc83bd8592 0xef43c243bf806e 0x44c2ea83bf0fea 0x542dc8331092a) (w 0x12a428583d30086 0x4c03984850816 0x5604687690956 0x155c3f5828710d5))) (q (q (w 0x16bc29484850f2a 0x6c24a84710832 0x23400a843708a6 0x18ec255840b00e6) (w 0x142c3b483d30026 0x10e24a845a802b 0x1f3200ac0150571 0x9643d340738236)) (q (w 0x1e640cc8778811b 0x6a089c08d006e 0xe6a00dc4ad0956 0xd0c01e425980f6) (w 0x208c0cd8870807b 0x3012143c0150f4a 0x41c66742b98cba 0x10e03e8042820f)))) (q (q (q (w 0x136c23b82a90829 0xaa624a80af0156 0x133c071829d0035 0x4c08382a90d52) (w 0x1e14143819507a6 0x543d288710332 0x22fc0a181888037 0x1f400f860302de)) (q (w 0x65400980a9053a 0x21c40cc8785050e 0x19a083c0150f4a 0xdea154c0910e3e) (w 0x41c24a80ab0286 0x65400982a90152 0x21c40cc8785050e 0x1dba083c0150f4a))) (q (q (w 0x361c2c381750072 0x22fc2f8835302da 0x2ac16c8a8505b6 0x132c2a38549092a) (w 0xf4c00981070d52 0x6643c28287032a 0x6c00a87a510e2 0x2754048401b93aa)) (q (w 0x41e044807d0073 0x1e14248801b0ab9 0xe72083c10710e2 0x46c3d8417588fe) (w 0x79419c81fe850f 0x18ec26282f3031e 0x1cc3b788230036 0x1cc08d84d680e7))))) (q (q (q (q (w 0x372c0c7407387a6 0x208c163801b03d2 0x25fa0ffc11b0ede 0x16f438683c508ba) (w 0xf4c03981ff0fea 0x156c4384073820e 0xe020ffc01b0a52 0xaa647186eb044e)) (q (w 0x24408c88a70f99 0x27b41ee83f30852 0xf4c2b385af12fa 0x7fc39d8865020e) (w 0x221c42182a885b3 0x1cec432888f0036 0x1fd43d2887103fe 0x1372179c073002a))) (q (q (w 0xcc62fb83df147e 0x10a408c89190121 0x1cc4478a191046 0x33cc07482f30b7a) (w 0x71c1c881ff07a6 0xfe41b0435385e6 0x16f44bf842d08aa 0x25e405989de86c3)) (q (w 0xf4c1bf836111a6 0xb640ff873b020e 0x119442240b385e6 0xd0c17e80e90852) (w 0x223c03980b31046 0x2ce1a982f303fe 0x1abc1c983af1349 0x208c1a182fd01e2)))) (q (q (q (w 0x210c05980451232 0x1e943e982f3110e 0x1cc4478353002a 0x3c40aa40b38036) (w 0x543d280730036 0x2464350820683ff 0x4c0ff81211a76 0x2cc2a48429108a)) (q (w 0x1c40ad41ff8046 0x6c0ff87f505b3 0x543d2807301e2 0x1fd4490878483ff) (w 0x16f424284951106 0xfa420c84150b5e 0xf4c39d84fd033e 0x208a083c0b3020e))) (q (q (w 0x1abc00d888706ca 0x3ec42181ff02a2 0x2cc039803b1106 0x543d2810710ca) (w 0x6c1c382428037 0x3ec0a889bd0e2e 0xec44181ff1086 0x543d280b300e6)) (q (w 0x7ca00dc10710ca 0x258a01dc5f511b6 0x1f840048b950a5a 0x1f8c3f8886f0182) (w 0x19743f5807b0e8e 0x1c3f7400983e6 0x7cc0cd803b0aba 0xee06087e0800f)))))) (q (q (q (q (q (w 0x242718125000e 0x68467140078fd6 0xce41b18965038a 0x7a40f9811505ea) (w 0x1e3409980070f1a 0x14a42da4009800e 0x68401d834312ca 0x1c3c6800903e6)) (q (w 0x265d386f4800f 0xe5c29a852d04d6 0x2594609819b0732 0xec060c65d0686) (w 0x41e3f887e30fd6 0x13420cfc54f0511 0x140408784a90a52 0x1c3f481070f1a))) (q (q (w 0x19e41a1803a820f 0x42201dc65d020e 0x41e00387e90a8e 0x41c0cf87bf0049) (w 0xec00387e90f56 0x942a08108804b 0x9601d80070fd2 0xee01285490fed)) (q (w 0x31cc0cf88e91835 0x13f4266803b116e 0x1fa425480250fee 0x14246604007800e) (w 0x2712012c0070fea 0x13ac2e186991b8e 0x152407180450bea 0x1fbc2a187e10fe2)))) (q (q (q (w 0x943f685090016 0x962d080070fea 0x1fd4012853f0fed 0x1f441f24007800e) (w 0x18443a0848d004b 0x17546f0403b8bea 0x196c02987eb0076 0x1fc42e18a470602)) (q (w 0x3340f4403b8fc6 0xdc40298b911ace 0xc040fc82930c3e 0x170c5ca8a470d32) (w 0x1fa4066c5f50fe2 0xbdc1378612820f 0x41a084c3410586 0x41e00387e70492))) (q (q (w 0x325a029c0531acd 0x41c3f0419f8676 0x1f9c12487f70076 0x43201dcc1f000e) (w 0x31aa083c505026a 0x45c0bf41c586ea 0x16443f341f3813a 0xfc28f41ff800e)) (q (w 0x373a01fc0070b5e 0x75c01f87f70fae 0xfe003800b0fea 0x1c3f3800b0b59) (w 0x81c00586a08487 0x235c6e782a70f56 0xec3f7803f0486 0xcc0e5849884d7))))) (q (q (q (q (w 0x2fe420c82a108ea 0x11441ae41cb87ae 0x293c0e5874d0782 0x373c32285af0ace) (w 0x9ac3fb41cb87de 0x72c282878d03fe 0xfc12187eb0fc2 0xfbc257803b0fde)) (q (w 0xee01d87ef0486 0xfe07a832113b5 0x160c1e181c70ccd 0x9820e5c0f50b02) (w 0x2162fa808519b6 0x9820ffc7bf11e9 0x1a544b3872d1796 0x982121cbbf0de2))) (q (q (w 0xea135c407051a 0xba2137c19b0e72 0x1fdc4b283430746 0x1414324810d0a96) (w 0x75c099803b0a52 0x1e340038cd50fea 0x10fc327410d84de 0x1db40d587ab0daa)) (q (w 0x1f8401d8529054a 0x1cac2e6426f821a 0x1fbc36e85f5183a 0x18841e185a303b2) (w 0x71c136802f0c3a 0x276c25f84c30f02 0x14a42b5826f01ea 0x1fa400387e70076)))) (q (q (q (w 0xa26185843484df 0xec137878d0a0a 0x373c293426f8fd2 0x9bc3fb821b0822) (w 0x14003803b0fd2 0x4343f085430fea 0xee3f580070fce 0x5cc3f084551bc1)) (q (w 0x13043b683c314d6 0x1d3424d80e9053a 0x29fc3d489770d56 0x19142828135020e) (w 0x1f9c3f586c507de 0x2d7c3fb4107800e 0xec3f68107021b 0x41e00387e70fd6))) (q (q (w 0x3343f080a30c79 0x2cd4563891d0e82 0x13643f187f10bea 0x41c3f787ed0ac6) (w 0x3360d087eb0076 0x1fda083c5d70cf9 0xec3f68a130512 0x33606685290a0a)) (q (w 0x11c29581f50f95 0x20d41c6815b0ab6 0x1f8c3f880f501b2 0x1c3f3803b0fda) (w 0x7d42ae41738336 0x156c02385710a56 0x80a0fac15502b6 0x10d455d835f0f7e))))))))) (q (q (q (q (q (q (q (q (w 0x2c4c16f81dd0a96 0xa840d1836b043a 0x7d43b680e901ea 0xec3f687ab185e) (w 0x1e341c3864b0d42 0x1c3f38989019a 0x7fa101c7f10fc6 0x1a242a5863306be)) (q (w 0x1a843d5821d0d1e 0x17544c483870c96 0x3343c681730406 0x1fb400387e7021a) (w 0x1fc41e8410d8076 0x158c00387e70fc6 0x1fbc2fa803b0fda 0x136408687f50016))) (q (q (w 0x184c0518350821b 0x121c332890915a6 0x1f8c3f8855d0d26 0x1fb40c687730ada) (w 0x1f8400387e70076 0x12ec0fa4173821a 0x156c2ae86090aea 0x1fb43f187f102e6)) (q (w 0x1e3400387e70076 0x7cc0ba4173819a 0x1db429483710362 0x157c4da855b0d2e) (w 0x1f840b9861b01b2 0x1fb4066878d021a 0x43600387e70076 0xac4051836b05bd)))) (q (q (q (w 0x262415086170c22 0xec3f688db0fee 0x1a4c30d81990eda 0x1e34086819b0fc2) (w 0x3d41fa4173819a 0x5cc2aa87df01d2 0x1c3f388db0fee 0x5ce066878d021a)) (q (w 0x159454286690a89 0x4da0bac7ab06d6 0x3d44ed87810ba6 0x18240b487f702ea) (w 0x6643b687f10aaa 0x66c3f080070fce 0x17f4066878d021a 0x754166416982e6))) (q (q (w 0x36405185770c32 0x1c3f3803b0fda 0x7cc3a6403b8fc2 0x1c041b3803b06d6) (w 0x14a42998a2b0fee 0x1f8c3f881690aae 0x1eac0cc876d0daa 0x1f8400387e7032a)) (q (w 0x3343c6810d0336 0x1fac0b985fd0bf6 0x28e07b859c8077 0x1fac02081d70fe9) (w 0x1e003803b0a3e 0xee08a81e908ad 0xd52020cd2302f5 0x12da066c7db0d5e))))) (q (q (q (q (w 0x1e745ae83390236 0x1e5c60f879f003a 0x17fc23540f7800a 0x3dc3d3410d9326) (w 0x3dc01b84e881ef 0xe1467740f789b2 0x22aa08ac149041e 0xdc444b41698bea)) (q (w 0x5d62be800682e7 0x6363b38abd1b2d 0x2c44785330cd5 0x3c3bc41d58b16) (w 0x3d417f400f8eee 0xc520ebc84b055a 0x1e40f586a51bee 0x190c3e181e90506))) (q (q (w 0x2d3c06641eb843a 0x1a6c2dc8ad683e7 0x2e6c33481bc83eb 0x7d40eb87790362) (w 0x19cc3cc85490a96 0xd9c34d80070c96 0x26b20dec7c310b6 0x1f0c1b381bd034a)) (q (w 0x3ac6bb41bd8d36 0x1a94170802315f6 0x1a641b883110626 0xc74275898303f2) (w 0xb1c41588610bea 0x2c42f885d055a 0x19cc3cc8643000e 0x75e0de88170c96)))) (q (q (q (w 0x121c39a84270d31 0x17d4298852b19b2 0x7ac2ad81f581ea 0x21840eb8a570806) (w 0x1c005885f1056 0x19cc3cc819b0c86 0x6f60de88170c96 0x216a0ebc3e51669)) (q (w 0x1d1419641bd837a 0x3946fb81eb882e 0x6f43e1828300f2 0x340de41ff843a) (w 0x359c534400d8d36 0x37aa101ca650676 0x17d419d820306ea 0x1da101c0470ac6))) (q (q (w 0x20f403bc1290006 0xd9435c86b10406 0x13ac41a815b008e 0x8a2101c0f50336) (w 0x16fc3ae82050e72 0x8fa107c0950c86 0x83a0f0c1e105ae 0x16fc04a81e11bee)) (q (w 0x7844da877883c3 0x80c42e819b0f86 0x205c42d89070806 0x6f410c81ff001a) (w 0x217c32586730f32 0x1a006c8610016 0x115420a41bd847e 0x79400341e188b2)))))) (q (q (q (q (q (w 0x406080872483cb 0x6a40488131181d 0xc1469541018202 0xe8c2af81a90202) (w 0x1fe03f80068203 0x1a098c50f122d 0xc7c5df41ff8476 0xbec3118a5a8407)) (q (w 0x2e3209bc13712b6 0x153c6b5420f8c3e 0x11a43df421b8aa2 0x8a61f884a91972) (w 0xe5c1b982bb0df5 0x8ee1598d3d0726 0x171211fc22d11d5 0x2fb44c1426f888e))) (q (q (w 0xc246fb4289839e 0x163a146c1e900b2 0x57401985170632 0x52c32681950222) (w 0x1d9214ec133070e 0x5741b1828d0196 0xa860a5864d0746 0xa82153c64305d1)) (q (w 0xa740998387032a 0xa3406580208543 0xe8c0ae83631a36 0x19340ca82a1033a) (w 0xa7409983870296 0x32e07b87988043 0x3de3b3819b0ef5 0xa360cb819d0f35)))) (q (q (q (w 0x2b9c25e86a1060d 0x192c0f4876302e6 0x11e40b4886a82e7 0x27c0b9819b0eca) (w 0x7e41b88df701da 0xdac5d586310316 0xe1c0f48649028e 0x8414680f7032a)) (q (w 0xc641fe831a82e7 0x2fa14ec7c703d2 0x1384056829b06da 0xc4c002884d07fa) (w 0xccc076809d1bee 0x7a414e8511022e 0x191c34040bf8f8e 0x32c0cd885b017e))) (q (q (w 0x8414680f702e6 0x24d456140bf832a 0xd5c04f87650506 0x37dc1c18117020a) (w 0xcb415383170632 0x7a43e388710c86 0x2b0c58782828197 0xd5c1b4809f0e96)) (q (w 0xc646fb81170a9a 0x190c19682a7062e 0x32c0cd864d0f4a 0x2fc0ca838703d2) (w 0x32e010828d01ee 0xd5c0198c490625 0x63c073809d1bee 0x1d8c32180338612))))) (q (q (q (q (w 0x7a432687a50a9a 0x190c08b803282e7 0x66c3e388710a22 0x32c0a1813d02e6) (w 0xe1c0f4828d01ee 0x8605f8021032a 0xce0b5810502f1 0x1a008c5490021)) (q (w 0x92427740bf924e 0x26e08d809a8197 0x1b220b9c1470d49 0xa3407b41798f82) (w 0xa365f4824881ef 0x17ba14dc4ff053d 0x37406d429d8016 0x3760098a3081b7))) (q (q (w 0x9aa033c1a300cd 0x17f41f5426b8522 0xa7e0d588388523 0x10ea150c65d0731) (w 0xf7c08642a78356 0xc60188248821b 0xa215dc5d90775 0x158c54f402981e6)) (q (w 0xb0e16a800681e7 0x1a16ac2d7000d 0x39400341df83be 0xb3e167800681cb) (w 0x1a16bc2db000d 0x16fc00342db8b76 0xba62d8800685bf 0x1a179c5bd000d)))) (q (q (q (w 0xb4400343058b6e 0x25604a800685a3 0x1a04bc097000d 0x21c003408b8116) (w 0x20e0418006810f 0x1a0f1c1e3000d 0x82c0034205840a 0x79e0f380068417)) (q (w 0x1a047c08f000d 0x8dc00342098412 0x1e11e8006846f 0x7c210bc219042d) (w 0x86416e41f18432 0x86610c85c0847b 0xb761a3862f12d1 0x16042c2828103e1))) (q (q (w 0xc1e10585a68503 0xc2640d80151029 0xc1a17ac1e905e9 0xfc3db43078c8e) (w 0x82c188430b839e 0xc7e1028a028637 0xdfc4af8311074a 0x18943684321828e)) (q (w 0x285a199c2f70d7a 0x89c06643538eea 0xd7e0cd828c86bb 0x3c40ab802705f5) (w 0xd863128d2c804f 0xd8e26084490795 0x7fc68181df117d 0x2e7c0248da083bf))))))) (q (q (q (q (q (q (w 0xe845a386ae86db 0x1e7c2cd881c8707 0x8243e2438d8016 0x58c6aa83f10723) (w 0xe6604b85050276 0x13f44968b830889 0x5821cec4a90a92 0x161a081c12d0206)) (q (w 0xdc3cb43af99e6 0x18e453d43bb8f4e 0x484188831706e2 0xef6323820b19f6) (w 0x2921dfc07f0121 0x21ca1e0c13b035e 0xf163e380c30e36 0xe1c383860b041d))) (q (q (w 0x93c35086af0e32 0xce411f868f0df2 0x14a452d85d510e6 0xbf430f82e505c6) (w 0x36405187b70dae 0x20bc07a89ff13b6 0x3660e7864b10da 0x36442684fd0789)) (q (w 0x2e2c00c86f881b3 0x2d7419f86d70b1a 0x19742eb827b1426 0x36442d87cf10e6) (w 0x3660e7886d105e 0x12e025805102ad 0x2132028c73318ed 0x83e07480f50f62)))) (q (q (q (w 0x312a127c1e30a25 0xfbc276427b9222 0xb7c32b43c5860a 0x98c17781de87a3) (w 0x7fc16182cf03ee 0x77e182820b000e 0x4ec376820b129d 0x4440f181dc83ef)) (q (w 0x77631b82808223 0x103418a82a3042d 0x22ca0a0c2f10282 0xa060b0816500fe) (w 0xc4418b870b000d 0x21a40be803a8547 0x213409988cd002a 0x21c43e78873000a))) (q (q (w 0xa0201dc4d90262 0x4cc42688cd0342 0x5f60988871000a 0x40c048403b8076) (w 0xad40d7802319d6 0x73c2f18433057a 0x5443485631b56 0x19740a5886d119a)) (q (w 0x1f3c4398005109a 0x4c4438817d09b2 0x8e01d88190202 0x206201dc1e50961) (w 0x7a4140c0d306fe 0x21cc188831706e2 0x21ac32384d90f9e 0x1402e884c856b))))) (q (q (q (q (w 0x8c43586470f8e 0x23c202ec13110e2 0x85411088b300d2 0x21ac09982b503f2) (w 0x213402e81cf0046 0x4c4438817d000a 0x161c4dd84d482fb 0x1442688b307b2)) (q (w 0x18ec178876503da 0x13643e788730cba 0xcdc0be88690ace 0x21c409982b5042a) (w 0x5f6011886b0262 0x5f418a83710501 0x8c43586470266 0x21c426c87cf10e6))) (q (q (w 0x260a011c05d0262 0x17615b8c21052a 0x10aa098c33f192d 0x21242ee82bd0eae) (w 0x82c174875082fb 0x88615181fe83db 0x16e41e981dd04fd 0x274406d87be83bb)) (q (w 0x24e465c8be30122 0x15a428487c70952 0x298446d40db8016 0xa062948bda84ff) (w 0x1fe03f808b0121 0x18c2045c0e50505 0x22a0a4c2090292 0x8c42d408b8466)))) (q (q (q (w 0x8ce57e888a8047 0x25ba14ac5150ded 0xb2c6cb42a3835e 0x3cc1f28d08856b) (w 0x83430c40f38ac6 0x2702106cdd711da 0x216a1ecc53313de 0xb5c69343df800a)) (q (w 0xfa418f800687d3 0x1e6a18fc2d7012a 0x4ac03f43e98046 0x3d4129412b82ce) (w 0x27c16a80c882cf 0x10146b940c98346 0x22403e80910306 0x159c2d7898a85ab))) (q (q (w 0xfb6476849287d7 0x1f242f28bff0695 0x185c309848704e2 0x2444888cb28697) (w 0x45c559819287e3 0xfc600983f087e7 0xa6414981a70b91 0xd1437180d70e26)) (q (w 0x66c12288e304ea 0xe5206bc2c71ba6 0xf2a0d3c7e50042 0x9d62608d770a62) (w 0x62a14cc3cb0981 0x16cc129418b8276 0x9c433a42538a66 0xcfc5b742718cf2)))))) (q (q (q (q (q (w 0xcce0e78332868b 0x6f20a2c1451979 0x6f604782f303ce 0x1022179c463003d) (w 0x104c02b845309be 0x13f41f78bb50832 0xc8202bc013079a 0x11b434c43f985ae)) (q (w 0x15440c344058d26 0x179c2f48989003e 0x80c4ad44098026 0xbe411582fa8407) (w 0x192416f8c628457 0x103639a83648817 0x1f2c4218b93090e 0x14c4295840b0823))) (q (q (w 0xe643d244178336 0x10321ccc4170816 0x215a206c5310a56 0xe662058399073a) (w 0x18dc0f38a3b09e9 0xf3c2f3898b0b12 0x2e920f3c8e90c82 0x2e0c01c4417811e)) (q (w 0x12a429484fd18ee 0xe64447853310ae 0xe6616d86528073 0x37dc13182ef0629) (w 0x102c01c44198026 0x19244ea827a8073 0x215c27e8c77069e 0x153c00f427b8026)))) (q (q (q (w 0x18c11c83cd17ee 0x4c28186410952 0x31c4328884e80c7 0x18c33683870d3e) (w 0x14cc13d86410a06 0x223a11cc5290072 0x104213dc239073a 0x215c298852b0336)) (q (w 0x684614427b84f6 0x1e9428280e9079b 0x7c4568441184f6 0x81c1e785e704a2) (w 0x29fc00f894b10f6 0x68409a857f0d42 0x14a428284111312 0x8e44478039070e))) (q (q (w 0x7c6009827b0f4a 0xa6a052c5070149 0x9ee25485031706 0x3a407a82730f3d) (w 0x2c8214dc00b0a06 0x93403687d30d66 0xf3e0cd81cf16fa 0x1dfc2068beb05e5)) (q (w 0xf3c43a819b1976 0x262443f88370a56 0x4d414e42f38016 0xa6c179879f0342) (w 0x221401c827b0cd6 0xa6e0f8800b0472 0xc742758afb1305 0xf6c00f429d858e))))) (q (q (q (q (w 0xbce009898917d6 0x213c17982b50eed 0x3c4075829d056b 0x140c2fa8807028e) (w 0x3a45f1882710a6 0x14a40748be310b2 0xa6c0f882390072 0xf6e0318858879f)) (q (w 0x25da031c52900c5 0xce42ea868d1b5a 0xad4294892f0f6e 0x18c54881470806) (w 0x2c29484d907b6 0x7c411c8039079e 0x4ec05242b58536 0x277466c40a58342))) (q (q (w 0xf3c1d98578879f 0x13ac4c181fb0df6 0x17d40e78563063a 0x305c3d343b3858e) (w 0xe1c423869f03ea 0xbcc0c643cf9726 0x17d43ce81470a06 0x7d41e7852b0766)) (q (w 0x7d665a80a51726 0xad2179c50305e5 0x7c411c803903ea 0x25546bb40398536) (w 0x190439d80da83e3 0x213427f84a918e6 0x21aa06dc0390a52 0x8e600581f5983e)))) (q (q (q (w 0x36e01c80db10e6 0x310214dc5030ca1 0x61c27a836f0c66 0x1dea15ac013028e) (w 0x1e6c0a382f30772 0xf3e28e886906df 0x260c1e38db51aed 0x21ac1e781f109d6)) (q (w 0x1474417886d0016 0x1efc20b43c7858e 0x79e47481e70122 0x36c05283c70815) (w 0x5c0a040db8072 0xa6a00bc6410016 0x21a432083870d3e 0x21a214dc87318e2))) (q (q (w 0x1a7c0a387110732 0x21ac4398641070e 0xe406d829b0016 0x47e0b5811e81b7) (w 0xe606d803910e1 0x2f9206dc0a1003d 0xa6e65d877117d6 0xad41ccc2ff0ee1)) (q (w 0xad63c880f50c82 0xad4264898903cd 0x1e4432085b90536 0x204423041e78026) (w 0xf0c5f280a1092e 0xf4407a839903e2 0xa020f8c81b0c82 0x9443df86330bda)))))))) (q (q (q (q (q (q (w 0x51c0c384f309ea 0x3d41cc80131312 0x14a40f381f107a2 0x205440c87910c82) (w 0x79e1688de2830f 0x1eea0c3c503030d 0xe413d81870a06 0xe42218824830f)) (q (w 0x14cc42841f18016 0xb8417d429b910a 0x3d40e7814710ee 0x307c15ac85910fa) (w 0xa6e005829b18ca 0x2321ccc9450f2d 0x102a046c19507f2 0x9fa14dc3990536))) (q (q (w 0x21a4572833d067e 0x2c435882f18ca 0x21cc20585370a5e 0x7c4031829b109a) (w 0x1043464063830e 0x20c2020c66902da 0xdfc0a38b330842 0x2fac0c3c1b11312)) (q (w 0x21c43d28cbb0f0a 0x5ec0b580aa83e3 0x61c02080a11632 0x2ae3c281b106ce) (w 0x1e140f88187092e 0xe441185291976 0x7c603188710f4a 0x25d404e8087054d)))) (q (q (q (w 0xc82043c013034a 0x17c47a427f834a 0xa6e27e8c7680bf 0xd3c048837f00bd) (w 0x215c0d284a90536 0x14a401c88230a66 0x2ccc27e88e080bf 0x14cc42b84a900be)) (q (w 0x14a443881f1111e 0x14cc42b89d500c6 0x18c43881f1111e 0x51c161876a80bf) (w 0xf02031c27f06fe 0x208c02f84d9126e 0xe602f80a50072 0x51c16182cf0831))) (q (q (w 0x21ea02fc64904fe 0xe7400d888f020e 0x4a2083c8230072 0xd9402386b1175e) (w 0x3d40cd815b106a 0xe426c810710ae 0x1e9402f8823110e 0x1aa4273410790e2)) (q (w 0x4c1bd80bd015e 0x21ec01c8a12817b 0x7c61ce888f0036 0x152c24b8beb0155) (w 0x3d417f8785030e 0x208c0f8887110ae 0x21ea055c7a5020e 0x373c10b41879b3a))))) (q (q (q (q (w 0x2bc05486070382 0x2a141bd82d305de 0x6c40a3837f0756 0xc3419c81870026) (w 0x1e14055888f0d3a 0xe442b80f505fe 0x41c41181f110e2 0xaac11e40ab8f4a)) (q (w 0xeb40c880c7013e 0x1efc05784950906 0x4c0d188311666 0x31e5f58186815f) (w 0x1a40638989015d 0xe1c41a815b0242 0xbfc3c289cb111e 0xe4438819b01ea))) (q (q (w 0x1e940f88857020e 0x14404840698156 0x19244ea8b8317ee 0x7a055c4fd0952) (w 0x4c13140af99ca 0x41e00988be818f 0xd6a0c3c013135d 0x4c1ab41c18026)) (q (w 0x98e0098a0283e3 0x2a1213fc0131245 0x4c1fe429b8026 0xaae00987be854f) (w 0x2962169c0131695 0x4c6fb43218026 0x81e0098206867b 0xe9a117c013045d)))) (q (q (q (w 0x4c0c2434f8026 0xd5e0098782830b 0xfda067c013019d 0x4c273435b8026) (w 0xa7e009829e86f7 0x1c6a13bc01304ed 0x4c02d43998026 0xe76009842e80b7)) (q (w 0x8a21d3c0131221 0x4c18f42298026 0xeae00983c4863f 0xa020efc01303bd) (w 0x244c4a840138026 0x41c1d4428185c2 0x58407f807e85c3 0x684384416182ca))) (q (q (w 0x31a034c06902cb 0x31e0f381c1113e 0x61c0d282c305c1 0xb0e17782d283cf) (w 0xb860fd826b0445 0xb0e1bf82c31121 0xea642984e5109d 0xea21e2c4e50f39)) (q (w 0x11cc27843a9904e 0x2f0c25980dd0556 0x12a426683d30e76 0x102c03440dd8a06) (w 0xf1e6a588728557 0x22146328a1310e9 0x140c005881d0f76 0x21f43dd881a879f)))))) (q (q (q (q (q (w 0x2e0c00b867a87a3 0x205200bc5030952 0x1eec15a43db9b3a 0xad628183d107b6) (w 0x3d442c87bb1029 0x140c00b8c65056a 0xce4161877c856b 0x3d41868a1105fe)) (q (w 0x19746328b610752 0x5c33683cf09b2 0x31941e24017856a 0x1943c887bb0f4e) (w 0x5c26c8b930a06 0x22f44854017879e 0x21a215ac0170a06 0xad4632865d1422))) (q (q (w 0xaac0348039002e 0x20d409082f2802f 0x66c07a82ff0efe 0x486005879f10a2) (w 0x1f5215ac2f301ed 0xe541b885f50c36 0xad452382c3858e 0x1a7c06e8121028e)) (q (w 0x140c32086510b72 0x363442840dd870e 0x21d46a5888504f6 0x1a4a090c00b0f3e) (w 0x140c0cd81470586 0x10940eb427b8bea 0x7f4378872d0766 0xc74275898303f6)))) (q (q (q (w 0x374090827b0f3a 0xe426c8b93058e 0x37600b80690556 0x4861e3820f06dd) (w 0xa7401680710fb9 0x1b343e98c87131e 0x260c0fd81fd0de2 0x21a40e7831d09d6)) (q (w 0x13645c9800b10d6 0x5c06e8121058e 0x1e6c01c80690556 0x14846cb401781ba) (w 0x29400b402d8ee2 0x272c442401780d2 0x14d4062403990a2 0x15d2034c65d0a5a))) (q (q (w 0x210c594844d0892 0x5c4328249110e 0x21943fe85f90ac6 0x15ec00d887b002e) (w 0xd44418017111e 0x6e00b8865111e 0xae400b83bd10c9 0x6f438140a58036)) (q (w 0xb9c1be82cf154e 0x82c182856709ee 0x75443840c58c8e 0x21c206ec66d0166) (w 0x2b9419f834700d2 0x21ec12f8843110e 0x6c05282b901ba 0x5c44a88648037))))) (q (q (q (q (w 0x219444780351106 0x284443d4069802e 0x29632e866d0166 0x1e940528a0b10ad) (w 0x1a400d801710ca 0x225c3a38a168037 0x29612b806680d3 0x159c10582e90b49)) (q (w 0x3760cc8de88167 0x6a090c20b0db1 0x5c447857b019e 0x79c1678262837b) (w 0x75634e8187830e 0x75e4cc8ab104c5 0x75a0f3c07f02b9 0x6c41181d78d3a))) (q (q (w 0x79a0dec1bd0cda 0x43c09981a113aa 0x6162a4818483cf 0x27540878c5102bd) (w 0x6840998857118a 0x7f4473824883fb 0x6f400d801710ca 0x6f610483108037)) (q (w 0x21f200dc01b10e1 0x21620fec7a7002a 0xb7c05f881508de 0xb7c32c420f8c86) (w 0x932131c69f0a1e 0x34433424d80e2 0x34124820e801b 0x2212107c0170036)))) (q (q (q (w 0x6c284800b0f76 0x5c00d800d112a 0x2b1c35a8ad884f7 0x2cd42fc8a470c3e) (w 0x73c40f85f50fa6 0x2c40e8819001a 0x14940ee881b002e 0x1524107801b0a12)) (q (w 0x1e42107c27b104a 0x9ec412820f11de 0x2c44a8178841f 0x924107827b90b2) (w 0x83e00b801b001a 0x9fe16881c104fd 0x7a14ec6630e69 0x2fc00d42ab892a))) (q (q (w 0x6840958160817f 0x1abc078824c8257 0x73c3e98a3717de 0x38c0ee804510ea) (w 0x20dc43f85090a4a 0x38e5eb85490016 0x66c600814f1025 0x53e5c98c7b058e)) (w 0x6c00b800d01c6 0x2212071c20f017e 0x5c006800b17ae 0x24d8036))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,1044931881714384936),(4,170161456337580557257082659186965351858208),(5,2040039),(6,136903559970902),(7,1139528367697166352),(8,139103053660244),(9,1139548160517324893),(10,15369674905),(11,14429388853),(12,8214613602077204696530230297436181),(13,16643981365),(14,15504023604),(15,14631420108),(16,4362502177),(17,14362550368),(18,262474421341546998215047921670),(19,238718269719232517),(20,382835107062423557),(22,7084198303130458783785),(24,53332153114649),(25,990895282853142580),(26,1139537709519003701),(27,139102516093015),(28,623991300856338407472222347289),(29,125904013918248),(30,563009331411722260),(31,4612176957519572533273),(32,9335079442970970644640),(33,972891332120027271),(37,39034340671495),(40,118761551675525),(41,32039153918680209994088487),(43,8560329701576352112845),(44,12751806599),(45,70126147119328882568233012),(46,563005482315669545),(47,14429986856),(48,71637304380335269904613428),(49,127008022994984),(50,548888),(51,990909028627521670),(52,563008231833026604),(57,1117018615964434484),(58,1228903),(59,688374454119786135678038908934),(60,12617556020),(61,68727664812109),(63,84122438541352),(65,9195020328),(66,6912868399),(67,8117526765265436581928),(69,139099831173160),(70,623986766683763772638777114657),(71,9195003944),(72,9798992004),(74,9731907624),(75,10268778536),(77,81922609545268),(81,55531041890309),(82,1040452474497368209),(85,1761493),(87,9076770979995937505430),(88,37781367098916409127936006),(89,1108016365720870952),(90,9298203974172413665476),(91,56628070424613),(93,436871705521168396),(94,959372835381493905),(95,117106041856040),(96,37782843009586240235675673),(97,7969952775289411379241),(98,127008962519080),(99,626449649592270564209365942312),(100,936843839980765224),(101,68177841807427),(102,2150098845719262843409411208265734),(103,16980287641),(104,549493036112060435),(105,68723839320117),(107,2535563673064448460008580998045721),(108,4464566982180191150105),(109,119860593041549),(110,436862909226819591),(111,436884902143926289),(112,139102583947360),(113,76472416962113026570756121),(114,95118829191208),(115,97867541938228),(118,11610923060),(121,6612793470667110846540486774358041),(123,83572547919905),(124,127006345150599),(125,56630687506439),(126,272378848128770762209541554192),(128,12953264180),(129,972894628239057043),(130,10000425012),(131,12953575596),(132,495431696695836717),(134,68726389661775),(136,846760851511083048),(137,529902717722496021592265203745),(138,118209446797447),(139,10000310324),(141,14295408692),(142,117107988668468),(143,7822117628767976325173),(144,127558851682344),(147,1819522976048488501),(149,118757524668456),(152,68723436593172),(155,2515281264668874036450025921691668),(160,9076834030386760695849),(162,9076798001593970188423),(164,118206560108584),(167,29319661151886698537492503),(168,5838675987),(172,68727664648261),(176,972865490711134248),(178,1761433),(179,4612172460519162552345),(180,6912720934),(184,382845004546236437),(185,10134519894),(186,125906698272808),(187,986405427121127564),(188,1139537163924963430),(190,170159296342070071981092742894041241370630),(192,207993875794613579707081441286),(193,122060220711059),(194,1139527815391248529),(195,17181450280),(197,1108003718585065524),(198,5608458777233694466072),(199,103366039601204),(201,846774597487591476),(207,35738087759892),(211,562985691710357545),(218,722987208043732520057752944644),(219,224307217989731),(220,127006345052247),(221,213861857525859),(222,104463672074280),(223,175654130839355399),(224,16980091054),(225,1026937271394009175),(226,532527),(229,71335183677961887726084121),(234,138555109679144),(235,138555109679257),(236,10773348923201055662084),(237,10773348927599370608644),(238,75264081870705449968771113),(239,8523422688880852639784),(240,1067471872701546632),(241,90718635196456),(242,125905154768936),(243,14295441448),(244,1466420),(245,136901949423668),(246,127008962560040),(247,125905155432500),(248,12685000756),(249,17614360195767043623807583317662048274),(250,15436062816),(251,127008022667304),(254,1135024212408041496),(255,1044926384022028328),(256,1324114368627277863),(257,37480759169166469484625964),(258,11745419304),(259,1153060608197492910),(260,11208286248),(261,15503515688),(262,2535568627544614908682452840333356),(263,68177774510133),(265,1139516821348810801),(267,1035923583015108649),(268,1117020816129425449),(269,122609976574048),(270,16980090932),(272,9076843010648181899304),(275,391835709717291015),(276,9335052419175995318471),(277,307041168638461093199873425428),(278,558512880690389039),(279,122057334636689),(280,9335092951572641652946),(281,138551350878261),(282,8560226107788530851973),(283,1044931881714614312),(284,16711131232),(285,15089914069592599502880),(286,864788446912544809),(287,558513432124194863),(289,272378848977420079788173148204),(290,436884902009765913),(292,8322211925),(293,563017030140862524),(294,1134975283871784982),(295,959350842195345448),(297,4612140935321770827796),(299,15503335559),(300,37783433305409793953382461),(302,20771337609745775615891122542405337132),(303,1024079),(304,67627347927078),(305,1135044008181178408),(307,6913040429),(309,6912614447),(311,37480722248666069948809260),(312,68727664771117),(313,14496768148),(314,53835701453303187070887597185087733764),(315,12819341489),(317,9187442435584168747092),(318,1153060609606778932),(319,9445872497403173675048),(320,16510009395),(321,12617809972),(322,1139528367697559616),(323,125908511531060),(324,88859811332358983733592105),(326,53332153114656),(328,4612185977915450081338),(330,53882311630898),(332,97926681120450758465191940),(333,106115355779217),(334,14942416700738254766146),(335,8117504247267299786888),(336,68723839303727),(337,972883632652877957),(338,53332488167441),(339,117109935161396),(340,2535563673064448460001983190007833),(341,119860794851473),(342,8412152194057900466201),(343,1071953480082833553),(345,35737282355232),(349,454905897119252521),(350,68723436593188),(352,292766964148019217),(361,869299194305134737),(362,122060220276873),(363,106114751537192),(364,184665178586120197),(365,136904835899432),(366,562979093499682824),(367,16712015912),(368,56628003282952),(373,7969925792727800356997),(374,1031441972680376372),(378,117110606078004),(383,436871705521192977),(384,843846),(385,16979632180),(386,15638257704),(387,1044962122311188520),(388,864775247806234688),(389,37782658488095159175290900),(390,4612122914324513988633),(391,15503605935),(392,12752044182),(396,135251675496500),(397,127006344921128),(398,454899300452180009),(399,1044941229173907496),(400,17181450385),(401,56631425884201),(402,563000535318700052),(405,7181180969),(406,136901949571124),(407,12953370759),(408,6912925775),(409,30528587057082366291255337),(410,68727664451629),(411,15503556758),(414,1564844),(418,68725651234869),(420,1139536064412590180),(421,20605265247339925158246155759579955204),(423,9224412471734738190486),(424,14429986868),(425,309517048717031856498652069908),(426,14905446628855503986720),(427,633901772789642017670159401105),(428,1777731),(429,125907034955828),(430,2150150839503587060190527094988818),(431,436896998315532313),(432,30226281675577079130800132),(433,97926681156481205154250756),(434,1819512527936462880),(436,15369347124),(437,14429610036),(438,31133566480214698580189191),(444,1126006022332702874),(445,990898032773046412),(448,15089733919008555704326),(449,122407133819733020384477188),(454,136896043286552),(455,32946955232168386186657838),(456,7969961822624330866728),(460,16980304085),(461,4612091385279905546301),(462,112710210723974),(463,454899300049461268),(464,14942245541958624911366),(465,10268876852),(467,118210855846020),(469,8523368657785120161832),(470,932333093527847048),(471,71335072956957909446852756),(472,14499438108649850052614),(474,17614360282430403414693029087583477799),(475,1459212463857246217),(476,292756517445337105),(477,5608368711287790272536),(478,15502860328),(479,689131016531509288),(480,118761685786777),(484,1459212463857246212),(485,1459221259950268420),(486,118761685459092),(492,563003285440004116),(495,117655865131093),(496,1139537163857371238),(497,1468229559387799623),(498,1468220762757849094),(499,1468229558850871302),(500,14362083352),(501,139103724937421),(502,101553753776738871487627280),(504,9076798001593969688708),(505,8117414167029421744180),(506,16979755060),(509,77380587498732847335899188),(511,391835709247488007),(512,6107619350),(514,495431696695697428),(515,8187682863),(516,1139541013222318225),(524,135251608567958),(525,138555176984700),(528,8191286718314249896081),(533,15053020595190753755202),(536,4612122903328927850521),(537,549493036447866899),(538,16980353230),(540,30830043577577798159613956),(542,56631426015279),(544,125906027847732),(545,126456723120192),(549,11953954086056383250441),(559,127008962699470),(563,13758505095),(580,53331615809553),(583,436899746557460497),(595,14351972260597132320786),(604,140754468642868),(606,138546787024920),(629,56631627259949),(633,999917878962077846),(635,127558852821127),(636,118761551708293),(648,10134519904),(653,16979796020),(657,529895767247655536754450038919),(658,139102718173317),(670,932341890627543176),(681,319781964573900807),(684,103366039478324),(687,12953559092),(694,53332421550112),(695,4501496501875354517541),(701,1139547059529613432),(703,14430101657),(720,16980287540),(721,9335092958718191763509),(724,1071984270166909094),(737,843814),(738,37480722248663321169739820),(741,16979746868),(743,68726725288027),(744,15503909077),(745,499771),(751,65289927223913072338960408),(752,972865490711101574),(757,10402971780),(764,843867),(778,127005539819670),(789,9298271529816292950212),(790,117110606028852),(794,139100905013300),(799,1135024766794563636),(810,212951378865835038518750003204),(815,138552828133500),(816,53332153114644),(821,116556286443604),(823,436896998315434009),(824,14295408774),(825,117658012811350),(827,127008962281605),(833,1468230110150312014),(840,46733271146501),(849,1751936540138848260),(851,1769950938648330244),(852,14832804046),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(859,885524789128048197636),(860,3318025),(863,3186959),(865,60477233561645),(867,633901772642167154718786764950),(869,144295842289536803537440140805643572494342),(871,12819243173),(875,563005482315620372),(876,127558852329559),(877,69823325080296518278488088),(879,3252517),(881,3350821),(882,3186983),(884,3252519),(887,3350823),(888,1769972931565568044),(889,1787960941393371154),(892,1819512527466643500),(893,1842030525603495980),(898,14499618272979467206722),(899,216195324518277127),(910,436884902009708561),(913,3252549),(915,3318085),(917,3187015),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,5704802357),(924,14831853600),(926,3318097),(927,3318109),(929,5903647235703032545366),(931,1024047),(932,292763115857453076),(943,963850593599782998),(951,14295769140),(953,53332018831392),(954,68723033874452),(969,563017030409134125),(983,2515281263461018258610356423770144),(984,125908511531156),(985,29140346839060),(986,139102651064468),(992,1139537163924217958),(999,139102583201888),(1000,12064648062396631973954),(1001,29139474259987),(1005,238713322386694149),(1017,562985690569449504),(1022,56631627538511),(1023,382841706414252057),(1028,2028404386586195586886435954958342),(1033,19647000139804861551255560),(1044,2150098844208105591415721020260358),(1049,10847144908894574551076),(1050,382835107532316694),(1053,3726679202636424126496),(1055,1044962122311188646),(1060,37782953658532082238308398),(1073,990895282383364229),(1088,22542538711057),(1094,6510092305),(1097,1139548160517644476),(1098,843863),(1099,1024062),(1100,5839167510),(1102,679998),(1104,382838957635182617),(1106,68725986926624),(1111,66498742345049960996716628),(1112,1130524467246309524),(1116,84122774044758),(1123,119305065365528),(1124,8560320688878397751429),(1128,977386682524008512),(1130,8338793068526037368872),(1131,127008962699430),(1133,1024110),(1135,127004734316631),(1139,563003285440045109),(1140,122060287959175),(1141,8187789359),(1147,113263389139078),(1148,9297848146915528573052),(1151,77682819007702244307738820),(1152,76473782309392211704676384),(1153,901171),(1156,262470492037476332793191841836),(1157,17181909208),(1162,1328598175166021636),(1163,14496768096),(1173,843838),(1174,1139529467276443796),(1181,1071984270166769830),(1184,963886881375723584),(1187,1117010369560707136),(1190,745534),(1193,9298280535365206507668),(1197,37480611406061045989883948),(1202,8389361724),(1204,8389492796),(1206,454896551270432809),(1211,1130522268155822230),(1216,32040223973969267557703684),(1217,454892702644117542),(1220,16980336855),(1223,463926291520200745),(1226,5839167558),(1231,647230),(1235,88859811116179601865359365),(1236,68727664549933),(1237,562985691106320416),(1242,6509821969),(1246,1787965337157812228),(1248,563003285440184340),(1252,436871705521209361),(1258,1745043),(1260,56629546967087),(1261,414377898519330841),(1262,15053020599039849799746),(1263,15235268758),(1265,1783483730447679532),(1269,14610298737421724516418),(1274,454899300049428518),(1275,382843355278901268),(1279,382835108740366361),(1282,9335097462319832473764),(1284,74357719596936202289545257),(1289,8389435484),(1290,262473817100029646079260827668),(1291,3910998008641085620268),(1293,9335169523761758601404),(1294,6510207008),(1295,1040437078246555688),(1298,936832844864536709),(1300,124808999739558),(1301,123314344747336099095494722),(1308,15905701936),(1310,2048766033420227578026672261546020),(1315,999527),(1319,118761685827731),(1323,136905708314840),(1327,16040648878),(1329,126454038741016),(1336,7248601136),(1337,2535563671855448907461402672087084),(1347,562979093835259945),(1350,1010196854899879905402200621122),(1352,126458065182804),(1355,126454038765592),(1357,127005539614855),(1367,53330676531217),(1370,56631627399206),(1374,684626311486185496),(1376,954842291477291049),(1379,60479918317645),(1385,401455),(1387,17181909224),(1391,22542404493329),(1392,1139532215585603648),(1394,563005482785480745),(1397,35738154770464),(1398,138555176976576),(1403,139096341872727),(1404,382843355748802580),(1406,105561505751093),(1409,901211),(1410,15053038618386631368770),(1416,37480611392548597437677612),(1421,3173137230899041058820),(1422,127008492937429),(1430,10805051408),(1434,6913040454),(1438,67405289081771745413832844),(1439,936845490254913669),(1440,87971199107205),(1441,722987208486467894123423760388),(1444,15089995133836673368108),(1447,463893304023654407),(1450,262473513614020486333089488900),(1453,16913301571),(1454,8389435452),(1455,68726255525973),(1459,3099395315889445421062),(1464,563003285574426644),(1467,168797668231353642107220548742852884512812),(1469,56631425687559),(1470,382828510462550021),(1471,59380540940324),(1473,118761685926023),(1480,118210252128422),(1481,107),(1482,532539),(1483,70126220933327874010955926),(1491,68723839295520),(1497,454889953395154949),(1504,2515281263158676100723159224303636),(1505,1139531116745236676),(1515,6912925718),(1522,1004420928095387712),(1524,68725986992160),(1525,139103590523025),(1528,486444291670548557),(1537,8389451838),(1539,563006585048670249),(1541,463924644199129120),(1548,1139532216055480416),(1551,1024103),(1563,32040297616812779986280454),(1564,972865490711117959),(1582,999503),(1589,507951),(1592,563005483121025065),(1595,120960776315013),(1596,1139540462862303342),(1597,712771),(1616,14647165178680061501444),(1618,843827),(1622,6912925781),(1624,16040845486),(1626,843843),(1628,139102651064525),(1629,6509764625),(1633,1153060607593439420),(1638,53332421533776),(1642,16711983257),(1643,9335097462319832506541),(1651,843875),(1652,680015),(1656,8388993063),(1668,10847149439983603220486),(1670,292763115857379348),(1672,6510190624),(1677,720660063086346385),(1690,11745411222),(1695,1130524467044843668),(1700,12839492372788973043793),(1709,53332153065504),(1710,36876037932891126331088940),(1713,19948751844240868136501252),(1723,454892702778335252),(1725,1153058409240379416),(1737,68726724976693),(1739,60479649480721),(1742,3726656680787848798228),(1746,108308070047764),(1748,454917444138770437),(1752,382843355748802585),(1754,2150190453584401461496005454520324),(1759,12953370777),(1763,7382507579),(1765,103908211294240),(1767,130857387729111),(1769,436884902143983641),(1774,68727664918605),(1778,139103590605013),(1782,1819512527936544812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2652808 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9320eecc7703b9 0x6c00680e3029e 0x38e10780bf002e 0x2dfc0fd85f9071d) (w 0x73c18e87fd1306 0xb1c28481dd10d2 0x2c435800d105e 0x6c4398549002e)) (q (w 0x38e10780bf01c6 0x2c3cf800b07c1 0xedc4c7414f8036 0x17644f18723044a) (w 0x13ac4c18b7f03f6 0x33c3ce81cf063a 0x152416381dd1726 0x2fc0a7801b118e))) (q (q (w 0x6c0068249041e 0x9ca0a7c0e3002e 0x6c286820f821e 0x38e071814f0f4e) (w 0x9ea0a7c7af0ab5 0x6c006824901c6 0x1f4c0f940e3802e 0x244104832e83e7)) (q (w 0x21e043824d93aa 0x20e04780830121 0x85e1898143042d 0xe9412d82ef017a) (w 0x2c321837f05a6 0x151c3158a5684e7 0x21d41e981dd0b72 0x1424336800b15ca)))) (q (q (q (w 0x142439c81dc84f7 0x2c28480c310ea 0x664139877e8187 0x9ec19c80c3032a) (w 0x307c218800b103a 0x8e400d80e3017e 0x972061c01b01c6 0x307c1c641958a6a)) (q (w 0x6c07180c304bb 0x26ac02180f684e7 0x1aa42a389530ce2 0x19b43ce83d303ba) (w 0x9cc1078c710a12 0x38c00d80bf0a12 0x19bc42840438186 0xe601c886a817f))) (q (q (w 0xdfc18f82a50ef1 0x212c07182df0a66 0x30e00d80170086 0x96c17782170831) (w 0x190c1bf82d304aa 0xbfc18687790672 0x212c40b80f50186 0x6c005801710b6)) (q (w 0x2fa00bc04301c6 0x10c00d8c1f0016 0x6c11c801701c6 0x974071401781c6) (w 0xe200bc0170036 0x10c005866d183e 0xe600d80e3002e 0x10e1c3866d04c5))))) (q (q (q (q (w 0x10c6388cd510e9 0x6c60f800b0f3e 0x5e0718039002e 0x25b200dc2a11051) (w 0x317439a40399b6a 0x284c37c85350a5a 0x1b0a021c65d067e 0x333425340bf84d2)) (q (w 0x76436e81bb0c4e 0x38e2a881448187 0x209a07bc7c11109 0x2dc17e41458e6e) (w 0x2d5417e40b78f66 0x285c34a41dd9142 0x80c17c861f05c6 0x164c0298594841f))) (q (q (w 0xbe431182e3042f 0x2fc05b42398406 0x9561018828816f 0x26f205bc5f5016d) (w 0x2c212dc6e9134e 0xcd42008069024a 0x113400c40b18cba 0x259416e89691bda)) (q (w 0xeea00cc34301a6 0x48407b40d3800a 0x2072090c01709b2 0x98e42f825d80be) (w 0x19742038cf10445 0x9ce2e388da8447 0x9ae13583751ba5 0x217213dcaf710e5)))) (q (q (q (w 0x191c059806380c6 0x1a6415ac5f30167 0x15215cca1704c6 0x156c161c153029a) (w 0x29c10083e3052a 0x1b9439581bb13ba 0x1b7437184910d7e 0xac07581d90186)) (q (w 0x228417b82f91012 0xae3328c5d05c6 0xac10182b504c5 0xfb430c402b8572) (w 0x31443540c38b8a 0x18a015c02b10d2 0x98c0598a5f03da 0x1862015c02b0516))) (q (q (w 0xa92031c38f13ba 0x18c2ba82cd0892 0x1bfc37d8909071e 0xddc4a640b38de2) (w 0xbe431180b30377 0x2ce378895b0e2a 0x2cc17185d305f1 0x2e20f6c5fb0056)) (q (w 0x1ac06e844f009a 0x18c1668199054a 0x1bfc37d890913ba 0x1abc38a81bb0de2) (w 0x152026c6f90de2 0x15610083e3014e 0x1ba439789bd0d82 0x152031c9eb0e0a)))))) (q (q (q (q (q (w 0x15635f86e50e56 0xb3437f86fd0762 0x18c24685d90c32 0x32ec0a78153029a) (w 0x7b407880eb01ea 0x1692031c02b0bf6 0x15841058647060a 0x154390406b852a)) (q (w 0x18842ba83c916ce 0x14640a9814d0c12 0xc9c035855b0aae 0x18c211894d1976) (w 0x134171866504c6 0x7b407a80f101d6 0x15601585f30bf6 0x187c1718c5d0165))) (q (q (w 0x1994349406385f2 0x18c07580f1009a 0xca407e404d8406 0x121c4cf8c5d1976) (w 0x1360158055009a 0xbea02ac04702b5 0x1540aa406b8ade 0x29e18285a880ab)) (q (w 0x17cc059c20b10b6 0x37602680b990d6 0x12a427e892d10e5 0x83c07480f5109a) (w 0x136026885b01ba 0x187c387834d05f1 0x267c475894d0e6a 0x2d244ee40dd848e)))) (q (q (q (w 0x1a4c30f866305f2 0x91c06e828f0c2e 0x53a07ec5fd158e 0xe0439783e30586) (w 0x2c0c07a842b13d6 0xa5c1478617090e 0x2b1c07e8c6b0526 0x2fc430840fd8bfa)) (q (w 0x8b434c41bb8bb2 0x1342fe80fd03db 0x2352015c0170056 0x80640e804d8ace) (w 0x18c49d85f30405 0xc14100881b143e 0x18e40b881d07de 0x3a407a87b51029))) (q (q (w 0x18e412881700c6 0x18c07e804d1035 0xae015881d1032 0x5540ad805500ed) (w 0x18e33189dc809b 0x1bec2e28b050c21 0x2ac54840779b8e 0x9fc15740fd81ee)) (q (w 0x219c3bc8549030a 0x3f410580a71096 0x18c2ae40a78be6 0x29c6e386fb0d26) (w 0x26d402680e901ea 0x1a841b286b90d62 0x5c1c3864b0336 0x1ac245829c80c7))))) (q (q (q (q (w 0x184c30b8b430bb2 0xb2c03782e501aa 0x1ac435c804d0252 0x1b7c02a815b02aa) (w 0x213458e885a80d7 0x2e4202806a814f 0x18c0cf86f913c6 0x18c059886a80d7)) (q (w 0xe2451c8c788167 0x1a1a05cc6990672 0xf242ba85d50d42 0x2e417b81d90376) (w 0x3064481865b0c36 0x29c426847d0d26 0x5c1c3864b10e6 0x278c39486df0be6))) (q (q (w 0x2cc2f98dc70df6 0x21ac03580f501e2 0xae01581c500c6 0x2e5c31c86151961) (w 0x82c41f81471276 0x2422031c30507de 0x2e4c015406b8912 0x20c1d588268057)) (q (w 0x20ac1f78a4f0e6e 0x1cd2053c83706b2 0x2ce2b68773143a 0x7a07ec61f0455) (w 0x2c742a8854f00ae 0xae053802a80af 0x136407b83050241 0xae0158121802e)))) (q (q (q (w 0x3a407a87b510a1 0xd04122886a8377 0x22140dd87b304ba 0x80619e8b9083b3) (w 0x802083c1070625 0x99410583070c72 0xac0ec83ef060a 0xbc404181de83b3)) (q (w 0x82c40b8107018a 0x46406341078c8e 0x68c4ea8091013a 0x21740e385a28233) (w 0x2be41cf82fd0786 0x95c08c884b01ea 0x9941608779012a 0xd413281070682))) (q (q (w 0x5c0ec80f70056 0xac09088668057 0x1544210402b83b2 0xdec59e82d4820f) (w 0x125c050829f02f6 0x26240838435003e 0x6941b3814706fe 0x207443582ff0efe)) (q (w 0x9d2090c1bb0056 0x4a41c182e501aa 0x21443588727008e 0xd543ed815502b6) (w 0x484435819b0732 0x2e4c01588370376 0x13f4118412189b2 0x125c15541bb8952))))))) (q (q (q (q (q (q (w 0xb8c62e8b7683b3 0x3674100c2fd0c3e 0x642107c1cf1aee 0x373c22f84810aa2) (w 0x1ddc107877c8323 0x2cfc2f5422d828a 0x104050829b02f6 0x41c0ec8435003e)) (q (w 0x6940c8822d04ae 0xd9c0a3837f1312 0x41c21a404185fe 0x2b7c3bb8257115e) (w 0x6940c8884f039e 0x3d41b3814706fe 0xeb2020c04101d2 0x8b600f8be505aa))) (q (q (w 0x11840e783c313ed 0xfac2a585ed1036 0xcdc0ec809f045a 0x1dc40a38989165a) (w 0x10440a80f505fe 0x8d433b40419726 0x11f40c1809107ae 0x16bc22f84f708ea)) (q (w 0x36443485671b9e 0x6ec02083ef002e 0x156c14c8d488083 0x189c331855d1a22) (w 0xb9406a8d77036e 0x5540ad8047019a 0x1cfc393823b0fb6 0x204a04fc19b06aa)))) (q (q (q (w 0x3ac066806d058e 0x2e4c066c19b013e 0xac02081bb028a 0xe2c02a422d8242) (w 0x128444e82f9137a 0x107c2118bc10c4a 0xa2441980c3039a 0x1be44f1873d0dd2)) (q (w 0xee45c982c7038a 0x5144268231833e 0x3d442642358376 0x1040dd822d046a) (w 0x2452020c02b0242 0x894419870700e2 0x5140e48241057e 0x4840e487d30376))) (q (q (w 0x10e2020c0410056 0x87c3e9807100da 0x72412082bf044a 0x644107887c8243) (w 0x6c4445814706fe 0xbfc3c38825108e 0x21cc2e8885901ea 0x484020802b110a)) (q (w 0x6c6020802b108e 0x6c404f87490461 0x22142e8885901ea 0xac02088471116) (w 0xd9c2a480a48083 0x27e42582ff0ef2 0x1de40bf80990175 0xd9c2a480a5034a))))) (q (q (q (q (w 0x205c425809f01d2 0x5c07b803510b6 0xd3a04cc02b0082 0x5cc048867f05e2) (w 0x19dc0e58a0506ae 0x73c42e85670b5e 0xd9c0d2837f038e 0x8044ed409f84ae)) (q (w 0x168a052c0f505f6 0x27c42e85291b4a 0x1de405281c7039e 0x48404c80f505fe) (w 0x20ac015881710b6 0x10407b803510c2 0x21840664099802e 0xac04c885b1056))) (q (q (w 0x5c02080f7006a 0x764354829e806b 0x2740448177075a 0x6ac4ea86710122) (w 0x32ec3c3808984ae 0x5c02080f70cbe 0x219c13d8035104a 0x26601a80170082)) (q (w 0x2760cd815106b9 0x211c015809904f6 0x10401a88671116 0x2dc11c402b802e) (w 0x12c1f240358bea 0x121c06e87d113b2 0x2dc01a8085091a 0x17c40a40419726)))) (q (q (q (w 0xac0a2804101ea 0x1bbc39680f28133 0x28542988a2b0e0a 0x158c5c9856d1816) (w 0x2661cc8098813f 0x12441588d3f1201 0x1de408983a507aa 0x21c1bf81a5049a)) (q (w 0x104074854906ce 0x205c015882b002e 0x3d402040878132 0x26441580871096) (w 0x10601588950056 0x14f40c4816f003d 0x50c03e80a9017a 0x6941bf806708ce))) (q (q (w 0x1de41648d9680cf 0x17d42a4836700ce 0xac01b8399102e 0x47a033c041002e) (w 0x5fc1bd817b167e 0x41c21a801f0142 0x6944c4836703b2 0x1ddc5608d9680fb)) (q (w 0x20540a3837f00fa 0xac02080670bea 0x214246834a810f 0x2162fa8203056e) (w 0x7340428ca505f1 0x3d405b80a5039e 0x2e4c0a28087010b 0x21e015804100ce)))))) (q (q (q (q (q (w 0x2660a280851095 0x1b2c52381fb01f9 0xcc42fc869902a2 0x26407d85c317ae) (w 0x2e4c04385f5028a 0x106015804100ce 0x2d0c2b18c0b01e5 0x134094806f05ca)) (q (w 0x1ac439886df0dd2 0x15437c89e30d72 0x67c686815502b6 0x3a43da404d8336) (w 0x2e4c26c826b009a 0x36a033c02b0082 0x32419e80c7020e 0x262404a81a303b2))) (q (q (w 0x1343bb80e9028e 0xd940e280b3136a 0x19c0a284d90336 0x19e01580411726) (w 0x1140c282510231 0xd944da86af0ef2 0x3ac00b80371056 0x9ac02680e901e2)) (q (w 0xdc4ea80830336 0x3d4026406f802e 0x17e40a740839096 0x20c12480879ab6) (w 0x1bc0a2819b04d6 0x2e4c033802b0082 0x121c341807680cf 0x2bac30b8341091a)))) (q (q (q (w 0xd5439882c70bea 0x2e4c0cd82b300df 0x136403380410056 0x1dc1cc814480ef) (w 0xacc04e806e80ef 0x20aa037cb930336 0x5c03b806f0196 0x10603380410056)) (q (w 0x13cc09f85250121 0x13f410d822911d2 0x6d44ff40679972 0xd8a037c0f506c2) (w 0x1a8c393838301aa 0x3d403786dd0dc2 0x17d40f6803480df 0xdb455a4035802e))) (q (q (w 0xd203bc0f50096 0x2e4c033884d01ea 0x21a201ac0170f9e 0x20e00b80d91bca) (w 0x1c9c121841f0795 0x8fa04ac6f9142e 0x95204cc1fb04c2 0x17d4000807105c2)) (q (w 0x2546d840a1816e 0x26204acb930406 0x228404a40998bea 0x2dc05080990406) (w 0x21345c980f50bea 0x1f3c26c80350106 0xb8c09b4095802e 0x2540e78d7705fa))))) (q (q (q (q (w 0x20c42680f51726 0x5c01a80990f9e 0x17fc1f24035996a 0x188c041c2171a12) (w 0xc0008129004e 0x1b9c37c87310d62 0x65c9819f0de2 0x12c5bd81bf0b2d)) (q (w 0x188c17286af0007 0x1ab436e80011686 0x60cf8b930df2 0xc58d8d6302ad) (w 0xbf431182e503a6 0x34341a0819705f2 0x1cc404140018002 0xe37886e70df2))) (q (q (w 0x9e02080671099 0x12e30083750d31 0x158c03b839f0005 0x9c07a87ff0002) (w 0xd426c8b930096 0x5a000c02b0082 0x602080010f9e 0x56c014804700dd)) (q (w 0x242001c0f502aa 0x19245c184f90282 0x162c42684fd0952 0x185c22380c2804f) (w 0x1cf416385f514e2 0xee43ff87490df2 0x2645c9802701ea 0x1aba014c017006a)))) (q (q (q (w 0x158c6d480770fa6 0x1d2437c8029039e 0x20bc01380f50ffe 0x5c01a8b930132) (w 0x20bc00080170f9e 0x2162000c02b0082 0x14a013c0010156 0x1b2c332843d016e)) (q (w 0x291c495830119ce 0x170c5eb83310bf2 0x54407d888b108e 0xac000802710ce) (w 0x7ec6da822a8053 0x170c49580a1016e 0xd6423888b013a 0x2f5c19885f90d95))) (q (q (w 0xa401a815101f6 0x222c423802710ce 0xa013c02b0002 0x3d4412808d013e) (w 0xac01884b50cbe 0xe0008847004e 0x222c001826b0099 0x9c01880f50002)) (q (w 0x222c04240038056 0x35414c4029908e 0xe0c35781cf0a62 0xd540f980550e4e) (w 0xa40cd883516fa 0xac01380f50006 0x21cc000888b108e 0x61c40b40018002)))))))) (q (q (q (q (q (q (q (w 0x192c34e830500ae 0x5c131866d0007 0x4c403440278002 0x212a014cb930eea) (w 0x2602015c81500be 0x94c0ac802f19d2 0x59c01f849f0986 0x9c01589c10a66)) (q (w 0x9e000865d1726 0xac1318003002d 0x4336802701ea 0x9e09883528007) (w 0x27ac5ae8ca10579 0x3174058839b142e 0x197403d8c7b066a 0x1d1c44b802701e2))) (q (q (w 0xe000800304e6 0x2bf40608c7b014d 0x307c0008003070e 0x2ac41540038002) (w 0xe1c57e80c1028a 0xbe29a8a8c8057 0x3140ef808f0a21 0x21ac40c837f0636)) (q (w 0xc60008c1f0006 0x100426e812507cd 0x77201ac4250946 0xd429c80f50d22) (w 0xcd42ee87310e7e 0x25945ae8969024e 0x2bf41a1865d0542 0xc0188c1f070e)))) (q (q (q (w 0x2ac426403f8002 0xc07a804190b6 0xa840ee4047807e 0xf457c82fd0ae6) (w 0xd0c34887751726 0x401880030082 0x29ca001c047007e 0x2e4c0cf82a104be)) (q (w 0x3d439b83250eea 0x2ac42d40318686 0x942cc402b8056 0xa4c42f806d1bba) (w 0x285c04482230bfa 0xbfc62e88970ef2 0x1974415885b102e 0x4c43ba8b930056))) (q (q (w 0x17402140258156 0xf632e833515ca 0xeba01fca17112d 0x364c29481c70baa) (w 0xf4c0348345057a 0x216c01e885d0083 0x197419a8b931056 0xac01280e90156)) (q (w 0xae07a830a804b 0x21a460f819110d5 0x20640d2837f0056 0x216c42681470062) (w 0x307c428402b804a 0x51c1bf81910063 0x212c40a884f034a 0x30401e802901ea))))) (q (q (q (q (w 0x940a28b930056 0x6a012c0010006 0x1c412d401b8686 0x300c0db84330d5e) (w 0x9c37c86fb13c6 0xcd41ff801b0262 0xa636b87470cba 0xd0c57581530031)) (q (w 0x36402088688033 0x14426865d066a 0x31ec139801901d2 0x31ec1398029002e) (w 0x5f430585528033 0x54c6c9840109c6 0x9c01f8151029a 0x1d1c46d809d112e))) (q (q (w 0xcd413980190552 0x9463d825f0cba 0xcd2000c0030002 0x242001ca870c3e) (w 0x424029401981f2 0xc0452381c50c3e 0x1e7c2fa8dc70b86 0x1e8402f879100c6)) (q (w 0x1e6a012c0010f32 0xef401240278002 0x940698001152e 0x35da012c0170002) (w 0x242014c0250502 0x6340c182d51192 0x17cc23a821508fa 0x16bc6e788d708be)))) (q (q (q (w 0x94000802707de 0x1e7432e8a630057 0x943d08065007a 0x1ada01fc001004e) (w 0x51c024802901de 0xb1c4fa888d044a 0x1e5c05181cf0c92 0xa60128001004e)) (q (w 0x17cc0fc8a290b55 0x1f455e818d1306 0x941f78649028e 0xe64014879106fe) (w 0x4013803f0f4e 0x2f0c0ec84128083 0x80c01c404389fa 0x10c3cb80290146))) (q (q (w 0x16541e183dd031a 0x263c59a85f50646 0x1e7c10c856304ce 0x194325879d0082) (w 0x9400b80270f42 0xa6000803f0f4e 0xa401580750f3d 0x43cc8001028e)) (q (w 0x282430685568053 0x1e7437d85f3005e 0xf412f874711b6 0xc01387a100ca) (w 0x143cb86db057a 0x401480d3004a 0x34c54b8647002e 0x60008029002e)))))) (q (q (q (q (q (w 0x4e403f82a30121 0x2001c161025e 0x7dc00040258046 0x2012c86b004a) (w 0x4cc11040038006 0xc1404b86470416 0x79c00040278002 0xe0d780028053)) (q (w 0x584095810b1171 0x5c444c402b8002 0x15fc057402f8cc2 0x265201cc505026a) (w 0x1a017c851005e 0x1e18881ff0d9e 0xa4013802f0049 0x92c42d4025912a))) (q (q (w 0xa432e884b0686 0x192c0eb402f804a 0x5c000866d007b 0x94017803f902e) (w 0x324557800e805f 0x1c1b8833d081e 0x3fc04882090622 0xac04b8b4102ba)) (q (w 0x197c01281330342 0x216c000802f0052 0x12440074007804a 0xe9415882d70c2e) (w 0xdfc0d483670bea 0x197c142885b10be 0x1c013802f0002 0x2003c029004a)))) (q (q (q (w 0xe42001c0070006 0x3fc08585df074e 0x141404b81630296 0xc00380010276) (w 0xe00080070a0a 0x2003c34100d5 0x443464025879a 0x1e1a008c8590382)) (q (w 0x1574350819d0d8e 0x13041e18415090a 0x18ec24d81150022 0x119c4bb81e10036) (w 0xe9c02280811706 0x192c07f810b073a 0x4ec00b814b00ca 0x192401c857f1726))) (q (q (w 0xc07487490002 0x2092008c0ab004a 0x4544e084bf0026 0x25dc0f0863b0936) (w 0xe741d380811706 0xe409d80ff0216 0x9407480010c92 0x460558011102a)) (q (w 0x141400889170001 0x14141e040118002 0xa42008c0010022 0x25944b483730a5a) (w 0x52c032889711b6 0x219a009c3430002 0x212c0088001019e 0x14c4247401b8022))))) (q (q (q (q (w 0x15b4159833b000e 0x52c032819d0e3a 0x4400080230006 0x11cc5128090800f) (w 0x8bc0c488f702d6 0x9441c280ad0a46 0x9600081330022 0x14f41d682790479)) (q (w 0x24c0128207086a 0x1a84001800117d6 0xe1c012c0170c96 0x218400381a1001e) (w 0x44433801b096a 0x3bc17d40278002 0x89402486b705ca 0xd240e780a313ea))) (q (q (w 0x52c1638007004e 0xc43388610002 0x1e00880170036 0x277c19b85af19ad) (w 0xdfc0998179074a 0x124416486170bea 0x40d780230006 0x12d4003828506ce)) (q (w 0x9e00888670036 0x22e43af80ff1a35 0x218a014c0110002 0x13dc01483d711fe) (w 0xa62b380010b5e 0xa407b813300e9 0x5c013800f0642 0xa141b38001035e)))) (q (q (q (w 0x219c00d84b5000e 0x7e46df40278022 0x400182c91306 0x19a40b683788053) (w 0x3c1bf802b85a6 0xd9c01383490052 0x219c00b8007050a 0x1e008801b096a)) (q (w 0x1c1a1871d0005 0xf5417580508037 0x24c0af88b9004f 0x1de40d6810f0a16) (w 0x6e00880010036 0x4400d88e71095 0x8c003803f000e 0x7f2003c0010022))) (q (q (w 0x5c00380370ad6 0x112a00dc0010296 0x1244f18c370e46 0x8941a0833b0526) (w 0xb1438e80df1306 0x1c1c38233000a 0xbe00181cf002e 0x57c096802711f1)) (q (w 0x6b4087850b0126 0x6c43e802f0f0e 0x4400380370046 0x8a00dc001002e) (w 0x4e00880010026 0x30e42f0401b8036 0x43c28580278206 0x2344013402f835e))))))) (q (q (q (q (q (q (w 0x401781a1021e 0x6c00b8007000a 0x30dc2fc83b48037 0x89402483330682) (w 0x213c0e789f50576 0x7145ca800f004a 0x4011888d0342 0x21641c388530022)) (q (w 0x5c00380050036 0x4e0098003058e 0xdfc20c8cd70749 0x8441b381330352) (w 0x159c32385af0db2 0x44a0889502f2 0x1400d88590026 0x8e0088017000e))) (q (q (w 0x6e40fc82131305 0x6cc001889502f2 0x8c4278029001e 0x4003800510b2) (w 0x4400d80131282 0x4c4a0837f002e 0xe00b80110036 0x6c009803d1281)) (q (w 0x19b400080170022 0x87444940018006 0xa1c43340038002 0x21c07b40078002) (w 0x222c42384b5003a 0x136400a87a70336 0x3e4398001000e 0x3c41284d90c7d)))) (q (q (q (w 0x1682003c001000e 0x1e003800f8002 0x1ca008c0010971 0x135a003c001000e) (w 0x874496800300c2 0x22c400085490236 0xe00085490236 0x2d431b811b09a5)) (q (w 0x106c1e985b900b6 0xa009c001000e 0xe00980070a12 0x1e62003c0010301) (w 0x2a5a009c00105da 0x4001801d002a 0x7fc13b8058802b 0xea00bc209046e))) (q (q (w 0x217a00dc0010236 0x7400187b1183e 0x35a011c0010236 0x8c001832b18f6) (w 0x7d400080150036 0x110c0008003003a 0x4001801d0ede 0x1e6408088168007)) (q (w 0x15441f840158002 0x18a42f38117003e 0x9f450d8cc307f6 0x41b58989043a) (w 0x6e00182850d42 0xdac3148be507e1 0x1a2c66185e703de 0xa143508a1b0036))))) (q (q (q (q (w 0x6e00086350006 0x27245be804f0ca9 0x7e0cc888105fe 0x157a006c2490019) (w 0x407340238002 0x9e00080ec804b 0x472014c0010325 0x40f4402f8002)) (q (w 0xf600081da8073 0x87201fc00103dd 0x414140418002 0x116000832c8087) (w 0x7c2023c0010605 0x403c40498002 0x13600083508097 0x1bca027c00106d5))) (q (q (w 0x41fa40518002 0x1560008b1080a7 0xa9a02bc0010559 0x42ac40598002) (w 0x176000836880b7 0x110202fc001031d 0x418c40618002 0x19e000851a80c7)) (q (w 0x18b2034c0010b95 0x41ad406b8002 0x76000801c80db 0x26a037c0010979) (w 0x43b740718002 0x1d6000810480e7 0x45a03bc0010745 0x40f240798002)))) (q (q (q (w 0x1f6000810080f7 0x78a03fc00103d5 0x401940818002 0x8600080208067) (w 0x5d2041c00101c9 0x401d40858002 0x21e00082f48077 0x22a044c0010221)) (q (w 0x40a4408b8002 0x23e000824e811b 0x62a049c00107e5 0x3a402f40018002) (w 0x1e5c03e830880bf 0x15ea04ac0030ad6 0x21c204cc65f001a 0x24204dc865051a))) (q (q (w 0xec01c806100ea 0x1d200bc01700eb 0x1040424075811a 0x216400e8030813b) (w 0x197a04ec003013a 0x1d404280030082 0xce41ec83de813f 0x1d401d80e9010a)) (q (w 0x8404d809d013e 0x5a01dc09d00ea 0x1ec01d801785b6 0x8c4a3403b810a) (w 0x1d401d80850006 0x5e03d8085002e 0x185c53880bf04dd 0x15ac57582b31b8e)))))) (q (q (q (q (q (w 0x17d400b82c70042 0x7400188510077 0x74001803080eb 0x2e4c02a403180ea) (w 0x7e410f826d06e6 0xacc1ca83711722 0xb1c0108039072e 0x15b43cd4075802e)) (q (w 0x8341b888490002 0x19416381a704be 0x2e9c3f98b930c92 0x5c01080310566) (w 0x128429b829880cb 0x2d3c1d086af0706 0x742b5882f10d6 0x2df401e8be9002e))) (q (q (w 0x1be436f872300ca 0x1fcc5d382b313c6 0xc45c980210ad6 0xa201ec075002e) (w 0xcf2014c03f00f2 0x1e9201fc04500ba 0xe40144065800a 0x4f403080908053)) (q (w 0x18601c803f0286 0x217c2fa88db0075 0x220a01dc03d003a 0xec0188005195a) (w 0x372c0254031803a 0xfc0a1813d0122 0xc400b82c70042 0x251a01dc0950063)))) (q (q (q (w 0xc26c806500fa 0x106201dc03b0062 0x19240a3806300ba 0x212a009c03b0026) (w 0xc40018815009a 0x24431980e28077 0x6c014868915c2 0xc402780410812)) (q (w 0x209200dc6a10c92 0x17d4016801b183e 0xc440e88171032 0xaa00dc017003a) (w 0x1de4190869d06ce 0x134415885b003e 0x4c00b801b00da 0x225442840138076))) (q (q (w 0x140098003003a 0x307c04c40178026 0x220c001885709b2 0x184009801d002e) (w 0x4e1df815c8007 0x5e035805b0121 0x6e01780810049 0xc441048041002d)) (q (w 0x5e01c808b067a 0xe5442882c703ed 0x41b8802102d2 0xe409d831703f2) (w 0x5a442840018c92 0xc5c1b881f90416 0x1e5c02b8147062a 0x2ac40a884d0002))))) (q (q (q (q (w 0x600180390c92 0x23c03788b9002d 0x21c19c8aeb16ba 0xc42e80210f32) (w 0x31741ba8194803b 0x225c50989a9174e 0x5cc00b88670cba 0x8400e80570036)) (q (w 0x212c415885d10b6 0xe45c98001102e 0x14c441d40018006 0x2b4c1348054802f) (w 0xe541c98b95112e 0xe40a3831506e2 0xcf200ec0210c92 0x13c18a8091004e))) (q (q (w 0x2343248039028e 0x2e4c00e401f80ae 0x1a40238090803b 0x7c0b28790804b) (w 0x76001801d1032 0x1a404488b90025 0x1d0a009c0770082 0x92c19c80970112)) (q (w 0x684009865f0cba 0x4e3cc84b500ee 0x197429982710011 0x19c03740098ada) (w 0x4c15980170012 0x218442e882b0f32 0x26001885b0042 0x9419e81730379)))) (q (q (q (w 0x197a009c08b008e 0x2402b801316be 0x7440b885d10b6 0x60018001096a) (w 0x15c0ea4009809a 0x442d8387002a 0x15c00980030012 0xe1c004801510b6)) (q (w 0x112000c0030002 0x12c0418173067a 0xe1418940138086 0x190c0098049040a) (w 0x1e62009c0010072 0x4c325867300ae 0xc000800910b6 0x1641028d348003))) (q (q (w 0xc1af884e8013 0x66c124814e8027 0x208c01b8824802b 0x19b42848aec802f) (w 0x156c2968d5c803b 0x1e4c14688270cd6 0x40cd8013114a 0x1e92009c65d0c96)) (q (w 0xd2443e401f81a6 0x3da012c00310f6 0x223c013c895077a 0x4350801109b2) (w 0x7c067806e8053 0x1cb42fc8034803f 0x5446ad86a7002a 0x9442382271766))))))))) (q (q (q (q (w 0x441638b9309b2 0x5c0108029003e 0x9a008c0010d42 0x24c00c401589b2) (w 0xdc454881a30066 0x2bac1ca83390172 0x1ddc2948015058e 0x197c010888d0ab6)) (q (w 0xe4008881510ae 0x4600084d90492 0x31745ae85cf04b1 0x1641878874802b) (w 0x5e0018039112a 0x19743368b5b0029 0x5c00ac0030bae 0x21ea00bc0110002))) (q (q (w 0x5600a80030386 0x460008011002e 0x3c34f841b1215 0x5e008801d0022) (w 0x136400688950cd5 0x5c008864b0002 0x2c60f8d7a801b 0x6400984428033)) (q (w 0x5c006866d0d3e 0x1cc006c0110016 0x85446f8a9a8023 0x22540bc80710072) (w 0x92426c865f00a6 0x54009c0110002 0x17a00ac0010022 0x19ac5b880390046)))) (q (q (q (w 0x4c00a864b183e 0x36000800d0022 0x3e006800f10e5 0xe400d85110011) (w 0x128c51e4009801a 0x1440e88bb30c4e 0x3440aa40118d5e 0x4340088123094a)) (q (w 0xfa4113882f0ac6 0xacc4f186f909b2 0x21b4434865d0f26 0x3440c8021174e) (w 0xb62008c0030002 0x30dc0a886af000e 0xacc11386f90022 0x1e4c0108ba70012))) (q (q (w 0x20bc26c83e910d2 0x3c32e84b510da 0xc000800d1032 0x301c16f400780e6) (w 0x38440c869f15ae 0x2c435824909b2 0x1c426800510e2 0xc00688690002)) (q (w 0x12c1bf807e8007 0x1443880030046 0x40068007109a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h47 h52 h56 h58 h59 h63 h64 h78 h79 h91 h92 h100 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2652808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z958 u27 27),(R u100 Z1848 100),(R u63 Z2824 63)⟩,⟨⟨(R u100 Z176 100),Z4149,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1109 85),(R u101 Z2000 101),Z3193⟩,⟨Z488,(R (R Z1336 u92 92) u122 122),Z2253,Z3551⟩,⟨(R u79 Z760 79),(R u79 Z1587 79),(R Z2588 u122 122),Z3912⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4074,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1874 37),(R u57 Z2926 57)⟩,⟨(R u78 Z288 78),(R u85 Z1159 85),(R u57 Z2074 57),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨Z512,(R u21 Z1452 21),(R u101 Z2316 101),Z3632⟩,⟨(R u79 (R u78 Z804 78) 79),Z1647,Z2639,Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),Z1905,(R u121 Z3028 121)⟩,⟨Z401,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3384⟩,⟨(R u91 Z554 91),Z1511,(R u78 Z2362 78),Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R Z2695 u120 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4127,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),Z1957,(R u57 Z3112 57)⟩,⟨(R u65 Z446 65),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495⟩,⟨(R Z614 u92 92),Z1539,Z2488,Z3854⟩,⟨Z922,Z1785,Z2770,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4044,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z970 91),(R u100 Z1857 100),(R u56 Z2862 56)⟩,⟨⟨(R u100 Z180 100),Z4157,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1128,Z2020,(R Z3206 u122 122)⟩,⟨Z495,(R (R Z1340 u92 92) u122 122),(R u100 Z2263 100),Z3598⟩,⟨(R u79 Z771 79),Z1608,(R Z2593 u122 122),Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u37 Z1885 37),(R u121 Z2935 121)⟩,⟨(R u79 Z331 79),(R u85 Z1169 85),(R u121 Z2093 121),Z3321⟩,⟨(R (R Z538 u15 15) u27 27),(R u21 Z1462 21),Z2329,Z3641⟩,⟨(R u79 Z809 79),(R Z1655 u92 92),Z2645,Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1052 21),(R u37 Z1910 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z405,(R u56 Z1201 56),Z2152,Z3420⟩,⟨(R u91 Z558 91),(R Z1521 u14 14),(R u78 Z2374 78),Z3745⟩,⟨Z894,(R Z1734 u36 36),(R u37 (R u21 Z2719 21) 37),Z4001⟩⟩,⟨⟨⟨Z141,(R Z4133 u112 112),Z141,Z141⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z3138 121)⟩,⟨Z459,(R u121 (R u91 Z1265 91) 121),Z2200,Z3501⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1543 78),Z2537,Z3898⟩,⟨Z926,(R u100 Z1796 100),Z2797,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z980 91),(R u100 Z1864 100),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z184,(R u21 Z1133 21),(R u56 Z2031 56),(R u63 Z3226 63)⟩,⟨Z499,(R (R u91 Z1388 91) u92 92),(R Z2272 u112 112),Z3604⟩,⟨(R u79 Z775 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2613,Z3925⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1027,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),Z1182,(R u121 Z2106 121),Z3326⟩,⟨(R u79 Z543 79),(R u85 Z1488 85),Z2340,Z3649⟩,⟨(R u78 Z817 78),Z1659,Z2677,Z3987⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4117,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R Z3099 u122 122)⟩,⟨(R u1 Z414 1),Z1214,(R Z2166 u122 122),Z3427⟩,⟨Z570,Z1527,(R u79 Z2426 79),Z3756⟩,⟨Z899,(R u100 Z1751 100),(R u101 (R u85 Z2745 85) 101),Z4005⟩⟩,⟨⟨⟨Z155,(R Z4138 u112 112),Z155,Z155⟩,(R u21 Z1085 21),(R u101 Z1985 101),Z3168⟩,⟨Z473,(R u121 (R u91 Z1277 91) 121),Z2217,Z3517⟩,⟨(R u79 Z656 79),Z1553,Z2551,Z3903⟩,⟨Z930,(R u100 Z1800 100),(R Z2803 u120 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4070 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u100 Z1868 100),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z247,(R u21 Z1144 21),(R (R Z2061 u112 112) u120 120),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z503 78),(R (R u91 Z1392 91) u92 92),(R (R Z2299 u47 47) u173 173),Z3610⟩,⟨Z795,Z1635,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3930⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4090,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,(R u101 Z1896 101),(R u121 Z2943 121)⟩,⟨(R Z375 u136 136),(R u56 Z1191 56),Z2126,Z3357⟩,⟨Z547,Z1500,(R Z2351 u14 14),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u100 Z2687 100),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u65 Z437 65),Z1222,Z2170,Z3469⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1533,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3810⟩,⟨Z906,Z1758,(R u56 Z2765 56),Z4012⟩⟩,⟨⟨⟨Z172,Z4143,Z172,Z172⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z480 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2221,Z3524⟩,⟨(R u78 Z720 78),(R u91 Z1580 91),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩,⟨Z936,Z1817,(R u56 Z2813 56),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4041 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z962 u27 27),(R u100 Z1849 100),Z2851⟩,⟨⟨(R u100 Z177 100),Z4151,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1110 85),Z2009,Z3198⟩,⟨Z489,(R (R Z1337 u92 92) u122 122),(R u100 Z2257 100),Z3557⟩,⟨(R u79 Z761 79),(R u91 (R u79 Z1591 79) 91),(R Z2589 u122 122),Z3913⟩⟩,⟨⟨⟨Z35,Z4076,Z35,Z35⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨(R u78 Z291 78),(R u85 Z1166 85),(R u57 Z2076 57),Z3317⟩,⟨Z516,(R u21 Z1456 21),(R u101 Z2317 101),Z3635⟩,⟨(R u79 (R u78 Z805 78) 79),Z1652,Z2641,Z3935⟩⟩,⟨⟨⟨Z87,Z4097,Z87,Z87⟩,(R u21 Z1045 21),(R u37 Z1906 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z402,(R u56 Z1197 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3412⟩,⟨(R u91 (R u79 Z555 79) 91),Z1513,(R u78 Z2365 78),Z3694⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,Z2700,Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4128,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z447 65),(R u57 Z1242 57),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3496⟩,⟨(R Z615 u92 92),(R u78 Z1540 78),(R u57 Z2490 57),Z3866⟩,⟨Z923,(R Z1786 u36 36),Z2771,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4045,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z971 91),(R u100 Z1858 100),(R u56 Z2863 56)⟩,⟨⟨Z181,Z4158,Z181,Z181⟩,Z1129,(R u56 Z2021 56),(R Z3207 u122 122)⟩,⟨(R u78 Z496 78),(R u91 Z1381 91),(R u100 Z2264 100),Z3601⟩,⟨(R u79 Z772 79),Z1609,Z2594,Z3921⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4083,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121)⟩,⟨Z332,(R u85 Z1170 85),(R u121 Z2096 121),Z3322⟩,⟨(R u79 Z539 79),(R u21 Z1464 21),Z2330,Z3642⟩,⟨(R u79 Z811 79),Z1656,Z2646,Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1053 21),(R u37 Z1911 37),Z3052⟩,⟨Z406,(R u56 Z1202 56),Z2156,Z3422⟩,⟨Z565,(R Z1523 u14 14),(R u78 Z2375 78),Z3746⟩,⟨Z896,(R Z1735 u36 36),(R u37 (R u21 Z2720 21) 37),Z4002⟩⟩,⟨⟨⟨Z146,(R Z4134 u112 112),Z146,Z146⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R Z3155 u127 127)⟩,⟨Z462,(R u121 Z1268 121),Z2205,Z3503⟩,⟨(R u79 (R u78 Z645 78) 79),Z1544,Z2541,Z3899⟩,⟨Z927,(R u100 Z1797 100),Z2798,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z981,(R u100 Z1865 100),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u100 Z185 100),(R u21 Z1140 21),(R Z2033 u36 36),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z500,(R (R u91 Z1389 91) u92 92),Z2276,Z3606⟩,⟨(R u79 Z776 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4087,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1031,(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨(R Z349 u69 69),Z1187,Z2112,Z3327⟩,⟨(R u91 (R u79 Z544 79) 91),(R u85 Z1490 85),Z2341,Z3651⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),(R u100 Z2681 100),Z3988⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R (R Z3100 u92 92) u122 122)⟩,⟨(R u1 Z420 1),Z1216,(R Z2167 u122 122),Z3428⟩,⟨Z576,(R u78 Z1529 78),(R (R Z2429 u112 112) u127 127),Z3765⟩,⟨Z900,(R u100 Z1752 100),(R u101 (R u85 Z2746 85) 101),Z4006⟩⟩,⟨⟨⟨Z158,(R Z4139 u112 112),Z158,Z158⟩,(R Z1102 u150 150),(R u101 Z1986 101),Z3178⟩,⟨Z474,Z1288,Z2218,Z3519⟩,⟨(R u78 Z706 78),(R u63 Z1557 63),Z2560,Z3904⟩,⟨Z932,(R u100 Z1801 100),Z2806,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4071,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u100 Z1869 100),(R u57 Z2923 57)⟩,⟨(R (R Z269 u5 5) u14 14),(R u85 Z1156 85),Z2064,Z3303⟩,⟨(R u78 Z504 78),(R u91 Z1393 91),(R u101 Z2304 101),Z3611⟩,⟨Z796,Z1641,Z2627,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4091,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨(R Z379 u136 136),Z1193,Z2135,Z3359⟩,⟨(R u91 Z548 91),Z1501,(R Z2353 u14 14),Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2688,Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4124 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),Z3105⟩,⟨(R u65 Z440 65),Z1225,Z2185,Z3470⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1536 78),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3816⟩,⟨Z908,Z1763,(R u56 Z2766 56),Z4013⟩⟩,⟨⟨⟨Z173,Z4145,Z173,Z173⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R Z481 u14 14),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,Z3525⟩,⟨(R u78 Z721 78),(R u79 Z1582 79),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3909 u112 112)⟩,⟨Z943,(R u100 Z1845 100),(R u63 (R u56 Z2814 56) 63),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z967 91),(R u100 Z1853 100),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z178,Z4152,Z178,Z178⟩,(R u85 Z1111 85),Z2011,Z3204⟩,⟨(R u78 Z491 78),(R (R Z1338 u92 92) u122 122),(R u100 Z2258 100),Z3559⟩,⟨(R u79 Z762 79),(R u91 (R u79 Z1596 79) 91),(R Z2591 u122 122),Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4077,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1879 37),(R u57 Z2928 57)⟩,⟨(R Z296 u69 69),(R u85 Z1167 85),(R u57 Z2080 57),Z3318⟩,⟨Z521,(R u21 Z1458 21),(R u101 Z2320 101),Z3637⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1653 u92 92),Z2642,Z3937⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,(R u21 Z1049 21),(R u37 Z1907 37),(R u121 Z3039 121)⟩,⟨Z403,Z1199,Z2147,Z3415⟩,⟨(R u79 Z556 79),Z1515,Z2372,Z3697⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,(R u37 (R u21 Z2710 21) 37),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u37 Z1959 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),Z2197,Z3498⟩,⟨(R Z616 u92 92),Z1541,Z2511,Z3868⟩,⟨Z924,(R Z1787 u36 36),Z2778,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4047,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R u100 Z1859 100),(R u56 Z2869 56)⟩,⟨⟨(R u100 Z182 100),Z4159,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1130 21),(R u56 Z2025 56),(R Z3209 u122 122)⟩,⟨(R u78 Z497 78),(R u91 Z1384 91),Z2265,Z3602⟩,⟨(R u79 Z773 79),Z1614,Z2606,Z3922⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R u101 Z1889 101),(R u121 Z2937 121)⟩,⟨(R u79 Z334 79),(R u85 Z1171 85),(R u121 Z2100 121),Z3323⟩,⟨(R u91 Z541 91),(R u85 Z1475 85),Z2332,Z3644⟩,⟨(R u78 Z814 78),(R Z1657 u92 92),Z2675,Z3983⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4115 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1057 21),(R u37 Z1913 37),Z3083⟩,⟨(R u1 Z408 1),Z1203,Z2161,Z3424⟩,⟨Z566,(R Z1524 u14 14),(R Z2376 u112 112),Z3747⟩,⟨Z897,(R u100 Z1749 100),(R u101 (R u85 Z2736 85) 101),Z4003⟩⟩,⟨⟨⟨Z149,(R Z4135 u112 112),Z149,Z149⟩,(R u21 Z1081 21),(R u37 Z1974 37),Z3158⟩,⟨Z463,(R u121 Z1271 121),Z2209,Z3505⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1545 78),Z2547,Z3900⟩,⟨Z928,(R u100 Z1798 100),Z2799,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4068,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z982 91),(R u100 Z1866 100),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨(R u100 Z186 100),(R u21 Z1142 21),(R u100 Z2044 100),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z501,(R (R u91 Z1390 91) u92 92),(R u37 Z2281 37),Z3608⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u101 Z1894 101),(R u121 Z2941 121)⟩,⟨Z353,Z1188,Z2117,Z3328⟩,⟨(R u79 Z545 79),(R u85 Z1493 85),Z2343,Z3661⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),Z2682,Z3989⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4119,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u1 Z421 1),Z1219,(R Z2168 u122 122),Z3430⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1530,Z2450,Z3773⟩,⟨Z901,(R u100 Z1753 100),Z2753,Z4007⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4141,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z475,Z1305,Z2219,Z3521⟩,⟨(R u78 Z718 78),(R u63 Z1562 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩,⟨Z933,Z1809,(R u63 (R u56 Z2811 56) 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R u100 Z1870 100),(R u57 Z2924 57)⟩,⟨(R u78 Z284 78),(R u85 Z1157 85),(R u57 Z2067 57),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨Z505,Z1447,(R u101 Z2307 101),Z3612⟩,⟨Z797,Z1642,Z2630,Z3932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z382,Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3380⟩,⟨(R u91 (R u79 Z550 79) 91),Z1504,(R Z2354 u14 14),Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u100 Z2689 100),Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z441 65),(R Z1230 u120 120),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3488⟩,⟨(R Z612 u92 92),Z1537,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3817⟩,⟨Z920,Z1765,(R u56 Z2767 56),Z4014⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4146,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z484 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3545⟩,⟨(R u78 Z722 78),(R u91 Z1584 91),Z2583,Z3910⟩,⟨Z946,(R u100 Z1846 100),(R u63 (R u56 Z2815 56) 63),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4043,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R u100 Z1855 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z179,Z4156,Z179,Z179⟩,(R u85 Z1112 85),(R u56 Z2019 56),(R Z3205 u122 122)⟩,⟨(R u78 Z492 78),(R Z1339 u122 122),Z2259,Z3560⟩,⟨(R u79 Z765 79),Z1606,(R Z2592 u122 122),Z3916⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4081,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u37 Z1882 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z324 u5 5) u15 15),(R u85 Z1168 85),Z2086,Z3319⟩,⟨(R (R Z533 u15 15) u27 27),(R u21 Z1461 21),Z2325,Z3639⟩,⟨(R u79 Z808 79),(R Z1654 u92 92),Z2644,Z3938⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1050 21),(R u37 Z1908 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z404,(R u56 Z1200 56),Z2150,Z3417⟩,⟨(R u91 (R u79 Z557 79) 91),Z1518,(R u78 Z2373 78),Z3742⟩,⟨Z883,Z1732,(R u37 (R u21 Z2716 21) 37),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z139,Z4131,Z139,Z139⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨Z455,(R Z1256 u27 27),Z2198,Z3500⟩,⟨(R Z617 u92 92),(R u78 Z1542 78),(R u121 Z2516 121),Z3895⟩,⟨Z925,(R Z1788 u36 36),Z2796,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),(R u100 Z1861 100),(R u56 Z2875 56)⟩,⟨⟨(R u100 Z183 100),Z4165,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1131 21),Z2026,(R Z3210 u122 122)⟩,⟨(R u78 Z498 78),(R u91 Z1387 91),(R u100 Z2269 100),Z3603⟩,⟨(R u79 Z774 79),(R (R Z1627 u28 28) u160 160),Z2610,Z3923⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4085 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R u101 Z1890 101),(R u121 Z2938 121)⟩,⟨(R u79 Z335 79),Z1180,(R u121 Z2102 121),Z3325⟩,⟨Z542,(R u85 Z1482 85),Z2335,Z3645⟩,⟨(R u78 Z815 78),(R Z1658 u92 92),(R u100 Z2676 100),Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),Z3095⟩,⟨(R u1 Z411 1),Z1213,(R Z2164 u122 122),Z3425⟩,⟨Z567,(R Z1525 u14 14),(R u79 Z2421 79),Z3749⟩,⟨Z898,(R u100 Z1750 100),(R u101 (R u85 Z2742 85) 101),Z4004⟩⟩,⟨⟨⟨Z152,(R Z4136 u112 112),Z152,Z152⟩,(R u21 Z1083 21),(R (R Z1983 u47 47) u167 167),Z3166⟩,⟨Z469,(R u121 (R u91 Z1274 91) 121),Z2211,Z3506⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1546 78),Z2548,Z3901⟩,⟨Z929,(R u100 Z1799 100),(R Z2802 u120 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,(R u100 Z1867 100),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u100 Z187 100),(R u21 Z1143 21),(R u100 Z2050 100),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z502 78),(R (R u91 Z1391 91) u92 92),(R u37 Z2284 37),Z3609⟩,⟨Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3929⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4089,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1037 u92 92),(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨Z372,(R u56 Z1189 56),Z2124,Z3351⟩,⟨(R u91 Z546 91),Z1496,Z2346,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R u100 Z2683 100),Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R (R Z3102 u92 92) u122 122)⟩,⟨(R u65 Z434 65),Z1220,(R Z2169 u122 122),Z3446⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1532 78),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3774⟩,⟨Z903,(R u100 Z1754 100),(R u56 Z2764 56),Z4008⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4142,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z479,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2220,Z3522⟩,⟨(R u78 Z719 78),(R (R Z1574 u15 15) u27 27),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3907⟩,⟨Z934,Z1811,(R u56 Z2812 56),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4073,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨(R u78 Z287 78),(R u85 Z1158 85),(R u57 Z2070 57),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨Z509,(R u21 Z1449 21),(R u101 Z2311 101),Z3613⟩,⟨(R (R Z801 u14 14) u15 15),Z1646,Z2636,Z3933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4093,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z3027 121)⟩,⟨Z400,(R u56 Z1195 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3382⟩,⟨(R u79 Z551 79),Z1507,Z2361,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R u100 Z2693 100),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨(R u65 Z443 65),(R Z1231 u120 120),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3491⟩,⟨Z613,(R u78 Z1538 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨Z921,Z1782,(R u56 Z2768 56),Z4017⟩⟩,⟨⟨⟨Z175,Z4148,Z175,Z175⟩,(R u85 Z1108 85),(R u101 Z1999 101),Z3186⟩,⟨(R u78 Z486 78),Z1331,Z2252,Z3546⟩,⟨(R u78 Z723 78),(R u91 (R u79 Z1585 79) 91),Z2586,Z3911⟩,⟨(R Z957 u27 27),(R u100 Z1847 100),(R u63 Z2823 63),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
