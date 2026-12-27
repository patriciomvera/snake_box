import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (lf 97318121824421) (lf 1925339) (lf 8855504637150434525356)) (node (node (lf 95118293082253) (lf 1597608) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 102157552558725185994768402) (lf 2056371)) (node (node (lf 47832446984199) (lf 126458065109076) (lf 47832446984199) (lf 47832446984199)) (lf 1531963) (lf 53332555767837) (lf 141304359002337)) (node (lf 87971266216078) (lf 811075) (lf 135805726957799) (lf 3326251))) (node (node (node (lf 1335443) (lf 100066027552796) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 1062963875027648652) (lf 132507192058031)) (node (node (lf 114908697059465) (lf 117659824472116) (lf 114908697059465) (lf 114908697059465)) (lf 132503030833297) (lf 1098997070630109380) (lf 16712130775)) (node (node (lf 1237141) (lf 125359358771296) (lf 1237141) (lf 1237141)) (lf 1548349) (lf 53332690051153) (lf 3260675)) (node (lf 15100813457) (lf 125908377247941) (lf 66528037642343) (lf 3162443))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 16040714383) (lf 508967238012370992)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 29140480991253) (lf 135804250415303) (lf 17114833147)) (node (node (lf 14698127515) (lf 15772467302) (lf 14698127515) (lf 14698127515)) (lf 851282596235411612) (lf 6913040483) (lf 3326229)) (node (lf 55528894341157) (lf 56630687883271) (lf 1117024664621465828) (lf 3277151))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 123709085573265) (lf 1007699)) (node (node (lf 10182836931262867980292) (lf 15436636262) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34088551858198) (lf 16711950553) (lf 69827243532351)) (node (node (lf 3394345040695296950284) (lf 16913465464) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 17114325175) (lf 9003074085041039229092) (lf 3178789)) (node (lf 30239724199943) (lf 57179973910536) (lf 62129722662957) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 123154966773776) (lf 286727) (lf 286727)) (lf 15637749927) (lf 6241787981) (lf 62129856897103)) (node (node (lf 112711552966797) (lf 15302197348) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 14698602707) (lf 9224480056518695862450)) (node (node (lf 12282159251) (lf 136353669906516) (lf 12282159251) (lf 12282159251)) (lf 4228341787) (lf 12839352759550854397980) (lf 141304224751841)) (node (lf 104463940632718) (lf 1859779) (lf 127008828350631) (lf 3326257))) (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (lf 1925293) (lf 7449747535) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 12080472116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 1098995421161226388) (lf 16577781975)) (node (node (lf 14563942549) (lf 131956428636256) (lf 14563942549) (lf 14563942549)) (lf 4094074925) (lf 53332622934096) (lf 3350935)) (node (lf 15100813457) (lf 1026937276964839618) (lf 7584161893) (lf 3293515))) (node (node (node (lf 1543577607) (lf 548899) (lf 1543577607) (lf 1543577607)) (lf 11879686309) (lf 7583965263) (lf 141303419363537)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (lf 29140413874196) (lf 1108004270019068054) (lf 17114816699)) (node (node (lf 14698111123) (lf 139653412798566) (lf 14698111123) (lf 14698111123)) (lf 8523341883) (lf 59930162520101) (lf 3277079)) (node (lf 99517413531813) (lf 127007486173319) (lf 1117024664621449384) (lf 3228003))) (node (node (node (lf 1188959098322862084) (lf 1925283) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3154436111) (lf 132505178579089) (lf 679987)) (node (node (lf 99516339626131) (lf 1925315) (lf 99516339626131) (lf 99516339626131)) (lf 12819292327) (lf 6241869907) (lf 69827176415294)) (node (lf 103914386186389) (lf 4228358177) (lf 9003074085041038983332) (lf 3326245)) (node (lf 10847144907794593103878) (lf 647235) (lf 13429734148749316948012) (lf 3162491)))) (node (node (node (node (lf 9518817198302440767492) (lf 131951059927056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15637815465) (lf 7315628109) (lf 69826438291535)) (node (node (lf 11745239183) (lf 16107503728) (lf 11745239183) (lf 11745239183)) (lf 7583703085) (lf 1744981) (lf 16980549861)) (node (node (lf 1761431) (lf 125358687682646) (lf 1761431) (lf 1761431)) (lf 12685107379) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 6509830173) (lf 5167947781) (lf 8781695141208057757862) (lf 3326271))) (node (node (node (lf 2483200005) (lf 10469859356) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 16912908340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 52232641470487) (lf 16712130777)) (node (node (lf 1777825) (lf 126459138850916) (lf 1777825) (lf 1777825)) (lf 11658617006051033448476) (lf 141302345441489) (lf 3260681)) (node (lf 417827) (lf 1630279) (lf 132506789404901) (lf 3342675))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 7583965261) (lf 141303419314353)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 123709622509781) (lf 1153060609606975724)) (node (node (lf 18143888236565) (lf 16644923512) (lf 18143888236565) (lf 18143888236565)) (lf 69823216705591) (lf 486445941139456068) (lf 3244315)) (node (lf 125906229469349) (lf 1035945575395639430) (lf 876643) (lf 3178861))) (node (node (node (lf 9731907717) (lf 16644333688) (lf 9731907717) (lf 9731907717)) (lf 4058562945784431820814) (lf 1080987069898670224) (lf 2007267)) (node (node (lf 14295474325) (lf 16644595832) (lf 14295474325) (lf 14295474325)) (lf 12282405033) (lf 6376087579) (lf 1153061709118619886)) (node (lf 6936696433977169445004) (lf 4161241120) (lf 61029808365607) (lf 3260711)) (node (lf 127004935774343) (lf 1695949) (lf 132507057823917) (lf 3309947)))) (node (node (node (node (lf 1597573) (lf 10469269532) (lf 1597573) (lf 1597573)) (lf 483373) (lf 14027432077) (lf 110621361578709332567638062)) (node (node (lf 13892968591) (lf 100067638165556) (lf 13892968591) (lf 13892968591)) (lf 132503030849705) (lf 50583239802900) (lf 16443547829)) (node (node (lf 14429642899) (lf 131955757547606) (lf 14429642899) (lf 14429642899)) (lf 16845889723) (lf 12913153249393756520526) (lf 3187075)) (node (lf 10805813393) (lf 55531042086981) (lf 1908841) (lf 3211591))) (node (node (node (lf 13221568645) (lf 16912711708) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 16040730831) (lf 62129856716849)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 47834259308566) (lf 8523833435)) (node (node (lf 1270064576834273307) (lf 136354743648356) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 103915996946589) (lf 140752589553824) (lf 3178773)) (node (lf 1466531) (lf 6912925767) (lf 132506789404841) (lf 3277149))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 7583965201) (lf 9445818464107209818288)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 34638307680279) (lf 16711885015) (lf 1139548161054703804)) (node (node (lf 51129505521685) (lf 17047576702) (lf 51129505521685) (lf 51129505521685)) (lf 140200551866551) (lf 130307766132933) (lf 3211553)) (node (lf 125906229436549) (lf 57179973926980) (lf 1925347) (lf 3342701))) (node (node (node (lf 9887652997286160605188) (lf 17046986878) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16040468655) (lf 6107603027) (lf 2023635)) (node (node (lf 117108525670533) (lf 17047249022) (lf 117108525670533) (lf 117108525670533)) (lf 1482921) (lf 53332555817045) (lf 1153061708850118846)) (node (lf 846764701413179532) (lf 1597507) (lf 495453140528414758) (lf 3195179)) (node (lf 127005875298439) (lf 1695939) (lf 139104127590605) (lf 10939924496))))) (node (node (node (node (node (lf 155653) (lf 13087408144) (lf 155653) (lf 155653)) (lf 11342766245) (lf 1053962173398220994) (lf 9298240007368015970476)) (node (node (lf 112710479126669) (lf 14228455508) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 14430150867) (lf 1859795)) (node (node (lf 1252030384766599174) (lf 14227955796) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 4228358203) (lf 53332555702301) (lf 141304358969569)) (node (lf 104464343318678) (lf 1614019) (lf 131407277777095) (lf 3178801))) (node (node (node (lf 1597587) (lf 10469531676) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 1695823) (lf 140203907735759)) (node (node (lf 114908697043081) (lf 123157382692916) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 972894631594852500) (lf 17114783975)) (node (node (lf 1237129) (lf 126458870415456) (lf 1237129) (lf 1237129)) (lf 4094124085) (lf 53332690051105) (lf 3293443)) (node (lf 10805813393) (lf 117111747289221) (lf 7584161895) (lf 3195211))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 1071971074416623758) (lf 508966138500743216)) (node (node (lf 3025491222364862709779) (lf 12214689846) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 33538661720085) (lf 118211661586583) (lf 16980599003)) (node (node (lf 102814874558611) (lf 131956831289446) (lf 102814874558611) (lf 102814874558611)) (lf 1135011022429913260) (lf 106993846205060452603936802) (lf 3162391)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 1080992019110461608) (lf 3293535))) (node (node (node (lf 13356032135) (lf 876579) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 132505178595473) (lf 1007667)) (node (node (lf 10182981046450943836164) (lf 876611) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 30239925518358) (lf 1117015867454570708) (lf 69826438225983)) (node (node (lf 3394471143134332141580) (lf 139654620758136) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 17114325167) (lf 8707908163813707907236) (lf 3195173)) (node (lf 56628540203047) (lf 647245) (lf 62129722466349) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 125353990062096) (lf 548871) (lf 548871)) (lf 11879653541) (lf 7315529805) (lf 62129856897071)) (node (node (lf 918828891648401540) (lf 15436415078) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719377) (lf 14430134419) (lf 16980582645)) (node (node (lf 14429642899) (lf 16913170516) (lf 14429642899) (lf 14429642899)) (lf 8254906427) (lf 53332690034775) (lf 141304224686305)) (node (lf 1318945) (lf 1613893) (lf 131407143297191) (lf 3277117))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 6375989319) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 15772057652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 1098997070629994644) (lf 16577781943)) (node (node (lf 1220745) (lf 136354475212896) (lf 1220745) (lf 1220745)) (lf 4094074909) (lf 53332622934048) (lf 3178761)) (node (lf 1335331) (lf 954875284410613892) (lf 8121032805) (lf 3342667))) (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 5436465169) (lf 141303419347177)) (node (node (lf 12013756563) (lf 16912924726) (lf 12013756563) (lf 12013756563)) (lf 32988905898004) (lf 9076770979996205891734) (lf 16846119099)) (node (node (lf 14698373275) (lf 16107044971) (lf 14698373275) (lf 14698373275)) (lf 4228309039) (lf 55531981545509) (lf 3293463)) (node (lf 95119098552453) (lf 127008023044231) (lf 1925227) (lf 3309923))) (node (node (node (lf 9731907719) (lf 16107044899) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 132506252353681) (lf 67076786634802)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (lf 12282290327) (lf 8255152219) (lf 69826371108926)) (node (lf 103914386186381) (lf 4228259873) (lf 1892455) (lf 3162407)) (node (lf 96218610196615) (lf 745551) (lf 13429720636300764741676) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 15637749897) (lf 3984911095072614285324) (lf 69826438291503)) (node (node (lf 13892722831) (lf 16644374648) (lf 13892722831) (lf 13892722831)) (lf 7583703057) (lf 51132995625029) (lf 16980549845)) (node (node (lf 12282159239) (lf 126458199326806) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 69825498701903) (lf 1157564758855909600)) (node (lf 6509830161) (lf 6778691653) (lf 9076843046387410583718) (lf 3350935))) (node (node (node (lf 4630683653) (lf 15771861020) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 7449731087) (lf 9372026984762365821102)) (node (node (lf 1204243) (lf 139650057355316) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 52232641372183) (lf 17249018089)) (node (node (lf 972865490509791368) (lf 15301697636) (lf 972865490509791368) (lf 972865490509791368)) (lf 103916399665309) (lf 140752589619408) (lf 3293449)) (node (lf 811043) (lf 5839118407) (lf 136904835916005) (lf 3178845))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 62128917192781) (lf 9445818464107210014928)) (node (node (lf 29139004465171) (lf 14362001475) (lf 29139004465171) (lf 29139004465171)) (lf 9002857884217955877012) (lf 136903762043093) (lf 9445872513900345131196)) (node (node (lf 51131384569883) (lf 2064491) (lf 51131384569883) (lf 51131384569883)) (lf 69823216672815) (lf 486445941139456036) (lf 3277083)) (node (lf 125905424130181) (lf 5436399685) (lf 1007723) (lf 3244397))) (node (node (node (lf 92918464454789) (lf 2064419) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 1080987069898653840) (lf 2007251)) (node (node (lf 12147925125) (lf 2064451) (lf 12147925125) (lf 12147925125)) (lf 1499317) (lf 14698569883) (lf 9445881521099734106302)) (node (lf 720662262378037388) (lf 34088887386144) (lf 56631493189671) (lf 3309863)) (node (lf 100617059360903) (lf 1679555) (lf 139104396091597) (lf 3342715)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 876589) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 927837190414786694) (lf 12080144436) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 46734747664404) (lf 16443416757)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 12550824091) (lf 12913288357932669026382) (lf 3195139)) (node (lf 15100813469) (lf 46734412128261) (lf 62129454243941) (lf 3227975))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 4094042157) (lf 14027448463) (lf 62129722499121)) (node (node (lf 5570207763) (lf 117659958689846) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 51682885550102) (lf 8523833403)) (node (node (lf 1270064576834265106) (lf 16913301604) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139100905971885) (lf 1153045214162190496) (lf 3195157)) (node (lf 1859747) (lf 5839052807) (lf 136905372803301) (lf 3293533))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 46731190509573) (lf 15301640259) (lf 46731190509573) (lf 46731190509573)) (lf 30239992635415) (lf 136904298930389) (lf 1153060609204256956)) (node (node (lf 51131384602653) (lf 136355548954736) (lf 51131384602653) (lf 51131384602653)) (lf 17114325179) (lf 130307766132901) (lf 3244321)) (node (lf 6641602578041397330052) (lf 43985163288584) (lf 2056427) (lf 3211631))) (node (node (node (lf 86321394720901) (lf 12080971828) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 5704933395) (lf 2023603)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 2039989) (lf 53332555816989) (lf 1148555360443678910)) (node (lf 10403111055) (lf 565315) (lf 468430992672604198) (lf 3244331)) (node (lf 6715398561535624495238) (lf 1794255) (lf 139104127590573) (lf 11275468816))))) (node (node (node (node (node (lf 548869) (lf 116557896908816) (lf 548869) (lf 548869)) (lf 11879653543) (lf 1679437) (lf 1957999)) (node (node (lf 95118293049477) (lf 14362673238) (lf 95118293049477) (lf 95118293049477)) (lf 16040452239) (lf 14698586323) (lf 1859763)) (node (node (lf 1252047976952643590) (lf 15772319828) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 4094124083) (lf 51132995575837) (lf 141304358904033)) (node (lf 104464343318670) (lf 1630403) (lf 131407277777063) (lf 3211569))) (node (node (node (lf 873787397950718084) (lf 13087506460) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 5436465223) (lf 140203907735727)) (node (node (lf 114910844559501) (lf 125356405981236) (lf 114910844559501) (lf 114910844559501)) (lf 1080961229026328744) (lf 1098997070630109332) (lf 17114783959)) (node (node (lf 1777815) (lf 15033262176) (lf 1777815) (lf 1777815)) (lf 4094124061) (lf 53332689952801) (lf 3318163)) (node (lf 15100813469) (lf 125907840311429) (lf 8121032807) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 12214255651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 1712209) (lf 141303419363565)) (node (node (lf 10134659219) (lf 15772074038) (lf 10134659219) (lf 10134659219)) (lf 32988906012708) (lf 1108004270019068102) (lf 16980598971)) (node (node (lf 120407060603027) (lf 136354877866086) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 15504023779) (lf 3211543)) (node (lf 10773132750418740527108) (lf 127008023109831) (lf 1117020816129425576) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 1925155) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 132506252353741) (lf 811091)) (node (node (lf 10537312403) (lf 1925187) (lf 10537312403) (lf 10537312403)) (lf 34088551759894) (lf 1794139) (lf 69827176546398)) (node (node (lf 103914654638235) (lf 17047715966) (lf 103914654638235) (lf 103914654638235)) (lf 1144019321196298414) (lf 9003056068993060733092) (lf 3227941)) (node (lf 56628540137479) (lf 630851) (lf 13429734148749317144652) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 126453501706256) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 6241755205) (lf 69826572574799)) (node (node (lf 918828892453707908) (lf 1376363) (lf 918828892453707908) (lf 918828892453707908)) (lf 7583703087) (lf 14698569875) (lf 16712114405)) (node (node (lf 1237127) (lf 139652204838996) (lf 1237127) (lf 1237127)) (lf 4501284810151336230938) (lf 69825498701915) (lf 1157564759124410608)) (node (lf 2214830097) (lf 5704884293) (lf 9076870068535266394310) (lf 3326269))) (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 7449731143) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 131953475846196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 1761367) (lf 16577650871)) (node (node (lf 14563844233) (lf 16913268832) (lf 14563844233) (lf 14563844233)) (lf 4094009373) (lf 53332622835744) (lf 3211529)) (node (lf 303139) (lf 1026932878448541828) (lf 8121098345) (lf 3211601))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 11879686285) (lf 62128917192783) (lf 132507057660081)) (node (node (lf 14161240211) (lf 139650191573046) (lf 14161240211) (lf 14161240211)) (lf 103915996995749) (lf 1108004270018969750) (lf 141304224719037)) (node (node (lf 981886983818403986) (lf 16108052592) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341879) (lf 57731139018789) (lf 3326231)) (node (lf 125905692598437) (lf 963883583311200390) (lf 893035) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 16107462768) (lf 92918464454791) (lf 92918464454791)) (lf 4228243471) (lf 1080987069898670284) (lf 2023669)) (node (node (lf 10537312389) (lf 16107724912) (lf 10537312389) (lf 10537312389)) (lf 16577388711) (lf 6376087635) (lf 572024230268092478)) (node (lf 103914654638229) (lf 4094042145) (lf 61029942616103) (lf 3211559)) (node (lf 127005338443943) (lf 745539) (lf 139104396091621) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 16912613392) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 14027432133) (lf 69826438094895)) (node (node (lf 11745222791) (lf 2064552) (lf 11745222791) (lf 11745222791)) (lf 11216124826914795126800) (lf 51132995510293) (lf 16980549813)) (node (node (lf 14429642887) (lf 14362173526) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 69825364451415) (lf 1157563659344281824)) (node (lf 1297089471455658000) (lf 5704818693) (lf 9076870068535266164902) (lf 3178821))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 4058707078566841466894) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 51682885648454) (lf 9445854497302812360920)) (node (node (lf 1269787) (lf 15772450916) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 123709555343520) (lf 3326217)) (node (lf 1351843) (lf 6912860231) (lf 128108608659625) (lf 3195229))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 7584096337) (lf 9445818464107210014896)) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (lf 1499191) (lf 14564384981) (lf 1153060609606975676)) (node (node (lf 18143888187405) (lf 2064619) (lf 18143888187405) (lf 18143888187405)) (lf 11732696719070832541742) (lf 468429893160960036) (lf 3326235)) (node (lf 125906229502117) (lf 7047012421) (lf 1941739) (lf 3260781))) (node (node (node (lf 11342520453) (lf 2064547) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 1728595) (lf 2056439)) (node (node (lf 14295408773) (lf 2064579) (lf 14295408773) (lf 14295408773)) (lf 1499305) (lf 16846119067) (lf 1153061709118619838)) (node (lf 846764701413228692) (lf 4161142816) (lf 61029808136231) (lf 3326247)) (node (lf 127005875364007) (lf 1794253) (lf 139104396091565) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 11275567132) (lf 1335431) (lf 1335431)) (lf 876591) (lf 13758931085) (lf 140203907735783)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 50583239688212) (lf 17114800375)) (node (node (lf 14429642887) (lf 16913186902) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 12913288357382577635406) (lf 3227907)) (node (lf 1319057) (lf 55531042021381) (lf 66527500755045) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1376291) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 16040714439) (lf 508967238281003088)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 119311441748167) (lf 8255135803)) (node (node (lf 10537361555) (lf 139653278580836) (lf 10537361555) (lf 10537361555)) (lf 139100905971869) (lf 1153045214162190496) (lf 3227925)) (node (lf 1351717) (lf 6912794631) (lf 132506789388457) (lf 3342685))) (node (node (node (lf 13355835527) (lf 15302156388) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 9445818463007429755056)) (node (node (lf 46732801187861) (lf 15302418532) (lf 46732801187861) (lf 46732801187861)) (lf 34638307581975) (lf 15101272277) (lf 2089087)) (node (node (lf 51131384569877) (lf 16913399920) (lf 51131384569877) (lf 51131384569877)) (lf 12819292335) (lf 130307497435301) (lf 3293473)) (node (lf 8412526040113556504708) (lf 57179302821896) (lf 1941613) (lf 3244399))) (node (node (node (lf 95117487743109) (lf 12215189558) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 6107619411) (lf 2056419)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 2039977) (lf 51133398294557) (lf 141304359002361)) (node (lf 12819062927) (lf 581699) (lf 495453140528185382) (lf 3260715)) (node (lf 8486285992611741450374) (lf 1925327) (lf 130307497500845) (lf 98965710602256))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 11342766217) (lf 5436448837) (lf 69826572574823)) (node (node (lf 112710479093893) (lf 15033761888) (lf 112710479093893) (lf 112710479093893)) (lf 8781505959783715618958) (lf 14295916691) (lf 1728691)) (node (node (lf 1237139) (lf 131955623329876) (lf 1237139) (lf 1237139)) (lf 8254890043) (lf 12839366271999406604316) (lf 141304224751857)) (node (lf 104464343285902) (lf 1728707) (lf 128108608413863) (lf 3244337))) (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 6376005711) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 126455917625396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 9002984002601856041108) (lf 17114783927)) (node (node (lf 1319061) (lf 15772418144) (lf 1319061) (lf 1319061)) (lf 33539064504349) (lf 53332555735073) (lf 3326211)) (node (lf 123705863938193) (lf 125908377182341) (lf 66528037642341) (lf 3260747))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 6510223439) (lf 132507192107217)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (lf 32988906012692) (lf 972895731106496662) (lf 17114816731)) (node (node (lf 120409073885339) (lf 16913317990) (lf 120409073885339) (lf 120409073885339)) (lf 4228341815) (lf 1876069) (lf 3227927)) (node (lf 10773348923200854310916) (lf 118211393151111) (lf 1117024664621465768) (lf 3342687))) (node (node (node (lf 1122313) (lf 1335403) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 123709085556881) (lf 811059)) (node (node (lf 14295408787) (lf 1597547) (lf 14295408787) (lf 14295408787)) (lf 12282388647) (lf 6376104027) (lf 69827176546366)) (node (lf 86322065875085) (lf 4228358193) (lf 9003074083391570215076) (lf 3309861)) (node (lf 10846928735012479320070) (lf 745549) (lf 13429734148749317144620) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 15771762704) (lf 548883) (lf 548883)) (lf 15637749925) (lf 7315497029) (lf 69826572574767)) (node (node (lf 9731956871) (lf 1925288) (lf 9731956871) (lf 9731956871)) (lf 3288702993) (lf 8043744303020015894674) (lf 16712114389)) (node (node (lf 1499287) (lf 123159664394326) (lf 1499287) (lf 1499287)) (lf 12819341499) (lf 53332690001999) (lf 1157564759124410592)) (node (lf 53328528777233) (lf 6778626117) (lf 9076870068535266394278) (lf 3277119))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 5302181903) (lf 140203773255855)) (node (node (lf 7674638256168252850312) (lf 136351522422836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 52232641470535) (lf 2039929)) (node (node (lf 1777813) (lf 139653010145376) (lf 1777813) (lf 1777813)) (lf 33538661785629) (lf 53332488618016) (lf 3227913)) (node (lf 319523) (lf 1026937276495052932) (lf 13282196226605860044900) (lf 3277139))) (node (node (node (lf 2617434119) (lf 14227767331) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 6510223437) (lf 141303419314385)) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058213) (lf 1108003719927611542) (lf 141304224653501)) (node (node (lf 1286173) (lf 16643981419) (lf 1286173) (lf 1286173)) (lf 8523341871) (lf 59930162274341) (lf 3195163)) (node (lf 99517145063557) (lf 1035941177349128326) (lf 909419) (lf 3342697))) (node (node (node (lf 11342520455) (lf 16643981347) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 1080978823360118928) (lf 2056437)) (node (node (lf 12147990677) (lf 16643981379) (lf 12147990677) (lf 12147990677)) (lf 9076653868811560468630) (lf 8255168603) (lf 141304358887615)) (node (lf 103914386137229) (lf 4161241136) (lf 57731273252903) (lf 3227943)) (node (lf 127005875314855) (lf 12175328519692063703106) (lf 132507057823949) (lf 3277179)))) (node (node (node (node (lf 1335429) (lf 139647641436176) (lf 1335429) (lf 1335429)) (lf 385069) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 13892706439) (lf 17047027838) (lf 13892706439) (lf 13892706439)) (lf 97318524493969) (lf 50583239802948) (lf 16443547861)) (node (node (lf 14429905047) (lf 15772336214) (lf 14429905047) (lf 14429905047)) (lf 12819325083) (lf 69825364418639) (lf 3162371)) (node (lf 1319069) (lf 6778560517) (lf 9076870067985174806694) (lf 3227973))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 14027448519) (lf 1974385)) (node (node (lf 1812111379) (lf 13087719478) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 51682885648406) (lf 2056315)) (node (node (lf 1270064574820999186) (lf 131956697071716) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 139100906021021) (lf 140752589619360) (lf 3178765)) (node (lf 1368227) (lf 5302181895) (lf 136905372803303) (lf 3244381))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 6510223377) (lf 8892402629997261095088)) (node (node (lf 46732801122323) (lf 15033172035) (lf 46732801122323) (lf 46732801122323)) (lf 34638307680295) (lf 15101272279) (lf 1153060609606910140)) (node (node (lf 33537319477269) (lf 17046683755) (lf 33537319477269) (lf 33537319477269)) (lf 12819325111) (lf 486445941139210276) (lf 3178785)) (node (lf 125905692565637) (lf 7047094343) (lf 1958123) (lf 3309933))) (node (node (node (lf 11342585993) (lf 17046683683) (lf 11342585993) (lf 11342585993)) (lf 11879702671) (lf 5839167571) (lf 2023651)) (node (node (lf 14295670933) (lf 17046683715) (lf 14295670933) (lf 14295670933)) (lf 2039991) (lf 137453652033690) (lf 1153061709118554302)) (node (lf 846764701413228684) (lf 4026925088) (lf 495453140528414790) (lf 3162411)) (node (lf 127005338427527) (lf 1925325) (lf 132507057627309) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 483363) (lf 15906480269) (lf 132507192058063)) (node (node (lf 26940249612297) (lf 116560312827956) (lf 26940249612297) (lf 26940249612297)) (lf 132503030833321) (lf 119311307415701) (lf 16712130791)) (node (node (lf 14429905047) (lf 139652339056726) (lf 14429905047) (lf 14429905047)) (lf 9224227824150620029082) (lf 1843297) (lf 3252619)) (node (lf 1843361) (lf 97926681115943859833552900) (lf 7047274597) (lf 3342663))) (node (node (node (lf 11074183301) (lf 1376419) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 13893165199) (lf 508967238281003056)) (node (node (lf 3422740499) (lf 125356540198966) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 119311441748119) (lf 13946306040904549089338)) (node (node (lf 12550643867) (lf 15435915366) (lf 12550643867) (lf 12550643867)) (lf 139100905906333) (lf 1859683) (lf 3293461)) (node (lf 29140078338053) (lf 56630687948871) (lf 136905372803241) (lf 3211615))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 132506252353743) (lf 1007715)) (node (node (lf 46732801122309) (lf 15435874371) (lf 46732801122309) (lf 46732801122309)) (lf 34088551858214) (lf 16711885013) (lf 69827243663455)) (node (node (lf 2213753419977885646860) (lf 139654083887216) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 140200551833775) (lf 9003074085041039229124) (lf 3326241)) (node (lf 1368103) (lf 57179973926920) (lf 62129722662989) (lf 3260783))) (node (node (node (lf 112709673787525) (lf 1376323) (lf 112709673787525) (lf 112709673787525)) (lf 16040452263) (lf 5839151123) (lf 2056403)) (node (node (lf 47832446984211) (lf 125358553464916) (lf 47832446984211) (lf 47832446984211)) (lf 136351657132200) (lf 53332555767885) (lf 141304359002353)) (node (lf 855771900466610318) (lf 680003) (lf 495452590436827174) (lf 3309867)) (node (lf 8486322024707295297670) (lf 1794243) (lf 139104127393965) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12d235fc5d30d7d 0x143c25a49678772 0xc8436c4969877e 0x25b623b84b692d7) (w 0x25be128825302e1 0x110a4b8c6610dd1 0x9d413c818700c2 0x25d620e808a92e7)) (q (w 0x1b5e36d866f0dad 0x15a236dc6a50989 0x71a2b1c5630ce2 0x4438b87190ec2) (w 0x25de142809a8ad3 0x25e633d86850b1d 0x1bc24bdc6070dcd 0xeb24bec6790cfe))) (q (q (w 0x128425285ed0082 0x121434986c30da2 0x260633182e092ff 0x19a425b49838dd2) (w 0x12ac33984a2930b 0x1b4433f84a48947 0xaa417044ab8d26 0x1a4c36086d0930f)) (q (w 0x262e23b84989313 0x4444c6c6a50991 0x41c0868024931f 0x131c33c84cc9323) (w 0x9ec17481fe898f 0x1dc63f08770899b 0x22b445885ed1149 0x242c2f688fe9327)))) (q (q (q (w 0x19d43684995920e 0x26662a08576932f 0x26224cdc0f70949 0x225c44a88890bda) (w 0x1e8a4cec8831122 0x1f843ea499f8fda 0x220c26e88868fab 0x268e36086d49343)) (q (w 0x1ad24d2c4770969 0x1a3c35a49a78d16 0xbe417d88929353 0x26b60cf81329357) (w 0x1c04360833b0da9 0x26c61b18234935f 0x26324d9c6fd0d69 0x228444f88b30906))) (q (q (w 0x26de2d08640936b 0x15524dcc6650969 0x17b42af49bb8cca 0x26fe33086e4937b) (w 0x11dc24d49c1896a 0x21ec17e88ae9387 0x1b0436949c59356 0x266e34d899a938f)) (q (w 0x7240e889350469 0xd3437441c9836a 0x272e0f880649393 0x24824e6c7011345) (w 0x1fb43a749cf8b3a 0x27463a281028e9f 0x20724e9c19702fd 0x209a4eac83705fa))))) (q (q (q (q (w 0x4124ebc81f01ee 0xaa416449d98e8a 0x9b413482de93b7 0x9b60cb818084d3) (w 0x5824eec34506e9 0x177436c41618a02 0xaac372835493bf 0x3dc48449e18cc6)) (q (w 0x17b436b49e3915e 0x1c96392874a93cb 0x24223a5c1df05bd 0x227a4f3c68b0d26) (w 0x1ea24f4c6950d26 0x8841f7877f0f8a 0x10bc21989c093d7 0x8843948780885f))) (q (q (w 0x1e0633984ca8867 0x12d24e0c4830949 0x199c2aa49ed92e2 0xcf434a86d493df) (w 0x27ce0cb813293e3 0x227a3a3c7e70e8d 0x275e4eb80ef01e2 0x12924fac6070dd5)) (q (w 0xbd444c49f78d26 0xbcc43e49f990f6 0x27f64fc82f913f7 0x20744ffc2f51041) (w 0x1d36394874c9403 0x23c643888f10049 0x280e44682f51185 0x281617a82fd1191)))) (q (q (q (w 0x8d2503c5f30dad 0x1a1c2654a0986b2 0x28360d281329417 0x1ba2507c2fd112d) (w 0x1b0c27b4a118d72 0x2856334849a9427 0x14ea3bfc77f0441 0xbf4495453b833e)) (q (w 0x5040c04a17910e 0x12340a284f69433 0x286e4b884b6828b 0x44442a88d51321) (w 0x23444288990943b 0x287e24184c89323 0x120c50f81210949 0x28861a683748243))) (q (q (w 0x220a511c34d05bd 0x1b2c3444a2585fa 0x28a633482c6944f 0x1444515c4550a59) (w 0xfbc4cf87da945b 0xf62518c617145f 0x198c4e44a338716 0xb7a51ac5111446)) (q (w 0x1b043784a378552 0x28ee3f3871c9473 0x180a51ec0110ef6 0x28fe2af856504aa) (w 0xcd619a833b0469 0xfbc0088a3b0f49 0x290615482c49477 0x125a521c5110969)))))) (q (q (q (q (q (w 0x50427b4a458726 0x29262fc8560948f 0xb7a525c34d146d 0xcfc11a4a4d8cce) (w 0x29460bc8a4f866e 0x61c0c0831706c9 0x1c9e394872694a7 0x1542394c2030ac1)) (q (w 0x8d252ac4970cca 0xae43444a5784a2 0x296e24486cb14b3 0x14a252ec38b0abd) (w 0x1b0c3444a5f88aa 0x140406e849894c3 0xf361c283cc94c7 0x100a532c4550a5d))) (q (q (w 0x196c32a84370bee 0x93c3294a67870a 0x8140fd424f8cb6 0x1b2411a4a6984e6) (w 0x29b6144837694d7 0x14b2537c2a905c5 0xe4c24e4a7188b6 0x1c7c38e801094e7)) (q (w 0x1c7e346855e8e3b 0x221253ac13f0305 0x12245134a35946a 0x29e602181da94ef) (w 0x1f9253dc3931149 0xe4c45f4a7d8866 0x2a060f6823494ff 0x882541c13f02ed)))) (q (q (q (w 0x115c2974a3d947a 0x6f41c58564950b 0x2a2633182c6950f 0xf62545ca651159) (w 0x1dec1104a8d88aa 0x2a3e32f85508ef7 0x8d23d2c7a507dd 0xf62199c3390666)) (q (w 0x291a19cc3930b52 0x115419c4a918d8e 0x2a562fe85609527 0x222254bc5010939) (w 0x299254cc8911526 0x32c15e4a9b8a02 0x2a7603d81788197 0x158218fc13f063d))) (q (q (w 0xe2c24d4a9f8bf6 0x2a8e33186e89543 0x42552c4ff092d 0x14aa38bc7190e2e) (w 0x3f425d47198a02 0x29ae2ed8a6a954f 0x29a2554c6c10de5 0x14044104a69836e)) (q (w 0x185c1a48a7c9557 0x29f637286e904de 0x1592556c66905c5 0x19a425c4aaf874e) (w 0x2ace1b086fa9563 0x2c255ac13d02e9 0x2b255bc081053a 0xe9c2514ab98102))))) (q (q (q (q (w 0x221428888969577 0x2afe1ad86fa957b 0x29c057808308d9 0x1abc4e24ac18346) (w 0x2a6e0c88a9a9587 0x2a2562c5011039 0x29e42af4ac780e2 0x159253cc5f91492)) (q (w 0xaf400a81db0756 0x29e420186c30d12 0x29c20c846c9593 0x12242014acb815e) (w 0x220a53cca791592 0x8bc0908a791532 0x1c1c0fd8223045a 0x13641e286b505fa))) (q (q (w 0xe141d8869f036e 0xafc2c4858700c6 0x21f2090c2f71586 0x1dc0574589946a) (w 0x77c17e8588946b 0x283a090c12105ee 0x28e450745898dfa 0x162c34f81210b12)) (q (w 0x16260a081748243 0x48453cc2fd1129 0x2a6623b8a628243 0x486090868b14f1) (w 0x7ea564c0dd058d 0xc6c3444acd85fa 0x267c3df4acf863a 0x2b4628e899f87de)))) (q (q (q (w 0xd0a569c07b158d 0xd6437d43438626 0x6dc11686c903f6 0x2afe3648abe86b3) (w 0x2b560c380fd0971 0x21f256bc27d0135 0x2b6e17b8ad985fa 0x2ba56ec673131d)) (q (w 0xa8c51a4adf833a 0x2b8626f89a8946b 0x1be413d82f71599 0x162c03181b7141e) (w 0x10dc29a458b8d3e 0x2b8e24184a6959b 0x48450bc6af142d 0x162e2c58a0f0e06))) (q (q (w 0x154a572c18b06e1 0x105c32a4ae78cce 0x197c3764ae98cb6 0x19942bb46ed8aee) (w 0x612576c4b915d7 0x2440574aef8132 0x2bce30386e495e3 0x8d257ac08102f1)) (q (w 0x12242624af78c56 0x2bee1d084a095f3 0x27aa57ec43d0c65 0x15ea57fc6110c26) (w 0x15142c74b018cca 0x2c1632f85769607 0x11dc583ca7b0935 0x18141d885969613))))))) (q (q (q (q (q (q (w 0x2c361d885929617 0x12ea587cb010971 0xec42bd4b118772 0x2c562688a1e9627) (w 0x1b4a58bc13f02e9 0x181c4804b198bda 0xee425c4b1b920e 0x2c7e07b84a6963b)) (q (w 0xf82590c6a30b25 0x11641f04b238716 0x2c9e3548596964b 0x2ca634d8483163d) (w 0x164a393c7270021 0x2cae2a285b10d52 0x2ba596c091030d 0xd7c5044b2f811e))) (q (q (w 0x2cc6303863e9413 0x2cce1a286050df5 0x15ea59ac4590c85 0x2ce61dc8b378a82) (w 0x1632152c2490549 0x18945354b3b8a8a 0x26c459ec6f90dea 0x2cfe351861d157e)) (q (w 0x1b445a0c67d0acd 0x8d41ad86f49687 0x19d437c4b4594d6 0xe4c49d46f78dee) (w 0x25de22089768df3 0x2b5a4bac03d12e9 0x6e415e4ad780b6 0x18d62eb8634857b)))) (q (q (q (w 0xf3a318c5d70c61 0xe0c1d443cf870a 0x123e1c3848e8753 0xeb21d5c3830755) (w 0xe0c1d743ad8706 0x7ee0db81fa875f 0x7f20ffc1b703fd 0xe141e841fd836e)) (q (w 0x18ce2eb863287a3 0x180a300c5d50c01 0x6d40ed46038baa 0x7760da81dc83b7) (w 0x32a266c1b70999 0x135459440cb8636 0x2bf62eb8afc8637 0x17aa2f2c5cd0bc9))) (q (q (w 0x17342f445eb8b9a 0x179e2e685e68bd3 0x7a20f3c1af03cd 0xdfc24041e9835e) (w 0xe7e1bd839e8903 0x7121e1c37d0785 0x173c30c41c5835a 0x186e2e7861a8c33)) (q (w 0x150a30bc5cf0c2d 0x6b40e345438ba2 0x26be34a89ae838f 0x2a7a524c6911491) (w 0x68c5694a9f8d22 0x2abe34b8aae95a7 0x2ce258fc69b163d 0x1a445a14b298b3e))))) (q (q (q (q (w 0x299e1148a669673 0x25aa4bfc3ff12fd 0x145c2174b438d26 0x2bfe2e78afe885f) (w 0x278213bc27712e5 0x6b42b449738552 0x1c8e39180108ad3 0x4238dc71b0021)) (q (w 0x1ddc11040118e42 0x1dde3bc82208e43 0xfba110c77d0441 0x1e8c1f747798f42) (w 0x1e863d383ee8efb 0xfba3d1c7a907dd 0x1ebc24043ef8f56 0x12063d884808f4f))) (q (q (w 0x150a3d4c7c90a85 0x1f2c2a147ab8f9a 0x1ebe3f786be8a87 0x1afa3d8c7f30d7d) (w 0x1fa435f47c98fe2 0x1d0e3f587428d7f 0x1c823b5c7eb0ed5 0x1fac3bc47218fd6)) (q (w 0x1afe3f586be8ef3 0x1d8a39dc7ed0e75 0x1fb43da47638fda 0x1c6e3f6871a8f6b) (w 0x1df23bbc7ed0eed 0x1f9c397477d8fda 0x1cf63f3873c8e5f 0x1dba3b2c7e70ec9)))) (q (q (q (w 0x1f9c3cb476f8fce 0x1e6e3f3879a8f2f 0x1f7a3d4c7e70f51 0x1f8439847cb8fc2) (w 0x463f080108e63 0x1e82110c7e10441 0x1f1439947a18fc2 0x1cfe3e2873e8e67)) (q (w 0x1e723aec7c50eb9 0x1f143dd479d8f8a 0x1f0e3e287c28f77 0x1e8a391c7c50e45) (w 0x1e4c3c847a38f8a 0x1da63c987688f23 0x1dd23aac7930ea9 0x1e4c39a47758f26))) (q (q (w 0x1d063c987408e6b 0x1d7a3c6c7930f19 0x1e4c3c4475f8f26 0x1e4e47480248f13) (w 0x921fcc3f90049 0xe0c0124387870e 0x1f1647380248707 0x921bcc3790049)) (q (w 0xe240124385870a 0xfce1f980248713 0x921ffc3ff0049 0x237401247cd9102) (w 0x1f8646880248fbf 0x923f3c8f50049 0x23b401247e991f2 0x1fb646a80248fd7)))))) (q (q (q (q (q (w 0x923f7c8b70049 0x236401247f191c2 0x220644e80248fe7 0x92401c8030049) (w 0x8c2014025904a 0x209642684028047 0x100a00cc0190805 0x21a4412401f803e)) (q (w 0x1e4e43487928807 0x1f12065c1b90195 0x212c1bc47c590ce 0xe260dd838886f3) (w 0x150a3d5c1b30f55 0x6cc3d445438366 0x1f3641f87cc8f53 0x1f823efc85d0fbd))) (q (q (w 0x21d43f347e190a2 0x1fa643c87e88fcf 0x1fb23f5c86d0fd5 0x211c3f747ed90aa) (w 0x1fc643087f08fdf 0x22023f9c8590fe5 0x1fe440148259086 0x9640d80248ff3)) (q (w 0xb22401c3f512fd 0x27bc162484d8cce 0x227619588389103 0x22de15682ab1479) (w 0x6400f802311e1 0x1aac2c948d192a2 0xd0246cc1ef11ab 0x1b4432e86c5053e)))) (q (q (q (w 0x16f434885ed0dae 0x17bc232865291bb 0x238612c86d48ca7 0x106c33f88e78c02) (w 0x12ac34984a50946 0x23b615482c691d3 0x126a47ac32b06ed 0x3d43e648f981ba)) (q (w 0xee4453497f81ce 0x16e430e865493c3 0x11fc1dd871c968f 0x229a5a4c4b70976) (w 0x24f25a5c8ad0c0e 0xa4c1ba4b4d8726 0x2d462d5893c969f 0x23fa5a9c5ab117d))) (q (q (w 0x169c4ae4b558b56 0x169c4834b579276 0x169c4a14b5991fe 0x239c3684b5b8b3a) (w 0x2d7622f853291cf 0x1b04250841b11cd 0x22925afc6931312 0x16ac49d4b618b56)) (q (w 0x2d961c5855096c7 0x42608981090f99 0x163a59ac5ad1669 0xe2c2544b6783de) (w 0x165c30286e696d3 0x29a5b5c67d0d6e 0x28ea5b6c2750502 0xf8251dc47b08f2))))) (q (q (q (q (w 0x28541634b6f88aa 0x2dce36086f496e3 0x28425bac6330b2d 0x114c1f74a118a1a) (w 0x177c31e4b77889a 0x2dee33f84ca96f3 0xc7a4efc9df0c85 0x1adc36a4b7d856a)) (q (w 0x17342e7863e96ff 0x1b0c2448a469703 0x122c08c80ce9707 0x3a409e82b7170b) (w 0x1e8c3eb85ea81d3 0x2e1e15882e0856f 0x125a5c4c0d10935 0x14342954b8b89f2))) (q (q (w 0x2dca5c7c4f9171b 0x152c3354b918d4a 0x2e5633482e09727 0x1e2a5cbc6c50da9) (w 0x61a3c5c3310442 0x13ec5c64b99811e 0x2e6e20e808c971b 0x15045cec6070aed)) (q (w 0x2e8633182de973f 0x256400c801f0fd1 0x2e962ee863c9747 0x23c5d3c081014d) (w 0x2eae229852e9753 0x2eb62e685cf0c79 0x10745d7c03d0759 0x2ece157866a9763)))) (q (q (q (w 0x2ed613182650dcd 0x2ede1bf837b092d 0x2ee613182650dd5 0x2eee3bc87d10bd1) (w 0x2ef62e6823f0816 0x2ed25ddc5cd1775 0x2e8613182611742 0x17a25dfc7210f05)) (q (w 0x1bfc51c4bc1847e 0x2f161b08b729787 0x19aa5e3c6ff1721 0xe6452a4bc98a82) (w 0x2f36028857a9797 0x126424e83991475 0x10c42bb4bcf976e 0x13c5e64bd18856))) (q (q (w 0xd8435286f4979b 0xcc2aa4bd38d82 0x196e30e865a97ab 0x1e925ebc5410aa1) (w 0x10442ab4bd9888e 0x1a0436a4bdb881a 0x10cc3ec4bdd85a6 0x1b925e0c5cd1782)) (q (w 0x1ba25efc5d30b9e 0x15425f0c3490d76 0x1a545ee4be38822 0x1a6e34d890a97bb) (w 0xdc25f2c5411799 0x17743684be78642 0x14b421486e497d3 0x10c1c14beb8a26)))))))) (q (q (q (q (q (q (q (w 0x1d3e3a7813697db 0x1f7a5f7c1f505dd 0x2fc600c8023003e 0x1bd437d861d0e29) (w 0x2fd630e86fa97e7 0xbba34dc6950d35 0x3440ba4bf783f2 0x2fb60da8bec97f3)) (q (w 0x29525fdc11f05dd 0x131a5fec4070816 0x17442a84bff8762 0x1aec3734c018b9a) (w 0x301609d81629807 0x271a603c6231471 0x1a5419d8c098bea 0x24c23180ac9817))) (q (q (w 0x303e37f89a2981b 0x1f9430b4c118d2a 0xf0c3cd87a49827 0x2d965b284a8982b) (w 0x8c00c801f0fd9 0x19f437d4c17922e 0x306e5f089ea9833 0x1b6260ec479092d)) (q (w 0x1b0c4684c1f8d8a 0x308e36286d29843 0x2e4451c82831689 0x17d43694c0b9816) (w 0xf72612c235066a 0x2fb2253c4a70716 0x641d64c27803e 0x1bc433e858e9853)))) (q (q (q (w 0x30b61b18b3c9857 0x1e8a589cb13099d 0x1e92617c5130a1a 0x1472618c5130a1a) (w 0x11e45c54c3389ce 0x25640118ba29717 0x120c26984a49747 0x30de37e89c6986b)) (q (w 0x14b261cc43708d9 0x1a0c2c94c3b88ae 0x7c3f54c3d899e 0x260a61fc94d0046) (w 0x9fc0fd4983869a 0x18c213fc5930b1a 0x31065c88a390506 0x5e2621c48b070d))) (q (q (w 0x17cc4c44c458106 0xa6c04880ac988f 0x18941b186f29893 0x313604780a69897) (w 0x111c1ec842b0a59 0x31465db88ce989f 0x2afc14f82990469 0x1dbc0f44c538cae)) (q (w 0x315e20d83ac98ab 0x31661be837b07b1 0x14b262dc42b07b1 0xed41ec4c5d97a2) (w 0x314e30e8c5298bf 0xb7a5dfcbbf0529 0xb8a630c34b03c6 0x10942bb4c6383ca))))) (q (q (q (q (w 0x317662e8c658852 0xf62629c5b918a5 0x1f6c30c4c678762 0x2bc01b80ac98d3) (w 0x31b612281c498d7 0x16342c5c58b0b1d 0xf3a637c69d0dba 0x40a638c583087a)) (q (w 0x7a2639c0110e92 0xdc0464c758202 0x1c62046c0ad015e 0xa0404d40ad8322) (w 0x2aa238cc1830302 0x1c2c3684c778d4e 0x22441498b3498f3 0x31f6247868898f7))) (q (q (w 0x1f3263fc5ed0da1 0xe4c1ee4c81827a 0x321602c83ce9907 0x135c643c1110991) (w 0x322e2ee85509913 0x2242646c1170991 0x190a647c8890b4e 0x122c2644c9188b6)) (q (w 0xed42bb4c938d42 0x16944454c958c12 0x32662d08890992f 0x2c044b34c9b9116) (w 0x2b16562852e9603 0x224264ec605157d 0x3b43e64c9f8b5a 0x4842c74ca181ca)))) (q (q (q (w 0x15142b041218b1a 0x16cc2a2871e9947 0x329e22a8642994b 0x1a7c2d985450241) (w 0x32ae30686e49953 0x10d2656c2451775 0x10be30683b3085e 0x155221ac69d16e5)) (q (w 0x121c3e64caf8726 0x32ce1c9849a9963 0x32d62a0859b0aa5 0x126265bc50b0a55) (w 0xb7a65cc4e709da 0x1a2265dc1af0362 0x32fe3468cbd8a8a 0x23da660c2fd10fd))) (q (q (w 0x1042524cc3869a 0x331e3478cc58942 0xf6a664c1411045 0x31c1bc4ccb888a) (w 0x333e0c88a64999b 0xdfc668c2a90cd5 0x14440564cd38702 0x335e31286f699ab)) (q (w 0x1bdc66cc285030d 0x333607a8ccc99b7 0x332266eca4311ed 0xdfc24d4cdf94c6) (w 0x3746644ce186f6 0x1a54467889b19c2 0x13744cd4ce18d26 0xdf42d68a8c99c7)))))) (q (q (q (q (q (w 0x337c44d4ce586f6 0xdfc3498695119e 0x8843d74cdf91e6 0xd341a3823919cf) (w 0xdc416283770696 0x238c424832b0322 0xdc2674c2a907da 0xc8437f8cc39986)) (q (w 0x1542675c6d90da2 0x17b446d8ced8b56 0x33be1c0837b0bba 0x33aa678c1911991) (w 0x23ac6788cf399de 0x23cc27a8cdf19ca 0x23dc59f88de99bf 0xdc42a8834d0b3a))) (q (q (w 0xe041bd88e51096 0x9642ee85ed11b6 0x1c2c36a86d10642 0x169c2a84b3f89ea) (w 0x330a678c38106f6 0x1b6436883210e02 0x234c28d84b49987 0x23dc2198b910f8e)) (q (w 0xd2c1a683470522 0x1b3c1b88377068a 0xdfc1f4837d0642 0x33d61f688e31092) (w 0x2bc01d85310265 0x5240488379014e 0x12e407e80770352 0x316201dc37f06fa)))) (q (q (q (w 0x14d267bc4450b5a 0x33dc67cc4d70342 0x200411a803b11a6 0xa24149887f0296) (w 0x1b5447b834d06ea 0x236c2fd8cf5139a 0x212c66185dd19e2 0x2cfc47584f511ca)) (q (w 0xee4798cdf11ae 0x233c5db81590935 0x208c67b853509ba 0x62c1bd837f0282) (w 0x33c667b8534967f 0x14e2664c18d1991 0x23ac67ac70b08d6 0x62c6648801167e))) (q (q (w 0x337c46b88f30076 0x23bc45a88f319c2 0x16ac62c403b9982 0x332617c887e967f) (w 0x15fc46f86a317e9 0xfa41be88eb0c32 0x29422bfc8f70702 0x2394425807b0122)) (q (w 0x2fd667288ea94a3 0x338637b8cdf8dfe 0x338456a8a5112ed 0xdf40cb813d06f2) (w 0x23dc666834506fe 0x33cc4754ad5869a 0x3386360869319ca 0x233c479834d11ee))))) (q (q (q (q (w 0x23cc56a88230322 0x2a741bc4ad5919e 0x208c400813d067a 0xdda679c1910326) (w 0x3842bf82910652 0x1ebc39c87cb0442 0xb6416e866b0d7e 0x269425c85010a46)) (q (w 0x270c47986c118a2 0xd1c47b8ad50922 0xdf41a2834b069a 0x14471884906fe) (w 0xfb41c0837b001e 0xd8c04c81868aff 0x21404382350032 0x4f4190837902f2))) (q (q (w 0x208c1b8813f032e 0x140429188f701fa 0x314452189a50972 0xdf446789c301a2) (w 0xdec1bf88e51096 0x332444d457f8afe 0x1a8c30e86f095ab 0xdfc1be8a4299f7)) (q (w 0x23dc670857e99fb 0xa5c5274ce199fa 0x1ec053817905fe 0x4f41bc807114a2) (w 0x64c67988231002 0x212c670818b0322 0x15fc66686af11ca 0x15fe47988b50076)))) (q (q (q (w 0xc8c335826119cd 0x332444d82a9146e 0x238c424837f0dba 0xdc411d83ed0702) (w 0x1d1c3bd4ce186ea 0x21244c38323020a 0x339e007800b11c6 0xdd411d8ba115aa)) (q (w 0xc1c5d94cf386e2 0x263a5d9c38106fe 0x23da67fc48309aa 0x29a670ccf319c2) (w 0x29445278cf38536 0x23cc67288eb02f2 0xde4076807b00e2 0x64c4118801027a))) (q (q (w 0x2394425818b0322 0x23cc5e38bf494a3 0x33841a2834d11ee 0x15fc46988d714a2) (w 0x32222bfc8b511ae 0x120c66684a50cda 0x33bc3684a5189ae 0x3406222853499c3)) (q (w 0x4cc29a80671995 0xdec1be819f0222 0xdec1bf8b8909ae 0x12e2528ca51119e) (w 0x233a5c4c37f06fa 0x19c1ed4ccb9386 0xdf44e180d10266 0xe40994d0386f6))))))) (q (q (q (q (q (q (w 0x340c4678ccd0946 0x23ca666c535088a 0x340e2d688eb0e16 0x23ac398845900d1) (w 0x23cc283870b0f72 0xfb41f2800b000a 0xbe444d88f90a3e 0x1cc61bd837f10fe)) (q (w 0xdf468183dd18b2 0x117c00c4d0586f6 0xf642d688eb08ca 0x31446828539088a) (w 0x233c1bd88e506fa 0x2e2407e8ccd09ba 0x15fc52888d3033e 0x1f0c3e4403b8076))) (q (q (w 0xd1c16c851b0cd6 0x5740ac8371069a 0xdfc1f489c318a2 0x233c1f6838106f6) (w 0xdfc1be82d9896a 0x16ac1ee4ccd8a3e 0x4cc34b806711b6 0x208c66684dd094a)) (q (w 0xde406380cd027a 0xdf45c480fd0076 0x67c52888d306f6 0x314a01dc8b50afe) (w 0x188c37b40c78d46 0x8c00c83788aff 0xcac1634a5188be 0xaa4666c0dd18a7)))) (q (q (q (w 0x341e03383dc9a0b 0x2942684c6a90995 0x15742544a5188ca 0x34361d384a89a17) (w 0x19aa687c6930db1 0x34461c0837f0d6e 0x1e2a689c765038d 0xdc45d08bb30476)) (q (w 0x17e436c4d1586ea 0x5e401b81329a2f 0x3304477403781da 0x312a01dc03b1a33) (w 0x34443684d1b8d82 0x1a8426984c89a3b 0x10d637e84349a3f 0xdc2690c69f0d69))) (q (q (w 0x188432b4d23869a 0x29464728a509a4b 0xc7618e83170de9 0x349e34f85b70d69) (w 0x1322694c5b31a41 0x1802695c4c500c2 0xf1c2634d2d8836 0x2e7447b4d2f823a)) (q (w 0x4742674b9d91d6 0x34ce2f685609a63 0x14da69ac05f0995 0x17f40ed4d37834a) (w 0x34ee16785609a73 0x23ac151808f15bd 0x111422b84551002 0x3441634adf80de))))) (q (q (q (q (w 0x93418b89b09a7b 0x23c0548187015e 0x115c0338801033a 0xdf462c83dd088a) (w 0x9361bd88e51096 0x1a8c30e81f11605 0x16ac43f88df11b6 0x3f412685990b4a)) (q (w 0x337467288eb1712 0xec126c37f06fa 0x23ca400ccc111de 0x13d40a649b199be) (w 0x339c3c544f58d8a 0x2e845d9823b0a02 0x21241ba8371176e 0x12923c5c34d11c6))) (q (q (w 0x226a5d9c69301e2 0xd341b8832b1336 0x208c46784d50906 0x233c24184d51766) (w 0x2eca3c5c8d30f16 0x185a4cdc48309aa 0x31643e5826b0ada 0x414331874905be)) (q (w 0x149c4c186e90dd6 0x266c4678bb70a46 0x18dc3c581911046 0xfa41a6870f0e26) (w 0x234c28f800f0016 0x23bc40089b111ee 0x208a1f4c8b51982 0x23cc3c5899b0322)))) (q (q (q (w 0x33fc47b456d895a 0x1bc17f456d8ada 0x21fc56f8c588e1f 0x1b4434888db0b56) (w 0xcf444d82a91a22 0x33944758cef0dae 0x23cc5db85011046 0x23bc01d856d119e)) (q (w 0xfa61f488b51982 0x234a2b6c06f10fd 0x23bc01d83e9049a 0x13cc671424d9982) (w 0xc4c12c814d0682 0x1a4c27a86d50da2 0x13740cf8cf087d3 0x6c1f4870b11d6))) (q (q (w 0x235c66088ef0076 0x1a4463f43e9849a 0xdf416c8b8889eb 0x22d41f4882306fe) (w 0x111459f42d9849a 0x69434888db0a72 0x23bc12688d705b2 0x338447543e99982)) (q (w 0x316415485ad1a22 0x14e43a0844501c2 0x270c62885070f7a 0xf941bd800f000a) (w 0xfa424888d707da 0x235c16c81a5029e 0x22d466088ef049a 0x9de13b80ae87d3)))))) (q (q (q (q (q (w 0x22c04b8cf700d6 0x107c12d801f046a 0x239442586cf02f2 0x1c2c47581a50026) (w 0xdba3c5c13f0282 0x1b640ca83210526 0x1f2e46b814f1986 0x7a41618ba106dd)) (q (w 0x236c2d38b9f0aaa 0x34443c587cb0d22 0x1d7c07082a9146e 0x1ecc3de876b0e82) (w 0x3441a68c510a0e 0x1c2c4e188f711d6 0x141be83e90e02 0xe041bd800f0016))) (q (q (w 0x22d401d83ed07ca 0xb640a7824d11ae 0x1666088ef0922 0x3c4086856d0265) (w 0x69400288cf09ba 0x93446b82d90076 0x238c4248d14800b 0x19fc695400b869a)) (q (w 0x1c2c29b400f8cea 0xb643808b9c85b3 0xe041be819f0a6e 0x131c1e588df0b4a) (w 0x23b21f2c11509ae 0xfb606883e98656 0xec00283e511a5 0x93446b8cc111de)))) (q (q (q (w 0xee5c488d2800b 0xf7422287310a71 0x67c1be8c5118b2 0x9361bd84dd119e) (w 0x3472002c00511e5 0x23cc15486910bda 0x16ac46d85ad11d6 0x93645a824d1a06)) (q (w 0x21fc12682f91135 0xf9600f8a50849b 0xf922b6c5ed1845 0x15921f2c45f11ca) (w 0x19c09947318a8a 0x44407e803a8ed7 0x1e2e3488b188077 0x14da3e5c4650a69))) (q (q (w 0x14d42228c591a06 0x126c06e8823034a 0x233c44d837b06fe 0xdba400c24d1992) (w 0x93467849b1869a 0x1adc27b4a518336 0xf94242800519a6 0x226c0cd87cb0a6a)) (q (w 0x23ac45a824d1992 0x13da1f2c80114a2 0x10e437b48018d8e 0x10ec050871894a3) (w 0xec0c0813300aa 0xb1c068819f0a6a 0xaa412680050656 0x332444d83e51046))))) (q (q (q (q (w 0x19fc368403b916a 0x105420b84a100ab 0x66c29a40a18d26 0xee01d8d18849b) (w 0xaa41f2c34d05c1 0xa4c22c86408e33 0x2c662448d2a95bf 0x2cfe1bf837d0969)) (q (w 0x2e7623480830161 0x308e360833d0f15 0x316632e84390ca9 0x1a9463fc6ff1a35) (w 0x238c4248bbe9987 0x2efe37f8c0a91c7 0xdc2605c6270ca9 0x4440994cc98322))) (q (q (w 0x337e1e784c499bb 0x5d406880f11995 0x65c0c18363149e 0x141bd88e51096) (w 0x3f452188f711e6 0xec46b837d1712 0x33a44114b8986fe 0x235c45a8cd31712)) (q (w 0x33b25c4cad50076 0x3304477838106f6 0x330c5274ccb8bba 0x233c1908ac91046) (w 0x212c37f89890dae 0x2e2446988f311ca 0x2fe2661c8b50552 0x33a4411849b032e)))) (q (q (q (w 0x141bd837f19a6 0x2fe645a803b11ae 0x23cc3498d110db1 0x233a670c8b50552) (w 0x2fe66658ce117f2 0x64c471c23911c5 0x97c1b8836f058a 0x334c41186bb149e)) (q (w 0x235c472884b1592 0x18dc15488f30076 0x332c66188f7069a 0x2b265fc8321116a) (w 0x13542418d3d0949 0xc8456488cf0d26 0x2e2446988f317f2 0x235c5fa88b50552))) (q (q (w 0x2b2666088ef0076 0x2b52005c00b11ed 0x14046284ac99592 0x2b5601d88d70922) (w 0x270607b84d51381 0x2a564cac911b5 0xcf40ba8c110316 0x2b5424d882301a2)) (q (w 0xdfc15f89c1119e 0x2e24469800506f6 0x23ac4798ac90d22 0x9844714005916a) (w 0xd34525819306de 0x1aec19082c519d6 0x334c68888f70db2 0x1444d82a91986))))))))) (q (q (q (q (q (q (q (q (w 0x1a4445a803b11ae 0x23cc56488eb0bda 0x235c66088ef19ca 0x122426440058076) (w 0xee17a887e8017 0x14e2411c32b06e1 0x1a444de48b5888a 0x238e38589e491a7)) (q (w 0x1b42475c6ad05dd 0x1a4436085ed0dfe 0x27063538ab2937b 0x19aa559cbe90aa1) (w 0x1a4c2504ac98582 0x2e26380898895ab 0x2aa250fc6ad143d 0x125f4c6a70c0a))) (q (q (w 0xd84177403b8076 0x26141714bf58d4e 0x6401187e097f3 0x2df2628c905003e) (w 0xf2c6214b7d86b6 0x330635484c70992 0x272e1e5808f1395 0x330e07280ed0fc1)) (q (w 0x28f2665c08302e5 0x31841718347016a 0xa6432a4a3d85be 0x334e36b8a4f0c42) (w 0x1632670c4770971 0x1aa41e64ce58d46 0xfba673c58f0b22 0x2962674c41109ce)))) (q (q (q (w 0x1a8c2ca4a598d56 0xd4c4f54ceb8c3a 0x136c4d44ced86a2 0x33be02181da9353) (w 0x19f42b0871f04a2 0x1c1c2f689e50da2 0x15ec13581e68e3f 0x151446c4cf18aee)) (q (w 0x32562d18c9499ef 0x307e11a8a4f183d 0x340e06b80df0e4d 0x532688c4891425) (w 0x1c0437a4d15862e 0x346e33f86791a33 0x34762d285ad1285 0x8d263bca0918ed))) (q (q (w 0x1b4412c8d3f861e 0x6461f4d418daa 0x22dc1634c3f929a 0x350e3528af8916f) (w 0x6024f9c10d13e5 0xf4c2944d159a2a 0xd46394d45896a 0xb1c16582a9055a)) (q (w 0x135c2634c73892a 0x17f42b34d47822e 0x33de2da8cf69a93 0x1ec2689cd130ef5) (w 0x11043184d4b89de 0x14c25c4d4d850a 0x1f226a7c10105c6 0xbf441e4d518f46))))) (q (q (q (q (w 0x35561d884ba9aa7 0x6cc0d783b90af5 0x2c7e26f8b1e9aaf 0x15e26acc1170995) (w 0x6b46574d5b8c0e 0x181463b4d5d8366 0x2c0e0fa8b029abf 0x358623581a9015d)) (q (w 0x20f24dfc9bf096d 0x75454f4d6385f2 0x359e2da883c9acb 0x2aa26b4c3451721) (w 0x288a6b5c61d0d46 0x25aa6b6c1b1035e 0x64c32183770bba 0x272a6b7c29308b6))) (q (q (w 0x35b442249cb80da 0x35ce20d83aa9ae3 0x1bec6bac67f099d 0x6cc0d78d5a9aef) (w 0x28be51786189ab7 0x163c6bcc43d0799 0x20f26bec8d91af7 0x1e441f74d7f85ea)) (q (w 0x35762d58d5c9b03 0x69440c832b0589 0x358c42081ad0362 0x36166ae885a9b07) (w 0xb226c3c70b09ea 0x21040d881ad01ba 0x40c4df4d899ac6 0x1afc3bc860d0a2e)))) (q (q (q (w 0x103428387b30e86 0x126424d89db09d6 0x87c0d6800d0012 0x21ac28f88631092) (w 0x6c433586b71b0e 0x11dc6b188410366 0x1802004cd8910e6 0x1a44006c41f04b6)) (q (w 0xc8436a86d702f2 0x21040d681b1058a 0x35fc42246bf9ac6 0x1c0443b8a4b137f) (w 0x206400480d10d7e 0x6bc6c18d871b12 0x6c433586b710e6 0x11dc6b188410366))) (q (q (w 0x13fc2268d508013 0x87c295852d09d6 0x2eaa35fc8631092 0x1ebc3d08bab89fe) (w 0x87c35f850f0a16 0x355a10fc8631092 0x1e2c42f885b0b3a 0x87c43586ff1ad6)) (q (w 0x292c1a2836910ee 0x20f417a88451976 0x6b40d782c50642 0x6c433586b710e6) (w 0x21bc00488570366 0x2623b8d631082 0x21040d681b10591 0x354c004421f9ac6)))))) (q (q (q (q (q (w 0x1afe19086d48013 0x1afa424c67f0951 0x21dc36082c50d26 0x213c43981ad1496) (w 0x6bc6b188410012 0xa5c57846bf8362 0x11146abc07710c7 0x16b46b789df0fee)) (q (w 0x5d412d813f046a 0x20640cb8d0f02f2 0x20f419083670656 0x21ac10f80d1058a) (w 0x1b0438086ff10ae 0x32ec35f8a4b10ee 0x21940d581b1035e 0x244278693035a))) (q (q (w 0x21046a9886f10e6 0x19aa004c9bf1ac6 0x1024284421f8d72 0x1fde2d08d5a8d7f) (w 0x2fac21286611485 0x26fe3558b029033 0x14b25f5c2b9063d 0x3442524d5b888a)) (q (w 0x35c617a8d709aff 0x1a446c24d83907a 0x1a4c4278d5310de 0x354c6ae886e9b0b) (w 0x354c3fb886e9b0f 0x45c17188448fef 0x214c0d881af01fa 0x19fc2644d898012)))) (q (q (q (w 0x244298d8b8cea 0x362416283210daa 0x358c42081ad0362 0x357c31e4d859b0a) (w 0x6ac4e385dd0bf6 0xeaa6afc69110ca 0x1b1452c4d898086 0x163458184bd046a)) (q (w 0x17742fd863d0c0a 0x1fdc42f85450dae 0x6ac3568d5f10ee 0x357442d869110ca) (w 0xc8426b885708aa 0x354c43785ad058a 0x135442781ad0362 0x210400488531b0a))) (q (q (w 0x177436b41ab9ac6 0xd9c581c64310cb 0xc840d588451976 0x11540d681b1058a) (w 0x214c2d684d710ae 0x354c4378d850012 0x6ae4358d631082 0x17b416283210dad)) (q (w 0x213c6ae885b0356 0x6b40d88d8509aa 0x354c437800910a6 0x19720d5cd631082) (w 0x216a65dc5f308ca 0x13544278d5d1ace 0x21bc00488531b0a 0x1bc26aec1ab1aa6))))) (q (q (q (q (w 0x6cc0d785790c0a 0x214c35281ab0b32 0x1fdc43b86c10012 0x1fde4358d5d10be) (w 0x35b451b8d6910ed 0x21040048853035e 0x1ab44228d5d9ac6 0x217a6afc00910a6)) (q (w 0x1e2c2d8867f1626 0xb146c3832110b6 0x6bc6ae8845022e 0x21040d981ad0362) (w 0x1fdc0d585991ac6 0x214c26a884f1abe 0x12920d5cd850012 0x6ce241869309a2))) (q (q (w 0x2ec20d5c1ab10e5 0x12940bc84a30d2e 0x217e03383e08fef 0x211451b836713bd) (w 0x1c4c360883d05ea 0x361c190885b0d22 0x21ac2d68455058a 0x21bc0d681b1035e)) (q (w 0x6ac6b188411aa6 0x360c43b41af90ae 0x6ac26b81af0dfe 0x2442984d5109e) (w 0x1a4c6bf484590e6 0x6ac380887290af 0x21cc37f81ae90b7 0x35c443b81ab10b6)))) (q (q (q (w 0x6c442b82c88357 0x358c4208845035a 0x214c0d5884f0906 0x2641e88730012) (w 0x1ea20d5c3810a85 0xe043d541ad8702 0x6c63458c36835f 0x347a1c0c68f1869)) (q (w 0x1bfc6b545438906 0x1eae3828b5c8f53 0x2f9241ec59d166d 0x1a7c09048418b3a) (w 0x15b6348856c8243 0x308a422c69f197d 0x4744e5484f8dfe 0x216e2e68ce890a7))) (q (q (w 0x2ef2435c59b173d 0x1c045af463b8c76 0xade2e682b690df 0x1c7a439c6a51881) (w 0x19d45b5471f8d1a 0x272e34a8c2490ef 0x2fca217c517085d 0x16e46694b138d46)) (q (w 0x11cc1f88470966f 0x164433b859488e3 0x164637e89a288e7 0x1c7a2cac40917f9) (w 0x14444b3471f8b76 0x10be224842e96bf 0xfba5b5c6a5177d 0x342a5cfc4f909fe))))))) (q (q (q (q (q (q (w 0x1b5436b8bdd0cfe 0x309a5d8c0fb067a 0x10c62b4bbd8046 0x2f7436b867f0952) (w 0x1a4c07d833d13e2 0x1ae4564849a81f7 0xb40258bbb1476 0xf641ee840b048a)) (q (w 0x15442aa886b107a 0x20f6004859d0a82 0x1b5c006c00d02f1 0x2efe0d7866a9593) (w 0x28e25f9c1c30591 0x340c5cf4bfd8e02 0x308e0048a450936 0xb7a5e2c6a71789))) (q (q (w 0x15e2182c303060a 0x29361328263149a 0x1504612c3b90aed 0xf6423a8b68984f) (w 0x24d45f84b69896a 0x17d419d86d697e3 0x30d633284988677 0x146a61bc04b03cd)) (q (w 0x1542620c77d0f7e 0x32fe332838f0bbe 0x334e3528489099d 0x61c0c481970299) (w 0x3fc15882e299d3 0x347e135861a9a17 0x2438b873901c1 0x357621383de9aa7)))) (q (q (q (w 0x24da6afc3b3134a 0x11ca6b1c5ad0b56 0x115c4084d678c56 0x18ac37d4d6b88aa) (w 0x165c2eb8af69adb 0x9142f44af78d46 0x35c633285550aa2 0x354a6bfc6fd1471)) (q (w 0x14e26c1c0ff0202 0x9ac3204d8588ca 0x19846554d8784c2 0x36362688ad49957) (w 0x18f4320823f056d 0x13b627687a69b1f 0x34fa3d3c36315dd 0x5cc0ba828104ae))) (q (q (w 0x412140c18304da 0x2bbe17082df009e 0x34fe02b8059098d 0x546c8c1191981) (w 0x14543724d938042 0x6840c04d958d72 0x36664c086e69b2f 0x2428a851713d5)) (q (w 0x36762d583d89b37 0x367e23384610031 0x1b426d0c7011789 0x12a26d1c8e70bf6) (w 0x14aa6d2c6710d06 0x269a6d3c52d0812 0x29f24d3c6a10e0e 0x2457f4a7d8012))))) (q (q (q (q (w 0x1c5e004871695ff 0x1c6a008c0090021 0x2451d471b8012 0x1c9e00487269477) (w 0x1c8a38ec0090e39 0x243bf47238012 0x10ce00484328eff 0x1c823bdc0090ef5)) (q (w 0x243bb47218012 0x88600482208eef 0x2f3a5a4c0091691 0x2460d4bcf8012) (w 0x27ae00489ea9837 0x28f25e0c0091781 0x246764a3d8012 0x31ce0048c7299db))) (q (q (w 0x340a45bc009116d 0x246894d038012 0x137c26a891a8013 0x36a603b880c9a27) (w 0x36ae07280ed11e1 0x36b6391877303d1 0x1ee26d7c2f51195 0x36ce35f8db18f42)) (q (w 0x71a6dac7230efd 0x115c40a4db78ec2 0x95412486569b73 0x36ee391876684ab) (w 0x36f63bd876f03cd 0x19026dfc69d1afd 0x13ac6a84dc188aa 0x25226a8c66b179e)))) (q (q (q (w 0x1fca6e1c69d0d3e 0x249c0118019003e 0x371e39383ee9b8b 0x372622383b307b1) (w 0x122c356811b0991 0x96c12c81788237 0x2a060db8a809b97 0x13cc0a64dcd88e6)) (q (w 0x34fc0994dcf819a 0x45c50f4d3f822a 0x37461e784c6943f 0xc42b44dd39982) (w 0x155a6eac2c5058e 0xe4c2d5849b0586 0x145c1d984b49baf 0xeec68181ae9bb3))) (q (q (w 0x1c6c4e84ddb8772 0x88c116834093a3 0x377e0e082c49bbb 0x1aa40f883cb0b25) (w 0x378e05a8d529bc3 0x3796287850b0f49 0x14d26f3c2650c2d 0xe346e34de9882e)) (q (w 0x157c6c485609bd7 0x37be02c83cc9bdb 0x2d9a6f8c38b18cd 0x16c42c74b678d56) (w 0x163c031858c9be7 0x37de2ec85d71beb 0x7a2698c3cb1a61 0xf342cb4df984d6)))))) (q (q (q (q (q (w 0x37f623b8a449bf7 0x2a9a6ffc3b108e5 0x2552553c2ef0762 0x33bc2af4e019a1e) (w 0x3444764cef8ac2 0x381607f84b69c07 0x33a2703c211111d 0x382600d806100ba)) (q (w 0x382e030805d14a5 0xce26fbcdf70799 0x1a4c3684e0d8762 0x1582707c5d50bb6) (w 0x8cc11789350392 0x2d9a0e4c5d90baa 0xb7a5b3c5d90bae 0x8144474e119546))) (q (q (w 0x62c7058ce6840b 0x1a8c4ac834d06ea 0x175c102858f08e6 0xa242ec83fd045e) (w 0x1a8c37d420585aa 0x176c1a2834d12b2 0x8441024e138bae 0x120c6c64205911e)) (q (w 0x1a4c2418cc49b1b 0x23141088b669c2b 0x1dda102c88f040a 0x377a70bc76d0482) (w 0x386e6de8e198652 0x387619086d912a9 0xa242ea85db1362 0x197c6124e1f8cda)))) (q (q (q (w 0x2312710c60712f6 0x387e70f8e2385ea 0x17542ed83211c01 0x19ac27787ae9c03) (w 0x79438e847f096e 0x1dec2a088e505c6 0x28f2712c5cb0442 0x70c712810105ba)) (q (w 0xb1416383470382 0xa2447285cb06de 0x8144a082a918c2 0x38962ea85db1c3a) (w 0x15840de8e1d0589 0x22ac1548e25126a 0x1a9c48b88c505f2 0x19b470f89590d4a))) (q (q (w 0x38762ec85d50bb6 0x255470fc6910db1 0x38962ea85db0642 0x82c2b0869112a9) (w 0x1de2105c5d90baa 0x141c4a687b3192a 0x23942e5851f0e16 0x182c6e04e2792aa)) (q (w 0x23942e589eb1776 0x38a610289410512 0x38a41da8c651b39 0x15042ce8e27124e) (w 0x1b5c20882051282 0xb0c24d849d08f2 0x16742ea85550aa2 0xc8410289410a82))))) (q (q (q (q (w 0x255419183290656 0x24141c98e01120a 0x81610589351c02 0x82e1a686fb12b1) (w 0x175c2ed82f5118a 0xa24102836f068a 0x37c5f942059c3a 0x81417c88aa876b)) (q (w 0x24d434c81c8840b 0x387601881c48393 0x82a713c47d0969 0x82e2eb85db068a) (w 0x82c1a686a512b1 0x38a635286f08417 0x38ae19183290865 0xdd2716c97112cd))) (q (q (w 0xbf44a84e2f8512 0x1c6c4ec4205840a 0x2c061dc8b0093b3 0x2c3e1e08101161d) (w 0x131a102c205111d 0x32140994e318222 0x381c1024c858996 0x34d60318d34840b)) (q (w 0xb12703c4330fc9 0x7244474e33837a 0x38de17e888e9c6b 0xb2a71cc3931385) (w 0x19946124e3b837a 0x1dc4074e3d92ce 0x17842ef89ea9c7f 0x17542ed86d09c83)))) (q (q (q (w 0x3916190836e9c87 0x1542723c05d079d 0x1b92636c55518da 0x14d2308c5130c22) (w 0x21043914e4989a2 0x393639087d09c97 0x113c1f0840d0a5d 0xe3c5f1852e9c9f)) (q (w 0x1c6c3c24e51889e 0x39561a48c029ca7 0x176c34a833d0db1 0xcb441988ab0baa) (w 0x2c444a04e578652 0x396e148836e9cb3 0x190472ec23f0c79 0x2a4e54989349cbf))) (q (q (w 0x398671b85ad12a1 0x14ba731c38f07b1 0x1a442b34e6589fe 0x4e2733c5d90baa) (w 0x1ddc3b641398612 0x39a620486428613 0x2c5262dc42718b5 0xc240f44b15823e)) (q (w 0x2c52735c60f0613 0xd243bf4b158d5a 0x2b5c0c34e6d869e 0x39be582897a95af) (w 0x3382738c2f9111d 0xbd44474e739082 0x2ca42ba883c9ceb 0x15046ec8393184a)))))))) (q (q (q (q (q (q (q (w 0x16e449a84771282 0x383c44785bd120a 0x172c2eb870b0caa 0x22ac10288e50baa) (w 0x255471b89511ce2 0x1dec22c8d86907b 0xdd472b8323032a 0x292c1a685cb1362)) (q (w 0xaa426e8905199a 0x395e4938e711156 0x1dec73bc6bb12f5 0x395c146829103d2) (w 0x1c6c38e87570eda 0xd3447285cb0e2e 0x395e73888ab1496 0x395c06f83951385))) (q (q (w 0x3fc08084dd120a 0x22ac154834d05c2 0x2ad272bc9271ce2 0xc84195883301ca) (w 0xa4c71f81329cf3 0x3f447689b101a2 0x38fe154834d05c2 0x1ecc33586b90a0d)) (q (w 0x270c38b854b081a 0x3445f989db1316 0x1a4403789f3126a 0x11dc01b86d90f26) (w 0xcac73c89051066 0x395c71f83211c02 0x255447285d50bb6 0x3f441e894d033e)))) (q (q (q (w 0xd3417080ff0202 0x249c73888ab0552 0xde73a88c5111e 0x132241ece6b0dd5) (w 0xc8436c866d0ce6 0x135c2ea85db1c7e 0xaa41a682e101fa 0x223c0cf8e711156)) (q (w 0x380a71fce75118a 0x19b43398c850642 0x69472185b90dae 0x24146668833111e) (w 0x253438586551c1e 0xd3417080fd1c7e 0x135c73a88c50552 0x175c4aa8037122e))) (q (q (w 0x22ac10285d507fa 0x322201bc9271ce2 0x3e455d4c858ce6 0x383e03589f29c07) (w 0x1c045fe866d1c85 0xf40bc4e3f8bae 0x256471f89549c87 0x38d201bc927006e)) (q (w 0x166471b89510b56 0x38fe11c82c49c6b 0x255272bce61006d 0x395c4a686550e16) (w 0x249c10285d50bae 0x15e201bc0370b32 0x181c57989278cbe 0xca40df82c49caf))))) (q (q (q (q (w 0x7a43b687770e36 0x1bac521826b0aea 0xd3407f810112e2 0x172c15489831496) (w 0xdc2888be111ca 0x25644478e23037f 0x1632711ce711156 0x355457b4df79bee)) (q (w 0x21a411481df05ba 0x22aa6aac5d90466 0x40438e4e619ce2 0x2fe66858bf91cd7) (w 0x1b4a73cc3470ef5 0x39ee37f86f10cda 0x388c16e8d551cb1 0x329a6aace75118a))) (q (q (w 0x1dec653c291048a 0xd1c1a58d5517f2 0xb1401888e50b96 0x23141548037058e) (w 0x104a5fcce611cea 0x2e7c5bb85df0732 0x19ac4b486bd0f4a 0x1e4071854108ee)) (q (w 0x1cdc39c877f03d2 0x1c9c391871d0eda 0x3fc6ea871b0e2e 0xa4c14681910202) (w 0xdc451b82e10522 0x23942e58bf906de 0xdc16382c50062 0x398473a88c50552)))) (q (q (q (w 0x16e43518df680f3 0x1af62ec83fd0bae 0x1e1411c81930529 0xb7438d836f06e2) (w 0x2c040f28b1101fe 0x253435e894118c2 0xb1c162803100f2 0xaa471184ad11ca)) (q (w 0x223c7308e75118a 0x37c24c4079806e 0x10cc3bf8b9f0e46 0x23942e58c6112d2) (w 0x1cde23b82a9006e 0x250457b820919c9 0x353c1d880ff0e6e 0x241423b89a512da))) (q (q (w 0x1e470083290646 0x8cc43485d70452 0x23141548e230bb2 0x1e64478e611cea) (w 0x1ebc23f8bc9038d 0x1dec11087230eca 0x8a647285cb0efe 0x9141bb85250c85)) (q (w 0x79458747858522 0x384c4a082290f5f 0x388c36e83470696 0x1e1416380310a16) (w 0x1e415482c5129a 0xdc73a88c51cc2 0x177c5e580e28453 0x1c5c6ea8de50e72)))))) (q (q (q (q (q (w 0x148c08080ff0e3a 0x8a41b882e10322 0x23942e5894d0f0a 0xb1c162803100f2) (w 0x39d446282a9006e 0x1bfc4aa42299cc2 0x1e162eb83450dee 0x40407f8e530529)) (q (w 0xb8413082390326 0x1e141b78371146e 0xb1401882290c6e 0xaa471188e5058e) (w 0xdc7308e75118a 0xda45d589ea8453 0xdc47285cb0696 0x163c2da8a928f0b))) (q (q (w 0x12cc39b89410d46 0x28dc17081df01fe 0xaa42ec85d70f0a 0xca401b850b0a1e) (w 0x1cde70089050646 0x353c39b8e7b1299 0x38044aa890508ee 0x175c2ed82290642)) (q (w 0x23141548e230baa 0x1e44478e611cea 0x2bbc008874880f3 0x13c05a80310453) (w 0x23b44c38a37058a 0x239417c88ab0552 0x1cde03c89170416 0x1f4c3bd8d870bd1)))) (q (q (q (w 0x28ec2a8871d088e 0x126c27f866508f6 0x24d41c98a7317e6 0x28dc4ed81bd1cce) (w 0xbd4462820b0552 0x3943c980470756 0x172c1fb80d101da 0xca403c891711ca)) (q (w 0xcac41989550646 0xfde01b8e01120a 0x294c3c2c6ff0de1 0x23c0328ac10982) (w 0x175c2ed8193101e 0x147c10283fd045e 0xe4c4dd44c1806e 0x33343348a6290d3))) (q (q (w 0x1994161855491cb 0x2a724ddca4514e6 0x1a943c24a938642 0x64c5a78a53129a) (w 0x1e4c549880f0136 0xff411785d70bb6 0x65c1908ab512aa 0x1cdc1fb89170416)) (q (w 0x223c01b8e75118a 0x176e03c8e711156 0x126c4ed8393038d 0x2bbc00180c101ae) (w 0x1ddc39087450ec2 0x27cc260837504c2 0x77c0cb85db00de 0xfdc4c38a3712aa))))) (q (q (q (q (w 0x82c15483290646 0x22ac73a88c50e6e 0x1e448b85cb1ce2 0x239445543f7911e) (w 0xdc1fb88331ce2 0x13060ef8a3687ef 0x38222e5c3fd079d 0x263435485cb06ca)) (q (w 0x135450f84c70992 0x8bc1fb89050906 0x1e448b84010466 0x1e603c89170222) (w 0xb1c2a68e251269 0x126c45582a913b6 0x11dc03c80d101de 0x16946728940845f))) (q (q (w 0x17641fe85d7079a 0x6fc4ac80790b32 0x231448b82f91156 0x223c71b89511cea) (w 0xfde27189f28467 0x147c117823300de 0x231448b888f0922 0x8be01b8e371cea)) (q (w 0x72432b85a71299 0x239429788ab088a 0x17542eb81910a02 0x254403c8599040a) (w 0xde44780371c6e 0x339a0e4c0df0e39 0x77c2d289411bc2 0x82c73888ab146e)))) (q (q (q (w 0x231401b8833045e 0xff42eb888f1cea 0x254403c85990bb2 0x6f44ed40379c6e) (w 0x1af40df8958840b 0x16b471a894d1156 0x25044478b67118a 0x245c03c85990b4a)) (q (w 0x1ca20dfce3712a2 0x339c2d589350d2e 0x250444781bf1bc2 0x166401b89050b4a) (w 0x176471b895100f2 0xde2eb83fd0baa 0x1e621884270c81 0xdba0dfc08f0ff5))) (q (q (w 0x1c9a0abc37502ae 0x1c045b9420b8202 0xe645f18496845f 0xff6275866a8467) (w 0x141a200c3c11ce5 0x141a2a6c7a10f72 0x1adc37245a787d6 0x15c433545cb8db2)) (q (w 0x175631e894a8ae3 0x19aa2ebc34d0dcd 0xa4c32145d98f92 0x101e203852e8bb7) (w 0xb2a35eca5108dd 0x13d2394c3290382 0x22b438087378d82 0x228c45888b3114a))))))) (q (q (q (q (q (q (w 0xe541d98dc68f0b 0x203e2a28b208f27 0x164a419c3070cd5 0x14146e3488f83f2) (w 0x19aa455c0db09fa 0x2cb2462c5d30ba2 0x10b431e490586c6 0xe341f74917884a)) (q (w 0x250635c83ee926b 0x253637586e9085a 0x1bac35c842d0a99 0x376c10f49518dd2) (w 0x11dc1c9838d0f26 0x183c375495581ae 0x2a4e047806492b3 0x233453f8737118d))) (q (q (w 0x18742a28ce4961f 0x368449e4b678b62 0x1de25e4c8bf1242 0x103428387b30766) (w 0x2f2e3d181aa8f67 0x17625f1c3b30772 0x2fe61d98be30f46 0x17aa673c6a705dd)) (q (w 0xf8c2d34d558822 0x13ac18387b08b4f 0x24d649a8496860f 0xab45fc8833058d) (w 0x126c23b8be30f26 0x13e427f8b9f1a06 0x22b2419c3b308ee 0x22cc45288b1137a)))) (q (q (q (w 0x1a9c5048b7297c7 0x1b4443688c70bf6 0xdc34886c109ea 0x1c0437f892897f3) (w 0x24dc37f8bc49b8f 0x293c68b4df7917e 0x11046a6862b187e 0x60c0c386fb0282)) (q (w 0x20d43538361032e 0x2fe437f886d118e 0xdc3608df70d22 0x1bfc08788c69a2f) (w 0x2fe66fb8d1717f2 0x27941908e3b1671 0xeec3c94d178bda 0x110437d4793871a))) (q (q (w 0x1b0c5d14df7830e 0x361429c8c7908be 0x22f2700c70b034a 0x103c3214e13978a) (w 0x15342088e689c47 0x384e709892e9c4b 0x389603c84e71c49 0x2dde5bb8e2307dd)) (q (w 0x30a711c96b058d 0x3fc25c40c381fe 0x19ac18587b09c6b 0xaa451b857d035e) (w 0x38ee34885649c6f 0x1e4c6ed84ef0cd5 0x37c01d89d10972 0x394e23b88c501ae))))) (q (q (q (q (w 0x1a8c2a2861d1be5 0x10ac08184b89be7 0x340c00883ef0e92 0x35c06f803b08ee) (w 0x6541aa83708023 0x1dfc110875d0f1e 0x1b140da8a568ebb 0x1b5c3688b391bba)) (q (w 0xdc45289930d22 0x228c38588ac94af 0x190c0cf88b49cb3 0x1b0470986d10bba) (w 0x384e33e855e916b 0x231a730c6770abd 0x22aa733c8bd0e16 0x18ac5fe48ab81aa))) (q (q (w 0x16c42af4e698d46 0x2e1e07f8b869ce3 0x76a739c02b07c1 0x5641b84e758bf6) (w 0x1514738415d82ba 0x264c45686911ce3 0x8d273dc8a5114e 0xdc5274235806e)) (q (w 0xcce01b8332949f 0x282251fc037147d 0xdc19a4a09806e 0x2d1601b8b44866b) (w 0x7a00cc0370031 0xdc011401f806e 0x2dae01b8b6a8047 0x30a24e5c0371395)))) (q (q (q (w 0xdc0634c29806e 0x350601b8d40818f 0x2cda63bc03718ed 0xdc60f4b37806e) (w 0x367e01b8d9e983f 0x2ef2140c0370501 0xdc6e64bbd806e 0xde01b8a809b9b)) (q (w 0x1c9c0c8840707dd 0x101e019803b1aa6 0x2a0601d80b513a1 0x1d0458e80b501c1) (w 0x1d06019803b07de 0x1dfa73ec0191049 0x33b46204e7f8696 0x3a0e455849a9d03))) (q (q (w 0x1b6420f8dcb0c01 0xcc220fc1791822 0x8c3f74331848e 0x8c3f34e858032) (w 0x1b0434a841e9d0f 0x7c3f8441f867a 0x107a744c0190046 0x353a745c0ef032e)) (q (w 0x3a3e6818e8d8552 0x39f6011801f1cf9 0x16f40e685f10ac1 0x7342f885629d23) (w 0x182c2be4e938b7a 0x376e6ed81ab03c6 0x3a561f183e70a35 0x1f3274bc7930971)))))) (q (q (q (q (q (w 0x2d1274cc0190046 0xd8c66b4e9b9896 0x8d274ec33519af 0x191c5644e9f86c6) (w 0x1b5c336869117fa 0x3a8629c86c10daa 0x43404b8d15030d 0x3a3e23b8e8e9a2b)) (q (w 0x7a2678cbcd19e1 0x2e1c685834b0e82 0x1cf43b780e1000e 0xcc285850f1bca) (w 0x3a3c45847418322 0x3a8e4c58bb71196 0xfba752c2f91129 0xbd4285850f1d46))) (q (q (w 0x2ede5db8ea5112a 0x2eda74bc0fd1d2d 0x2ede23b8497071a 0x1cc2751c2f51129) (w 0x7c74347318b6a 0x8e41b74e878032 0x6aa753c2c51baa 0x1f243bd866b03c6)) (q (w 0xb7475383230652 0x12e437c85471c6e 0x11dc620842b0862 0xaa474a87230e3a) (w 0x15cc0f447c98f8e 0xb84171834b0ae7 0x2cd430c4e378966 0xb741bb857d032a)))) (q (q (q (w 0x37547538239048a 0x1dfa754c2a9058a 0x3aa4755c3230652 0x1be42a381ab18c2) (w 0x13bc3358e370972 0x1d6c3b987c907d6 0xaa43f2871d0e46 0x37406b8e8f1d1a)) (q (w 0x145db88cb1162 0x3a9424c84970066 0x36bc44a43eb88ee 0xfae75183ea8eb7) (w 0x158e2de85ed0ac5 0x12e471b83470bb1 0x360c00380b9170e 0x101a05cc03b01c2))) (q (q (w 0xdac5c382e500a6 0x14943a0840f0c86 0x213c25c889114ca 0xafc1f5881d1b06) (w 0xcc285850f0076 0x225c4c58477092e 0xeec25c440f9112 0x35420385d98202)) (q (w 0x143c15f887d081e 0x262c23b84970a16 0x333c410440f9bfa 0x103e17c840e8e83) (w 0x17aa3e4c5410aa9 0x181431e86410522 0x222c3e986a317fa 0xf4c1dd83b90e3a))))) (q (q (q (q (w 0x2ede6a68186909f 0x8d4351835b0dee 0xd8c66d4ccf968a 0x333c2fd86d299b7) (w 0x1a540cf8cdb066a 0x3f4756c7010d82 0x11dc448884f0972 0xe34444883f0076)) (q (w 0x213c74e878a909f 0x1c044f8881d01aa 0x225c44388890d82 0x24c2427c033107e) (w 0xbe44274eaf963a 0x103c6fe8499092e 0x103e17983eb08ee 0x1b6404080830c01))) (q (q (w 0xd8c6b6460182f2 0x5c3f7484f8d46 0x2143f74d6d8042 0x5d409f813d046a) (w 0x1fba6b6cd6d02f2 0x5d403d813d07ee 0x4ca1fbc19702f2 0x12b424884e31d2e)) (q (w 0x1dc00286af08ee 0x125c0688d6f0ffe 0x147c36084770932 0x1a440cb887d0a16) (w 0x19dc74d4e97917e 0x16f4749855f036a 0x231c37f85ed0ac6 0xe4c45f86911d2e)))) (q (q (q (w 0x226447280d71042 0x125c1c5849910fa 0x2e274bc6c108ee 0xfbc39e876f1d1e) (w 0x143c23b8de50f46 0x3ac61c6873d8a16 0x125c0198005029e 0x103c74b84770932)) (q (w 0x3a3c53d4eb387d6 0x125c002839907de 0x143c23b840f0932 0x23944164eb58a16) (w 0x3a5c7598eb5114a 0x207275ac3eb081e 0x40458e4eb791ca 0x35453284071cf6))) (q (q (w 0xe2c23b881f0322 0x101c4728eb0880f 0x3a5c75a85471d66 0x141f5850f0a16) (w 0x103c24c84970066 0x2a44742440788ee 0x1814729897d008e 0x1ffc31e82ab08c2)) (q (w 0xa4c2ee85f90eba 0x22d4368828d0522 0x29fc5878a450d22 0x14e475084450642) (w 0x3743808821034a 0x34424b8899117a 0x1b0423b840f0932 0x3aba3aec40707d6)))))))))) (q (q (q (q (w 0x293c66d884f01fa 0x248442e87011d42 0x126406881971bfa 0x101c1f586c108ee) (w 0x374522882c916b 0x126424b88b514f6 0x2bda45ac477081e 0xec44f08545006e)) (q (w 0x3a8425c8337067e 0x3440a781a51b06 0x228a6fec7011086 0x394e2078407033e) (w 0x1a23c2c5470f09 0x357e03c8d5f0526 0x18f4742c6050ded 0x11142ee8d411d2f))) (q (q (w 0x273429c86d11bba 0x186a757c7010d82 0x3ace321863d051a 0x3ad625c8b1d07a6) (w 0x3aba667ccdb199d 0x1e1475cc6911086 0x21ec4518dfd1ca6 0x125c019800507d6)) (q (w 0x101c23b840f0932 0x20aa3c2c8b50eba 0x3ad26fec197033e 0x177466d8d5f01fa) (w 0x1cdc3688a4f1122 0x221c40e87011d42 0x1a443608477107e 0x3a4c7308e9a9ca7)))) (q (q (w 0x371c49485ed0b7a 0x398642c86910d82 0x3aa419183290ef5 0x38dc0d58ddb0972) (w 0x357c62084ef0cd6 0x3a5438e87e501ba 0x1cac1548e8f0f8e 0x1c8c3b987170eae)) (w 0x1d5e06b84771d1a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,32040223829836485148057604),(5,1108005919353659542),(6,72544293960492768682025108),(7,138003206561927),(8,17614197995917986568899581996653780998),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(27,1040433780048076967),(29,67),(42,1153060609204256979),(60,508963938873499696),(70,515044718053547161499015979150),(80,9445872495206566863053),(86,53332622876701),(92,36906194927842153034946291716378176218637514481668),(97,26297162090371741957390355),(99,77077913394052657503871138),(101,100067639189659),(116,118209647976595),(125,9445872501803636400285),(132,100616589467780),(141,118761685704851),(144,9187550532977523703905),(156,1270064577169817627),(162,137453651599507),(171,34088081924117),(174,51131451678741),(176,29319587216278420849852428),(213,222108194734179),(214,218259904036963),(215,224307217989731),(216,1148557009912430780),(217,1139534415213011092),(223,92368574406672),(226,1315079681447600132),(227,1315106069726666756),(228,119989023840511190087385094),(237,810742502202318980),(238,1026919682631049348),(243,1324087980348203014),(244,1324114368627269638),(253,819750800968704134),(254,1035923583082487942),(255,1035927981531652230),(258,90713400713236),(261,123615875086332472095555588),(271,572011034853392434),(272,1806001728584532012),(276,212945636320753039272520499204),(279,1148557009711014078),(281,3837377684775725842509),(282,102266259734690),(294,123709555343517),(295,9445818464106941382829),(298,8892402627796626940069),(308,30239925592079),(310,86321998774414),(315,515045624710964332880672653447),(319,609136625549358428175966994566),(320,5977465742144272777364),(338,1080961229026295973),(347,32946918338680239438708780),(350,837769598330101906),(364,1139543211977146528),(386,33539064520742),(387,1837537925454864445),(388,32040297616812779986280454),(397,118211795779765),(398,1153061708849701019),(399,9224227824150620029085),(408,11658833180482817392668),(409,851279847053607069),(410,1139514621721690274),(412,508962288934977606),(413,1153060609002479789),(417,1135011022027194523),(428,77078097870476401913946246),(444,80273342496835),(448,136903627808916),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(463,11953940565911115702276),(468,125358554316997),(469,116561924366468),(470,125358017388676),(471,125358554259588),(474,454910295165779973),(481,12027736550504854511622),(486,117661570228358),(487,126457663250566),(488,126458200121478),(498,69822679760918),(500,30240126771220),(501,5111479217584038084176735086764117),(502,81917307691037),(503,15053020595190753755202),(505,923326993851793540),(507,337597330710413531984452233008187496792118),(508,932334193106534532),(510,441403896880578610),(511,986377388634980484),(512,4464575992130507022343),(513,119860593524899),(515,347118256752144563158739776091305752059989),(519,3671428135724769484076480245456981),(527,77078356079854138502127764),(535,69826572378191),(537,1842030525603495980),(538,140204713124030),(568,131956429430928),(569,1071984270166769830),(576,15052948535398095282194),(583,981902380739747986),(593,118761551593620),(595,604180029024783576819063898120),(597,9445872506201884500116),(608,91813382119477),(611,118761685827734),(614,126456656355462),(630,14757823148216879308818),(634,1153060609606951141),(669,140752589619408),(673,136903627808918),(678,262472305979671133941301526556),(689,9335137994714465509540),(692,30225580658762184805892100),(694,9445872508951535780027),(696,4501505510174120886311),(697,10847131410740076142598),(703,1153061708514320574),(708,986391683225854100),(709,616568497283720817802066059390),(712,1148557009912496316),(714,468429892288651341),(723,1567305453124837404),(741,76473561164686140237529182),(746,8854932610720404930640),(747,69827176546359),(748,47834259185671),(749,508966138500743185),(754,1639371844329701452),(755,1639371844329701420),(756,1639371844329504812),(757,1639370194458083372),(768,42041906573286160531193399308411109521),(769,1135039063399170220),(776,572024229798355023),(779,13503521126143398363182),(780,13503584177088541343790),(781,13503584176538181550126),(792,1080995317645164718),(793,1144046262788145326),(794,1144045712428351662),(797,4021795576570601553969),(809,77380144857964065217847501),(813,77380661380308928101482672),(845,16443154516),(862,77380661375792682278305936),(863,12839352759550854438940),(875,140754468831420),(877,1148536666665402566),(886,38387453524891684802445374),(891,140754603065534),(892,138553766617157),(903,1116992775226728583),(907,1751936540138848260),(908,69822679785494),(909,1769950938648330244),(910,1787965337157812228),(911,9335174030110768922792),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,1842008532686258180),(916,55528894341140),(919,3252489),(920,9003051565391419875492),(921,3318025),(922,3350793),(923,1153061709319905509),(925,3219733),(926,1405091243349820229056969903184679159487176708),(927,3318037),(928,6715317466501063868470),(929,3186967),(931,3252503),(933,91813382119474),(934,3350807),(935,1769964133459124242),(938,3350811),(939,772468305868881303429301375610806896309215040960022618116),(941,2064438),(942,347118256752144563158739767082456894316598),(943,3350817),(945,3219749),(946,3252517),(948,3350821),(949,972865490509791241),(951,3252519),(952,3285287),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,9076901584935490994326),(962,347118256752144563158739767082456894316596),(964,3350833),(965,9445872513900143747260),(966,3350845),(968,3350847),(969,262470492369558261266127536146),(971,3252549),(973,3252551),(974,3318087),(976,14794766178158820032578),(977,14942340130748496445506),(978,14610298737421724516418),(979,1148531716178313370),(980,1148557009375518910),(981,1148550411231887567),(983,468430991934283783),(984,1837537925454839866),(985,2150173130585465969776790174449692),(986,3219805),(989,3318109),(993,3318111),(994,80273342496875),(996,468430992873914404),(997,1085491219751608480),(998,92368775725188),(1002,3285357),(1007,1026900988382969956),(1008,954843394345042004),(1011,138548264091780),(1012,1143994578694602878),(1013,1080944183911415920),(1014,963850593599782998),(1015,819735405523927094),(1016,1035908187637710950),(1017,1008886589873487968),(1019,65289853518024662282641556),(1020,657604719426961424),(1024,140202431103130),(1025,9445872508950864920789),(1031,9408884439714383839398),(1036,4685909891720273322016),(1041,34088417493021),(1042,810728206269186100),(1049,171519927227578284564380606111174644637702),(1054,21103786607844871526273775366998122502),(1056,544992186538844167),(1058,9224493560170953719986),(1060,1130537661184376980),(1062,54429382639636),(1063,140204511649967),(1065,1040449722765156487),(1067,1139529467276443669),(1069,15053034108739421585474),(1071,75323526479940),(1073,7674633757517434462344),(1074,140754468438125),(1076,468429892288667684),(1077,572019281996062790),(1079,631425893449098665299034153170),(1081,77380661434356521609388238),(1083,9261305965378909757502),(1088,3837377668281373466660),(1095,74357498236005667501957255),(1102,138548934582325),(1109,262471398990104467994314973190),(1114,347125900948947648163441012582049062248533),(1115,2150098844208105591415719610859524),(1122,7181320242),(1128,1117012568181407864),(1129,9335137996365948010692),(1130,8560329705973257527462),(1132,8560329705973257527465),(1134,633901773564567408247613759644),(1136,9445872513900345139373),(1137,1139543212245655740),(1138,53332018634781),(1139,77380587633871627583520972),(1140,77380587588826833606058132),(1141,7932955736241568268438),(1142,32989040254996),(1144,1116972980930379896),(1146,29140279623709),(1148,382851052867067933),(1154,1148514122985554065),(1163,508966138500735047),(1171,554003234286264358),(1178,1010191111985696372254583668802),(1184,123315119627687931564097602),(1190,1010197459362776192571587182654),(1192,21103644606216427290403542375573471260),(1194,172881056431560996360063363657586268348422),(1196,572019281391763503),(1203,56631157776466),(1204,463924093772251215),(1205,1139548161054703677),(1206,51682885672982),(1207,6383316631413488566420),(1208,69825297276990),(1209,96113661366432238636785710),(1210,108313439240333),(1211,131401304367238),(1212,1071984270166614182),(1213,572024230469492798),(1214,140754603065555),(1215,117109263868038),(1216,67624126308374),(1217,69825297047574),(1218,51682885394454),(1219,34088551882774),(1220,1153061709319864533),(1221,50583374045204),(1222,1148536666665402518),(1223,140202229817554),(1224,116558367064148),(1225,1067452075250319412),(1226,1067469667436363860),(1227,1153060609405649132),(1228,495453140528439366),(1229,139102651064477),(1230,9445489639753438232660),(1231,12950091770787864870978),(1232,119308286689364),(1233,1153061709319930044),(1234,51682885673030),(1235,9335174030110970544343),(1236,9445854497302006997205),(1237,1482872),(1238,1013428673481703560),(1239,1148557008301367469),(1240,69823015346224),(1241,77078356174465470442569944),(1242,65288635762665729982890036),(1243,4464621033075656753200),(1244,54432134520902),(1245,31435797966661147397955637),(1246,140204713058533),(1247,8781695141208258961583),(1248,140204511707319),(1249,47834460618772),(1250,983092),(1251,9445881522748867313852),(1252,69827176415287),(1253,633901773896662832675353378978),(1254,1148557009576796348),(1255,8412724170455587283040),(1256,2435213424755130548228),(1257,855770251199168654),(1258,10469965852),(1259,81919253839900),(1260,3173137230899041058820),(1261,30240126828564),(1262,12818186272),(1263,626473226744986180251969781808),(1264,1035926876180766772),(1265,1116974629257904180),(1266,1153060609002873020),(1267,139104663568468),(1268,139104663273524),(1269,262470492037476332793191841836),(1270,572008835561603134),(1271,468429891147554852),(1272,1153060609606459549),(1273,972863841108033671),(1274,572019281996005438),(1275,1139529467276443796),(1276,12080037940),(1277,12148080694),(1278,442420),(1279,92919201972252),(1280,10469425180),(1281,876598),(1282,11342381110),(1283,1153060609002676412),(1284,1148522920622260386),(1285,9076770979995400429718),(1286,8302007697010540576904),(1287,17047691390),(1288,69825498669118),(1289,139102919475354),(1290,46733808001044),(1291,16711942240),(1292,986376289861681294),(1293,572008835561537558),(1294,10134519894),(1295,118761685950647),(1296,69822679744544),(1297,69822679760934),(1298,16711843924),(1299,74357940935341590908985522),(1300,45633759518740),(1301,62128917299232),(1302,572019281593294880),(1303,2555860942180513008015369606545454),(1304,2271904730338006202848682145497134),(1305,108308875313222),(1306,8892267485169968095374),(1307,34088551882790),(1308,1153061709319946478),(1309,262468981064678267941168398340),(1310,17614360195764021198591594200123359236),(1311,623995533130310267332200071364),(1312,32989040255012),(1313,572010484829143110),(1314,55531511914578),(1315,137453652033693),(1316,9335097462319832735908),(1317,69822679785510),(1318,3837386668333064380454),(1319,1139514621251829917),(1320,1153061706366836926),(1321,9371765740244883914894),(1322,3984965149814021595204),(1323,633901771904139736640146669620),(1324,75566866777478066511241399),(1325,74357940935341591244529847),(1326,9003074085041039228997),(1327,62128917299292),(1328,76473634987712128990462130),(1329,436895898602479645),(1330,62128917282848),(1331,633898146676441616215547707565),(1332,100067437764742),(1333,1148555905367113890),(1334,11878760480),(1335,30240126844950),(1336,508960090515308561),(1337,55531511914516),(1338,855786744276295830),(1339,74357940935341591244529842),(1340,2064633),(1341,1026919676791791668),(1342,314473646348532946167048814636),(1343,1026920776303419446),(1344,243207025671061508),(1345,846779545021554828),(1346,53332488224785),(1347,9003056068993059692581),(1348,67623992074260),(1349,8855247856645999853600),(1350,508963939007643716),(1351,554002134774620228),(1352,140202431103133),(1353,7305658333200229924999),(1354,73753035317191154129543332),(1355,436895897662758932),(1356,436896998315434013),(1357,62128917225501),(1358,6936696433976766767237),(1359,9335097462319832473764),(1360,108307600261140),(1361,69825297104947),(1362,436895898602676292),(1363,609126650398519927660924878935),(1364,9445881522749001547966),(1365,6715317457704702353462),(1366,45633423851542),(1367,8560320698775009263749),(1368,47833453846550),(1369,633901773896676298388889419844),(1370,846764701413179539),(1371,62870525954606529082695816),(1372,62870636653085369849487502),(1373,1031443076219043973),(1374,1144031964371361887),(1375,140204243271867),(1376,594278926303732229409510375560),(1377,2039860),(1378,6198808623640297996320),(1379,7674566190327676371077),(1380,633901773527669405504108732564),(1381,594278926303732231058777817224),(1382,1013428677307326624),(1383,9076897086833086128283),(1384,311992929939422362203222278210),(1385,936835043887792261),(1386,1139529467276443844),(1387,7600914334117495226512),(1388,16711598134),(1389,2039862),(1390,140204175982807),(1391,62129789796369),(1392,1153058410315186389),(1393,9002984003701568995476),(1394,10805035068),(1395,486445941139071012),(1396,9445818464106941358256),(1397,495453140528291910),(1398,4058752127208035762198),(1399,10256777048639016419346),(1400,7674638264415596716168),(1401,572024230469492830),(1402,6936754982421794029713),(1403,631419243840446821342454792354),(1404,1108005919353659590),(1405,9003042551046480740557),(1406,1144046262788087982),(1407,314470321470415540720478142508),(1408,468430992404308006),(1409,77380587354576423546912816),(1410,554003234286264390),(1411,8412525992279229759508),(1412,8412525993378942713876),(1413,9076838540034976899143),(1414,9076843046387410321479),(1415,633901771387387684005333213238),(1416,56631157776406),(1417,77078319285482021289984190),(1418,123709488275639),(1419,846779545021554836),(1420,1108005919353659527),(1421,8855473099851636269140),(1422,56630687973398),(1423,1121513419298078901),(1424,9408884439714182512806),(1425,108308875313160),(1426,508963937061052424),(1427,8781690634858913120422),(1428,56631627538470),(1429,8892371100950437871782),(1430,855780147206471825),(1431,7674638256168252801159),(1432,4685981960860727042096),(1433,1148555360442638399),(1434,544997684566949905),(1435,633901773564598946088650817693),(1436,9445872506202756776100),(1437,9076870068535266418886),(1438,77380661402831871288901794),(1439,6308945987),(1440,9261364533069014925476),(1441,1139548160517644349),(1442,9445881518895878471842),(1443,77380661380311127124476073),(1444,14647138180723541983236),(1445,8855473082259450224692),(1446,1144039658134085701),(1447,62126567981073),(1448,1144039658134380649),(1449,1026920778719633462),(1450,1026937271394050132),(1451,1135039062794510441),(1452,8855464092651978825812),(1453,1080990362527146085),(1454,1153054010859258063),(1455,572013784035156050),(1456,1026919679208005684),(1457,138553766912105),(1458,604179122219459156237796286562),(1459,1148550411634647238),(1460,604179119931864725016485167174),(1461,9408979020803177095330),(1462,7047444454062500708488),(1463,508963939007627272),(1464,382843355748802580),(1465,1153061709319946430),(1466,5152341178370925285344435263357094),(1467,67792919959790646135736381902550482992),(1468,4169459613798752714829),(1469,9261373529272213880982),(1470,9408965480865357799581),(1471,1153060609203863675),(1472,62129588469808),(1473,139102919516317),(1474,968371786755506323),(1475,47832917008403),(1476,1148557009039925461),(1477,53332421550148),(1478,572010485097168925),(1479,572010485097603104),(1480,1153061709319692478),(1481,4501460462632102674469),(1482,45633893752854),(1483,1153060609203863739),(1484,855771900198133895),(1485,887303695062114436),(1486,72845344589573134576918664),(1487,123314344747336099095494722),(1488,69822679752751),(1489,1144034165945630846),(1490,1067415241476603984),(1491,53199119357155448965939336),(1492,53199119357155448965890183),(1493,508960089911697440),(1494,62129588469840),(1495,125358017388685),(1496,77380587606841781669765277),(1497,1139529467276443805),(1498,69827176046639),(1499,8855513642148115513494),(1500,69825296998447),(1501,33853944744784538091667500),(1502,981897982156251301),(1503,15053092659383337893938),(1504,33853944681723146380099628),(1505,1148557009711145198),(1506,140754603188407),(1507,1148557009375387838),(1508,9335079391288017813558),(1509,262474119626695511910847709250),(1510,468430992672219143),(1511,262473817100029646078455365636),(1512,468430992672809039),(1513,1153061709319692471),(1514,3837377684772437008389),(1515,486445941273698372),(1516,119687567288490562035482690),(1517,468429892825489444),(1518,9445872479811256221844),(1519,8523702366),(1520,8523595835),(1521,810717209676251188),(1522,468430992873545735),(1523,12684083232),(1524,9445881522745243000943),(1525,9224227824150620070045),(1526,108312969494662),(1527,74357461157846294518423702),(1528,1026940575633997924),(1529,454892702778163205),(1530,1148518522240155798),(1531,74357461157846294518218887),(1532,9408978949876958543900),(1533,9076766462650871070886),(1534,1148557009711120609),(1535,118761685434439),(1536,58830852235332),(1537,69826370846779),(1538,5719867316400044381368080398434316),(1539,9445881522749001572559),(1540,77380661434358721370620077),(1541,77380144848956864486310063),(1542,8892262985418631422092),(1543,1148557009576927420),(1544,1148557009375166645),(1545,15053047628335000698926),(1546,2150187984959095415146879673450502),(1547,981902380337037398),(1548,1148553160883462334),(1549,2576128491365168170659189658861612),(1550,50583642480708),(1551,76473561164678446676459677),(1552,9335183041156771053688),(1553,17614319707706164455336192668613386246),(1554,495453140528414807),(1555,495453140528439383),(1556,1026940575633998021),(1557,77380661402830224840515750),(1558,77380661402831870282268834),(1559,122408425186410819356295234),(1560,119688342092277903713206338),(1561,12913288357382778961998),(1562,54432000286740),(1563,1324087980348203017),(1564,1080987069898653895),(1565,53332622442513),(1566,74357498235999620187865238),(1567,1080983771162443888),(1568,311992929976338370547801489474),(1569,968389929234120836),(1570,7564011834922329342097),(1571,9445881522748665798861),(1572,8892267488468502978700),(1573,9445881521099734130863),(1574,6493974569610130817159),(1575,468427692862636064),(1576,981901280825409620),(1577,29140413816852),(1578,1787985130246430726),(1579,130307430326404),(1580,9445818463007429746864),(1581,57180980633668),(1582,3837386691975785865248),(1583,468430991464718404),(1584,56628540227631),(1585,463901001544548359),(1586,468430992672694351),(1587,109408386940996),(1588,14462814868921438027822),(1589,7674638256168252850309),(1590,88255422209552704338296836),(1591,9408961004756541432034),(1592,131407277514886),(1593,230282539526695494737429979142),(1594,88859811269309688327757847),(1595,77380661434355418943291554),(1596,9335178535360469500129),(1597,1080956277666709521),(1598,5071211541165059919798140304507026),(1599,1148557009711145135),(1600,756691059463995524),(1601,468429892288561160),(1602,135256373731543),(1603,135254427492562),(1604,135255031472338),(1605,1067410293070250052),(1606,1108004270019068087),(1607,1080989266169765993),(1608,4169450606599229276177),(1609,1121515068900688019),(1610,62129319985231),(1611,126455112474729),(1612,1080956277666685031),(1613,1080990365681393769),(1614,140204242853999),(1615,131952670613609),(1616,92369514045574),(1617,9003074085041173471396),(1618,1121526065091354820),(1619,508963939007438885),(1620,1121527164602982497),(1621,572019281391935567),(1622,33853944744784538091667493),(1623,468429893161099300),(1624,959382730382033028),(1625,55531042127892),(1626,508966138433806372),(1627,436899747497435168),(1628,52232909922324),(1629,77380587593332632860598448),(1630,75566940623003906559590578),(1631,508963939276185677),(1632,8523368657781697724548),(1633,954849442665644116),(1634,1098997070630109317),(1635,1121515068766961797),(1636,53330475188253),(1637,7563885732483294199953),(1638,46732801359901),(1639,77380661375772338494374038),(1640,549493036112338997),(1641,1148538315932745878),(1642,572010484829167645),(1643,140754603090095),(1644,1076464776291549334),(1645,1153061704084750486),(1646,972895727750643848),(1647,74357424381469331744735366),(1648,47834460635158),(1649,123709354033333),(1650,9408911461862038323398),(1651,9408695262138332397718),(1652,8043636202331213807758),(1653,9408924972660920205478),(1654,2576128490155799620174094440783916),(1655,604186074354943536044875022504),(1656,88859885128367218314625047),(1657,72844237712862870622011528),(1658,1139543211976687761),(1659,1040457421293019305),(1660,123709488234641),(1661,1153061709118578919),(1662,69825498636355),(1663,17114521813),(1664,123709554950225),(1665,15089819494550180372486),(1666,46732935602205),(1667,75323526398020),(1668,8523368657784919343254),(1669,47832447107091),(1670,9003042549397011464325),(1671,1139548160517644476),(1672,139102919516314),(1673,119311306784854),(1674,8043712749231630598279),(1675,77380587593330981645754388),(1676,9408979025753060155582),(1677,1148557008301613246),(1678,131956831363177),(1679,13503584176538181550119),(1680,9445854496202495418584),(1681,69823015346208),(1682,72846488539946319787458735),(1683,9445854496203099398360),(1684,9445854496202428293336),(1685,1108004270019068039),(1686,1080994217999245484),(1687,118761685901447),(1688,1108012516356276359),(1689,76473561187228334476247204),(1690,9076770979996205637767),(1691,140752589619357),(1692,71637304344289428509073540),(1693,73753182904656193364926645),(1694,81917643235378),(1695,972895727750643847),(1696,77380587633871624294744226),(1697,1148538315999994054),(1698,3579091739247999860805),(1699,123709488152759),(1700,73752924623204367514050724),(1701,1837537925454880826),(1702,131957436235919),(1703,391858251249369095),(1704,94294077202159563629329497809289752055072775804600324),(1705,19949194611137382822494212),(1706,1639370194458222636),(1707,936844941103202449),(1708,9076770979996205891767),(1709,114905475432480),(1710,468426593351024648),(1711,5354835941248496071078467025813508),(1712,8892344050210917433480),(1713,131956697145449),(1714,9335097462319832539309),(1715,9408884439712303276198),(1716,1153061709319692351),(1717,131951059804241),(1718,465520467316283048902419071030),(1719,76473782561602588541460497),(1720,110016382124033657992216644),(1721,130306356584580),(1722,1130538760830238870),(1723,77078097870491797090189462),(1724,131406002446470),(1725,609136625549358436973200851078),(1726,4990047236500344315675665480597638),(1727,1148557009912512750),(1728,11769500150070453567554),(1729,215421516141055859897210675204),(1730,1153054010859167904),(1731,508963937866604583),(1732,116561924366501),(1733,138003206561942),(1734,1139534415213011140),(1735,2292184663457042605729569818902594),(1736,8523368657781697699972),(1737,127008090284179),(1738,69826371084375),(1739,1013394588621217934),(1740,572017629976780822),(1741,2576128491667288936085707345477676),(1742,544991085618315332),(1743,1013429776952729733),(1744,140204712927415),(1745,77380587633871627583324333),(1746,124808865546388),(1747,53332622811168),(1748,1035920832222511120),(1749,1116979029250982008),(1750,30830043577577798159613956),(1751,16912818230),(1752,12876304794493026664514),(1753,2150165702038314504837535380291612),(1754,262463237744553761983627837444),(1755,1747451633954234372),(1756,138548129570897),(1757,1319590975911280644),(1758,32038674285319895036256262),(1759,140204713124078),(1760,508967238012510256),(1761,136905774579814),(1762,1008926177124515936),(1763,1157565308946219104),(1764,468427693399597124),(1765,1067448230181314708),(1766,71939646596761015184359593),(1767,116010960257179),(1768,8486475169637231411334),(1769,65289927286972264288927876),(1770,247607957346947703477347958790),(1771,36573990994972750910038069),(1772,69824827506767),(1774,103915929854108),(1775,454896551270432813),(1776,8560329705974398263431),(1777,19949194611138482535448580),(1778,119687567288493311217205314),(1779,13503521126143398363185),(1780,1067476821242126496),(1781,2150158272886700103058918511525892),(1782,73753182904656193365115084),(1783,117661570228361),(1784,109414628261968),(1785,1148550411634647206),(1786,9076870068535266394247),(1787,77078245480468785201938582),(1788,1324119320187691014),(1789,609138438938087858917432672390),(1790,10805313564),(1791,1071984270166507591),(1792,628950013518160410181985607806),(1793,1031443076219117701),(1794,423386199232012307),(1795,1652879341253935148),(1796,981894132925939847),(1797,9371842305837535330439),(1798,896278455032389712),(1799,972863841108107399),(1800,572008833883758630),(1801,9261364533069216522436),(1802,1139529467410686085),(1803,10884056418588134064165),(1804,55528894382125),(1805,2150185499406429583244293052882950),(1806,1315079681447600149),(1807,1139548160517775548),(1808,4685981958661636546622),(1809,76473782561670205083631636),(1810,2292174759936580771259925106393116),(1811,51683154124870),(1812,1153061709118554327),(1813,1842030525804879918),(1814,572013783833829438),(1815,11878776864),(1816,14497276102),(1817,90713736257586),(1818,391858252256043027),(1820,55531176370196),(1821,9335097462319832662180),(1822,495453140528382039),(1823,270245118056210477),(1824,2292182188181463838263381710028846),(1825,7268863929742976516229),(1826,12684083248),(1827,126457663250575),(1828,1013428127954239648),(1829,1002768005627685544232784904196),(1830,1643872141999194156),(1831,468427692728123400),(1832,3837377684776531107872),(1833,1233526176129763567254474731173629774291710594338555401998110637998084),(1834,8523726907),(1835,4685981958661636603942),(1836,9482765963555997745204),(1837,62126568210477),(1838,4169459613797343174701),(1839,508967238012370989),(1840,631425893043252265332840988768),(1841,468429891953074246),(1842,436895898468458528),(1843,9482765964655509372982),(1844,1148557008704381103),(1845,119989097627488584571437060),(1846,1819524075560099884),(1847,38387564232378275183771710),(1848,9003096605238333579460),(1849,468418346275217413),(1850,76473302878739515617616004),(1851,572019281995743291),(1852,14610298722576773791788),(1853,76471790025011701868167220),(1854,981897982156111924),(1855,14905446627756328017964),(1856,17614218290707897049534109230584750124),(1857,2150165700527083429826656962060294),(1858,140754602672239),(1859,138553096519884),(1860,1035947774888738918),(1861,1148557008502694045),(1862,391858251249393671),(1863,123615875171906914477318165),(1864,9003096601389706879145),(1865,1085493417432424617),(1866,1576329145255452749),(1867,77380661150559917908492368),(1868,981897982156013702),(1870,77380661434357068613460130),(1871,1148522920823586978),(1872,633902378470181047936262316180),(1873,2064567),(1874,2064565),(1875,247607957420766206619247853574),(1877,1819512527668027438),(1878,631425893449103168896312295574),(1879,42374274419456665211602543389333921896),(1880,1405091243349820229056969644930262127553454084),(1881,906210194089666828644727259214),(1883,756690505815466037),(1884,42374274382318464033032125741196443700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x346c5288a91187d 0x21b42fc823506c6 0x1cdc3688337067e 0x1a443608ea10a72) (w 0x158c1908e32987f 0x398461f88350f16 0x37f472987571b8e 0x35c3f287170e56)) (q (w 0x3a3c74682a901ba 0x1d7445a85470f0a 0x141f586c1080e 0x125c019838b01a2) (w 0x3ac2203c4770932 0x233424b8033000a 0x103c24c88b301ba 0x3802395c40708ee))) (q (q (w 0x1a443ab895f0bda 0x1cac4978a45127a 0x233445980dd1076 0x126424b8033080e) (w 0x103c1f58477000a 0x103e16a89fc880f 0x2f1437f82f51121 0x65c0ce87f48e57)) (q (w 0x62c297845b0eaf 0x1f345278a9c8ebb 0xa144bb82f5107e 0x7c20280108f0b) (w 0x4f40a08785008e 0x280422080d105aa 0xd840c181870df6 0x1a9c36082d5021e)))) (q (q (q (w 0x1d743fac0dd0a16 0x262c395840f01ba 0x22d62fa86d68ebb 0x24a44158a09149e) (w 0xd7e1af8dc710b2 0x36844bbc2f5110d 0xfae20383eb0eba 0x101c1f582f5112d)) (q (w 0x101e0158b6e87d7 0x20723aec1971039 0x1d2c1434c3f85f2 0xd8c04882af068e) (w 0xa343fd84330c0a 0xa4431e82350512 0x224409f89df1ade 0x372c17c883f10fa))) (q (q (w 0x304436c81750bba 0x1b0419e80ef032e 0xd1c6a8474b8d2a 0x1bfc74e8c109bb7) (w 0x3a943a58c3e9823 0x14042878005173e 0x1d2e17983eb0a42 0x1dc424d8e730171)) (q (w 0x1efc3e087c30e76 0x310428d8409081a 0x141f584e708ee 0x221a05cc74b13fa) (w 0x12541ec473b85f2 0x7c00c87cc8ee3 0x22443828d850f83 0xe5438d872d1abe))))) (q (q (q (q (w 0x4f40a087711386 0x109c211883f0502 0x338407f810101fa 0x3bc39d82f90856) (w 0xfac05c8c3f1bfa 0x2e64fe80050e96 0x304438089af199d 0x3f417c883f112a)) (q (w 0x10ac39d819f0972 0x11dc05c85051882 0x143a583eb09ce 0x1a640e887308173) (w 0x2e617980b88e97 0xddc32183470661 0x29a198c293169e 0x5ec5278771852e))) (q (q (w 0x30fe03d817302f2 0x15041588ddb170d 0x33ec1ce88a70e3a 0x226c4568be30dfe) (w 0x11dc24d88b10d82 0xd1471780a69abf 0x23c136818702ce 0x4346af83310ffa)) (q (w 0x3b4412804700de 0x148c29080d101ca 0x1e3427384ff0f4a 0x65c44d850f173e) (w 0x2e443d8501103e 0x10044534ddb87d6 0x2f8c6af86ff19f6 0x1cf43fe8331115a)))) (q (q (q (w 0x4344128027187e 0x1b044218123020e 0x13fc3d285230a42 0x143c5cf878d09ce) (w 0x140440f81971136 0x376c1f588b110f6 0x29a091c0b91146 0x138c0994e018122)) (q (w 0x12b424880751c5f 0x140440f81970d5e 0x228c6ed83eb10f6 0x229a71bc1230172) (w 0x125439e80310f92 0x2f8c6af86ff19f6 0x143c3d286c1115a 0x22c427384ff1136))) (q (q (w 0x4f471b8825008e 0x376c0cb81230502 0xfac280881f1086 0x8d239ec0b91146) (w 0x61c1b18a4f15ea 0x1cf419887fd011e 0x4fc09e8e37104a 0x65c6ed81230502)) (q (w 0x148c5cf881f0f1a 0x228c28785010a42 0x22c4421889b07d6 0x3f466d41238172) (w 0x11dc73488a7163a 0x293c75043318e02 0x139c620473d8e02 0x3ae452b45058a0a)))))) (q (q (q (q (q (w 0x316c1c5839314f6 0x147c44d881f0a0a 0xfac4588701033e 0x2c22282c0b90246) (w 0x27343c6c0d10d22 0xcc42828a4f0e7a 0x210c4588123033e 0xbd443d41238172)) (q (w 0x2e409189f88663 0xa6414f82348173 0x141617a88bc8247 0x1c745c381390185) (w 0x3a3c164849b006a 0x1d5423b8e8d0552 0x1bfc67d88c08273 0x1b045fc88c70802))) (q (q (w 0x211c5278d6c8eab 0x35bc48287fe94af 0x22fc25c869101fa 0x213c46084010782) (w 0x65c360875514ae 0x11c23b88cb1042 0xc0c13783548783 0xa4c5a783770c82)) (q (w 0x65c3fa875a8607 0x4e40688d030782 0x143c5cf84ff0f4a 0x2e428084e70076) (w 0x1e9409c8a0107d6 0xec2878b9f09fe 0xfac27380b90a02 0x1d561918d508803)))) (q (q (q (w 0xab446082c70a82 0xe7437f871d19f6 0x126c01d8bf9118e 0xb1a3fac8cb0d82) (w 0x150438e82ad0eaa 0xd523aac49b073a 0xc841b882c70556 0x1d546c7860b07ee)) (q (w 0x1abc23b84ad0922 0xfac273803b0f4a 0x8d21fbc87d00ee 0x5d40408755827e) (w 0x213c584ca4f02f2 0x65c42383f71182 0xc0c3ff86c11042 0x232c23b84010fea))) (q (q (w 0x4e429085230f22 0x143c5cf84ff0f4a 0x139c05c85010076 0xa7405343f787d6) (w 0x4fc0b38363046a 0x4340478181030e 0xfdc07280ed0fde 0x1fd418187ff00ee)) (q (w 0x1e44291852108ee 0x20840cb88470802 0x13fc3d2813910fa 0x140401d850f173e) (w 0xfde05c83eb09ce 0xf0407280ed0fdd 0x4e441083f7008e 0x143c5cf84ff0f4a))))) (q (q (q (q (w 0x139c05c85010076 0x6fc3c243c187d6 0x61c37d8303027a 0x43c1b0872b0502) (w 0x1b04353883f0eba 0x1e44291852105ea 0x1e9409c83c10eb6 0xec2878b9f09fe)) (q (w 0xfac27380b90a02 0x23c18187fa837f 0xd8437f81871122 0x1d743e68109178a) (w 0x6fc07280ed05ea 0x1e4429185210eb6 0x13fc3d281390782 0x139c01d850f173e))) (q (q (w 0x280405c83eb0a02 0x13fc5cf87a50272 0xfac273850f0a02 0x221a0dfc03b0172) (w 0xf060df83038a0a 0x10343e38d030935 0xfde2738c410a36 0x169c3de81390f6d)) (q (w 0x11dc74684e707ee 0xaa4666803b0803 0x2e41f581bf0782 0xf0628f8dfc837f) (w 0xa443ea8d550c79 0x153471287b90862 0x103458783930a0e 0x230228dc8cb09ce)))) (q (q (q (w 0x3441dc873d1cd2 0x111428d849b07b2 0x211c46587010a72 0xf0401d851f08ee) (w 0x1d6a1e0c3eb037e 0x28040df83c11b42 0x146e0cf81be8783 0x1cae44a8da110f9)) (q (w 0x2c3c53f86911d5d 0xbd442388cb0e02 0x53c28d88f90e56 0x2e415f84770782) (w 0x15cc33543c1837e 0x147c20083ea8a37 0xf0416a8005037e 0x152c0e341bf8172))) (q (q (w 0x1c5c3d887610cd6 0x54c19780c30e4e 0xb1c24d8035064e 0x140df80dd13b6) (w 0xf0416a8e8d0552 0xfac27384770172 0xd741ab82348173 0x54e67b89488187)) (q (w 0x2e40dfc2f9112d 0xcbe17a88cc864f 0xf0605c8357912e 0x4e42b9c2f91165) (w 0x140427f8b9f1bca 0x225c1f584e70a1e 0x4e61e080b911ee 0x22cc1548ccd0801))))))) (q (q (q (q (q (q (w 0x23dc1e08139064e 0x274205cc3eb0172 0x37c540413980a2 0xf061c98832864f) (w 0x125a1f5c43d0de1 0x19aa200c4771a8a 0x1e16393854b060e 0x20cc1d983c11845)) (q (w 0x2fcc3c243c188ee 0x1e1624d82c9058e 0x1ede43e82f310f5 0x1ee644a82f91161) (w 0xd8c3fd809119d1 0x4f40a082351ade 0x5d46e58891027e 0xcf407786d90dfe))) (q (q (w 0x21ec3ae869513e2 0x1f56360883f103a 0x229a3fac7930935 0x155c2a085dd166e) (w 0x12546a980310aaa 0x1cdc58388430076 0x1444568be30dfe 0xbe407f8477096a)) (q (w 0x14044fe87b90faa 0x2e44b680fd0802 0x7ac04a80649067 0x2c1e6e586d883d7) (w 0xec24a84071aa5 0x3fc23b84b500a2 0x25b4200850113fa 0x12d401d88330fea)))) (q (q (q (w 0x27f407f84f908ee 0x101e05c896d0802 0x64011801f0049 0x20ce17c881e8feb) (w 0x3f43dc87d5080e 0x2e4200850112da 0x1ee60c98a70880f 0x12d43eac051064d)) (q (w 0x101a587c47714e3 0x12d402884010782 0x2e423b803b12da 0x2fe609e8280880f) (w 0x3ab24eec28913b9 0x271c52288890bda 0x1c040cf8cdb066a 0x351641f88950d2a))) (q (q (w 0x3546380870512b9 0x25b407e82f91a89 0x2e420384770e76 0x354e4f084b49a8b) (w 0x1a442fd85670a8a 0x125c1c58a7b039a 0x2d14458887b08ee 0x67c66d89e10d46)) (q (w 0x1c044b680fd096a 0x351442188a31162 0x351605c840708ee 0x26bc0cf8c11199d) (w 0xbe441f88950e02 0x101c39d896d01fa 0x1e4c741473b8172 0x13f627e84770766))))) (q (q (q (q (w 0x1bd439e878d1a81 0x278427e86a3103e 0x4040cf8cdb096a 0x25b407e89fd01fe) (w 0x228c45886c10e02 0xec6a2873b1086 0x1cee20380b908ee 0x2b7a3c6c4070605)) (q (w 0x33ac23989290c0a 0x1dc10389231012 0x138c09983b90426 0x1abc256849101a2) (w 0x33346fe83b1110e 0x1c9c5df49af8552 0x1e4c01a83b909d6 0x126424d89db0f0a))) (q (q (w 0x1e3415480ff135e 0x25b407e84b500a2 0x101c05c847711ae 0x1a444e6478d8e76) (w 0x1be467b8946935f 0x33de66d873c8df3 0x33da6a2ce690e79 0x225440e8cf78e02)) (q (w 0x19f457b4d55907e 0x2bde11a8037109e 0x186c68f834b146d 0x4fc55b8af69abf) (w 0x1dc09985310502 0x21d46a88adf102a 0x187414f8654956f 0x119c7434af78b72)))) (q (q (q (w 0x257456f881508c2 0xa046e5814115ee 0x21d466d8b450a72 0x251c6af8ab70d46) (w 0x3f41d883b90766 0x1dfc1a38a36956f 0x2b7c0ca4af783d2 0xc843f5834506e2)) (q (w 0x1a8c7508cfb0dea 0x8400b801d10c2 0xee41d98d5f19ee 0x1f9455b86c10e02) (w 0x37c38d87591a06 0x355406b803b00a2 0x1f546fe80d101fa 0x25b43c68477096a))) (q (q (w 0x101c39d80dd0172 0x6541308374956f 0x8dc56f8a3715ee 0x1bd45a28835068a) (w 0x20bc6af86a319f6 0x1c041dc83b319b6 0x2adc41c881b0d82 0x1d643b687d51bfa)) (q (w 0x340c38d87230fca 0xec06b80dd01be 0x11dc25a805101fa 0x1cec3c680b912da) (w 0xcac63947d5880e 0x355600f8e98956f 0x232a395c72b0f19 0xc844d746f98df2)))))) (q (q (q (q (q (w 0x1be401d8c731792 0x1441d883b90726 0x1cac23b849b0932 0x1e3405c896d096a) (w 0x1cec23b87d5080e 0xd41948568880f 0x3fc4ed82c70f0a 0x126424d84070552)) (q (w 0x25b425a80510faa 0x2e423b873b0076 0x15a6280883a880f 0xec41dc81531699) (w 0x6fe20381be82a7 0x14447b83c10801 0x22cc4b68477096a 0xf0605c8407037e))) (q (q (w 0x17742f6863d12bd 0x1a442da85450abe 0x10061c583d3169a 0x1be61a5828d06e9) (w 0x19ac0d58e1915ee 0xf8422883ef09d6 0xaa456f819500d2 0x1cee58b82348e57)) (q (w 0x2bdc12f8785949e 0x17d42f6893d1c32 0x21e444b870b166e 0x257a3c6c9490552) (w 0x100424b878d0e56 0x357c1e0892f12ca 0x65c1dc83b31292 0x37441d80d1112e)))) (q (q (q (w 0x1cb468187e50e46 0x37c38d876d0eb2 0x25b423b84b500a2 0x22cc06b88f70172) (w 0x25b45878407037e 0x2e420381bf1166 0x6f471d89648783 0x23342da854513b6)) (q (w 0xee40a98b4d1292 0x12d41e0849b0716 0x101c44b81bf1166 0x7a205cc4770172) (w 0x342c5c3815384ce 0x1b841a9851a837f 0x24d21e0c2e105c6 0x2fe2200c8ab0e4e))) (q (q (w 0x3542004407820e 0x17742ab40d581b6 0x13f41488e2481b7 0x1f941cd8617092e) (w 0x1dd43be871b0eee 0xabc02981e90eda 0xb84172857504d6 0x100623b84b91b32)) (q (w 0x145c28a851110fe 0x13f605c834d170e 0xe5424d802b07b9 0x1cae0cf84068a37) (w 0x15323acc3951bd5 0x125c1ec80d50812 0x21fc23b87590936 0x2e428885170a2a))))) (q (q (q (q (w 0x2e1c27e84b30202 0x13f605c89fd069a 0x185c24d84511ce5 0x1df438d87e50736) (w 0x9ac0f4876d0eea 0x384435c842d0aea 0xd344e480ff0dd6 0x25b423b84b500a2)) (q (w 0x13f44fe839b8172 0x8e41bb44fd90fe 0x1f563ac849a8f1b 0x1002455c37b0eb1) (w 0xec28b85150a22 0x100605c834d170e 0x1b9a49ac40907b1 0x8420349af8c1e))) (q (q (w 0x13f617c84fc95ef 0xeec25c804907b9 0x2c5e22c87fe961f 0x146c24d80d51b05) (w 0xd345c384770eb2 0x100425981010172 0x87e0d7821e81ab 0x352200c4fd13f1)) (q (w 0x10041cd85150a2e 0x35605c84fd1136 0x10060f681f114ad 0x2cdc27ec64708e5) (w 0x399c46385390b72 0x38924fcc8bd108e 0x1a420089f90526 0xf8439683b11182)))) (q (q (q (w 0x1c6c25c8b1d1196 0x37c19384091042 0x4406880d701ba 0x35423b8b0f0936) (w 0x22f40cf803b0a2a 0x125c05c82f50a22 0x91416249f988ee 0x1c2c22f853894af)) (q (w 0x1a43e08c7b1793 0x1024396889507c2 0x4438d885b080a 0xa040a08b0f1a06) (w 0x37406f881d080e 0x126c24b80d101ae 0x21f4443810f033e 0x11dc4fc887f107e))) (q (q (w 0x145c28a851101aa 0x29d411a40118172 0x18fc22e44078186 0x1240c686e307be) (w 0x90c25c815f06de 0x1e4c09d82450472 0xab415581c70eb2 0x11dc1958ccd0596)) (q (w 0x1eb424a851101aa 0x1da43d087530efa 0x145c28a840d07de 0xe4c1ca837b0172) (w 0x90e749823482bf 0x145c0afc15f0a99 0x441bd8515081a 0x231a204c0b90a22)))))))) (q (q (q (q (q (q (q (w 0x1142b1807b162e 0x12403a81d307be 0x29fc02384b90fde 0x145423b87590f26) (w 0x441bd838b0a2e 0x374410872b01ae 0x10244c580d101aa 0x2e428888bd1196)) (q (w 0x18fa204c2f5108e 0x293c583445d8c1e 0x1a14177835d0186 0x57a3d6c67d0ce2) (w 0x145c28a8511081a 0x5e20afc37b0172 0x2b4c03d8091149e 0x1c2c44884590ff6))) (q (q (w 0x1241ef84450a72 0x1e4c02384b90f9a 0x37440e872b0eb2 0x57c24c80d101ae) (w 0x20fc443819f112a 0x145c008837b0812 0x2e423b85110a2a 0x37c09c401181aa)) (q (w 0x25b424d84b501ae 0x4406a84770076 0xab42198bbe8273 0x1ae463989d10652) (w 0x11dc4a887b3069e 0x2f84028840d06f6 0x57e1dc8393072a 0x384a204c37b156d)))) (q (q (q (w 0x13d42de85ed0d22 0x102602884088f27 0x57a3d9c2450c85 0x11dc25a80b90812) (w 0x57e06a801112da 0xca415681c70591 0x2e7c63989d10ed2 0x12541bd80d502be)) (q (w 0xe4c1ca896d00a2 0x11dc25a80b91bb2 0x25b209cc1390022 0x11dc24c801114e2) (w 0x71a008c0d50272 0x375c6ef41398482 0x1ddc42d866b035e 0x1dd413386e106a2))) (q (q (w 0xf0417182e10eda 0xaa423b84b30772 0x57e28b82d5000a 0x1c9c3ac893507dd) (w 0x57c25c851b01fe 0xb5400284771d1a 0x145c28a80d50022 0x37e4375415f8172)) (q (w 0x141cd42ad946e 0x87a1cdc01105aa 0xe541c987590e4e 0x57e0af839a843f) (w 0x2e428a85170eb1 0xb540028e8d092e 0x11dc0af849901ae 0x26921cdc0d50022))))) (q (q (q (q (w 0x125c24c839b12aa 0x11dc74682a902be 0x35405c82d5000a 0xbe445440118022) (w 0x280a05cc011111a 0x11dc2e9866b0552 0x4600880b90ba2 0x164a05cc2a91189)) (q (w 0x2bf42c740d59af6 0xac0198b6e82bf 0xf060e68a9e8737 0x1026083810d11e1) (w 0x234228dc6210b1d 0x2df23e0c46108ce 0x2a124a8c23514d6 0x105c29c49558326))) (q (q (w 0x27e6288896c9317 0x13d2538c06d1751 0x181c5824a858e16 0x17b42de8560953f) (w 0x2c162fd8234956f 0x1fba583c275030d 0xccc4a84b17820e 0x1d403787e692a3)) (q (w 0x2ea608387de96fb 0x14ea5dfcd730ac1 0x2fe647386d1082e 0x31ce37386050b1d) (w 0x15942b080411ae5 0x31ee12f82348083 0x612538c29d14e1 0xa5c04880a702d6)))) (q (q (q (w 0x182c0f185789abf 0x35ce0d487fc9adb 0x36b26bdc01303b9 0x444e24d839b0e) (w 0x376e54888d09baf 0x1bea6efce430755 0xa0c5274deb8c5e 0x38960e983aa9bf3)) (q (w 0x12d2616cc2d1689 0x319a71bc3bf0a2e 0x1a8c5fe4e3b888a 0xdc28d4e438c52) (w 0x19f43628e53846a 0x126c16085549cc3 0xa3422e4e738cd6 0x3a0e0808dac88bb))) (q (q (w 0x21aa74cc60508e5 0x18a41e64e9b8772 0x61c6a686fa9d3b 0x3a9655085649d43) (w 0x2c5a754c03516e1 0x37245cf4b17821a 0x176424d8ead9a06 0x15ea757c4770726)) (q (w 0xb8a758c3dd0096 0x4343f54eb583be 0x29d61ad8a749d73 0x14e40a0845f11a1) (w 0x6946c288710502 0x3af600889609d77 0x232275fc35d05dd 0xbf475e4ec1821e)))))) (q (q (q (q (q (w 0x3b0e3b78de49d7b 0x3a62762c1e51b69 0x64c61d4e998762 0x145435c8af29877) (w 0x40407f849b0eb2 0x38de23b8e37163a 0x2d3a763c67d0781 0x3f41704ec98326)) (q (w 0xd346eb8ecb8552 0x2ba766c011140a 0xa2414988130126 0x14c40a088d106de) (w 0x2f6c09982810586 0x126c2a680d1080a 0x67c43888ef148a 0x14c60a783931256))) (q (q (w 0x375c23b85170a2a 0x256c7668a05069a 0x3af438089630e16 0x2912767c0111256) (w 0x1ae40a785310b4e 0x38e468187bd1392 0x11dc767896d0202 0x28141a68dd711de)) (q (w 0x258c385895b1d9a 0x444958ebd0e02 0x1bc39588f08a63 0x21c429880750256) (w 0x20da298c0111256 0x11dc1c9853111f2 0x375a298c0111bae 0x24d424b472b8e32)))) (q (q (q (w 0x12cc681875907de 0x145c23b872b0202 0x1cae6eb80d70a2a 0x126c24c838d0a99) (w 0x145c23b872b11f3 0xd34156472b8a2a 0x40406f871b0eda 0x259c6eb896d01fe)) (q (w 0x1b3c6ef42ad88ee 0x1042b08a490aca 0x16d415689db037a 0x1cac4b389450a8a) (w 0x375c23b8491029e 0x1c044b1819f11de 0x24e4348892b140a 0x10675e80110a62))) (q (q (w 0x104298cccd106d 0x446eb8a050552 0x1dc61d88128083 0x11dc7578a449bbf) (w 0x375c0088eaf91de 0x3b3e07e896c9d9b 0x125a768cddf0266 0x143c23b87591d5a)) (q (w 0x11dc2ec80d70a16 0x1dbc0df4ead9bae 0xe343ac8b1d1bca 0x23bc23b85d91386) (w 0x1d66285850f0022 0x1d6408080ff0fa9 0x23bc287850b1d5a 0x4ca3acc01108ee))))) (q (q (q (q (w 0x377e07e87d59bbe 0x20dc0cb80d11da1 0x4423b8dd714c6 0xb2419481c69d5b) (w 0x1c5c3b08ed1858e 0x3fc4e18ed3872a 0x1d64756896d0202 0x10428f84e31d9a)) (q (w 0xaa425688ef0922 0x1066eb8011140a 0x1d6614e82970469 0xfda756c7630e59) (w 0x375c23b8a450b4e 0x1ef41f2801111de 0x232415485d91a06 0x375c23b80dd05ea))) (q (q (w 0x11dc659801111de 0x14e422283d887ef 0x37441b81a50726 0xfdc65984b30022) (w 0x1046eb84771256 0x3abc46443f78022 0x3af42888963178a 0x3abe6eb80110082)) (q (w 0x36d61a3834b1b69 0x25b41fbceaf07ed 0xbd415688c89d5f 0x441fb88ef12c6) (w 0x3f44388cf69d9b 0x20dc7668ed5834a 0x3af46eb80d101ba 0x38e475780111256)))) (q (q (q (w 0x32461498c909d9b 0x147c24884e30fa9 0x39fe1a38e7e8fab 0x1a8c31583631551) (w 0x34407e87d49daf 0x20dc0cb8011095a 0x1f560088dd701ba 0x38e276cc0111409)) (q (w 0xfdc7668eaf0faa 0x17e41b186bc87ef 0x1cdc368873d187e 0x1b0434880ed0a72) (w 0x21c4204853100ea 0x258c76082a91256 0x24e47608719033e 0x293c4e646bd9256))) (q (q (w 0x258c0cf8cdb0a62 0x1af476c82a90e32 0x1a4402088711bae 0x24ac75e83f71272) (w 0x119461045318022 0x258a35ecbc9150a 0x37441b8ed50e56 0x24ac76c88ef01a2)) (q (w 0x442988dd71d7a 0x1cac769849a8e57 0x3b64154810101fe 0x23bc6eb84770a62) (w 0x2ada298c01107ee 0x1cae3488a850cfa 0x2a1432e86c50245 0x21c42de85ed0d7a))))))) (q (q (q (q (q (q (w 0x3b6447782ac8d7b 0x5e2156c0110a62 0x6f475247378642 0x25144ed85450b6a) (w 0x23bc23b873d9c6e 0x3af400889390d22 0xab439e47d59bae 0x23bc23b86bd12b6)) (q (w 0x3b64348892b033e 0x1046eb83f71272 0x333a156c0111d7a 0x1b044e686d104b2) (w 0x67c35e82ad12c6 0x10443885311d9e 0x3af41fb89390d22 0x376a156c0111256))) (q (q (w 0x1bd437b86790c5e 0x1b542fc8a4f06c6 0x1b0434888710da2 0x8d42fd89c68a63) (w 0x1a4466d8a75149e 0x298c29888368d7b 0x375c23b851112c6 0xfdc49c80411d7a)) (q (w 0x2722298c2ad0022 0x308627a873d8d6e 0x12b424880d11c5d 0x298c41b81970a3e) (w 0x204c03b80fd08ee 0x27e4610895b1d92 0x3af402083f71272 0xd346eb82ad0a62)))) (q (q (q (w 0x256c3ea80111db2 0x24e40208ebd1842 0x3b64008853107ee 0x293c0918c0a8fab) (w 0x48c62c4c21866e 0x16f42f68c210ada 0x258c76786bc8adb 0x298c41b81970faa)) (q (w 0x3af46eb84770a62 0xfdc49c804110e2 0x8d2020c2ad0022 0xbbc34282b90a36) (w 0x2ef2156c6ab0186 0x1e4c361845f08ca 0xfde542872b11ba 0x1bb2298c2fd0081))) (q (q (w 0x3b461f46bd95fe 0x1cae03b8847162e 0x1f560de838b0e61 0x2aca5dec4510a99) (w 0xe4c2a08e730d6e 0x1b52610c4771567 0x4f463e4c59949e 0x2adc4364c7d8196)) (q (w 0x385c0f44dd7836a 0x18b42208a529bb7 0x18cc1418cd89c2f 0x290c1dd8c229c5f) (w 0x39ce1c98477085e 0x38ba752c2f710f9 0x35e413f4e179c2e 0x38be04a82349af3))))) (q (q (q (q (w 0x159252ec5dd14b9 0x39d6348855f1cea 0x3abe49c85a912b5 0x34ca75ec05f0b25) (w 0x17b40ee4d338d22 0x3b06315858e83bb 0x8d20afc15f0b25 0xae4173897919b2)) (q (w 0x24dc2d0893085cf 0x270c3ea89da99b3 0x8d401b8ec08fab 0x16ac0084ec18d46) (w 0x187430f8ba29d9b 0x3b4e2fa82349d9f 0x3b5c2fa835b0469 0x19520d8c1b10f52))) (q (q (w 0x2bc276ac5f50496 0x2244684af18536 0x3b660ba81790282 0x19cc337814709ed) (w 0x2fae5f582349db7 0x293c19f862518ed 0x33bc128856098ef 0x271c6258a4e9dbb)) (q (w 0x312e2f686910d82 0x158276fc01303b5 0x3a62124ccef0492 0xd6c74f4ee183be) (w 0x3b8e0ef84729d3f 0x34862db84e11a41 0x211c4668c4b1041 0x30862cf8c209dcb)))) (q (q (q (w 0x108c36a86c31aa9 0x225c4fc81011846 0x1c1c3458a070362 0xe4c43f883f111a) (w 0x6c617b887d08ee 0x27e40808dad1445 0x31fc06f80d7112e 0x6c4527849b04be)) (q (w 0x21fc41f856b0d3e 0x298c40e82a90726 0x6c617b887d08ee 0x3082559c59f1565) (w 0x6c44454c218d16 0x222a0d8c7071842 0x6c44438d211566 0x21ec383868b08ee))) (q (q (w 0x6c438f88888363 0x2ace08781328363 0x224a610c5b11945 0x96c0b841b18362) (w 0x2fbe0618bee9847 0x298e4948a631069 0x3aaa173c0c305cd 0x1b145824c7f8e46)) (q (w 0x17ec0618bea960b 0x17e43684beb8db2 0x348670b8ca89947 0x27aa70bc40b056d) (w 0xa0c6a04ee78556 0x1b0434e8d7f086a 0x10d6345883f112e 0x1b5a6bfc41711cd)))))) (q (q (q (q (q (w 0x2c1652786d5160a 0x1b42774c30f0681 0x17fc36b4d7f9afe 0x3afa775ca4f046a) (w 0xeac73a4ebf83ea 0x1902776c0151ceb 0x4c46904eef8dc6 0x222469482f7024a)) (q (w 0x1b744438e391de3 0x34a471c88889de7 0x10d43458ef309c2 0x222c71b8ea49de7) (w 0x224443f888d1de6 0x39cc7784e37886a 0x21fc44686dd110e 0x138469b4ea59122))) (q (q (w 0x20743458ea51de3 0x3bc44434ea581ba 0x2074752888b16be 0x11dc21a8e3701ba) (w 0x348407e89f8886b 0x221c44b875d05ee 0x38de1468eaa9a43 0x2d7c4448d211115)) (q (w 0x225c4438cd51ce6 0x1bf4446887f1122 0x21ec23b84350e12 0x18ac4df41b18362) (w 0x43c5db89c0886b 0xb9c5f74b5f86c2 0x2a760768a9c85cf 0x3afa5dbc1b11125)))) (q (q (q (w 0x13cc2474bef8d56 0x6946a240cd819a 0x2541428dfa891f 0xf45cd44f38132) (w 0x330e0788cc29737 0x385250fc4d5143d 0x43c58b4cd589a2 0x34863468d28962f)) (q (w 0x32fa603c701180d 0x1a645d84cbf8b52 0x32ee3858cba9763 0x375a55bc691156d) (w 0x1a446514d298376 0xdfe1bf8a3a9a8b 0x2cc251dc23f1781 0x1aa461e4b318b42))) (q (q (w 0x274601d89d09783 0x164261ec03b1bc5 0x1bfc63b45918d16 0x2c163488b0498ef) (w 0x33da68ac01b1a29 0x17347204cf78336 0x312e37f8c4a9baf 0xa02279c27d09e5)) (q (w 0x78c5264281832e 0x6fe00381be949b 0x25326f1c3511805 0x7bc200437d86fa) (w 0x1cae0cc872a8803 0x29f24a6c69117d5 0xdec5bb4a7d97be 0x1eb633b87ac96ef))))) (q (q (q (q (w 0x87a5f5c017187d 0x2ec407d421f86f6 0xdee3488d2881f7 0x29c25d8c59f184d) (w 0xfec68a4a718332 0x2bde0728af6984f 0x1caa1becbdf06f9 0x293c4a6472b821e)) (q (w 0x2dde5c08b76929b 0x2faa3d6c1bb0f59 0x39a46a04b818332 0xd6c4e54beb96e6) (w 0x10dc2c649cb86c6 0x345670b8640987f 0x6c2694cdbb0389 0x1b1476941b185f6))) (q (q (w 0x36ee52786d50dae 0x1cc26fdc2fd0361 0x31f2550c4771542 0x1a041774c7d8282) (w 0xbd45db4e158cea 0x8d45278c089c2f 0x302637f8a7519b6 0x1b6266dccd71b75)) (q (w 0x17b455b8e418cfa 0x2a844a285a312b6 0xb1c1648321037a 0x1a44154894f0082) (w 0x5d2550cdfb1272 0xcdc53a840901da 0x1a8c1e08c7d1d82 0x1a440cb88710a8a)))) (q (q (q (w 0x38e45504e698d82 0x385c4648bb7115e 0x384c36c4aa19bf6 0x2cb42034bb78716) (w 0xbe444944078186 0x186a550cdfb1542 0x5040c14e079c0e 0x385e1168c1e9c27)) (q (w 0x37aa0d8c1b11125 0x9ec6f94deb86c6 0x39ce03881329c73 0x15142d9862918dd) (w 0x3afe06e88209d4b 0x294a778c0dd105d 0x67c29b4b07960e 0x349e3838d269de7))) (q (q (w 0x26ce345869d1365 0x3bd6148828d0865 0x377e2888ddf13f1 0x24e42cf8cfb1289) (w 0x258c36086ff137a 0x10406881971bbe 0x138c495894f0362 0x37441b8491095a)) (q (w 0x3bde4e28dfb1542 0x65c7348ddf12c5 0x24ac2cc80d105ea 0x24e424884ad09c6) (w 0x256c2d189450b52 0x253c0d880411dee 0x2a8445780dd106e 0x3aea6efc9ab1bf6))))))))) (q (q (q (q (q (q (q (q (w 0x39a63858ef3024a 0x176475dcdad1495 0xf043c28ef784be 0x168c49c89450a8a) (w 0x11dc734895b0b52 0x166443888ef01a2 0x37c06b894f0082 0x377c06e8837034a)) (q (w 0x37ec55081b1140a 0x20dc0688e689df3 0x37ec5508ddf01ba 0x368c1168ec09cd3) (w 0x1a446a28b050a8a 0x16a42d18939128a 0x1b043808e6912b6 0x16644388ef912c6))) (q (q (w 0x20dc4a781b10082 0x377c6fd8aa101ba 0x1064d58dfb115e 0x442cc8bb71385) (w 0x16ac44441b18082 0x2a8602080111357 0x3b542c786710da5 0x187450482e90bea)) (q (w 0x1aac36086ff0f52 0x1b4e1b48a8885d3 0x290c7088ee10dd5 0x10b453e4a898a22) (w 0x11dc2888a430b96 0x5e25dbc6d90d6e 0x228c06e882b1bfa 0x3444f2870b176e)))) (q (q (q (w 0x94412988971386 0xbcc1748cef046e 0x30842b58637107e 0x1a442a2855f0716) (w 0x442cc8aa10bda 0x17b470f42e98082 0x368e20a83aa976f 0x146c0fb8a690cae)) (q (w 0x19d436282350c42 0xbfc6b282cf176e 0x30842af804305d2 0x166435784910a8a) (w 0x1a440208011107e 0x4464b8aa10bda 0x2a1c16542e98082 0x37419589c3150f))) (q (q (w 0x327a550c0110b32 0xba6020801105d2 0x21f25dbc34d1511 0x9446774d65869a) (w 0x426efc5451842 0x299c7604dfb96a2 0x1bfc67d4a678246 0x1046fd8e698d82)) (q (w 0x3f41d88ce09bf7 0x16640f782ad11b2 0x52c27b42ad8022 0x3b86766804091b3) (w 0x3b8477cc5a51261 0x1040088dfb1df7 0x273e4e789229bf7 0x181417783450dd5))))) (q (q (q (q (w 0x3f42c984730d0a 0x1aac52184b70762 0x3b344908efd8a22 0x442cc847703de) (w 0x22645db88a29dff 0x24845db88be9e03 0x442cc84771d9a 0x1046fd82e91dfe)) (q (w 0x3bfe17a82e89d9b 0x50424d80d10501 0x2f245f88dd9043e 0xc84416819f140e) (w 0x2e1c75380fd199a 0xd3438c82a91d1a 0x21744528eff117e 0x11dc77088db1266))) (q (q (w 0x3b34385856b1bf6 0x236e02080111df6 0xb140d7830719a1 0x23341548e8f092e) (w 0x11dc47b89c3055a 0x1444e843078ad6 0x14445db8a43096e 0x22f477b8c1e91ef)) (q (w 0x35c06f88f71056 0x270c550803b055a 0x15ac2a38477060e 0xe2c61081bd0782) (w 0x39a434885ed0abe 0xba42a2863706f6 0xc1e02080110b32 0xc1c45982ad1e01)))) (q (q (q (w 0x18dc1bd84771cd2 0x236c17485450782 0xab602080110b32 0x1bfc6f98201168d) (w 0xc1e2f686911842 0x18dc1bd85ed166d 0xab438583f70e16 0x248a156c8db05d2)) (q (w 0x3a3c5cf43f78b4a 0x255c4a488cd12d2 0x11dc4e18497137a 0x23de00282ad11b6) (w 0xb1406b80df18fd 0xaa44ed8e8d18c2 0x11dc4ab8949119a 0x29047724969800a))) (q (q (w 0x25a437f89c70642 0x158c2af81bd0cee 0x166454c88f70716 0x17b434882e90022) (w 0x23de02082ad11b6 0x20aa4b4ce33156d 0x25a433b8c4b199a 0x1bfc4e382a90642)) (q (w 0x3bfc47b892f117a 0x236c1bd85ed0d22 0x151c5f182e90c6e 0x126a47bc63711b6) (w 0x12dc028832707aa 0x4423b85111486 0x6f42b143278082 0x126c190838b0596)))))) (q (q (q (q (q (w 0x1a4417484770362 0xc9c1fb41b18bda 0xfde020801105aa 0x1bac2b7826b1b59) (w 0x260c028834d1496 0x11dc2888a43064e 0xc9e020803b0022 0x3a340f18c7f1d4d)) (q (w 0x22f41a68a4b0552 0xfdc1938923124a 0xec0d880d701be 0xab446d854708ee) (w 0x1694453432791ee 0x10400882ad07ef 0x31dc4174327864e 0x26f44a445639292))) (q (q (w 0x4446d82ad0b4a 0x3a3475348f78082 0x23024b4c34d0552 0xbd44b48a998b4a) (w 0x6c406b89e50642 0x4423b88f70076 0x236c2a382e90082 0xfdc193870b055a)) (q (w 0x6c60208011055a 0xba2156c5ab1241 0x6c60d8832785f2 0x1a5419a8b970469) (w 0x23de2d58ef891b7 0x336255bc5ab10b9 0x19c436a4b4796b6 0x64c4054b5b8cfa)))) (q (q (q (w 0x1046b18010972f 0x16b44944be38362 0x22b42d088a69897 0x31fe2d688c698ef) (w 0x1cc40de81b113b6 0x1a444e1838b05d2 0x33665f180410022 0x33646fdc5ad1159)) (q (w 0x10400881b11dfe 0x440d88c7e99b3 0xcdc0ba4e338082 0x1a8c760819718fa) (w 0x1244436895f14c6 0x298e2a283c10d22 0x31f610c83231ba9 0x334435b85ad14c5))) (q (q (w 0x38cc5db8e8f035e 0x442cc8477095a 0x145f1854705d2 0x15ac02081b11dfe) (w 0x37ea531ccd901a2 0x336602080110362 0x4466c8a631895 0x4468e80410362)) (q (w 0x31fa531c1b10082 0x6c417480110faa 0x1045f186911dfe 0x3b0475d895e8fab) (w 0x6943c2822d04be 0x21b446388351d1a 0x1453181b108ee 0x166417483c10ad6))))) (q (q (q (q (w 0x1a4477f8aa10022 0x3440208be30a8a 0x16b43ea80df01ae 0x446fd80410022) (w 0x1c62174c0410362 0xba468e47d581fa 0xc9c02081b10022 0x39b44ac877e8363)) (q (w 0xb2c0e188b685d3 0x1c244d443278e52 0x26a62308534916f 0x298e075848713ed) (w 0xe9c557803f0945 0x1b0447089889543 0x206429648e18d26 0x1c2c37f892e97c7))) (q (q (w 0xdc471b83749897 0x3e40bc4cd99cda 0x24c0c34dd580f6 0x17e41d085669c67) (w 0x8e43214e378d26 0x9d411a4ebb848a 0x7bc3558d7c9d9b 0x3b86228863c9afb)) (q (w 0x3aac09f808518f5 0x3e4391817502f2 0xa4473640f9804e 0x2e060398b8098f7) (w 0x3b962a281d3155d 0x18142398979154d 0x19844b886e5068a 0x25e635585111dfa)))) (q (q (q (w 0xc9a553ceab064d 0x29a193c34f06d2 0xcb43bf4ef782d6 0x31ec1bb4325864a) (w 0x1144209432d86e2 0x3b82209c5df071e 0x31ee6ca83ef0bbe 0x70c5f9839713dd)) (q (w 0x11f465f87a49dc3 0x2faa77cc4b71692 0x2fae36086a30e02 0x336419682171d55) (w 0x1e8c2288e62865b 0x2a4a66cc4b30a2a 0xdb44ef4efb80da 0xaac1634efd8642))) (q (q (w 0x3ae0758ab49dff 0x1e36194878d0595 0x2eda55acb7f0dd1 0x144438989710b72) (w 0x23b25bfc6dd069a 0x2f8441e4bb78652 0x14444b88a88907b 0xb8c02984ba9513)) (q (w 0x31d45254f018202 0x1a4c62c4c758e32 0x11bc6cf83ac98b3 0x165a781c415086e) (w 0x1adc6394f058c5a 0x11ca639c6750cfa 0x193432382151bde 0x191e2dc85391792))))))) (q (q (q (q (q (q (w 0x2f243238d7b0799 0x13f62dc853909fa 0x18f2323c01f0799 0x10f4323464d8b5a) (w 0xdc1d085930b1e 0x19fc36286c30952 0x16d42a286930cea 0x6860d08cf48c8f)) (q (w 0x100c00f80230705 0x12a267ac3a70742 0x646148023070e 0x36ea6bdc403003e) (w 0x7bc4bc4def83ea 0x37be0db8dee92f3 0x2122783c5b912f1 0x4f43f04849875a))) (q (q (w 0x3c260ba817900f6 0x3c2e3618485148d 0x1c2426d8d2111d1 0x2c3658684b89e1b) (w 0x1a2c26d8d271e19 0x180404188489e1b 0x212634981791baa 0x37563608ed718b1)) (q (w 0xa5c0488363050d 0x664584862b03da 0xc7c2ff82349daf 0x20ac42c8dd4863f) (w 0x3c3e30289c09bab 0x2a2788c3130681 0xeb4789c03d0072 0x4041468dac9e2b)))) (q (q (q (w 0x1c644d88a4b1e2f 0x165c104858c9e33 0x105c02a84a89e37 0x11f425b4055882a) (w 0x1dec3b78c749e3b 0x156349805498eb 0x38c0ab8ba103d1 0x1c5c38d87390eda)) (q (w 0x55e525834d0076 0xec38b873901c5 0x3c7c01882c49e3f 0x2e3422687a29e43) (w 0x6441968da70a5a 0x381623f8e04889b 0x2f62791c1991611 0x2f666d3852d171a))) (q (q (w 0x1bac0ef8e991485 0xd342888a2312e2 0x3c9628189ea9d33 0x143c2858263068e) (w 0xddc1b8852f0472 0xcac0c882c51456 0x14b2793c4550552 0xbd440e4f298322)) (q (w 0xf641c58ad49e57 0x19400f83b1090a 0x23c233846103f2 0x1fec3e6810900d6) (w 0x111426e80f501ce 0x62c2d684dd0a6a 0x4245fb41f9831a 0x7e41b883450f9a))))) (q (q (q (q (w 0x34435582c7054e 0x224c19580f501ce 0x3cac17a889105ea 0x14d2084c97701e2) (w 0x129424281f99b3e 0x34041f04bf789ba 0xe2c089813300ce 0x2aca089c4dd0946)) (q (w 0x44c6584ab38072 0x69455982f5193e 0x128c34984a51e56 0x2ace17a889309ba) (w 0x4cc07e82eb1619 0xa4c3fd42eb8d56 0x6a447a8891161b 0x17241754cb18316))) (q (q (w 0x44c3e683a70072 0x11d42518c9f1962 0x1374341848705ea 0x129455982f51126) (w 0x3852089c69309ba 0x2b2436a8b0506ba 0x30c279818685d7 0x1eb4175833f149e)) (q (w 0x44c4bb42eb8d56 0x110403241098212 0x103a089c3c90b2e 0xfa401241098212) (w 0xec477d4ab38fde 0x111420a83d908de 0x32c61c58c270a6a 0x388a054c08f0151)))) (q (q (q (w 0x34063748aa30d6e 0x2dd2711c4dd1961 0x37a436c8ddd1c16 0x1a0c2428113003e) (w 0x388c25086790cfe 0x16b40f884dd0d26 0x20d41f488c696eb 0x2dd65598b751bbb)) (q (w 0x275419588ed1191 0x3c4095812716ea 0xbfc06880e701ea 0x4cc10980d48257) (w 0x12b41c381b7033e 0x26b206ac6830cf2 0x26b24eac4dd00ea 0x121c4ea80d500de))) (q (q (w 0xbfc09584dd13ee 0x373c25040d58212 0x365c0c38cb1062e 0x2d3a095c08f09ba) (w 0x16b409587fd031a 0x3c417f81f1115a 0xd3407380f5104a 0x1a4c45988af1132)) (q (w 0x3540cf81b113ae 0x1c3c412412b8212 0x121c0cf81330072 0x35409589f70946) (w 0x2aca06ac4dd0212 0x39c07a80f1021a 0x1c643f4412b81a2 0x3c6c17f470f8fde)))))) (q (q (q (q (q (w 0x105438780190872 0x67c25c83b10a6a 0x11d433c84a301fa 0x27dc24284870d06) (w 0x42408684dd0256 0x3bf41b7412b81aa 0x16b4149845906ea 0x33145fb867f0ffa)) (q (w 0x41c086882501ea 0x1374349834d033e 0x22cc45788ad1132 0x35608480d50256) (w 0x3c4476832b1055 0x36478c412b81a2 0x1c6407f832b11da 0xb140188f188e1f))) (q (q (w 0x1c6407f82a911da 0x31cc2ac84a893ab 0x1b5436b8ac90cfe 0x20ac6fe89d50642) (w 0x1c4c0ef812b0e1e 0xec2b58a4b069a 0x22f449789290d26 0x35608480d51146)) (q (w 0x14da084c32b1bf9 0x67c2acc70b09ba 0x304a5bac0d50e1f 0x94c0ee4bf78866) (w 0x1bc63982151a1e 0x1fcc44385b90246 0x3ac0bc80f9027e 0xc84195882b02ea)))) (q (q (q (w 0x4ac42c89250076 0x1c64080834d170e 0x25dc45e8a4b03be 0xb14018815683bb) (w 0x7720abc2a911da 0x2e1c08081570212 0x15ac0d8834d0e32 0x2dd44978977117a)) (q (w 0x1c3c451410981aa 0x2b5206ac0d50212 0x28433f8109875a 0x49c2d9853d17f2) (w 0x3c3445b870901ea 0x1a4c26f8d270d3e 0x35606a8a17024f 0x6c406a82f51105))) (q (q (w 0x31ec3af819483bb 0x3aac196860f15be 0x145c195803b19b2 0x240c47f8b59032b) (w 0x16b422e4253920e 0x31cc36c85dd18ea 0x20f412986910b6a 0x292c0ef89031106)) (q (w 0x55c19483230642 0xd345c387190202 0x6c4483856b121a 0x220c2fa84fc84a7) (w 0x94c38589e50dae 0x4040ef81570642 0xd3438c8a4b170e 0x15ac25681dd1172))))) (q (q (q (q (w 0x242448688fd113e 0x30820eec1b101aa 0x67c0ee42538d22 0x28940d880d511fa) (w 0x2b220eec1b101aa 0x43c17344fd81e2 0xbd441f85c9149e 0x3c12173c33f0d56)) (q (w 0x30e456086750cfa 0xa5c04880551afe 0xdc03b8f2310c6 0xb9c43e87ff108e) (w 0x3c427e8337067e 0x27543dc844d1402 0x1c4c349803b0ad6 0xb9e2888bdf0a3e))) (q (q (w 0x231c1548e1918e9 0x13f452782f504be 0x21b45f08bdf0ad6 0x231a28bc9371122) (w 0xdc41a6875f85ea 0x224428b88350322 0x147c389851105ce 0x43c0fa82ea85cf)) (q (w 0x12b417a883f160a 0x11ca175c0f10d26 0x1542368c390c5a 0x100403b8f2310c6) (w 0x21f43ff88470b6a 0x113450080f105d6 0xec2b589d50f72 0xbae2888bdf0a3e)))) (q (q (q (w 0x231c226c34d1511 0x22442da89790a2f 0x147c38982e705d6 0x1a4c24284a085cf) (w 0x17b42d88dde85d7 0x22de24286888f73 0x16424bbc32b1041 0x188c6df45919dd2)) (q (w 0x1b041b18d4092f3 0x331c62b84a0944b 0x19e435886930da2 0x1b0c67a46b18cea) (w 0x164a3c9c4f50f26 0x106c2514ac99d6a 0x1b04349898911ce 0x2fe623e896691cf))) (q (q (w 0x37142a0848516c9 0x28943d4857f1246 0x311c42c86930256 0x22f415689890bba) (w 0xbe449088a3178a 0x302c11a4b65925e 0x19f436283c10246 0x1f72605c5bd0bda)) (q (w 0x289437b4c138ede 0xf461e8844298f7 0x4263498cc50211 0x2ebe2548baf02e5) (w 0x239a605cc0b0f25 0x2b52658c4dd01ee 0x2ecc7884cd9870e 0x2734242880119c6)))))))) (q (q (q (q (q (q (w 0x3ba26cbc4dd0d26 0x10e4528897d19c6 0x137429b8533034a 0x7dc1e485969b7f) (w 0x11d458e41f78c5a 0x35fc26e853a8c5b 0x12a2705c6930d82 0x19f469d4e238cf2)) (q (w 0x17b427a89e50e3e 0x15b43c945bb8b76 0x19fc084456d90b2 0x1c7e05587fa8213) (w 0x1a4c6bf80a10211 0x42620183868143 0x34ee44885a31115 0x23840b68ee916e5))) (q (q (w 0x28920b6c693139a 0x21445fe86f70cda 0x3c3619d88da9e0b 0x3c6636885f918a1) (w 0x28941c58e231551 0x262434985dd0aa2 0xc8447680d11c47 0x2ec430286d5107e)) (q (w 0x325c36086930a82 0x2ec278dc8890ad6 0x21f45f4c36117d2 0x3cac5e288be9e57) (w 0x33ec4454f1b9e36 0x20b278dcf1b0d82 0x142c5fc4f2b8322 0x394430c87db0efa)))) (q (q (q (w 0x78c40e819118ba 0x21ec5948bb101f6 0x150416a8005111a 0x272e4e586f68c33) (w 0x1b7431b859d0c31 0x218460888a68c33 0x1864796ccfb17f3 0x304445246198d82)) (q (w 0x186630c8f2f90ba 0x272a5f4cbe91131 0x18145d849cb8d82 0x211a4e5c9cb1e63) (w 0x18645f489cb178a 0x1b047968f1b110e 0xbcc45249cb9e36 0x221c30c89cb117e))) (q (q (w 0xb744b846199e36 0x272e5808b1112ce 0x221c2568897157a 0x9ac5fb4be98b3a) (w 0x25c43758a43085a 0x2f7c1a68a4b17c2 0x2fa470c88970a22 0x19a470d4be98552)) (q (w 0x2c444b3861317ca 0x2f7c2ce8b291762 0x225c2888bf797c2 0x386430b89729c37) (w 0x1df44f5878f0fb6 0xdc45dc84470f42 0x23d42968da7171a 0x2f845ef81910656))))) (q (q (q (q (w 0x13cc1ae81868f1f 0x37bc07887ad1b76 0x43c3c7881d0eba 0x20fc445887d0d56) (w 0x144431b8693095a 0x2fa470d889719fa 0x222444386190c6e 0x88c14d808c89e7)) (q (w 0x259c1358c54811b 0x25c43758e1117b2 0x260c1a681910202 0x223444b8abd103a) (w 0x140c297478f895a 0x290a3d6c44f0a07 0x155c2a983d30cca 0xc941bb8a3b0472))) (q (q (w 0xcec46d825f13d6 0x1eb429684470f46 0x20745f08191171a 0x20fc4468897157a) (w 0x16ac31b84ad10fe 0x1864279887b01f6 0x385219dc889110e 0xd1443e80fd03be)) (q (w 0x1ba44e48b111602 0x12b44ce8abd1116 0xafc3dc8c970d6e 0x151c31b86930362) (w 0x13ce4f284f5137a 0x1a4c59c82d10951 0x151c31b899c85a3 0xa246ad86588aa7)))) (q (q (q (w 0x33d40c8862706ee 0x3ec78682d1103a 0x19fc2f6883f10f6 0x279419084f50d86) (w 0x6c427985530a22 0xa6c11a42d18676 0xb4616888868677 0x21f2279c5dd1d2d)) (q (w 0x114c5e289eb068e 0x223444888970522 0x20ea2a9c26310fe 0x115459144fd89fa) (w 0x2bcc33089668c33 0x196616888908c4f 0x222c64c8ba51311 0x1bdc2a986a30c0a))) (q (q (w 0x28ac287850b0dea 0x1b041bb8371068a 0x196419082d1112e 0x13ca2a9c659145a) (w 0x115444b8989144a 0x222a279c693107e 0x1b7428882e70c4e 0x3ec43d8c9f09e6)) (q (w 0x64407dc6af103a 0xc8432c85530316 0x268c44b44f385a2 0x2ad22a9c4f30d26) (w 0x62c0c880fb06d2 0x3ee2888693145a 0x154a46dc1f71aa9 0xb44279865901f6)))))) (q (q (q (q (w 0x21fc79340fb910e 0x64451542d1911a 0x2c420a846c89e7 0x12a41c58b6f00ce) (w 0x373c12b88910a3e 0x177418086d90682 0x11543d6863d13d6 0x60c314808f12fe)) (q (w 0x6740878b5f030e 0x143c28586fb0c0a 0xb4443e86a709e6 0xa241468291068a) (w 0x21ec19588f506e2 0x6440a7888d10fe 0x22443498d6f0ff6 0x1b0428f80fb0dfe))) (q (q (w 0xdc41488e7e84af 0xa344ef42d186ee 0x1e8c1688321064a 0x1eb4287850b0aa7) (w 0x223443f84551456 0x27ec32cc6930322 0x1bfc647889104ae 0x147c07d88970d82)) (q (w 0x7045738e1884af 0xdc41318a3b1cda 0x1e3a4c4c32b11ea 0x26224cec6dd10fe) (w 0x1e8c4ce89fd0b56 0x369c29686371032 0x14445c6871317c2 0x3ec35782570dba)))) (q (q (q (w 0x2224446887f0a3e 0x140a12bc191029e 0x27bc70c450388a6 0x26761e98a7d0382) (w 0x290c4e487b717ee 0x20646d9847d0d72 0x6c46d3852b0a5a 0x225c31b888d10fe)) (q (w 0x147c07d86ff157a 0x43c5964819895a 0x26c41b7887d068a 0x118c05749df912e) (w 0x1f34041806b003e 0x2a740bc80eb0282 0x3c7a4f7c0f102ea 0x290c05a81c300a2))) (q (w 0x286c4b88d01058a 0x277c43d836b1546 0x27bc19086cf067a 0x1fec79180910536) (w 0x1a4c0d8818b0326 0x1bfc55e8897107e 0x3c4256851f01f6 0xa1b903a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,32040223829836485148057604),(5,1108005919353659542),(6,72544293960492768682025108),(7,138003206561927),(8,66527433515093),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(27,1040433780048076967),(29,67),(32,139096274690133),(42,9445872493557030953108),(60,508963938873499696),(70,596749970605233053198149886094),(80,77380587588826833606058193),(84,7674566190327542120583),(86,53332622876701),(92,58829375463477),(97,105015642783906),(99,77077913394052657503871138),(101,100067639189659),(102,117661972979867),(106,76776124638478873618284631),(109,1067410293070004260),(116,118209647976595),(117,959370085461631123),(124,2375285282903548399232582177430371199841615878),(125,77380587516760990008942679),(132,65894242622850078675615876),(137,609136323133350497794323972231),(141,118761685704851),(144,9187550532977523703905),(145,1085469776657326242),(147,1139547610426384597),(149,8265100693662568210485),(156,1315106070867517444),(162,137453651599507),(169,1324114369768120326),(171,314467600686210013469306142726),(174,51131451678741),(175,628947897750361596845895303334),(176,29319587216278420849852428),(182,5192928284428498074607281509769365),(202,172882219891470141420266638906988710764567),(208,139104395993233),(213,222108194734179),(214,218259904036963),(215,224307217989731),(216,16979255381),(217,1139534415213011092),(223,1324114371378864147),(226,1315079681447600132),(227,1315106069726666756),(228,119989023840511190087385094),(237,810742502202318980),(238,9372085527155850346583),(243,1324087980348203014),(244,1324114368627269638),(245,7305698876042572267655),(251,9076838540037728886919),(252,8302016736646059401349),(253,819750800968704134),(254,1035923583082487942),(255,1035927981531652230),(258,90713400713236),(261,123615875086332472095555588),(271,21103644621068987272914609235778748422),(272,1806001728584532012),(276,212945636320753039272520499204),(279,1148557009711014078),(281,3837377684775725842509),(282,102266259734690),(289,72846230123374959975014562),(292,604186074354943536044875063464),(294,123709555343517),(295,9445818464106941382829),(297,9335137998565105508516),(298,8892402627796626940069),(299,626466576509190099626546094109),(308,30239925592079),(310,86321998774414),(315,515045624710964332880672653447),(319,609136625549358428175966994566),(320,729669461632794772),(338,1080961229026295973),(342,1026943868463816800),(347,32946918338680239438708780),(350,837769598330101906),(360,14905478176593353826336),(364,1139543211977146528),(371,2832539047179649348330008969919109148522807349),(372,122106193763037307189280812),(373,1139531116745236676),(385,15033172022),(386,33539064520742),(387,9408979020804251230377),(388,32040297616812779986280454),(397,118211795779765),(398,1153061708849701019),(399,42041906555944420478323907749364383901),(402,1819512527667970077),(403,2576128493479902843702611647037446),(406,14905541230839514701856),(407,139649319157814),(408,12282396724),(409,851279847053607069),(410,1139514621721690274),(412,508962288934977606),(413,8892168410377017901201),(417,1135011022027194523),(427,17046683702),(428,77078097870476401913946246),(431,631425892858636198657391329308),(444,80273342496835),(445,1139536611148849264),(446,15053115172981817532478),(447,32039670540121858879045636),(448,136903627808916),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(461,508963939007242245),(463,11953940565911115702276),(468,125358554316997),(469,116561924366468),(470,125358017388676),(471,125358554259588),(474,454910295165779973),(480,9335097462319832473769),(481,12027736550504854511622),(486,117661570228358),(487,126457663250566),(488,71939572733229025648033926),(498,69822679760918),(500,30240126771220),(501,9445881521099733852359),(502,81917307691037),(503,15053020595190753755202),(505,923326993851793540),(507,1035926878462746676),(508,932334193106534532),(510,441403896880578610),(511,986377388634980484),(512,626467481580236849956862984246),(513,119860593524899),(515,55314702657001751930126481),(516,136349576364152),(519,1499188),(521,508962289404715020),(527,77078356079854138502127764),(535,69826572378191),(537,1842030525603495980),(538,9408884439714383716527),(550,8560329651540653170743),(558,572019282331631663),(568,131956429430928),(569,1071984270166769830),(576,15052948535398095282194),(583,77078356093389126774268052),(593,118761551593620),(595,604180029024783576819063898120),(597,9445872506201884500116),(608,91813382119477),(611,118761685827734),(614,126456656355462),(630,14757823148216879308818),(633,62128917299229),(634,1153060609606951141),(638,42540448223626839297463473077253816348),(641,508960089374457885),(642,123156644495414),(651,594281345077735667456212213847),(653,74357830281905344559308966),(664,761166618121920597),(669,140752589619408),(673,136903627808918),(678,262472305979671133941301526556),(681,189339914777223875235494276121394259236653750924083229),(684,1139543211977121952),(689,5132046386343016491899996416557084),(692,9371648620262064889941),(694,5192923329040936280440187898798176),(696,4501505510174120886311),(697,139649319157812),(703,1153061708514320574),(708,986391683225854100),(709,616568497283720817802066059390),(712,77078356174435229577347228),(714,468429892288651341),(723,1567305453124837404),(733,77380587629368028023267496),(741,76473561164686140237529182),(746,8854932610720404930640),(747,69827176546359),(748,47834259185671),(749,508966138500743185),(754,1639371844329701452),(755,1639371844329701420),(756,1639371844329504812),(757,1639370194458083372),(768,42041906573286160531193399308411109521),(769,1135039063399170220),(776,572024229798355023),(779,13503521126143398363182),(780,887271255979073544),(781,13503584176538181550126),(787,572019281996005463),(790,116005389656086),(792,1080995317645164718),(793,1144046262788145326),(794,1144045712428351662),(797,4021795576570601553969),(803,5132071145447509533574677539397780),(806,544997684701659216),(809,77380144857964065217847501),(812,42041906496512113187617284978310045725),(813,77380661380308928101482672),(845,16443154516),(856,9445872513350790578389),(862,172880724449102892452884916941992057323564),(863,12839352759550854438940),(873,553977392339886100),(875,140754468831420),(877,1148536666665402566),(886,38387453524891684802445374),(891,140754603065534),(892,62126098341920),(903,139104395993301),(907,1751936540138848260),(908,69822679785494),(909,1769950938648330244),(910,1787965337157812228),(911,62870636630557474967060496),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,1842008532686258180),(916,55528894341140),(917,9334813695955856138294),(919,3252489),(920,9003051565391419875492),(921,3318025),(922,3350793),(923,720662261975318589),(925,56825933763533429223432340),(926,137997232881719),(927,3318037),(928,6715317466501063868470),(929,3186967),(931,3252503),(933,1040457421158785193),(934,3350807),(935,1769964133459124242),(938,783720904035377307),(939,10804756496),(940,837766848812695697),(941,2064438),(942,11275608092),(943,131952737648694),(945,3219749),(946,3252517),(948,3350821),(949,972865490509791241),(951,3252519),(952,52896740328292604724740232),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,9076901584935490994326),(962,76470978332271153312407700),(964,3350833),(965,9445872513900143747260),(966,29140078297108),(967,76772988354152593025941559),(968,3350847),(969,77380587593330982787858601),(971,3252549),(973,3252551),(974,3318087),(976,14794766178158820032578),(977,14942340130748496445506),(978,14610298737421724516418),(979,1148531716178313370),(980,1148557009375518910),(981,1148550411231887567),(982,53331481591837),(983,468430991934283783),(984,1837537925454839866),(985,4169432579003291901989),(986,3219805),(987,11274731572),(988,626471413245770012427306827944),(989,3318109),(992,9150598490336890331256),(993,3318111),(994,80273342496875),(996,468430992873914404),(997,1085491219751608480),(998,92368775725188),(1002,83021651173429),(1007,1026900988382969956),(1008,954843394345042004),(1011,138548264091780),(1012,1143994578694602878),(1013,1080944183911415920),(1014,963850593599782998),(1015,819735405523927094),(1016,1035908187637710950),(1017,1008886589873487968),(1018,981897982155915292),(1019,65289853518024662282641556),(1020,657604719426961424),(1024,140202431103130),(1025,9445872508950864920789),(1031,9408884439714383839398),(1036,344405802637931975620455439008529643733020),(1041,34088417493021),(1042,810728206269186100),(1049,92919201955868),(1054,2576145826152938418734590780039174),(1056,544992186538844167),(1058,9224493560170953719986),(1060,5132043909859360477564570795409553),(1062,54429382639636),(1063,140204511649967),(1065,1040449722765156487),(1067,1139529467276443669),(1069,15053034108739421585474),(1071,75323526479940),(1073,7674633757517434462344),(1074,140754468438125),(1076,468429892288667684),(1077,572019281996062790),(1079,631425893449098665299034153170),(1081,77380661434356521609388238),(1083,9261305965378909757502),(1088,3837377668281373466660),(1095,74357498236005667501957255),(1102,138548934582325),(1109,32039855016569794759639046),(1114,1153060609002537133),(1115,75566940623001157109457074),(1122,7181320242),(1128,1117012568181407864),(1129,9335137996365948010692),(1130,8560329705973257527462),(1132,137453652033723),(1133,609136323133400058282623959175),(1134,633901773564567408247613759644),(1136,1153061709319676077),(1137,1139543212245655740),(1138,53332018634781),(1139,633902378470248623924663984276),(1140,77380587588826833606058132),(1141,7932955736241568268438),(1142,32989040254996),(1144,1116972980930379896),(1146,29140279623709),(1147,126459139006569),(1148,2150173129678587115110931150110740),(1154,1148514122985554065),(1163,508966138500735047),(1171,554003234286264358),(1178,468425493705179204),(1184,123315119627687931564097602),(1190,76473782494087081736028317),(1192,9408654724793481052317),(1194,6510313489),(1196,572019281391763503),(1203,56631157776466),(1204,2576113633968781359813118101200914),(1205,1139548161054703677),(1206,51682885672982),(1207,6383316631413488566420),(1208,69825297276990),(1209,96113661366432238636785710),(1210,108313439240333),(1211,819740898182479925),(1212,1148557009912471759),(1213,572024230469492798),(1214,140754603065555),(1215,117109263868038),(1216,67624126308374),(1217,69825297047574),(1218,51682885394454),(1219,34088551882774),(1220,549917408710561992829409196235899084734493),(1221,1153051811835912352),(1222,1148536666665402518),(1223,140202229817554),(1224,116558367064148),(1225,1067452075250319412),(1226,1067469667436363860),(1227,1153060609405649132),(1228,495453140528439366),(1229,139102651064477),(1230,172883715394659857374949596071112401805365),(1231,12950091770787864870978),(1232,119308286689364),(1233,1153061709319930044),(1234,51682885673030),(1235,9335174030110970544343),(1236,1013428677307007121),(1237,125355600846953),(1238,1013428673481703560),(1239,572024230469156911),(1240,69823015346224),(1241,1148557009912398040),(1242,65288635762665729982890036),(1243,4464621033075656753200),(1244,54432134520902),(1245,31435797966661147397955637),(1246,140204713058533),(1247,8781695141208258961583),(1248,140204511707319),(1249,47834460618772),(1250,983092),(1251,9445881522748867313852),(1252,69827176415287),(1253,4685941425714630418487),(1254,1148557009576796348),(1255,8486529217774857560160),(1256,243207025469734916),(1257,855770251199168654),(1258,314470925896418343590803464245),(1259,81919253839900),(1260,3173137230899041058820),(1261,30240126828564),(1262,12819243040),(1263,76773246662647458996650032),(1264,1035926876180766772),(1265,1116974629257904180),(1266,1153060609002873020),(1267,139104663568468),(1268,139104663273524),(1269,262470492037476332793191841836),(1270,572008835561603134),(1271,4888588133762795676662620425953422),(1272,1153060609606459549),(1273,972863841108033671),(1274,572019281996005438),(1275,1139529467276443796),(1276,572010484829167638),(1277,12148080694),(1278,442420),(1279,92919201972252),(1280,10469425180),(1281,876598),(1282,11342381110),(1283,1153060609002676412),(1284,1148522920622260386),(1285,9076770979995400429718),(1286,8302007697010540576904),(1287,17047691390),(1288,69825498669118),(1289,139102919475354),(1290,46733808001044),(1291,16711942240),(1292,986376289861681294),(1293,42041723954825680617717863833519005724),(1294,10134519894),(1295,14430150839),(1296,69822679744544),(1297,69822679760934),(1298,9445881522748866945186),(1299,74357940935341590908985522),(1300,45633759518740),(1301,62128917299232),(1303,2555860942180513008015369606545454),(1304,2271904730338006202848682145497134),(1305,108308875313222),(1306,8892267485169968095374),(1307,34088551882790),(1308,1153061709319946478),(1309,4132561606655657517102),(1310,17614360195764021198591594200123359236),(1311,623995533130310267332200071364),(1312,32989040255012),(1313,572010484829143110),(1314,55531511914578),(1315,137453652033693),(1316,9335097462319832735908),(1317,69822679785510),(1318,468430989786751023),(1319,1139514621251829917),(1320,1153061706366836926),(1321,9371765740244883914894),(1322,3984965149814021595204),(1323,490925348289396781),(1324,75566866777478066511241399),(1325,74357940935341591244529847),(1326,9003056068993060020293),(1327,62128917299292),(1328,76473634987712128990462130),(1329,1139529467276009619),(1330,62128917282848),(1331,2854842513474000280329566383196065650500247714),(1332,100067437764742),(1333,1148555905367113890),(1334,11878760480),(1335,30240126844950),(1336,779215654804922503),(1337,55531511914516),(1338,1148520720055378070),(1339,74357940935341591244529842),(1340,2064633),(1341,1026919676791791668),(1342,38387896282777701094899756),(1343,1026920776303419446),(1344,243207025671061508),(1345,846779545021554828),(1346,1139548160853319905),(1347,604184865318429859854844076052),(1348,70126220505421030774784055),(1349,8855247856645999853600),(1350,508963939007643716),(1351,554002134774620228),(1352,140202431103133),(1353,7305658333200229924999),(1354,73753035317191154129543332),(1355,436895897662758932),(1356,1035927977974374454),(1357,62128917225501),(1358,846764701413154949),(1359,4686026999605779816518),(1360,8560320698775210991749),(1361,69825297104947),(1362,436895898602676292),(1363,1000287592003346619396503273478),(1364,9445881522749001547966),(1365,6715317457704702353462),(1366,45633423851542),(1367,8560320698775009263749),(1368,47833453846550),(1369,55011880834215846563192852),(1371,125355265302633),(1372,62870636653085369849487502),(1373,1031443076219043973),(1374,1144031964371361887),(1375,140204243271867),(1376,594278926303732229409510375560),(1377,2039860),(1378,6198808623640297996320),(1379,7674566190327676371077),(1380,609136625549358428167443202070),(1381,594278926303732231058777817224),(1382,1013428677307326624),(1383,9076897086833086128283),(1384,311992929939422362203222278210),(1385,936835043887792261),(1386,1139529467276443844),(1387,7600914334117495226512),(1388,16711598134),(1389,2039862),(1390,140204175982807),(1391,62129789796369),(1392,1153058410315186389),(1393,9002984003701568995476),(1394,10805035068),(1396,9445818464106941358256),(1397,495453140528291910),(1398,4058752127208035762198),(1399,10256777048639016419346),(1400,8892267488468502978696),(1401,572024230469492830),(1402,6936754982421794029713),(1403,10738704531),(1404,1108005919353659590),(1405,9003042551046480740557),(1406,1144046262788087982),(1407,314470321470415540720478142508),(1408,468430992404308006),(1409,77380587354576423546912816),(1410,9445872502350774812829),(1411,9371765741894151356558),(1412,76470978287234057325674641),(1413,9076838540034976899143),(1414,92368641335345),(1415,468422195505823751),(1416,56631157776406),(1417,77078319285482021289984190),(1418,123709488275639),(1419,10134519862),(1420,1108005919353659527),(1421,8855473099851636269140),(1422,56630687973398),(1423,1121513419298078901),(1424,9408884439714182512806),(1426,508963937061052424),(1427,8781690634858913120422),(1428,56631627538470),(1429,8892371100950437871782),(1430,855780147206471825),(1431,7674638256168252801159),(1432,4686017992406793510960),(1433,1148555360442638399),(1434,544997684566949905),(1435,633901773564598946088650817693),(1437,9076870068535266418886),(1438,77380661402831871288901794),(1439,6308945987),(1440,9261364533069014925476),(1441,1139548160517644349),(1442,9445881518895878471842),(1443,1080990369707925609),(1444,14647138180723541983236),(1445,8855473082259450224692),(1446,1144039658134085701),(1447,62126567981073),(1448,1144039658134380649),(1449,1026920778719633462),(1450,1026937271394050132),(1451,1135039062794510441),(1452,8855464092651978825812),(1453,140754468757692),(1454,1153054010859258063),(1455,9408965509455545819296),(1456,1026919679208005684),(1457,138553766912105),(1458,42540427911503047777911115607580811360),(1459,1148550411634647238),(1460,604179119931864725016485167174),(1461,9408979020803177095330),(1462,7047444454062500708488),(1463,508963939007627272),(1464,382843355748802580),(1465,1153061709319946430),(1466,5152358511949326915397789655236695),(1467,1010193228048634083570570797104),(1468,4169459613798752714829),(1469,9261373529272213880982),(1470,138549807693961),(1471,5213193356221695832838812788777015),(1472,76470793797270373686976645),(1473,139102919516317),(1474,968371786755506323),(1475,47832917008403),(1476,1148557009039925461),(1477,53332421550148),(1478,572010485097168925),(1479,572010485097603104),(1480,1153061709319692478),(1481,4501460462632102674469),(1482,45633893752854),(1483,1026899886589354017),(1484,855771900198133895),(1485,108313439338637),(1486,72845344589573134576918664),(1487,123314344747336099095494722),(1488,69822679752751),(1489,1144034165945630846),(1491,53199119357155448965939336),(1492,1026903737162039396),(1493,508960089911697440),(1494,62129588469840),(1495,4949472508331970162660740330373268),(1496,60480052568151),(1497,1139529467276443805),(1498,69827176046639),(1499,30240126902292),(1500,69825296998447),(1501,33853944744784538091667500),(1502,2292174757518618429041630098505756),(1503,604184865318429938479120285828),(1504,8560329699925943435414),(1505,1148557009711145198),(1506,140754603188407),(1507,1148557009375387838),(1508,1139543211977072800),(1509,262474119626695511910847709250),(1510,468430992672219143),(1511,262473817100029646078455365636),(1512,468430992672809039),(1513,1153061709319692471),(1514,3837377684772437008389),(1515,486445941273698372),(1516,980486898419940586668159139869),(1517,468429892825489444),(1518,9445872479811256221844),(1519,8523702366),(1520,8523595835),(1521,4685909895568966672416),(1522,468430992873545735),(1523,12684083232),(1525,9408979022453518639266),(1526,108312969494662),(1527,1040432131183337622),(1528,1026940575633997924),(1529,454892702778163205),(1530,1148518522240155798),(1532,9408979020804183081012),(1533,9076766462650871070886),(1534,1148557009711120609),(1535,118761685434439),(1536,58830852235332),(1537,69826370846779),(1538,5719867316400044381368080398434316),(1539,9408979023553701355727),(1540,631425893596731130045491552406),(1541,633901773933556344464419922082),(1542,8892262985418631422092),(1543,1148557009576927420),(1544,1148557009375109282),(1545,3006759),(1546,2150187984959095415146879673450502),(1547,981902380337037398),(1548,1148553160883462334),(1549,2576128491365168170659189658861612),(1550,50583642480708),(1551,76473561164678446676459677),(1552,9003096605238333579428),(1553,71635791567149200395419796),(1554,495453140528414807),(1555,113810192171143),(1556,1026940575633998021),(1557,77380661402830224840515750),(1558,9445881518900374765730),(1559,122408425186410819356295234),(1560,119688342092277903713206338),(1561,12913288357382778961998),(1562,54432000286740),(1563,1324087980348203017),(1564,1080987069898653895),(1565,6510329873),(1566,1918587497101152796676),(1567,74357719601440902302277839),(1568,311992929976338370547801489474),(1569,968389929234120836),(1570,7564011834922329342097),(1571,9445881522748665798861),(1572,8892267488468502978700),(1573,1157564208629399648),(1574,6493974569610130817159),(1575,468427692862636064),(1576,981901280825409620),(1577,29140413816852),(1579,130307430326404),(1580,77380587633854580723564701),(1581,57180980633668),(1582,3837386691975785865248),(1583,468430991464718404),(1584,56628540227631),(1585,463901001544548359),(1586,468430992672694351),(1587,109408386940996),(1588,14462814868921438027822),(1589,7674638256168252850309),(1590,88255422209552704338296836),(1591,9408961004756541432034),(1592,131407277514886),(1593,9261310487120478986302),(1594,2576128493782909039340467459047468),(1595,8855473082259047522356),(1596,9335178535360469500129),(1597,9445881522748867330210),(1598,30225580726324977457053702),(1599,1080963974248079414),(1600,756691059463995524),(1601,468429892288561160),(1602,135256373731543),(1603,135254427492562),(1604,135255031472338),(1605,1067410293070250052),(1606,1108004270019068087),(1607,1080989266169765993),(1608,508966138500882449),(1609,1121515068900688019),(1610,62129319985231),(1611,126455112474729),(1613,1080990365681393769),(1614,140204242853999),(1615,131952670613609),(1616,92369514045574),(1617,9445872513900345073869),(1618,1121526065091354820),(1619,508963939007438885),(1620,1121527164602982497),(1621,572019281391935567),(1622,33853944744784538091667493),(1623,468429893161099300),(1624,633902378470248623925267964085),(1625,55531042127892),(1626,508966138433806372),(1627,436899747497435168),(1628,52232909922324),(1629,9335137996365679403184),(1630,75566940623003906559590578),(1631,62129185644621),(1632,8523368657781697724548),(1633,86321663098964),(1634,1098997070630109317),(1635,1121515068766961797),(1636,53330475188253),(1637,7563885732483294199953),(1638,46732801359901),(1639,77380661375772338494374038),(1640,549493036112338997),(1641,1148538315932745878),(1642,1139534415213011077),(1643,140754603090095),(1644,626462949731857379071865438340),(1645,77380661434358721370407069),(1646,972895727750643848),(1647,74357424381469331744735366),(1648,47834460635158),(1649,123709354033333),(1650,9408911461862038323398),(1651,9408695262138332397718),(1652,8043636202331213807758),(1653,9408924972660920205478),(1654,2576128490155799620174094440783916),(1655,604186074354943536044875022504),(1656,88859885128367218314625047),(1657,72844237712862870622011528),(1658,1031444175731146949),(1659,77078356066332894058168468),(1660,123709488234641),(1661,1153061709118578919),(1663,17114521813),(1665,15089819494550180372486),(1666,46732935602205),(1667,75323526398020),(1668,8523368657784919343254),(1669,47832447107091),(1670,9003042549397011464325),(1671,1139548160517644476),(1672,139102919516314),(1673,119311306784854),(1674,18777576775420702713789970804409499692),(1675,77380587593330981645754388),(1676,9408979025753060155582),(1677,1148557008301613246),(1678,131956831363177),(1679,13503584176538181550119),(1680,1153058409308528856),(1681,69823015346208),(1682,72846488539946319787458735),(1683,9335174031760842088664),(1684,19949194683203772953444356),(1685,1108004270019068039),(1686,1080994217999245484),(1687,118761685901447),(1688,1108012516356276359),(1689,9335137996365948010660),(1690,9076770979996205637767),(1691,140752589619357),(1692,71637304344289428509073540),(1693,131956831748201),(1694,81917643235378),(1695,972895727750643847),(1696,77380587633871624294744226),(1697,1148538315999994054),(1698,1153060609606852813),(1699,123709488152759),(1700,73752924623204367514050724),(1701,1837537925454880826),(1702,131957436235919),(1703,391858251249369095),(1704,141304358772848),(1705,8486312973522206081076),(1706,119860593524904),(1707,936844941103202449),(1708,9076770979996205891767),(1710,468426593351024648),(1711,470474343130542917797008253064),(1712,8892344050210917433480),(1713,131956697145449),(1714,100066833457215),(1715,9408884439712303276198),(1716,1153061709319692351),(1717,131951059804241),(1718,4169432591651031146543),(1719,76473782561602588541460497),(1720,110016382124033657992216644),(1721,1013408883009814544),(1722,1130538760830238870),(1723,77078097870491797090189462),(1724,4990064567963310287404147288637574),(1725,73752887693691821793837204),(1726,70126220951341721758015622),(1727,77380587633871627583520977),(1728,11769500150070453567554),(1729,2292169807571370293487072987627524),(1730,1153054010859167904),(1731,508963937866604583),(1732,116561924366501),(1733,138003206561942),(1734,1139534415213011140),(1735,2292184663457042605729569818902594),(1736,8523368657781697699972),(1737,127008090284179),(1738,69826371084375),(1739,9408979012007352770732),(1740,572017629976780822),(1741,2576128491667288936085707345477676),(1742,544991085618315332),(1743,1013429776952729733),(1744,140204712927415),(1745,116562259910788),(1746,124808865546388),(1747,53332622811168),(1748,1035920832222511120),(1749,1116979029250982008),(1750,30830043577577798159613956),(1751,16912818230),(1752,12876304794493026664514),(1753,2150165702038314504837535380291612),(1754,262463237929061735117369688068),(1755,1747451633954234372),(1756,138548129570897),(1757,77380587606848376122130589),(1758,32038674285319895036256262),(1759,77380661308240887092322476),(1760,508967238012510256),(1761,136905774579814),(1762,1008926177124515936),(1763,1157565308946219104),(1764,468427693399597124),(1765,1067448230181314708),(1766,71939646596761015184359593),(1767,116010960257179),(1768,8486475169637231411334),(1769,65289927286972264288927876),(1770,633902378470208089328792109084),(1771,279807395833728110513388732462),(1772,69824827506767),(1773,262474118187664802384907116550),(1774,8855256896282189799444),(1775,4949504701725126823706373920293032),(1776,8560329705974398263431),(1777,69826370822199),(1778,119687567288493311217205314),(1779,13503521126143398363185),(1780,1067476821242126496),(1781,1148555360443424943),(1782,73753182904656193365115084),(1784,109414628261968),(1785,1148550411634647206),(1786,9076870068535266394247),(1787,77078245480468785201938582),(1788,9335128966624020021405),(1789,1080962874736451636),(1790,10805313564),(1791,1071984270166507591),(1792,6494042131851214160008),(1793,1031443076219117701),(1794,51682885427219),(1795,311994441502579288907440308268),(1796,981894132925939847),(1797,77380661434356521475252437),(1798,896278455032389712),(1799,972863841108107399),(1800,572008833883758630),(1801,986392782737481878),(1802,1130507972356915350),(1803,76473561164685593502040221),(1804,55528894382125),(1806,1315079681447600149),(1807,1139548160517775548),(1808,4685981958661636546622),(1809,42540468506035837932592061923644448866),(1810,8449563661043385049253),(1811,51683154124870),(1812,1153061709118554327),(1813,1842030525804879918),(1814,572013783833829438),(1815,837764099563708551),(1816,14497276102),(1817,932349587208978577),(1818,391858252256043027),(1819,9335083949870810767524),(1820,9408924972111030116527),(1821,114912320618564),(1822,495453140528382039),(1823,270245118056210477),(1824,1139544861982875836),(1825,1148557008704381135),(1826,12684083248),(1827,126457663250575),(1828,1013428127954239648),(1829,1002768005627685544232784904196),(1830,1643872141999194156),(1831,468427692728123400),(1832,3837377684776531107872),(1833,4990069519723467428909853051265186),(1834,8523726907),(1835,4685981958661636603942),(1836,9482765963555997745204),(1837,62126568210477),(1838,4169459613797343174701),(1839,508967238012370989),(1840,5132071149981424160061994871103650),(1841,468429891953074246),(1842,436895898468458528),(1843,9482765964655509372982),(1844,140204713058535),(1845,119989097627488584571437060),(1846,1819524075560099884),(1847,38387564232378275183771710),(1848,9003096605238333579460),(1849,7969714098256210960517),(1850,5132024103121443089840328007811204),(1851,572019281995743291),(1852,14610298722576773791788),(1853,76471790025011701868167220),(1854,981897982156111924),(1855,1819512527802261548),(1856,17614218290707897049534109230584750124),(1857,2069021201088611412086966391554052),(1858,140754602672239),(1859,138553096519884),(1860,1035947774888738918),(1861,1148557008502694045),(1862,391858251249393671),(1863,123615875171906914477318165),(1864,9003096601389706879145),(1865,1085493417432424617),(1866,1576329145255452749),(1868,70126220505421030774726706),(1869,572019281996062807),(1870,9408915964910768808070),(1871,140200551743650),(1872,631424986976148929154229993622),(1873,2064567),(1874,1148554809681158351),(1875,247607957420766206619247853574),(1876,3136216737647807332357),(1877,1819512527668027438),(1878,2400521),(1879,1117024664285020265),(1880,3837386691973973835783),(1881,906210194089666828644727259214),(1882,91812912316438),(1883,756690505815466037),(1884,1080946933495791728),(1885,508963937866588197),(1886,74357498236005667501695111),(1887,6715317451105015078933),(1888,631419546256495266526410383522),(1889,89162190343223924555874370),(1890,17614360195764928077432756408097587204),(1891,9335183032362221281449),(1892,62128917037073),(1893,83017289097269),(1894,860289795288826018),(1895,8892407130847169839230),(1896,10773348928149528936452),(1897,9335137999111840972962),(1898,77380587593335931865112749),(1899,631425893116791524955671134353),(1900,614080526102013752174257012856),(1901,134704872775837),(1902,604186074354943536045479067816),(1903,810742502202318983),(1904,468429890140667909),(1905,1071984270166769703),(1906,8560329707623531487365),(1907,2150158270771006118239079124811820),(1908,860291444757594268),(1909,77380587431177754084917405),(1910,5132024103121443089840328007811219),(1911,38387564205351728073662512),(1912,8486204891529061244949),(1913,17181712600),(1914,1842034377115516977),(1915,467994533489602041545992814728),(1916,2292174759029812583535615030771716),(1917,7305671852795540676743),(1918,626473226744648405330503901217),(1919,32989308690452),(1920,423386197420032007),(1921,72543961905605138991079621),(1922,77380661434355421762191444),(1923,72846303851795110653861975),(1924,524943402074188374230585884756),(1925,139102919499933),(1926,9445872508948314439842),(1927,140204511256687),(1928,851279297163526299),(1929,7674732831760427630725),(1930,68916446482411162749247630),(1931,18777414461663025316191872491733532676),(1932,5192923331761572799416064630440020),(1934,51683154124822),(1935,3099179116718851145732),(1936,207992062442818172809826680838),(1937,9334836216703174738065),(1938,17614238568165740544017971682778382365),(1939,279806488991775929555141173277),(1940,53332622835741),(1941,1026906483659120673),(1943,9408979020804048846900),(1944,131398552559703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222450d85ab1031 0x19c30c481984ae 0x33941398ac11b4a 0x1a8c3158d671bd6) (w 0x147c1d883b91116 0x186604880f11122 0x12a444580fd0c59 0xf641c5884f030e)) (q (w 0x2442e484550c32 0x68c3008a4f06c6 0x95c40e883f01e2 0x1c4c3608d6f0ff6) (w 0x1a4c28f80fb0d5e 0x95e40c8c8f1122 0x2f6c300cdb10a11 0x18b60068d0e8c33))) (q (q (w 0x82e59f8e050415 0x1c9c10589851e01 0x2662105ce05167e 0x1fa240cc609077e) (w 0x3c5403584a9090e 0x244041807b015e 0x3c4584829b1892 0x1a4c41d8879102e)) (q (w 0x11a42318d7a930b 0x64c50dc817130a 0x3c4349852d0316 0x2f7c4ab4a2d9076) (w 0x12140a08bae956b 0x14b4516818b07ea 0x28b641d80f10d26 0x20ec07886931435)))) (q (q (q (w 0x2b9e14d8d249437 0x2f8a25cc47f0971 0x181432b4b238a22 0x15143dc82490b96) (w 0x185a124c5ed0b62 0x25c459cc6e504de 0x1e8c3f18ba58cc2 0x18f464e8234975f)) (q (w 0x213c35185dd0bf6 0x26f44484be98d82 0x31565158bf784ae 0xee43328cf10975) (w 0xbcc1244c9992ce 0x225c43e8c991116 0x1dcc01d86930f1e 0x31543898ab50f46))) (q (q (w 0x14b427d8445088e 0x147c07d86af0a56 0x1eb40a7803b04ae 0x270432c887c8f1f) (w 0x224422a8d8f0c0a 0x26f4360803b0a8e 0x142c28787ad04ae 0x12b43c78abd0f1e)) (q (w 0x142c27d852a8cb3 0x2b4c75c81868f1f 0x204479183630122 0x2bdc436844508ae) (w 0x27ec12449c1832e 0x92644b888b1392 0x3c479185b115cd 0x20ec43c88171292))))) (q (q (q (q (w 0x259c12449fb8bda 0x111c6d9847d09d6 0xec12b86930362 0x3ec35787130cb2) (w 0x14ac55a8da70a3e 0x9265fb852d088a 0x31ac057806b0fd1 0x205c791829b0122)) (q (w 0x65c43c844508ae 0x2fdc55e824895cf 0x2fde5158249895a 0x3c8c62ac84f1115) (w 0x20743fd83b901e2 0x1b0420683d9107e 0x18042e78d8e993b 0x6c422a852f193a))) (q (q (w 0x2fdc287850b0076 0x18dc38986c11ade 0x3ec35786930492 0x196412b85470a3e) (w 0x196624288d88493 0x1ee41b58e2d1115 0x27bc190833d13be 0x3ec37f829b112e)) (q (w 0x1a4c0c582570a3e 0x20fc0788f230122 0x64c3fd8191103a 0xee462a49df8492) (w 0x2244360845516d2 0x3c479189df0e26 0x1a4c41f881d0ff6 0x64428f80fb0d5e)))) (q (q (q (w 0x2e8a4efc2490326 0x27ec40b846908c6 0x270607889c093f7 0x2bc6d2864f0abd) (w 0xf7c1ec80670716 0x3c8c1dc80910536 0x205c78580f113f6 0x1bfc2f6883b10f2)) (q (w 0x3432327c5110d26 0x43458e87cd08ea 0x213c0c3888b01fa 0x2bdc791809106c6) (w 0x1b04349883f0ff6 0x193c389881d01e2 0x6440c989df0a4a 0x1abc12b82490316))) (q (q (w 0x377a124c51f01f6 0xb3e2f68c21059e 0x187c04682550469 0x1b0c67a809308c6) (w 0x67416786d90d8a 0x15142af83a11842 0x115c3fd86930bda 0x20fc2cc8c970a5a)) (q (w 0x20740c882570492 0x36cc1eb8e26811b 0x2c8c295852d1b4e 0x225c446803b0362) (w 0x33bc19e89ee84ab 0x3c8c11180910536 0x1d7412a81930ff6 0x147c07d86ff107e)))))) (q (q (q (q (q (w 0x3c464b8545029e 0x166434985ed011a 0x92464f82570492 0x327c37f8abc811b) (w 0x3ec2568249011a 0x173c517408d8a3e 0x78c332847d184a 0x23b207dcb0112ce)) (q (w 0x24c20acc15b02b2 0x23d20adc8bf1e0e 0x1e1c10d821d052a 0x3814105871d07de) (w 0x14b422b84471b4e 0x14ac27d82a91e02 0x87606c83e88437 0x3c84476421b8436))) (q (q (w 0x1b0436a83210493 0x3c0410d8757130a 0xec34981b10552 0x115c2228e050c6e) (w 0x39a45fc42558a5a 0x1dc0ce886284af 0x22cc43c88171e1a 0x115c07d825504ae)) (q (w 0x18dc01d808d088e 0x95629684451b4e 0x6744c2821b0ae5 0xec0468457102e) (w 0x1bfc31b852d088a 0x64478f425584aa 0xc8447682c50062 0xaa434981b10daa)))) (q (q (q (w 0x3c0412a8e050d82 0x11144c2429b8552 0x62c0c88193145a 0xb3c37f829a859f) (w 0x111c07d429b84aa 0x95c1dc8b69089e 0x6c4167819113ae 0x95431b803b0d26)) (q (w 0x355c58442558536 0x1ae44e4425781e2 0xa6e01d81b10c02 0xca4375826b18e9) (w 0x2f840ab8a4b069a 0x37fc5b4415797be 0x2eba327c4450c92 0x304c30b49df88fa))) (q (q (w 0x9ac4b38dd903d2 0x384437589710202 0x95431b834d1306 0x1db43da86be84ab) (w 0x185e4b38c9908fa 0xbd41aa88c31b01 0x238436a83410602 0xcbc01d86930d82)) (q (w 0xcac47a837104c6 0xafc046814f0f1e 0xd5629684471b4e 0x1ea446088610ac5) (w 0x1b541908371068a 0x1d5c30b89850d82 0x95434981b106aa 0x14ac2968457088a))))) (q (q (q (q (w 0xd5437f832e86ab 0x30221aac255011a 0xbd43ff88210e56 0x211c58b8bf48ac7) (w 0x158c0dc8017036e 0x62c0c88193059e 0x954046869306aa 0x56a167c25513fa)) (q (w 0x1e8c3b789891932 0x2f7c31b8b8d17b2 0xd566d38be317c2 0x1ae40ad899d0969) (w 0xd546d9861708fa 0x2f8c296852b1b4e 0x1e921aacbdf0c6e 0x198423e876f0c22))) (q (q (w 0x158e5ef89671932 0x7043338bd51501 0x29f40288e190e52 0x11f435c84b7096a) (w 0x1ba45dd8a8e8c23 0x40c05a83270e52 0x12dc25a805107a6 0x1d2429487db174a)) (q (w 0x18443d086010efa 0x40e0c88bdf0076 0xe5c23f804913a1 0x37246ec84bb07be) (w 0x56c08184470766 0xec1aa86370ac6 0x70432f8a7c8207 0xee40ad8bdb0aa2)))) (q (q (q (w 0x14a4208840d07b2 0x18dc08183e3089e 0x2340d882cf13fa 0xbe4456410384aa) (w 0x20d40788f2282b7 0x674431815b0436 0x115c436881100ee 0x40c01d808d1456)) (q (w 0xc9210dc52d088a 0x9563d182d10df2 0x234167ca2b0ebd 0x3be210dc21b0206) (w 0x43414043278766 0x1ec0b58af707f2 0x24414b8ac1014e 0x204403b8f231092))) (q (q (w 0x21b441a819301e2 0x3c7a1aac18b0a3e 0x1c4c27e439b8736 0x55c1908efd0d82) (w 0x1abc34981b111da 0x12de702818b0a3e 0x1c4c459873d1afd 0x1dc7918ed710c6)) (q (w 0x210c40f87fd13c2 0xeec1cd84b705f2 0x1abc0d88b690772 0x1154702818b0a3e) (w 0x40c349819106aa 0x13f610d8193011a 0x12dc3918c61154d 0x20c415480471dc2))))))) (q (q (q (q (q (q (w 0x3c44eb8ab3105a 0x13f406880f501ce 0x38140c8835508aa 0xec04681b105aa) (w 0x233225bc21b0206 0x212476b832105ce 0x280442387ff1182 0x27f404686af05ea)) (q (w 0x62c3498b690772 0x280227ec19308aa 0x6441aa84fd01e2 0x86c081808d096e) (w 0x218c04986348207 0x195c0ce8077146a 0x1ff445982a316fe 0x2ad41f7820b043a))) (q (q (w 0x17b417c89bd11ba 0xec28f86af0b7a 0x8740ad421b829e 0x86c4a583ef0416) (w 0x1114223845709f6 0x14b42958da71456 0x644081803b011a 0x139407d89fa8437)) (q (w 0x26f455a8db30536 0x369c10d803b0362 0x115c22381031456 0x204207dc52b0a5a) (w 0x1d5c07d883504ae 0x28ac222845706f6 0x86c081808d0a5a 0x38144e5815681f7)))) (q (q (q (w 0x252212bc2a91e02 0xec41dc86491b9a 0x11142318b690f26 0x3c8c111822d10c6) (w 0x20ec40b80f100ee 0xdec2de8693137a 0x25c46a9429b8c6e 0xa6c1a682571512)) (q (w 0x6c42de82f90326 0x62c10d8103011a 0xee44a144b781f6 0x3c44e08ed716d2) (w 0xdec41a895f1022 0x1c4c36b44fd8d26 0x3bf432186c10bba 0xe6c476832106da))) (q (q (w 0x95c78084fd08aa 0x1abc34981b10552 0x86c25b8e050a3e 0x3ec0c9808d0206) (w 0xe6e22688b284af 0x1ff44f08ed70b6a 0x2da441982f91086 0x95c4eb815b08aa)) (q (w 0x86c07d84b70326 0x40c04686930362 0xa544b98e3e81f7 0x23d41b882631bce) (w 0x1f6c64c89fd0656 0x1df43c887750f12 0x13ec4de8ab507de 0x14ac6d3844708ae))))) (q (q (q (q (w 0x64431b803b0a5a 0xb3a10dc0fb0206 0x3ec046821b0322 0xca453686568437) (w 0xcbc6ca8a7d0c0a 0x26f455a860109d6 0x1114223861713fa 0x6c4296852b1b4e)) (q (w 0x18dc2f685bd0076 0x158c2278b6884af 0x193c43144b78772 0x1dc7918b3703da) (w 0x3c434987ff1182 0x27fc07884b705ea 0x17b42de803b0d26 0x64c14d863706f6))) (q (q (w 0x40c04682570316 0x2cb212bc21b01f6 0x3c8c39584730506 0x23043ff85b50802) (w 0xbd414dc0f1108e 0x3c45b483b10772 0x64c3af84551402 0x86c12b82cf0316)) (q (w 0x40c046869301f6 0x231c17888ac81f7 0x86e07f8e6a8207 0x19e47858f1109ed) (w 0x3442bf8b731af6 0xc841b888ed068a 0x1bfc6238c0f11c2 0x95e15f86930d82)))) (q (q (q (w 0xcac3d18e7f06e1 0x3b8c17142cf8f5a 0xec425985b91d9e 0xe3c2a083d91292) (w 0x14bc30084051ca2 0x14444ab850b0a1e 0x65c57b8f0b15ce 0x3864167883b01e2)) (q (w 0x6c412b8957127a 0x142c2878511011a 0x95e01d80fb0552 0xbc62e78bb1127d) (w 0xb8c1a583470611 0x2c3c2598401930e 0xe3c332854107b2 0x386416786011ca2))) (q (q (w 0x14bc154850b0a1e 0xf641dc8930896f 0x202c078840d1dae 0x3c9c6b7882d0c02) (w 0x6c425b885d126e 0x143c01d808d0d26 0x1b0412b80fb0a16 0x173c2ea44fb8a5e)) (q (w 0x95c27d84fd8b9a 0x158e4e0883489f7 0x24dc4a58e19059e 0x143c01d84fb08aa) (w 0x95c15480fb0a16 0x24f422a84b689f7 0x95c27d895712be 0x3ec288803b0362)))))) (q (q (q (q (q (w 0x2fe45d88f2e84af 0xdc41a286f70c0a 0x33ec3498c0f0642 0x31a225bc6ff0d82) (w 0x2ec4594877d04d6 0xbe445244fb85e2 0x23425b85728bab 0x12de12b80fb0a22)) (q (w 0x154e22a87ad0aa5 0x1a417087331cfd 0x190c2ec84b30522 0x32fc016866707b2) (w 0x393c728838f0822 0x6c42a986190c02 0x14bc285850f0076 0x11546b78bad08aa))) (q (q (w 0x95c25b869302b6 0x1754360808d01f6 0x95c2b98257011a 0x95e07d8511011a) (w 0x23d41958e3f059d 0x3b3c23942cf8552 0xee4171894903be 0x10341ec83b10966)) (q (w 0x143c2978601080a 0x12de28889570a16 0x3c2c25b8af715cd 0xb3c41d80f1032e) (w 0x6c42de89bd12ae 0x143c288803b011a 0xaa412b80fb0a16 0xf64017839e896f)))) (q (q (q (w 0x347c171461187be 0x363c30884b30772 0x37943be87970fb6 0x1154285850f0a22) (w 0x15142da8b208c2f 0xee4171894303be 0x10341ec83b10966 0x143c4a582cf0c02)) (q (w 0x186629782a90a16 0x261c3ed83470eed 0xa4425983b90c36 0x18f432183d9051a) (w 0x144430b8411081a 0x2eb431ac2a90a1e 0x18662a3852f0c32 0x11544a582cf0ac5))) (q (q (w 0x143c01d81b10c32 0x3ec12b84b70a16 0x18d42974563811a 0x158c4ab895f08aa) (w 0x144401d81b1096e 0x12de12b854701f6 0x158e17c89bd1165 0x210c3fe8ed713c1)) (q (w 0x10341ec883305f2 0x6c42a989d70c02 0x2eb429786c10076 0x158c349815b1ade) (w 0x142c2888257096e 0x1b0404680fb0a1e 0x186622a815a8aa7 0x158c30c85530ae5))))) (q (q (q (q (w 0x14440468257096e 0x1eb4410425781f6 0x211c4608c5909f6 0x33ec5e28cd7117e) (w 0x12de36086370dfe 0xf7c7288ec3186d 0x2ec459485410c16 0x2d7a2a9c4550772)) (q (w 0x154c460880d033a 0x19aa178c03b05e2 0x153c2a48d9d095e 0x18f418582ab058a) (w 0xa441b8861b13d6 0x1f6c47a832b051a 0x2c22257c77d0c02 0x1ffc0ce882101e2))) (q (q (w 0x18f4787854f908e 0x115436087ad0bbe 0xbc42a9884f095e 0x143c288803b0362) (w 0x35bc12b80fb0a16 0x2eb429786930d82 0xbd445f42f188aa 0x12dc3af82f1095f)) (q (w 0x143c288803b011a 0x27f412b80fb0a16 0x1444046832f04ae 0x3792178c25701f6) (w 0x103425bc6110f2e 0x1eb46c7455387b2 0x1a8c2c6854f0c0a 0x23042a285b5109e)))) (q (q (q (w 0x115436085470076 0x154c1d883b905ea 0x6c46b7852f175a 0x142c287803b0d26) (w 0x1d7c22a86c10a8e 0x95c17880fb137a 0x144419742f1811a 0x3ec046825705e2)) (q (w 0xee473184fa84af 0x64462c882e85e3 0x3164795455390c2 0x335c2a982f110ba) (w 0xec31b86ff19f6 0x1494285850f0a22 0x158e36080fb04ae 0x379438e821b0971))) (q (q (w 0x1ebc1ec8397071e 0x2de43be44b98772 0x7a437d876d0c0a 0xb8c1708267068a) (w 0x182e5d684b30776 0x18b479183631abd 0x20bc6d4880d01e2 0x261a308c6c110c2)) (q (w 0x37943d1821b1cfe 0x182c1ec8397071e 0x2eb425c86110d46 0x6440c98e1906aa) (w 0x142c287803b011a 0x3ec12b85250316 0xd562b182a90d82 0x24414b8ef70f4d)))))))) (q (q (q (q (q (q (q (w 0x18b403b8f2317e2 0x20b440580f11e16 0x185c20281910326 0xd54499885d126e) (w 0x2340d882a90ac6 0x95c0c580fb0076 0xbc45fc43558d82 0x1b0431b86ff19f6)) (q (w 0xf84016855485e3 0x182c38e8667072e 0xe3e3b781bf0776 0x86c2ec804b1559) (w 0xf641ef839700d2 0xe3e01d872f071e 0x1f746f285df1d65 0x12e430886a3071e))) (q (q (w 0xec178815b175a 0x62c285850f0a22 0x23407d86c10a4a 0xd5412b81910326) (w 0xbc604683550baa 0x3c7c1aac47f1c69 0x1c6a1c7c3b90f5e 0xd56034872d06aa)) (q (w 0xe5e1d884b31591 0xe3c0348ead1da1 0x1ebc1ec83df005e 0x154a2b1c2a90772) (w 0x1b0437f8cfb19ae 0xa1c07e8eb48aa7 0x24414b862f1c66 0x10145848e8906c6)))) (q (q (q (w 0x20bc30b80f11e16 0x250c430880d127e 0x3b5a2eac03b0362 0x276c41a881101a2) (w 0x157c0da81bd17d2 0xe5c1ec838b0e62 0x17542a285b50d46 0x6440c985630aa6)) (q (w 0x23434981b10552 0x3ec12b85250316 0xd52178c2f10a8e 0x1ebc1ec83df005e) (w 0x229a1aac03b0772 0xbe442187fd1dae 0x64c4eb83551066 0x2340d882f10322))) (q (q (w 0xbc607d82570a4a 0x10e433a867d0b2d 0x1542368c391afe 0x286c43181ed0e26) (w 0x3c478580771e46 0x6440c9883b102e 0x1a4c49e84b91292 0xec046851f0d5e)) (q (w 0x255c12b85250316 0x3ec28882f110f2 0x30e421c84728bab 0x7b4389805508da) (w 0x3c8c4fd85b510c6 0x3c4785894900ee 0x64c41d8563102e 0x6c42ea85470322))))) (q (q (q (q (w 0x62c046851f0d5e 0xbc443c82570a4a 0xbc42b980fb0a22 0xbc607d8511011a) (w 0x158e31782851581 0x1ffc2a7872b1209 0x6440c98a0105ea 0xbc412b818b011a)) (q (w 0x3ec288808d065e 0x3aac16840fb85e2 0x140c12a42578f46 0x140e37f8cda85e3) (w 0xb1a124c2a90491 0xec42be45d59dce 0xbae175801e8c17 0x257a308c5a501f5))) (q (q (w 0x26f447b46178b5a 0x1b0437f8cfb01f6 0x186e68e80fa8c33 0x11f406c820b07dd) (w 0x270425a88351bba 0x3ec4a583d7088e 0x369c07d85ad000a 0x82e07d8c7f0a5a)) (q (w 0x157a31acd6301f5 0x1e12327c417082a 0xb3c41a80f1032e 0x1b044a5886d109e) (w 0x1446385450782 0x143c28586350b5a 0x3ec2cc808d0416 0x3ec30c861b1bf6)))) (q (q (q (w 0xaa474c8b508417 0x23dc5a980fb0b32 0x27b2167c20b01f6 0x14441a6852d07ae) (w 0x343a30cc8c11292 0xb1406883210c8e 0xf0425682a913b6 0x23407d85990a8a)) (q (w 0xf5c4ef84b48c6b 0x1444591852d1b4e 0x6f431a88c3119a 0xb3c2f686191842) (w 0x82c00280fb0d26 0x229a167c6370c22 0xb3c44c88b3089a 0x184410580fb0b32))) (q (q (w 0x16b428b895e859f 0x186c10580fb0b32 0x19dc5b9420b859e 0xf5e6d2855e859f) (w 0x82e10582f90119 0x14447808e0502ad 0x229c15489bd1292 0x3ec47b85a50362)) (q (w 0x3ec0468a9905f2 0x3a642a98b508a2f 0x3ec2cc8b610552 0x18d41cd45538ad6) (w 0xc1c2f68c21037a 0x166404686930aa6 0x25c4521430781f6 0xa6c28883450762)))))) (q (q (q (q (q (w 0x153c5a9832f165a 0x1ffc078872b1dae 0x23418388471042 0x64c0c8818b01f6) (w 0xa6e28b856b0416 0xa6a183c5ab1059 0x20d214dc08d05f2 0x3b5c408439b8b5a)) (q (w 0x56a28bc5ad10da 0x1b5419082e70b5a 0x191c28b86170e26 0x15141e0839b01e2) (w 0x147c35786931ac6 0x64c0c8818b0b32 0x3ec14d820b1a3a 0x252207dc4ad011a))) (q (q (w 0xbd4046420b8b4a 0x1c3c443408d81f6 0x23444340fb811a 0x3dc26e88e88537) (w 0x145e26e8ef285cf 0x102c3be454f8536 0xa443b68b310c82 0xd3c1a68dbd03ce)) (q (w 0x197c027897b0692 0x3094576857d1b2a 0x224444b842f0c0e 0x327c1dc887f111a) (w 0xa6c07d854f0e02 0x5b429e40fb9116 0x239c6588d7f0cf2 0x1a4c360870110de)))) (q (q (q (w 0x1c045128d1a82db 0x153e2428a908817 0x19aa2a9ce9b118d 0x2ec471686df0962) (w 0x1c6415486118a82 0x18660468505069a 0x184230dcb951639 0xb6e594861b05b6)) (q (w 0xbe44514635869a 0x2d9404686190c8f 0x312a30cc08d1242 0x2484282808d0c6a) (w 0xd5230cc08d0c32 0x18e614986358c72 0x23442c812b1c45 0x15045d886050c8e))) (q (q (w 0x2344e7892101f6 0x1bac2598d988d7f 0x24bc303886b069a 0x3ec30c89290d7e) (w 0x141235fc08d1242 0x1afe07d86bf011a 0x10cc23e8cbf07dd 0x1ca616e8347163a)) (q (w 0xcac0c5862d1055 0x1ca41b783750642 0xec5d88b290c72 0x24a46b68819124a) (w 0xaa470c812b0a82 0x1ca630c808d1242 0x2c7423e8cbf1881 0x191a395c2dd1622))))) (q (q (q (q (w 0x186438986c10e52 0x1afc28286af011a 0x186607d808d139e 0x1dec391821b18c5) (w 0x2ca235fc3471cfe 0x257c4ab88190e56 0x18e41b74729869a 0x257c41d8bb10656)) (q (w 0x19fc190862c8c73 0x53c07889f70492 0x2e1c17086110c72 0xec04681b10e52) (w 0x13740cf82a90f5e 0xb6c2b942498e1e 0x92401d808d0e52 0x137407d870f02da))) (q (q (w 0x12cc2bb42498c32 0x366437386eb0cbe 0x24dc49e8607069a 0x1374124870f02da) (w 0x1c3c30c42498c32 0x13740b6832e8967 0x12cc124861901f6 0x12bc17a855282db)) (q (w 0x3ec12484b302da 0x5b43878b4682db 0x15fc3c9416d8c32 0x2a12124cc4b125e) (w 0xdee31b837b1816 0x271c3118ed51dd1 0x24bc2b687930492 0x16f42f68c4b06f6)))) (q (q (q (w 0xf72124c2bf0d26 0x1a41dc8451073e 0x1e541688643031a 0x1c8c14882450e5a) (w 0x34c35f871b0e2e 0xcac10e88ed058a 0xd2c492803b0a8e 0xe3a1cfc7af0552)) (q (w 0xaa447682c50062 0x11146ab8808871f 0x17ec3218b350f0a 0xc841b38d0f0bba) (w 0xe7c4158dfd071e 0x23409588590362 0xd9e360808d0a0a 0x1dc77d8c3910c5))) (q (q (w 0x17ec04587f30f0a 0x3e407581790bf2 0xcac4158dfd1a1e 0x77c75380fd0642) (w 0x4ac5c387af0c36 0x24942a382a9146e 0xd9c282808d10b2 0xec494892f0d82)) (q (w 0x3ec0b6808d0492 0x365c67a84a286cf 0x273438084dd1b7e 0xe3e5c485fb0d26) (w 0x273419088ed01a2 0x309c67a439f8d26 0x121c24283a70fd2 0x23b406889f70946))))))) (q (q (q (q (q (q (w 0x12be26e883b0656 0x380c3f4806f13e5 0x67c25780f114c6 0x33621cfc39f09ba) (w 0x3d400f8cf50806 0xe3c6df8d9701ce 0x1a4c4e6870109ba 0xe3e5c485fb0bf2)) (q (w 0x3ec0b6839f065e 0x2341248d1d06ce 0x15f2124c16d01f6 0x1412197caed05ba) (w 0xe7e0468367869a 0xf042228a350115 0x19f43f983d9012e 0x5e420283911b8a))) (q (q (w 0x2bdc7858d0f01f2 0x20ac6fe8d9b0e46 0xc8419583291d56 0x1ebc5c38ea718fa) (w 0x151c1548c610256 0x16f41dc8859124a 0x2341cf8e2d0bda 0x25ea07cc08d0a0a)) (q (w 0x181c612865f06ce 0x3ec04680f91252 0x3e6124803b02da 0x1c8a1b3c70b06f5) (w 0x3aac6cd83d90722 0x12c429a80b9088a 0x318438c83b91c5a 0xd345c387af0552)))) (q (q (q (w 0x67c7538c7d0652 0xd3415487af170e 0x2fc4bb82c68173 0x2c7402489d105ea) (w 0x2b5406880f108ea 0xf641c5802f0946 0xee429a844507be 0xec05c819f09ba)) (q (w 0x3e4124854709ba 0x2cc2017c0fb02da 0x1db4148877d0bc6 0x15f402781e71b7a) (w 0x36541dc842f15da 0x2e61a783490c0e 0x3ec2d2802f0c8d 0x38840ad40bf811a))) (q (q (w 0x174405c40f9869a 0x40c7108607184a 0xec1c7857301f2 0x2fc1b385a5005e) (w 0x31f2017c0fb02da 0x295c59840b98556 0x117205fc2910652 0x3e610b828d1a2a)) (q (w 0x1c3c081c7011c15 0xbc04689231292 0x234387892282b7 0x65441e416d805e) (w 0x1c641a68329009e 0x23020cac9d51496 0x3ec0ca81e785ea 0x56c046893f11be))))) (q (q (q (q (w 0xbc498816d1286 0x5b614489b082b7 0x56c0cac2f9114d 0x3e20adc02f01f6) (w 0x55c63a85150c1e 0x13c07f83230652 0x79c525871913aa 0x24fc46f81b1085e)) (q (w 0x25241b389430a8e 0x56c0468923071e 0x3ec0ca802f01f6 0x55e47b80f9805e) (w 0x3e40ab83671a39 0x23407d802f1246 0x3e61a28b72805f 0x28dc1b78f1705c1))) (q (q (w 0x15ac5b2892901f2 0x24bc351829b11ae 0x23445182a9005e 0x1e423e8e8081f3) (w 0x104c10d8b491d1a 0x5640aa877b0e46 0xddc1a3834b1cfe 0xaa470c821d06de)) (q (w 0x3ee19588ed01a6 0x32fc0258d5d13d5 0xeec5a482e308fa 0x1c8c3bd81011d1a) (w 0x38641b882d1068e 0x3a0c17041558552 0xa340aa836b146e 0x15ac07c8dc701f6)))) (q (q (q (w 0x248449288d7005e 0x34c10e82a9125e 0x234451832b11da 0x3e6046829b0a0a) (w 0x312c316884f149d 0x1b0442c8dfd1baa 0x3e441580f1125e 0x12ea07cc02f011a)) (q (w 0x1b740ee40fb864e 0x3e6046802f01f2 0x16ac07c82f90535 0x2dd207cc08d1242) (w 0x234357870f0206 0x3e2081c0f9005e 0x1c0444b41558e1e 0x3e4081815505ce))) (q (q (w 0x566572853482af 0x9fc1698f030642 0x3dc26e80130086 0x121434186870cf2) (w 0xd3435785c919c6 0xc841a6815882b7 0x315c1d686d9082a 0xbc349815702b6)) (q (w 0x137407b84a305e6 0x3e40818ce30cfe 0x40c179887d02aa 0x55633f862c81f3) (w 0x3e607c82f90205 0x40e36086a31a31 0x31320abc6cf1db9 0x2d478f415980d6)))))) (q (q (q (q (q (w 0x1b642ae82d282b7 0x18a432c8dc4832b 0x1b042a28e370df6 0x1e120f3c35b0d46) (w 0xb14195882b1bfa 0x4ac15481e7037a 0x23442c80f9005e 0x3547608505045a)) (q (w 0xf0404688591146 0xbc07c85450b6a 0x352095c29b05f2 0x3e4017808d071e) (w 0xe0c0fb8334811b 0xe9c67a8195107e 0x19fc3438487090a 0x3dc67184a30cf2))) (q (q (w 0x3e42a2869309ba 0xbe095808d005e 0xbc17c808d0255 0x2b82046c893005f) (w 0x35601788930d62 0x2af44488627112d 0x1c1c25688871116 0xbc06a88930dfa)) (q (w 0x311c4bc8d5481ab 0x1c1c26f88030e0e 0x3e606a85c50b86 0x225c095c34d1c59) (w 0x12b4443888b157a 0x171417b887d01f2 0x1c843c140d581aa 0x28429d40f9852a)))) (q (q (q (w 0x1c2444940a189ba 0x354387802f0142 0x3563518b728143 0x2842db869f15c1) (w 0x3520cac08d0e0e 0x238447380f10b22 0x23426f82fb032a 0x3c447440d58142)) (q (w 0x35606a889683cf 0x20720f3c4df03cd 0x6540f3889109e6 0x221c06a8511011a) (w 0x79e6b2889681ab 0x11542568abd1e51 0x3f467441f79122 0x21f414182850e32))) (q (q (w 0x293c35982f70242 0x12143ae862d066e 0x2ecc531867f0d06 0x225c0fb881d01e2) (w 0x1bf4050883f10f6 0x65444382fb09be 0x282046c08d01aa 0xbc449808d024e)) (q (w 0x1aec1a886e8811b 0x1ddc19182c48143 0x7a46d6876d0386 0xb8408080d59c32) (w 0x4861548a37170e 0x49e4a5845509f9 0x2cea0cac3931801 0x19cc26241f78c3e))))) (q (q (q (q (w 0x87623a84ce842f 0x26e2124ca290931 0x7ea14dcc65084e 0xb4e2c7858d00c6) (w 0x2f5a173c70110e5 0xf3a179c3930b3e 0x13d448343279a56 0x240219bcb550b5a)) (q (w 0x33ec78288ff1e62 0x361c090435b950a 0x1bd447f8345146e 0x24045f586a30d22) (w 0x241c237809d06aa 0xec1fa83fb06b6 0x135c47d88511206 0x1b0c77984dd066e))) (q (q (w 0x2760cf8539088a 0x1774302863d120d 0x227c3688c7b1822 0xcdc428809d13d2) (w 0x11143618ef309ba 0x268204ec19f0a72 0x388448081dd05f2 0x243426b88fb0a3e)) (q (w 0x6345f3435b89ba 0x27c434d88270daa 0x201416d890103ba 0x241c54281a111fe) (w 0x274486834d06b6 0xcdc26b88fb0a3e 0x2763618ef309ba 0x27445c82f51341)))) (q (q (q (w 0x276779851f09ba 0xd920d0c2f51109 0x6ec34442db8506 0x6c445043378372) (w 0x1044f3435b913e 0xbc44140419236 0xbc0d887e086f7 0xe461c98bd6871f)) (q (w 0xe7e44181b11109 0x31421ddc6ad1ab1 0x165a209cc170362 0x10be35484c50d06) (w 0x2ff2257c6830989 0x7c1e744b18d4a 0x19b44cb44b3886e 0x85e336821689fb))) (q (q (w 0x1b42282c67516f5 0x154e28284fd0f02 0x1576289860d0dd5 0x15b631483c519c9) (w 0x1c4a117c6a5045d 0x15ce36b86d90d82 0x1a7c2a285b30b19 0x2d9c0318df28b23)) (q (w 0x17162dc8e608b6f 0x17461c283870989 0x181430e86e70fd1 0x184617e87cc8bc7) (w 0xd141a6822f0fd1 0x22ec0d888b88c33 0x10cc3ec85ea8c3f 0x114e2298b788c73))))))))) (q (q (q (q (q (q (q (q (w 0x1592313c5110c4d 0x67440246478b66 0x6c401788fc8cb3 0x2284017835a8d37) (w 0x6ec0db8b2686b7 0x5c01086108d63 0x94a359c871003a 0x843e642538bda)) (q (w 0xcda367c01d002e 0x153219bc4830d26 0x8cc6ce8c5b0a42 0x21446668393148a) (w 0x198417c8825066e 0x178c27786630cbe 0x1fbc1a686eb18e6 0x1f7c3678ab705ea))) (q (q (w 0x6d443c8afd04a6 0xec4433884b0456 0x1aa42c786050b26 0x5c43a838f0fda) (w 0x6dc0dd801d0042 0x1c0426b853c8bc7 0x37040c5844510b2 0x85414483750c82)) (q (w 0x1fb40db81b500ee 0x16b456f87f9071e 0x1f3400e80170042 0x14f600e8021002e) (w 0xce4148838d0c71 0x11546e0863d07b2 0x1fbc42c834b068e 0x14f41a28bfb045e)))) (q (q (q (w 0x21b419b85ad10a2 0x18142f1861d0d82 0x1aa42c9858f0762 0x6e443a838f0fda) (w 0x5c43381bb036e 0x14f64308021003a 0x5c01085b50f99 0x103449a45e3803a)) (q (w 0x1fac2dc87cc8e53 0x1cbe1c788748e57 0x7400b873390aa 0x2874264473d8042) (w 0x1f8426a8483095a 0x1d7e00e8021002e 0x21723b7c6c1066d 0x11146d183390ace))) (q (q (w 0xf6422a872a8f03 0x842f187df0726 0x178e2cc801d002e 0x31e429a878110d9) (w 0x362c33984031bd2 0x135c644819f0016 0x5c43a85e310b2 0xec435481bb036a)) (q (w 0x14620ddc491078a 0xbe43e6472b933e 0x28740dd47819086 0x1aa4358875f095a) (w 0x5c29e873d10c2 0xd345fd87ee8377 0xd346cc46b1868a 0x131c3f780fd0e7b))))) (q (q (q (q (w 0x5c01084d71a8e 0x10143be475f803a 0x11041e184030f32 0xd944c08ce900a2) (w 0x212c118822b0fde 0x7400b802110ce 0x1e0e17a87cc80a3 0x178c267848900a2)) (q (w 0xcdc2898851143a 0x21dc37386eb1422 0x1d7c42c84ad036e 0x21842c0887510f2) (w 0x6ec302853d18e2 0x14600e80170042 0x5c0dc80210d61 0x21e402881b7003a))) (q (q (w 0x6ec29e88610b02 0x13c05a80d480a3 0xaa416f88ed130e 0x3a2c3f787df104a) (w 0x20fc40d82f50b6a 0x28ac146819106da 0x7400b80211b82 0x166443088671096)) (q (w 0x135c0d4853681ab 0x316c56841b98e02 0x12b4433884b01aa 0x16d43ef85df0dba) (w 0x115441f863d10c2 0x8400b801d0b32 0xdac627825681ab 0x177c4128b8b01aa)))) (q (q (q (w 0x1fbc3ef82f90726 0xa3441f82f50b6a 0x216422a8dc10c7a 0x214456f87f90372) (w 0x14430e876f10da 0x5c433884b10ea 0x7430285990042 0x218429e81bb0b02)) (q (w 0x7400b80210e66 0x5c010872e80a3 0x317a06ac6b3003a 0x64469141b998ca) (w 0x266c42b8ab28377 0x13542418a1f10ea 0x7401080170fc2 0x7400b80210fda))) (q (q (w 0x7400b80210f02 0x7400b8780866f 0x17e42b3453d8042 0x1b0437f878a8b03) (w 0x5c01087828bc7 0x746e846b1803a 0x32397c3f10ad6 0x1cce60786d90bf2)) (q (w 0xaa406b80df0451 0xc8439988748ebf 0x206c097875f11da 0x19cc16f8ccd03ca) (w 0x1cbc1e784cf0cfe 0xcdc028856b1096 0xd141f887ef0552 0x8c41b281110d4a)))))) (q (q (q (q (q (w 0x1fb4115853d0d62 0x5c01086b301aa 0x374559472f803a 0x843978197004a) (w 0x1ac419b801d002e 0x1af2397c0d50a7a 0xd34617837d1422 0x1bfc385887910b2)) (q (w 0x1014433884b140e 0x15dc21589ea8d7b 0x181c4fa865f0d72 0x219c425834d12f6) (w 0x1a9436086fa8edf 0x18c43b787818fd2 0x3aac21986bd10da 0xc84191832910ea))) (q (q (w 0x15ac433822b11da 0x1694630840507e2 0x7400b87ef0552 0x292c3c0476f8042) (w 0x1c8c35e81e50c62 0xca475588750866 0x5c01083210646 0x219c425822b003a)) (q (w 0xb8a35ec3f10ad6 0x1c740e381e51082 0x219c425877b0eca 0x3a841e78d748f03) (w 0x1a941bb818b143a 0x7401080170fda 0x28dc0f2875e8f13 0x8e43c083470f17)))) (q (q (q (w 0x37c35e8a411096 0xaa4630876f01ae 0x1fb4028872f0b4a 0x14f435887ef066e) (w 0x7400b86b301aa 0x1e243f447918042 0xfc42b587911362 0x1dbc06b80df0d7a)) (q (w 0x169419b82a918c2 0x14f435887ef0e5e 0x1acc02880d50fda 0x1e2600e80170042) (w 0x16f415180770429 0x3864674885d0136 0xdbc1a38781143a 0x1af452087890f22))) (q (q (w 0x31843b780d701be 0xfd4367872f0b4a 0x8ac0db81b507e2 0xcdc3f680510462) (w 0x35435887ef0552 0x8400e80170d66 0x11046bb41b78a7a 0x334a115c6a5087e)) (q (w 0x1af600e8403079e 0x1af41fd822b19d1 0x841a2834d0fd2 0x8c6118801d002e) (w 0x23b2115c22b030d 0x8c419b884b0f16 0x1ac43f781b7143a 0x15ac06a87ed0a7a))))) (q (q (q (q (w 0x5c01086b300a2 0x2e0c20146bd803a 0x2b3476584c68807 0x135c30c81a50806) (w 0x8400e80170fde 0x1b3e23d8aee8c33 0x206a0e4c0d70391 0x1af443a832b0806)) (q (w 0x3543f681b70a7a 0x100e00e80170042 0x1d7c0018bcf1da1 0x1c9451b81e515de) (w 0x2e7c3bd87651d56 0x108c43384331096 0x1fbc1548c610806 0x206c30c885900a2))) (q (q (w 0xca435888750656 0x6dc29e86bd0646 0x1acc06a83370fda 0xcde00e80170042) (w 0x6dc19b8a1d0461 0x3543f686b10fde 0x8435980510ad6 0x15f200bc01d002e)) (q (w 0x126200ec1e5077a 0xf3a010c0d708f6 0x10540584051886e 0x322206ac3ab083a) (w 0x47c20341b78906 0xcde26b8e308463 0x14f600b8403870a 0x186635284d70ba1)))) (q (q (q (w 0x5c1c38385099d 0xcc3af8c3c8d63 0x19845e68499092e 0x25ec6cc85230cbe) (w 0x1f9c4cd87e113ea 0x1fc43f485a10c0e 0x1aa435287ef11e2 0x287435886ad0d42)) (q (w 0x14f46e281910fea 0xfcc1fc83ff06f2 0x1fa229ec4ad002e 0x1ab435287ef069a) (w 0x1ace50e84ce8d63 0xe1429e86b1095a 0x209229ec017070e 0x266c18d80250656))) (q (q (w 0xe1c1c286b28d7b 0x5c352872f895a 0x135c5158dc48edf 0xffc1fc83f30a7a) (w 0x260c3f74781802e 0x131426386ad01fa 0x5c1c383850f02 0x37123c0c76f0fd2)) (q (w 0x27ac3f084d71756 0x10ac35e8291098e 0x15dc1b8837501fa 0x197c2778c6105c2) (w 0x1f9c4bd8c030cc6 0xde43e285a10c0e 0xfcc29e83850706 0x1e0400b83ff07f2))))))) (q (q (q (q (q (q (w 0x2342277c76f0fd2 0x1fbc3f884ef0d42 0xfcc39786ad0d52 0x13be00b83ff07f2) (w 0xe1427786b10d65 0x13be2568017070e 0x14f622884490e55 0x128a358c6611965)) (q (w 0xe3c3f346b389ba 0x13bc60b861111e2 0x5c1ff83f907e6 0x13be0cf8c26871f) (w 0x1b1c3648a6719c9 0x33ec30e85b90cfa 0x1b1c45b46bd8e0a 0x1e063808ef28edf))) (q (q (w 0xb1416380df038d 0x23ea155c3230556 0x1fb23c4c4dd0726 0x28523c5c06f00ea) (w 0x34da3c8cccd01ba 0x38123c9c70509ba 0x125a3cac1bf1d86 0x143c3d1479790d2)) (q (w 0x7de1e281f68f4f 0x1ed6058843b014d 0x131a25dc50f0975 0x1a0406747dd887a) (w 0x1fd675e827e8d03 0x1fe6123823f06ed 0x2bda405c54511a9 0xd0c0bc4819832e)))) (q (q (q (w 0x3894738417382e6 0x2ef21a1c69104a6 0xe2c68b481b8892 0x151432348338936) (w 0x2ecc4b246478d1a 0x1aca41ec32b1076 0x162c2c846b381e2 0xe122c5c5451b86)) (q (w 0x196a064c03f0192 0xe8425145918e0a 0x119c2308e7c8cb7 0x21063438c8888cf) (w 0x2092424c0ed0265 0x1ad2425c1150216 0x282c17746b589b2 0x15e42bb81df0762))) (q (q (w 0x15e670688a485df 0x330408e81190ba1 0x215e6b88cb28ba3 0x178459882391969) (w 0x219e08884ce90c3 0xebc20e80390161 0x11a473e43a98752 0x163c0318a6890d3)) (q (w 0x4fc0b840638b1a 0x21b615d80ce90d7 0x1294062c0c50991 0x21ce35486970906) (w 0x39c20fbc6a903ed 0x21e667a88778bde 0x378477288731049 0x16641fb854510f6))))) (q (q (q (q (w 0x1a0427b48b796c2 0x120c24f8cf50292 0x52473d88b08293 0x4640fb85a50b56) (w 0x16646f08ee5104a 0x15142d688ad10f6 0x46645b8b6107ee 0x20941e5884b0995)) (q (w 0x16d443d41498d52 0x2c641e7449f8abe 0x6445f346819a86 0x1b0c40f88a30db2) (w 0xd9e34b899b06ce 0x22de08f86ad099d 0x13744508011113d 0x1ab464648d589ae))) (q (q (w 0x17b41a1887a91bb 0x32221a1c3f716c2 0x44400548df8d52 0x1b6e4be86da91cf) (w 0x1b6a474c34d1131 0x239a36dc439086e 0x11b2473c6a109b2 0x39ba482c3f507f6)) (q (w 0xec41a689358c0e 0x212c46e84c71132 0x12141fd82e71166 0xd6c2d0856b0c6e) (w 0x18dc4828cd509a2 0x3932482c8af06b6 0x24fe5dd85e90c2a 0x24fc2ae860f1bad)))) (q (q (q (w 0x24fe2a88555048a 0x2b0c45788d51de5 0x25e65e68c6292e7 0x140427b8141103d) (w 0x64c1ba497d8a5e 0x26160498e7c9303 0x3b4a4c4c6a51785 0x39f46dd86d71db6)) (q (w 0x265e4218a4f140e 0x2a924cec6231311 0x16c40fb499f871a 0x1aec1a7843283ef) (w 0xf6421686eb0dca 0x17a428984470fb2 0x18dc454889b1776 0xc40268d289343))) (q (q (w 0x11ec24e83e107b2 0x268411984ff0b2a 0x226c6578551048a 0x2b0c45785ab1716) (w 0x268659c86e88467 0x1c1e183d90a42 0x1ce43cd87db01c2 0x3863bc87a50efa)) (q (w 0x111c372842d07b1 0xf0c1ee49b98a26 0x3843cd80010056 0x32cc28089b90f4a) (w 0x19942a0899f148a 0x29ec5c582330cbe 0xd6c25688a91136 0x22bc45285ab0c6e)))))) (q (q (q (q (q (w 0x1ac05440019586 0x62c0c787fd0153 0x15541228bbb171a 0x229c2a08bd70372) (w 0x20942028415083a 0x275c1c583ad0292 0x12942508cc501ce 0x227c4f4848309aa)) (q (w 0x22942d5889b0002 0x2b0c457863706b6 0x228c72c897281c3 0x22bc45285ab01c2) (w 0x1e02070c6371586 0x52656188af11aa 0xd6c2f98add0da1 0x38445986ff0d82))) (q (q (w 0x1a020c7cac3115e 0x1a940c78e7d19f6 0x1b0456188af06b6 0x63e07088b30dfe) (w 0x113c2238bbb14a9 0x8d411b81910a5e 0x226c2728a13063a 0x19cc35286370b56)) (q (w 0x18944218bc71a82 0x1bfc360835b1312 0x8ce2808ac3115e 0x29541b98b8b0c75) (w 0xc840c8852f088e 0x8cc73e85f30dae 0xd144cb881f0a02 0x226c4c48bc70c4a)))) (q (q (q (w 0x22bc37f835b0b56 0x135444f8a7b1586 0x524451835b031e 0x22942d580e11166) (w 0x32b2070cac3115e 0x113c52a87971716 0x526295852f084e 0xf641f0804d0785)) (q (w 0x8c60cc8230831f 0x8ce28984470a51 0xc762a285b51bc1 0x35b42298de313d5) (w 0xdce303854110c2 0x26d231dc3cb1a11 0x135424884ad0dba 0x2bec07046d18222))) (q (q (w 0x17b41b348618d26 0x34bc43080e11cfa 0x129407a80e7104a 0x22641a6887b1162) (w 0x132433686d11166 0xd9e08884d50906 0xd9a368c0f11419 0x1aa42644367943e)) (q (w 0xec451984a090c3 0x135424184551c62 0x1a4c1b388ad0232 0x241425941199162) (w 0x1aa429a88a7082a 0x120c19b8c89033e 0x4644518d8d09aa 0x1abc1b388ad1162))))) (q (q (q (q (w 0x9042ab4119938a 0x7ac3aa818086cf 0x66408e808f14e2 0x39b45dc837491ab) (w 0x8ee11d8374920b 0x11542ae83731b1d 0x22a444d88ad1696 0x311a1b9ca11114e)) (q (w 0xa0c51c49738dfe 0x265e36086f51a82 0x3b324dac6930dfe 0xa0c31949c1862e) (w 0x15142da83c0939f 0xf420e83aa8783 0xa6e212829a883b 0x92e187824b1d99))) (q (q (w 0x2472212c56b09f5 0x289a27dc90b0022 0xe3c3f549d1891a 0x1aac1e5888e8fd7) (w 0x223e2448a608d57 0x76400c83a50b01 0xe942b345818d32 0x35224eac69903b2)) (q (w 0x7a4ebc69903aa 0x2aa3b7c6290ede 0x2a4a055c09308c2 0x33d42af49df80d6) (w 0x27a664f889293c3 0x27b644280111105 0x246a4f0c69713c1 0x191a4f7c9090362)))) (q (q (q (w 0x151467a89e11a72 0xe4c52a49f18b66 0x27fe0cf853493f7 0x32f22c5c5b30b15) (w 0x1c044cb4a0b8d2e 0x2c6cf4a0d8d22 0x289609f81849437 0x349a020c68b0081)) (q (w 0x15ac2c54a278d16 0x3260da80c88b17 0x1e220dac1a31539 0x1ab45fd478989ae) (w 0x1b4626e86d09453 0x16ea3dcc6910f71 0x19cc20545bb8d1a 0x28b62d58c828817))) (q (q (w 0x171231cc5cd0c71 0x1aa42e845c58cea 0x28ce00b8cce8ba3 0x3882203c199080d) (w 0x1b340ab4a358b46 0x1b36360873282af 0x1e5a1d9c3b30975 0x2cfc5a444bb8726)) (q (w 0x1e5e0cc8f088e67 0x3ea177c6ad05dd 0xec3af40fb967e 0xbc60c882f08ebf) (w 0x28e648f89b11175 0x24ea521c5a5128d 0x5ca52bc9470b3a 0xe145b34a6192ea)))))))) (q (q (q (q (q (w 0x2e8c011801f0032 0x163c13982d294cf 0x1b1c67d4a698cae 0x282459e4a6d8e0a) (w 0x5c50446a78d4e 0x29ac139858e9413 0x2fc253ec6a30cfa 0x117c2328a670b56)) (q (w 0x166430e8a6d049e 0x89611287050dba 0x7fc26682ed0de9 0x6401c86c7042a) (w 0x117c23283ab0026 0x17c474981cd0cba 0x89464b88f7053e 0x7fe38285990446))) (q (q (w 0x1bdc4d58e3914d5 0x5c30e86bd19f6 0x6940bc42258e0a 0x169474442ed81a2) (w 0x5c74f86f6899b 0x4424881ff0e0a 0x299e2d2882e8cbb 0x7fc540c0171d3d)) (q (w 0x2002547c0110922 0x133431282350296 0x19e4112865d0c46 0x12440ff8a8f167a) (w 0x52e3828011002e 0x1c14232819f0a71 0x16b44ae414b8296 0x7c02e8a1883ff)))) (q (q (q (w 0x643f54225879a 0x6c40a581fe899b 0x2f2c335414b8022 0x7445df4623918a) (w 0x19762a286990e96 0x200600881b103fd 0x270a462c1b11b5d 0x1dd474781bf043e)) (q (w 0x376416a80050552 0x11ac59741bf88ee 0x20e40b9808b0546 0x34406e819f00de) (w 0xe341d589c31d26 0x334435c83ef080a 0x12446ec81bf035e 0x11c009880108ee))) (q (q (w 0x254c16a80050a8e 0x4c32e856b0362 0x231424880110b32 0x22c40a581b112ca) (w 0x16640d884910cba 0x6c444a80130022 0x440d88b62843f 0x268210fc21f08d7)) (q (w 0x25043f283ef0a2a 0x107409f82428a2b 0xc8412f82ed02ea 0x151c525896903d2) (w 0x37441c80d1033e 0x35c06f871b0eda 0x6fc28a838d1386 0x12b46be88cb0bb2))))) (q (q (q (w 0x37644a9821f0a8a 0x18dc2b5896508ee 0x21d444a82f91162 0x16640a5880108d6) (w 0x6c447984910022 0x52c0d88a428297 0xeec3f7414b8022 0x23fa0dfc385070e)) (q (w 0x113c732421f8362 0x5e412880448487 0xcda176c41502e6 0x368c53443bb8762) (w 0x151435481d903a2 0x1a642d88e711842 0x6c4017890088d7 0x1f9631c863c8a2b))) (q (q (w 0x136c400c7091de5 0x6c44808515128a 0x3c66f48c59226 0x250633f867507e2) (w 0x14d47448437066d 0x25a6462819b1706 0x3c49881691c3d 0x17413683391a7e)) (q (w 0xcdc08883b100a2 0x24042228de91286 0x231412684151b1a 0x34dc38589690336) (w 0x12d3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,626470506071560215876713750580),(2,1491011),(4,32040223829836485148057604),(5,1108005919353659542),(6,72544293960492768682025108),(7,138003206561927),(8,66527433515093),(11,163),(12,119860593524869),(14,495453140528062471),(15,119860593524871),(16,50583239565331),(17,119860593524883),(18,702641815212294172),(23,139102516093015),(27,1040433780048076967),(29,67),(32,139104664338552),(40,126457864577158),(42,9445872493557030953108),(49,74357719601440902302056625),(60,508963938873499696),(70,1139536064345866327),(78,9445872500154771120212),(80,69825297080375),(84,936836693155217543),(85,8301967175058919096456),(86,53332622876701),(92,3689646084756466712582),(95,38387859393793700307288109),(97,105015642783906),(98,9076770979996205490323),(99,77077913394052657503871138),(100,896314743211597958),(101,100067639189659),(102,117661972979867),(106,64080337249461892902092932),(109,1067410293070004260),(112,9335137994165380874292),(116,118209647976595),(117,959370085461631123),(124,33853833920188962826453008),(125,34156065568772145859969028),(129,1148557008704381118),(132,65894242622850078675615876),(137,609136323133350497794323972231),(140,118211795648564),(141,118761685704851),(144,2150187988283678258524364139307054),(145,1085469776657326242),(147,131948576833633),(149,572013783833829431),(156,1315106070867517444),(162,137453651599507),(164,2271887397666114474576857002426400),(165,123703179010133),(169,1324114369768120326),(170,5132043909859360581162755589120148),(171,636377653311096785366848798888),(172,792721505079361671),(173,3099179117818564100100),(174,51131451678741),(175,628947897750361596845895303334),(176,29319587216278420849852428),(182,97315302375479),(185,76168968238295280820322444),(199,98531291680774055686422596),(202,58830852235349),(208,14362796118),(213,222108194734179),(214,218259904036963),(215,224307217989731),(216,16979255381),(217,1139534415213011092),(218,103364630290565),(219,135255031472341),(220,468430992672677956),(221,572010483016982557),(223,65289927088805083517845558),(226,1315079681447600132),(227,1315106069726666756),(228,14647097636781151133702),(237,810742502202318980),(238,9372085527155850346583),(243,139650191917119),(244,1324114368627269638),(245,7305698876042572267655),(251,1085494519158989007),(252,8302016736646059401349),(253,819750800968704134),(254,1035923583082487942),(255,138554572218473),(258,90713400713236),(261,1144040757646008425),(267,134704671678662),(269,14647106643980540108804),(270,1108003719121911891),(271,1139536064278200407),(272,1806001728584532012),(274,64685132326784765311295638),(276,212945636320753039272520499204),(277,9408807865323961450646),(279,1148557008301646014),(280,7932924204995788906641),(281,69825498677327),(282,102266259734690),(285,34088954470432),(289,53332018831392),(292,414377898989232148),(293,105016045478050),(294,123709555343517),(295,9445818464106941382829),(297,1139543212379906212),(298,2292174755704676234238832385720349),(299,18777495598732707710884514905230524448),(308,30239925592079),(310,86321998774414),(315,515045624710964332880672653447),(319,609136625549358428175966994566),(320,729669461632794772),(333,468430991934496847),(338,1080961229026295973),(341,10773348945742319231020),(342,1026943868463816800),(347,32946918338680239438708780),(350,837769598330101906),(359,1153061709319790782),(360,14905478176593353826336),(361,609138438975003871658447847592),(364,1139543211977146528),(365,1144045709810942134),(371,77078356133924276428005582),(372,122106193763037307189280812),(373,76472528043445121845854343),(374,41874921398441836868142348497662836869),(375,4381532846036382140717100620898402),(376,279806488991789446951831265309),(377,59380540940373),(385,15033172022),(386,33539064520742),(387,1026906485068472348),(388,32040297616812779986280454),(397,118211795779765),(398,1040457422433755271),(399,42041906555944420478323907749364383901),(402,1819512527667970077),(403,74357424381469331744735431),(406,14905541230839514701856),(407,33249297426088228964261943),(408,12282396724),(409,851279847053607069),(410,1139514621721690274),(411,15101255878),(412,508962288934977606),(413,8892168410377017901201),(417,626470505481372521047733903412),(426,3837386685927330865168),(427,17046683702),(428,77078097870476401913946246),(429,1139528365549494324),(431,631425892858636198657391329308),(435,3984965149812410785837),(441,326709291200127943257308173488623731531828),(444,80273342496835),(445,1139503072822354004),(446,15053115172981817532478),(447,32039670540121858879045636),(448,136903627808916),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(455,80273342496881),(456,486445941273698389),(459,4990047236500343779694526687797298),(461,1080949680596918300),(463,139102583947432),(468,68916594074378152009007249),(469,116561924366468),(470,125358017388676),(471,125358554259588),(473,53332153065494),(474,454910295165779973),(477,15101255751),(480,1139537714687090857),(481,12027736550504854511622),(486,117661570228358),(487,126457663250566),(488,71939572733229025648033926),(491,73753182904656192492568724),(498,69822679760918),(500,30240126771220),(501,9445881521099733852359),(502,81917307691037),(503,15053020595190753755202),(505,923326993851793540),(507,1035926878462746676),(508,932334193106534532),(510,441403896880578610),(511,986377388634980484),(512,262474117966281357701614321670),(513,8302003196159423725700),(515,6752283039184582787217),(516,136349576364152),(517,1148557008301613218),(519,1499188),(521,9335034403677772824780),(526,14228693133),(527,77078356079854138502127764),(530,2555860939762476901350322098241602),(535,8781690629361354981542),(537,1842030525603495980),(538,9408884439714383716527),(550,8560329651540653170743),(553,4169459613798752854093),(558,572019282331631663),(563,8302016732799110881332),(565,4888650045273899197649841059971253),(568,131956429430928),(569,1071984270166769830),(576,15052948535398095282194),(583,77078356093389126774268052),(591,604186074318050047898529726516),(593,118761551593620),(595,604180029024783576819063898120),(597,9445872506201884500116),(599,1108010317400170694),(600,1148557009174143191),(601,1035947775090065607),(603,144297005566904261862805316873531551170626),(604,17614380569795092138529380177107501111),(605,468429892758446116),(608,91813382119477),(611,118761685827734),(614,8855419053362740609158),(630,14757823148216879308818),(631,123708950937735),(633,62128917299229),(634,1153060609606951141),(637,1135024768069607528),(638,140754468921580),(641,9408979022454189211805),(642,1130522268155822230),(650,1139537157682937943),(651,17181712597),(653,74357830281905344559308966),(664,761166618121920597),(669,140752589619408),(670,279806488954918483400961171522),(673,136903627808918),(678,262472305979671133941301526556),(679,140202431127709),(681,77380587570805837959577750),(684,1139543211977121952),(686,572019281593229374),(689,5172608732391615596687367947296904),(692,9371648620262064889941),(694,9408884439714182652111),(696,4501505510174120886311),(697,76473708774696121551028412),(700,68916114332885260398362676),(703,1153061708514320574),(704,76473007717344430653874309),(708,986391683225854100),(709,1121527164602982526),(712,77077913376038260135559344),(714,468429892288651341),(723,1567305453124837404),(731,1148550411634647175),(733,9445872513350387933352),(738,76473819441644812828483746),(741,76473561164686140237529182),(744,1040450275608117380),(746,17614096554156082120646062487361650708),(747,69827176546359),(748,47834259185671),(749,508966138500743185),(753,1148557009375502524),(754,1639371844329701452),(755,1639371844329701420),(756,1639371844329504812),(757,1639370194458083372),(768,262471399174598936929398964252),(769,1135039063399170220),(773,896276805966422054),(776,136898996650116),(779,1144046255204147305),(780,77077323003628769311244420),(781,463918594536169494),(783,1139528367697477686),(785,2474706541639984282934696663859250),(787,572019281996030039),(790,5132068672287477158941551637012628),(792,1080995317645164718),(793,1144046262788145326),(794,279808000407376934012453265424),(796,4021840609816753848364),(797,8523368657784918950023),(803,1121523316177797284),(806,544997684701659216),(807,9003056068993060839629),(809,77380144857964065217847501),(812,116559037759504),(813,1031443076219510932),(814,70126220964851420994281604),(832,77078097834465200302645454),(845,1139533859148005463),(851,9445881516147703382178),(853,8560329705974398378119),(856,67626743799828),(857,123709353918621),(858,9445854497302812360919),(862,9408924972110761500834),(863,144296839149656701945826493130459018575876),(870,631425893596569014752557375636),(871,84023517686049007905202226),(872,1013427024684040328),(873,553977392339886100),(875,140754468831420),(877,9445881502405955821775),(886,38387453524891684802445374),(891,140754603065534),(892,62126098341920),(903,139104395993301),(907,1751936540138848260),(908,69822679785494),(909,1769950938648330244),(910,1787965337157812228),(911,62870636630557474967060496),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(915,1842008532686258180),(916,57180846399558),(917,262472306053458114634320543810),(919,9076766447255224893572),(920,9003051565391419875492),(921,1787980734951243780),(922,3350793),(923,720662261975318589),(925,56825933763533429223432340),(926,69826370789398),(927,3318037),(928,6715317466501063868470),(929,3186967),(931,3252503),(933,1040457421158785193),(934,3350807),(935,1769964133459124242),(938,783720904035377307),(939,10804756496),(940,837766848812695697),(941,2064438),(942,11275608092),(943,25995041347460474903633926),(945,3219749),(946,3252517),(948,3350821),(949,972865490509791241),(951,42374132442593672772134381995492262023),(952,52896740328292604724740232),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,140204712927448),(961,100615112933508),(962,76470978332271153312407700),(964,1013429219948675141),(965,963863238788849750),(966,29140078297108),(967,436899197472735261),(968,46733808017437),(969,1148550411231862941),(970,262474119515960996575675080723),(971,64080005122493576140341332),(973,3252551),(974,3318087),(976,14794766178158820032578),(977,14942340130748496445506),(978,14610298737421724516418),(979,1002763471934474052089535889474),(980,1148557009375518910),(981,1148550411231887567),(982,53331481591837),(983,468430991934283783),(984,1837537925454839866),(985,4169432579003291901989),(986,7637744768020833730696),(987,11274731572),(988,76473450461726243993059496),(989,3318109),(992,9150598490336890331256),(993,3318111),(994,80273342496875),(996,468430992873914404),(997,1085491219751608480),(998,92368775725188),(1002,83021651173429),(1006,1076479072627450006),(1007,1026900988382969956),(1008,954843394345042004),(1010,2292184663457042560691373179519020),(1011,138548264091780),(1012,1143994578694602878),(1013,131951194325124),(1014,963850593599782998),(1015,819735405523927094),(1016,1035908187637710950),(1017,1008886589873487968),(1018,609136625549358428175966994583),(1019,65289853518024662282641556),(1020,7315234848),(1024,139104932864216),(1025,9445872508950864920789),(1029,8560329707622524969126),(1031,9408884439714383839398),(1036,1286291),(1037,279806488954909476201370763292),(1041,34088417493021),(1042,810728206269186100),(1049,633901773564567340621071032340),(1054,76774759498350972927189045),(1056,135255031472307),(1058,9224493560170953719986),(1060,7969714102104635801733),(1061,968372886065676340),(1062,54429382639636),(1063,140204511649967),(1065,1040449722765156487),(1067,901254202360083727371750375444),(1069,15053034108739421585474),(1071,75323526479940),(1072,1040450275608510614),(1073,7674633757517434462344),(1074,140754468438125),(1075,135254360342726),(1076,72845824353563129039429684),(1077,6936818032816577216652),(1078,7748474768760792842387),(1079,631425893449098665299034153170),(1081,8523427205130166640787),(1083,9003096602489420095684),(1084,604187585475324561788092661965),(1088,3837377668281373466660),(1095,76473634987712128990503090),(1102,138548934582325),(1109,32039855016569794759639046),(1114,1153060609002537133),(1115,118211594469559),(1122,1139537164663177318),(1128,1117012568181407864),(1129,9335137996365948010692),(1130,532374064956513608725628518535),(1132,137453652033723),(1133,609136323133400058282623959175),(1134,118761685926071),(1135,127008694264018),(1136,1153061709319676077),(1137,1139543212245655740),(1138,53332018634781),(1139,16711901399),(1140,819754096751271988),(1141,7932955736241568268438),(1142,32989040254996),(1144,1116972980930379896),(1146,29140279623709),(1147,126459139006569),(1148,2150173129678587115110931150110740),(1154,122106193731505509573689376),(1163,508966138500735047),(1171,554003234286264358),(1178,4685981958661636407358),(1183,11601907081969565950015251543158740746973231956026),(1184,1130529964804464845),(1190,76473782494087081736028317),(1192,9408654724793481052317),(1194,6510313489),(1196,572019281391763503),(1203,56631157776466),(1204,9335088452920883257446),(1205,1139548161054703677),(1206,51682885672982),(1207,6383316631413488566420),(1208,69825297276990),(1209,1148557009375371469),(1210,108313439240333),(1211,819740898182479925),(1212,3837386691972967055367),(1213,572024230469492798),(1214,5071144682125371397077684216823840),(1215,117109263868038),(1216,53330475089937),(1217,69825297047574),(1218,8043699249427126542388),(1219,34088551882774),(1220,1148557009375576279),(1221,1153051811835912352),(1222,1148536666665402518),(1223,140202229817554),(1224,116558367064148),(1225,1067452075250319412),(1226,1067469667436363860),(1227,9445881522749001597090),(1228,495453140528439366),(1229,139102651064477),(1230,1148557009375387855),(1231,53332018872397),(1232,110621398517234025747955790),(1233,1153061709319930044),(1234,51682885673030),(1235,9335174030110970544343),(1236,1013428677307007121),(1237,125355600846953),(1238,1013428673481703560),(1239,572024230469156911),(1240,69823015346224),(1241,1148557009912398040),(1242,9408979023553701257378),(1243,4464621033075656753200),(1244,4686022491057880162372),(1245,31435797966661147397955637),(1246,140204713058533),(1247,8781695141208258961583),(1248,860284847150874779),(1249,47834460618772),(1250,983092),(1251,9445881522748867313852),(1252,69827176415287),(1253,4685941425714630418487),(1254,1148557009576796348),(1255,1144046262788145343),(1256,74357940935341589365407891),(1257,855770251199168654),(1258,8707894651364148945029),(1259,8449626711987857039533),(1260,3173137230899041058820),(1261,30240126828564),(1262,12819243040),(1263,891803995751981191),(1264,71335183677961896652873934),(1265,1116974629257904180),(1266,1153060609002873020),(1267,139104663568468),(1268,136355549347945),(1269,262470492037476332793191841836),(1270,963886879765110888),(1271,1139547059529613432),(1272,41376907172466382389112919395623305348),(1273,972863841108033671),(1274,572019281996005438),(1275,1139529467276443796),(1276,572010484829167638),(1277,486445941139406933),(1278,442420),(1279,15101264080),(1280,10469425180),(1281,876598),(1282,11342381110),(1283,1153060609002676412),(1284,140200551833772),(1285,75566940564456010818404530),(1286,9408979023552896049314),(1287,17047691390),(1288,69825498669118),(1289,139102919475354),(1290,46733808001044),(1291,16711942240),(1293,609134509375722246812889915525),(1294,10134519894),(1295,14430150839),(1296,69822679744544),(1297,69822679760934),(1298,855786744276295822),(1299,1139547611097522392),(1300,968378385771675814),(1301,62128917299232),(1302,544991085953859592),(1303,2555860942180513008015369606545454),(1304,2271904730338006202848682145497134),(1305,9445881515597209272470),(1306,572019281995948094),(1307,34088551882790),(1308,9371909859826039488560),(1309,4132561606655657517102),(1310,17614360195764021198591594200123359236),(1311,623995533130310267332200071364),(1312,32989040255012),(1313,138553901129833),(1314,55531511914578),(1315,137453652033693),(1316,9335097462319832735908),(1317,69822679785510),(1318,468430989786751023),(1319,1139514621251829917),(1320,1153061706366836926),(1321,9371765740244883914894),(1322,3984965149814021595204),(1323,1135033565236371561),(1324,75566866777478066511241399),(1325,74357940935341591244529847),(1326,9003056068993060020293),(1327,62128917299292),(1328,623981326038050252678826721424),(1329,1139529467276009619),(1330,62128917282848),(1331,1035913684323213340),(1332,40878649520431437027892218338399928488),(1333,1148555905367113890),(1334,1148550411634614491),(1335,30240126844950),(1336,779215654804922503),(1337,55531511914516),(1338,1148520720055378070),(1339,74357940935341591244529842),(1340,2064633),(1341,1026919676791791668),(1342,631425288912419899384035377314),(1343,1026920776303419446),(1344,17114325164),(1345,846779545021554828),(1346,1139548160853319905),(1347,604184865318429859854844076052),(1348,70126220505421030774784055),(1349,8855247856645999853600),(1350,508963939007643716),(1352,140202431103133),(1353,7305658333200229924999),(1354,73753035317191154129543332),(1355,436895897662758932),(1356,1035927977974374454),(1357,62128917225501),(1359,4686026999605779816518),(1360,8560320698775210991749),(1361,69825297104947),(1363,1000287592003346619396503273478),(1364,9445881522749001547966),(1365,6715317457704702353462),(1367,8560320698775009263749),(1368,47833453846550),(1370,17046528094),(1372,62870636653085369849487502),(1373,1031443076219043973),(1374,1144031964371361887),(1375,140204243271867),(1376,594278926303732229409510375560),(1377,2039860),(1378,6198808623640297996320),(1379,7674566190327676371077),(1381,594278926303732231058777817224),(1382,1013428677307326624),(1383,9076897086833086128283),(1384,311992929939422362203222278210),(1385,936835043887792261),(1387,7600914334117495226512),(1388,16711598134),(1389,2039862),(1391,62129789796369),(1393,9002984003701568995476),(1396,9445818464106941358256),(1397,495453140528291910),(1399,10256777048639016419346),(1400,8892267488468502978696),(1401,572024230469492830),(1402,6936754982421794029713),(1404,1108005919353659590),(1407,314470321470415540720478142508),(1409,77380587354576423546912816),(1410,9445872502350774812829),(1411,9371765741894151356558),(1413,9076838540034976899143),(1414,92368641335345),(1417,77078319285482021289984190),(1418,123709488275639),(1421,8855473099851636269140),(1422,56630687973398),(1423,1121513419298078901),(1426,508963937061052424),(1429,8892371100950437871782),(1430,855780147206471825),(1433,1148555360442638399),(1440,9261364533069014925476),(1441,1139548160517644349),(1442,9445881518895878471842),(1445,8855473082259450224692),(1446,1144039658134085701),(1447,62126567981073),(1448,1144039658134380649),(1449,1026920778719633462),(1450,1026937271394050132),(1451,1135039062794510441),(1452,8855464092651978825812),(1453,140754468757692),(1454,1153054010859258063),(1456,1026919679208005684),(1457,138553766912105),(1461,9408979020803177095330),(1462,7047444454062500708488),(1463,508963939007627272),(1464,382843355748802580),(1465,1153061709319946430),(1467,1010193228048634083570570797104),(1470,138549807693961),(1472,76470793797270373686976645),(1473,139102919516317),(1474,968371786755506323),(1475,47832917008403),(1476,1148557009039925461),(1477,53332421550148),(1478,572010485097168925),(1479,572010485097603104),(1480,1153061709319692478),(1481,4501460462632102674469),(1483,1026899886589354017),(1484,855771900198133895),(1485,108313439338637),(1486,72845344589573134576918664),(1487,123314344747336099095494722),(1488,69822679752751),(1491,53199119357155448965939336),(1492,1026903737162039396),(1493,508960089911697440),(1496,60480052568151),(1497,1139529467276443805),(1498,69827176046639),(1499,30240126902292),(1501,33853944744784538091667500),(1504,8560329699925943435414),(1505,1148557009711145198),(1508,1139543211977072800),(1510,468430992672219143),(1512,468430992672809039),(1513,1153061709319692471),(1515,486445941273698372),(1517,468429892825489444),(1518,9445872479811256221844),(1520,8523595835),(1522,468430992873545735),(1523,12684083232),(1526,108312969494662),(1527,1040432131183337622),(1528,1026940575633997924),(1529,454892702778163205),(1530,1148518522240155798),(1535,118761685434439),(1536,58830852235332),(1538,5719867316400044381368080398434316),(1539,9408979023553701355727),(1542,8892262985418631422092),(1543,1148557009576927420),(1546,2150187984959095415146879673450502),(1547,981902380337037398),(1548,1148553160883462334),(1549,2576128491365168170659189658861612),(1550,50583642480708),(1551,76473561164678446676459677),(1553,71635791567149200395419796),(1556,1026940575633998021),(1557,77380661402830224840515750),(1558,9445881518900374765730),(1559,122408425186410819356295234),(1560,119688342092277903713206338),(1561,12913288357382778961998),(1562,54432000286740),(1565,6510329873),(1567,74357719601440902302277839),(1569,968389929234120836),(1570,7564011834922329342097),(1572,8892267488468502978700),(1573,1157564208629399648),(1575,468427692862636064),(1576,981901280825409620),(1577,29140413816852),(1581,57180980633668),(1582,3837386691975785865248),(1584,56628540227631),(1587,109408386940996),(1589,7674638256168252850309),(1590,88255422209552704338296836),(1591,9408961004756541432034),(1595,8855473082259047522356),(1596,9335178535360469500129),(1599,1080963974248079414),(1600,756691059463995524),(1602,135256373731543),(1603,135254427492562),(1604,135255031472338),(1605,1067410293070250052),(1607,1080989266169765993),(1608,508966138500882449),(1609,1121515068900688019),(1610,62129319985231),(1611,126455112474729),(1613,1080990365681393769),(1615,131952670613609),(1616,92369514045574),(1617,9445872513900345073869),(1618,1121526065091354820),(1619,508963939007438885),(1620,1121527164602982497),(1621,572019281391935567),(1622,33853944744784538091667493),(1623,468429893161099300),(1625,55531042127892),(1627,436899747497435168),(1628,52232909922324),(1629,9335137996365679403184),(1632,8523368657781697724548),(1633,86321663098964),(1635,1121515068766961797),(1636,53330475188253),(1637,7563885732483294199953),(1638,46732801359901),(1640,549493036112338997),(1641,1148538315932745878),(1642,1139534415213011077),(1643,140754603090095),(1646,972895727750643848),(1648,47834460635158),(1651,9408695262138332397718),(1653,9408924972660920205478),(1654,2576128490155799620174094440783916),(1655,604186074354943536044875022504),(1657,72844237712862870622011528),(1658,1031444175731146949),(1659,77078356066332894058168468),(1660,123709488234641),(1661,1153061709118578919),(1663,17114521813),(1665,15089819494550180372486),(1666,46732935602205),(1667,75323526398020),(1669,47832447107091),(1671,1139548160517644476),(1672,139102919516314),(1673,119311306784854),(1678,131956831363177),(1680,1153058409308528856),(1681,69823015346208),(1686,1080994217999245484),(1687,118761685901447),(1688,1108012516356276359),(1689,9335137996365948010660),(1690,9076770979996205637767),(1693,131956831748201),(1694,81917643235378),(1695,972895727750643847),(1696,77380587633871624294744226),(1698,1153060609606852813),(1699,123709488152759),(1701,1837537925454880826),(1702,131957436235919),(1703,391858251249369095),(1704,141304358772848),(1706,119860593524904),(1712,8892344050210917433480),(1713,131956697145449),(1715,9408884439712303276198),(1716,1153061709319692351),(1717,131951059804241),(1719,76473782561602588541460497),(1720,110016382124033657992216644),(1721,1013408883009814544),(1724,4990064567963310287404147288637574),(1727,77380587633871627583520977),(1729,2292169807571370293487072987627524),(1730,1153054010859167904),(1731,508963937866604583),(1732,116561924366501),(1733,138003206561942),(1734,1139534415213011140),(1735,2292184663457042605729569818902594),(1736,8523368657781697699972),(1737,127008090284179),(1740,572017629976780822),(1742,544991085618315332),(1744,140204712927415),(1745,116562259910788),(1747,53332622811168),(1749,1116979029250982008),(1750,30830043577577798159613956),(1751,16912818230),(1754,262463237929061735117369688068),(1755,1747451633954234372),(1756,138548129570897),(1758,32038674285319895036256262),(1760,508967238012510256),(1762,1008926177124515936),(1765,1067448230181314708),(1767,116010960257179),(1769,65289927286972264288927876),(1771,279807395833728110513388732462),(1773,262474118187664802384907116550),(1777,69826370822199),(1778,119687567288493311217205314),(1780,1067476821242126496),(1782,73753182904656193365115084),(1784,109414628261968),(1785,1148550411634647206),(1786,9076870068535266394247),(1787,77078245480468785201938582),(1788,9335128966624020021405),(1789,1080962874736451636),(1792,6494042131851214160008),(1794,51682885427219),(1795,311994441502579288907440308268),(1796,981894132925939847),(1799,972863841108107399),(1800,572008833883758630),(1801,986392782737481878),(1802,1130507972356915350),(1803,76473561164685593502040221),(1804,55528894382125),(1806,1315079681447600149),(1812,1153061709118554327),(1813,1842030525804879918),(1814,572013783833829438),(1815,837764099563708551),(1816,14497276102),(1817,932349587208978577),(1821,114912320618564),(1822,495453140528382039),(1824,1139544861982875836),(1825,1148557008704381135),(1826,12684083248),(1827,126457663250575),(1828,1013428127954239648),(1829,1002768005627685544232784904196),(1831,468427692728123400),(1832,3837377684776531107872),(1833,4990069519723467428909853051265186),(1834,8523726907),(1835,4685981958661636603942),(1837,62126568210477),(1838,4169459613797343174701),(1839,508967238012370989),(1843,9482765964655509372982),(1844,140204713058535),(1846,1819524075560099884),(1848,9003096605238333579460),(1849,7969714098256210960517),(1850,5132024103121443089840328007811204),(1851,572019281995743291),(1852,14610298722576773791788),(1853,76471790025011701868167220),(1854,981897982156111924),(1855,1819512527802261548),(1858,140754602672239),(1859,138553096519884),(1862,391858251249393671),(1864,9003096601389706879145),(1866,1576329145255452749),(1869,572019281996062807),(1870,9408915964910768808070),(1871,140200551743650),(1872,631424986976148929154229993622),(1873,2064567),(1874,1148554809681158351),(1875,247607957420766206619247853574),(1876,3136216737647807332357),(1877,1819512527668027438),(1879,1117024664285020265),(1880,3837386691973973835783),(1883,756690505815466037),(1885,508963937866588197),(1887,6715317451105015078933),(1890,17614360195764928077432756408097587204),(1891,9335183032362221281449),(1892,62128917037073),(1896,10773348928149528936452),(1899,631425893116791524955671134353),(1900,614080526102013752174257012856),(1903,810742502202318983),(1909,77380587431177754084917405),(1910,5132024103121443089840328007811219),(1911,38387564205351728073662512),(1912,8486204891529061244949),(1913,17181712600),(1914,1842034377115516977),(1918,626473226744648405330503901217),(1919,32989308690452),(1925,139102919499933),(1929,7674732831760427630725),(1932,5192923331761572799416064630440020),(1934,51683154124822),(1935,3099179116718851145732),(1937,9334836216703174738065),(1938,17614238568165740544017971682778382365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23164b484d71189 0x22524b4ca4f1a1d 0x65c709437b86f6 0x44263891c9433) (w 0x3c43f3890b1c12 0x60c09e813301da 0x19241d78420951f 0x3a8437d8e910bee)) (q (w 0x19cc34186f51626 0x1a9419b84cf0cfe 0x18021d7c6af19fe 0x14b4297850b0a1e) (w 0x1b444968db90326 0xebc48e85311216 0x205411a84050112 0x382404b8095003e))) (q (q (w 0x23cc4a98013011e 0x4fc0a7818710ea 0x251a1d7c1831432 0x64c29680c70972) (w 0x1bdc40a8db90e2a 0x30a422080930876 0xe9c1d18dcb1276 0x23cc04281cb008a)) (q (w 0x14c448586af10ea 0x5ca063c92d12a6 0x108604c8e87010e 0x242c36880c7046a) (w 0x61c43a89530a62 0x36bc17c8a19027e 0x60c09e83af0fce 0x5ce1118172818f)))) (q (q (q (w 0x5cc04d87590161 0x8ac743808705da 0xebc3f380c7123a 0x4fc09e818710ea) (w 0x21e17c8a190306 0xe9404d87590751 0x4c1f883a305da 0x8d404281cb008a)) (q (w 0x31e39b83708137 0x3a1c04988150326 0x21d411a80850136 0x137426b84fa810b) (w 0x25941a68085125a 0x4fc50c8187010e 0xbf44b081331b5e 0x60c09e8b7d05f2))) (q (q (w 0x48c2f88656810b 0x2142cc81ff16c6 0x26c74384410876 0x258417c8a19030e) (w 0x8d409e8b7d05fa 0x2160c1813f10ea 0x61c04282230841 0x2472042c2f91432)) (q (w 0x137426b890b0296 0x25941a680c68137 0x7c0448daf010e 0x25411a8a19012e) (w 0x24b40c9813f10ea 0x4cc17e89610136 0x1f9c047881516fa 0x61c0c1813d010a))))) (q (q (q (q (w 0x17dc4f084e2810f 0x7fc5b185451656 0x21c2cc89611486 0x16c00f82350136) (w 0x1f9c7048097012a 0x4cc17e8961010a 0x4fc50c818710ea 0x2160c1813d16fa)) (q (w 0x7fc09182050429 0x2a3a043c8750b32 0x3445be8087025e 0x4fc0c38a1900b6) (w 0x3b43f382f51196 0x3bc4588183027a 0x29e44b0405b810a 0xc9c10b405b80b6))) (q (q (w 0x21e2328e86810b 0x258204dc30b1a95 0x2692063ca790296 0x113470889470ade) (w 0x166475188cb069a 0x25844b285110022 0x270a091c0c7125a 0x16a0b9c01107aa)) (q (w 0x22c41548ea7068a 0x33aa02dc8f3032e 0x2d5c52b8e7f0982 0x16644a985471c32) (w 0xb0c02d43278552 0x77c407405b9162 0x39fc6308a37128e 0x16c52083291d56)))) (q (q (q (w 0x37c39183271276 0x38141d880fd02e6 0x23cc4a984b512da 0x3a3409180110b32) (w 0x2584666883908ee 0x36bc17c88b10552 0x334463081aa80b7 0x1ec43bd84970732)) (q (w 0x1c743918b9f07de 0x37c68183230652 0x254c4ed8a4101ae 0xfba0b9c2a911e6) (w 0x23cc4a98727133e 0x3a3402d850f0a16 0x24b46d782f91162 0x270a0d5c477018e))) (q (q (w 0x1e52193c0df006a 0x342c670856f133e 0x6ac008847701fe 0x143c2858173064e) (w 0xbe44588e8d00b6 0x11dc47989531b5e 0x1b744b080c7125a 0x9fa02dc8950246)) (q (w 0x318435f40c7879a 0x5ce36386f48247 0x1f9a02dca7900b5 0x1dea0d5c1150216) (w 0x11ec455427f8e66 0xc9e24e849908f2 0x135c085848b1319 0xe662ce8bd68217)))))) (q (q (q (q (q (w 0x1274659841106fd 0x1d3457743a98726 0x11e423d83ef19da 0x2ac417043af8cd2) (w 0xa86150833a87ab 0x1a22042c6730109 0x14b2066c0cd0196 0xfc6287833b888e)) (q (w 0x2962210c3c51a8d 0x1c52220c23514d6 0x26f4070444d8d82 0x17ec2b940e1933a) (w 0x3b47394477867e 0x984132857c8973 0x13ee40c88248983 0x1b3a298c34b0e41))) (q (q (w 0x37c42af456f8cd2 0x2d2c35485450b1a 0x19844cf457d8c0a 0x15f46c785f18dce) (w 0x227c44d85470d22 0x11544588a110232 0x17841d745f7915a 0x22a445285df148a)) (q (w 0x12b419888991136 0x4644568233113e 0x2d2c2f883728c93 0x37ec32485f70b6a) (w 0x227c43d83311132 0x2b0c45781190466 0x22c22f8c5dd1146 0x1d0c2b746498002)))) (q (q (q (w 0x26c22f3c5e70fa2 0x12b42f3823f048e 0x17c432485470c6e 0x46444f83311132) (w 0x1f442f245e79146 0x151c2f3899f0ef2 0x22a42f886370c92 0x2844119889f1136)) (q (w 0x22aa2f3c8a30232 0x22aa2f8c0b5179a 0xb9417081e50562 0x157c2d2853f0be2) (w 0xe2c2de86911cf6 0x126424b88a51326 0xcc444c88a9148a 0x2b0c457889f10f6))) (q (q (w 0xdfa24cc6371162 0xf641ee844f0056 0x15d459588a68be3 0x28c2324c1df0762) (w 0x22a41a185a5080a 0x18dc56188af1136 0x17c432488a48687 0x22ac193834313f6)) (q (w 0xb84373826b009e 0x19a4330847b05be 0x8cc44f88a90932 0x226445181191422) (w 0xd0e2f388b10662 0x39f416f82a7111d 0x163c2fc83c503be 0x16d434885f70b1a))))) (q (q (q (q (w 0x2d2c45286a90a8a 0x115432689fb0c0a 0x179c1a188ad1bf6 0x21ec19888991162) (w 0x22bc08c8233113e 0x23a21a1c8a31586 0x394a1a1c3430662 0x1aa42a283c11c2e)) (q (w 0xfdc4c984998d22 0x37ec2d685ab16c2 0x2b0c45788430b32 0x5940c343f79162) (w 0x1adc07e81890db2 0xb6c14286e71b32 0x22641a686dd0c0a 0x21a20b2c22d0662))) (q (q (w 0xebc2b8418988c6 0x1aec6f182af060a 0xdc42898c2f0efe 0x64c61d8981051e) (w 0x195c5c181890ffa 0x22a412f829902ca 0xd3427f84ad1136 0x229c34883311132)) (q (w 0x22c4280881f0932 0xd0c08c889f1146 0x1b620b2c84310f6 0x5945278c1f1d8e) (w 0x22c443d88430d22 0x227c1a18501103e 0x22c400088a30232 0x59608c88a3113e)))) (q (q (q (w 0xc1645885ed0001 0xc140b285bd0001 0x228c43d889f1162 0x157460a40018232) (w 0x15ac5b7804d069a 0x22942e08a7b0672 0x13fc256889b1152 0x140440f83f709f2)) (q (w 0x226443d8343113e 0x115456181190662 0x5964518001115a 0xd4c182c23f0c71) (w 0xdcc4db8de30c9a 0x16d445383af9696 0xfdc27f81650a8e 0xd0c44f8501103e))) (q (q (w 0x464198889910f6 0x22b422a8ac3115e 0xeba0b2c8a30002 0x22bc19888990ad6) (w 0xebe45684551586 0x18e42be823f1b81 0x151c45684550bba 0xd4c1a888b10d22)) (q (w 0x39f224cc3311132 0x15f42c685f9078a 0x2e0c24c864d0c0a 0x22c434888ad08aa) (w 0xebc45385450d52 0x126656188af0a8e 0x1cc4064818b02e9 0x1224447897d028e))))))) (q (q (q (q (q (q (w 0x39f452786c50716 0xf140f6803707b2 0x18142c6858f0762 0x15742fb8d8f0bf2) (w 0xc742a283c10932 0x1a441d788a70d52 0x13fc44d88430a8e 0x207c1fb88b109f2)) (q (w 0x21ec1a1889f0a02 0x445684550232 0x305201bc1651146 0x22a41b9855d0ad6) (w 0x226456188af1136 0x1341a688ad0662 0x229453d833916de 0x44568455006e))) (q (q (w 0x13fc27c881f07ee 0x46444f83430a02 0x21ec1988899095a 0xd6c45840019146) (w 0x2b0c4578001006f 0x22bc25680368003 0x20c4c240379586 0xa8c03b80b1015e)) (q (w 0x22c2064c189032e 0x22cc01b88a101c2 0x3b441240e18002 0x1ff476b88531032) (w 0x1404458881f1876 0x38445684550a52 0x4459887b1086 0x228408c88a3113e)))) (q (q (q (w 0x6d427d4165806e 0x3a8474f833f14e2 0x210c3608b830192 0x68c0b286a510f6) (w 0x2b440f8c3b0ffa 0x22cc4518119113e 0xdc45081110002 0x1d540bb41659162)) (q (w 0x2d3c5998ade8313 0x1a442bc84ce863b 0x445986a50ce6 0xdc4508119113e) (w 0x8721a1c8a308aa 0x87619c8cb30762 0xa2439a807916ed 0xf7c560839500d2))) (q (q (w 0xec41e3805d07b2 0x235402ec04708aa 0x59442180e5104a 0x228c08c881f113e) (w 0x2b0c4578dfb115a 0x228443d87fd00ee 0x23544124373806e 0x207c421848b097a)) (q (w 0x21ec03b80371142 0x133c02e84fa875f 0x212c1b98133075e 0x59400088b30d4a) (w 0x2b0c4578dfb103e 0x227c45184f9115a 0x1dc01b88a10232 0x1bea02ec87b0ffa))))) (q (q (q (q (w 0x293c14b8b6d0ac6 0x1dc02e81b500f6 0x22c4360831d0ffa 0x210c6fd84550a5e) (w 0x445986a510f6 0x228c40f80371142 0x65c4568ac3115e 0x2a2a02ec0e1103e)) (q (w 0x228c02e850101c2 0xdc4508119113e 0x209407682ec80bb 0x29c21d881908da) (w 0x28cc0408a710162 0x1d6403b8ac30e2a 0xdc450811114ea 0x22cc0c58191103e))) (q (q (w 0x228c0c987fd0002 0x38643d884300ba 0x293c0b2c5ff0ae5 0x2b0473e8091046a) (w 0x62c53a875900ee 0x64c3fe80011166 0x4441a1887b1086 0x3845c18ac3115a)) (q (w 0x64440f80371142 0x3a7a070c8a300ba 0x24c11580a70102 0x44453a875901c2) (w 0x6443fe881f00ee 0x21ec45188430326 0xdc45080011166 0x2a42070c05d0316)))) (q (q (q (w 0x207c06482ed8912 0x3840c981910ffa 0x22cc01b88a100ba 0x6451887b0002) (w 0x135c7794037833e 0xd6c064c70b00bb 0x3860008ac3115e 0x22c218ecd8b148d)) (q (w 0x52c45040e181c2 0x22bc26e84d7113e 0x37ea1a1c0011586 0xdce56188af01c2) (w 0x21221d7c3431de5 0x4442e882ff00ea 0x22c438083ae878f 0x131a1d7c8b30002))) (q (q (w 0x22c41ad80fd0686 0x10ba1fbcac3115e 0x18145a582e503be 0xd6c1a1873d069a) (w 0x22bc1988899075e 0x22c41fb80e11586 0x10be0cf8cdc87ef 0x111422c8d730a69)) (q (w 0x407088ad0686 0x11bc20b849e8877 0x29ec2a286910716 0x14d41d8843b07b2) (w 0x38408c889f006e 0x22bc1ad83c506e6 0x445883f71586 0x32c44744998686)))))) (q (q (q (q (q (w 0x14d424c84671a22 0x29ec3488545006e 0x227c1a1843b07b2 0x22c41ad81190d52) (w 0x22bc000833106e6 0x61fb83b11586 0x31dc2bb865f0bad 0xec400088a71696)) (q (w 0x226407083af07ee 0x656188af0662 0x244201bc43f1c8d 0x1a8c0b940e18b56) (w 0xabc1a8830c8233 0x10cc04d41738d76 0x14ca04dc30b0dc2 0x1dc17f430b8e16))) (q (q (w 0xd2c73c430d8266 0x1d9439f80e3170e 0xcc601881c70ece 0x2ea210fc02f043d) (w 0xc440674343821a 0x2fc411a87df090a 0x5fc0498091011e 0x1ec0b7834310ba)) (q (w 0x20c0b581990102 0x5be1a18180819f 0x3a7c18783650122 0x21740b580cf0186) (w 0x33e03d80810332 0x9da051c0a30885 0x294221416b88c2 0x29649e862f050e)))) (q (q (q (w 0x28a0bfc07b0685 0x10dc05740a380b2 0xa0c13a80a300ca 0x7c0bf818704f6) (w 0x3ac0ba87df0282 0x33c03d80830332 0x20442e873b0122 0x33e0788199019e)) (q (w 0x8d43ef86cb0289 0x24c048808f17e2 0x1ec041808110ba 0x24844fc80a4828b) (w 0x18402f891102d6 0x2fc43ef811d00ae 0x50409e823501fa 0x5140c28a25030e))) (q (q (w 0x20c040819910ba 0x15e06788ff00f6 0x2bc21b834300c9 0xb6c13d82750146) (w 0x217474f80c3046a 0x8b41a18a5280bf 0x217474f80c300be 0x2fc40a0816e80bf)) (q (w 0x1ec041819900be 0x5ba02fc08100ae 0x66402f87df027a 0xc6427b405f80f6) (w 0x2fc411a87df091a 0x24c048808f02fa 0x20c03d805700be 0x222202bc85d0102))))) (q (q (q (q (w 0x293c49d405f85fa 0x217404880e502e2 0x60409e80570332 0x28e1a1813d0332) (w 0x2961ec8b0b0c81 0x1faa067ca9f15e5 0x120c4fb8cd501ce 0x50608a863a823b)) (q (w 0x51648e805b1215 0x18742c5416b873e 0x78c526827082df 0x5c61a982690c26) (w 0x78c0bfcba104e1 0x78e1a982690c26 0x9c601781b1120d 0x261c17182671d89))) (q (q (w 0x326c00842778552 0x247c0a5890c8507 0x20a40a58826861f 0x305c0a58c508623) (w 0x244c0a589008633 0xd4628a89128687 0x24421adc69b121d 0xe843014373843e)) (q (w 0x151434686470ac2 0x308a1d7c1db0b66 0x9664b7856104b2 0xfde1e587f50c75) (w 0x10ee319822319dd 0xf061e085c509e9 0x8a030c061030d 0x1514550443f93a2)))) (q (q (q (w 0x10e423644438b66 0xae453b801888c3 0x33bc11a81db0bde 0xae6617832c83b7) (w 0x14d220cc41908c1 0x6c441444619436 0x1ac1c34467904e 0x3c72246c1330972)) (q (w 0x134c25044998a16 0x2e9a24fc68f0906 0x98409044b98126 0x4040188722897b) (w 0xb141638e191cfe 0x1451b82e31a16 0x1d7a269c2a905aa 0x292c16484f7809e))) (q (q (w 0x13ee154834d0e32 0xaa417084f705bd 0x3f40ef8bc089ef 0x1faa28ac7191496) (w 0xd2c7034563822a 0xd345074577869a 0x138429b457995b6 0x221c381819f0afb)) (q (w 0x20b22bcc2fd0af2 0xdd22c5c8ff199a 0x17160c581a9161a 0x15f22f3c0dd11d9) (w 0x289c44885c50e12 0x158c66044e189c2 0x15e42708a788ac7 0xe0a270ca1705fa)))))))) (q (q (q (q (q (q (q (w 0x127c66380e70282 0xaf22bcc4830702 0x17f476f4227844e 0x191c51f80c705f6) (w 0x15142d98ea5194a 0x2b6c16a869f0d1a 0x158e6c885628afb 0x39d22e2c2fd1121)) (q (w 0x3141c145ef8032 0x127c1c08aa107ee 0x1a7c3578d130906 0x151417e8adb05aa) (w 0x67405440c58b66 0x89e113876e8153 0xb5434f8d7918dd 0x9841b7438195b6))) (q (q (w 0x17c600b8562893f 0x17c2d989b314f1 0x6c11345f789b2 0x15f41c083af0742) (w 0xbec4d981450886 0xbf456d82d50d3e 0x32a42d985450d1a 0x5be36e816f09c2)) (q (w 0x1bf417d8ca31ce9 0xe040a280130d82 0x15142d9816f09be 0x23fa0b7c2fd0d1a) (w 0x24ec48881b1011a 0x5be17e85f702de 0x121450582cd0db1 0x136471842278d86)))) (q (q (q (w 0x283c1a686eb157a 0x2b6c30284e102de 0x2222166c2fd087a 0x138417e82cd1952) (w 0x12b400b80c4859b 0xe06513843a818b 0x314628890b0bf2 0x5bc17e84d905f6)) (q (w 0x16cc2a2868d059a 0x316270805f1952 0x27c21d0c2fd02d5 0x4c00f83a105f6) (w 0xb5434f80c5018e 0x151416682fd15b6 0xe02062c05f0b66 0x16cc2a2868d05f6))) (q (q (w 0x31424883a08703 0xe062fc83808743 0x21dc1d281ab1981 0x147c17e83810e22) (w 0x32a4346816f002e 0x6ae26c8d2109c2 0xbec0d585ef1d0d 0x16cc06284910742)) (q (w 0xbf4166805f0a8a 0x8b415e8844818b 0x1b0c73a8633090a 0xfec56d82d5144e) (w 0x22542d9854507ea 0x1384654816f05f6 0x16cc06380130036 0x3141fd805f0a8a))))) (q (q (q (q (w 0x1a7c56d82d505fa 0x31e26f816a8037 0xaf200dc2fd0036 0x18cc11685791dda) (w 0x5c34f8a27111e 0x3141fa83fb02de 0x138465485450d1a 0xbec17e8adb05aa)) (q (w 0x17c00d84d90b66 0x2fb443983aa8357 0x19142b08ca50086 0x34841fb81ab0e22) (w 0x32a400d84d90912 0x17c34685450b66 0x1a7c0b780c507ea 0x147c17e8adb05aa))) (q (q (w 0xe4c441401b89c2 0x14b4273860080bf 0x5be37e8996818b 0x6ae53c8a270b89) (w 0x11542d4805f07c1 0x6ac00d82fd09c2 0x4440cb813300ce 0x220c54d881c857b)) (q (w 0x138415e81ab05fa 0x126a0d5c0170af2 0x1f3408a863b08ea 0x2a5c40e80e501da) (w 0x6c17e888300be 0xaf627081ab01a2 0x3d407381410fd5 0x289c0d582bd0906)))) (q (q (q (w 0x23444241ab94f2 0xbf40d5839f0a8e 0x31a00dca790036 0x6e17e801b09b2) (w 0x1332063c0190211 0x131a084c023003e 0x1fd43ee41ab8fea 0x12bc0d542bd878a)) (q (w 0x31e00f80c68357 0xc24130826b1b81 0xbee6298828859b 0x1baa1c0c3230611) (w 0x97c0af43a18c2a 0x57e2b581df0612 0x21215dc2bb087d 0x85e337821707d6))) (q (q (w 0x2bfa1d7c3470a61 0x122446c43eb9b4e 0x10ee5b5800087ef 0x225a21ecbb50c81) (w 0x2e0c6aa443f99fe 0x12be2028d548887 0x133664b81f71355 0x33241ba84c10649)) (q (w 0x29c02c8050864b 0x16601b80811572 0x14843be87db1341 0x1b8c19244c1888e) (w 0x13863d687a315a2 0x14c6445801b1125 0x135424189f71129 0x1194185457992fe)))))) (q (q (q (q (q (w 0x3be07780008617 0x13222becd2f1aa9 0x44426c8c93091a 0x6440c9881d0ff6) (w 0x16ce350883f0316 0x150a2e2c3fb0d01 0x1e342ea45438222 0x17561b8837704c6)) (q (w 0x17be0c2824b014d 0x21e22fbc66f1681 0x183c21e46038d2e 0x18567778374887b) (w 0x18ee4a9802f1205 0x12344ba825b0db1 0x2ecc35981790cfe 0x67c26e80f11032))) (q (q (w 0x3dc000425b8d26 0x3ce079800081ef 0x2322c6950001 0xbe400046478d32) (w 0x73e0e7800085f3 0xd02159c2b30001 0xad40004341857e 0x7460e88000856b)) (q (w 0x20eac1d50001 0xafc17f41d983b2 0xcf619e800085ff 0x32a199c3330001) (w 0xc6c00040cb857e 0xcd619a80008637 0x2074c0e90001 0x1d2c000464997ba)))) (q (q (q (w 0x1a564a880008d03 0x33ba20fc41f0001 0xafc3dc4699857e 0x77615f81dc8d37) (w 0x20abc2bf02ad 0x2754000469f963e 0x1b2e4eb80008d7f 0x29822c0c5810001)) (q (w 0x197400046cf857e 0x11ae23580008cbb 0xf1a066c2bf0199 0xafc0ed43c7857e) (w 0xafe15f830c83b7 0x2fca000c2270001 0x1712113c39d142a 0x3aa4165430d89ae))) (q (q (w 0x38ac42d42cb81be 0x1bec22686f6873b 0x39fc24f444d8d46 0xad4344449f89a6) (w 0x2bd434a42b58d92 0x4f41f943338666 0x1a2607a8aba8b8b 0x243234ac19b1b09)) (q (w 0x40e1a2834d0206 0x1b1e35286c70de1 0x28a202dc1b100b5 0xf1a368c6ad1082) (w 0xfca1e3c4d70036 0xc22072c0ed01ca 0x2e605c8ea70652 0x1b8648f80fd19ed))))) (q (q (q (q (w 0x1c0e19086d71239 0xaa417180fd1359 0x1c461d78db68e13 0x1cc606f84f71482) (w 0x3702399c2fd1235 0x92c32a47358526 0x9bc51b424b9552 0x1214063426f84d6)) (q (w 0x19dc60c40c7890e 0xefc57584b48cab 0xdea1dfc50f0c12 0x180c6aa437b80b6) (w 0x12d664b89ab099a 0x15e469f82ff01ed 0x1344357819f162a 0x216336808481ef))) (q (q (w 0x3de07b837b1109 0x327a266c04d0e4d 0x9bc37344b5896a 0xf741c58ae28af3) (w 0x4cc1d8866d00ce 0xdec25a88848c07 0x22144cd8894896b 0xc94445467786f6)) (q (w 0x287c35483b103ce 0x313c2648e310f46 0x1354241831b0716 0x6445c686dd0f5a) (w 0x22340888677103a 0x221443f80f7110e 0x23740f3432586f6 0x1b74192832b06e2)))) (q (q (q (w 0xdec44284d50906 0x221c33b881d0322 0xdec442843f01ee 0x1b640ab800081ef) (w 0x94c2a286c31006 0x325c25a85ed0d52 0x1a4c2cc89ab193e 0xdec44284d5112a)) (q (w 0x120c643400181ee 0x42a1889281ef 0x136c4008a78864b 0x16ea1bdc0011126) (w 0x189c448843f8e0e 0x1e8c19644b5811a 0x5be34e816e865b 0x22540b784b5112d))) (q (q (w 0x1a3c41f837b110e 0x4449801b1116 0xaca000c325110a 0x14c5148dbd017e) (w 0x198c1a281e7069a 0x1bac06781df04ce 0x168472b8be115e6 0x2fe30386dd111a)) (q (w 0x2fc44984d905dd 0x47c1a28af30cbe 0x1b7430386eb03ce 0x91431f40bf910a) (w 0x33e1948291058a 0x4441805b017d 0x99e1918efe817f 0x15ac31b8d3b017d))))))) (q (q (q (q (q (q (w 0xace21f8894817f 0xda42e58b8f07d5 0x2bc2177c3210652 0x307c3fd83bd1a0e) (w 0xa3c2cc84950392 0x195c2ea87a5046e 0x2234302842915fe 0x4441887f107e)) (q (w 0xc9614484451122 0x198c16282390011 0x369c1bb83250dca 0x22345c7852b0a5a) (w 0x220c056881d17c2 0xcfc20340098002 0xdee44a883f064b 0x3c8c0fe812f1a69))) (q (q (w 0x7cc64089d283fb 0x19fc70a81fd0122 0x1fec1bd86d9036a 0xbbc16580090326) (w 0xd3c0f386ad081e 0x225436e883f068a 0x1d7440e8be10222 0x15ac02d8885015a)) (q (w 0x2643f80011106 0x13dc3fd837b10f9 0xcf41b882c70326 0x2a8c35b86d90642) (w 0x2b440e80090dd2 0x16c44288950222 0x3222004c0011106 0x31e427e81f38cfe)))) (q (q (q (w 0x17b400488870e16 0x16c44a88850d22 0x22442a380011106 0x26f444a4009817e) (w 0x3a7a05fc009112e 0x1b040fecea108ee 0x62c08888950d22 0x2074357851f107e)) (q (w 0xa0c44286a5015a 0x4441856b017e 0x22445158009112e 0x5bc44a40bf817e) (w 0x20fc05f88930d1a 0x265a05fc009112e 0x1a44141c7010d4a 0xb2e000883f073e))) (q (q (w 0x2fc177c887112a 0x2562004c009112e 0x1c2c29c40bf869e 0xfae3858ef2873f) (w 0x2214214c4d7112a 0x224c00088830296 0x10fe004888b0036 0x2a46248ca11e45)) (q (w 0x107402183ab0c9e 0x39c43fd8757103a 0x17b41298c3b015a 0x10fc44388950d22) (w 0x44418545107e 0x2a6004888b0b62 0x172c35b860d0c45 0x8e4520443f8db2))))) (q (q (q (q (w 0xc2405a8bb688ef 0x2f841a6804f0172 0xaa44c18a23017e 0x290475d8730896b) (w 0x28ac22a8efd11da 0x225c36082cb110e 0x151c43f888d096a 0x2a444889e90022)) (q (w 0x225434880011106 0x24445801b1126 0x17e446d87cc896b 0x2e0c2b981b51e46) (w 0x207419e80ef01d2 0x147c61d80ad0ff6 0x27b43548545107e 0x444180a913d2))) (q (q (w 0x24445801b1126 0x1df2074c8950d22 0x165c3b683c5095e 0x18340ef81e90016) (w 0x3f402786b90c0a 0x2fc4e486eb1c22 0x135c44b81e71306 0x12d407488870596)) (q (w 0x151443f888d05aa 0x22444f489ed0d52 0x6c44980010152 0x3a644a80091116) (w 0x10fc4f583211cb5 0x1bac55189710c1a 0x161c327443f817e 0xd140cf86d10a6a)))) (q (q (q (w 0x2c2108d550a8a 0x12be08b86a909ae 0x10fe37486b9087d 0x17e421f84af066d) (w 0x2c6aa8be1080a 0xb2c26b8421112e 0x1aa42a3887f111a 0x45c44a86911122)) (q (w 0x27a44f680e910fa 0x222c00d88930152 0x15ca210c0010012 0x101a192c01b064a) (w 0x1fec40e83250bf6 0x10844438c3b015a 0x22543488883107e 0x27b4074887d022e))) (q (q (w 0x6c44980a913d2 0x2600080091116 0x2a624481471425 0x2b644889e91519) (w 0x3702074c4051bd9 0x1f4411f85e50b5a 0xeac2028779056e 0x17742af85610086)) (q (w 0x115432641478a8e 0x133c0238c42856f 0x15ac25683b10786 0x3adc3db43258d52) (w 0x1245f6873d1032 0xf0e0008883008e 0xa4015819102c1 0x206409d871d103a)))))) (q (q (q (q (q (w 0x4441887f0166 0x126c05a81048053 0x133c43e84750e7a 0xa43e683cb0d56) (w 0x1aa425683db0786 0x1d143d2838b1caa 0x1e6419287a10ea6 0x4441d584050efa)) (q (w 0x17b42af82530086 0x14340a382b71122 0x4441888d10fe 0x1a442a2801b1126) (w 0x20fc0048513112a 0x103c11b81da8053 0x198437381e71cda 0x30bc0148521092e))) (q (q (w 0x10c1c583ab080a 0x18842f682530abe 0x51c15b889103ee 0x223436e850d0a26) (w 0x1aa4004887f107e 0x1a4400088831126 0x6c2a288950c0a 0x15cc0ab83348053)) (q (w 0x27a422a863d0bba 0x187431589971122 0x20fc3028029112e 0x147c00d86a90a8a) (w 0x15ca014c8950d22 0x8d420785fb02ae 0xd64226827b05a6 0x20fc44b89bd132e)))) (q (q (q (w 0x163c6fa86910036 0x11ac056413b8a8a 0x140424e80dd081e 0xe2c5f68819103a) (w 0x37d4348855f0ac2 0xa42a2858d0762 0x220c00d86a9112a 0xb7c43e40ad8002)) (q (w 0xa9c11a86e3137e 0x223c36183f7056e 0x17e42f68d551122 0x4ec05685dd0bf6) (w 0x16342c783c503be 0x147c44a86910052 0x1aa42a28009107e 0x288a014c01b1126))) (q (q (w 0x17e46aa888f054e 0x2b644a86a90a8a 0x2b444b81f3109d 0x21f40fd88870d52) (w 0x296c6aa40ad83be 0x20fc2fd85f9046a 0x18f209dc6a90a8a 0x4ec44a41478892)) (q (w 0x37d401480ad137e 0x15142c683c50b1e 0x19c38f40ad8d52 0x27a41ec83dd08b2) (w 0x29a4139827d1122 0x163c6fa801b03f6 0x46a09dc58d0762 0x2fb46d1813b09ae))))) (q (q (q (q (w 0x15841c5841d0086 0x221c00080ad0abe 0x1aa42a28df50052 0x2b626b88dc8087) (w 0x10c3398029110e 0x1bec52588968237 0x46c43e81fb04f6 0x77c021866f0c8e)) (q (w 0x1aa42a28df50b1e 0xa446f88868087 0x1a6c471411b8ce6 0x18f42ee86988277) (w 0x14d431984450446 0x2b7c3fd81a91352 0x4ec44889e909ae 0x6c2a288950596))) (q (q (w 0x10c3028029110e 0x2c2c0411b8236 0xf2c39e80fd1ba6 0x20fc26b81ab057a) (w 0x21f430286a90a8a 0x221c1658897081e 0x225408d80430052 0x158c57c81f88053)) (q (w 0x1aa441f84d70352 0x2a4a021c0290b62 0x1f3408ac06b022a 0x1b2c11a82b50916) (w 0x20fc23684150d7e 0x1f3208dc5dd112e 0xad424584bf13be 0x17742b381d5046a)))) (q (q (q (w 0x10c44384550c7a 0x22443028adf0ff6 0x160c2c288970c56 0x158c2a286a90b32) (w 0x4ee01485b1107e 0x4ec1c5885f01a9 0x221c6e0828908aa 0x160c56f87fb0086)) (q (w 0xa42cc85b11122 0x2c206ac6050002 0x7640388567083a 0x46c2ee828901aa) (w 0x221c22a863d1b82 0x181456f87fb0086 0x18ac31488910002 0x16c42c18585112e))) (q (q (w 0x151435480290b32 0x62c0d18ac481ab 0x10c443845501aa 0x18142c18adf0ff6) (w 0xa42cc85b11122 0x3a7a021c0011106 0x1b0436c80ef1b96 0x14041908895103a)) (q (w 0x225c41f852f06e2 0x11540008883033a 0xd1401485b11122 0xd8c077833281ab) (w 0x113406a8191103a 0x67444b883f0a3e 0x35600d80290b62 0x158c079807119b9))))))))) (q (q (q (q (q (q (q (q (w 0x67406a888709ae 0x35601485b1107e 0x147c76483450899 0x1afc23740f38036) (w 0x67c2b18535078a 0x3cc44384d7066e 0x2c3422c86430bba 0x20fc02180d50ff6)) (q (w 0x16642d888910a8a 0x6c17f88970052 0x10c17f86468087 0x213c4a640438036) (w 0xbba06ac8950d82 0x3ce000888311ca 0x3cc40e883f01a9 0x10e44b8043081e))) (q (q (w 0x362c3398efd1129 0x45c26b80ad06de 0x116456f86150dc6 0x158a056c7fb161a) (w 0x45c26b81a908c2 0x2441f80ad0d52 0xa42d888910b32 0x35bc3fd40ad8086)) (q (w 0xd740fa84071c2a 0x1a44582811f0446 0x1c4c472881d112a 0x224441f80ad110e) (w 0x220c01485990b62 0x10c36e801b0002 0xbc440e40ad881e 0x221c2b9850d067a)))) (q (q (q (w 0x35546e985f909ae 0x165c1e583c50b02 0x10c415381df111e 0x1c6417082e50c0a) (w 0x21fc41f888d0e7a 0x224435485450012 0x21f400d80290b62 0x1b7405681e70222)) (q (w 0x192206ac6910086 0xcf407786d70ab6 0x143428982f1103a 0x21fc44688870e26) (w 0x3be36e88910012 0x330400583c50b01 0x20fc07784d7098e 0x16c400d86a90a8a))) (q (q (w 0x2b443e80430052 0x1adc36c40ef8222 0xc8422e89af0bba 0x1a442a38ea70172) (w 0x1f642f5845c8173 0x1da41918309071a 0x3b444768bb70936 0x2e400180b508f6)) (q (w 0x3bc52582a9009e 0x21fc446889501aa 0x16c4448856b0a8e 0x444180290b32) (w 0x1b7405681e710fa 0xac433540298086 0x1e640c7404388f6 0xac04f8068815b))))) (q (q (q (q (w 0xe34396849d16de 0x363c3bb84ff0486 0x7415b8dc1047e 0x168c43f888d1126) (w 0x220c22a888b0c0e 0x15f4650401d8002 0x64440e84d911ce 0x2e7c2028a650b66)) (q (w 0x21fc44684330c72 0x370205cc0011106 0x181c2d180b90522 0x168c43e801d0c7a) (w 0xbdc22a888b0c0e 0x27c1de8068803b 0x12745b783d90056 0x13fc1c682430e5a))) (q (q (w 0x370411f8d8f0eee 0x144c00e8893056e 0x21fc44684550a1a 0x181c2d180011106) (w 0x8fc3bb401d9116 0x11443df86410c7a 0x21fc446872b0a32 0x27e30385a3095a)) (q (w 0x116405cccf90ff5 0xc1431e40d5888a 0xf9c06a864101df 0x221c30385a3013e) (w 0x222c2a38009003a 0x3bc03c401d8052 0x151c00e83e30892 0x222c30385a30012)))) (q (q (q (w 0x39dc445401d8052 0xa346e0409f8692 0x249a077c6070b46 0x222a079c43d1b0e) (w 0x181c07940ef81de 0x221c44585a301aa 0xa404f801d01de 0x1b641308e44803b)) (q (w 0x1adc49386910bda 0x22441a786e7112a 0xa44458613003a 0x2074162833c813f) (w 0x27ac1b78cc90472 0x198436c899f0642 0x223437386630d6e 0x356000888310fe))) (q (q (w 0x207409a850102c5 0x1fec0ce82310306 0x27ac11b823d051e 0x20fc446836b0486) (w 0xd14000888310fe 0xdec40e40ef823e 0xddc0c981910ff6 0x3be08f832101de)) (q (w 0x385445b81df0c15 0x47c07786d90cfe 0x395406a834503ce 0x222c44985a50dba) (w 0x3be098818681ab 0x3ce1c6844f07b1 0x3bc061823715fe 0x22dc6c583b1006e)))))) (q (q (q (q (q (w 0x30e33f85a5023e 0x22340c584e10eb9 0xa3c1ba40ef90fe 0x8ec1b8411b8326) (w 0x2e742598af08263 0x19c0c3836504ea 0x14940c883df103a 0x3bc08d87fb0262)) (q (w 0xec401b80f313d6 0x21fc4468111099e 0x222c2d286dd095a 0x144c28680011106) (w 0x21fc41f80c30dc6 0x19d428680011106 0x30e44588930cfe 0xabc2b785711445))) (q (q (w 0x30c10c82ab13fa 0x30bc61887670e8e 0x44426783b101e6 0x19d433f86c30d8a) (w 0x1694256887f111a 0x4441888b1126 0x21f2061c6e30dbe 0xcf41bd824909ee)) (q (w 0x64c40e81110ff6 0xc841b88cc90a46 0x35437180c30db2 0x14340008883095a) (w 0x27c00485470a26 0x222c15988930b4a 0x22442f686910052 0x19a4419409f803a)))) (q (q (q (w 0x12ca061c0dd199a 0x19fc26285331282 0x2a1427e86c309ae 0x17b404f88870e16) (w 0x2254014801d1122 0x2ed41308926803b 0x109c72e8078813f 0x3be3508c8681ab)) (q (w 0x13e408dc4ff15a1 0x4ee3488894826b 0x64440e811103f9 0x147c352852f0316) (w 0x26f444884550d82 0xa409d889502de 0x4d441f801d112e 0x12b4004887f111a))) (q (q (w 0x4ee0008883003a 0x316c31e853f14b9 0x224469d85c7192a 0x20fc34889bd02de) (w 0x7444b80291116 0x4ec22380090862 0x7444b82ef112a 0x2402d88848013)) (q (w 0x220a004c0011106 0x61a00ec00100b6 0x78451b4029806e 0x13c4c3413b86a6) (w 0x13644d34157946e 0x58e7368cc882c3 0x1a2c36c867f01dd 0x323c2cd853081df))))) (q (q (q (q (w 0x75644880091112 0x206a056c77d0159 0x27ec32181d988aa 0x76e2d485e10522) (w 0x1dec65981c9081d 0x2fc65581e7009a 0x395437583e107b2 0x17c306844918b6)) (q (w 0x2444485a90dba 0x223443f80011106 0x307427386e483c3 0x19041468dd70d72) (w 0x1c9a0f9ce550c7a 0xb41d48c6d01ae 0x1d8c29f8caf0aa2 0x1aa43cc879f0b1a))) (q (q (w 0x1814303888b031e 0xf6402683b103e6 0x220c43f888d07c2 0x22242d484ad0002) (w 0x2e444341f38012 0x7cc222845508b2 0x1abc2e4805f03c2 0x2444480010c6e)) (q (w 0x7044e489fc8173 0x27ec2ab86b909ce 0x223405c85e103b6 0x220c02f814f10fe) (w 0x2444485a90002 0xcf432286d88173 0x316c61d806883b7 0x72438d87a50e5a)))) (q (q (q (w 0xdb4320406981ae 0xea45b8842d189e 0x1a42d4845507b2 0x7862ef85a91716) (w 0x12c41178df90dad 0x1340f041f58e02 0x7862d4845507b2 0x7840fcc0df044d)) (q (w 0x76c0fa888716de 0x22342ee88950d82 0x220c02f887f107e 0x2444485a90002) (w 0x1a20edc0b9112e 0x2dbc27f83d9009a 0x221a034c4551716 0x223444a8069091e))) (q (q (w 0x2e444b887f107e 0x3441c8888b13f6 0x15443328cb30062 0x220c02f81db0aae) (w 0x2444485a90002 0x111463381aa83eb 0x69426b8535081e 0x1a9431b86af0b92)) (q (w 0xe4444580b9112e 0x4441805f03b6 0x7d400488890b52 0x1fec0d1841e8357) (w 0x6ac4438c91112a 0x199465980d103ea 0x2e444b81db0aa2 0x16a4000805f1106))))))) (q (q (q (q (q (q (w 0x271405cc0091112 0xc8427b8b708357 0x220c44a84ad01de 0xbdc43e81e70002) (w 0x222c2a085510bba 0x2444485a90036 0x1bf435a40ef89b2 0x6ac44a868b01de)) (q (w 0x224c00d86a10b86 0x402f86370172 0x30b205cc0091112 0x1bfc352883f067e) (w 0x110a077c0b91122 0x1bfc4ce80ef140e 0x3be44a80b91122 0x1d841f0804d0e2d))) (q (q (w 0x2eec0e2859501e6 0x91c0d5c03108f6 0x295411984bb148a 0x38742ab41c59716) (w 0x13fc5cf8bbb0ed2 0x197c64586d883b7 0x91c1b341e78d6e 0x76c3e8885683eb)) (q (w 0x13fc0f389b90ef2 0x19140fa83211716 0x76c0e2849c83b7 0x2eec32f89b8838b) (w 0x15420edc5570aaa 0x198433289b91776 0x13fc0ed82c30936 0x2e2c0fa81c51376)))) (q (q (q (w 0x197c260818e838b 0x1df41c885510f32 0x1f4a0edc4ff1776 0x15441db85e90392) (w 0x26e4223865f07b2 0x9da0fac4ff03b6 0x63c082887d02e6 0x1e7c3a288b7026e)) (q (w 0x724681871b0ea2 0x3cc1f083b1009a 0x29145dd84750b2a 0x7040fa8a550466) (w 0x7e45b880d71102 0x2e2c256887f111a 0x444180091112 0x12740d58a44826f))) (q (q (w 0x6ae5c58a550466 0x6ac0ed81e71371 0x2b20d5c6451716 0x13fc056c9b90982) (w 0xe442a889fb0cbe 0x9140d541db9716 0x2f6c32f80ac8357 0x6ac2aa87c90976)) (q (w 0x71409b833d03b6 0x21fc44689ab1716 0x222402f84ad029e 0x444180b90012) (w 0x2b60778897112a 0x1504000805f0aa9 0x222c00488890b3e 0x4de05688930036))))) (q (q (q (q (w 0x220c19e88650721 0x2e444887070002 0x24444859f112a 0x2b4449801b1116) (w 0x318405087208357 0x17a43e887d7185e 0xec471841e78552 0xbdc43e81e701e6)) (q (w 0x220c43f888d09b2 0x24444859f0002 0xe4444b801b1116 0x220c09b81ab0382) (w 0x22242cf80b90002 0x224c00d888b0012 0x14c2056c0ef015a 0x2444489ab0b3e))) (q (q (w 0x4de23c8bba81df 0x13ac5dd41ab8936 0xb0409b84970cd6 0x224209bc2450356) (w 0x2b444380b90852 0x2b0a056c00102d6 0xfa443e40b981ba 0x2b440e82f71586)) (q (w 0x207400088830172 0x17444240b9815a 0x3bc0a4405d803a 0x24444887f00be) (w 0x64400088830a02 0x18dc077c0ad103a 0x17407788868293 0x524443405d8c6e)))) (q (q (q (w 0x174385889481df 0x2a6c441405d81de 0x2244056881d0002 0x20fc14140ef80ba) (w 0x17c3c888950c8a 0x2444480ad103a 0x3bc44380011106 0x7ca056c01d110a)) (q (w 0x221422c8adf0c1a 0x222402f8891003a 0x75400080090b92 0x2e4056889700ba) (w 0x22141dd83d8815b 0x17c0778887003a 0x24444805d03aa 0x111467c40018002))) (q (q (w 0x221c05687fb0002 0x600e888501de 0x223a004ca510a71 0x314200ecd110196) (w 0x654499405d813a 0x2b64c586d680bf 0xdfa05cc439187d 0x3a6c4a240cb8896)) (q (w 0x21ba077c96303ba 0x147c4ad80ef0816 0x1374387893910e2 0x3be17c873305fa) (w 0x3be07782fd13dd 0x128c35980d105f5 0xe2c1c9878911f6 0x137433f89f68293)))))) (q (q (q (q (q (w 0xc8447d80f11a1e 0x314c16383a91052 0x8520b5c5dd122a 0x1c2c144878b0b82) (w 0x27dc2558a39090e 0x65635784dd1712 0x7243bd834709ed 0xb0c0ef819511f6)) (q (w 0x70c0b580d1147a 0x1f240dc85dd037a 0x31844bc81490732 0xb54002856b0a82) (w 0x16ac17c82a91c32 0x5ae077891506e6 0x65602580531459 0x215452586e114dd))) (q (q (w 0x36b41a584f68357 0x35c41481ab032a 0xb540028d0503f2 0x36c36c419581a2) (w 0xc2206dc3210586 0x1aec13081ab82ae 0x19ac48f8a39069a 0xb542ee85491712)) (q (w 0x36b20eac9150552 0xd3422e81e782ae 0x2e2463c891f1232 0x7ce34982d5000a) (w 0x28e41a6826103cd 0x106c60b8e43123e 0xd4416a800503e6 0x1c05a840083e7)))) (q (q (q (w 0x70c0f940078552 0x36c52081d5000e 0x121c242878b0e12 0x128c4fb867f08ea) (w 0x65447d869309ba 0x52448a8e1901a2 0x55206dc2a90b56 0x137407887f70ab2)) (q (w 0xba41874155834a 0x1c0462d87bb1232 0x1c0c2a685070e16 0x11e42a885dd0822) (w 0x23ec659849d0cca 0x20a4190832302aa 0x52406d8c53058e 0x386428f82d5000a))) (q (q (w 0xdcc2d582f90552 0x36e0b5891501de 0x48c16e847f1639 0xa52091c2d5000a) (w 0x3c7c3c3818d0c6a 0xdc41b78b870436 0xee45d8812307aa 0xb540028c610f5e)) (q (w 0x484391849e8293 0xd44003810302ae 0x290426981c30292 0x386416a800511da) (w 0x18ec01785ab0552 0x2b408441498362 0x1c0404e8e430d7a 0x6c4428851f03ba))))) (q (q (q (q (w 0x19b437840ad805e 0x5563608701139a 0x1c2c5e48a0700b9 0x18140aa830f1636) (w 0x66c05683511762 0x524190832b08ce 0xdcc06d81b1005e 0x17600082f901de)) (q (w 0x2734056c1dd05f1 0x147c081836f0642 0x36e0d8802f0d22 0x1c044e385fb1465) (w 0x241c49a80ef861e 0x186c19080fd11c6 0xd441dc869106de 0x6c402e800101b6))) (q (q (w 0x1c0437b4103805e 0xd34197830f0c0a 0xee40818149868a 0xbc02e80db06a2) (w 0x1c2c1e041038002 0x16942d6835104e2 0x5560d8802f10a2 0x1b0404e8e431e31)) (q (w 0x2ac209416b8d22 0x292420e8039013a 0x7740e886810cba 0x241c149880502d6) (w 0x147c2a285b50782 0xa240d8802f10a2 0x141548ea68073 0xd443d782f905aa)))) (q (q (q (w 0x2e1c1b685470072 0x5540c5810306d6 0xd4204ec05d0002 0x241c4868a35015a) (w 0xdac04e870b0e02 0xbc28f818b0206 0x6c402e800102aa 0xe438080ac813b)) (q (w 0x52201cc51f01b6 0x28d407740ab805e 0x3f4471819f120e 0x2ac1b8861b0642) (w 0x27401c83510772 0x1a44017800102aa 0x201cc1b100ba 0xfb441b409d940a))) (q (q (w 0x278c25689ef01e2 0xbd400040ab8362 0x2ac06dc8c9015b 0x27616a809c8157) (w 0x96c03782ff0679 0xe1c20484ef0266 0x232402e868919ea 0x121c2518871013a)) (q (w 0x2ac26e89f7090a 0x232077c4ad13de 0x123447886891702 0x1042528a631c1e) (w 0x40e25689ef10e2 0x29c21b80830449 0x24414b886303d6 0x1ac25688711e46)))))))) (q (q (q (q (q (w 0x10dc2c488d08293 0xbfc04180af067a 0x2441ae8b6d04ea 0x3c8c59688711e46) (w 0x9ec596415590e2 0x1ac0a481551526 0x23c20a4c8711e46 0xa5c053807b1032)) (q (w 0x2440a4800100ee 0x64c40988711e46 0x3bc4958191106e 0x40c09280ab0316) (w 0x6440c988371026 0x2ac0c580ef1256 0x2ac5c080008207 0x33cc23641498812))) (q (q (w 0xfec1fa8b9b1e26 0x88c6e7814d0952 0x494251414d845a 0x6145b681259736) (w 0x88c2048071033a 0x27bc020814d0122 0x1c425681070156 0x5240ce80ef0812)) (q (w 0x31c254414d8122 0x1fe03e807f1736 0xe9c2f6865107ad 0xa8c362808d09ea) (w 0x31c50941558542 0x30340bd84690032 0x31aa0b5c0a70162 0x5ac03f809308c6)))) (q (q (q (w 0x1f4092407f82aa 0x1c644b1407d8812 0xa943ac81cf157e 0x2afc389412590e2) (w 0xe9c0468d7f0eb2 0x19e433f8125008a 0x12b44f788710082 0x1b6418985ee82ab)) (q (w 0x1d6414e86c51a5a 0x55425483a7011a 0x24c56380a70872 0x12b44f788710082) (w 0x284a046c071033a 0x642368ac702f6 0x5560ce84a90746 0x83410085930c61))) (q (q (w 0x54a092c2a5024a 0x18c42b582e30bb2 0xd0455f82a91046 0x343c389833504a2) (w 0x494058841700aa 0x27bc1d1804510e2 0x10143d18773095a 0x20dc3c7894f11de)) (q (w 0x1a0c063892b0766 0x55433c867f08ea 0x1fc03e808d079a 0x1c40778149029a) (w 0x27bc4388041033a 0x102407e81030156 0x43c46484ad021a 0x1163528c2c8083))))) (q (q (w 0x23c202ac3530af1 0x29c000807300da 0x10448d40718512 0x73400040418222) (w 0x1a5c748800080fb 0x16f4000407f8a8a 0x2ae0f78000811b 0x1332063c6bd0001)) (w 0x3be1f083d90056 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,168),(2,1491011),(3,32040297603305829394718739),(4,9445881507353221120160),(5,1108005919353659542),(6,72544293960492768682025108),(7,138003206561927),(8,66527433515093),(11,163),(12,119860593524869),(13,2040039),(14,626472017819337760690201346101),(15,119860593524871),(16,50583239565331),(17,119860593524883),(18,702641815212294172),(20,1035937328454172822),(23,139102516093015),(27,15436669071),(28,9335065928869056536631),(29,67),(32,1139547055301206136),(33,549493036313665555),(34,9445881516149850865826),(40,126457864577158),(42,572024226576769071),(43,1026907036435193956),(44,69520577224711166858862737),(45,712789),(46,1139536065151549495),(47,125351507066965),(48,896320790189949063),(49,74357719601440902302056625),(52,153825244228819122878817944680273547534340),(56,614066621905435571060833452081),(60,508963938873499696),(62,15369347237),(63,1085494519158972589),(66,1103508367040241870),(67,9298244504369499873486),(70,16175145189),(77,4538376475924081524780),(78,1499256),(79,4685968447862754123823),(80,69825297080375),(81,8412422443576889213028),(82,4990044759106894406200985020563504),(84,1139531116677914781),(85,15503646887),(86,183),(92,9076843046387410673871),(95,69826572435503),(97,77380587593330974196670493),(98,17614238568163927229129579126329704476),(99,1148550411634614434),(100,139104395993303),(101,262468981064691778736762175492),(102,5071211541165059901782640269942837),(103,4169459613795531243565),(106,4169459613798350053421),(109,16643981366),(112,1026938370905677910),(114,923326994590113926),(116,73753182904656193365114957),(117,959370085461631123),(119,123616502338688522714783762),(121,468427693265363014),(123,135254427492565),(124,33853833920188962826453008),(125,34156065568772145859969028),(132,131956026753228),(133,140202833797267),(137,609136323133350497794323972231),(138,968382782677065863),(140,1153061707843330238),(141,20937491109219495116379289342525947970),(142,76473413541209353729253510),(144,2150187988283678258524364139307054),(145,2150190459931630967371980058451972),(147,131948576833633),(149,572013783833829431),(152,4161118240),(154,2555846082668395399946444628148290),(155,18611402966297560504365240302701027365),(156,1315106070867517444),(157,571987392802971655),(160,1040450275608510599),(162,16913187028),(163,508967238281003087),(165,123703179010133),(171,34088551882759),(172,792721505079361671),(173,3099179117818564100100),(174,51131451678741),(175,345767763420896643920314199892274473918470),(176,1139547611097530583),(177,122106193731507159713546269),(178,626472622282310621147679916205),(182,97315302375479),(183,1148557009912496290),(184,4685941425712012869679),(185,571990141984759834),(191,38387453335714109019439118),(196,56825933763533429223432332),(199,98531291680774055686422596),(208,14362796118),(213,2150187976495581556580910224474151),(214,218259904036963),(215,224307217989731),(216,16979255381),(217,1139534415213011092),(218,103364630290565),(219,135255031472341),(220,468430992672677956),(221,572010483016982557),(223,65289927088805083517845558),(226,344386859090315160897531027937547673681981),(227,1315106069726666756),(228,14647097636781151133702),(232,125905424130100),(236,34156065532741149415456796),(237,172882053778540440180121849458460360998978),(238,9372085527150213128245),(240,153825742729892266158813727112644022837252),(241,572013781216280623),(243,2068969206398035638029838209662980),(244,1324114368627269638),(250,778591552793370766900732199393155907787743771620328964117),(251,1085494519158989007),(252,55531041890309),(255,138554572218473),(258,90713400713236),(261,1144040757646008425),(267,77380661402834072996872407),(270,609131484625743565970310037524),(271,1139536058171293783),(272,1806001728584532012),(276,212945636320753039272520499204),(277,9408807865323961450646),(279,1148557008301646014),(280,7932924204995788906641),(281,69825498677327),(282,102266259734690),(289,53332018831392),(292,414377898989232148),(293,42540468506038256817591281268511187106),(294,123709555343517),(295,9445818464106941382829),(297,1139543212379906212),(298,2292174755704676234238832385720349),(299,18777495598732707710884514905230524448),(300,4949482416688577880360226479358100),(307,3959857172),(308,30239925592079),(310,86321998774414),(311,61026586763311),(312,1139542655241158743),(315,17614360195764928077464281604348329988),(319,262471701295256264959789809668),(320,729669461632794772),(333,468430991934496847),(341,10773348945742319231020),(342,1026943868463816800),(347,544997684701659233),(348,2576145826152753955805151369797664),(349,74357940935334443680751763),(351,614083548195143307569361199157),(358,2292174759936802141176765945798662),(359,1153061709319790782),(360,14905478176593353826336),(364,1139543211977146528),(365,1144045709810942134),(371,77078356133924276428005582),(373,76472528043445121845854343),(374,140202431144093),(377,59380540940373),(380,1384500),(385,15033172022),(387,1026906485068472348),(388,32040297616812779986280454),(389,1139543211977146573),(390,9408947489559142949079),(391,9371959417022582866041),(392,8301998720048258031644),(396,68010121097625910757654649),(397,118211795779636),(398,8080646800015889768598),(399,42041906555944420478323907749364383901),(403,3911124121526621863942),(406,2576145826152495624826925770776608),(407,33249297426088228964261943),(408,2150183032292170018338127460139029),(411,15101255878),(412,508962288934977606),(413,53332622827552),(414,139100905775156),(417,8486515701484524347494),(424,1139537163924217958),(426,3837386685927330865168),(427,17046683702),(429,1139533865389334624),(431,631425892858636198657391329308),(444,80273342496835),(446,15053115172981817532478),(448,262474118187642284387105824774),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(455,80273342496881),(459,4990047236500343779694526687797298),(460,544994935452770372),(461,1080949680596918300),(462,2211045118801780238390740793073710),(463,1139543211977080992),(464,572008835024666671),(468,269902968825057839341090422788),(470,125358017388676),(471,1751958533391704108),(474,454910295165779973),(479,4169432591650964299855),(483,571996308160118705792941793333),(486,117661570228358),(487,126457663250566),(488,71939572733229025648033926),(490,391851654649405462),(498,69822679760918),(500,30240126771220),(501,139104395993304),(502,81917307691037),(503,15053020595190753755202),(504,53332153065504),(505,923326993851793540),(508,932334193106534532),(510,441403896880578610),(511,986377388634980484),(513,8302003196159423725700),(515,6752283039184582787217),(516,136349576364152),(517,1148557008301613218),(521,9335034403677772824780),(524,1080995317242536077),(530,2555860939762476901350322098241602),(535,1013428677843779720),(537,1842030525603495980),(538,9408884439714383716527),(541,9408979020803176939572),(544,5172618633494152180603390147264674),(550,77078171666487937781727422),(553,4169459613798752854093),(568,131956429430928),(569,1071984270166769830),(571,270246217769164845),(576,15052948535398095282194),(588,53332421566486),(593,118761551593620),(595,604180029024783576819063898120),(600,1148557009174143191),(601,1035947775090065607),(603,144297005566904261862805316873531551170626),(604,62568405198181712555810952),(606,17614340000019892293831591029203410983),(611,118761685827734),(617,32040260853936719080628262),(630,14757823148216879308818),(633,62128917299229),(634,1153060609606951141),(635,3173222820734921252885),(637,4685860351023115575332),(641,9408979022454189211805),(642,1130522268155822230),(650,70126220901793326004887605),(651,17181712597),(653,74357830281905344559308966),(669,140752589619408),(670,279806488954918483400961171522),(679,140202431127709),(681,77380587570805837959577750),(686,572019281593229374),(692,9371648620262064889941),(694,9408884439714182652111),(697,76473708774696121551028412),(699,274854729019061315146927759404),(703,1153061708514320574),(708,986391683225854100),(709,8412670146501176369202),(712,77077913376038260135559344),(714,468429892288651341),(723,1567305453124837404),(731,1148550411634647175),(738,7563894739682615935108),(744,1040450275608117380),(746,2150158270771006118242927549612052),(747,69827176546359),(749,508966138500743185),(753,1148557009375502524),(755,382838957366747165),(756,1639371844329504812),(757,1639370194458083372),(760,1080990918659203204),(763,1130533264211607716),(768,262471399174598936929398964252),(769,5010290027186555892559742743249000),(776,136898996650116),(779,1144046255204147305),(780,77077323003628769311244420),(783,1139528367697477686),(787,572019281996030039),(790,5132068672287477158941551637012628),(793,1144046262788145326),(796,4021840609816753848364),(797,66527634841684),(802,16980549684),(807,9003056068993060839629),(809,77380144857964065217847501),(810,140203706310846),(812,116559037759504),(813,1031443076219510932),(842,1153054010859167901),(847,1121513419298078772),(851,9445881516147703382178),(856,67626743799828),(857,123709353918621),(867,1153061708313092311),(870,631425893596569014752557375636),(871,623981325742848302654073995317),(873,553977392339886100),(877,9445881502405955821775),(886,38387453524891684802445374),(891,140754603065534),(892,62126098341920),(897,1153051261340926013),(903,139104395993301),(904,32040223852359431087235076),(908,69822679785494),(909,1769950938648330244),(910,1787965337157812228),(912,1751958533056086060),(913,1823994134176776196),(914,3318039),(916,57180846399558),(919,9076766447255224893572),(920,2150183031989975479446664110243861),(922,508967238012510225),(928,6715317466501063868470),(934,3350807),(935,1769964133459124242),(939,10804756496),(941,2064438),(943,25995041347460474903633926),(946,3252517),(948,3350821),(949,972865490509791241),(952,52896740328292604724740232),(954,3350823),(957,1783483730447679532),(959,1819512527466643500),(960,140204712927448),(961,100615112933508),(962,76470978332271153312407700),(966,29140078297108),(967,436899197472735261),(968,46733808017437),(969,1148550411231862941),(971,64080005122493576140341332),(973,3252551),(974,3318087),(976,14794766178158820032578),(977,14942340130748496445506),(978,14610298737421724516418),(979,1002763471934474052089535889474),(980,1148557009375518910),(981,1148550411231887567),(982,53331481591837),(983,468430991934283783),(984,1837537925454839866),(985,4169432579003291901989),(986,7637744768020833730696),(989,3318109),(992,9150598490336890331256),(993,3318111),(994,80273342496875),(996,468430992873914404),(997,1085491219751608480),(1002,83021651173429),(1007,1026900988382969956),(1008,954843394345042004),(1010,2292184663457042560691373179519020),(1011,138548264091780),(1012,1143994578694602878),(1013,131951194325124),(1014,963850593599782998),(1015,819735405523927094),(1016,1035908187637710950),(1017,1008886589873487968),(1019,65289853518024662282641556),(1020,7315234848),(1029,8560329707622524969126),(1036,1286291),(1054,76774759498350972927189045),(1062,54429382639636),(1063,140204511649967),(1065,1040449722765156487),(1072,1040450275608510614),(1073,7674633757517434462344),(1075,135254360342726),(1077,6936818032816577216652),(1078,7748474768760792842387),(1083,9003096602489420095684),(1088,3837377668281373466660),(1102,138548934582325),(1114,1153060609002537133),(1115,118211594469559),(1122,1139537164662710374),(1128,1117012568181407864),(1129,9335137996365948010692),(1130,532374064956513608725628518535),(1134,118761685926071),(1136,1153061709319676077),(1138,53332018634781),(1141,7932955736241568268438),(1142,32989040254996),(1144,1116972980930379896),(1146,29140279623709),(1147,126459139006569),(1148,2150173129678587115110931150110740),(1154,122106193731505509573689376),(1163,508966138500735047),(1178,4685981958661636407358),(1183,11601907081969565950015251543158740746973231956026),(1194,6510313489),(1203,56631157776466),(1204,76473782525628771802038429),(1205,1139548161054703677),(1208,69825297276990),(1209,1148557009375371469),(1211,819740898182479925),(1212,3837386691972967055367),(1213,572024230469492798),(1219,34088551882774),(1220,1148557009375576279),(1223,140202229817554),(1224,116558367064148),(1226,1067469667436363860),(1227,9445881522749001597090),(1228,495453140528439366),(1229,139102651064477),(1230,1148557009375387855),(1231,53332018872397),(1232,110621398517234025747955790),(1233,1153061709319930044),(1239,572024230469156911),(1240,69823015346224),(1242,9408979023553701257378),(1243,4464621033075656753200),(1246,140204713058533),(1248,860284847150874779),(1252,69827176415287),(1253,4685941425714630418487),(1255,1144046262788145343),(1260,3173137230899041058820),(1261,30240126828564),(1262,12819243040),(1266,1153060609002873020),(1267,139104663568468),(1269,262470492037476332793191841836),(1271,1139547059529613432),(1273,972863841108033671),(1274,572019281996005438),(1277,486445941139406933),(1279,15101264080),(1280,10469425180),(1281,876598),(1283,1153060609002676412),(1284,140200551833772),(1286,9408979023552896049314),(1287,17047691390),(1288,69825498669118),(1289,139102919475354),(1292,120409275211926),(1294,10134519894),(1295,14430150839),(1296,69822679744544),(1297,69822679760934),(1301,62128917299232),(1302,544991085953859592),(1303,2555860942180513008015369606545454),(1306,572019281995948094),(1307,34088551882790),(1309,4132561606655657517102),(1310,17614360195764021198591594200123359236),(1311,623995533130310267332200071364),(1312,32989040255012),(1313,138553901129833),(1314,55531511914578),(1316,9335097462319832735908),(1317,69822679785510),(1319,1139514621251829917),(1321,9371765740244883914894),(1327,62128917299292),(1330,62128917282848),(1331,1035913684323213340),(1333,1148555905367113890),(1334,1148550411634614491),(1335,30240126844950),(1336,779215654804922503),(1337,55531511914516),(1338,1148520720055378070),(1342,631425288912419899384035377314),(1343,1026920776303419446),(1344,17114325164),(1345,846779545021554828),(1347,604184865318429859854844076052),(1348,70126220505421030774784055),(1350,508963939007643716),(1352,140202431103133),(1353,7305658333200229924999),(1354,73753035317191154129543332),(1356,1035927977974374454),(1363,1000287592003346619396503273478),(1365,6715317457704702353462),(1367,8560320698775009263749),(1370,17046528094),(1381,594278926303732231058777817224),(1382,1013428677307326624),(1383,9076897086833086128283),(1384,311992929939422362203222278210),(1385,936835043887792261),(1387,7600914334117495226512),(1388,16711598134),(1393,9002984003701568995476),(1396,9445818464106941358256),(1399,10256777048639016419346),(1400,8892267488468502978696),(1407,314470321470415540720478142508),(1409,77380587354576423546912816),(1410,9445872502350774812829),(1411,9371765741894151356558),(1417,77078319285482021289984190),(1421,8855473099851636269140),(1426,508963937061052424),(1430,855780147206471825),(1441,1139548160517644349),(1442,9445881518895878471842),(1446,1144039658134085701),(1447,62126567981073),(1448,1144039658134380649),(1449,1026920778719633462),(1450,1026937271394050132),(1452,8855464092651978825812),(1453,140754468757692),(1454,1153054010859258063),(1457,138553766912105),(1462,7047444454062500708488),(1463,508963939007627272),(1464,382843355748802580),(1465,1153061709319946430),(1473,139102919516317),(1474,968371786755506323),(1475,47832917008403),(1476,1148557009039925461),(1477,53332421550148),(1478,572010485097168925),(1479,572010485097603104),(1480,1153061709319692478),(1481,4501460462632102674469),(1483,1026899886589354017),(1484,855771900198133895),(1486,72845344589573134576918664),(1487,123314344747336099095494722),(1488,69822679752751),(1493,508960089911697440),(1498,69827176046639),(1501,33853944744784538091667500),(1505,1148557009711145198),(1508,1139543211977072800),(1512,468430992672809039),(1513,1153061709319692471),(1515,486445941273698372),(1520,8523595835),(1522,468430992873545735),(1523,12684083232),(1527,1040432131183337622),(1530,1148518522240155798),(1535,118761685434439),(1536,58830852235332),(1538,5719867316400044381368080398434316),(1539,9408979023553701355727),(1543,1148557009576927420),(1547,981902380337037398),(1549,2576128491365168170659189658861612),(1551,76473561164678446676459677),(1557,77380661402830224840515750),(1559,122408425186410819356295234),(1560,119688342092277903713206338),(1561,12913288357382778961998),(1562,54432000286740),(1565,6510329873),(1570,7564011834922329342097),(1573,1157564208629399648),(1575,468427692862636064),(1577,29140413816852),(1581,57180980633668),(1582,3837386691975785865248),(1584,56628540227631),(1599,1080963974248079414),(1602,135256373731543),(1604,135255031472338),(1608,508966138500882449),(1619,508963939007438885),(1622,33853944744784538091667493),(1625,55531042127892),(1627,436899747497435168),(1628,52232909922324),(1629,9335137996365679403184),(1633,86321663098964),(1636,53330475188253),(1637,7563885732483294199953),(1638,46732801359901),(1640,549493036112338997),(1641,1148538315932745878),(1643,140754603090095),(1651,9408695262138332397718),(1661,1153061709118578919),(1663,17114521813),(1665,15089819494550180372486),(1666,46732935602205),(1671,1139548160517644476),(1672,139102919516314),(1678,131956831363177),(1681,69823015346208),(1687,118761685901447),(1688,1108012516356276359),(1689,9335137996365948010660),(1694,81917643235378),(1695,972895727750643847),(1696,77380587633871624294744226),(1698,1153060609606852813),(1702,131957436235919),(1703,391858251249369095),(1704,141304358772848),(1712,8892344050210917433480),(1713,131956697145449),(1715,9408884439712303276198),(1716,1153061709319692351),(1717,131951059804241),(1719,76473782561602588541460497),(1720,110016382124033657992216644),(1729,2292169807571370293487072987627524),(1731,508963937866604583),(1732,116561924366501),(1733,138003206561942),(1734,1139534415213011140),(1735,2292184663457042605729569818902594),(1737,127008090284179),(1742,544991085618315332),(1744,140204712927415),(1749,1116979029250982008),(1754,262463237929061735117369688068),(1756,138548129570897),(1760,508967238012510256),(1762,1008926177124515936),(1765,1067448230181314708),(1773,262474118187664802384907116550),(1777,69826370822199),(1778,119687567288493311217205314),(1780,1067476821242126496),(1785,1148550411634647206),(1787,77078245480468785201938582),(1792,6494042131851214160008),(1800,572008833883758630),(1801,986392782737481878),(1802,1130507972356915350),(1804,55528894382125),(1812,1153061709118554327),(1813,1842030525804879918),(1814,572013783833829438),(1815,837764099563708551),(1817,932349587208978577),(1821,114912320618564),(1822,495453140528382039),(1824,1139544861982875836),(1828,1013428127954239648),(1829,1002768005627685544232784904196),(1831,468427692728123400),(1832,3837377684776531107872),(1834,8523726907),(1837,62126568210477),(1839,508967238012370989),(1843,9482765964655509372982),(1844,140204713058535),(1846,1819524075560099884),(1852,14610298722576773791788),(1855,1819512527802261548),(1858,140754602672239),(1859,138553096519884),(1866,1576329145255452749),(1870,9408915964910768808070),(1871,140200551743650),(1872,631424986976148929154229993622),(1875,247607957420766206619247853574),(1877,1819512527668027438),(1879,1117024664285020265),(1880,3837386691973973835783),(1885,508963937866588197),(1887,6715317451105015078933),(1892,62128917037073),(1896,10773348928149528936452),(1900,614080526102013752174257012856),(1909,77380587431177754084917405),(1912,8486204891529061244949),(1913,17181712600),(1914,1842034377115516977),(1918,626473226744648405330503901217),(1925,139102919499933),(1937,9334836216703174738065),(1938,17614238568165740544017971682778382365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506472 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339a081c13d1709 0x2aac45c410f8986 0x24340d8891e824b 0x163c74e85928293) (w 0x22e40a588ba829b 0x6941e34153917a 0x5ae03b800082ab 0x5ee40281b1100d)) (q (w 0x76a0c2c4590bb5 0x2443b841958726 0x305c232839e8337 0x1c2c27a86c31792) (w 0x16e400041cd833e 0x6860d088ba839f 0x7ae0e681d580ba 0x20f7c19d1c65))) (q (q (w 0x7c4000406f80de 0x7460e8800083e3 0x37020f9cb6d0469 0x7ee48689071636) (w 0x14aa0f6c1ed0001 0x2e620fec24315a2 0x2100c8f10812 0x82c008420d85fa)) (q (w 0x12f451b421992c6 0x1bcc4ee8ae88437 0x89e3608e28844b 0x56a11dc34f135d) (w 0x261c0ab815b8062 0x168c2d68944847f 0x1fcc0c88024848f 0x96e3858a0684a3)))) (q (q (q (w 0x9ce45d802f0c3d 0x1da46818aa70555 0x245c5cf87a313d6 0x13fc5b783d9009a) (w 0xa4431e826509f2 0xaaa13ac4550c86 0x13fc5cf89eb0ed2 0x59c0f9428389f2)) (q (w 0x9b40c38a71027e 0x4340d188470002 0x12ca0b3c08f00d6 0x23540cd88630106) (w 0x68c5c1800110a6 0x211c0b38f2300d6 0x9cc26f88c883e7 0x59c4f981f30c3e))) (q (q (w 0x66c791406b80d6 0x1fbc03b80ed00f6 0x211c03588190002 0x55c193406b8346) (w 0x23c661407789ee 0x66e2de88d282cf 0x14ca0f9c0170705 0x85400042958e0a)) (q (w 0xa862df8000842b 0x92152c3a905e5 0x266c0df8ae307da 0x1a4c00b81f309aa) (w 0x83446840258fce 0x943f6802f054f 0x5c1f983ff07f2 0xbc47840258fce))))) (q (q (q (q (w 0x9418d869f0fda 0x5c1c387e703e6 0x1fac0cd8000804b 0x1f7a155c1f30712) (w 0x1fac2d580010336 0x1f9a0cdc1f30712 0xd343af42ab8556 0xbd41f0804d0fde)) (q (w 0x8cc09b859501e6 0x2dc42a4824503ea 0x2e2c02d81db1102 0xe4c1c787c5038a) (w 0xde400082ab0fbe 0x1f9c0cd80250fc2 0xdc4161849a81e7 0x1f5c73f85571ae2))) (q (q (w 0x90c62787a31776 0xaa470c83931716 0x7163528866826f 0xe1c1c280f30fd2) (w 0xffc3f380250826 0x3ce00b83f907e6 0xfcc1ff86190825 0x1fcc012801707f2)) (q (w 0x1fc20edc7e701e6 0x1aa43ef85dd05e6 0x132c28284f50aa6 0x135c0df871901fa) (w 0x1fcc38581db0fd2 0xe1c1c287eb01e6 0xffc01284130fc2 0x5c1fc83f30fce)))) (q (q (q (w 0xfe41f983ff054e 0x16c31d40f3802e 0x26e2e9809a837f 0x5ba00ac0150145) (w 0x137408e40a38d16 0x5be352830c823b 0x27ea0edc01b1625 0x173c2bb41f58b56)) (q (w 0x85e3368216854f 0x113204fc265013d 0x1a8c0a6401b8036 0x92e37f824a829b) (w 0x2762132c5cd0751 0xa7400042ab8076 0xa7e14f8000853b 0x20e5c1cb0001))) (q (q (w 0xa8c00042af8b6a 0xa6614c80008547 0x214bc2970001 0x1d400042118422) (w 0x1ce039800080eb 0x2036c06d0001 0x83c00042138426 0x8261048000841f)) (q (w 0x20e9c1d30001 0x80c0004207840e 0x617c80008407 0x104a158cc01127d) (w 0xfcc1fc83ff0806 0xace3f38025002e 0x1bac32f899f0561 0xe4c4e4897117c2)))))) (q (q (q (q (q (w 0xcf412842b1869a 0x9145dd86d90486 0x19d435487f10f92 0x17741588c5b0e5e) (w 0x2e2c3c187ef032a 0xacc6e2843b0fd2 0xde43e283930336 0x3cc32287eb071e)) (q (w 0xfe41ff84130362 0x1f7c3f3801707e6 0x184447880250fc2 0x17b4046855e804b) (w 0x1fac0f98389004a 0x963f380f30c8a 0x187400b83850b19 0x73c3f483890fd6))) (q (q (w 0x3e2079c6a30fd6 0x3cc3f440f9976a 0x12b401c835a81e7 0xd841158ad6832b) (w 0x6a0cdc11f17ea 0x2e7a0f9c3630c56 0x946297852d0a26 0xa6614f82990469)) (q (w 0x4143b08003038d 0xc8c19487250e42 0x79416382c91d56 0xaa416f84f705c2) (w 0x19fc01b8866853f 0x4443528ea1030e 0x18240a342b1832e 0xace01881c6828f)))) (q (q (q (w 0x307a15ac3291cb5 0x1a442fc8a4900fa 0x4340838024857b 0x50e0a1886c820f) (w 0xabc2a281d3155d 0xa601484c683a7 0x7460de84fb03a1 0x2e72160cbff1269)) (q (w 0x38bc01242cb8546 0x60c0c3813d027e 0x318410d8ea685a7 0xaa40ab836f170e) (w 0xcc4ed421b8696 0xb5c0914033806a 0x12b41ad892c806b 0x33ea091c20d1256))) (q (q (w 0xd7c5c842d78d82 0x17a417942df8c6e 0xc8447681c90fa6 0x10144b98a0711fa) (w 0x25e470c8b831b8a 0x20ac16f88bd0552 0x15044ce863711ae 0x24b41ad82d71246)) (q (w 0x2164349899685af 0xe4c3c842df8d4a 0xb7c47e892105ae 0x293a16bc92d06b6) (w 0x234125882b0c4a 0xb5c2f685e30186 0xb7c47e86a510b2 0x32b2061c92d06b6))))) (q (q (q (q (w 0x150417987c90372 0x73c0f6851a85af 0x7c011802485bf 0x32ec6c440198032) (w 0x19f414c855f1a66 0x5c4f284f5062a 0x8e04686910bda 0x5c3528c85132d)) (q (w 0xa543d5808685c7 0x3a1a043c4d702de 0x135c5ae88390d2a 0xa560a2890b01ba) (w 0x29f2172c5b10ca5 0x93e30e8591049e 0x18ac11a807d1529 0x1bdc33786c90212))) (q (q (w 0x151400b86f50232 0x75c1d285f68233 0x106405341d78bfa 0x35344db8289015e) (w 0x1ac3ff42e98c0a 0x35bc177c82100d7 0x22e446388e505e3 0x1a443608d1d117a)) (q (w 0x1d0217ac6af0e2a 0xbde45e88c7024a 0xe640fc81e107c1 0xbd453f8455117e) (w 0x347445e88b9118e 0x1f42b042f59406 0x9217cc6910bf6 0x230217dc06f00ea)))) (q (q (q (w 0xbd6056803b05ea 0x217ec0ad04e5 0x5ac17442f585ea 0x65c1a28ec90ffe) (w 0x115417b8b91044e 0x2b417a88c71182 0xba63ad82fd0606 0x22ea17ac123121d)) (q (w 0xfba17bc8b90022 0xc8c47642ff9dea 0x3542a084950c72 0x31746278609028e) (w 0x28ac29784e704ae 0x90c16a800508aa 0xce212bc2a918c2 0x370451b829f0aea))) (q (q (w 0x318422a836d06d2 0x125403443038552 0xac41a2829e80d3 0x95c41a8137060b) (w 0xaa416a800518c2 0x34744728127095a 0x55c1c08370861b 0xac41a282b5146e)) (q (w 0xc344a1882f0df2 0xc3668e88e5024e 0xe4c0fc81b90549 0x3184152c29f0a82) (w 0x250a18ac4f70552 0x23b41918315059a 0x28dc0ab84f7046e 0x62c75083451d3e))))))) (q (q (q (q (q (q (w 0x12b400b8111061a 0x1b0468e81270d4a 0xa4c32c8ea0859b 0x241c1b88377068a) (w 0x14241f1851c8637 0xcac71587bd0f8e 0x28ac29784e70636 0x115436086a5095a)) (q (w 0xc6e08886dd120e 0x2a4c192ccc30f2d 0xcfc51b805903be 0xd1474f816b053a) (w 0x6447508805104e 0x44418d818b0326 0x5c166890118c2 0x347409386a50552))) (q (q (w 0x125407740598d82 0x16417442cd81ae 0x23b41a284f680b3 0x251c41c83030562) (w 0x239409384ad12ba 0x164485830d1a3a 0x7641f0405985d2 0x127424d802d08f2)) (q (w 0x1406f803313b6 0x55c18a40df85aa 0x12b415881d9868a 0x33344158923124a) (w 0x16447e82a91a3a 0x1ecc13b405985d2 0x35c07e834706d6 0x290447682bf09ee)))) (q (q (q (w 0x64c1818d3d02f6 0x95c06f84550316 0x23944898919028a 0xb5400286af0022) (w 0x37e68e81270552 0x6144aa839d06ed 0xd540c982931876 0x23ec1df8c6108aa)) (q (w 0x49c06f8901120e 0x347415482d5000a 0x1abc02c84e305ea 0xd1c5f3405985d2) (w 0x18f42ee86390ae6 0x313c21880d50726 0x1be429784e715a2 0x1435782431456))) (q (q (w 0x35622a801105aa 0x10ea02cc0590001 0x2e2c16b40df802e 0x26f445f8a7f02f7) (w 0x2b412186371182 0x95e02c875b0076 0x6440c98bd305dd 0x1d6c174c2fd0dfe)) (q (w 0x2a6212bc05904ae 0x24c212bc257015a 0xdd409b8261053e 0x26f41a2805f146e) (w 0x4401d863716e6 0x2e7400c43038dfe 0xc0e3528302861b 0x116503833f0089))))) (q (q (q (q (w 0x18dc18181371221 0x26f402f80110076 0x90c1c9817a8607 0xc0c06f89131222) (w 0x4401d8637137a 0xddc11c873082f7 0xc0e0088a4111da 0xe5424a81c71099)) (q (w 0xc6e1418c4f18ba 0xcce151816b0619 0xd140888e130456 0x25543ab829f1b72) (w 0x1dec3b2831b0a5e 0x318418183290646 0x5144a38839026e 0x18dc1548d0512a6))) (q (q (w 0x5ec00080110076 0xa7a0bdc25700b2 0xaa44988c611ad2 0xcd66b484f68637) (w 0x1bfc2f1832111da 0x2e0c151830c867b 0xf84417880d00ce 0x18dc27f852705ae)) (q (w 0xb5e1c9899d0316 0x2e2c16b833514e5 0x64c01d831b0726 0x4419e86ff0322) (w 0xb5e008833d00be 0x39e2186c9bd1221 0x6e413283150392 0x38642a082f312f2)))) (q (q (q (w 0x3184186839303f2 0x16416b8913122a 0xaa40bd80110076 0x2e0c19941b984ae) (w 0x6e60dc800084cb 0xb5e1158e130031 0x5ac0888b9d03b2 0x251c41c88150546)) (q (w 0x1644a981450022 0x6440c9818b04ae 0x5ee00081b902f6 0x13dc6998345059d) (w 0x166452088ed037a 0x178c19086ff0362 0x5ec521800111ee 0x22e20bdc05904ae))) (q (q (w 0x13a41fe41b9815a 0xd1c0ae8aa683b3 0x7644f587a30c02 0x2f5a0aec2a91c32) (w 0xdd41e983231476 0x18141a2899906e2 0x574297898916e6 0x150462e8e5112f2)) (q (w 0x240c31b89bd11fe 0x318437f86a5119e 0x209a12bc5a50552 0x64c0c8880504ca) (w 0x26740dc82570316 0x5ec480805901be 0x32da06fc17b1216 0x1504728842502ba)))))) (q (q (q (q (q (w 0x1b744de83f1043e 0xaa463087af0c6e 0x23c192421f8b4a 0x111457880af149e) (w 0xd5441382a302d6 0x62c0c98191100a 0x240c42882fd043e 0x447d85a5119e)) (q (w 0x240402c80df1216 0x1bfc06140df82f6 0x392c13b40c3925a 0x5ee1a38e7f0e22) (w 0x248c00085a50185 0x14ea02cc05901be 0x30e38082e70db6 0x51206fc4d70eb6))) (q (q (w 0x147c06f81531b42 0x5c506421f80b2 0xc1441c42578d4a 0x52c2a3825712a6) (w 0x95e1548c611a0a 0xc52061c4d70185 0x15044bc82b1068a 0x17c06188391276)) (q (w 0xaa40a58d1d04ae 0x2418c40c39a0a 0x351420583631522 0x1b0402e81a5160a) (w 0x30c0a283110e02 0x16400b821f1a0a 0x3bc41f480de8013 0x251c4628343105e)))) (q (q (q (w 0x14e2004c0590012 0x1c0417384b10872 0x2600480008187 0x22e447680d1085d) (w 0x42c26b82fb015a 0x69c5a7880481bf 0x8bc06183450316 0x37c195890b104e)) (q (w 0x1640048001120e 0xe46d088b88187 0x30c02c890b11f6 0xc2c00c40098012) (w 0x232c60384d702de 0x265c14a40c38d4a 0x1c1426b816f042e 0x30c47686a5002e))) (q (q (w 0x30e02c8009015a 0x2406181eb0289 0x22d2061c0590296 0xc5c68840df8e0a) (w 0x37c3128019046a 0x8bc258899d04b6 0x5c0618321010e 0x54a043c0590012)) (q (w 0x7342fa805d0d4e 0x30c04381450e06 0x52c00487050a3e 0x54a043c01700b2) (w 0x21c00040c3815a 0x37e0498018810f 0x265a085c1cd00b9 0x85c48586a50e0a))))) (q (q (q (q (w 0x24428870509ae 0x242a004c08700b2 0xcba0a9c8fb0072 0x6e20b7c3451d0a) (w 0x164043800902a6 0xb401589da8013 0x2462015c03316de 0x6443c7402d80b6)) (q (w 0x78413a81f480b3 0x29fc0fc8b6f010f 0x230c46388bd117e 0x64c09b4153800a) (w 0x1f920d3c9371022 0xc0c14183230862 0x2eac296852f0df2 0x97420b846c8373))) (q (q (w 0x73604080b10f6a 0x13da0dccb970371 0x2dbc02680d71b6a 0xac1c98339043a) (w 0xd1c15340d7895a 0x35c0dc41e180f2 0x35ac0d381b980be 0x29d411a8237039a)) (q (w 0x44402f8197149e 0x85e70c80d683eb 0x7d441a882d08aa 0x1a8c4728111109e) (w 0x7d6360805f0552 0xec410fc6830389 0x11641498339014a 0x293c11a81cd1012)))) (q (q (q (w 0x65c088884f14ea 0x24a468283931056 0x82410981f51242 0x1abc38a86c1041e) (w 0x29615785990d46 0x23b433983211345 0xd142c184f7038a 0x8262568b91044e)) (q (w 0x17c49d845501ad 0x2d1411b820912ba 0xabc351811103e6 0x82449642278b32) (w 0xf82052c0a5044e 0xac22a8393010e 0x54c10880a4810f 0x2960028599055e))) (q (q (w 0x232c360869105e1 0x22f463f815311ca 0xa3431c4153918e 0x33c6e0863d133e) (w 0xc04567860508ea 0x8d40c581830036 0x1a4417c80d51d3e 0x151c15486a30dba)) (q (w 0x35622a81f30a8a 0x23b40b583210399 0x1f476484f7102a 0x4645a28197068a) (w 0x1a8c35787151072 0x49c68280d503e6 0x3704302806280fb 0xa2400485450d46)))))))) (q (q (q (q (q (q (q (w 0x46615e810880c7 0x18c03e42099706 0x15b40a984ad0222 0x2400b80a50a8a) (w 0x2e0c427811880c7 0x341441a895d0d82 0x54c03185450ada 0x18e0048017014a)) (q (w 0x34141cd820903fd 0x15142b6806303e6 0x2400b80a502a6 0x7d40e580f280c7) (w 0x5ac00a805702b2 0x8d411b80d70372 0x444351819714ea 0x358c02f86dd03e6))) (q (q (w 0xaa410b401588aa 0xa7400a405788aa 0x8d411b81b91276 0x15c2c5819714ea) (w 0xaa4351801708aa 0x17c00481f30222 0x4bc4c740159ac6 0x2242b981790ce6)) (q (w 0x2e0c35781090bfe 0x65c53a8235149e 0x1ed402bc1f30222 0x5ac11a829d0102) (w 0x65c4ae81a714ea 0x4440f98015106a 0x18c6b1805f11ca 0x2400b8153000a)))) (q (q (q (w 0x15b41e2821e802b 0x20ac496805700c7 0x2940a980151a0a 0xbda00ac009002e) (w 0x6d450e405798fe 0x16b40f980d5149e 0x16b46b78807055e 0x245441486c10d22)) (q (w 0x341400b805b028a 0x54004802d00ae 0x24640438910805b 0xb46b1805f0022) (w 0x5417a8057000a 0x1a1c0874011815a 0x1a4417c8a090882 0xabc40584350a8a))) (q (q (w 0x1c0417140158156 0x34140aa8838805b 0x2400b802d0eb6 0x28340a2405f8022) (w 0x4400486a3002e 0x1740a2407d80be 0x4402f805700fa 0x1bbc18f4011815a)) (q (w 0x19c43428b5b0db2 0x1b04351859308e6 0x75c2e24057949e 0x65c53580190306) (w 0xd1441c81db1432 0x29bc51b8d0501fa 0x7dc2db80171196 0x77c351854505be))))) (q (q (q (q (w 0x444de8df30156 0x89400c405d8012 0x1b044ce86ff0d8e 0x1a8c45e88cb05d2) (w 0x17e00481cf0c3a 0xa8c5ce82ed0031 0x64c40a806302d6 0x254c41c81370316)) (q (w 0x262449d892d16c6 0x18dc056805f1a0a 0xec00481cf0c3a 0x51202ec01100ba) (w 0x2430e86a31786 0x6202ec05d0022 0x19f4127856d08ca 0x17e536870519f6))) (q (q (w 0x187435180ab1855 0x2472031c705039e 0x5c02f814b0216 0x17c0a580631176) (w 0x2400881cf00ba 0x11546c14011802e 0x17616a80050056 0x2c2008c0110001)) (q (w 0x17e0cc8081053a 0x18e1e581f10229 0xa342ee80e90c71 0x18140678dc10c7a) (w 0x3a7c11a801b0602 0xaa422a85ad03e6 0x5434882f91172 0x5c2a38545055e)))) (q (q (q (w 0x242c48388fd0012 0x78439a40158022 0x6e1498ec91876 0x3446618c53104d) (w 0x21e14e84b880fb 0x10cc2408b9318b5 0xd1c06984e715a2 0x14bc3d68a410136)) (q (w 0x33246298a2b0df2 0x386422a81910656 0x1f479140898552 0x240318011002e) (w 0x6c4028089104e 0x22e41548e1903e6 0x242b586dd015a 0x241c47e88cf1206))) (q (q (w 0x2d6447f890b095a 0x1ce200ac011002a 0xc4071823f075e 0x2642044c00700fb) (w 0x7cc0c18a4f036a 0x3a7c052c19d002e 0x5c157854505f2 0x1eb41f882548157)) (q (w 0x201202cc19100b2 0x1a440668d6f0156 0x16b436086a30a8a 0x2b445c8059104e) (w 0x241c00a88fb0012 0x4448188cf11fa 0x8d409f80a48157 0x2960f980171d3e)))))) (q (q (q (q (q (w 0x83c10183cd00ad 0x7340ac87b508da 0x29414e808100be 0x65c00b81f3149e) (w 0x386400d880502d6 0x16441380ab11fe 0xaa446789030b5a 0x242b580ad1172)) (q (w 0x5447e88fb120e 0x1fe415340578022 0x1cd42968079068e 0xa4c22d8ec91922) (w 0x15c0a240a58326 0x39a44854015802a 0x5600880150012 0x22e4016803911f5))) (q (q (w 0x242c0088015015a 0xa1a008c0010022 0x7b41b18091052e 0x12415540158c56) (w 0xe63828ef2805b 0x1c1453682e50031 0x2d0c47640498c3a 0x129425080d10836)) (q (w 0x33fc00840578d26 0x1b403987ea8157 0xdc03083ce80db 0x1ce26a85f080c3) (w 0x29aa062c0c50a5d 0x18740ed865505be 0x5c06340cd802e 0x33e07a8024818f)))) (q (q (q (w 0x20aa06ac1a31739 0x35e195892d1336 0x2594071cbab0571 0x2ac5158b831216) (w 0x3a45c1895c81d3 0x239441d40e9824e 0x395479240f3921a 0x2c6c413809f0522)) (q (w 0x144c07181fb1202 0x14bc515812701e6 0x15a448640e388aa 0x79445b88c68217) (w 0xf4c023857b079e 0x8cc24e8327186a 0x20d428080dd0a5e 0xfec483895f1286))) (q (q (w 0x38c05581270912 0x14ba023c4e50156 0xae2087c0ab0216 0x44426783b10e52) (w 0x43c515852f024e 0x11c354848908aa 0x231c1028564821f 0x2b415785450d22)) (q (w 0x1274539838b126e 0x20d428080dd12ba 0x3a4023810f120e 0x46c48640478076) (w 0x2ac2738423095a 0x3a427f82b881d3 0x28ac22a852f024e 0xadc20882b8821f))))) (q (q (q (q (w 0x49c074810f1636 0x115401d8a2b0a5e 0x28ac09a852e81d3 0x2ac4ab8455095a) (w 0x22fa087c0ab121a 0x1b7c668858d055e 0x6b423a86830c0a 0x44410e84cf1b1e)) (q (w 0x94427f82cd1862 0x139c354856b08aa 0x1dd40f48a36822b 0xadc3cf860f0dc6) (w 0x393c208818f009a 0x46622a840d0e52 0x43c08a88b90c02 0x28ac29784e7024e))) (q (q (w 0x3a42b583c5015a 0x53c211803b095a 0x27c71540e988aa 0x1e34736837106ea) (w 0x1e8c29782cd013f 0x108c5c7824307de 0x2ac4af89431296 0x101c58380ae821f)) (q (w 0x35ac0b5805f0126 0x65c088810f088a 0x4e2087c0170156 0x276c4768cb3072a) (w 0x46e29782cd031e 0x18c0498ad3070d 0x122c08d84451ad6 0x12b408884cf08ea)))) (q (q (q (w 0x1e6c3d1876707de 0x257c5c782430f4a 0x15ac4a584230156 0x2b446383c50d52) (w 0x3a4483810f002e 0x42c53240e98076 0x209a085c0ab12be 0x49408a811904aa)) (q (w 0x139c21184ad015a 0x15ac22a852f1456 0x14bc27380e3078a 0xec05584551456) (w 0x239441a40e3824e 0x42c071810f920e 0x11e023801901d2 0x1da40e389db06ad))) (q (q (w 0x18f472f85eb0fb2 0x10c41ca8393092a 0x10142568ad1189e 0x115429784f912ae) (w 0x2ac4868a2b0156 0xae2071c03b008e 0x10140718a2b024e 0x27a071c03b008e)) (q (w 0x3a6055895f1296 0x124c08d80ad118d 0x14bc16680e9031e 0x144c1f78c2f095a) (w 0x30c43cd8765171e 0x2ac4af894b0076 0x288446340e9880a 0x2c402f82890462))))))) (q (q (q (q (q (q (w 0x11146b5816b0106 0x2ac4af819701d2 0x293c0c4405f802e 0x2c44ae8297053a) (w 0x35ac0b580830346 0x241c02f852d088a 0x17e00b804701c6 0x43c01d82b91455)) (q (w 0x11c202810b024e 0x14fc5e8404780be 0x1a4443b855f1292 0xe2c5a685f3011a) (w 0x2e0c2118c4f0032 0x14bc273896515a2 0x90c0558957095a 0x24c272801880bf))) (q (q (w 0xa8c06a80af03fa 0x148440b816b0346 0x17c2228457088e 0x17e0558957095a) (w 0x2bc0498b830031 0x5ac0d182a301aa 0x111422b881712ca 0x2ac486805f0a5a)) (q (w 0x3e202fc03b008e 0xdd41458ed10cc6 0xc8c75583950726 0x1e342ea818f1cda) (w 0x2e3c1f782cd013e 0x1e6c04fc52f0486 0x12b46188c2f0eca 0x144c121803b0c6e)))) (q (q (q (w 0x173c2eb8a028163 0x2c605880e38ba6 0x1da074c2ef1195 0x2b407440f9869a) (w 0x3a60a784ad01f2 0x2c4290851308ae 0x2c602f804701c6 0x42e3d189051835)) (q (w 0x199c4d083bd1d61 0x125411c82c50cc6 0xca43c683771a06 0x1f8c1f7852b0216) (w 0x2e3c29684470f46 0x2c4085cab50486 0xec02386370156 0x2d476840b180be))) (q (q (w 0x41208ac71d021f 0x1d241cc81150006 0x8843bd83090ec2 0xdc45d083230e42) (w 0x292c1a683750262 0x2b445c82a907ca 0x1ca47278411009a 0x53c2568601081a)) (q (w 0x143428989030076 0x35406f80ae8233 0x20140b582a301bf 0x4642978955088a) (w 0x4660cb890b1706 0x59c4858af11e45 0xa8c0b581a3015e 0x111422b8805002e))))) (q (q (q (q (w 0x17c05881190a5a 0x66406f405f808e 0x37e0b582a30163 0x27a08cc0ab01e5) (w 0x144c3d187670c6e 0xec618879b0a1a 0x2394500409f8486 0x144c25680f90237)) (q (w 0x464256809f0a42 0x464071804700be 0xec08c810b00be 0x17c02386370156) (w 0x6ec0568124808f 0x14bc04fc8270656 0x301207cc0ab121a 0xd2473680d3047a))) (q (q (w 0x3e41b885d50a42 0x1e843a9832b11ea 0x233c4818c2f0a26 0x2ac4868b8d0f5a) (w 0x27c29540f9904e 0x11c07c80ab121a 0x914398404780be 0xdac1b486431482)) (q (w 0x291405688cd00ee 0x255c25684791972 0x17e05585250a46 0xe343e380ef0939) (w 0x12b402f8ad10a3a 0x149405589570076 0xd5a02fc5230042 0xa4419c82490e62)))) (q (q (q (w 0x17c03c842b06da 0x148c0558957095a 0x17e055895f0a4a 0xd145c181ef0031) (w 0x2b4466807712ca 0x2ac0888957095a 0x645c1896480ef 0xa8c06a80770846)) (q (w 0x148c0c9881702d6 0x6202fc0ab00be 0xa8c5ce80b108c6 0xc841b68b0280ef) (w 0x1e403488ec80f3 0x1c4c22a802b0a52 0x25945c1807712be 0x205c0b580ad119a))) (q (q (w 0x62c28f86af0326 0x17c05589570076 0x2b403588ca80bf 0x376c47640698326) (w 0x1bac27b831504de 0x13ec525834d009e 0x1ae5f082a907ca 0x12b42918ab500d2)) (q (w 0x64c07440698156 0x17c07180690466 0x4f417d405f808e 0xd4c13786ea80d3) (w 0x1a6034818280f3 0x1d1424e80330e35 0xec0ab8aef09ee 0xc22010c0210552)))))) (q (q (q (q (q (w 0x1dc48389f5056a 0x13c485816b1706 0xf94525834d100a 0xaa4481818b0326) (w 0x243429180790142 0x2f402e40338156 0x1aec191817312f6 0xf94525804f069a)) (q (w 0x114c087409f8552 0x27ac30387230ec2 0x27c184877f0e42 0x115401582b51b0e) (w 0x242c5c18077120e 0x20140278a1102d6 0x64c1f28a4b069a 0xaa446789030316))) (q (q (w 0x2ac48680330466 0x6bc2a5818e8067 0x1dd433582c90f3a 0x7a406080b50ee6) (w 0x1aec6f1860700ba 0x22e2027cd870552 0x17c02380ad0066 0x1b9436986ea8067)) (q (w 0xcc0c88a0080bf 0x148c010409f808e 0x3cc418834d00d6 0x11c05584ad0322) (w 0x209a035c09f0066 0x11c019806b0322 0xb7c15e80188067 0x1aa40fb85451706)))) (q (q (q (w 0x2d4c63f8a991196 0xcc05680170b32 0xbe416f8c1e808f 0x307a035c6910bda) (w 0x11c08d409f85f2 0x15140358964808f 0x82c30b8b510d52 0x5c01985990156)) (q (w 0x2d6c354815e80d7 0x1abc3898d1d03fe 0x34ca058c5990156 0x290c34885ed1c82) (w 0x17a05ec59911ee 0x2e8413583750a46 0x2c405e856b0612 0x6f412083210646))) (q (q (w 0x8427b84fb11da 0x38c1a68a4b02ae 0xcc28f84ad00d6 0x1ae08c805f808e) (w 0x299c41c81d104a5 0x1ac682839b060e 0xcc023805f095a 0x2654348809e808f)) (q (w 0xb7c00b85451216 0x240435489070a8a 0x6f41958a4080bf 0x17c413890b04a6) (w 0x241c48080ad1172 0x2d542d685a50b56 0xce0198599008e 0xdc475868710cd))))) (q (q (q (q (w 0x1ab41ae818704fa 0x183c7154047822e 0x2e7c17f86eb06de 0x148c27f84f90aba) (w 0x1ae2ae832c80bf 0x28e50780170145 0x5640488dab1e45 0x1c600b828900e2)) (q (w 0x564158829d1381 0x6d40bb802500c6 0x2c600b88190642 0x1ec0408e9f05a5) (w 0x2c41b740bd802e 0x44440c80bd00e2 0x53c76488130eae 0x34c2038c0a312c6))) (q (q (w 0x3b6436c8dab0ce6 0x37dc52782350bfe 0xac44278a7505ae 0x1c41a281970222) (w 0x28c4b186a50d82 0x13e40354071802e 0x28402f406b89fe 0x232202fc06b0a46)) (q (w 0x1402f806b95b2 0x141a6806a800b 0x160568071024e 0x16002820d12b5) (w 0x58202fc19900ed 0x144c1d0406b8542 0x111c1284071869a 0xca41338e2b13d6)))) (q (q (q (w 0xa2c1ba40a191da 0x28e17d80771026 0x2c60cb81050166 0x73c2f68545013d) (w 0x2e0c058409f802e 0xb841a684ad0276 0x2e7c3a6834d0552 0x23bc4a780a100e2)) (q (w 0x13e427f800500d6 0x348c16184fa80e3 0x1c625680710143 0x204c0b58b8300ed) (w 0x1c403bc18b0326 0x2342038c00500d6 0x1bfc4ce8b83008a 0x1ac464807112c6))) (q (q (w 0xcea002c017000a 0xca475589eb185e 0x160568004808b 0x293c12586211289) (w 0x23442f98a070b3e 0x1bfc4ce8b831272 0x5c2cc86a5137a 0x23b4133804480d7)) (q (w 0x11605088ef129e 0x111422b80df1025 0x65c40c80a280e3 0x13e425680451706) (w 0x258c1a6807709fe 0x2b4464800500d6 0x213c15e88d0808b 0x15142b686c11706))))))))) (q (q (q (q (q (q (q (q (w 0x3abc2cc8963002e 0x1144ad8005048e 0x47c70a8d4480d7 0x2865c188c911a2) (w 0x15745cf8e2b1a46 0x1c4c4ad88ef129e 0x282051c51f0dba 0xf144e780a3069a)) (q (w 0x2c140f685930b1e 0x147c03586dd0e26 0x1aa475785450b32 0x1144ad8005048e) (w 0x2a4084406b802e 0xaf411a87130ada 0x5c2a282f9160a 0x204c0b58aca8143))) (q (q (w 0x64c1e28279050a 0x1ac2c9858f0316 0x1aa4050825f03da 0x147c75782470a8a) (w 0x1144ad80050b32 0x1a944da4005841a 0x266c4844045802e 0x28ac4ad4005800a)) (q (w 0x16106800480d7 0x28619588ed01b5 0x120c26a84a501a2 0x140448489e7106e) (w 0x25841068005106e 0x23144914005841a 0xd343ea82c08147 0x9401f81cc8153)))) (q (q (q (w 0x5dc0ac813d00da 0xcfc11181991e46 0xfe00b8081053a 0x11a036c4890639) (w 0x1c3436c8a4f17de 0x19fc33986870336 0x11e00b811111ba 0x6040b486d912c1)) (q (w 0xdc0428d3f001e 0x37a402383c700a2 0x1b43e0801908ca 0x44429b8535159a) (w 0x5c0d284d7066e 0x11e0b582ca801f 0x14106800f1255 0x3740d9890880a3))) (q (q (w 0x91c054406d81a2 0x287c0a088c9128a 0x135c4848483023a 0x282040c0c912b6) (w 0x24ac028883700da 0x8344b08005041a 0x14614b8e00800b 0xd4c1348d8702fd)) (q (w 0x216682890880db 0x293a050c0170469 0x5c5a240b1802e 0x32600b8d408167) (w 0x3baa06ac0170501 0x5c3c240dd802e 0x3a600b8f2281bf 0x25a2077c0171369))))) (q (q (q (q (w 0x5c2e840f3802e 0x39600b80e481f3 0x140a084c017078d 0x5c14c410b802e) (w 0x5e00b824e821f 0x14ba08bc4d107d5 0x24ac22a8191000a 0x6ea08cc83712b6)) (q (w 0x2a44ad411b8656 0x21208fc11909ae 0x20dc08f896319fe 0x36c4ad8247128a) (w 0x49635481b6823f 0xcac09285e71211 0x46408f80ad1192 0x3641144119906e))) (q (q (w 0x258a06cc2a901a6 0xcac08c80450376 0x20dc0428961106e 0xe40408962808b) (w 0x258424884d70232 0x1144958837010a 0xdc136403981b6 0x444245813d099e)) (q (w 0x10dc54988f0806f 0x4f45b680af00f6 0x7bc0c08a53160e 0x11608881970126) (w 0x1440588a8301b9 0x5ac02288d10106 0x25840ef88131706 0x23241a68a4b1d92)))) (q (q (q (w 0x2b401c819712c6 0x116389892b12b6 0x29c6d5817d01a9 0x204c05e829d02b2) (w 0x2a0401b82fb1d92 0x65c1588111068a 0x114352895b0072 0x1c429740379256)) (q (w 0xe400280771706 0x24ac01b800592c2 0x3e0078038806f 0x7c40894037806e) (w 0x18cc5ad8596808b 0x19404b80950162 0x4b46d583cb03e2 0x21ac05040718d52))) (q (q (w 0x73203bc0510162 0x1dc058829d0396 0x2342040c07b00a2 0xf1443340839996) (w 0x23c4245813d0106 0x3b2440980630102 0x1aa405688c9069a 0x20e5c1895b1256)) (q (w 0x204c464834d1d91 0x20a042c16b015a 0x65c389803700e2 0x256c4b180850072) (w 0x204a038c9611256 0x36ac1a68ec900c6 0x21404e81331192 0xe44b18071032e)))))) (q (q (q (q (q (w 0x18e495895b006e 0x2843398165003d 0x29d40e280970162 0x1941e58cd303e6) (w 0x36ac09483cb03e2 0x65c01c4065825a 0x20e1158ed880e3 0xd1476480e91025)) (q (w 0x29d405880a10106 0x24ac01b803903e6 0xdc01c806512b6 0x18e4b0807100c6) (w 0x3e407680750265 0xdc01c8063032e 0x1449540378222 0x16106800f006e))) (q (q (w 0x9fa007c9e70215 0x22a01bc1c10386 0x3a201cc5f90bf6 0x6d41004063965a) (w 0x20643f540659032 0x2bc56584371526 0x5ac040829703da 0x3c40748091033a)) (q (w 0x3f4409811b106e 0x189c38c8ec9128a 0x25844f78963069a 0x147c4ad80051236) (w 0x1f3c2d783d880e3 0xec452581e90eea 0x234095894508e6 0x12a41c583ad0a8e)))) (q (q (q (w 0x9ec03d8445090a 0x144578805f05b6 0x5ac031822d04be 0x30ec40980e9008e) (w 0x16c4f382d50a22 0x40407e80710c6e 0x25844f780f10e32 0x246c08d8837032e)) (q (w 0x11e06d8963000a 0x23c028c0e7019d 0x23441898a1280c7 0x238433c857f0142) (w 0x279c60780ef0192 0x335c4b986c10922 0x64412a40718dfe 0x23bc3d6850f0a16))) (q (q (w 0x246c4648191129e 0x11c038895b000a 0x1448d805b1212 0x1c44b0407592c2) (w 0x11c03a84f312b6 0x1448d805b1212 0x1047194071815a 0xa4c202881311a2)) (q (w 0x23bc16883770f46 0xf4203ac197129e 0x4c0e980990c5e 0xe4468847101be) (w 0x18b436680651b96 0x1d41908b4302f2 0x143c28581970a3e 0x256c78581b113ce))))) (q (q (q (q (w 0x3c402386c11236 0x1c441b800513de 0xd8c6e580f28027 0x1b0407880131502) (w 0x140cb804713de 0x23244b08071106e 0x3c405e80768027 0x65c4f78041007e)) (q (w 0x1c441b896102d6 0x204c002851f008e 0x1ac00980398326 0x3a009c0ad0072) (w 0x17a007c91b0362 0x3c4b0403982d6 0x4c0388837008e 0x16c484400f800a))) (q (q (w 0x3c28b892a8027 0x77451a8944807f 0x16c484803f0e1a 0x3c002891b12b6) (w 0xfe4648963069a 0x246c02d85171211 0x106007892b000a 0xfc020870112c1)) (q (w 0x4ca01fc00f1256 0x18c15f404180d2 0x1374151816b1ac2 0x1c3c4b04047833e) (w 0x4c007892b007e 0x1605680051236 0x1092007c521096d 0x12009c50b0a1e)))) (q (q (q (w 0xb45374005841a 0x2dbc546804d00ba 0x9bc036402d81a6 0xd444a3403f8552) (w 0x20e40178828809b 0x193c05c801880b7 0x1a442a282af003a 0x1e435c853c803b)) (q (w 0x2592031c23b007e 0x196256830f005e 0x54405b84f10e9d 0x2f843b688ed06e2) (w 0xc240f4832302e6 0xd3415a815700c6 0x23ea031c2a91446 0x1a600288fd0066))) (q (q (w 0x1ae4a480ab1225 0x1b645d80ab1199 0x2472011c70b0045 0x24ba038c9650156) (w 0x255a03ac90f0156 0x232a03bc9150156 0xcec3d1407984e6 0x6443d68b8d185e)) (q (w 0x26c203dc32b02c6 0x23b2040c32908ee 0x20ba041ca410566 0x28da042c9470146) (w 0x6ac525408b83ce 0x2ac488408d869a 0x2ac4af408f927a 0x6fc48a40919232))))))) (q (q (q (q (q (q (w 0x20ec05588288127 0x25e008890c812b 0x247204cc5ad0009 0x2d8a04ec2f503d6) (w 0x3846b184d707d6 0x28e00282ad000a 0x5e22f801719f5 0xaea053c09d1231)) (q (w 0x50402880250cb6 0x74c03f84830142 0xb7c0fb84d70d2e 0x422057c6a90a8a) (w 0xbec09940b1834a 0x135c088819f1b26 0x2e60588094816f 0x62039c1d300e5))) (q (q (w 0x20e400581a50f96 0xaa438c8ccd01fa 0x8c03888cb1216 0x1aa400281f7015e) (w 0x18146f1402389ae 0x55c0ef815f0b1e 0x2be1a680811496 0x8c4a58091118e)) (q (w 0x1aa400280ab0a8a 0x1b144b58a408047 0xbe412980a1037a 0x24b416f86910bda) (w 0x1aa40118929117a 0x2b42cc8545014e 0xfac4a340a38146 0x248c489894309ae)))) (q (q (q (w 0x28e00285ad0146 0x2b426b83eb1195 0xec06c8c52817b 0x3261a681570552) (w 0x96c65d832102d9 0x694072876a819f 0x24ec4858839145a 0x2c00c80c9019e)) (q (w 0x3f41d883c50796 0x49405e87190a2a 0x140e786a909ae 0x2f66258ef28017) (w 0x1426b800b00e2 0x32405888348017 0x1404880ad118e 0x212005c0a70016))) (q (q (w 0x1ac05688c10192 0x2e0058085800a 0x17c24d80cb1011 0x55c49284f71706) (w 0x36740fc80670b2a 0x266c034839307ba 0x1454496882b0762 0x1d40e7834d0192)) (q (w 0x248c05688bd0146 0x2c4948921000a 0x75448e400b814e 0x32cc45c405f85ea) (w 0x2dc23a848301a2 0x2b445f86a91912 0x18a058c05f010a 0x28c07180b78076))))) (q (q (q (q (w 0x472058c00b0162 0x32e26b84830282 0x243405ccd050171 0x2b403680710196) (w 0x14055863700d6 0x17e02f800b0162 0xec05680631179 0x17c03a89250016)) (q (w 0x8a005c0a3000a 0x29c04282af015a 0x245405b40238016 0x8c05688bb0146) (w 0x13743c0891c80bf 0x1402f891f0022 0x3afc543879080bf 0x74126882112ee))) (q (q (w 0x135c45c88cb0d22 0x151405686a9055e 0x2ac07180af00e6 0x151435482af000a) (w 0x2c011863700be 0x2e4036401d810a 0x1cc4868005015a 0x17c055801d00d6)) (q (w 0x2c00280230c6e 0x24a428d809e803b 0x18c41581df0d22 0xec0648a4b125a) (w 0x1d42a282af124a 0x1aa405688bd0146 0x7400582f51246 0x13744ff400b800a)))) (q (q (q (w 0x2c017875a803b 0x2c25680c3000a 0x5f40204023800a 0x227452980f102ea) (w 0x97c10d80fd0642 0x6fc090819f0e32 0x1b7401d834d1276 0x1374002802f05aa)) (q (w 0x106011800b0246 0x12b402fc1dd0289 0x10602086dd0016 0x48c02080c700c9) (w 0xbc4ae80050016 0x48c0a58041012e 0x1e2031c0050016 0x532039c005095a))) (q (q (w 0x121c2528671040e 0x1be17d806f01ce 0x344078889d11d9 0x19c434184a6810b) (w 0xc240a680530096 0x29bc1a3834b03be 0x4cc07e810d130e 0x11243d1406f80de)) (q (w 0x12c6a783df08fa 0xc243e18e9500a6 0xd1c1a58e7f01f6 0x41c4c38a6f004e) (w 0x1bc109813301fa 0x67c4b2893b1c32 0x254c15484ad0076 0x2b40398099010a)))))) (q (q (q (q (q (w 0x25c01784dd00c6 0x2c091814b0082 0x3c43674027800a 0x2e1c753889d0d66) (w 0x67c083804702ae 0x2b403982a9069a 0x48c01d86af00fe 0x74c005802f0a8e)) (q (w 0x2c92020c005004e 0x28fc03388150716 0x41c32d8133057e 0x11e0ff8085033e) (w 0x104056807312ba 0xbc2a282af0d5e 0x9c0e98697000a 0x106005812309ba))) (q (q (w 0x19438280170091 0x1200bc005055e 0x12625680ad00f2 0x5c002802f12b9) (w 0x5c0568023008e 0xbc2a282af0d5e 0x9c0e98697000a 0x104005812309ba)) (q (w 0x5c008805e802f 0x13400584ad000a 0x5e00584ad000a 0x8e3ff819d057d) (w 0x9e35484d501ed 0x96405040418342 0x121c09e81ed0286 0x74c34b8025029a)))) (q (q (q (w 0x102012c2af0a8a 0x2b403c40418092 0x16475d8330808f 0xec0ff895d08aa) (w 0xaa416382c512a6 0x2a040664049800a 0x62025c6a300fe 0x153c0b58025008a)) (q (w 0x227440a8757188a 0x29404280590642 0x12c0ff895d0092 0x15144b286a3020e) (w 0x147c01d854703a6 0x254c02084ad0922 0x14017856b002e 0x6443d687a6808b))) (q (q (w 0xd1c03e8499006e 0x48400382dd1cfe 0x86c16282c709a6 0x5c1548e190076) (w 0x6404380b2806f 0x20540b58015188a 0x1abc38a895d0036 0x142b580170a3e)) (q (w 0x65c02080850d46 0x14fc1cb40158a9e 0xfc40628e510e52 0x36e40c989551876) (w 0x540e78039102a 0xc84195889d0a9e 0x24ec3518e19006e 0x254c022896516c6))))) (q (q (q (q (w 0x15ac00b803b005e 0x10415480050922 0x3aec0168088802b 0xe2c04885ad08aa) (w 0x6f4018856504a6 0x1dc15482c5058e 0x1514002856b002e 0xf246b34019855e)) (q (w 0x1b342c481f1003e 0x65c48f802501be 0xcac04a899b01e2 0x124408380190642) (w 0xbe40e986970082 0xabc002801500e2 0x13b45c940198a8a 0xaa4515802d0136))) (q (q (w 0xc400285ab002e 0x1ea4013891e8037 0xd1c110801b0122 0x23d46648263068a) (w 0xb1c003807d0322 0xaa470c8071058a 0x12440208077002e 0x15ca003c0050ad6)) (q (w 0x65c48f8c0f001a 0xcac04a899b01e2 0x1c434980070642 0x1abc00a8019011e) (w 0x142b580170a3e 0xb140ad82c6800f 0x201c07880e8801b 0x218200ac00500b6)))) (q (q (q (w 0x247200cc4d50906 0xdd40c98019002a 0xc8c046825f04c2 0x288c0ab80e3001a) (w 0x261c07e811b0102 0xaa4248856b002e 0x560038041069a 0x16640e7805d12b9)) (q (w 0x2a2407f81011c22 0x5401787190a22 0x15ac00b8007069a 0xe2003c041000a) (w 0x1ac448840158a9e 0x6f4046825300aa 0x1a43af84fb04ce 0xd340408a8902ae))) (q (q (w 0x73c0a280930292 0x15ac00b851f0022 0x22a00cc005000e 0x2e1c2d6802b017e) (w 0x5c01d82710a22 0x27aa00dc34d000a 0x157402784ff007e 0x246401085ad08aa)) (q (w 0x55c508801b00d2 0xd3404087191446 0x640a280930292 0x147c15480110076) (w 0x14003856b002e 0x1c2b580170066 0xcc0028047000a 0x142b58017000e)))))))) (q (q (q (q (q (w 0xddc11c8082800f 0xfbc3b28e2b1482 0x149422780131bca 0xaa4630803b08aa) (w 0x572008c50b0a1e 0x2554206800f0a82 0x143c008835507b2 0xaa463087af0076)) (q (w 0x113c517400f8772 0x11f41aa829b08aa 0x3c4b38e3d1876 0x254c521804d18c2) (w 0xaa424880070076 0x1faa007c005005e 0x1e4c01e82fb13e6 0x22740bc80eb0946))) (q (q (w 0x460cf84dd0642 0x56c0c682bf1029 0x1abc170837101fa 0x290415482c705aa) (w 0xd451e4013800a 0x3aec222801c8033 0x4c0b78d510032 0x441638a410062)) (q (w 0x2143d783b9033e 0xec4a98a4312ca 0xbc1548491000e 0xbd426e8017000a) (w 0x54048400f801e 0x28ac619852e8023 0x177422a81471dfa 0x303c36c87c30122)))) (q (q (q (w 0x318448a83211d56 0x1a4c00285a50552 0x201a00bc91f0d82 0x76461d8a5f0022) (w 0x150433587b10136 0xd1c38880bb0866 0x124402d823f00fa 0xc46308915123e)) (q (w 0x5c15482c71482 0x14003806b123a 0x34c0bd4011801e 0x290401880111992) (w 0xaa401d8017058e 0x14003806b122a 0x242008c00f123a 0x16c4038015194e))) (q (q (w 0x8e41bb81910326 0x247c00883291482 0x1c007806b0b4a 0x6a44034011800a) (w 0x2e242ee81850a6e 0x27448e80910e02 0x243c26e891f000a 0x3c03585a50022)) (q (w 0x140238005000e 0x227407582fa801f 0x67c00981330642 0x79407e82f509ba) (w 0x38b451b83d50a22 0x1e4042834d0772 0x3c2488007009a 0x272a008c005005e))))) (q (q (q (w 0x2b400840138a22 0x43c32582148023 0x1adc31686d51a1e 0x151c2a081bd0cd6) (w 0xbec08a89db027e 0xc05a80c102ea 0xec082819701d6 0xaa434980071226)) (q (w 0x77c1a681570e32 0x2474078800f1496 0x1dec39287650022 0x3419083231d56) (w 0x20438c815700b6 0x2454248834d0192 0x244c00782a903c6 0x11c00280070022))) (w 0xf800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,52),(2,983093),(3,1892405),(4,140203169316985),(5,56081536172085),(6,25389656059914327735590918),(7,14363041845),(9,4685941425714831745079),(16,3394588265863916740661),(17,614083548195098270467266879504),(20,8486475169636157751446),(25,968390476238168117),(29,67),(33,549493036313665555),(35,14362288182),(38,126458199482470),(40,14295408774),(43,626473225712081155448010891317),(48,1035941177349095584),(54,819724409534857270),(56,138546921807958),(58,1008875593884500054),(60,117659958976566),(61,38387305919393554017648669),(64,69822679785517),(66,1135024214085394485),(72,1080933187922559062),(74,702630819223224348),(78,132505513230422),(84,534855081420070523736198406197),(85,17114521721),(86,183),(94,9335137992516784078944),(100,572004435367469085),(107,8265109736046195089461),(113,1040491),(129,968371786956832915),(138,8052839599858236519689328462446596),(139,1139543211977138389),(141,572010482681421853),(162,16913187028),(171,34088551882759),(184,4685941425712012869679),(202,1139477232621379639),(228,14647097636781151133702),(241,572013781216280623),(261,1144040757646008425),(268,9372063008604333727829),(307,3959857172),(315,17614360195764928077464281604348329988),(335,2150190463861488566461502144815150),(338,144297005627724252969659032919832495554566),(352,534855082268683806469490794558),(364,1139543211977146528),(373,76472528043445121845854343),(381,1196169),(411,15101255878),(412,508962288934977606),(446,15053115172981817532478),(470,125358017388676),(474,454910295165779973),(635,3173222820734921252885),(723,1567305453124837404),(769,5010290027186555892559742743249000),(886,38387453524891684802445374),(904,32040223852359431087235076),(908,69822679785494),(913,1823994134176776196),(914,3318039),(946,3252517),(957,1783483730447679532),(959,1819512527466643500),(966,29140078297108),(989,3318109),(1019,65289853518024662282641556),(1054,76774759498350972927189045),(1142,32989040254996),(1148,2150173129678587115110931150110740),(1211,819740898182479925),(1213,572024230469492798),(1229,139102651064477),(1274,572019281996005438),(1288,69825498669118),(1312,32989040255012),(1356,1035927977974374454),(1363,1000287592003346619396503273478),(1382,1013428677307326624),(1399,10256777048639016419346),(1407,314470321470415540720478142508),(1512,468430992672809039),(1522,468430992873545735),(1559,122408425186410819356295234),(1584,56628540227631),(1604,135255031472338),(1636,53330475188253),(1666,46732935602205),(1687,118761685901447),(1733,138003206561942),(1734,1139534415213011140),(1813,1842030525804879918),(1821,114912320618564),(1828,1013428127954239648),(1834,8523726907),(1843,9482765964655509372982),(1877,1819512527668027438),(1913,17181712600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2506472 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4a008c2191219 0x13403c81950b4a 0x1abc0088005028a 0x14003800f0012) (w 0xdf43764011815a 0x13fc7158aff185e 0x844768267154e 0xec50884f7053e)) (q (w 0x78c040891511f6 0xd340ab89130552 0x3c0048011123e 0x23e2009c005000e) (w 0x1ae45e8877b0392 0x27d472a865f0cc2 0x27448c860712f6 0x20448a803b0026))) (q (q (w 0x55c48982a903c6 0x1c004891f069a 0x4447d80051a0a 0x167414f4013801e) (w 0x245447d81e30026 0x247c1a682a91226 0x1c00780090022 0x260028047000a)) (q (w 0x9dc3888be50e45 0xddc1a382390efe 0x2540c88cc901a6 0x255c01d80711336) (w 0xc44a482a918c2 0x135441e8a4111da 0x1b400380ab0906 0x3e0028009095a)))) (q (q (q (w 0x4440cf86031911 0x3440078075066e 0x120c26a883d11da 0x2405584ad00da) (w 0x19ec081400f800a 0x65c09984c905f6 0x120c26a80851072 0x1c6407e84ad0192)) (q (w 0xbaa008c00f0012 0x3d402883ad1a5e 0x1a4c24184d5094a 0x2bbc00181150a8e) (w 0x3aac3bd87250eca 0x266c02b882f03c6 0x346c583230022 0x20438c815701fa))) (q (q (w 0x1244154834d0192 0x38c01d848309aa 0x24256800f000e 0xa3c06880228007) (w 0x1ec00286af0f1a 0x20844bb819106ee 0xc465899b0222 0x2426a803b01c6)) (q (w 0x38ec7244003801e 0x36341c58337033e 0x266c08b88348023 0x20e40d287f68027) (w 0xc8406b8013010a 0x1c640548157001a 0x1244154834d0192 0x12b4005848309aa))))) (q (q (q (q (w 0x4445e400d8012 0x24001800d1196 0xcc0044003801e 0x241a006c003000a) (w 0x135c0d280a905b2 0xa92007c82711fa 0x55c256890b09ee 0x169c47c40118012)) (q (w 0x11ec02186b90042 0xed455387230f76 0x3c27b829f0a82 0x3240b881570022) (w 0xc01d82a9069a 0x12b4071800d0016 0x399c779400f8012 0x67c01483450582))) (q (q (w 0x232c45e84d70222 0x340058007001e 0xa7a007c009095a 0x111403083450672) (w 0xcdc1d88acd0a6a 0x31840d280bd0122 0x341415484d7012a 0x255c036807100ea)) (q (w 0x1c055800f121a 0x340058003000a 0x12001c009095a 0x266c019400d8b4a) (w 0x46c0068947105e 0xc0028009000e 0x342d2800a801b 0xc00484ad000a)))) (q (w 0xc00380051532 0x2ac00380030416 0x405680050012 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  intro h12 h20 h28 h32 h36 h44 h58 h59 h62 h64 h76 h79 h92 h100 h110 h111 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3904,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1016,(R u101 Z1901 101),Z2802⟩,⟨⟨Z287,(R Z4021 u20 20),Z287,Z287⟩,(R u85 Z1169 85),Z2086,(R u121 Z2941 121)⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,Z1447,Z2342,Z3293⟩,⟨(R (R u79 Z772 79) u111 111),(R u37 (R u1 Z1678 1) 37),Z2625,Z3525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1957 u110 110),Z2839⟩,⟨⟨Z386,Z4040,Z386,Z386⟩,Z1224,(R Z2164 u110 110),(R u121 Z3028 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4133,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1500,Z2437,Z3323⟩,⟨(R u79 Z812 79),Z1755,Z2652,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1296,Z2204,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z648 79),Z4149,(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1547 u96 96),(R u57 Z2490 57),Z3420⟩,⟨Z901,Z1785,(R Z2694 u100 100),Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2046,(R u57 Z2924 57)⟩,⟨⟨(R Z480 u12 12),Z4090,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u76 Z2268 76),Z3227⟩,⟨⟨(R Z693 u142 142),(R Z4165 u62 62),(R Z693 u142 142),(R Z693 u142 142)⟩,(R u79 Z1598 79),Z2589,Z3488⟩,⟨Z953,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2766,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3909,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u92 Z1024 92),(R u37 Z1907 37),Z2812⟩,⟨⟨Z293,(R Z4026 u20 20),Z293,Z293⟩,Z1182,(R u121 Z2102 121),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z541 76),Z4121,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1461 21),(R Z2354 u62 62),Z3302⟩,⟨(R (R u79 Z776 79) u111 111),(R u101 (R u65 Z1704 65) 101),Z2636,Z3551⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3951,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1064 85),(R u37 Z1961 37),Z2849⟩,⟨⟨Z401,Z4044,Z401,Z401⟩,(R u57 Z1239 57),(R Z2168 u110 110),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z604 76),Z4137,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u32 Z1511 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3328⟩,⟨(R u76 Z821 76),(R Z1759 u100 100),(R u36 Z2659 36),Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3989,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1103 85),(R u36 Z2017 36),Z2893⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2219 u111 111),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z657 79),Z4153,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u32 Z1557 32),Z2548,Z3427⟩,⟨Z920,Z1810,(R Z2699 u100 100),Z3769⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4008,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u21 Z1141 21),Z2053,(R u57 Z2928 57)⟩,⟨⟨Z491,Z4094,Z491,Z491⟩,(R u92 Z1372 92),(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z703,(R u32 Z1609 32),Z2593,Z3496⟩,⟨(R Z959 u20 20),(R u37 Z1878 37),(R Z2777 u62 62),Z3865⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1033 92),(R u37 Z1913 37),Z2823⟩,⟨⟨(R u79 Z334 79),(R Z4030 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1197 32),Z2117,(R u121 Z2977 121)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4125,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u85 Z1478 85),Z2388,(R Z3314 u96 96)⟩,⟨(R u32 Z793 32),(R u36 Z1725 36),Z2643,Z3612⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u37 Z1972 37),Z2855⟩,⟨⟨Z405,(R Z4048 u62 62),Z405,Z405⟩,(R u57 Z1251 57),Z2183,(R u92 Z3088 92)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4141,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R Z1525 u62 62),Z2478,Z3355⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2674,Z3706⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u36 Z2023 36),Z2903⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1331,Z2250,(R Z3205 u110 110)⟩,⟨⟨Z672,Z4157,Z672,Z672⟩,Z1566,(R (R Z2562 u58 58) u178 178),Z3445⟩,⟨Z924,(R Z1815 u100 100),(R u37 (R u21 Z2719 21) 37),Z3810⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4012,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1154 u151 151),(R Z2062 u100 100),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z498 76),Z4098,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 Z1422 92),(R u37 Z2291 37),(R Z3258 u111 111)⟩,⟨Z718,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2607,Z3503⟩,⟨Z972,(R u101 Z1889 101),Z2792,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u101 Z1935 101),Z2830⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1215,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨⟨(R u79 Z551 79),Z4129,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1488 85),(R Z2404 u15 15),Z3318⟩,⟨(R u79 Z805 79),Z1729,Z2647,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3959 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u101 Z1987 101),Z2869⟩,⟨⟨(R u1 Z414 1),Z4054,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1274 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4145,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1543,(R (R Z2485 u110 110) u111 111),Z3412⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1773 36),Z2680,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4000,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u36 Z2030 36),Z2909⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,Z1353,(R u76 Z2259 76),(R Z3209 u110 110)⟩,⟨⟨Z684,Z4161,Z684,Z684⟩,Z1592,Z2579,Z3470⟩,⟨Z929,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z3817⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4016,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,(R u92 (R u76 Z1434 76) 92),Z2330,(R Z3262 u111 111)⟩,⟨(R Z723 u110 110),Z1659,(R (R Z2616 u59 59) u179 179),Z3519⟩,⟨Z982,(R u101 Z1894 101),Z2796,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3905,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1017 92),(R u101 (R Z1904 u69 69) 101),Z2803⟩,⟨⟨Z288,(R Z4023 u20 20),Z288,Z288⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4118,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R u21 Z1449 21),Z2344,Z3296⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 (R u65 Z1692 65) 101),Z2626,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z1958,Z2840⟩,⟨⟨Z392,Z4041,Z392,Z392⟩,Z1227,(R Z2165 u110 110),(R u121 Z3036 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4134,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u32 Z1501 32),Z2439,Z3325⟩,⟨(R u76 Z814 76),Z1756,(R u36 Z2653 36),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),(R Z2009 u111 111),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z429 u137 137),Z4059,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1305,Z2211,(R u121 Z3137 121)⟩,⟨⟨Z650,Z4150,Z650,Z650⟩,(R Z1548 u96 96),Z2511,Z3422⟩,⟨Z903,Z1791,(R Z2696 u100 100),Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z2047,(R u57 Z2925 57)⟩,⟨⟨(R Z481 u12 12),Z4091,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2270 u100 100),Z3231⟩,⟨⟨(R Z695 u142 142),Z4166,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u79 Z1599 79),Z2590,Z3489⟩,⟨Z954,(R u37 Z1873 37),Z2769,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3910,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u92 Z1026 92),(R u37 Z1908 37),Z2813⟩,⟨⟨(R Z296 u69 69),(R Z4027 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1190 32),(R u121 Z2106 121),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z542 76),(R Z4122 u62 62),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1462 21),Z2383,Z3304⟩,⟨Z777,Z1712,Z2639,Z3602⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u37 Z1969 37),Z2850⟩,⟨⟨Z402,Z4045,Z402,Z402⟩,(R u57 Z1242 57),(R Z2169 u110 110),(R u121 Z3040 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4138,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u32 Z1512 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3351⟩,⟨Z830,(R Z1760 u100 100),(R u36 Z2661 36),Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1104 85),(R u36 Z2018 36),Z2896⟩,⟨⟨(R u65 Z449 65),(R Z4063 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2220,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z660 79),Z4154,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u32 Z1558 32),Z2551,Z3428⟩,⟨Z921,Z1811,Z2700,Z3773⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4009,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1142 21),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z492,Z4095,Z492,Z492⟩,(R u92 Z1375 92),(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z705,(R u32 Z1614 32),Z2594,Z3498⟩,⟨Z968,(R u37 Z1879 37),(R Z2778 u62 62),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1035 92),(R Z1931 u166 166),Z2824⟩,⟨⟨(R u79 Z335 79),(R Z4031 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1202 32),Z2122,(R u121 Z2978 121)⟩,⟨⟨(R u76 Z546 76),Z4126,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1481 85),Z2390,(R Z3315 u96 96)⟩,⟨(R u32 Z797 32),(R u36 Z1726 36),Z2644,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u37 Z1974 37),Z2856⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,(R u121 Z1265 121),Z2188,(R u92 Z3096 92)⟩,⟨⟨(R u76 Z613 76),Z4142,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1532,(R (R Z2482 u110 110) u111 111),Z3357⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),Z2675,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),Z2025,Z2906⟩,⟨⟨Z465,Z4083,Z465,Z465⟩,Z1339,Z2252,Z3206⟩,⟨⟨Z681,(R Z4158 u62 62),Z681,Z681⟩,Z1571,(R (R Z2563 u58 58) u178 178),Z3446⟩,⟨Z925,(R u36 Z1819 36),(R u37 (R u21 Z2720 21) 37),Z3813⟩⟩,⟨⟨⟨Z179,(R Z4013 u62 62),Z179,Z179⟩,(R u85 Z1156 85),(R Z2063 u100 100),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z499 76),(R Z4099 u62 62),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 (R u76 Z1423 76) 92),(R u101 Z2320 101),Z3259⟩,⟨(R Z719 u110 110),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2610,Z3505⟩,⟨Z979,(R u101 Z1890 101),Z2793,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1048 21),(R u101 Z1937 101),Z2832⟩,⟨⟨(R Z349 u69 69),Z4036,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨Z554,Z4130,Z554,Z554⟩,(R u85 Z1490 85),(R Z2406 u15 15),Z3319⟩,⟨(R u79 Z807 79),Z1730,Z2648,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3960,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1078 21),(R u101 Z1988 101),Z2875⟩,⟨⟨(R u1 Z415 1),Z4055,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4146 u62 62),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1544,(R Z2486 u111 111),Z3413⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1774 36),Z2684,Z3747⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1112 85),Z2031,Z2910⟩,⟨⟨Z477,Z4087,Z477,Z477⟩,Z1355,Z2261,(R Z3210 u110 110)⟩,⟨⟨Z687,Z4162,Z687,Z687⟩,(R u79 Z1595 79),Z2580,Z3471⟩,⟨Z930,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨Z284,(R Z4017 u20 20),Z284,Z284⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,(R u92 (R u76 Z1436 76) 92),Z2333,(R Z3263 u111 111)⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u59 59) u179 179),Z3521⟩,⟨Z983,(R u101 Z1895 101),Z2797,(R Z3900 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3907,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1020 92),Z1905,Z2806⟩,⟨⟨Z290,(R Z4024 u20 20),Z290,Z290⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4119,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u21 Z1452 21),Z2347,Z3298⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 (R u65 Z1698 65) 101),Z2627,Z3546⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3948,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u37 Z1959 37),Z2841⟩,⟨⟨Z395,Z4042,Z395,Z395⟩,(R Z1230 u96 96),(R Z2166 u110 110),(R u121 Z3037 121)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4135,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u32 Z1503 32),Z2444,Z3326⟩,⟨(R u76 Z816 76),Z1757,(R u36 Z2655 36),Z3665⟩⟩,⟨⟨⟨Z87,Z3985,Z87,Z87⟩,(R u21 Z1083 21),Z2011,Z2887⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2217 u111 111),(R u121 Z3138 121)⟩,⟨⟨Z651,Z4151,Z651,Z651⟩,Z1553,(R u121 Z2516 121),Z3424⟩,⟨(R Z904 u20 20),Z1808,(R Z2697 u100 100),Z3756⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,(R u21 Z1133 21),Z2051,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z486 76),Z4092,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z700,(R Z4167 u62 62),Z700,Z700⟩,(R Z1601 u96 96),Z2591,Z3491⟩,⟨Z956,(R u37 Z1874 37),(R Z2774 u62 62),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3911,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1028,(R u37 Z1910 37),Z2814⟩,⟨⟨(R Z298 u69 69),(R Z4028 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1191 32),(R u121 Z2109 121),(R u121 Z2974 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4123,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R Z1470 u157 157),Z2385,(R Z3312 u96 96)⟩,⟨(R u32 Z791 32),(R u36 Z1723 36),Z2641,Z3604⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2851⟩,⟨⟨Z403,Z4046,Z403,Z403⟩,(R u57 Z1245 57),Z2170,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z606 76),(R Z4139 u62 62),(R u76 Z606 76),(R u76 Z606 76)⟩,(R u32 Z1514 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3352⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1761 u100 100),(R u36 Z2664 36),Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1105 85),Z2019,Z2901⟩,⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1319,(R Z2221 u111 111),Z3197⟩,⟨⟨(R Z669 u69 69),Z4155,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 Z1560 32),Z2557,Z3430⟩,⟨Z922,(R Z1813 u100 100),(R u37 (R u21 Z2710 21) 37),Z3774⟩⟩,⟨⟨⟨Z173,Z4010,Z173,Z173⟩,(R u21 Z1143 21),(R Z2058 u100 100),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z496 76),Z4096,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1376 92),(R u37 Z2287 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z709,(R u32 Z1620 32),Z2601,Z3500⟩,⟨Z969,(R u37 Z1882 37),Z2790,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3916 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u101 Z1932 101),Z2826⟩,⟨⟨(R u79 Z343 79),(R (R Z4032 u20 20) u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1205 u20 20),Z2135,(R u121 Z2979 121)⟩,⟨⟨(R u76 Z547 76),Z4127,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1482 85),Z2394,(R Z3316 u96 96)⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1727 36),Z2645,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3957,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1983 u167 167),Z2858⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3099⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,Z1533,(R (R Z2483 u110 110) u111 111),Z3359⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1771 36),Z2677,Z3743⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u36 Z2028 36),Z2907⟩,⟨⟨Z466,Z4084,Z466,Z466⟩,Z1341,(R u76 Z2253 76),(R Z3207 u110 110)⟩,⟨⟨Z682,(R Z4159 u62 62),Z682,Z682⟩,(R Z1579 u15 15),(R (R Z2565 u58 58) u178 178),Z3449⟩,⟨Z927,(R u36 Z1821 36),(R u101 (R u85 Z2736 85) 101),Z3814⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4014 u62 62),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1157 85),Z2064,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z500 76),(R Z4100 u62 62),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1428 76) 92),(R u101 Z2322 101),(R Z3260 u111 111)⟩,⟨(R Z720 u110 110),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2613,Z3506⟩,⟨Z980,(R u101 Z1891 101),Z2794,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3943 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1052 21),(R u101 Z1938 101),Z2837⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,Z1220,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨(R u79 Z556 79),(R Z4131 u62 62),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1493 85),(R Z2408 u15 15),Z3321⟩,⟨(R u79 (R u76 Z808 76) 79),Z1732,Z2649,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3981 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),(R u101 Z1996 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,Z2198,(R u57 Z3124 57)⟩,⟨⟨(R u79 Z645 79),Z4147,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1545,(R Z2487 u110 110),Z3415⟩,⟨Z883,(R u36 Z1775 36),Z2686,Z3749⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1128,Z2035,Z2911⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,Z1358,(R u76 Z2262 76),Z3211⟩,⟨⟨Z690,(R Z4163 u62 62),Z690,Z690⟩,(R u79 Z1596 79),Z2586,Z3473⟩,⟨Z934,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2753,Z3821⟩⟩,⟨⟨⟨Z285,(R Z4018 u20 20),Z285,Z285⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,(R u92 (R u76 Z1440 76) 92),Z2336,Z3291⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u59 59) u179 179),Z3522⟩,⟨Z985,(R u101 Z1896 101),Z2798,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1023 92),(R u37 Z1906 37),Z2811⟩,⟨⟨Z291,(R Z4025 u20 20),Z291,Z291⟩,Z1180,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4120,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u21 Z1456 21),(R Z2353 u62 62),Z3301⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 (R u65 Z1703 65) 101),Z2630,Z3547⟩⟩,⟨⟨⟨Z35,Z3950,Z35,Z35⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z2842⟩,⟨⟨Z400,Z4043,Z400,Z400⟩,Z1235,Z2167,(R u121 Z3038 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4136,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1506,Z2450,Z3327⟩,⟨Z818,Z1758,Z2658,Z3666⟩⟩,⟨⟨⟨Z88,Z3986,Z88,Z88⟩,(R u21 Z1085 21),(R u36 Z2016 36),Z2888⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2218 u111 111),(R u121 Z3143 121)⟩,⟨⟨Z654,(R Z4152 u62 62),Z654,Z654⟩,(R u32 Z1554 32),Z2541,Z3425⟩,⟨(R Z906 u20 20),Z1809,(R Z2698 u100 100),Z3757⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,(R u21 Z1140 21),Z2052,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z489 76),Z4093,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1369 92),(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z702,(R u32 Z1608 32),Z2592,Z3495⟩,⟨(R Z957 u20 20),(R u37 Z1875 37),(R Z2775 u62 62),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3913,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u92 Z1030 92),(R u37 Z1911 37),Z2815⟩,⟨⟨(R u79 Z331 79),(R Z4029 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1196 32),Z2112,(R u121 Z2975 121)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4124,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u85 Z1475 85),Z2387,(R Z3313 u96 96)⟩,⟨Z792,(R u36 Z1724 36),Z2642,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u37 Z1971 37),Z2852⟩,⟨⟨Z404,Z4047,Z404,Z404⟩,(R u57 Z1248 57),Z2181,Z3052⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4140,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,Z1517,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3353⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1762 u100 100),(R Z2669 u20 20),Z3703⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u36 Z2022 36),Z2902⟩,⟨⟨Z455,Z4081,Z455,Z455⟩,(R u92 Z1325 92),(R Z2222 u111 111),Z3199⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,(R u32 Z1562 32),Z2560,Z3443⟩,⟨Z923,(R Z1814 u100 100),(R u37 (R u21 Z2716 21) 37),Z3800⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4011,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1144 21),(R Z2060 u100 100),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z497 76),Z4097,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1393,(R u37 Z2290 37),Z3246⟩,⟨Z714,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2604,Z3501⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),Z2791,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),(R u101 Z1934 101),Z2829⟩,⟨⟨(R u79 Z344 79),(R Z4033 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z548 76),Z4128,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1487 85),Z2399,Z3317⟩,⟨(R u79 (R u76 Z804 76) 79),(R u36 Z1728 36),Z2646,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3958,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u101 Z1985 101),Z2859⟩,⟨⟨(R u1 Z411 1),Z4052,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4144,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1536,(R (R Z2484 u110 110) u111 111),Z3372⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1772 36),Z2678,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3999,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1110 85),(R u36 Z2029 36),Z2908⟩,⟨⟨Z469,Z4085,Z469,Z469⟩,Z1352,(R u76 Z2256 76),(R Z3208 u110 110)⟩,⟨⟨Z683,Z4160,Z683,Z683⟩,(R u79 Z1591 79),(R (R Z2567 u58 58) u178 178),Z3469⟩,⟨Z928,(R u36 Z1824 36),(R u101 (R u85 Z2742 85) 101),Z3816⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4015,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z501 76),Z4101,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 (R u76 Z1430 76) 92),(R (R Z2325 u110 110) u111 111),(R Z3261 u111 111)⟩,⟨(R Z721 u110 110),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3517⟩,⟨Z981,(R u101 Z1892 101),Z2795,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1053 21),(R u101 Z1941 101),Z2838⟩,⟨⟨Z370,Z4039,Z370,Z370⟩,Z1221,Z2158,(R u121 Z3027 121)⟩,⟨⟨(R u79 Z557 79),Z4132,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1496,Z2435,Z3322⟩,⟨(R u79 (R u76 Z810 76) 79),Z1737,(R u36 Z2650 36),Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1288,Z2200,(R Z3129 u62 62)⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1546,Z2488,Z3418⟩,⟨Z900,Z1782,Z2691,Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,Z2045,(R u57 Z2923 57)⟩,⟨⟨Z479,Z4089,Z479,Z479⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u76 Z2265 76),Z3225⟩,⟨⟨(R Z692 u142 142),Z4164,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1597,Z2588,Z3475⟩,⟨Z936,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2765,Z3822⟩⟩,⟨⟨⟨Z286,(R Z4020 u20 20),Z286,Z286⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨Z528,Z4116,Z528,Z528⟩,(R (R u92 Z1442 92) u96 96),Z2340,Z3292⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2620 u59 59) u179 179),Z3524⟩,⟨Z988,(R u101 Z1898 101),Z2799,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
