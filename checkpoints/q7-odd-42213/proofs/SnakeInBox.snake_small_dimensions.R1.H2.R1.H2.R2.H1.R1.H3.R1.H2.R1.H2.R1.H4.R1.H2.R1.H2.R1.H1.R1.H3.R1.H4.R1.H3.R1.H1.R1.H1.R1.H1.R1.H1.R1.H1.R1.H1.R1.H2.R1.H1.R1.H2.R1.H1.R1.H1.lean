import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2753252 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1450033) (lf 123709622493385) (lf 3441021)) (node (lf 1543675923) (lf 12416524441) (lf 1612349146651181094) (lf 1543675923)) (node (lf 819738705199775878) (lf 56630687899719) (lf 208915397443644) (lf 819738705199775878)) (node (lf 10847144912193109417990) (lf 53331750412361) (lf 3408193) (lf 10847144912193109417990))) (node (node (lf 13221601413) (lf 3691405331) (lf 14967070875) (lf 1277980)) (node (lf 15944596496389) (lf 499765) (lf 15906676941) (lf 15944596496389)) (node (lf 7969822190145161560200) (lf 1035945575865442438) (lf 3547567) (lf 7969822190145161560200)) (node (lf 10920688686960707141640) (lf 6107619411) (lf 3195211) (lf 10920688686960707141640))) (node (node (lf 13745036271623) (lf 101716973625493) (lf 123160269373646) (lf 117661166649416)) (node (lf 117108525703317) (lf 516151) (lf 130857723101360) (lf 117108525703317)) (node (lf 88521223381137) (lf 972888033719779464) (lf 3490079) (lf 88521223381137)) (node (lf 1433773) (lf 119311307530437) (lf 3539287) (lf 1433773))) (node (node (lf 110512261111943) (lf 105015777091735) (lf 15504023779) (lf 110512261111943)) (node (lf 5838675991) (lf 11953940561512800755716) (lf 137454121795762) (lf 5838675991)) (node (lf 125906229469349) (lf 15906513101) (lf 3178801) (lf 125906229469349)) (node (lf 15906218149) (lf 1540282755446358038) (lf 3539303) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 3288702993) (lf 14564368537) (lf 92368640737296)) (node (lf 14161191059) (lf 12819341499) (lf 131407143526599) (lf 14161191059)) (node (lf 963870385950048390) (lf 56630687883271) (lf 3187075) (lf 963870385950048390)) (node (lf 100616656707719) (lf 53331750363153) (lf 3522881) (lf 100616656707719))) (node (node (lf 2617319431) (lf 12550856883) (lf 123709890863261) (lf 1376296)) (node (lf 46730922074117) (lf 4094074925) (lf 16040911055) (lf 46730922074117)) (node (lf 1286173) (lf 1477224663142154308) (lf 3178765) (lf 1286173)) (node (lf 1333091880732491784) (lf 14698586323) (lf 3178833) (lf 1333091880732491784))) (node (node (lf 22541666164741) (lf 828761849185206420) (lf 193520556818512) (lf 125358553464916)) (node (lf 99516339626117) (lf 12819284142) (lf 1007699) (lf 99516339626117)) (node (lf 29140078370853) (lf 1695949) (lf 3211559) (lf 29140078370853)) (node (lf 1417261) (lf 121510599237829) (lf 3440993) (lf 1417261))) (node (node (lf 110511187370117) (lf 855785096552530070) (lf 1603340847750594628) (lf 110511187370117)) (node (lf 5838659603) (lf 117111478853765) (lf 17181638840) (lf 5838659603)) (node (lf 810742502202318980) (lf 1695823) (lf 3391797) (lf 810742502202318980)) (node (lf 4228259887) (lf 119311441649815) (lf 3285391) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 11879702697) (lf 8265118743802991411352) (lf 100065759117336)) (node (lf 14161240211) (lf 12550824091) (lf 130857387704486) (lf 14161240211)) (node (lf 153933305790484) (lf 113812943986823) (lf 3260675) (lf 153933305790484)) (node (lf 127005875298439) (lf 15101206733) (lf 3293509) (lf 127005875298439))) (node (node (lf 4764917767) (lf 1387141674136125460) (lf 1826911) (lf 125356405981236)) (node (lf 46732801122309) (lf 103916332548268) (lf 16040960209) (lf 46732801122309)) (node (lf 121508719730829) (lf 1477224663142137864) (lf 3408153) (lf 121508719730829)) (node (lf 6789194545579406164104) (lf 14698569875) (lf 3424597) (lf 6789194545579406164104))) (node (node (lf 40134926016521) (lf 34638307581975) (lf 123709890961569) (lf 1753174)) (node (lf 6641530511650192507012) (lf 1613893) (lf 679987) (lf 6641530511650192507012)) (node (lf 55528088969221) (lf 1679437) (lf 3424553) (lf 55528088969221)) (node (lf 7315234853) (lf 990910679573217476) (lf 3391845) (lf 7315234853))) (node (node (lf 6198790635083801870468) (lf 101717107974313) (lf 125909316706469) (lf 6198790635083801870468)) (node (lf 47832446984199) (lf 125907840311429) (lf 1007707) (lf 47832446984199)) (node (lf 1368103) (lf 7449731087) (lf 3522869) (lf 1368103)) (node (lf 7449600047) (lf 999917878962077846) (lf 3539315) (lf 7449600047)))) (node (node (node (lf 10000343173) (lf 11879653521) (lf 14967087323) (lf 123155503644696)) (node (lf 29138736029715) (lf 4094124061) (lf 7315693645) (lf 29138736029715)) (node (lf 101715094446217) (lf 127008023109831) (lf 3416479) (lf 101715094446217)) (node (lf 1384489) (lf 1728595) (lf 3424585) (lf 1384489))) (node (node (lf 11208417415) (lf 101716973740197) (lf 6510338135) (lf 123157516910646)) (node (lf 99516339626131) (lf 1564735) (lf 17248919729) (lf 99516339626131)) (node (lf 8117414157133615890572) (lf 114912455598217) (lf 3522841) (lf 8117414157133615890572)) (node (lf 828759099802173576) (lf 186922681647124) (lf 3359063) (lf 828759099802173576))) (node (node (lf 92918464454791) (lf 1396149973036613654) (lf 9445746397715736690848) (lf 92918464454791)) (node (lf 30238247673875) (lf 46734143692805) (lf 2056371) (lf 30238247673875)) (node (lf 10773348923201055662084) (lf 7315497029) (lf 3162411) (lf 10773348923201055662084)) (node (lf 12685025453) (lf 990910679573102740) (lf 3359079) (lf 12685025453))) (node (node (lf 1187857) (lf 12416639129) (lf 125909249589412) (lf 1187857)) (node (lf 118207768879239) (lf 1026937276964839556) (lf 16846110906) (lf 118207768879239)) (node (lf 56627600613383) (lf 16040714439) (lf 3506487) (lf 56627600613383)) (node (lf 12819226791) (lf 15101272279) (lf 3219847) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 3288719401) (lf 15101272277) (lf 3506557)) (node (lf 1812111379) (lf 833265998702641304) (lf 1612345298024710182) (lf 1812111379)) (node (lf 963853893275631750) (lf 47833655336967) (lf 25502253116) (lf 963853893275631750)) (node (lf 100617059377319) (lf 53331750412305) (lf 3440961) (lf 100617059377319))) (node (node (lf 11074183301) (lf 12282405043) (lf 14698569883) (lf 98967321215016)) (node (lf 29139004497941) (lf 4094009373) (lf 15906676909) (lf 29139004497941)) (node (lf 6107144219) (lf 1646665) (lf 3383707) (lf 6107144219)) (node (lf 1333091880732508196) (lf 5839151123) (lf 3244363) (lf 1333091880732508196))) (node (node (lf 22541666164743) (lf 103915996881045) (lf 1843297) (lf 126457259802696)) (node (lf 99516071190661) (lf 516143) (lf 140753461969072) (lf 99516071190661)) (node (lf 123705863938201) (lf 972891882211819656) (lf 3522847) (lf 123705863938201)) (node (lf 1532077) (lf 119311307530389) (lf 3318163) (lf 1532077))) (node (node (lf 84122371432581) (lf 101717107859607) (lf 15436906723) (lf 84122371432581)) (node (lf 30238247673863) (lf 117111747322053) (lf 17248755897) (lf 30238247673863)) (node (lf 125905424130181) (lf 14832738501) (lf 3211569) (lf 125905424130181)) (node (lf 15906349229) (lf 1540278906820018198) (lf 3244397) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 3288670225) (lf 15101272265) (lf 1179664)) (node (lf 10403111059) (lf 12685107355) (lf 127008828350631) (lf 10403111059)) (node (lf 1253401) (lf 12027736546106405347334) (lf 3195139) (lf 1253401)) (node (lf 127005875314855) (lf 12396576851988690042896) (lf 3547567) (lf 127005875314855))) (node (node (lf 4764803079) (lf 12282388627) (lf 121510330736797) (lf 100067638165556)) (node (lf 46732801155093) (lf 4094074909) (lf 16040911023) (lf 46732801155093)) (node (lf 1279055281468424212) (lf 12101424440460528091144) (lf 3293455) (lf 1279055281468424212)) (node (lf 101716705222823) (lf 14295916691) (lf 3211601) (lf 101716705222823))) (node (node (lf 40133852209157) (lf 846776247694688404) (lf 23623114832) (lf 1736788)) (node (lf 117108525670533) (lf 21475344444) (lf 1007667) (lf 117108525670533)) (node (lf 55528357437477) (lf 1794253) (lf 3309863) (lf 55528357437477)) (node (lf 3288703013) (lf 121510599237781) (lf 3490145) (lf 3288703013))) (node (node (lf 110512261111941) (lf 828762948696850582) (lf 1603340847750594596) (lf 110512261111941)) (node (lf 47832446984211) (lf 125907571875973) (lf 1769656) (lf 47832446984211)) (node (lf 1026915284316102788) (lf 6376005711) (lf 3424565) (lf 1026915284316102788)) (node (lf 7449485359) (lf 999917878962176198) (lf 3342703) (lf 7449485359)))) (node (node (node (lf 2483134469) (lf 11879702673) (lf 1794139) (lf 109961363914776)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 127008761233574) (lf 7748434236364146507923)) (node (lf 1261021641035644936) (lf 127008023060679) (lf 3293443) (lf 1261021641035644936)) (node (lf 819750800968704134) (lf 123709085556881) (lf 3342663) (lf 819750800968704134))) (node (node (lf 10134560903) (lf 1387137825643986964) (lf 53332690034775) (lf 1474612)) (node (lf 83418980840616371454885892) (lf 103916332548252) (lf 17248936145) (lf 83418980840616371454885892)) (node (lf 6936696433977169445004) (lf 110514274869385) (lf 3424537) (lf 6936696433977169445004)) (node (lf 828759099802173604) (lf 981902380739747986) (lf 3473749) (lf 828759099802173604))) (node (node (lf 40134926082057) (lf 1396149973036711974) (lf 141302345474257) (lf 1835104)) (node (lf 7822122132367603810436) (lf 46734412161093) (lf 1666398938913718322) (lf 7822122132367603810436)) (node (lf 55528894341157) (lf 5436448837) (lf 3457321) (lf 55528894341157)) (node (lf 7315365933) (lf 990910679573217428) (lf 3424613) (lf 7315365933))) (node (node (lf 7379382255801213173892) (lf 101717107974297) (lf 130307497435301) (lf 7379382255801213173892)) (node (lf 100615582834835) (lf 125908377182341) (lf 1007675) (lf 100615582834835)) (node (lf 30239724216359) (lf 14027448519) (lf 3359031) (lf 30239724216359)) (node (lf 11879702695) (lf 119311441764553) (lf 3252619) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 1466419) (lf 14832853203) (lf 125354526933016)) (node (lf 46730922074131) (lf 499771) (lf 7315693613) (lf 46730922074131)) (node (lf 119307280490633) (lf 127008023044231) (lf 3449251) (lf 119307280490633)) (node (lf 26940786663461) (lf 5839167571) (lf 3457353) (lf 26940786663461))) (node (node (lf 13355901063) (lf 101716973740181) (lf 6510338127) (lf 126456051843126)) (node (lf 117108525670547) (lf 4228341815) (lf 17248690353) (lf 117108525670547)) (node (lf 6375858199) (lf 972891882211819716) (lf 3391773) (lf 6375858199)) (node (lf 828759099802157192) (lf 1531270608053633044) (lf 3408215) (lf 828759099802157192))) (node (node (lf 110510650499207) (lf 11437260579116744491030) (lf 9445746396616225063072) (lf 110510650499207)) (node (lf 47830433718291) (lf 55530236715013) (lf 1859795) (lf 47830433718291)) (node (lf 99517413531813) (lf 7315496973) (lf 3195179) (lf 99517413531813)) (node (lf 15906250925) (lf 1761367) (lf 3408231) (lf 15906250925))) (node (node (lf 97317584773257) (lf 101716973658265) (lf 129757741613220) (lf 97317584773257)) (node (lf 118209782161559) (lf 1630279) (lf 25502367852) (lf 118209782161559)) (node (lf 56628540203047) (lf 16040845519) (lf 3522871) (lf 56628540203047)) (node (lf 11745419407) (lf 14564384969) (lf 3375485) (lf 11745419407))))) (node (node (node (node (lf 1204357) (lf 3288719377) (lf 14564368585) (lf 3539325)) (node (lf 10134659219) (lf 4228358203) (lf 1612349146650951718) (lf 10134659219)) (node (lf 963870386017198226) (lf 56629748359175) (lf 2105569) (lf 963870386017198226)) (node (lf 96218610196615) (lf 53331750395977) (lf 3473729) (lf 96218610196615))) (node (node (lf 13221666949) (lf 12550840499) (lf 16846119067) (lf 116559507521576)) (node (lf 46731190542357) (lf 499757) (lf 130307430383788) (lf 46731190542357)) (node (lf 120407060603027) (lf 40136939708425) (lf 3178761) (lf 120407060603027)) (node (lf 1333088032240467976) (lf 6107586579) (lf 3293515) (lf 1333088032240467976))) (node (node (lf 40133852209159) (lf 846777897163571364) (lf 23623114846) (lf 1638472)) (node (lf 117108257235077) (lf 12819316918) (lf 140753327751344) (lf 117108257235077)) (node (lf 123705863938193) (lf 972891882211803272) (lf 3309861) (lf 123705863938193)) (node (lf 1532079) (lf 121510330785989) (lf 3375457) (lf 1532079))) (node (node (lf 110510650499205) (lf 105015642742935) (lf 1876069) (lf 110510650499205)) (node (lf 47830433718279) (lf 125907840344261) (lf 2097368) (lf 47830433718279)) (node (lf 125906229502117) (lf 15906480325) (lf 3326257) (lf 125906229502117)) (node (lf 1433647) (lf 1540282755446259734) (lf 3309933) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 11215841098488869093392) (lf 15101272217) (lf 92369177608216)) (node (lf 12013723795) (lf 16845873339) (lf 131407143297191) (lf 12013723795)) (node (lf 1261021641035644936) (lf 118211393167559) (lf 3227907) (lf 1261021641035644936)) (node (lf 127004935774343) (lf 14027448521) (lf 3178821) (lf 127004935774343))) (node (node (lf 2617368583) (lf 1482805) (lf 1008927827197264028) (lf 109963242962996)) (node (lf 29139004465157) (lf 103916399665309) (lf 131407076245678) (lf 29139004465157)) (node (lf 1279055281468375052) (lf 1477220814650114056) (lf 3277077) (lf 1279055281468375052)) (node (lf 101716168335497) (lf 14698602707) (lf 3375445) (lf 101716168335497))) (node (node (lf 22541666230281) (lf 846777897163456660) (lf 141302345490653) (lf 125358687682646)) (node (lf 117110136348821) (lf 21475344432) (lf 811091) (lf 117110136348821)) (node (lf 29139809902597) (lf 1794255) (lf 3375401) (lf 29139809902597)) (node (lf 4094042157) (lf 119311307415701) (lf 3514795) (lf 4094042157))) (node (node (lf 110511187435657) (lf 855785096552431766) (lf 1603336999258325028) (lf 110511187435657)) (node (lf 5838659591) (lf 125908377247941) (lf 17181638840) (lf 5838659591)) (node (lf 1026919682362613892) (lf 6375989319) (lf 3473717) (lf 1026919682362613892)) (node (lf 4228243495) (lf 999917878962176150) (lf 3482023) (lf 4228243495)))) (node (node (node (lf 2483200005) (lf 97318390276241) (lf 6376087635) (lf 116558433779736)) (node (lf 1220629) (lf 9224227824150620029082) (lf 130857387475110) (lf 1220629)) (node (lf 153933305790472) (lf 118210990497927) (lf 3326211) (lf 153933305790472)) (node (lf 1035923583082487942) (lf 15101206729) (lf 3375433) (lf 1035923583082487942))) (node (node (lf 11208302727) (lf 1387141674136010772) (lf 6510338139) (lf 109963377180726)) (node (lf 99516071190675) (lf 103916332482716) (lf 17248936113) (lf 99516071190675)) (node (lf 8117288054694580748428) (lf 119311039013063) (lf 3473689) (lf 8117288054694580748428)) (node (lf 792726454291169416) (lf 1744981) (lf 3490133) (lf 792726454291169416))) (node (node (lf 79791760533807327459983364) (lf 1396149973036711958) (lf 123709622460577) (lf 1867876)) (node (lf 1237015) (lf 55530505183301) (lf 2056419) (lf 1237015)) (node (lf 55528894275589) (lf 7315529805) (lf 3506473) (lf 55528894275589)) (node (lf 7315234829) (lf 972894631594852500) (lf 3457381) (lf 7315234829))) (node (node (lf 9887797121270329483268) (lf 12416639157) (lf 129757741859012) (lf 9887797121270329483268)) (node (lf 118207768879251) (lf 954875284611965060) (lf 8255135803) (lf 118207768879251)) (node (lf 30239321546759) (lf 14966989007) (lf 3408183) (lf 30239321546759)) (node (lf 12819243183) (lf 14564384981) (lf 3449251) (lf 12819243183)))) (node (node (node (lf 13221568645) (lf 3691421747) (lf 16846135515) (lf 1245208)) (node (lf 29139004465171) (lf 4094074925) (lf 7315497005) (lf 29139004465171)) (node (lf 7969822190145161576596) (lf 963883583378350214) (lf 3482023) (lf 7969822190145161576596)) (node (lf 22542605918217) (lf 6107603027) (lf 3490121) (lf 22542605918217))) (node (node (lf 13356032135) (lf 103915996995749) (lf 6376087639) (lf 1490998)) (node (lf 117110136283283) (lf 516155) (lf 140753462198480) (lf 117110136283283)) (node (lf 1288081174635429910) (lf 7969930299079227113608) (lf 3490077) (lf 1288081174635429910)) (node (lf 483373) (lf 1531270608053633044) (lf 3473751) (lf 483373))) (node (node (lf 92919001325703) (lf 101717107957927) (lf 1859683) (lf 92919001325703)) (node (lf 1677910023) (lf 55531042086981) (lf 1859763) (lf 1677910023)) (node (lf 125905692598437) (lf 14027432133) (lf 3244331) (lf 125905692598437)) (node (lf 12684992677) (lf 52232641372183) (lf 3457383) (lf 12684992677))) (node (node (lf 7674638247921714299016) (lf 12416622761) (lf 1892455) (lf 7674638247921714299016)) (node (lf 118209782145171) (lf 47834058006599) (lf 208915397443644) (lf 118209782145171)) (node (lf 56628540137479) (lf 14966972559) (lf 3350935) (lf 56628540137479)) (node (lf 16040452263) (lf 119311441666201) (lf 3391869) (lf 16040452263))))) (node (node (node (node (lf 1204359) (lf 3288703017) (lf 119311307448473) (lf 3383707)) (node (lf 12013707411) (lf 4228341787) (lf 13208364209366475784230) (lf 12013707411)) (node (lf 963870386017198214) (lf 56630687948871) (lf 3162371) (lf 963870386017198214)) (node (lf 127005338443943) (lf 53331750395921) (lf 3506497) (lf 127005338443943))) (node (node (lf 13221798021) (lf 12148170899) (lf 121510733455517) (lf 117659019165736)) (node (lf 29138736029701) (lf 499741) (lf 201218077605934) (lf 29138736029701)) (node (lf 119859250946194) (lf 44535120453641) (lf 3211529) (lf 119859250946194)) (node (lf 1333091880732508168) (lf 14430150867) (lf 3342667) (lf 1333091880732508168))) (node (node (lf 40134925950983) (lf 846777897163571348) (lf 193520556818512) (lf 117661971955796)) (node (lf 117110136316053) (lf 12819316910) (lf 1007715) (lf 117110136316053)) (node (lf 1351717) (lf 181425459019852) (lf 3326245) (lf 1351717)) (node (lf 12483674284) (lf 117112149942421) (lf 3408225) (lf 12483674284))) (node (node (lf 92919001325701) (lf 855785096552530086) (lf 59930162274341) (lf 92919001325701)) (node (lf 47832447000599) (lf 125908377215173) (lf 2097336) (lf 47832447000599)) (node (lf 125906229436549) (lf 13758931085) (lf 3375413) (lf 125906229436549)) (node (lf 3288719399) (lf 119311441748167) (lf 3211631) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 97318524493969) (lf 14564270233) (lf 98966247473176)) (node (lf 14161207443) (lf 16845889723) (lf 130857387704518) (lf 14161207443)) (node (lf 1261021641035644936) (lf 127007486189767) (lf 3252619) (lf 1261021641035644936)) (node (lf 127005875364007) (lf 14027432137) (lf 3227973) (lf 127005875364007))) (node (node (lf 2617434119) (lf 1387141674136125476) (lf 995415378645057692) (lf 117659824472116)) (node (lf 46732801187861) (lf 103915996946589) (lf 17248936173) (lf 46732801187861)) (node (lf 121508719763613) (lf 1477224663142154248) (lf 3375385) (lf 121508719763613)) (node (lf 101716168319113) (lf 14430134419) (lf 3391829) (lf 101716168319113))) (node (node (lf 40133852274697) (lf 1499191) (lf 123709890961617) (lf 126458199326806)) (node (lf 117110136283269) (lf 21475328048) (lf 811059) (lf 117110136283269)) (node (lf 55528894308389) (lf 14631420108) (lf 3408169) (lf 55528894308389)) (node (lf 7315267629) (lf 121510330671253) (lf 3539297) (lf 7315267629))) (node (node (lf 110512261243017) (lf 855784546461073558) (lf 1603340847750348836) (lf 110512261243017)) (node (lf 5838921751) (lf 117111747289221) (lf 2056315) (lf 5838921751)) (node (lf 1026919682631049348) (lf 7449731143) (lf 3506485) (lf 1026919682631049348)) (node (lf 7449468967) (lf 972895731106496662) (lf 3359091) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 11879686313) (lf 6376087579) (lf 117657945423896)) (node (lf 15944596496403) (lf 1548349) (lf 1941613) (lf 15944596496403)) (node (lf 153933305774088) (lf 127007083520135) (lf 3350935) (lf 153933305774088)) (node (lf 1035927981531652230) (lf 14027399313) (lf 3408201) (lf 1035927981531652230))) (node (node (lf 13355786375) (lf 103916265447603) (lf 53332690001999) (lf 116560447045686)) (node (lf 117108257235091) (lf 103915929829532) (lf 17248919761) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 119310502125705) (lf 3490073) (lf 8117414155484147122316)) (node (lf 828755251310133384) (lf 186922681647172) (lf 3539285) (lf 828755251310133384))) (node (node (lf 79791760605864921497911300) (lf 1396146124410372118) (lf 9445746397716005126304) (lf 1884262)) (node (lf 1677910035) (lf 55531042054213) (lf 2056403) (lf 1677910035)) (node (lf 10773132750418941878276) (lf 5436448781) (lf 3522857) (lf 10773132750418941878276)) (node (lf 11879686309) (lf 990909030104334484) (lf 3539301) (lf 11879686309))) (node (node (lf 9961593105863934074886) (lf 12416639145) (lf 129757741858980) (lf 9961593105863934074886)) (node (lf 100615582834823) (lf 1026932878649892996) (lf 16846119099) (lf 100615582834823)) (node (lf 56628540153895) (lf 14966972615) (lf 3473719) (lf 56628540153895)) (node (lf 16040468655) (lf 119311441764505) (lf 3187075) (lf 16040468655)))) (node (node (node (lf 11074117765) (lf 3959873587) (lf 16846151899) (lf 126454307012636)) (node (lf 46732801122323) (lf 4094074909) (lf 1639370194458083372) (lf 46732801122323)) (node (lf 7969822186296669536392) (lf 1035941177416278150) (lf 3514795) (lf 7969822186296669536392)) (node (lf 26940786647049) (lf 5704933395) (lf 3162443) (lf 26940786647049))) (node (node (lf 1122313) (lf 103916265447589) (lf 6376054863) (lf 116561655005256)) (node (lf 99516339658901) (lf 4228309039) (lf 140753462198448) (lf 99516339658901)) (node (lf 1288081174635397134) (lf 936859236700815496) (lf 3522845) (lf 1288081174635397134)) (node (lf 163831125229612) (lf 186922681532436) (lf 3490135) (lf 163831125229612))) (node (node (lf 110511187370119) (lf 105015777091751) (lf 6913040483) (lf 110511187370119)) (node (lf 3691192343) (lf 11953868503918762827780) (lf 1728691) (lf 3691192343)) (node (lf 99517145063557) (lf 14832771277) (lf 3309867) (lf 99517145063557)) (node (lf 11611185293) (lf 1540282755446358086) (lf 3506535) (lf 11611185293))) (node (node (lf 7674638256168252850316) (lf 12416622745) (lf 1612349146651181126) (lf 7674638256168252850316)) (node (lf 118209782145159) (lf 56630151028807) (lf 25502367804) (lf 118209782145159)) (node (lf 10846928735012546469894) (lf 1712209) (lf 3375425) (lf 10846928735012546469894)) (node (lf 16040583343) (lf 14564384921) (lf 3416479) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172232cc2c10595 0x1976299865b8bea 0x1986088865f888a 0x932331c22304d1) (w 0xf82332c0c902be 0x13241db46678736 0x17fc2e8466989f6 0x148c2dc83e48cd7)) (q (w 0x19be08a866d8a5e 0x10e41f246718872 0x87405582308ce7 0x19de30385b88ceb) (w 0x181c2b945958b2a 0x17f233dc52f0cf3 0x19fe2e3867d8bfe 0x1a0624c844509f6))) (q (q (w 0x1a0e1b38363026d 0x1a1602180490001 0x442343c4dd0921 0x13441f0468981ce) (w 0x1a3605d80088d17 0x1a3e1e883d3004a 0x1a46077821d04a9 0x22349c39b0771)) (q (w 0x3bc1f146958186 0xba41ea46978736 0x8c234dc0cf0d33 0x19ca34ec29f0146) (w 0x103c31f467381c2 0x101430a469f8812 0x14ea34fc69f0c26 0x181c2d6453b8bfe)))) (q (q (q (w 0x17fc2c046a18b72 0x1a9630385c48d47 0x17be29185ef09a5 0x16f2353c5f50ad5) (w 0x159a354c5dd0bda 0x133423646ab8cf2 0x1abe2ff85ae8d5b 0x1a942dc46b18b8e)) (q (w 0x1ace2e685ca8d4b 0x111a35ac6a30ad1 0xc4c1f746b78b8e 0x1aee2fa85b08d73) (w 0x15fa35ec6070afd 0x56c0e346bf8cf2 0x1b0e17183d88d83 0x8ca362c57304a5))) (q (q (w 0x1afc16646c7843a 0x1b2e28f853c8d93 0x1b3631980c70c95 0xd1c2af85c30b49) (w 0x89c12346cf837e 0x22369c0bd0da3 0xe9c1e946d5817a 0x109c215834e8daf)) (q (w 0xd041ae83428db3 0x1b760eb81c68db7 0x15ba36fc5ff0ad1 0x1b8e2da86e18b9a) (w 0x1b962ea85ed0b65 0x1ba623686e78776 0x1252375c6b10895 0x13441de46ed8316))))) (q (q (q (q (w 0x1bae37583be8ddf 0x139a378c5cd0b69 0x181c2ec46f384fa 0x157e2af81be8deb) (w 0x12b237bc18d0371 0xd8c1a746f986f2 0x3cc00446fb8832 0x1bf631e80f381ee)) (q (w 0x95a35fc6bf0595 0x180237fc5230ae6 0x13fc11886a78d4e 0x1a3a380c0a30556) (w 0x17d4300468f8db2 0x1a9e35384fe8e07 0x92a382c0cf0da9 0xd7c15a83450036))) (q (q (w 0xd3c00482e307b2 0x1c1e26f83a90756 0x89c384c41d09c1 0xba41718009069e) (w 0x1c1438383d507a6 0xb8c06583d88e0f 0xeac1a780090856 0x1b0a385c68f0752)) (q (w 0xea41a786c38856 0x1c3e25284c08e1b 0x1bee1ea86fb07a5 0x183e30782750c21) (w 0x183c13c827f0c55 0x1c4635f82528c1f 0xb2c351c6a30bf9 0x15a42ff854e8e27)))) (q (q (q (w 0x15442fa85828e2b 0x1c6617384788e2f 0x1c3238dc4f709c1 0x714383868f019a) (w 0x8ba383c1930382 0x1c1a353c2ab0d4e 0x1014275827d04ea 0x148c2e284448e0f)) (q (w 0xf7e1ef870d8b72 0x9438ec0850011 0x107c1e883d307da 0x1a3a38fc3a7083a) (w 0x1c8601e831d074e 0xb3a391c28309d5 0x17d42cc4725854e 0x17cc28647278b92))) (q (q (w 0x1cae000855d0e53 0x4394c7290b45 0xa3c27c472d868e 0x1cbe11584e104d2) (w 0x922398c67f09fd 0x87411747338d82 0x1ca639483468e6b 0x92239bc4c708d5)) (q (w 0x17fc2cb47398446 0x148c362473b8b5e 0x1cf611281c68d8b 0x11b239fc21d04a5) (w 0x145c28a4741829e 0x145e11380928a2b 0xd1c29485f70b3d 0x11dc25c81ba8e87)))))) (q (q (q (q (q (w 0x11a23a2c27d02c2 0x16bc2e883b7099a 0x2e400447478a32 0x1d2e11484e08e93) (w 0x15e43a6c5cd0b7d 0x1b4605c86d08e9f 0xee23a8c229038d 0x125c25f4753815e)) (q (w 0x19fe33f844a8eab 0x130a3abc3350985 0x13fa3acc19303e6 0x1ad416547138e26) (w 0x11123adc2310d6b 0x76c25e47318e62 0xfd427241db8986 0x1d7e3a783e48ebb))) (q (q (w 0x76e25e81db0949 0x12f60f981ab0325 0xb3c3b0c6a309f9 0x1d3c12b47638542) (w 0xc741b984c28ecb 0x19c23abc7570ecf 0x1da6029867181c2 0x17342ce476b8c46)) (q (w 0x19123b7c5550edb 0x18a432584050ed2 0x1da632884e505f6 0xf43b481ab0ead) (w 0x14e20d5c4e5091a 0x1d7432545398a42 0x6ae273861d0356 0x112a3b4c2d7076d)))) (q (q (q (w 0x9f4319477186fe 0x18023bac4e70ee7 0x13ec1df87778d76 0x11dc23c849705a2) (w 0x13fc26483b88ef3 0x147c30085b50ef7 0x15ae2b5856f0a36 0x16d605582a10cea)) (q (w 0x19d60c5863d0eea 0x1436287850d0001 0x51c0a787790ca9 0x15ac11882350996) (w 0x16c41dc450f8542 0x8c430084d10a36 0x18a23bac56b09fe 0x2ac33a848b0a1e))) (q (q (w 0x45a287c1ab0c3a 0xa843ba477d8cbe 0x1094049477f8156 0x59c270800909f2) (w 0x1e060e282390482 0x12fc26183610949 0x9d40c981c103e6 0x188a318c631097f)) (q (w 0x1d5423444bf897e 0xedc0d384cd0402 0x147c2d785d10aaa 0xcb42cb859d0a32) (w 0x18c416b84bf00a6 0xb4433444bf82e2 0x1e0423b8479092e 0x17f431982750326))))) (q (q (q (q (w 0xdfc26145558b5e 0x9d40c981f30896 0x155428c85c70c66 0x139420883e707d2) (w 0xbec25f8443076a 0x187433a850f0646 0xf4246848b0356 0xcd43ac44bf89ce)) (q (w 0xf4319864504ea 0x12fc27384e5091a 0x18740d586750a1e 0x10c41cc83ec8357) (w 0x45422283b701aa 0x146c29885c70b62 0xcd62fe86010a32 0xcb225fc3ad0e35))) (q (q (w 0x17243b8450f80a6 0x166424b851b0982 0x14c19a832d09f6 0x125c260433585f6) (w 0x112c27d837f0aab 0x146428d85c70c02 0x1cba28dc5af0b62 0x9c00482f50696)) (q (w 0x9122ccc47508ee 0x196c2a8459d8446 0x15461c481a70896 0x15ea2abc5210aad) (w 0x1c9c195457b8a42 0x89c004432b8896 0x172612386650b63 0x1662318c187038d)))) (q (q (q (w 0xf9e27583e907ce 0x15c22ccc0ab0d8d 0x1cac0df45218a42 0x196e1b282f48ae3) (w 0x1d1423b8479003a 0x9d41f3467582c2 0x138427c81c50326 0xbd41d782270696)) (q (w 0x11d423b80270012 0x9d439c43e7807a 0x1cae393844a8d8f 0xf9e23b816107cd) (w 0x45404a80d50125 0x12841a78425022e 0x14c4322862900a6 0x13bc27d85fd0a32))) (q (q (w 0x241d7822709c2 0x24e24b803d02ce 0x14c30583890655 0x12dc322862900fa) (w 0x1b1c0c981fb03e6 0xbd400e80250042 0x24c23c82d106ca 0xf417d83e70cea)) (q (w 0x132c2b5823080fb 0x1dfc15080ab0127 0x1f4195c63303f7 0xc4c1da861d0916) (w 0x187203ec1ab0632 0x15740df43e783f6 0x125c2638468884b 0x18a410c84c10a36))))))) (q (q (q (q (q (q (w 0x14c42ea811700a6 0xe2428c851d0c16 0x1bac2d785b306fe 0x191432a82d7077e) (w 0xd1a28dc313091a 0x146c30e451d8b46 0xab40e3451b80fa 0x9f42e482af855e)) (q (w 0x91c0af85b08abb 0x1a8c281456b849a 0x16c615786208b47 0x136626c828d0e65) (w 0x61c13e85b10ad5 0xe2430545b1807a 0xedc26484fe8b93 0x14642d785fd0ceb))) (q (q (w 0x14c19685970dd7 0x191432a862905ae 0xca2397c2fb052e 0xcd2399c44b0e4e) (w 0x1b1c271819303e6 0x13342368147049a 0x16bc2e883b70992 0x14c19685970a32)) (q (w 0x191432a862905ae 0xf417d85b10e5e 0x29404a8313091a 0x1f41f3851b0c66) (w 0x14c203ec61d0356 0x91a0d5c5690bfe 0x77412343358046 0x16c605582328a37)))) (q (q (q (w 0x14d42cdc5ed0b35 0x92a3aac1170e5f 0x9d42ce47598436 0x1dfe2c182cc8ee3) (w 0x1826029804f0c11 0x45c32ec65d0895 0x1e0e13a86628f03 0x4523c2c0df04b1)) (q (w 0x14c233dc2590cf6 0x45c1dd87878d5e 0x142428380008f13 0x91c01187488a0f) (w 0x88c13a82af0ee2 0x1d262f685528a13 0x8743b2c76507c5 0x14842d8478b81ce))) (q (q (w 0x13fc0e986ce8b63 0x132c10f82bf09f6 0x96421b843306a6 0xedc222844b04ae) (w 0x16b42e285fb0af2 0x16e42df85230a3e 0x74e1cd80e707c6 0xb2c06a82b90f05)) (q (w 0x146429885810222 0x29415383b90b5e 0x18f40c785090c42 0x5c417d81d30c66) (w 0x4420e9c39b007a 0x74a284c3b90f0e 0x187403e865103f6 0x74e2ae819280fb))))) (q (q (q (q (w 0x14ca2aec0e30229 0x16be2c185338bea 0xb0412c478d8222 0x1e4633986508f1f) (w 0x1c1a35ec6bd0b71 0x1c1e245803d061e 0x223c9c40509d5 0x137c11383d7003a)) (q (w 0x56c0ec82490376 0x223cac7050ad6 0x13840af87978756 0x1e5439e87050492) (w 0xd241a681d3085a 0x13641fa8405063a 0x61c13e856b09d6 0xf4382848b0316))) (q (q (w 0x147c2bc878e83a7 0x147e33980e70b7e 0x15ae22181d30c51 0x16fe1f184d104ad) (w 0xf418e834d09f1 0x1e5617984788e7b 0xeac3ccc0090e1e 0x8dc11f873d09c2)) (q (w 0x7140e0848b091a 0xc741b9834903e6 0x1e6211bc03d0e0e 0x1c14124873d844e) (w 0x1e6618e83730692 0x243cdc1670e1d 0xd2427083ab0f3b 0x1e6411e831d06e6)))) (q (q (q (w 0x7040f98707046e 0x8de01e848d0916 0x16fa11ec4d107c5 0x8da2dfc5730b72) (w 0xc741a681c509f2 0xad211bc03d0e0e 0xc641fa83a70d1e 0x7140e0803d046e)) (q (w 0x13841138100846f 0xfb41b1834f083a 0xe9c37d83d307aa 0x1c14245831907ea) (w 0x1d5a27cc18f007a 0x1a3e01e848d09c6 0x91c12682270f39 0x1cf611c873c8eaf))) (q (q (w 0xeac1ea84730981 0x92c3cd800902d6 0x12343ab868f0e7a 0x110c0e987050916) (w 0xd2411b81f30382 0x1c1c27c831d06e6 0x16bc08a4237807a 0x1c5c0d04473859e)) (q (w 0x80432282cf00a6 0x240b384a50982 0x71c14684e10756 0xa5c18e834906e6) (w 0x51c0ee83f5080a 0x88c36384eb048e 0x15ac11b819304ea 0x5c4221870503a6)))))) (q (q (q (q (q (w 0x1874245848d007a 0x192a0e9c07d0c96 0x29c08b407d80fa 0x13e60a781a4846f) (w 0x111406a843107d9 0xc74202870a8ad7 0x132c27f468f807a 0x17f4385c2310e0f)) (q (w 0x171c39ec5190ad2 0xc4c1fa87208eaf 0x8042aa468f8d1e 0x15fc2fd82cf09fa) (w 0x39c26485bf0a46 0xdcc18c86510f16 0x12340b882fb0d1e 0xa8430e863d00fa))) (q (q (w 0x15ac12b45558c42 0x15cc2e383f5074e 0x1e2c29185190ca2 0x8c426485670ad2) (w 0xa842aa80a30e02 0x87403e817105f6 0x8c228cc61d0c7a 0x155608885370dc2)) (q (w 0x15ae1f286a50891 0xf622b9c72f0229 0x13bc39845bf85e6 0x9741f684e10862) (w 0xfd41d384eb04c6 0xa8428c807d0916 0x4ee09d82ca84bb 0x148e29185b90f21)))) (q (q (q (w 0x51c0a784790ca9 0x13f4265822f0c52 0xb3c10084c1092e 0xa842b3857f0bf6) (w 0x123424582fb0a46 0x148e30e831906e6 0x18a4287830f0c89 0xb4430e82fb0b2e)) (q (w 0x1d0432a45b98a46 0x51c23b86290bf7 0x132c2638497045e 0x17442fe84ff0a06) (w 0x122c2dc85ff0ad2 0x148e29182d10542 0x14c287876f09f1 0x18bc3b5862c8ad3))) (q (q (w 0x74c30e82fb0a46 0x18ca291c30f0632 0x74c291818b0a32 0xc7412e86328a47) (w 0x97601e852303a6 0x17142dcc4390889 0x18ac28f862e8ba3 0x187417d81710a32)) (q (w 0x146612e831303a6 0x1c2a0e9c1d30c65 0x1a1228fc6030ade 0xd5c21b86290e52) (w 0x112c22280db082e 0x45c088812b025a 0x173429b853d0b96 0xc4c05186510a3e))))) (q (q (q (q (w 0xa8430e851904ee 0x1f412e840509d6 0x148c347862103a6 0xffc275407d80fa) (w 0x102427541d384f2 0x9e420784ea84bb 0x147e303854c8a33 0xa84291c6b5045d)) (q (w 0x17f638683e48a7b 0x13822ffc28104b9 0x1c42148c2930522 0xa4e150821d0582) (w 0x1f40b882790c7a 0x18ae21c83de8c0f 0xffc342c6510736 0x181c12e84eb0c96))) (q (q (w 0xac2303c07d05f6 0x161c167468f8516 0x172e22585cb0b9a 0xf8a35ac20b059d) (w 0x96e12d86e18e9e 0x13aa380c27909d5 0xffc319870b84fe 0x1c46303807d0e1b)) (q (w 0x1f4390c27f0c65 0x77415a46078c0e 0x181c12e864a8e53 0xbec388868500fa) (w 0xacc0e182b680fb 0xade14084e68567 0x1392303c40909c9 0x1c463298685881a)))) (q (q (q (w 0x8c2397c39b0f15 0x102c27246ab8d56 0x1944397864a8ed7 0xbec27283f90806) (w 0x7cc1fc87668e5f 0x18cc379819309ca 0x194c31e876b0e5e 0x1c440b8803d0c3a)) (q (w 0x139a0f9c48d00fa 0xb5c2b4472f84ea 0x1d9e16887888ad3 0x51c11a87150341) (w 0x804150876708f2 0x14c32580ab0986 0x15a432a86290c8a 0x192c322839b06e6))) (q (q (w 0x100c2058651063a 0x1cbc31984e507f2 0x194c0f9818b0c52 0xbec0b887110c3a) (w 0x1f4246848b007a 0x122e282865283e7 0x1c2a0f9c1f300fa 0x1ddc1db4569881a)) (q (w 0x452388c2d70a06 0x69c2a985ed0a6a 0x1c563c682ce8aa7 0x19ea3b3c3f509d5) (w 0x14c0d3476f81be 0x1e2e1fc84e88f13 0xb1a3c6c50509cd 0x124a3c8c1c10386)))))))) (q (q (q (q (q (q (q (w 0xc081479988c2 0x1cec198479b800a 0x1c0e38185d28e77 0xa2415a479d89fa) (w 0x88c19a87708f3f 0x1e861d783ee866b 0x102c27547a381fa 0xec01e826a8f4b)) (q (w 0x1ea623084908f4f 0xef61de87770a01 0x11a22e9c5f50ba5 0x17b42ee45f58dca) (w 0x147e28f85d88bbb 0x9aa237c79d08dd 0x17522ecc17101aa 0x141427645d58bda))) (q (q (w 0x91c14487288bdb 0xbec24946e58492 0x7d436e472982e2 0x1e7601b84928dbb) (w 0x9123d5c0c707a9 0x137412447ad89ba 0x145628a80008f5f 0xb1a3d8c19104d5)) (q (w 0x71415a42c78512 0x1ed60b382488f67 0x9aa3dbc1fd04cd 0x7e6111866303f2) (w 0xb1a3dcc45f0901 0x922163c66303f2 0x162c2c4451b8a36 0xc0422f84828b13)))) (q (q (q (w 0x88c16382468f77 0x1efe04484e08f7b 0x41608380070209 0x11d2083c03904cd) (w 0x123a3e0c4a105ca 0x162c2a147c388c2 0x7c0ef816a8a87 0x1f1603086f6803f)) (q (w 0x13aa19ac2750669 0xfec27547c784ee 0x1f2e077878e8f93 0x2289c5130001) (w 0x1444000450b8a16 0x14462ac81be8003 0xd1a0dfc55b037d 0x16841a345598b3e))) (q (q (w 0x167e2d283468ab7 0x134a1a3c5a7068d 0x173429b44d38be2 0x15062e685408a6f) (w 0x144229fc58b0a7d 0x17dc2ac45118bee 0x142e2fc850a8ab3 0x156a0dfc5f9037d)) (q (w 0x17cc2c7455b8bf2 0x62f480008b17 0x1642295c5c30a55 0x170c289458f8b86) (w 0x16462e1859e8a27 0x15922a3c57d0a8d 0xb9c1a245658afa 0x9522cfc3950afb))))) (q (q (q (q (w 0x124a2d0c2c101de 0x1b9413345a58316 0x89425182b48b4f 0x1b3a15ac24908ee) (w 0x11ac23681cf06b2 0xe8c181850c8b87 0x19122e6c3e107ca 0x18f22f4c65505ae)) (q (w 0x8742d045f18582 0x17de0af82488be7 0x1a422fcc2c10c69 0x1aae160821d0d56) (w 0xb7a3e6c18b0921 0xe7439647cf8b1a 0x2941df47d1873e 0x45c3c383be8fa7))) (q (q (w 0xcc23ebc0a50fab 0x51c236472b8e56 0xedc04a84cd049a 0x1f66357866b077e) (w 0x1b7c35786ef0461 0x24e04987748ddf 0x1ee23bac0d90a19 0x10d422247db82ee)) (q (w 0x26c07185148fbb 0x1f7e08b81150152 0x1f8606c822104a9 0x1f8e04d80d70221) (w 0x19e41dc84d104a9 0x444298852f0d5e 0x429647e581be 0x25e04b85128003)))) (q (q (q (w 0x14b602982d70661 0x1f9e02180dd0229 0x4523bac0e30ee9 0xfcc1e947e980a6) (w 0x13cc27f47eb819a 0xe2c2ac85a88fdb 0x16a618983ea8ab3 0x1fbe0f481e704b1)) (q (w 0x140a0a8c1510349 0xb743a347f1839a 0xa6c3f647478932 0x600080b28fdb) (w 0x1ee2018c0310905 0x45a059c1eb03ce 0xc23dcc0490152 0x117c2344031805e))) (q (q (w 0x126c0e684fc8fe7 0x1fae1d387ea89fb 0xb2a3fac0270011 0x13f23fbc29b057a) (w 0x157227ec49b0e6e 0x73c3f8455d8086 0xe9c1f986b88e6f 0x192c3f586448fe3)) (q (w 0xb0c16647eb8c42 0xd4c1aa86688ff3 0x1f9c3f1872c8cd3 0x127a3fdc7b90fba) (w 0x15c23fec5910bca 0x1fdc3dc87e70fc6 0x81c10185890a72 0x19a41b586ce8fff)))))) (q (q (q (q (q (w 0x112c22287dd0fda 0x1ffc2db85cf0c0a 0x15c23ffc2070406 0x1f9c3f182c3054a) (w 0xb3416787f70f72 0x11142e785890a72 0x80c103855e9003 0x12ac0c784909007)) (q (w 0x11243938330900b 0x1fb435187f68663 0xb3415282c30d9e 0x1fec2998583059e) (w 0xb3438b81a68d47 0x10940a8850c8e4f 0x45415d80d904a2 0x14e42ab82cb0aba))) (q (q (w 0x54627f86050b12 0x1604128c2c10599 0x112c1b586a30e8e 0x5cc15f87268d47) (w 0x201e1ce83b68ff7 0x69a2d7c5af022d 0xb6c196451f8a3e 0x1f6c1b7848285b7)) (q (w 0x16a21b7c17708be 0x20022d4c3f3074e 0x14c32248018ffe 0xf541b182f69013) (w 0x1405e880b87a6 0xfac01d8101101b 0x203e1d383f507da 0x204632582750ecd)))) (q (q (q (w 0x51c36380950fa9 0x45429a8749034a 0x198c13380d502e2 0x204e16b82750446) (w 0xa5c16586eb0b01 0x88c3ea8095048e 0xb5c40982b904ea 0x197c08a48119022)) (q (w 0x167419a816a8cbf 0x12ac24a481384ea 0x20464088654902b 0x1f9c3f187b90a19) (w 0x1914408863c8fcf 0x126c23748119012 0xeda237c14b054a 0x93c40748178f0e))) (q (q (w 0x15ec2f0480f8216 0x1c4e15387129033 0x1fea3b0c7610595 0x203c32547fb8406) (w 0x13c4237480f9022 0x144c28a855f068e 0xe041c2809b0152 0x11be16b872b0faa)) (q (w 0x164240dc2bf0576 0x200c1c08385100e 0x1d242cd81a70a5a 0xb5c29885350d5e) (w 0x14b42ae881a8a5b 0x13cc0a8452d8576 0x5463fd846f0536 0x19ec0718727040e))))) (q (q (q (q (w 0x1b16362854c8ff7 0x542296c52d0ff5 0x5d40b9846f037a 0x203c32a86450a5a) (w 0xf4a0a8c8111012 0x1dba0dec3a707ea 0x37c32f446f8582 0x202440881510862)) (q (w 0x5dc28f848282a3 0xa5c375451f88be 0xc341a7452d8fb2 0x92c0f084a48cbf) (w 0x1ee097807b0982 0x7e125801f0265 0xabc098821300fd 0x89c045807b003e))) (q (q (w 0xdec1be805b0012 0x197c1f583ef0686 0xf541b18427069e 0xe9c34d80cd0fd6) (w 0xe5c3108323076a 0x161c35986a2803f 0x20043ff8435059a 0x1954160801f0c96)) (q (w 0xfec0cc863d0c16 0x95200fc27502a2 0x132c03dc57f0cf2 0xa9c389807f8596) (w 0x9d431e82c101be 0xe9c34d401f803e 0x4be2d182ce8117 0x4c636d82f90681)))) (q (q (q (w 0x124c24781fd0325 0x84e299877e83fb 0xdf602d83970685 0x11022d1c2750c79) (w 0xfac1a18419071a 0x187c213834e8cbf 0x187c28f86548c3f 0xbec189830d0416)) (q (w 0xf540de82e30cbe 0x110c085870500e2 0xe9c02680790332 0x1faa30fc3fb0116) (w 0xc541f780330cbe 0xfec19184430c3e 0x138230fc3a7076a 0xc4c38f86a388c6))) (q (q (w 0x6f4171865f085a 0x2411380bd07aa 0x22c1d3844300e2 0x1a8a045c12907f6) (w 0x110424a823b083e 0x197c1c684b3037a 0xfbc01980390686 0x187c045831507d6)) (q (w 0xfec0cc84430216 0x4c2045c3a700f2 0x7419d412980e2 0x11041c6823b8686) (w 0x4041f783f1075a 0x195a080c129000a 0xc4c026820b0a3e 0xbe419d412985f6))))))) (q (q (q (q (q (q (w 0x11041a4838d05f3 0xcc1f783f1075a 0x4a408080030262 0x664221810b0caa) (w 0x168c045807907f6 0x7e00f827502a2 0xee203cc0bd07a9 0x13aa045c4450d62)) (q (w 0x13940a883fb003e 0x91a00fc15107f6 0x1942080c0cd055e 0x1014272401f803e) (w 0x54605982cc8253 0xb5616a849908d1 0x107e06f82c104a9 0x127c170858f0bc9))) (q (q (w 0xafc0bd82528a3f 0x17960be82568b47 0x112230fc5e7094d 0x19f43bd465f8876) (w 0x37c3c746a38d5e 0x7ce0f984908d63 0x91a224c3890891 0x7141644713817e)) (q (w 0x13341de42c5858a 0x132437342c9898e 0xb26164850108d2 0xf821dec0350f39) (w 0x1cc2280c4450d4a 0x18c09046a58992 0x1b9e02f800880c7 0x48238fc4390a01)))) (q (q (q (w 0x140208ec11d0066 0xb82090c7310992 0x140a170c5070b1a 0x146c0b5458d8cfe) (w 0x59423b416b8492 0x1f4248451b8946 0x118423b467f891e 0x1dfe23084748edf)) (q (w 0xfba3c7c1ff0f6d 0x6443cc479d874e 0x88c08387828f6f 0x1f4e16b87d2820f) (w 0x11fa3ecc4610cfd 0x120a3f5c3e50d52 0xc4c19d47fb8d52 0xb5c37447ff87f6))) (q (q (w 0xe54262480188be 0x1e7607f879c9013 0x1402407c2d7077d 0xb3a408c4330742) (w 0x116239bc2a50e6e 0x39c1f14459872a 0x207623084e09037 0xf4a40fc21d0461)) (q (w 0xeda410c3d1004a 0x3bc38f48238d5e 0x32c17483d8904b 0x20a6187848e904f) (w 0x20ae13d81610499 0x8c2416c2a10595 0x7840b440af815e 0x20c617383d4905f))))) (q (q (q (q (w 0xbe2419c3130681 0xa04275423b8476 0xfb41bb83ee85f3 0x20de1fa83ec906b) (w 0xd8e1e9836307a9 0x20e62b685d508d9 0x1b6a03dc07b0595 0x10342f6483b8626)) (q (w 0x177c3b6850e907b 0xfac01d83ec8bbf 0x15e23b6c3a707ea 0x107c160813d0a82) (w 0xeb41a7441f81be 0x1b6c1f783f106ea 0xd401c83fb0686 0xeb628284e48073))) (q (q (w 0x165440d454187f2 0x103c17c4595865a 0x20fe1c683448db7 0x20c2420c3ab07a5) (w 0x118423c48438756 0x211e1508502908b 0x124a424c3af0d71 0x118418981fd0072)) (q (w 0xe34173833a8073 0x51c23d484b861a 0xc7e18f83ea909b 0xfae06383f70dad) (w 0xfde23c882f08e9 0xa7c16546d789b6 0x213e0c581b6905f 0x9aa421c0b71085)))) (q (q (q (w 0x31c12448518316 0x74012811e90a7 0x215e13c825c90ab 0x1ce242cc271048d) (w 0x11e242dc27102c2 0x19419e485d879a 0x217e3458256867b 0x95c15d80810ae1)) (q (w 0xcb2430c2530b46 0x6763dd8301033a 0x5a2431c40309c9 0x11842d24865804e) (w 0x27c058851490cf 0xeac05e851690d3 0x39c345825490d7 0x140a436c6770cf2))) (q (q (w 0x1b7c154822f03a2 0x71415841d18cfa 0x1d3433342b18382 0x1a4634880ef0af2) (w 0xf923c5c5050f15 0x1aa618087bb0d52 0x1efa437c2a70e61 0xc0433847bf851e)) (q (w 0xc04241467180a6 0x1eae20487aa90e3 0x6da2fbc0cf0bed 0xd12439c15f0032) (w 0x63c3d44875872e 0x21de26f82488f53 0x20c243cc16705e9 0x112a43dc3a707e6)))))) (q (q (q (q (q (w 0x61c40a487d8712 0x20561bc831c830f 0x21222f0c5210bc1 0x9d4083484981ea) (w 0x20de1d38836820f 0x2122421c4071085 0x10042cf43fd87fa 0x167e1fd883a8803)) (q (w 0x9721f9c3f31095 0x72c27e483b84fe 0x20361d5880c89fb 0x1d023d0c0850f41) (w 0x28404b484988be 0x2040188570812f 0x8cc11781e9050a 0x148439f82570346))) (q (q (w 0x5dc10e857b0aae 0x68c0e6822e8143 0x8742ab85210142 0x1b140d140a182ee) (w 0x1f6c0bb80b303e2 0xc404085128167 0x8cc2368257002e 0x153436f866b0cf2)) (q (w 0x53c22f821d0a9e 0x34119403182ee 0x28610e85210142 0xb7c278839f09a5) (w 0x4419283590a26 0x175c236846b0b86 0x6940d1802b0142 0xdbc2af858f0062)))) (q (q (q (w 0x2cc22f81770906 0x134a018c14f043a 0x134a059c4f5074a 0x162c27982df0fa2) (w 0x1f3a0e6c3590a3a 0x2cc2698507073a 0x73c01881cd09ea 0x11b4235832506b2)) (q (w 0x68c1b780a10bae 0x5dc24181a50056 0x1cec1db403188be 0x692050c39b05ae) (w 0x139a059c1790086 0x674236417984ee 0x16cc37a859b0baa 0x117c1cd87690b5a))) (q (q (w 0x19e433b885e833b 0x73641c82328347 0x117c0e7c30108fd 0xa1607381128467) (w 0xf8213dc27b0e25 0x3d400442df81b6 0xc041f140f581f2 0xb8617083b681f3)) (q (w 0xc96075822104ad 0x1942031c0c300c5 0x88c42c436f8872 0x11ae15284fe874b) (w 0xf8219ec2e90679 0xc2a269c0e1087a 0x38408a430b8b26 0xfd4204861689eb))))) (q (q (q (q (w 0x191c1ff86148a9b 0x15c620c84408aaf 0x4f604080830279 0x8262ac82090d9d) (w 0x1f322a6c54d0aad 0x53c313455788c2 0x21a41a3458b8c9a 0x164e25684c08b1f)) (q (w 0x1302093c127026d 0x149209bc1e103ae 0x200a02bc0570a0e 0x141e16582cf0576) (w 0xca61c082fd0651 0x14961d780fd07d9 0x16722e1c4990d9d 0xc6c249459d84e2))) (q (q (w 0x10cc28e4615831a 0x60c3a846c5886e 0x1c4e13b826d04d2 0x1cee06182730f69) (w 0x2ba3a8c2c100f5 0xb4c39640af853e 0x31420383d88f9b 0x33c1eb47cf85d2)) (q (w 0x135426e82948fa3 0x874073825489ab 0x20e601b831c8fb7 0xc7a3c2c1770f09) (w 0x67218fc76d074e 0x39c0d1419d85ae 0xc2e28a830a8347 0x206a425c02505e9)))) (q (q (q (w 0x11d242cc25709a2 0xc7242fc47710ca 0x99a432c3f90816 0x14140bc487f8446) (w 0x1c9e02987269103 0x1f6a441c2a10469 0x144c2a546bf8d7e 0x22161cd83b68fb7)) (q (w 0x8ba3bbc7770ed1 0x1c5c0d44887829e 0xb5c1dd4717859e 0x36606c81109113) (w 0x201a129c21f04a5 0x144c401480785ae 0x52c10381a89117 0x69e40181a68297))) (q (q (w 0x1432446c3850895 0xc72447c42502ea 0xa442c48918076 0x21c2014c0e70056) (w 0x32c2df485982e2 0x3bc34585a08b7f 0x3c428648718872 0x7b40f884809127)) (q (w 0x7c600e82f483db 0x1da4356c2d70d59 0x10c0728112912b 0x3940218114912f) (w 0x6a40f381808087 0x6442494181834a 0x6062a481808353 0x79e15e82c30849))))))))) (q (q (q (q (q (q (q (q (w 0xb841db83590a05 0xb861b78652857b 0x11e18180470659 0x1526279821f0bdd) (w 0x3e22f7c2bf0abd 0x128c23b48998d42 0x8ba44ec15d1137 0xf8a44fc4ff0996)) (q (w 0x117c23648a18606 0x228607888a09147 0x2112452c2190371 0x10408a48a782c2) (w 0x22ae07081109153 0x22b61088217038d 0x5842ce48af836a 0x22c643386568b3b))) (q (q (w 0x54e14e8153045d 0x214214ec0330361 0x13742d248b38446 0x22b40dc48b590a2) (w 0xb6616c87cc916f 0x1f3604d80a90a29 0x22da45cc18d036d 0x22d442883370452)) (q (w 0x88c2d348b78316 0xf6c3c682e08b4f 0x1884052861c85c3 0x93c3de86fd1177) (w 0x1bf6363815f012a 0x3543c685010ca5 0xe6c12382af03f2 0x23c00448bd8446)))) (q (q (q (w 0x1bf245fc46309c2 0xb843198095117a 0x57c07981f88dfb 0x2fc13d86c7055e) (w 0xa7408140f38446 0xabc0c1826703ea 0xb8445e427b8446 0x2e4121827a853b)) (q (w 0x139c25d81b88487 0x1ba432282d1067e 0x125213dc45f1002 0x139c0dc82e1896a) (w 0xcc32a827b0cae 0x51c08181890f4e 0xf6c12187710b3a 0x90e05c82230736))) (q (q (w 0x90c13581890011 0x3cc14e80b90192 0x22fa079c2230dfa 0x169c0c1818b09b2) (w 0x57c111824710b6 0x1b740dc42438d8e 0x41c0c480330512 0x88c36382470486)) (q (w 0x40c04286948487 0xf6c0798243010a 0xc07b80d284f7 0xed4121827b010a) (w 0x1efc00440f781e6 0x16740ad8463038e 0x1b9416383350ee2 0x1e0c0fc826b0312))))) (q (q (q (q (w 0x88c07980f71166 0x3de41c81b881e7 0xde40e38217116e 0x1a1c2d284eb03fe) (w 0x9ac11484dd04da 0x131c22e877883f3 0x9dc07986328487 0x9ee255849081e7)) (q (w 0xeec14ec7870d11 0x8440dd42c78736 0x118e3fd881a866b 0x1da214ec29d0771) (w 0x1a4a25dc39b1132 0x13fa26cc5750d5e 0x126c2e145a78eee 0x1c440f284f109e6))) (q (q (w 0x93414b82af0b4e 0x3cc31e45c3817e 0x170c2cb832881e7 0xe6c16b86530dd6) (w 0x191405f824d052e 0x195c255867e8b87 0xa5c1238225038e 0x131c22e845f0b4e)) (q (w 0x1da42d985d508da 0x2fc1cd82d70ca6 0x170c0a3815b0c8a 0x17400445c3907a) (w 0x76400586958376 0x7942a381c702ae 0x126423686cf068e 0x131c27884f30936)))) (q (q (q (w 0x89411385a70e22 0x6641268249052e 0xe6c3b485b30baa 0xb5c29685970652) (w 0x1a56456869483cb 0x169c14b8245044a 0x6ec10c860a8dfb 0x2841c4870b0236)) (q (w 0x126c2a38157001e 0x11a416a846d068e 0x30c37e84c709e2 0x17540cc81e5016a) (w 0xca41cd87690b66 0x3e16b852d0b2e 0x131c2d382a70c41 0x1754007814708da))) (q (q (w 0xb5c32987690b66 0x20f42e186450736 0x1a540338334801f 0x92415782ad044e) (w 0x1952033c0bf049a 0x3c033811b82c2 0x20ac3d782b480cf 0x11da0abc65502c2)) (q (w 0x216432b41e58cb6 0x2402e88b9036e 0x16b437a82430c8a 0x2d406186550772) (w 0x19c1cd8157012a 0x1b6c007811b001e 0x17628286f2801f 0x196a033c0a5058d)))))) (q (q (q (q (q (w 0x46e23c8477004a 0x1b02007c00f0c39 0x55e123824d044a 0xa408a4243855e) (w 0xad61cd871e8053 0x17432980f301ce 0xeda007c633001e 0x9f4007405d8bea)) (q (w 0x1da435088a0801f 0x180c27d40f38736 0xedc02e86f1098e 0x45202ec49905ba) (w 0x3c31942138426 0x1284172847a801f 0xb7620784ec858f 0x1a1c1bc88ad01ed))) (q (q (w 0x62c42888b50452 0x7e60c581f881ef 0xcd60b182eb08f5 0x24a234c68b0461) (w 0xca41a3446d812a 0x1bac27888690b2e 0x17416b85a701e6 0x1c7c32940f38736)) (q (w 0x3cc32a44ed8736 0x3ce150863d0126 0x13b628280d509d9 0x1b3c0e781ef0f75) (w 0x176c0fc83290cae 0x13cc375849b0b2e 0xb5c38884c709e2 0xe6c02e83db0b4e)))) (q (q (q (w 0x17436d864480bb 0xa8432986550502 0x11b408f405d801e 0xa84322840f00de) (w 0x194c00780f30502 0x176276850500ba 0x174079c3e7001d 0x73e3d3800880bb)) (q (w 0x1c7a057c6e3015d 0xf7a194c39b01aa 0x3dc32b830106de 0x9dc1cd83db0c8a) (w 0xca624583290db6 0x1bac1dc80170579 0x3a407686af0cfa 0x10e4222871f0b8e))) (q (q (w 0xed419484110646 0xa84232839b07b6 0x141402e848b0f8e 0x209431e4017801e) (w 0x5c412b405d8736 0x5c02e848a857b 0xca61608690802f 0x1d4a1c8c39105e9)) (q (w 0x79a057c21d015e 0x16bc165446d8a1a 0x13b6140883c8917 0x3ca2a3c01702f1) (w 0x102c22c40f389da 0x1a5c3a785a088b3 0x17415b861889db 0x3cc00781fb002e))))) (q (q (q (q (w 0xcdc0dc400f8a8e 0x1cb200bc18b0b4a 0x95202ec309060e 0x83c0e340f38d92) (w 0xc243b2420f842a 0xaec2f7421582fa 0x7e613b81f8856f 0x1d9210ac0f10429)) (q (w 0x1244247817105f6 0xddc1b984568a8f 0x169640a81fc8b2f 0x11e22d3c4a90929) (w 0x8d22d7c2eb02ce 0xc3c2d345c38356 0x17be254834e8b4f 0x13122fac4a91051))) (q (q (w 0x75e42f847703ae 0x13a2262c805038d 0xe6c04544e984f2 0x196e2ee84848c33) (w 0x8ba343c86d0a5d 0x108c1d946918292 0x1d2c14a80918122 0x88c39d44238452)) (q (w 0x1a5e13888b28d2b 0x134a22cc50508b1 0xfd418f44d38742 0xc60a78030863f) (w 0xc2142c0530509 0x2242018c6f50e92 0x155c43380f706f2 0x1b0640c84828d43)))) (q (q (q (w 0x1d92364c6ff0a5d 0x118e0738463099e 0xa2109c04d0425 0x160c33c86770a66) (w 0x14c31140298afe 0x19b633681108c47 0xf62295c52b0a95 0xbcc3ca86e38046)) (q (w 0x1bfe23087188dfb 0x157a0fac1f5038d 0xd3a14cc2990546 0xc0c33742ed85da) (w 0xac1854711808a 0x60628581808057 0x1e5a38fc1750001 0xd141e9831705d2))) (q (q (w 0x22396c4050686 0x136c1d5873b877a 0x1cb41e983d9003a 0x5240d0472d880a) (w 0xf8c21b802a8343 0xe841f0402b87c2 0x143407685cc8e9f 0x1d4e10e888681db)) (q (w 0x1dde08881ab103d 0x11a22aac0a30aa9 0x14c429786df0cee 0x1d7c2d044698222) (w 0x21c22d0c21d01de 0x107a3afc6790cee 0x1aa2041c2210106 0x99c134817101aa))))))) (q (q (q (q (q (q (w 0x107e2e1811684d3 0xcba2e1c29f0146 0xa7c2aa432f8ae6 0x13343604555843a) (w 0x124a2b9c76504ae 0x13c30542bd857a 0x118c26885728d83 0x15ce02984f488c7)) (q (w 0x118a3b2c0e70eed 0x1dde0bb846381ce 0x1de60bb830108c5 0x22aa3cbc08501a1) (w 0xd1a343c2c10d0e 0x1b123dfc3850702 0x200622287fb870a 0xb3214cc2990a0d))) (q (q (w 0xa6440ac2bf0406 0x206620388308533 0x3a62e680e901d9 0xb3a076c049046d) (w 0xf42151c2a3040e 0xe141a345cd8dae 0x20ae458863c9053 0x187a075c0eb1125)) (q (w 0x8cc3dd855b03de 0xbec180882a8467 0xbec1ee82bc8c3f 0x29c04c8514857b) (w 0xcfe173833e87bb 0x1eee1a280370675 0x1792366c6cd0c39 0xadc212851301d6)))) (q (q (q (w 0xe3c1a740eb8576 0x12c16d45e5871a 0xb7e1d182de85b7 0x21fa1d1c1af0689) (w 0xa62415c18b04e2 0x14442b048398a26 0x73426886e88ac3 0x1ed2268c14f05ae)) (q (w 0x12a43e146e9819e 0x24292832090a3 0xdc00c834d0832 0xf4419d8345085a) (w 0x11ec26d84b71062 0xb9c37f8719058e 0x11d4250842c8a4b 0x20c41ec84db0752))) (q (q (w 0x12b409b485985ce 0x4de0e08349071e 0x1dfc0ca879104dd 0x8ac04281c10946) (w 0x8c0688169000e 0xb9c27582830a4a 0x2074190419590b2 0xd3420c841d106e)) (q (w 0x21404383d1085a 0x1ac01b80090756 0x12dc250833b068a 0x21e282885905ce) (w 0xd3c190841907d9 0xd041a28373071e 0x3440d78007010a 0x58427586db07a2))))) (q (q (q (q (w 0x1dfc23a847b09b6 0x21641738087066a 0x220c31940878a0a 0xdbc22385cf0a42) (w 0xd1418a837f0ca6 0x2dc08c80090682 0x8c2758241032a 0x254173847b028e)) (q (w 0x21e043850510b2 0x1cfc0cac173111d 0x27405684ff09e6 0x524417857f0cf2) (w 0x8743ad821d0a46 0xb0441785810cfa 0xa0431e86210c52 0x27639082a104f2))) (q (q (w 0xc7203ac35b00e9 0x9ac25483e90f4e 0x1fca056c4910926 0x441df414985ae) (w 0x173c29c80a9022e 0x11ea18ac5c70d5e 0x3f4004433585ce 0x4421f4c0ff06b7)) (q (w 0x1c5a006c115001a 0x1a42223c207054a 0x1ebc3ca42a98552 0x8142ac44ad82ce) (w 0x3e420a8232840b 0x19ac33b86f505aa 0xcbc298852f06d6 0xc0422f866f022a)))) (q (q (q (w 0xb56042810281f3 0x213a20ac27509d5 0xd742c944f384ee 0x1b74387435d8692) (w 0x18bc12382490512 0x11142e2867707ca 0x138c133879106de 0x98427345238fb2)) (q (w 0x19bc311862c84c3 0x99c13a860f06de 0x23406a82fb04c2 0x9860bc824f00fa) (w 0x185c317801f0c4d 0xbec291817904c2 0x1f4046837301aa 0xc741a483790fb2))) (q (q (w 0x102404284050076 0x13442668888811b 0x148e1b182f684c3 0x1212292c2bb0595) (w 0x982182c17d060a 0xc42b642618156 0xc72018c21d0ace 0xa9415b44858b2e)) (q (w 0x26c05485128b27 0x183e1fa83d48b2f 0x2222311c40507a1 0x18be1cd82850f0e) (w 0xf8a274c40d09d1 0xadc16646918992 0x7b40a846db9006 0x1414094415188be)))))) (q (q (q (q (q (w 0x1b7633e889e83db 0x1b7c33e8707110d 0x1b7636f86dc8e0f 0xeda387c4c709fd) (w 0xede357866b0d5a 0x148e20485230f55 0x1ab6319883b0c95 0x8ca38bc27d09d5)) (q (w 0xe1429784330dea 0xcbc08a866f0702 0x2294305432f8602 0xcbc37ac03f009e) (w 0x1874073846302e2 0x100c329863304fa 0xfd432883010caa 0xcbe32584050c8a))) (q (q (w 0x13c0bf852b00ed 0x4f43ed4077808a 0xb408782db02fe 0xdc403b85390b36) (w 0xae40f78543027e 0x1aa43f585c10b7a 0xdbc070867304d2 0xc04197863d0446)) (q (w 0x9f40cc861d08be 0x101432286550c66 0xfd432884030ca6 0x404372402d8c96) (w 0x1254087878f012a 0x15ac2e782fb0a72 0x1de11183890892 0x1254019808d0011)))) (q (q (q (w 0x71c107878f0372 0x7e4201865304fa 0x18cc0c5822307ea 0x164452408d8c7a) (w 0xa240ab80bd0012 0x1dc305808d038a 0x9f432884050c8a 0x20ac0fc80d50316)) (q (w 0x18f41fa836f0c66 0x62c37a84030ca6 0x9f420286450c7a 0x9f445240778c66) (w 0x40632e8114811b 0x832087c0e70ca6 0x19f433c87ef09fa 0x454298852f0cd6))) (q (q (w 0x20441a384730aca 0x194c0878381070a 0x19140cc829701ce 0x16437b410f8ca2) (w 0xa2c082886a827b 0x43c01f81b90c62 0x93c10c813d0012 0x57c30e827d0c16)) (q (w 0x10140b0865502b6 0x43e38b83f50806 0x2402c818d0119 0x57c305810f0da6) (w 0x13c080405984fa 0x1dc07380590712 0x194c328802d0cae 0x101420183f50c8a))))) (q (q (q (q (w 0x5840af815b0e2e 0x1ab430e86330c96 0x1663c68652805b 0x1dfa03bc4030bd9) (w 0xbf4337408d895e 0x173c2dc4101886e 0x18a402984f50a72 0xfd432286510ca6)) (q (w 0x43e30e84050806 0x157400688390001 0x1a1c2bf852f0106 0x20e06f843910da) (w 0xbb432b831910a1 0x138433d841d02ee 0xf54322847100a6 0x7c0de83a710f6))) (q (q (w 0x37c2f880830ca2 0x18a4356861d0c96 0x9d431e82410472 0x1de432240838c66) (w 0x43c041413d8cae 0x13aa041c64b0d5a 0x1ab40168083021e 0x1414431402d8c96)) (q (w 0xb4087c6530107 0xb9c0b6402d8c96 0x55e0f68644827f 0x14a40b6800b00e9) (w 0x80c1438511010e 0xb3c15182cb092e 0x8b409488470d6a 0x181436f85810c52)))) (q (q (q (w 0x1b2c096812b0a42 0xa7c0a382350ade 0x21e30e86210146 0xc341f9833d02d9) (w 0x182c1cb85b90ca2 0x1b742c085c70d6a 0x109c215834f0542 0x18a41168147010e)) (q (w 0xd3a043c0830ca6 0x10ac1f7883706ee 0x45431080d5084e 0x14c29883a70b86) (w 0x7be15086dc838b 0x19143148147038a 0x7ba0e2c61d010e 0x2004225420f828e))) (q (q (w 0x8dc04c80e50a1a 0x14c42e38117022a 0x14c0e28651041e 0x187404386450c52) (w 0x4fa043c0830ca6 0x1b8a09fc3d11042 0xb9c36b41c5804e 0x7140b6813f041f)) (q (w 0x170c0938620827f 0x18741d583a9078e 0x8de150841e824f 0x173409383d3012a) (w 0x7740ef864500a6 0x5b40b4813f0386 0x8b40a38087038a 0x13d2043c61d0c52)))))))) (q (q (q (q (q (q (q (w 0x191402981ef0a62 0x51c1fa86510c3a 0x452093c629080a 0x4fe07387350356) (w 0x21a0b6c4a108e9 0x83c4184087824e 0x6ae42b863c824f 0x18f410e85f10a79)) (q (w 0x97413c81470387 0x13ea043c087038b 0x148433b86050d22 0xe042b541dd8ace) (w 0x1b2408a41df886e 0x83e022817d03df 0x13342ee81eb090d 0xafc12d857701e6))) (q (q (w 0x3ce073817b0b46 0x1a2a0f5c3a70c1d 0x96e29e882d0d7a 0x195c2de84a70cb5) (w 0x187c350867303be 0x724389879b02de 0xae416181e702fe 0x144c2f5854b04b6)) (q (w 0x26405385150a1a 0x191407084690e22 0x1d9c3c9865106de 0x51c0e1824f04ee) (w 0xa8430e8199045a 0x194c44081c282df 0x714043814702de 0x1882016c64b005a)))) (q (q (q (w 0xbc08a4087884e 0xeac03c402f808a 0x83415d856080f3 0x394454820c82df) (w 0x157c0df85130ac6 0x5fe16782cb03d2 0x4e20dfc36f0889 0x1c2a09ac1350d1e)) (q (w 0x109c1e9413987fe 0xeac05e83d28387 0x11840f987c2838b 0x1b3c40187f88393) (w 0x1f741c283810b22 0x173c3f687370896 0x14dc29c867d0b0e 0x11ac24f41f38a62))) (q (q (w 0x147440384f109f6 0x1abc2f183850702 0x79c166420d8cfa 0x112c2e785890e6e) (w 0x19f43f68803041a 0x112c3ee87be841b 0x144c28a820d0b8e 0x1f8c3dc87e901ba)) (q (w 0xad20f9c1f30fce 0xd34216420d81c2 0x1ca41f2425b8692 0x68e07386770346) (w 0x522134c5050d09 0x1d820a4c6010ba6 0x21b42e8407f80fe 0xa7e1ff82f88517))))) (q (q (q (q (w 0x120a15ac00301a1 0x1e72161c45f0bbe 0x24414842db8636 0xc3635788068123) (w 0x1f0c248803d0909 0x1a4a01ec76b08c2 0x1dfa142c2850f0e 0x114286432f8942)) (q (w 0x1a4373433d8096 0xdc618d83ee8693 0x8ae11580fd04d5 0xcfe0308311067d) (w 0x20da1bbc4350d9d 0xad21c4c76d0e3a 0x1f8438f42b5800e 0xe240de43e584b2))) (q (q (w 0xfce1d383f51042 0x1fc220ec3810cbd 0xbd221ac2e907d2 0x2112010c02106ce) (w 0x6b40d784930666 0x7640fa436788c2 0x21cc36341f58512 0x11260af818b04e2)) (q (w 0x35e06b80dd08d9 0x1c22234c3170351 0xec438d446b8762 0x91c131851688db) (w 0x7fc13742638446 0xc720ffc18f0f52 0xde4238c34f0f82 0xebc00384610926)))) (q (q (q (w 0x97c12344838762 0xd3a24fc2230512 0xd9417a84cd8bea 0x198c11f847908ee) (w 0x135c00284610846 0xec404783af0756 0x127c2418490811f 0x2262308089011e)) (q (w 0x9bc1bc80fd08e1 0x13dc00384930922 0x88c04484e1051e 0xd94266408f88c2) (w 0x90408d847908ee 0x98c05e80850cc6 0xa3427b828f011e 0x118404484e10522))) (q (q (w 0x146c0e340898446 0x23e0448461031e 0x9ac0e382411135 0x224111808503fe) (w 0x92a0ffc461011e 0x8fe0b2847703c6 0x7fc11f827b038d 0x88c2308089011e)) (q (w 0x16bc08d87b48113 0x11a4004408f82ce 0x8fc23c80250236 0x224111846102ca) (w 0x124c13a87a68237 0x59611184610322 0x7fe23a84af0e5d 0x59604481650011)))))) (q (q (q (q (q (w 0x11840b28275011d 0x5b41a7408f8446 0xa3c27083a905da 0x123418e803b04de) (w 0x201428d81c70446 0x596254808f08c2 0x7fa0b6c7950011 0x124c0c8816d0fea)) (q (w 0x23c044846102ca 0x240b3816c82cb 0x1184248819102db 0x7fa11fc08f0112) (w 0x23c11f816505ce 0x2240b6408f88c2 0xc6c0d4416588c2 0x2417885ee82db))) (q (q (w 0x46c0e384bf03fe 0x88c249848f031e 0x23c0b681650112 0x12fc262418f88c2) (w 0x59c23c82f1069e 0x224111811b0012 0xc64230816d02ca 0x1ec2044c08f031e)) (q (w 0x109c15a408f81fe 0x46e1d483d507a2 0x6433f84db07a9 0xd041cb84b300e2) (w 0x1b3a0b2c4050676 0xb2c28181e906aa 0x59e39b87ed059e 0x18cc3e886d507ad)))) (q (q (q (w 0x2234367418f8c96 0x39c37082588353 0x75403a41e98736 0x7fe06784ac80eb) (w 0x148a11fc36506b9 0xbf40ef40c7818e 0x96616b83b683bf 0xa2a109c20b0425)) (q (w 0x38c10742638872 0x816102820881c7 0x211c36e84971099 0x826150867d05a2) (w 0x83e073821d0a8d 0x61e0c382710485 0x1184453816103c9 0x90e0e087b283cb))) (q (q (w 0x362138c4f109fd 0x12c02285150f9a 0x39c28040458fbe 0x9ee2b4862c8097) (w 0xb32145c0bb1081 0x165c40185070b26 0x14e42c480430d12 0x12405481128087)) (q (w 0x1f9c269851c8093 0x15e43a385370e9a 0x22740e341138aea 0x154a147c4dd0452) (w 0x40c3de4291809a 0x40e0b580050006 0x13442db84cf0b61 0x986055814f04c2))))) (q (q (q (q (w 0x5e0c580170159 0x3aa056c79b02d5 0x26c01540eb8b46 0x12408881150fd2) (w 0x73a0b5c0e70736 0x30e11180c3016a 0xee41ce839f05b1 0x88c13542d9877e)) (q (w 0x200c0ca878885db 0xbf6029877c832b 0x81c152849b025d 0xa6c10f807a825f) (w 0xa60738028843f 0x19e433b823d04a9 0x9562cb855e847b 0xc661d383891015))) (q (q (w 0x136c36b801b0e31 0xd5615385ca863b 0xd763a385c71119 0xbfe1c082ff0e65) (w 0xde621983a107bd 0x45c08a80dd0f99 0x1f8c1a3851d067a 0x3763ee888d083a)) (q (w 0xe2615381670895 0x38416f800d00b9 0x65a1cec4390ce6 0xdcc1a74197806a) (w 0x118428d436186c2 0x1eb442e824c86e7 0xf5c20282f6873f 0x9cc42942f787a6)))) (q (q (q (w 0x32c34c43a18446 0xd661ac851e875f 0x9b2188c3110675 0xe42136c0350066) (w 0xa3c00b4027804e 0x201413b8179096a 0xb423b401788c2 0xd3a1c8c461051f)) (q (w 0x12fc20843b788da 0x2417982eb069e 0x128c25081c7076e 0x12a440284430722) (w 0x7ec08584610cfe 0xa3a175c0890c66 0x20742778761092e 0x9bc20882b90782))) (q (q (w 0x11a40b687b70076 0xa8422182eb0322 0x18cc0fd810b08c2 0xb4422403b8112) (w 0x22431981fb0076 0x71c251828e8077 0x1184402803b0452 0xee044863303f6)) (q (w 0x5b632584090c39 0x1bac0c8c5c70b71 0x139c257847505a2 0xa84230867f04f2) (w 0x9be30e80890c66 0x1942147c03b0c39 0x5b4137828f07fe 0x7ec016403b8076))))))) (q (q (q (q (q (q (w 0x139425784770c3a 0x224319803b0e02 0x20ca01dc4610cfe 0xec31e416d87f6) (w 0x5e00b87c68077 0x194a137c2f1069d 0x2ac325428f8806 0x8d615082350c3a)) (q (w 0x14dc32285730c39 0x194411a86290ade 0x13dc21142358c66 0x10341fc823485d7) (w 0x21140a386530816 0x75a11ac28f0112 0xf2013c477004e 0xfe422784550962))) (q (q (w 0x97c17541d78a0a 0xacc1bd8493069e 0x4d422b803d090a 0xf6001808908c2) (w 0x14c408b86090c89 0x192c30e80ab0dde 0x18cc14b82b3028a 0x130c1008762826b)) (q (w 0x13bc27b826f0952 0x1e62137c0890c66 0xecc12f834d10ca 0x4d4137881d052a) (w 0x1e3420682d1007a 0x8a442584970042 0x128417a8003000a 0x128c0e3809103ae)))) (q (q (q (w 0x20140448505004e 0xf623083f90816 0x4d627b841b1039 0x10bc3a5828d0265) (w 0xf422881350766 0xbd411480050122 0x128c25081c71096 0xfe42828021004e)) (q (w 0x118440280890816 0x1611a828f0ca6 0x18f400283ad0ca5 0x5c2ab40058076) (w 0x116a002c63d000a 0x7c14140178726 0x1e443cf88128043 0x21bc0004027820e))) (q (q (w 0x3408886670992 0xb7c2e785390a02 0x622285c50cee 0xa8422287070b8d) (w 0x175444a403b8872 0xf62b786f10ada 0x18ca03ec07d07dd 0x96435b4133803e)) (q (w 0xe9404281ce826b 0x88c25a81f50dda 0x1872042c6971056 0x18a432a864504c2) (w 0x1dac27481790c96 0x218c002872f0c66 0x73e329863d0a0a 0x1d020ebc5050ed5))))) (q (q (q (q (w 0x8ba114c6010ba6 0x8d60a782a1007a 0xdc38281190505 0x4660bc863c806f) (w 0x5e615087070a61 0x14c27c802f0301 0x161406b882c805f 0x5e43f4802f0e92)) (q (w 0x111c20f8099014e 0x4a432080d780a6 0x162c15081fb0c8e 0x1423e86270c9a) (w 0x18f439786330232 0x18fc0a780d68303 0xa840fd86490c4a 0x11f40c083f507f6))) (q (q (w 0x18cc2728119000a 0x13fa06bc63d0e5e 0x221c26584cf0452 0xa8430982d7007a) (w 0x153430b814f07f6 0x1406b860d0c36 0x139c13c84e50232 0xf631e872f0c66)) (q (w 0x14306803b0c35 0x4643978633039e 0xf431e84e704f2 0x19140bc87e88077) (w 0x18a432a864b0252 0x1cbc319800503f6 0xf407081190c7a 0x334081403b8076)))) (q (q (q (w 0x17d436c403d8446 0x35e1d7882709b6 0x4ca081c1d30c79 0x23c004411983f6) (w 0x62c11582230892 0xba047c63d04ee 0xbe0a785310a9e 0xc4c16d843502c9)) (q (w 0x101442b803b039e 0x59631e879304ee 0x4c40c0c4db0e75 0xc4c0b286b90f46) (w 0x4c631e83e9000a 0x464319808f0c51 0xf6c0e7800503f6 0x14c0a78236811f))) (q (q (w 0x202c3148633012a 0x1d9c1d387c704ea 0x4c4322808f0c96 0x4c600286550c7a) (w 0x73c38385c7037d 0x1f1c31480050caa 0x13ac13a86330542 0x1112098c1310c7a)) (q (w 0x14c42e381110276 0xa8405187070b02 0x1c1c040802e8277 0x14c0bc8115083e) (w 0x4ec31080d70c8a 0x1f1c0058629029e 0x11f40fd864b0262 0xa840028655039e)))))) (q (q (q (q (q (w 0xbe31e84150c66 0x18f401787010c39 0x1da43578190805f 0x192c32886450736) (w 0x73c12e8103081e 0xbc27180050caa 0x1fb444540818076 0x14e430182cd0f72)) (q (w 0x1bc406d80e50b12 0x25434985090b6e 0xe6c33187bd0572 0x2b206bc1fb0c66) (w 0x35c06a8509012a 0x23c1cd86330446 0x1431e81fb0232 0x6640e7802f09c6))) (q (q (w 0x2b601d80810c3a 0xf341e583c3031d 0x8b401e86c7004e 0x204271863d000a) (w 0x192c1fa802d0332 0x9e017803b015a 0x9c319817909e9 0xfd4322865100a6)) (q (w 0x1954056864b080a 0x20430e802f000a 0xcc3cd8072800b 0x6cc27980f70432) (w 0x192c016840507ea 0x62c040802f09c6 0x18f401d80050c52 0xcdc0c388ba804f)))) (q (q (q (w 0x1f140dc861905aa 0x7e4224808506de 0x23c20886330ca2 0x62c01383b503f6) (w 0x20430e80050c52 0x18f401d802f09c6 0x2094002c1cf0886 0xbe32880278736)) (q (w 0x194201dc39b1049 0x1fec050400f801e 0x143428286530002 0x1654054809b0606) (w 0xe6c32a85e90c5e 0x6322805301ce 0x11dc048868310f1 0x12bc0e382af08ea))) (q (q (w 0x22ec230851b0956 0x40e483b5012a 0x13ac13f861d09ca 0x19440078629045a) (w 0x18a43228285000a 0x18740028651001e 0x1392000c4eb04fe 0xc2a01ec1c9011a)) (q (w 0x206c1b682bd0442 0x19dc0d188970092 0xeec2db85ad0a72 0x39c1cd847d09b2) (w 0x1ce25983428093 0x1e640fe8081806a 0x2162308005049e 0xec409281050a2d))))) (q (w 0xc5c1878009069e 0x18840248095010a 0xf416882e500ce 0x93c23081c90b5e) (w 0x14328800f0c52 0x13ac13f861d09ca 0x1ec0010646 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523368657234492301397),(2,1892406),(6,153933305790469),(7,14362681429),(11,77379554481080115515359377),(15,8412530502476195242009),(16,4624847482459440030436555273609241),(19,127000103280725),(20,1445703312832929799),(21,56826565865771390820551685318968942596),(22,1351764),(23,127007955099733),(24,93393320049403090404974596),(27,64382642531886337851826313),(28,8523427204579471048872),(29,53332153114679),(30,8523427205130099269717),(33,130869430089590291478945817),(34,15090697706924220538905),(35,12101455965657785245703),(37,3579091736498885025817),(43,21762140573662811898560516),(44,1507424),(46,31133160660864922755940356),(49,65288783476248604302254213),(57,9482702932958397382792),(58,1207024624592855044),(59,15101239480),(60,972894630655205523),(61,279256165937201174),(62,69823436044574057179562081),(63,486422848643457046),(64,77682302426795191360086151),(65,1843413),(67,121510733455388),(68,127008962437301),(69,436900846606368788),(73,46733271146516),(75,1823973793681547270),(78,12416417945),(87,382851051994652701),(89,10920936384940078211079),(97,7342632904285299613845),(99,68916630976875148285780100),(108,1261038133911388179),(110,12987768889119206875161),(113,3800358072196891090951),(116,14648255077280830267396),(117,6287802019076571733857219320627204),(118,1261037035473543173),(121,31133049903827740552192025),(122,118207768879236),(124,31133566489232892011659272),(128,29319661214948087363190792),(131,104465887043719),(135,1744992),(137,93997709109200209723072537),(141,66196658576715274691739783),(142,7969822190145161560199),(144,436900846740406294),(147,567041827846181653771925487748),(148,17181614281),(151,6778363945),(153,8412152194057900466201),(154,30528956037004785900658724),(155,1035940627727360165),(156,14429888665),(158,8486403041664314974233),(159,26296350433634148675690504),(164,14056905429558061867081),(165,1333121018059104264),(168,1612464595372122159),(169,1387164214124494893),(171,15101239368),(179,14020966697383477493820),(181,6937277361702058558327147574140953),(182,1040449724913057928),(183,19042611021480191014010896),(191,53174799121505360246841867837464788996),(192,1040447522198331524),(200,27918082135),(202,67132017561137709665477706222164656132),(203,1035927981531652233),(206,3800484190580992712745),(208,89462466222551896017911816),(209,124830114288837714772418585),(211,14906302308935608352776),(212,871539107428798622461191372844),(213,14295441462),(222,120960709206164),(225,8080646798916378140820),(226,990910679572979859),(228,15973802213),(230,30528992813381748808515604),(232,229251731570733),(233,14429905049),(235,1843401),(237,1153052361793077452),(238,1391671664324427798),(239,436896997912944662),(242,69823915646403678127333508),(243,26575626284),(244,26297272838396777641328665),(245,118211795779732),(246,15101239497),(247,2029367048981818032136),(248,954875284611965065),(249,436895897998401561),(250,12819341489),(253,5704687641),(254,8523413684433464918150),(255,1031441425005715589),(258,27203819665191654587318321),(260,229263542886453),(262,53332153114649),(263,589329282504243935254789136409),(265,279245718563242001),(266,3800421137435417001991),(271,34088820334614),(281,886396201694835028218805321801),(282,3726625148993387511849),(285,68916741666351189388239046),(286,15237402456538739040278),(287,1035940627458949294),(289,12685009052),(296,21475287088),(297,1396149973305188390),(298,25691813696313194063241222),(301,123160135065756),(302,14295695513),(305,436896996771946521),(308,1843353),(310,855785096552194183),(312,25502113852),(317,1013419877589385268),(322,26297272851903727293112340),(325,990910679572783251),(328,1771072099553237975057),(329,3691421734),(332,1819630175009447965),(334,3210116319877456404500),(335,14429790361),(337,175924880678941),(340,1387137825644060713),(343,103915996954781),(344,12685050031),(345,12685050012),(346,810733705035423879),(347,222105577119788),(350,767592648161374726387134816306),(353,255046176163273530137538510873),(354,1564854),(355,125907840344228),(356,114851937815019989032730644),(364,12544168818976674185222),(366,140750978744473),(368,1157552111116230822),(374,828762948898177174),(379,68916889244808478203216004),(380,14496899225),(382,3579091728799551922196),(383,463924093235306564),(386,13208364209364797939719),(389,30830486416546749686530052),(390,1878056576058302537),(392,7969930302377963323527),(394,194069506760709),(396,68916963045298321307009156),(398,567040921078029975302104744073),(399,8486502191235465855176),(402,1396163716931960851),(404,423386199433338933),(405,12080291865),(407,127008962617540),(408,3579091732649990455304),(410,1062975420436652196),(414,1787969185918369801),(415,69218862422775455957721223),(419,224306412503116),(420,110511187443849),(426,53331683049501),(428,4021840607618468773892),(429,968374535333134468),(430,454916894383251529),(432,130306759336135),(433,972894631594926228),(435,8523427196881815806089),(439,14362091615),(440,8523368657784918950023),(441,127008962420909),(443,29319956358351318570876972),(444,53332421566534),(446,972888033719361671),(452,114860940812422876234367005),(462,846835615479039309905115316249),(463,69219010019235597269770404),(464,959367338091905177),(465,65289669010055928265121957),(470,1843416),(478,127008760733831),(494,1842001386330562566),(495,436900846740586566),(498,421964093133565020859523375423252401922052),(499,10201243701),(501,990910129817165977),(505,122060556394709),(507,8449626707038980866180),(510,1040449724912705683),(512,1031448024021803144),(522,14497013941),(526,193520556695625),(530,217707194990636),(556,123709957939360),(561,3800421130838347137049),(565,1017935026518900883),(567,30239120105480),(569,270242367599198216),(581,279256163923689480),(605,3800484190580992712726),(606,833265998501306502),(607,1017933926738911410),(617,188022595969049),(618,1022421581635739802),(628,140752589349017),(630,391859901523484722),(640,436900846740586518),(643,1819630175345106985),(644,382851049981132820),(645,216055242866692),(646,218254266122244),(647,12101392913613734617113),(649,222652312633348),(652,13490380953),(654,217709342736460),(656,3547445),(658,175925887459383),(662,15385413319317783224388),(665,3449113),(667,3514649),(668,3547417),(669,3416349),(670,34088417640484),(671,3547421),(672,1843415),(675,589329282504243935254789111830),(676,1860040527677186103),(680,29319144566484843733590024),(682,247727118509875222),(684,3320778767723590647824),(685,216060075294796),(686,1261038134985170951),(693,3579091736498750930966),(696,123160269398222),(697,1261055729318830105),(701,3547447),(702,8449581680390435315848),(708,3547457),(710,59380138115132),(711,27203967239144242988359686),(712,222657145061452),(715,1824004580007124998),(716,11363577185613537116185),(717,3481929),(718,1031427681043259561),(719,1040449725181534344),(720,423386198426705973),(722,591805162583386717836973244550),(723,127007486189734),(724,1040453574143418569),(727,1031448572972146821),(730,46732935602201),(732,23623114839),(735,8449599696438547423365),(740,79171347423305),(746,3481957),(748,828762948695810071),(752,2941237),(754,14631444681),(756,125357748035653),(759,131407143452876),(761,170430141227061),(763,7859141737249454235781),(764,109963377180735),(765,13135108655076874821673),(766,436900846740488214),(767,14295572633),(771,17181614233),(778,1040455773166313607),(780,436900846740611092),(785,990909030104375492),(789,53332153090118),(792,1040433780048076967),(812,21475328055),(816,436900842579345428),(818,6936804533563372576901),(820,1711554781082427469),(822,3468379737509561810964),(823,3468379737509561810952),(824,3800466176181677662233),(826,1711554781082320956),(827,3383639),(828,3383607),(829,2287643984011888607240),(830,3416445),(831,130857387704417),(832,549494686386733133),(837,1540282755446104086),(838,959353042293014660),(841,186922815889428),(842,1031424932129742981),(845,7969952822025367494789),(846,1387137825643929625),(847,119302649348120),(849,229253879136276),(850,53332622860348),(851,549468294953074717),(853,391846156621488148),(855,3416405),(856,170427993604121),(857,3514721),(858,175925887311889),(861,3449173),(863,3210012724991399206937),(864,79169736351753),(865,7969952819276588228756),(866,1783478785128718412),(867,100617461989524),(870,81919253839896),(871,3320765255823988736044),(872,846777897163399315),(875,8449559153044570308740),(876,121510330744989),(877,14906410395327604817961),(878,229252201357348),(879,3416373),(884,8449568153646822473861),(885,229253879201852),(888,3514709),(889,17181352105),(892,131407076188334),(893,8228220751506054955156),(894,8449626720235536687237),(895,1040457422299799716),(897,3121509),(899,1878056573977665577),(901,14496997529),(902,14429659188),(903,25502179388),(906,270242367599198228),(907,14496997545),(912,12416393268),(913,972877587151126680),(914,21475229725),(915,2693503884329522348057),(917,436893149219553288),(918,8523386671083783004308),(919,17181368501),(920,67076719624252),(923,25503989805),(924,828762948898160788),(925,1040455768535539844),(926,229252201357332),(927,1396149973036736550),(928,13134536697924198768681),(929,147890354372684),(930,9482657902458339401864),(931,229254953082957),(932,3481897),(934,3514711),(935,1540282755714834454),(936,32989040230422),(937,11363649245956488470569),(938,180871340654600),(939,194067829268500),(940,846776246755033139),(941,279256165802983444),(942,17181630677),(943,227055661408311),(946,3210003715043230949396),(947,14430150840),(951,129757876101284),(952,103366375415972),(953,12416524340),(954,1787959290313760772),(955,3800421130838347161625),(957,1711554781082255380),(959,129757876101316),(960,436893145997934600),(961,104465887043734),(962,11437445230550092947481),(965,15101255864),(969,14295834808),(971,6641530511650326749316),(972,127008962560166),(976,972895730300788883),(978,15101141176),(981,959382182505652377),(983,1022418282630906004),(989,972891882211803271),(990,828762948898046100),(992,125909249663177),(996,14430052536),(997,170430141227046),(999,990909029500002437),(1001,12544240880419002884121),(1002,382843353399721992),(1003,382843353668198408),(1006,23623114843),(1008,1396149973036507155),(1009,153937332346899),(1010,382840056878145556),(1012,1261048030589820950),(1014,3113019),(1016,1040449725718405270),(1017,1603340847884836932),(1019,2621499),(1022,4021840617514677665836),(1023,1040449725382860996),(1025,222105241526313),(1028,1153051262080065712),(1029,68916741670855888258367620),(1030,8412688192242479177875),(1031,1531279404348022804),(1032,53332421566486),(1034,175925551816745),(1035,154487088627780),(1036,8449568167941815607444),(1037,12617964804669589348377),(1038,1126026915805282482),(1039,1387141674270367764),(1041,229253879316548),(1044,15052980062794308763721),(1046,21475344437),(1048,8449581680390569533588),(1050,972895731106570390),(1051,122060220833942),(1053,14295670937),(1054,15101001881),(1055,972891332455989384),(1057,1031441426146336915),(1058,127008962543780),(1059,25502253109),(1060,13134545706772720951337),(1066,7969880750134456926341),(1067,14295687321),(1072,6287802009404685512048074960191492),(1073,17181712597),(1082,972888033585143944),(1083,950360688592978068),(1085,1031442526463664276),(1086,193520556646417),(1090,186922815889476),(1091,11363649245956354228265),(1093,2140043011473245519876),(1094,193520556679241),(1105,1603338098971279396),(1107,1040457421158785193),(1110,12483698857),(1111,837762450564874376),(1117,85772108210197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753252,get4 s2753252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19f42e087ed0085 0x194400280438b76 0x123a024c00f0c52 0xbec0fe84930102) (w 0x1412780491036 0x1394328800f0736 0x5ac16888168093 0x141425986530676)) (q (w 0x18a41cd800508fa 0x69a033c651001e 0x15243a4802b0b22 0x14d4054809b0e8e) (w 0x10cc28485310a5e 0x5c4282865302d6 0xf841b68067092a 0x3c314839b08fa))) (q (q (w 0xc8c002865101ce 0x18a4002804305f6 0x19542728651001e 0x401e804908ba) (w 0x6275827f0c3a 0x401ec04307c5 0x13ac13f861d01ce 0x18a4328839b000a)) (q (w 0x17bc0e44001801e 0x12616885e9065e 0x3c314839b0079 0xf6002865101ce) (w 0x1cdc22586690d9d 0x19f42e782bf0576 0x5d4014867b0d5e 0xc2c01585310a72)))) (q (q (q (w 0xdb4054809b02d6 0x12c28488110086 0x11f4191840b0ca6 0x39c00786290736) (w 0x652015c0050ca2 0x1cdc054809b0b2e 0x19f418182850fda 0x161c29a87490a62)) (q (w 0x1407381150a6e 0x1914007862900a6 0x401e802b0ca2 0x10340138652801f) (w 0x1944000800f0c3a 0x41f386328003 0x159c33c85f28003 0x9e17a83f6801f))) (q (q (w 0x401782690ca5 0x87411a86448003 0x1d54196402b800a 0x9c00181fd05f6) (w 0x211423b82d106ca 0x2ac0298599028e 0x8b432283b5049e 0x195423080050332)) (q (w 0x12bc23b40278056 0xa841178147005f 0x430e83ff09ca 0x7242308005043a) (w 0x9e013802b0caa 0x1dfc15082d10ce9 0x18741ff84e5095e 0x19540fd80010392))))) (q (q (q (q (w 0x18142b786f10056 0x1962013c0270a42 0x16d4002402b8b02 0x18a4000829f0c3a) (w 0x1dfc2f44027804e 0xa7c30e403d85a2 0x12e2a080008087 0x9c31981390001)) (q (w 0x18740f9864480cf 0x206025865300ce 0x2540dc803f0fa9 0x137424a8247096a) (w 0x240c686150636 0xaa042c6650da2 0x404282970dd6 0x9f4033861d000a))) (q (q (w 0x18a401386330de6 0x229c2f4402b8102 0x204314802b05a2 0x1d12015c0270c66) (w 0x1bcc0f288a7003a 0x12bc0e4408188c2 0x12425f81c6810b 0x21427382390956)) (q (w 0xb4401e884503c2 0x20431480530fae 0x41da84610392 0x188432280270c66) (w 0x9e033861d0056 0xe0415382710711 0x16242e386030896 0x1f4c2db86af0de2)))) (q (q (q (w 0xac31080270caa 0x12c32980670c3a 0x1c5c19540278c8a 0x10c000802707f6) (w 0x42c010402b8002 0x14f2010c629049e 0x18cc10e814f0582 0x194c010861d04fe)) (q (w 0xac31487c90096 0x9c1ed80050caa 0xd9c03940218002 0x72427284eb0072) (w 0x9c1fd83130042 0x6002824f0002 0x63430a84d5115d 0x1e843ad8009052e))) (q (q (w 0x108416081bd012a 0xdd41a782c50832 0x5b42cf834305d2 0x18cc002821d049e) (w 0x16a401684050e2e 0x8618980010c96 0x12543d0837b0df5 0x18403581ad0012)) (q (w 0x16a41d383130042 0x432584050f26 0x187416086be8043 0x17fc01086510542) (w 0x192c20287170c66 0xa0a010c0050002 0x93c0e283d3016e 0x3c32840278756)))))) (q (q (q (q (q (w 0x53c15083fd045e 0x93c3198283043a 0x82c239400f8c52 0x78c252402b809a) (w 0x11ac24484c08073 0xf61a1830f069e 0xe5c073802b0c15 0x10e2298653003e)) (q (w 0xa404b82b70479 0x1c9409787150afe 0xd3c07384270c42 0xc4c18782010ca2) (w 0x10c1a1803d05f6 0x92c1b182970072 0x1c2c11380bd0c3a 0x18a401383ab001e))) (q (q (w 0xb437f86550042 0x192c0948793080a 0xb82007c0050002 0x10dc1c44029897a) (w 0x19f42c385cf088a 0x188429885370a72 0xabc20980e7022a 0x194c25585ef003e)) (q (w 0xe401483ad0982 0x18741b183390666 0x93c38580bd00f2 0x3c01f83ab000e) (w 0x1e4c20280210c52 0xb437f8129000a 0xd3a014c0010c96 0x64c213842b0b4e)))) (q (q (q (w 0x93c01482b10566 0x10140108027000e 0x14000864b0f26 0x89c05e824a800f) (w 0x1b7c2c086b4804f 0xa8403688870c16 0x19543c9824f0506 0x3c01086290dfe)) (q (w 0x1c0138633043a 0x14000864b005a 0x19402d8008800f 0x8740a781cc801f) (w 0x101418b837c804f 0x21d2014c0010c96 0x1014014800905d2 0xa600380010c96))) (q (q (w 0x1f3c1ec80cf0505 0xdfc1aa86528073 0x1b643108453007b 0xc5c18780090072) (w 0x182c10583450682 0xf404340438c52 0x126229838d069e 0xb8c314860b0416)) (q (w 0xba400483170686 0x1e4c01080290086 0x1c002824f0252 0x12e000864b080a) (w 0xf4c06080cd0505 0xd3c01e83a90c42 0x18a4305820b071a 0x2418b834305c6))))) (q (q (q (q (w 0x84014804305d2 0x1412781290f26 0x43258405000e 0x192c20283ad0096) (w 0xe40c040298002 0x1e4c002824f0c46 0xd7c0244039880a 0x192c09483390072)) (q (w 0x3c305820b0002 0x8431480070052 0x92c14b802a8073 0x187414180e70057) (w 0x241ea806909be 0xcec3288317006e 0xb4002824f0ffe 0x432584050f26))) (q (q (w 0x3c30580210c52 0xde01c80070052 0x18a401683cf0055 0x1e4c010824f0506) (w 0x3c30583bd09ba 0xcc3f8865101ce 0xba4004805f0c3a 0x1c000864b006e)) (q (w 0x1c92015c0050052 0x43431085370b0e 0xac3968095019a 0xa0c3f8865101ce) (w 0x2402f80330c3a 0x82c01c803705d2 0xa401f800f0c16 0x1e4c0108629000e)))) (q (q (q (w 0x43258005049e 0x105c14386ce800f 0xb2c101844b06d6 0xa9c39284450256) (w 0x161c2e782a3111a 0x14c429b85390a76 0x1b343108053022e 0x4325822d019a)) (q (w 0x25432980070c8a 0x93c0858722801f 0x1a9a010c0050332 0x8740a78027098e) (w 0xbc2724027800a 0x9c32a84610392 0x8430e80c10c42 0x192c016800f0c66))) (q (q (w 0x6d2007c0950002 0x39c100865100fa 0x444167803f01aa 0x1b7c29b8581022e) (w 0xb4150881f0ade 0x187438b8633000a 0x86000864b0bfe 0xf341e3800f0c52)) (q (w 0xb44000864b012a 0xef40da400f8ca6 0x17bc1778009031a 0xea4319820f096a) (w 0x13941cc84db0756 0x194401683d30e2e 0x17fc30e800f037a 0x9e00280010c96))))))) (q (q (q (q (q (q (w 0x80410c86c108e5 0xfc0b881ee8053 0xa4015c1bb0366 0x1874073821d0542) (w 0x7600e873a805f 0x6dc0dd81d90c61 0x9341128227003a 0xbc31987af0492)) (q (w 0x1914016800509c6 0x432585ff000e 0x39c1508028803b 0x2640e5817e806f) (w 0x207c117800d059e 0x19e436f85370afe 0x1ec15d85750af2 0xe610e80e70542))) (q (q (w 0x14e40e585cf0351 0xfc08a8473027e 0xe412b8171036a 0x1ec15f82bb006e) (w 0x18cc10e82a11022 0x77c013801d0de6 0x18a42ff861d01ce 0x6f43288005005a)) (q (w 0x194c000864b001e 0x95a00ec0070c8a 0x4fc23986790336 0x39c08a82a10a5e) (w 0x18cc10e861d00a6 0xd442f78546804f 0xf600282070d9e 0x5c417d87990ca9)))) (q (q (q (w 0x1b7c12b83e3110e 0x15fc2c086790cee 0xafc15d803d059e 0x19140ef807b1022) (w 0xa84002821d000e 0xe64319800501de 0x10241e983a909b6 0x6f4328801d004e)) (q (w 0x1400386450ca6 0x9e000864b001e 0x102413f887707a5 0x141c1a88590807b) (w 0x19fc40882970bde 0x137c26d83a90496 0x14dc2c3810107a6 0x1c3228053022a))) (q (q (w 0xb401e861d01ce 0x432581bd0ca2 0xa5c3ac4043800a 0x16442878507057a) (w 0x19e416885ef06a2 0x14dc2c385350b36 0x14c08a852f0346 0x13dc40e404981ce)) (q (w 0xbdc1b981c7044a 0x12ac00180490696 0x664127867f0b4a 0x1c32280530202) (w 0xb401e861d01ce 0xf040de8651000a 0x10e000864b0086 0xa5c283888d0b21))))) (q (q (q (q (w 0x40402184dd0496 0x14e42e785370b0e 0x1c3228053022a 0xb401e861d01ce) (w 0x432581bd0ca2 0x10cc3a74043800a 0x45429786770086 0xf430e805301ce)) (q (w 0x6f4328801d004e 0x192c0028653001e 0x1c3228001005a 0x3e000864b0106) (w 0x125c263876f0bf5 0x1754302850309fe 0xa84118856d0a42 0xafc3f0401d843a))) (q (q (w 0x1fb402386cf0a1a 0x52c00584330d8a 0x14c32a880b003e 0x21423b40278c8a) (w 0xe14013803d88c2 0x166c2e7844b0702 0x14e433e86790e92 0x45c298852f0a6a)) (q (w 0x9fc30e805305fa 0x84314801d0c66 0xeb427284eb0ca6 0x1c322802d000a) (w 0xf3c1e283c905a2 0x76000864b001e 0x86000802d0079 0x161c14c82b707c9)))) (q (q (q (w 0x14bc29b85910cf2 0x1cac3f48811070a 0x7c09780e70202 0x18cc13f861d00a6) (w 0x1c3c3a0401f8caa 0x15b429085d50c0a 0x7c10e82a1110e 0xadc03d401f8caa)) (q (w 0x13c428e85910eea 0x211c27f849b0932 0x5ba013c2a1043a 0xb3c0a9887d057e) (w 0x162429086b3105a 0xda401386050c06 0x87415086210db2 0x1c5c30e86330146))) (q (q (w 0x2c00f86290bfe 0x194c01086551016 0x141d684e509d6 0xf2416880070c8a) (w 0x192c00783cf078a 0xf42005c01d0002 0x1c9a007c3a707ea 0x1b3c15b880302e6)) (q (w 0x20443f6888d0b22 0x14e433e85cf025e 0x77c32a87e90a62 0x9a00ec64501ce) (w 0x4fc29881550cfa 0x5c40da803f022a 0xe4150803704ae 0x1bcc00fc633043a)))))) (q (q (q (q (q (w 0x2c42286550c52 0x187407381df005a 0x1c32280050c0e 0x1d7432888630ca6) (w 0x187400e80010c96 0x218c30386510ca6 0x1c32580050eba 0x4016800b108a)) (q (w 0x3d41b880088043 0x9e1d380b7018a 0xe9c1b880d50cc1 0x11343298431012a) (w 0x9c30e8021001e 0x192c1fa800b03d6 0x148434e40378002 0x188410e84450b9e))) (q (q (w 0x2440680bb0c66 0x10c42268653006e 0x211400380050632 0x18740078021005a) (w 0xfd400581eb004e 0x1d5a01bc0010c96 0x113432984450556 0x155201cc8370862)) (q (w 0x1884002803901aa 0xdc06786330196 0x2541fa80270c3a 0x84005800f03d6) (w 0x7a007c0010c96 0x211432a81990e2e 0x77c000802d0016 0x1c322800501ce)))) (q (q (q (w 0x3c32883ad0ca6 0x7600e8628803f 0x2c4228005003e 0xeb43298001005a) (w 0x7e003800f0ca2 0x53c117875f0acd 0x18cc1508629043a 0xbe4328825d04fe)) (q (w 0x3c1d686530c96 0x2c01688450caa 0x7c30e80050002 0x194c00e861c803f) (w 0x7c20480050806 0x3c328864b000e 0x4016800b108a 0x894456802a8017))) (q (q (w 0x6340d9401d8436 0xa5c05e80090052 0x7412282490bee 0x1c322802f0c66) (w 0x39c01084e3005a 0x192c00f84090c3a 0x1400786510002 0xaec10f40018016)) (q (w 0x3c400a8512800b 0x8bc1188153056e 0x148439f8257064a 0x163a003c21d0af6) (w 0x1aac21e843f0606 0x2e10e832909da 0x2c2ba82d31045 0x70a005c39b0be6))))) (q (q (q (q (w 0x51400b400f8752 0x5e35782d8802b 0x202200ec431106d 0x1be40fb81c1094a) (w 0x7e1ca823b03b6 0xe3c17283a3058d 0x5621480148043 0x9e0bd817d04a9)) (q (w 0x14c2014c27102cd 0x18ca015c2a10e7a 0xa84049402f817e 0xe63c18632806f) (w 0xf7a01ec2270c65 0xac08b403f8d4a 0x11e27887308087 0x12624c83870b19))) (q (q (w 0x12e2db86050ef5 0x136025853f0259 0x18ca02dc15b0c65 0x924319405f848a) (w 0x19e123863280cb 0x18ca034c2750c65 0x8b4068406d849a 0x1f6064863280e7)) (q (w 0x18ca040c0b90c65 0x2f43194085816a 0x2360678632810f 0x18ca047c2410c65) (w 0x9cc319409182be 0x25e11186328127 0x18ca04dc2250c65 0x58431940a1855a)))) (q (q (q (w 0x2ae11681688153 0x18ca056c7710c65 0x1b1c31940b5855e 0x2e63978632816f) (w 0x18ca05dc7bd0c65 0x41c31940bd8d36 0x31611686d6817f 0x18ca064c7390c65)) (q (w 0x20ec31940cb87d6 0x18e0318632819b 0x18ca067c6950c65 0x16bc31940d18b3a) (w 0x3be0ff863281af 0x18ca078c22d0f2d 0x1eac31940c7818e 0x1e603c863281eb))) (q (q (w 0xad207bc22d0235 0x1ba43194101845a 0x22604486328207 0xc72082c2ed0c65) (w 0x21dc3194107845a 0x30e0618632821b 0x18ca08cc3a10c65 0xe7c319411b882a)) (q (w 0x49e1168126824b 0xb22098c52d0c65 0x11d209cc7f30e06 0xd1209dc34106c2) (w 0x44424413f8bca 0x17544514011834a 0xa8410486ea828b 0x3060608818828f)))))))) (q (q (q (q (q (q (q (w 0x210c1a484070af9 0x5561af842c8297 0x136c20382e70275 0x52c42183490752) (w 0x30404e84ea8277 0x4a204ec4070276 0x6bc27540c1896e 0x6403880c1066a)) (q (w 0xe5c21683a91062 0xd0419d835f072a 0x20c2038c09d05ce 0xb9c0358019020e) (w 0x11ec25b875c8183 0xb9c00c8023068a 0x3c41f6402390f6 0xe9c43d809d0046))) (q (q (w 0x4dc01080aa8047 0xd1400d82c709d6 0x10642168155058e 0xb9c2a083130046) (w 0x7b412d401b80e2 0x1c400d80010642 0x1f04200842c8037 0x20c409384db00c2)) (q (w 0x6c001810101ee 0x1ca00dc09d05ce 0xf6426d83ab0dfa 0x274173801b07a2) (w 0x18441f834e8037 0xea406280090f82 0xf442df828b09b6 0xcfa010c01b05ce)))) (q (q (q (w 0xd3c0628009071a 0xc42011c2e70756 0x20c2030c34f071a 0x109c03080230d1a) (w 0xb9c00d80210856 0x8c060813e8047 0xb9c00d8021084e 0x6c03c80088037)) (q (w 0xe3c3dd402185ce 0x136c05e402380c2 0x8c010406181ae 0x8600d806105ce) (w 0x13ac25b808f08f5 0x1eec1d4883109ca 0x1e403080210012 0x6e20282e70036))) (q (q (w 0x121a010c4d30739 0xa8401440238bc2 0x119c36e402986d6 0x19f415088470dd6) (w 0xe6c052829c80c3 0x1ce073866c80e3 0x203c16b81450b65 0x23e068862880f3)) (q (w 0x276222841d06ed 0x18a2052c1fb0c95 0x2a431440ab8376 0x21401e80648153) (w 0x2f60db8628810b 0x30a060c001063d 0xa0431440938126 0x31610b86288187))))) (q (q (q (q (w 0x18a202dc05b0c51 0x86431440d184ee 0x3c6108862881af 0x18a2037c06f0c51) (w 0x60c31440918122 0x4060c2862881ef 0x18a2083c15d0c51 0x1ac314412782c6)) (q (w 0x4de0c4862880d7 0x18a209dc7730c51 0x6c4314413f8366 0x52e06184ea828b) (w 0x30c41e415587fe 0xe1424e858c82b7 0x57e06884e682bb 0x12ea0b0c5d90585))) (q (q (w 0x3c40e3416381ce 0xb5c09c4165818a 0x1b614b806c8273 0x13aa0b3c13b09d5) (w 0x103c0a5416981a2 0x32605480c882d7 0x81c40182b704a5 0x99c0fa813e82db)) (q (w 0x5ce202816882df 0xd40e3805b0155 0x1d0c03a40358202 0x4ac09681230026) (w 0x16e054847a8027 0x41201ac035027d 0x1d6068813701fe 0x3fe13281f50289)))) (q (q (q (w 0x27204dc09b00bd 0xd64423409d911a 0xe0400b410183a2 0x144c2cb80d8802f) (w 0x1ac09380aa81b3 0x14cc35980dc80d7 0x1d4206ec5830b0e 0x194a082c21d01be)) (q (w 0xa422541238a82 0x19f42c385cf088a 0x49e29885370a72 0x1112095c1770525) (w 0x4442e380d5003a 0x8fc0f8401d8e7a 0x128c08380ab08f6 0x2aa062c1c1018a))) (q (q (w 0x412083c13f032e 0x4b631e81058542 0x1874052876701a2 0x20d42138440828b) (w 0x3540de8621106e 0x743f480950146 0xe9c2a082a1024e 0x194c0a2864507ea)) (q (w 0x28e30e80a50a82 0x4b605281730259 0xb3c3fb80b31115 0x742c0854f0132) (w 0x49c076814f0e0e 0x6c15086570caa 0x48c052812d0002 0x18f200ec61d0146)))))) (q (q (q (q (q (w 0x40e986570256 0x44200ec01d02aa 0xf74021402b8056 0x10dc3628347067a) (w 0x1b72021c30106f2 0x132434040a382b2 0x10e4070802107c2 0xf7402483468043)) (q (w 0x19bc2b583830082 0x5340744041808e 0xb2c11782a903ce 0x17142c485210cee) (w 0x10e42dc82a10b9e 0xd4c35d8884814b 0xaec01482050c02 0x171c41682cf0896))) (q (q (w 0x10dc21982a10b02 0x1bac03081008053 0xdc05882a10cfa 0x3a628c861c8167) (w 0x452076c41102d1 0xf74414405780ae 0x1cc07181df0ad6 0x1092039c21d01ce)) (q (w 0x264286804302ba 0x38c0798005014e 0xa8410e80e70eca 0x124093805681c7) (w 0x2044150830900ba 0x5f425380228093 0x1b3c28685e702a6 0x117c10e86c50ab6)))) (q (q (q (w 0x18142bd80ea8047 0x12640ee884702a6 0x5a431e4057843a 0x13e02780f881d7) (w 0x682076c0ed0c21 0x1ad4430816d00aa 0x16042ba854f0a4e 0x5dc05985130a16)) (q (w 0xa841cd821d042a 0x156058809f03f6 0x1ca04fc01d0ca1 0x194c18080e31022) (w 0x2232039c0e70cae 0x36c07280430eae 0x27a058c2a10056 0xc0401f80b38872))) (q (q (w 0x18ec15081290c6a 0x27c08286390c6e 0x218c31b40e38002 0x7ec0af80e3020a) (w 0x15ac020838a81c7 0x15c2ad80230b56 0x19541a7804906d2 0x6c15f86c3001e)) (q (w 0x2540538099080a 0x1914002807b0c42 0x1cc2aa802b1022 0x195c150821d01ce) (w 0x7ec325863d0ca6 0x27c07185050002 0x14140598652801f 0x191418085fd01c6))))) (q (q (q (q (w 0x3c0fd864b02e6 0x432b85050ca6 0x28a011c09f01c6 0x171c2a28499093a) (w 0xe1444685130b1a 0xa840588043014e 0x8c06d80e5007e 0x192c0b986450602)) (q (w 0x194c32b82a103f6 0x40718505001e 0x432b400f813e 0x191400d86548047) (w 0x19dc34580a48057 0x38421c85730a5e 0x192a01fc00f013e 0xfe0fd803f021e))) (q (q (w 0x1c1c29885bb0041 0x3c325802b0542 0x3e04f803f0046 0x194a010c433008d) (w 0x3c01f804182ae 0x18f2007c1fb0c96 0xc0430e88570b42 0x3c328836f0046)) (q (w 0x187201fc64b003a 0x10dc11940438356 0x3c30e40478866 0x3c34f814b0093) (w 0x153c0084057807e 0x1c38380310bae 0x5dc015814f0ea6 0x7432882a10046)))) (q (q (q (w 0x15c007803f0086 0x1e325810f0c96 0xe6c01183010c55 0x4600e8651000e) (w 0x194400382a10015 0x13a431e400b803a 0x194c282800b0092 0x46322800b8022)) (q (w 0x195407581470051 0x1bc08f80d50a02 0x2c1cd8011081e 0xdc04a80490186) (w 0xa6003801d0ca2 0x2c32280e90c79 0x2c0118055001e 0x743288029006e))) (q (q (w 0x642005c653000e 0x1c329800b00c2 0xca2005c01d0ca2 0x18840a184590862) (w 0x1c1cd863d015e 0xb7413c801d0ca2 0x12400585050022 0x182c06b813e800f)) (q (w 0x1c066400b82e2 0x460038166801f 0x4ec3c9401d87ea 0x4ec2734023800e) (w 0x21c0324029800e 0x9b2018c007007a 0x34409f80bd03ea 0xc40048037826e))))))) (q (q (q (q (q (q (w 0x23c04b80d10206 0x187201fc0070152 0x10e32880070e1a 0x126029817708dd) (w 0x4322863d0cae 0x10c328801d0036 0x10e007861c803b 0x2d405080f10069)) (q (w 0x17241aa4055800e 0x90c083820101ae 0xac32980550c42 0x100c092800108ca) (w 0x2a401880090022 0x156003813b01de 0x154000801b0279 0x6e31e801d0086))) (q (q (w 0x7600d88570c39 0x194433884650055 0x1a43b3803f003a 0x432b80070036) (w 0x1a403b8652803b 0x6e003801d0036 0x76028820b0aa1 0x1564357867d0cd1)) (q (w 0x112c35887dd0aea 0x1fb439b86da8057 0x14e433e855d01b2 0x173c2e383150b12) (w 0x10e25c80aa807f 0x192a028c03b0ca1 0x194401d80558036 0x187431e80070e1a)))) (q (q (q (w 0x474031800880af 0xbe003802f0282 0x18600380a10135 0x1ac01a803d0011) (w 0x18404a816500ca 0x1c41cd86210a12 0x4ec3e4865101ce 0xd600380550152)) (q (w 0x37c16082130055 0xfc222844b06d6 0x432b802b82ee 0x18f41918055006a) (w 0x254036403580ae 0x37416087e50cb2 0x2a409d8645000e 0x190a01ec00700aa))) (q (q (w 0x15401e80010056 0xd402a803d03e6 0x14c2015c63d00ae 0x5e08b8781002e) (w 0x19201ac00700bd 0x1c033403d800e 0x15e0038086807f 0x25a02fc0070119)) (q (w 0x1c0564061800e 0xe6003803880c7 0x2da032c0070169 0x1c05c4067800e) (w 0x1b6003813280d7 0x32a037c007017d 0x1c0674073800e 0x1ee00380ba80ef))))) (q (q (q (q (w 0x1c32043c0070d99 0x1c063408d800e 0x26600380f4812f 0x9ea044c0070111) (w 0x1c086409b800e 0x24e0038092813f 0x46a050c0070231 0x1c04040a3800e)) (q (w 0x29600381308103 0x1c82034c00700d1 0x1c03e40a7800e 0x2ae003813a80fb) (w 0x242054c0070151 0x1c0424091800e 0x23e003808e810b 0x16a056c0070191))) (q (q (w 0x1c03a405b800e 0xa62828028800f 0x9a4015c02b0ca5 0x1f400440758c3a) (w 0x2be2a0802a80fb 0x193a058c0270a11 0x4f400086410092 0x2bc01481d70002)) (q (w 0xae31e802b00ea 0x2c2024c09b0c25 0x2203ac0e70736 0x3440548077010a) (w 0x1c30e80778056 0x3a407640858056 0x21401b80770052 0x23c054824f0036)))) (q (q (q (w 0x10c02d40378056 0x3f406980250032 0x3140e382890072 0x3dc032806b0f92) (w 0x224030801b02de 0x344056808f0152 0x6601580370216 0xd5c28181d50ff9)) (q (w 0x1bc421b844b0c06 0x8430c804d0b8e 0x194431086a30d26 0x5bc07b80650ca6) (w 0xa5c054806108ca 0x3440568095011e 0xa402a80190056 0xac0e9861c8033))) (q (q (w 0x19140f986528043 0x15401580690f92 0x662a080190042 0x1ec14b80d50241) (w 0xe6c0458095007e 0x194c21c80690c96 0x6432880610036 0x9a430e401b8056)) (q (w 0xae4037401b8036 0xac03480588043 0x64328801b041a 0x17c004401980aa) (w 0x24401e401b80ae 0x20403e402580be 0x1ec048835a8057 0x2ac003802b00ce)))))) (q (q (q (q (q (w 0x9ac09b801a800f 0x461fd80108057 0xde1f9825b0181 0xe6039825b0ae1) (w 0xda01ec0fb00f5 0x1bc00d40378072 0x184015807a8073 0xfe0a484fa8057)) (q (w 0x1fa021c2c104c5 0x1492026c49b054a 0x134c02e40558536 0x14dc3a6800d0fc6) (w 0x7a42ba85790e8e 0x1402680750f96 0x3fa002c2c101ce 0xc401a80090066))) (q (q (w 0x192a004c0d100c2 0x234328800f0076 0x187431e815b0ca6 0x192c0118644801b) (w 0x118c027800a8047 0x194407380230602 0x432b80ab0ece 0xb4006863d0caa)) (q (w 0x1942005c0190c96 0x340058011041a 0x126c01380168067 0x11fc240803f064e) (w 0xd1c25384f1060a 0x11422581510bd6 0x14c42e385db00aa 0xbfc1ae80a50b02)))) (q (q (q (w 0x117c01985e90c8a 0x431e86570caa 0x64005800d0156 0x9e00c8654802f) (w 0x432b80050ca1 0x9c008800d0016 0x1942002c63d0c8a 0x195c329878b02c6)) (q (w 0x18f401380ab0002 0x340058017000a 0x2e106861c800b 0x1914008816b0ca2) (w 0x2401c400d8046 0xb4015802500ce 0x1403080ab0c96 0x12c29f80128013))) (q (q (w 0x22ec15380790272 0x1944003808d0c42 0x176c43e8445008e 0xd7405282ff0b8e) (w 0xc8c2f480050156 0x195400086570012 0x194a002c019001a 0x192a002c0050052)) (q (w 0x1b2003c61d001e 0x6400280070086 0x141058290800f 0x18f403487928013) (w 0x192c0208645000e 0x3640a8004800f 0x182c01780370211 0x25c00e800310aa))))) (q (q (q (q (w 0x27c01881770132 0x405384090cae 0xb4191861d010e 0x64002863d0ca6) (w 0x1b4000813c8007 0x18f432983230006 0x122a001c019000a 0xa5c04a801b0042)) (q (w 0x1874029806300ce 0xb400180050142 0x192a001c64b000e 0x18f2001c0030106) (w 0xed400140078146 0x1b3c18685c6801f 0x4bc3fb800d013a 0xcc2006c0050006))) (q (q (w 0x10ec1c08135033e 0xd7416b8251001a 0x44a006c003000a 0xc3bb8785060e) (w 0x24c1f84011800a 0x3431e80fb007a 0x16042e384450862 0x1f2432285e9014a)) (q (w 0x1b430e80a707fe 0xc002865507b6 0x144006c1230032 0x103c00540138006) (w 0x1914009863d0146 0x195c3288653033a 0xc00680010caa 0x1942005c019000a)))) (q (q (q (w 0x54305400d801a 0x39c03880090c42 0x1e94053801f0c3a 0x5dc00680010816) (w 0x3c001800b0a0a 0xa004c0050032 0x42007c005033a 0x2c00480490bf2)) (q (w 0x34013800f049e 0x1a004c0010cae 0x122003c00b0816 0x24003800b033a) (w 0x14001800d004e 0x12ec18081608017 0x19142f4806100d2 0x6400180050c7a))) (q (w 0x2401380070016 0x8657001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h46 h52 h56 h58 h59 h62 h63 h64 h79 h116 h120 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3980 u63 63) u79 79) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2753252 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1182,Z2260,Z3876⟩,⟨(R u1 Z408 1),(R u124 Z1440 124),(R (R Z2616 u52 52) u59 59),(R u1 Z408 1)⟩,⟨(R Z559 u79 79),Z1773,(R u62 (R (R Z3183 u46 46) u58 58) 62),(R Z559 u79 79)⟩,⟨(R Z962 u17 17),Z2016,Z3615,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1251 57),(R u101 Z2317 101),(R (R Z3960 u63 63) u127 127)⟩,⟨Z470,(R u62 (R u32 Z1513 32) 62),(R u120 Z2791 120),Z470⟩,⟨Z617,(R Z1817 u97 97),Z3339,Z617⟩,⟨(R Z1010 u28 28),(R u57 Z2076 57),Z3663,(R Z1010 u28 28)⟩⟩,⟨⟨Z146,Z1328,(R (R Z2432 u79 79) u127 127),Z4104⟩,⟨Z498,(R u32 (R u15 Z1559 15) 32),(R u120 (R Z2908 u116 116) 120),Z498⟩,⟨Z814,(R Z1868 u116 116),Z3465,Z814⟩,⟨(R u85 Z1060 85),Z2145,Z3724,(R u85 Z1060 85)⟩⟩,⟨⟨Z177,Z1373,(R u121 Z2516 121),Z177⟩,⟨(R u15 Z519 15),(R Z1735 u33 33),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u15 Z519 15)⟩,⟨Z924,(R u101 Z1934 101),Z3545,Z924⟩,⟨(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3792,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1196 32),(R u124 Z2265 124),Z3900⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),Z2632,(R u65 Z441 65)⟩,⟨(R Z564 u79 79),Z1785,Z3318,(R Z564 u79 79)⟩,⟨Z970,Z2029,Z3619,Z970⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1274 121),Z2370,(R (R Z4033 u63 63) u127 127)⟩,⟨Z474,(R u62 Z1518 62),(R u120 Z2838 120),Z474⟩,⟨Z671,(R (R Z1839 u44 44) u52 52),Z3372,Z671⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2096 121),Z3689,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z155,(R Z1338 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4116⟩,⟨Z502,(R (R (R Z1604 u79 79) u96 96) u127 127),(R u57 Z2924 57),Z502⟩,⟨Z894,(R u101 Z1889 101),Z3500,Z894⟩,⟨Z1076,Z2154,Z3760,Z1076⟩⟩,⟨⟨Z182,(R Z1390 u123 123),(R (R Z2562 u52 52) u58 58),Z182⟩,⟨(R u15 Z525 15),Z1753,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u15 Z525 15)⟩,⟨(R Z930 u81 81),Z1958,Z3564,(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),Z2205,Z3823,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1215 120),Z2271,Z3924⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R (R Z2642 u116 116) u123 123),(R u65 Z450 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1798,Z3323,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z982,(R u120 Z2051 120),Z3639,Z982⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1311 u28 28) u58 58),Z2382,Z4042⟩,⟨Z479,(R (R Z1548 u96 96) u126 126),(R u120 Z2888 120),Z479⟩,⟨Z717,(R (R Z1844 u44 44) u52 52),Z3433,Z717⟩,⟨Z1036,(R u121 Z2109 121),Z3710,Z1036⟩⟩,⟨⟨Z160,Z1358,Z2474,(R (R Z4132 u63 63) u127 127)⟩,⟨Z506,Z1712,(R u57 Z2928 57),Z506⟩,⟨Z899,Z1905,Z3510,Z899⟩,⟨(R u21 Z1083 21),(R Z2164 u122 122),Z3776,(R u21 Z1083 21)⟩⟩,⟨⟨Z188,Z1422,Z2577,Z188⟩,⟨Z532,Z1757,(R u62 (R u57 Z3111 57) 62),Z532⟩,⟨Z936,(R u37 Z1974 37),Z3570,Z936⟩,⟨(R u21 Z1144 21),(R Z2221 u123 123),Z3841,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1227 120),(R u101 Z2304 101),Z3931⟩,⟨Z462,(R u32 Z1503 32),(R u62 Z2770 62),Z462⟩,⟨Z605,Z1808,Z3331,Z605⟩,⟨Z989,Z2064,Z3654,Z989⟩⟩,⟨⟨(R u65 Z128 65),Z1316,(R u15 Z2389 15),Z4056⟩,⟨Z491,Z1553,(R u120 Z2900 120),Z491⟩,⟨Z723,Z1857,Z3439,Z723⟩,⟨(R Z1040 u116 116),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3716,(R Z1040 u116 116)⟩⟩,⟨⟨Z173,(R (R Z1366 u28 28) u59 59),Z2486,Z173⟩,⟨Z515,Z1727,(R u121 Z2941 121),Z515⟩,⟨(R Z906 u17 17),(R u37 Z1911 37),Z3517,(R Z906 u17 17)⟩,⟨(R u85 Z1104 85),(R Z2169 u122 122),Z3784,(R u85 Z1104 85)⟩⟩,⟨⟨Z353,(R u124 Z1430 124),(R (R Z2591 u116 116) u122 122),Z353⟩,⟨Z547,(R Z1763 u97 97),(R (R (R Z3155 u117 117) u126 126) u127 127),Z547⟩,⟨Z946,(R u101 Z1996 101),Z3578,Z946⟩,⟨(R u85 Z1166 85),(R u124 Z2255 124),Z3868,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1187 32),(R u124 Z2261 124),Z3878⟩,⟨(R u1 Z411 1),(R Z1441 u96 96),(R (R Z2618 u52 52) u59 59),(R u1 Z411 1)⟩,⟨(R Z560 u79 79),Z1774,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R Z560 u79 79)⟩,⟨Z967,Z2020,Z3616,Z967⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R u101 Z2320 101),Z4017⟩,⟨Z471,(R u32 Z1514 32),(R u120 Z2792 120),Z471⟩,⟨(R u15 Z622 15),Z1818,Z3341,(R u15 Z622 15)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2080 57),Z3665,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z149,Z1331,Z2435,Z4107⟩,⟨Z499,(R u32 (R u15 Z1561 15) 32),(R u120 (R Z2910 u116 116) 120),Z499⟩,⟨Z816,(R Z1869 u116 116),Z3467,Z816⟩,⟨(R u85 Z1062 85),Z2147,Z3756,(R u85 Z1062 85)⟩⟩,⟨⟨Z178,Z1375,(R (R (R Z2537 u81 81) u97 97) u117 117),Z178⟩,⟨Z520,Z1749,(R u124 Z3097 124),Z520⟩,⟨Z925,(R u101 Z1936 101),Z3546,Z925⟩,⟨(R u85 Z1111 85),(R (R Z2194 u44 44) u59 59),Z3813,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1199 32),(R u124 Z2266 124),(R (R Z3917 u63 63) u127 127)⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2636,(R u65 Z443 65)⟩,⟨Z565,(R Z1788 u33 33),Z3319,Z565⟩,⟨Z971,(R Z2034 u56 56),Z3620,Z971⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1277 121),Z2373,Z4034⟩,⟨Z475,(R u62 Z1519 62),(R u120 Z2839 120),Z475⟩,⟨(R (R Z694 u16 16) u46 46),(R Z1840 u44 44),Z3388,(R (R Z694 u16 16) u46 46)⟩,⟨Z1020,(R u121 Z2100 121),Z3690,Z1020⟩⟩,⟨⟨Z156,(R Z1339 u122 122),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z4123 u63 63) u127 127)⟩,⟨Z503,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u57 Z2925 57),Z503⟩,⟨Z896,(R u101 Z1891 101),Z3505,Z896⟩,⟨(R u21 Z1077 21),Z2156,Z3762,(R u21 Z1077 21)⟩⟩,⟨⟨Z183,(R Z1391 u123 123),(R (R Z2563 u52 52) u58 58),Z183⟩,⟨Z528,Z1754,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z528⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),Z3566,(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),(R Z2217 u123 123),Z3825,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 Z1218 120),Z2276,Z3928⟩,⟨Z455,(R u85 Z1493 85),(R (R Z2644 u116 116) u123 123),Z455⟩,⟨(R (R Z589 u28 28) u44 44),Z1799,Z3325,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z983 u81 81),Z2052,Z3651,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1312 u28 28) u58 58),Z2383,(R (R Z4049 u63 63) u127 127)⟩,⟨Z484,(R (R Z1549 u96 96) u126 126),(R u120 Z2893 120),Z484⟩,⟨Z718,Z1848,Z3434,Z718⟩,⟨(R Z1037 u116 116),(R Z2112 u97 97),Z3712,(R Z1037 u116 116)⟩⟩,⟨⟨Z161,(R (R Z1363 u28 28) u59 59),Z2475,(R (R Z4140 u63 63) u127 127)⟩,⟨Z507,Z1723,(R (R (R u57 Z2929 57) u58 58) u59 59),Z507⟩,⟨Z901,(R u37 Z1906 37),Z3512,Z901⟩,⟨(R u21 Z1085 21),(R Z2166 u122 122),Z3778,(R u21 Z1085 21)⟩⟩,⟨⟨Z189,Z1423,Z2586,Z189⟩,⟨Z541,Z1758,(R u62 (R u57 Z3112 57) 62),Z541⟩,⟨Z941,(R u101 Z1985 101),Z3572,Z941⟩,⟨(R u85 Z1156 85),Z2251,Z3854,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,(R u101 Z2307 101),Z3932⟩,⟨Z463,(R u62 (R u32 Z1504 32) 62),(R u62 Z2771 62),Z463⟩,⟨Z606,Z1811,Z3333,Z606⟩,⟨Z990,(R u57 Z2067 57),Z3656,Z990⟩⟩,⟨⟨(R u65 Z129 65),Z1317,(R u15 Z2391 15),Z4058⟩,⟨Z492,(R u32 Z1554 32),(R u120 Z2905 120),Z492⟩,⟨(R u15 Z743 15),(R Z1865 u116 116),Z3452,(R u15 Z743 15)⟩,⟨(R Z1041 u116 116),(R (R Z2141 u44 44) u58 58),Z3718,(R Z1041 u116 116)⟩⟩,⟨⟨Z174,(R Z1367 u59 59),Z2487,Z174⟩,⟨Z516,Z1728,(R u121 Z2942 121),Z516⟩,⟨Z920,(R u37 Z1915 37),Z3519,Z920⟩,⟨(R u85 Z1106 85),Z2170,Z3786,(R u85 Z1106 85)⟩⟩,⟨⟨Z396,Z1434,(R (R Z2593 u116 116) u122 122),Z396⟩,⟨Z548,Z1765,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z548⟩,⟨Z954,(R u101 Z1998 101),Z3579,Z954⟩,⟨(R u85 Z1167 85),(R u124 Z2257 124),Z3873,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1190 32),(R u124 Z2263 124),Z3879⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R (R Z2619 u52 52) u59 59),(R u65 Z434 65)⟩,⟨(R Z561 u79 79),Z1775,(R u124 (R u120 Z3307 120) 124),(R Z561 u79 79)⟩,⟨Z968,Z2022,Z3617,Z968⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),(R u101 Z2322 101),Z4023⟩,⟨Z472,(R u62 (R u32 Z1515 32) 62),(R (R Z2804 u117 117) u126 126),Z472⟩,⟨Z651,Z1822,Z3351,Z651⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2083 57),Z3668,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z150,(R Z1336 u122 122),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z4113 u63 63) u127 127)⟩,⟨Z500,(R (R (R Z1602 u79 79) u96 96) u127 127),(R u120 (R Z2911 u116 116) 120),Z500⟩,⟨Z818,(R Z1870 u116 116),Z3495,Z818⟩,⟨(R u85 Z1066 85),Z2148,Z3758,(R u85 Z1066 85)⟩⟩,⟨⟨Z180,Z1384,Z2541,Z180⟩,⟨Z521,Z1750,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z521⟩,⟨Z927,(R u101 Z1937 101),Z3551,Z927⟩,⟨Z1129,(R (R Z2195 u44 44) u59 59),Z3816,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1205 u56 56),(R u124 Z2268 124),Z3922⟩,⟨(R u65 Z446 65),(R u85 Z1482 85),Z2639,(R u65 Z446 65)⟩,⟨(R (R Z586 u16 16) u28 28),Z1796,Z3321,(R (R Z586 u16 16) u28 28)⟩,⟨Z972,(R u120 Z2043 120),Z3632,Z972⟩⟩,⟨⟨(R u1 Z100 1),Z1288,(R Z2379 u126 126),Z4038⟩,⟨Z476,Z1532,(R (R Z2858 u117 117) u127 127),Z476⟩,⟨(R (R Z697 u16 16) u46 46),(R (R Z1842 u44 44) u52 52),Z3417,(R (R Z697 u16 16) u46 46)⟩,⟨Z1023,(R u121 Z2102 121),Z3707,Z1023⟩⟩,⟨⟨Z158,(R Z1340 u122 122),Z2464,Z4125⟩,⟨Z504,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z2926 57),Z504⟩,⟨Z897,(R u101 Z1895 101),Z3508,Z897⟩,⟨(R u21 Z1078 21),Z2158,Z3763,(R u21 Z1078 21)⟩⟩,⟨⟨Z185,(R Z1392 u123 123),(R (R Z2565 u52 52) u58 58),Z185⟩,⟨(R u15 Z530 15),Z1755,(R u124 (R (R Z3104 u116 116) u122 122) 124),(R u15 Z530 15)⟩,⟨(R Z933 u81 81),(R u37 Z1969 37),Z3568,(R Z933 u81 81)⟩,⟨(R u21 Z1140 21),(R Z2219 u123 123),Z3830,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1220,(R u37 Z2287 37),Z3929⟩,⟨Z459,Z1496,(R (R Z2645 u116 116) u123 123),Z459⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1800,Z3327,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R Z985 u81 81),(R u120 Z2054 120),Z3652,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1314 u28 28) u58 58),(R u15 Z2386 15),Z4053⟩,⟨Z488,(R (R Z1550 u96 96) u126 126),(R u120 Z2894 120),Z488⟩,⟨Z719,Z1849,Z3436,Z719⟩,⟨(R Z1038 u116 116),Z2117,Z3713,(R Z1038 u116 116)⟩⟩,⟨⟨Z163,(R (R Z1364 u28 28) u59 59),Z2479,(R (R Z4147 u63 63) u127 127)⟩,⟨Z512,Z1724,(R u121 Z2939 121),Z512⟩,⟨Z903,(R u37 Z1908 37),Z3514,Z903⟩,⟨(R u21 Z1086 21),(R Z2167 u122 122),Z3780,(R u21 Z1086 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u124 Z1424 124),(R (R Z2588 u116 116) u122 122),(R Z270 u5 5)⟩,⟨Z542,(R Z1760 u97 97),(R u57 Z3124 57),Z542⟩,⟨Z944,(R u101 Z1986 101),Z3574,Z944⟩,⟨(R u85 Z1157 85),(R u124 Z2252 124),Z3861,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R u101 Z2310 101),(R (R Z3939 u63 63) u127 127)⟩,⟨Z465,(R u32 Z1511 32),(R u62 Z2773 62),Z465⟩,⟨Z614,(R Z1813 u97 97),Z3335,Z614⟩,⟨Z992,(R u57 Z2070 57),Z3658,Z992⟩⟩,⟨⟨(R u65 Z130 65),Z1319,(R u15 Z2395 15),(R (R Z4064 u63 63) u127 127)⟩,⟨Z495,(R u32 (R u15 Z1556 15) 32),(R u120 (R Z2906 u116 116) 120),Z495⟩,⟨(R (R u15 Z747 15) u16 16),Z1866,Z3456,(R (R u15 Z747 15) u16 16)⟩,⟨(R u21 Z1046 21),(R (R Z2142 u46 46) u58 58),Z3721,(R u21 Z1046 21)⟩⟩,⟨⟨Z175,Z1369,Z2488,Z175⟩,⟨(R u15 Z517 15),Z1729,(R u121 Z2943 121),(R u15 Z517 15)⟩,⟨Z922,(R u101 Z1932 101),Z3521,Z922⟩,⟨(R u85 Z1107 85),Z2188,Z3789,(R u85 Z1107 85)⟩⟩,⟨⟨Z402,(R u124 Z1435 124),Z2594,Z402⟩,⟨Z554,Z1770,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z554⟩,⟨Z956,(R u101 Z1999 101),Z3613,Z956⟩,⟨(R u85 Z1168 85),Z2258,Z3874,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1193 32),Z2264,Z3881⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),(R Z2620 u59 59),(R u65 Z440 65)⟩,⟨(R Z563 u79 79),Z1782,Z3317,(R Z563 u79 79)⟩,⟨Z969,Z2026,Z3618,Z969⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2362,Z4024⟩,⟨Z473,(R u62 (R u32 Z1516 32) 62),(R (R (R Z2830 u53 53) u56 56) u63 63),Z473⟩,⟨(R (R Z670 u69 69) u79 79),Z1825,Z3352,(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2093 121),Z3670,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z151,(R Z1337 u122 122),(R (R (R Z2459 u16 16) u46 46) u64 64),Z4114⟩,⟨Z501,(R (R (R Z1603 u79 79) u96 96) u127 127),(R u57 Z2923 57),Z501⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3496,Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2152,Z3759,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z181,(R Z1389 u123 123),Z2560,Z181⟩,⟨Z522,Z1752,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z522⟩,⟨Z929,(R u101 Z1938 101),Z3563,Z929⟩,⟨(R u21 Z1130 21),Z2198,Z3820,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1214,(R u124 Z2269 124),Z3923⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R (R Z2641 u116 116) u123 123),(R u65 Z447 65)⟩,⟨(R (R Z587 u16 16) u44 44),Z1797,Z3322,(R (R Z587 u16 16) u44 44)⟩,⟨Z980,(R u120 Z2049 120),Z3635,Z980⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1310 u28 28) u58 58),(R Z2380 u126 126),Z4040⟩,⟨Z478,Z1543,(R u120 Z2887 120),Z478⟩,⟨Z713,(R (R Z1843 u44 44) u52 52),Z3432,Z713⟩,⟨Z1029,(R u121 Z2106 121),Z3708,Z1029⟩⟩,⟨⟨Z159,Z1341,Z2472,Z4126⟩,⟨Z505,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u57 Z2927 57),Z505⟩,⟨Z898,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3509,Z898⟩,⟨(R u21 Z1080 21),Z2161,Z3764,(R u21 Z1080 21)⟩⟩,⟨⟨Z187,(R Z1393 u123 123),(R (R Z2567 u52 52) u58 58),Z187⟩,⟨(R u15 Z531 15),Z1756,Z3105,(R u15 Z531 15)⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),Z3569,(R Z934 u81 81)⟩,⟨(R u21 Z1142 21),(R Z2220 u123 123),Z3833,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1221 120),(R u37 Z2291 37),Z3930⟩,⟨Z460,Z1500,Z2753,Z460⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1801,Z3328,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R Z988 u81 81),(R u120 Z2056 120),Z3653,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),Z1315,Z2387,Z4054⟩,⟨Z489,(R (R Z1552 u96 96) u126 126),(R u120 Z2899 120),Z489⟩,⟨Z722,Z1853,Z3437,Z722⟩,⟨(R Z1039 u116 116),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3715,(R Z1039 u116 116)⟩⟩,⟨⟨Z164,(R (R Z1365 u28 28) u59 59),Z2485,(R (R Z4153 u63 63) u127 127)⟩,⟨(R u15 Z513 15),Z1726,(R u121 Z2940 121),(R u15 Z513 15)⟩,⟨(R Z904 u17 17),(R u37 Z1909 37),Z3515,(R Z904 u17 17)⟩,⟨(R u85 Z1103 85),(R Z2168 u122 122),Z3783,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u124 Z1429 124),(R (R Z2589 u116 116) u122 122),(R Z323 u5 5)⟩,⟨Z546,(R Z1761 u97 97),(R u121 Z3150 121),Z546⟩,⟨Z945,(R u101 Z1995 101),Z3577,Z945⟩,⟨(R u85 Z1159 85),Z2253,Z3866,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1248 57),(R u101 Z2316 101),Z3954⟩,⟨Z469,(R u32 Z1512 32),(R (R Z2776 u53 53) u56 56),Z469⟩,⟨Z615,(R Z1814 u97 97),Z3337,Z615⟩,⟨Z1001,(R u57 Z2074 57),Z3661,Z1001⟩⟩,⟨⟨Z141,Z1325,(R u15 Z2400 15),Z4103⟩,⟨Z497,(R u32 Z1558 32),(R u120 (R Z2907 u116 116) 120),Z497⟩,⟨(R (R u15 Z749 15) u16 16),(R Z1867 u116 116),Z3458,(R (R u15 Z749 15) u16 16)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3722,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z176,Z1372,(R u57 Z2490 57),Z176⟩,⟨(R u15 Z518 15),(R Z1734 u33 33),(R u121 Z2944 121),(R u15 Z518 15)⟩,⟨Z923,(R u101 Z1933 101),Z3524,Z923⟩,⟨(R u85 Z1108 85),(R (R Z2191 u44 44) u59 59),Z3791,(R u85 Z1108 85)⟩⟩,⟨⟨Z403,(R u124 Z1436 124),(R (R Z2615 u52 52) u59 59),Z403⟩,⟨Z558,Z1771,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z558⟩,⟨(R Z957 u17 17),Z2011,Z3614,(R Z957 u17 17)⟩,⟨(R u85 Z1170 85),(R u124 Z2259 124),Z3875,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
