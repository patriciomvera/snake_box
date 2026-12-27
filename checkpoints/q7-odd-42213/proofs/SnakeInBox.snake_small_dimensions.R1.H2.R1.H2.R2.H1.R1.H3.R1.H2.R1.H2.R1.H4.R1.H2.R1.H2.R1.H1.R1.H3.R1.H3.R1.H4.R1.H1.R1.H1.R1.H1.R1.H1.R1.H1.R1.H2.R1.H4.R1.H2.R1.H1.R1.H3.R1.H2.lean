import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2733205 : Store4 := (node (node (node (node (node (lf 57349) (lf 6912860231) (lf 3187075) (lf 57349)) (node (lf 1237015) (lf 14832836805) (lf 1597547) (lf 1237015)) (node (lf 11745435815) (lf 129757943210148) (lf 11745435815) (lf 11745435815)) (node (lf 29140413874196) (lf 2072701) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 4630814725) (lf 1695939) (lf 123155772080156) (lf 4630814725)) (node (lf 2147647496) (lf 68725987057755) (lf 15033221216) (lf 2147647496)) (node (lf 1433773) (lf 876643) (lf 1433773) (lf 1433773)) (node (lf 33539064504349) (lf 3162371) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 73735) (lf 5436465223) (lf 1335398) (lf 73735)) (node (lf 794657) (lf 6510338139) (lf 16108052592) (lf 794657)) (node (lf 15906349229) (lf 9298226494919463764140) (lf 15906349229) (lf 15906349229)) (node (lf 16980091061) (lf 3162411) (lf 16980091061) (lf 16980091061))) (node (node (lf 7674638256168252833928) (lf 7583965261) (lf 12080300084) (lf 7674638256168252833928)) (node (lf 55528088969221) (lf 53332689952801) (lf 55528088969221) (lf 55528088969221)) (node (lf 11879702673) (lf 1085498367919587504) (lf 11879702673) (lf 11879702673)) (node (lf 104466222612640) (lf 3244363) (lf 104466222612640) (lf 104466222612640)))) (node (node (node (lf 1204357) (lf 56630687948871) (lf 13087408144) (lf 1204357)) (node (lf 712727) (lf 52232641470535) (lf 16913031292) (lf 712727)) (node (lf 22542605918217) (lf 56631493189671) (lf 22542605918217) (lf 22542605918217)) (node (lf 101167217803412) (lf 68727664902204) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 13221798021) (lf 1053962173398220994) (lf 15771861020) (lf 13221798021)) (node (lf 1286173) (lf 68725987057693) (lf 138553498501216) (lf 1286173)) (node (lf 1053944579064430754) (lf 1941613) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 68723570810925) (lf 3252619) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 2751602697) (lf 7449731143) (lf 1335422) (lf 2751602697)) (node (lf 10805813393) (lf 69825498701903) (lf 138554572243056) (lf 10805813393)) (node (lf 7449485359) (lf 69826572574799) (lf 7449485359) (lf 7449485359)) (node (lf 139100905971885) (lf 3326251) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1946329107) (lf 6510223377) (lf 15772057652) (lf 1946329107)) (node (lf 99517413531813) (lf 53332622835744) (lf 99517413531813) (lf 99517413531813)) (node (lf 16174686381) (lf 1007715) (lf 16174686381) (lf 16174686381)) (node (lf 1597507) (lf 3178833) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1597575) (lf 5369282568) (lf 138548129792016) (lf 1597575)) (node (lf 10134634630) (lf 51682885550102) (lf 15301640278) (lf 10134634630)) (node (lf 26391030824968) (lf 56631426072614) (lf 26391030824968) (lf 26391030824968)) (node (lf 12416622761) (lf 16980476092) (lf 12416622761) (lf 12416622761))) (node (node (lf 4764917767) (lf 7315529805) (lf 11275624488) (lf 4764917767)) (node (lf 6375612439) (lf 16980353243) (lf 131956697071716) (lf 6375612439)) (node (lf 4094009381) (lf 62129722466349) (lf 4094009381) (lf 4094009381)) (node (lf 11658900734477227884572) (lf 3350935) (lf 11658900734477227884572) (lf 11658900734477227884572))) (node (node (lf 79174032212100) (lf 4058707078566841466894) (lf 123156577386536) (lf 79174032212100)) (node (lf 319523) (lf 6376087639) (lf 319523) (lf 319523)) (node (lf 12819243183) (lf 110620845065368920025317422) (lf 12819243183) (lf 12819243183)) (node (lf 8523341871) (lf 3178813) (lf 8523341871) (lf 8523341871))) (node (node (lf 3557007381) (lf 132506252353743) (lf 1597526) (lf 3557007381)) (node (lf 6641602578041397330052) (lf 6913040483) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16174686353) (lf 811059) (lf 16174686353) (lf 16174686353)) (node (lf 811075) (lf 3318163) (lf 811075) (lf 811075)))) (node (node (node (lf 1089541) (lf 1695949) (lf 98966515908636) (lf 1089541)) (node (lf 17593662603272) (lf 6376087635) (lf 16107044950) (lf 17593662603272)) (node (lf 8560118005452542083208) (lf 16108036264) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4228358203) (lf 69827176546398) (lf 4228358203) (lf 4228358203))) (node (node (lf 10134610055) (lf 15906480325) (lf 1335382) (lf 10134610055)) (node (lf 1318945) (lf 16980353229) (lf 16107044966) (lf 1318945)) (node (lf 12685025453) (lf 110016824881924623630434348) (lf 12685025453) (lf 12685025453)) (node (lf 139100906021045) (lf 3211559) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 44531361898505) (lf 1712209) (lf 138549740404776) (lf 44531361898505)) (node (lf 1351717) (lf 8523604055) (lf 1351717) (lf 1351717)) (node (lf 26941055115281) (lf 62129789829200) (lf 26941055115281) (lf 26941055115281)) (node (lf 12819341473) (lf 3293509) (lf 12819341473) (lf 12819341473))) (node (node (lf 99516339626117) (lf 1008921229322190992) (lf 15302418532) (lf 99516339626117)) (node (lf 56628003282983) (lf 59380406698052) (lf 56628003282983) (lf 56628003282983)) (node (lf 1482805) (lf 8389615707) (lf 1482805) (lf 1482805)) (node (lf 6778560517) (lf 3244399) (lf 6778560517) (lf 6778560517))))) (node (node (node (node (lf 548871) (lf 6912925767) (lf 3219847) (lf 548871)) (node (lf 188435) (lf 14765719748) (lf 16107044931) (lf 188435)) (node (lf 11342766215) (lf 127558718357668) (lf 11342766215) (lf 11342766215)) (node (lf 32988905898004) (lf 68727732019293) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 11074117765) (lf 1925327) (lf 125354795368476) (lf 11074117765)) (node (lf 6107144219) (lf 53332555816989) (lf 15033262176) (lf 6107144219)) (node (lf 1532077) (lf 1007723) (lf 1532077) (lf 1532077)) (node (lf 68723570860085) (lf 3187075) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 2751537159) (lf 6376005711) (lf 1335403) (lf 2751537159)) (node (lf 2214830097) (lf 53332690001999) (lf 16913358972) (lf 2214830097)) (node (lf 1433647) (lf 1957999) (lf 1433647) (lf 1433647)) (node (lf 12684992669) (lf 3244331) (lf 12684992669) (lf 12684992669))) (node (node (lf 10134659219) (lf 62128917192781) (lf 123157382692916) (lf 10134659219)) (node (lf 55528894341157) (lf 53332555735073) (lf 55528894341157) (lf 55528894341157)) (node (lf 16174686383) (lf 1085498367919390896) (lf 16174686383) (lf 16174686383)) (node (lf 104466222547104) (lf 3260747) (lf 104466222547104) (lf 104466222547104)))) (node (node (node (lf 1335429) (lf 56630687883271) (lf 9664380944) (lf 1335429)) (node (lf 5838659591) (lf 51682885648454) (lf 1032259) (lf 5838659591)) (node (lf 26391030841380) (lf 61029808136231) (lf 26391030841380) (lf 26391030841380)) (node (lf 103366241058964) (lf 68727664771132) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 2617319431) (lf 1679437) (lf 131951865233436) (lf 2617319431)) (node (lf 6936696433977169445004) (lf 68725718491165) (lf 15033417824) (lf 6936696433977169445004)) (node (lf 3288703013) (lf 68727060930661) (lf 3288703013) (lf 3288703013)) (node (lf 68723570810909) (lf 3260675) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 139273) (lf 5302181903) (lf 98967321215016) (lf 139273)) (node (lf 15100813469) (lf 6510338127) (lf 16107159664) (lf 15100813469)) (node (lf 4228243495) (lf 69826572574767) (lf 4228243495) (lf 4228243495)) (node (lf 139100905906333) (lf 3178801) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 3556941843) (lf 7583965201) (lf 131953475846196) (lf 3556941843)) (node (lf 99517145063557) (lf 53332488618016) (lf 99517145063557) (lf 99517145063557)) (node (lf 11879653521) (lf 1007699) (lf 11879653521) (lf 11879653521)) (node (lf 565315) (lf 3277139) (lf 565315) (lf 565315)))) (node (node (node (lf 1335443) (lf 5369266184) (lf 9664708624) (lf 1335443)) (node (lf 2214780949) (lf 1835225) (lf 835670) (lf 2214780949)) (node (lf 6789194545579406164104) (lf 60480052314150) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1515689) (lf 16980345020) (lf 1515689) (lf 1515689))) (node (node (lf 9597689991) (lf 6241755205) (lf 12080930868) (lf 9597689991)) (node (lf 6375858209) (lf 16980386013) (lf 15301853284) (lf 6375858209)) (node (lf 7315234853) (lf 68726792429645) (lf 7315234853) (lf 7315234853)) (node (lf 12685107381) (lf 3277077) (lf 12685107381) (lf 12685107381))) (node (node (lf 95118293082253) (lf 16040730831) (lf 11275124776) (lf 95118293082253)) (node (lf 811043) (lf 8523604059) (lf 811043) (lf 811043)) (node (lf 16040452239) (lf 110621361578709332567638062) (lf 16040452239) (lf 16040452239)) (node (lf 1564859) (lf 3277117) (lf 1564859) (lf 1564859))) (node (node (lf 3556941829) (lf 132506252353741) (lf 15033172035) (lf 3556941829)) (node (lf 8412490009117514285188) (lf 1876069) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8855234388183685070992) (lf 679987) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1614019) (lf 3178861) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1409359877) (lf 1679555) (lf 10469531676) (lf 1409359877)) (node (lf 2147663892) (lf 4501428942933745877018) (lf 16912449622) (lf 2147663892)) (node (lf 8560118009301034123400) (lf 1925227) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819341499) (lf 69827176546366) (lf 12819341499) (lf 12819341499))) (node (node (lf 1122313) (lf 13758931085) (lf 15033720928) (lf 1122313)) (node (lf 270365) (lf 16980353181) (lf 16912449638) (lf 270365)) (node (lf 12684992677) (lf 139104396091621) (lf 12684992677) (lf 12684992677)) (node (lf 139100906021021) (lf 3227943) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 6493974569610265067656) (lf 6510223439) (lf 11275321384) (lf 6493974569610265067656)) (node (lf 29140078370853) (lf 8523604047) (lf 29140078370853) (lf 29140078370853)) (node (lf 62125695672361) (lf 62129789829168) (lf 62125695672361) (lf 62125695672361)) (node (lf 12685090993) (lf 3342661) (lf 12685090993) (lf 12685090993))) (node (node (lf 12147990677) (lf 6107619411) (lf 835651) (lf 12147990677)) (node (lf 56627600613383) (lf 59380406698020) (lf 56627600613383) (lf 56627600613383)) (node (lf 33538661720085) (lf 8389615675) (lf 33538661720085) (lf 33538661720085)) (node (lf 11953940561512599404548) (lf 3285391) (lf 11953940561512599404548) (lf 11953940561512599404548))))) (node (node (node (node (lf 9518817198302440767492) (lf 5839052807) (lf 10939924496) (lf 9518817198302440767492)) (node (lf 5838659603) (lf 14765719700) (lf 16107724912) (lf 5838659603)) (node (lf 1384489) (lf 129757741613220) (lf 1384489) (lf 1384489)) (node (lf 103366442524836) (lf 68726792364093) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 13221601413) (lf 1794243) (lf 10469818396) (lf 13221601413)) (node (lf 120409073885339) (lf 68725718605853) (lf 15772418144) (lf 120409073885339)) (node (lf 1925293) (lf 1941739) (lf 1925293) (lf 1925293)) (node (lf 68723570860061) (lf 3195139) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 2751537157) (lf 7449747535) (lf 16107462768) (lf 2751537157)) (node (lf 6509830173) (lf 69825498701911) (lf 1032299) (lf 6509830173)) (node (lf 3288719399) (lf 69826572574823) (lf 3288719399) (lf 3288719399)) (node (lf 16980091053) (lf 3260715) (lf 16980091053) (lf 16980091053))) (node (node (lf 10403111059) (lf 53331750395921) (lf 125356405981236) (lf 10403111059)) (node (lf 55528894275589) (lf 53332622934096) (lf 55528894275589) (lf 55528894275589)) (node (lf 11879686313) (lf 1085498367650955440) (lf 11879686313) (lf 11879686313)) (node (lf 104465954111648) (lf 3293515) (lf 104465954111648) (lf 104465954111648)))) (node (node (node (lf 1597573) (lf 5369282628) (lf 125353990062096) (lf 1597573)) (node (lf 5838659603) (lf 51682885648406) (lf 1597566) (lf 5838659603)) (node (lf 22542538801160) (lf 60480052543558) (lf 22542538801160) (lf 22542538801160)) (node (lf 104465954029718) (lf 68726725247036) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 4764803079) (lf 5436448837) (lf 138548935098396) (lf 4764803079)) (node (lf 8117414157133615890572) (lf 12839366271999406604316) (lf 15301697636) (lf 8117414157133615890572)) (node (lf 4094042157) (lf 68727060930637) (lf 4094042157) (lf 4094042157)) (node (lf 68723570745373) (lf 3293443) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 2751602697) (lf 7449862223) (lf 13087604776) (lf 2751602697)) (node (lf 15100813457) (lf 8523620447) (lf 16912466044) (lf 15100813457)) (node (lf 7449468967) (lf 69826438291535) (lf 7449468967) (lf 7449468967)) (node (lf 1564735) (lf 3211569) (lf 1564735) (lf 1564735))) (node (node (lf 29139004465171) (lf 62128917192721) (lf 12080627764) (lf 29139004465171)) (node (lf 125906229469349) (lf 1013431976714698912) (lf 125906229469349) (lf 125906229469349)) (node (lf 16174686377) (lf 1007667) (lf 16174686377) (lf 16174686377)) (node (lf 581699) (lf 3178845) (lf 581699) (lf 581699)))) (node (node (node (lf 1597587) (lf 647235) (lf 10940022812) (lf 1597587)) (node (lf 1543675913) (lf 1794139) (lf 876630) (lf 1543675913)) (node (lf 8560118009301034123428) (lf 132506789388457) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12416622761) (lf 139104060407996) (lf 12416622761) (lf 12416622761))) (node (node (lf 10134560903) (lf 7315497029) (lf 1335363) (lf 10134560903)) (node (lf 6375858199) (lf 15101304989) (lf 876646) (lf 6375858199)) (node (lf 7315365933) (lf 68726792429613) (lf 7315365933) (lf 7315365933)) (node (lf 12685107357) (lf 3178789) (lf 12685107357) (lf 12685107357))) (node (node (lf 112710479126669) (lf 14027448463) (lf 15771959336) (lf 112710479126669)) (node (lf 1351843) (lf 69825364418639) (lf 1351843) (lf 1351843)) (node (lf 1450033) (lf 132507191861423) (lf 1450033) (lf 1450033)) (node (lf 1564847) (lf 3350935) (lf 1564847) (lf 1564847))) (node (node (lf 10182836931262867980292) (lf 132505178579089) (lf 15033983072) (lf 10182836931262867980292)) (node (lf 8412526040113556504708) (lf 59930162520101) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3959857203) (lf 67076786634802) (lf 3959857203) (lf 3959857203)) (node (lf 1613893) (lf 3309933) (lf 1613893) (lf 1613893)))) (node (node (node (lf 2483101701) (lf 1794253) (lf 13087506460) (lf 2483101701)) (node (lf 1476558856) (lf 14832853147) (lf 1032278) (lf 1476558856)) (node (lf 483373) (lf 893035) (lf 483373) (lf 483373)) (node (lf 104466222637210) (lf 69827176415294) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 1140924423) (lf 15906611405) (lf 15302156388) (lf 1140924423)) (node (lf 6509830173) (lf 1826911) (lf 1032294) (lf 6509830173)) (node (lf 11611185293) (lf 139104396091565) (lf 11611185293) (lf 11611185293)) (node (lf 12685058221) (lf 3309863) (lf 12685058221) (lf 12685058221))) (node (node (lf 7674638256168252850316) (lf 7583965263) (lf 12080144436) (lf 7674638256168252850316)) (node (lf 29139809902597) (lf 14967062734) (lf 29139809902597) (lf 29139809902597)) (node (lf 11216124826914795126800) (lf 62129789599792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 855787295642878112) (lf 3162443) (lf 855787295642878112) (lf 855787295642878112))) (node (node (lf 12147925125) (lf 5839151123) (lf 1597542) (lf 12147925125)) (node (lf 10846892702916925472774) (lf 55531914428452) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 32988906012708) (lf 8523833435) (lf 32988906012708) (lf 32988906012708)) (node (lf 1026932878448541828) (lf 3342703) (lf 1026932878448541828) (lf 1026932878448541828))))) (node (node (node (node (lf 1106053) (lf 6912794631) (lf 98965710602256) (lf 1106053)) (node (lf 188423) (lf 14765555860) (lf 16912449603) (lf 188423)) (node (lf 26940786663461) (lf 61029808365639) (lf 26940786663461) (lf 26940786663461)) (node (lf 103366442524820) (lf 68727664902236) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 11074183301) (lf 1925339) (lf 10469859356) (lf 11074183301)) (node (lf 119859250946194) (lf 68725987057741) (lf 131956428636256) (lf 119859250946194)) (node (lf 1925295) (lf 1958123) (lf 1925295) (lf 1925295)) (node (lf 33538661785629) (lf 3227907) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 73733) (lf 6375989319) (lf 16912769148) (lf 73733)) (node (lf 6509830161) (lf 6510338135) (lf 1925246) (lf 6509830161)) (node (lf 4228259887) (lf 62129856897103) (lf 4228259887) (lf 4228259887)) (node (lf 16980091037) (lf 3309867) (lf 16980091037) (lf 16980091037))) (node (node (lf 1220629) (lf 7584096337) (lf 12080431156) (lf 1220629)) (node (lf 88255274378863047984037892) (lf 53332622934048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11879686289) (lf 1085497268139327664) (lf 11879686289) (lf 11879686289)) (node (lf 103366442483872) (lf 3342667) (lf 103366442483872) (lf 103366442483872)))) (node (node (node (lf 1335431) (lf 4698177544) (lf 15771762704) (lf 1335431)) (node (lf 5838659591) (lf 47834259308566) (lf 15033172054) (lf 5838659591)) (node (lf 26391030841352) (lf 60480052543526) (lf 26391030841352) (lf 26391030841352)) (node (lf 1515701) (lf 16980476124) (lf 1515701) (lf 1515701))) (node (node (lf 2617434119) (lf 6241787981) (lf 10470015004) (lf 2617434119)) (node (lf 4228128791) (lf 12839492372788972978204) (lf 15772450916) (lf 4228128791)) (node (lf 7315267629) (lf 68727060930605) (lf 7315267629) (lf 7315267629)) (node (lf 11658617006051033448476) (lf 3326211) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 335881) (lf 7449731087) (lf 11274993704) (lf 335881)) (node (lf 303139) (lf 69825364451415) (lf 303139) (lf 303139)) (node (lf 7449600047) (lf 69826438291503) (lf 7449600047) (lf 7449600047)) (node (lf 8523341883) (lf 3326257) (lf 8523341883) (lf 8523341883))) (node (node (lf 1946329093) (lf 101553901350691461298487312) (lf 704579) (lf 1946329093)) (node (lf 125906229436549) (lf 1013431976446263456) (lf 125906229436549) (lf 125906229436549)) (node (lf 132503030800529) (lf 811091) (lf 132503030800529) (lf 132503030800529)) (node (lf 680003) (lf 3277149) (lf 680003) (lf 680003)))) (node (node (node (lf 873787397950718084) (lf 12175328519692063703106) (lf 92369446043676) (lf 873787397950718084)) (node (lf 2214764553) (lf 6376104027) (lf 1925206) (lf 2214764553)) (node (lf 8560081976655523119240) (lf 15638233256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1531963) (lf 139104060407996) (lf 1531963) (lf 1531963))) (node (node (lf 11208302727) (lf 7315628109) (lf 704547) (lf 11208302727)) (node (lf 423372451980951566) (lf 123709890863261) (lf 1925222) (lf 423372451980951566)) (node (lf 11879686309) (lf 110016382146554406048989228) (lf 11879686309) (lf 11879686309)) (node (lf 16980091067) (lf 3309861) (lf 16980091067) (lf 16980091067))) (node (node (lf 113261375774854) (lf 16040714383) (lf 131952670539816) (lf 113261375774854)) (node (lf 1368227) (lf 6376054863) (lf 1368227) (lf 1368227)) (node (lf 62125695688745) (lf 1974385) (lf 62125695688745) (lf 62125695688745)) (node (lf 12819341489) (lf 3178821) (lf 12819341489) (lf 12819341489))) (node (node (lf 12147925139) (lf 132506252353681) (lf 15301640259) (lf 12147925139)) (node (lf 1368103) (lf 59930162274341) (lf 1368103) (lf 1368103)) (node (lf 3557187603) (lf 8523849851) (lf 3557187603) (lf 3557187603)) (node (lf 6778626117) (lf 3211631) (lf 6778626117) (lf 6778626117)))) (node (node (node (lf 4630683653) (lf 1925325) (lf 10469687324) (lf 4630683653)) (node (lf 2147663880) (lf 1810525) (lf 125359358771296) (lf 2147663880)) (node (lf 10994736881380318609442) (lf 909419) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1548349) (lf 69826371108926) (lf 1548349) (lf 1548349))) (node (node (lf 2751537159) (lf 1695823) (lf 835619) (lf 2751537159)) (node (lf 270353) (lf 69825498701915) (lf 16107044971) (lf 270353)) (node (lf 12684992653) (lf 9298240007368015970476) (lf 12684992653) (lf 12684992653)) (node (lf 12685058205) (lf 3326247) (lf 12685058205) (lf 12685058205))) (node (node (lf 7674638256168252850312) (lf 6510223437) (lf 13087703092) (lf 7674638256168252850312)) (node (lf 55528894308389) (lf 1843297) (lf 55528894308389) (lf 55528894308389)) (node (lf 11879702697) (lf 62129655382064) (lf 11879702697) (lf 11879702697)) (node (lf 104466222612656) (lf 3195211) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 810733704834072708) (lf 12470404365078690807826) (lf 1925187) (lf 810733704834072708)) (node (lf 10847144907794593103878) (lf 129757943210180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 32988906012692) (lf 8523833403) (lf 32988906012692) (lf 32988906012692)) (node (lf 5839118407) (lf 3252619) (lf 5839118407) (lf 5839118407))))))
set_option maxRecDepth 65536 in
private def p2733205 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe72267c2030515 0x4f405544d186ee 0xdac1ce44d38276 0x135e163829089ab) (w 0xe6a26cc2030521 0x12c04f44db868a 0x137e1b9828c89bb 0x135a270c3770715)) (q (w 0xbc418644d78112 0x139620183de89c7 0xa2c273c36b0731 0x5960b2812889d3) (w 0xf92275c33b072d 0x47c10b83c707e2 0x13be03b818689db 0x92e125824f09d1))) (q (q (w 0xf22127c1c10725 0xbf21e4c11f0762 0x4040c644e986e2 0x13ce194839689e3) (w 0x47a1bec37d0739 0xd141cf43c7878e 0xaa40d5838a89eb 0x13e606f817c89ef)) (q (w 0xa2a27dc36d0715 0x99c17444fd858a 0x85c27283f689ff 0xffc1d344e586a2) (w 0x4a2280c0050786 0x4a20dcc1b90392 0xba20ddc1bb0396 0xec41d741cb859a)))) (q (q (q (w 0xec60e981e0875f 0x842281c26705d5 0x842282c04f04ce 0x22404f4507809e) (w 0x9b613682e88a13 0xe9e1d483a70009 0x83a1d4c25906c9 0x20404d450b809e)) (q (w 0x143e11a83868a1b 0x47a0eec16b03b9 0xf0c08f45018a02 0x14461b482f88787) (w 0x4a21f0c3e1042d 0x4ec0c345138366 0xe8c1d080048a2b 0xe8e06282e68743))) (q (q (w 0x282284c0c10a11 0x13c04f451780e6 0x146e06f810c8a33 0x5fa28ec4fb02fd) (w 0x13da28fc0710356 0x13c05044f786ee 0x148e16684d08a43 0xe22292c04f0a35)) (q (w 0x144a293c32f0352 0xdc417d4513837a 0xb6414845298302 0xdbc186452b8406) (w 0xd141cc452d851e 0x2400380908a5f 0x7042618512800f 0x6d40e181288013))))) (q (q (q (q (w 0x6d6178830e8123 0x70e1a6834f09d9 0x242298c36f0621 0x14ce0f281e703aa) (w 0x58c09480910761 0xe621d8c53302d2 0xcac1c4453586ee 0x126c16c84cc8a6f)) (q (w 0x7540b481288a73 0x14ee0f081e703a6 0x4a229ec2b30725 0x7d417e453f83a6) (w 0x150e19d83908a83 0x14d22a2c2d909a1 0xebc0024547868a 0x15261bb8386875f))) (q (q (w 0x144a2a5c1630a25 0x15360f381e503aa 0xc4a2a7c203051d 0x3bc0c445518406) (w 0x154e194836281df 0x63228ac5150311 0x2b22aac0f7039a 0xbc418845578046)) (q (w 0x4a22adc2030ab3 0xe6a2aec1c5036e 0x152c29d455f86ee 0x7cc0fe454b8a9a) (w 0xcfe192833e83fb 0x3ca1a0c3250681 0x35407840f381aa 0x3d606a80f481e3)))) (q (q (q (w 0xcda19cc31d0671 0x34407e4337863a 0x3fe06880fe81fb 0x7ea13fc1ef04fd) (w 0xc7c1a941fb83d6 0xd4618f835086a7 0x14aa067c0cf01cd 0xb5412540e78112)) (q (w 0xe8e15483a28497 0x120e1c31f0385 0xe9400243ad875a 0x161d58004874b) (w 0x47a1d5c3c1023d 0xf7410b411f878a 0xf161ef82168783 0x85a1eec3e3042d))) (q (q (w 0xf9c10b43df87ca 0x9fe1f5827e842f 0xf021d5c4010755 0x100c1d243c18802) (w 0xf1620183c4874b 0x121ddc3ff0775 0xfec08f400587f6 0xf761fd83dc823f)) (q (w 0xeb21ecc3f107b1 0xfc41ef43ad87e2 0xefe1ea83be87bf 0x5a1e7c3d5079d) (w 0x7cc00b42218442 0xf56240801683e7 0x5a0f4c1e9002d 0x89400b421b8436)))))) (q (q (q (q (q (w 0xf8e2268016844b 0x5a1f2c479002d 0x123400b43e78912 0xfc6242801687d7) (w 0x5a1fdc471002d 0x11d400b43ff88fa 0x100e22f80168803 0x5a204c409002d)) (q (w 0x541144017883a 0x360068228802b 0xf52008c0110451 0x10d40f442298886) (w 0xf5621883e283d3 0xf9a1f1c43d07c9 0x11241f543e5888e 0xfae22283f087cf))) (q (q (w 0xffa1f8c43907f5 0x10ec20043fb8882 0x1006219840287ff 0x5a201c4050811) (w 0x37c2944017882a 0x37c274817c880b 0x5dc0ba85008813 0x60c0bf80dd083b)) (q (w 0x117e1018466889b 0xa4413e8205074d 0xd142334471851a 0x124088447588d6) (w 0x5840b3853e88f3 0x7920b3c1e703c2 0x15740b0847d83aa 0x7d4143448182ce)))) (q (q (q (w 0x12260138184890b 0x123617d8369070d 0x140607c80fb0a01 0x2821bec2bf06f9) (w 0xb04173406f80de 0x14fe15f82e68a53 0x14fa2a6c18f0309 0x13c08842a38546)) (q (w 0xbc41a2830c8a7f 0x158e0e7839c8ac3 0x11dc243832b05f1 0x14da2b2c1eb03e2) (w 0xf440d7456786ee 0x8ec01281fc835f 0x9603d80ad050e 0x69411dc37b0715))) (q (q (w 0x51c0a4839a87a3 0xf041f98338828f 0xeac1e54339863a 0xf041f443cb82ba) (w 0x15a60c7818687d3 0x15ae0f681eb0a15 0xe1a2b6c32105f5 0x1446199822d0a22)) (q (w 0xb9a17ac2f506e9 0xc4188456f8182 0x15c617882fa8063 0xc22b9c1c10ad1) (w 0xbc417c4031805e 0x15de027810c8aeb 0x6122bcc25b07c1 0xe622bdc18f0382))))) (q (q (q (q (w 0xc2191c323063e 0x9141cc457d85e2 0x15b22bfc2c905d2 0xe0c17a456d863a) (w 0xe0e01481f285eb 0x3ca2c0c2690425 0x15cc0138397067a 0xf92013c1c10af6)) (q (w 0x111c004458380fa 0x3541c140098382 0x16161fc83508707 0xb9a2c3c37f0735) (w 0xfd419b4589859a 0xff41a8458b87be 0x6fc03d85688b1b 0x1646154841f0b1f))) (q (q (w 0x54006801107e1 0x16442c44593892e 0x7540ef4591893a 0x165e14f83928b2b) (w 0x126c2c485998382 0x1626060849d0b22 0x84a2c8c25b05d1 0x7e4107459b809e)) (q (w 0x167e17882fc8b3b 0xf7a2d0c29f05cd 0xf821efc2c9057e 0x27a2d1c2c9057e) (w 0x99417540b5816a 0x5a40b1812884cb 0x169613482e882d3 0xe1a2d1c5a30731)))) (q (q (q (w 0x12240c345a786f2 0x6d4083835a8913 0x734291410785f6 0xbc41a28106836b) (w 0x148e0258580820f 0xbe22c0c07b0315 0x7f22d4c1f70666 0x90418642398472)) (q (w 0x7c417c45ab848a 0xfdc1a942f983d6 0xb2e16582e88b5b 0x16922d7c2c705cd) (w 0x2040c645a5818e 0xe601c80568b63 0x11f22d9c33b071d 0x14ec0db855d02d2))) (q (q (w 0x14c629884ce8a77 0x734040818d01ee 0x80c26885b589b2 0x16e607b818c8b6f) (w 0x11c4042808b075d 0x9422ddc3e1042e 0xd240ff824b8496 0x1206066848084a3)) (q (w 0x26a2dec0c505d5 0x170606285bf80e2 0x170e0f781ed09f9 0x17160f781ed051d) (w 0x83a2cfc0df0b3d 0xe5a0f5c1eb03da 0x71c1c945c7838e 0x172e15d83948b93))))))) (q (q (q (q (q (q (w 0xbb202cc059013d 0x7b414545cd8196 0x31c13645cf83de 0x174e15a82ec8ba3) (w 0xd721b3c16d06cd 0x7b4186426b84d6 0x11ca2eac34503e2 0x15403045d78b86)) (q (w 0x94e129836080ab 0x3c21b0c14d06a5 0x3b40c245d9827a 0x5960af81648bb7) (w 0x156c1018109041d 0x8dc14b82168213 0xa601480f0846f 0xc34188814d01f9))) (q (q (w 0x177e05d85be8bbb 0xe2a20ec41d02fd 0x4cc1c645e18352 0xc422f1c1a902fa) (w 0x13c28445e58406 0x34c06885e48a13 0xa1a068c43f086e 0xca417d40d38a82)) (q (w 0x10fe273828c886f 0x832273c2b3071d 0xf7413f4541846a 0xddc16283988bcb) (w 0x6540d985da8bcf 0x176e06180a08367 0x13ca2f4c0c10b5d 0xb1417344f3833e)))) (q (q (q (w 0x17b611782ae8bd7 0xba22f7c19f0725 0xdac27e45f18182 0xcfa2bfc57f0482) (w 0xc7411b423d847a 0xcfe0c7854a846f 0x1442128c2d504a1 0x9741284511845e)) (q (w 0x976074857a84a3 0x4322a5c0e50301 0xea22f9c0fb007e 0x21414743a98686) (w 0xc3213ec20304fa 0x17de17885f58406 0x72619e81c9072d 0x17e616682c70939))) (q (q (w 0xb9a2fdc36f0519 0x8f417f45fd8bf2 0x54201423d8502 0xa062078011001a) (w 0x9ce13982b705d9 0x10fa13fc29904fd 0xa3214cc08905b2 0x13b215bc08905a2)) (q (w 0x17fe06882cf05aa 0x1806174822f05cd 0x11320e1c0d10385 0x344280444d81a2) (w 0xe8606883a08a03 0xe92002c0d10009 0x3441d743a581a2 0xe9e06883a6875f))))) (q (q (q (q (w 0xf1a1d6c0d10759 0x3441e443c781a2 0xf0e06883c28793 0x47a1d5c0d10755) (w 0x344238411f81a2 0x13b606884ec88e3 0x16ea1e5c0d10795 0x34420e45bb81a2)) (q (w 0x10761ee83ee81a3 0x9a420845ed8bda 0xf0c1dd80fc8c07 0x3400883fe81fb) (w 0x85a302c4a5002a 0x7fc1064607875e 0x37c0c0460984b6 0xf041f682ac8c17))) (q (q (w 0xe6412183588c1b 0x6440c2460f8692 0x136e1bb84da8c23 0x184e16c80890519) (w 0xe4230ac0df0221 0x5c42604391864a 0x15142c94617881e 0x88c10f83910986)) (q (w 0x75c0e684c7044e 0x185e024861683af 0x11e230cc0bf013d 0xc940aa830501b2) (w 0x89c11181710502 0x80c2c94305843e 0x89c111821f041e 0x115418281f5009a)))) (q (q (q (w 0x89c11181710502 0x13c22a404d843e 0xd141668534860b 0xc9418c830088f3) (w 0x98c1d385a28c37 0xd7407d806d06da 0x1814085818302fa 0x11a407882b30032)) (q (w 0x7041c7819f0852 0x87c0928391038e 0xc9418d82270446 0xd1406c845508fe) (w 0xbb418c823c8033 0xd7415e825905de 0x130409280cd0732 0x1812036c4c306ee))) (q (q (w 0x64261806d08f2 0x55430d84c7068a 0x5cc1138223043e 0x1342608127024a) (w 0xcbc2764019895e 0x1b619284e6809b 0x87c11182270b25 0x37c0c7846882e7)) (q (w 0x11540aa83050222 0x241c8423d8032 0x185a131c1270986 0x5542b881110656) (w 0x422177c4550032 0x6140cf838905ee 0x130a084c0d906ee 0x42606c81090af6)))))) (q (q (q (q (q (w 0x15ec17bc48901e5 0x42417784c30012 0x5cc1798127024a 0x2622a8019098e) (w 0x3dc0c680810a55 0x131c0eb81550216 0x115400c80df02e6 0x2611e800908d2)) (q (w 0x5ac140815504d5 0xd1410f82270446 0x131c004816d0982 0x3640694009896e) (w 0x4c409a82fa8033 0x42626a84ce81a7 0x42e0ba81770a01 0x16c2092c2030a61))) (q (q (w 0x37c2b84127839a 0x5ce1bb838882d7 0x75e2ee83ad0779 0x1582113c0c50141) (w 0x6fc214423d8406 0x2405c80c503ce 0x133c1b785f484d7 0x3840fc82fc8503)) (q (w 0x79a070c3e1074e 0xaa421480c9037e 0x129413c826b05d6 0x9640048223043e) (w 0x72a131c263032a 0xe440e38429018a 0x6d40f241cb894a 0x130c27b84290192)))) (q (q (q (w 0x98c0c984690396 0x131c252827904b2 0xc9419383630446 0x125a0dac21f0012) (w 0x115428381cb8406 0xc9c1b18259036a 0x12dc00483250982 0x12c0e58210836b)) (q (w 0x12dc0da8277081e 0xc94193836304b2 0x16da004c4c10012 0x1ac30341b5858a) (w 0x87e0ba817c8397 0x88e164834d0731 0x80c13d82cf0515 0x9ae1f4826e84c7))) (q (q (w 0x9be07d820b0ab1 0x97c109823305d5 0xbbe0e385ca84f3 0xbee1bc8297070d) (w 0xeba17ec0c109fd 0xa12042c0850116 0x68c1c442858526 0x1b4252430586f6)) (q (w 0xd2c1e1406d8986 0xc9609684ec8637 0x1b425b8547098d 0x2600482fd0012) (w 0x131a036c205074d 0x22404d420585b2 0x814004432780ce 0x8bc1ac4009892e))))) (q (q (q (q (w 0xd8a102c32d070e 0xda4187432f84ee 0xe461a2852f06d3 0xc3a132c2a704c9) (w 0x272187c14b029e 0xa3a1dec03f0116 0xfa604283af0416 0x3fa207c2490a69)) (q (w 0x3fe0868111028a 0x12fa1bdc37b0711 0x47c1e9435986b2 0xc1c1ba411f8362) (w 0xe442aa84f48363 0x3fe1dc80fe860f 0x4421c8c37f0ac5 0x6641ce412f825e))) (q (q (w 0x55c1e1439d86fe 0x68c10f415782b6 0x8e01185d882b7 0x87e06d81a70305) (w 0x4421e9c177075d 0x2409444298266 0x6ee00481ba8253 0x24222ac0090a25)) (q (w 0x2429940918012 0xcfe004833e88d3 0x6e223cc0090ab9 0x2400641b98012) (w 0x59e0048166801b 0x52008c0090021 0x240b440158012 0x11fe004853a82d3)))) (q (q (q (w 0x12021d8c0090761 0x240b244818012 0x5962dc810c8013 0x220d7c3ab035d) (w 0x7860f381e103a6 0x6dc23c800908f9 0xc42ee41e783c2 0xe2c1b6817c88fb)) (q (w 0x125e04485de8913 0x129604480bb0135 0x1772257c0ed0c21 0x71c0f044b785e2) (w 0x12da260c1930196 0x4400b43b98772 0xa6a006c00d002a 0x74c094401186f2))) (q (q (w 0xa6e2b984a8802b 0xde606a857b088d 0x3d200ac1d50029 0x3d6089811b062a) (w 0x83208dc34b06b5 0x57c048420d845e 0x6ba0f0c1e108d2 0x8be0a781af826a)) (q (w 0xd8a1a5c01509e1 0x51c08d435586aa 0x136196804c8237 0x27225bc0cb03c1) (w 0x12da261c08b0082 0x82430344b78326 0x4c408f44c78416 0x540ef41318332)))))))) (q (q (q (q (q (q (q (w 0x139e0c9816d067a 0x1132134c2690421 0x13cc202421f843e 0x57c0ef44058306) (w 0x97612e801489e7 0x27a028c03500a1 0x6ec1c9403f807e 0x10e021810e8377)) (q (w 0xec215bc27b056d 0x64c0f043b18196 0x79e0c981e683c3 0x131a026c31d0099) (w 0x12c05044c783da 0x13de06e818089eb 0x10120dcc1b90725 0x324234440581be))) (q (q (w 0x6ec0b181e28a27 0x15fc174452b838e 0x224027809c8a63 0x4a60a881288a67) (w 0x3615882b90019 0xf1a0a8c2c50b41 0x13a229dc1a1034e 0x396072854b03f2)) (q (w 0x1712274c17502fd 0x16120f5c1eb012a 0xa4421f84710492 0x3fe1d280fe8a97) (w 0x84a2aac29f0bd1 0xf5c0fd4097812e 0x158e116820e8abb 0x172201fc08b007d)))) (q (q (q (w 0x53c26a45858576 0xa362a5843f051a 0xd7c1ae83310635 0x55e1f0815704c2) (w 0x23e1d3808f08e1 0x180417482a30af1 0x102403384848547 0xf242c6431b880a)) (q (w 0xd7610184d68663 0xa2a1afc4970849 0x1434278440586de 0x5b40ca81de8813) (w 0x6540748184890b 0x8e611c8286830b 0x128226ac497085d 0x118c228849f02d6))) (q (q (w 0x1c41de821e82d7 0x17bc18d41438286 0x34626180d0843f 0x32c0dd81d50a55) (w 0x10c41598497082e 0x17bc159831a8377 0xea4283431b8566 0xc5c233845f0bee)) (q (w 0x108a18bc4650896 0x71c18d83a9892e 0xbbc24b84208637 0xd52177c4630676) (w 0xd560db847902d2 0x7042bd818f05ed 0xc9e05d832685ef 0x7042a143bd8ae6))))) (q (q (q (q (w 0x10c623c8392882f 0x64c00a80bb0811 0x102621d84310242 0x10840e384e70b8d) (w 0x10ec14280670812 0xac415c8604850b 0x137215cc5b30563 0x39406840c38186)) (q (w 0x3d2068c18301c6 0x404278800700a2 0x5b40c98481002a 0x1fc11c40518242) (w 0x4c1598585071e 0x70430840e38016 0x50c23540f581aa 0x93c0cf84790856))) (q (q (w 0x115c15983930b0a 0x8e622284bf0906 0x11e4217814308d9 0xe4c2c2824f033e) (w 0x112424584c50566 0x10ac24b846a8287 0x50e0a1845a871f 0x11b2204c4b709a9)) (q (w 0x2ec0504457849e 0x34c19c445f80e2 0x167c27c857103ee 0x116a19cc2f101be) (w 0xd3419c446581ce 0x133c2fb837304f6 0x130e28484648903 0x130e261850908a5)))) (q (q (q (w 0xb3c10b83d30671 0x9bc240823503f2 0x8fc250816b0b3e 0x114410f82b10956) (w 0xe0426184730946 0xea20b5c17906ae 0x7220b5c16b0b0a 0x72623682f70aaa)) (q (w 0xc5a0fcc0c50849 0x87e2d2840702e2 0xb1410f85990bd1 0x27a0e4c16b0392) (w 0x2e4290421f8176 0x118c14d833f00ce 0xe040e4843b08a2 0x31420a416b82d6))) (q (q (w 0x16cc14f85ae8393 0xa6e05e842e846b 0x8d42d982b18576 0xd54062800c846b) (w 0x150c15d81c90576 0xb9c17282590676 0x8d416285b3053e 0x105c177400d82d6)) (q (w 0x1062006c00d02d6 0x10aa05ec1c7017a 0x5ae0fc8345018a 0x13fa0e4c00d0995) (w 0x7260e481f9858e 0x7260e481c70535 0xe4a0fcc1f90995 0x340e481f90562)))))) (q (q (q (q (q (w 0x125c15b85ec8393 0xc8c2e1838103f3 0xba42bf860105ce 0x11d414c4235858a) (w 0x5fa11ac1c1046a 0xe6421f836d0126 0x71c0cf82c502d6 0x72411a81c1017a)) (q (w 0xdac267400d801a 0x165c17340bd8a5e 0x3600681c9058a 0x320b5c32905fd) (w 0x125c231400d8182 0x340e384210382 0x125c1de84628393 0x7241c94235801a))) (q (q (w 0x3411a84210576 0x7261a28298801b 0x236238808d011d 0x212047c41d055d) (w 0x1140374235808a 0x116022851680df 0xa6e1a3820909c5 0x32157c3230989)) (q (w 0x2340ab42b185be 0x11f414841578722 0xb3e267820306de 0xbbe10b8085013d) (w 0xf8217bc1d1073d 0xdac13d83bb0446 0xbfe19184cf059e 0xc8e18f85f70969)))) (q (q (q (w 0xce618e831f06b1 0x156c1e2814d0b59 0xeba191c3230bee 0xc321a3c07300d6) (w 0x17b2144c36f0512 0x125c15b84d70412 0xabc17482e70c02 0xbfa1aac3810b9e)) (q (w 0x117415881050c02 0x7e217fc35508da 0xb9c30084bd0a62 0x12d4233847b05d2) (w 0x7e6163838105fe 0xbfe0e0825d0909 0xac40fc838106f2 0xbc421b839486ab))) (q (q (w 0x15ec25780d90962 0xb9c14f83550382 0xb1c27f81f90562 0xde417f84b886ab) (w 0x7e415883550702 0x7e606082c709fe 0x112a158c2030a15 0x5a418b41bb8376)) (q (w 0xe4c0db831b0866 0x6de00681bb0566 0x6dc0ddc2b30b65 0xacc01341b7801a) (w 0x13aa013c00d036e 0xacc0db80270382 0x11942294027801a 0x50c0e48238836f))))) (q (q (q (q (w 0x27403981568287 0xb640278089056e 0x12e423384bd04a2 0x9c0a1847b096a) (w 0x93a013c1b7001a 0x9c00681438566 0x3f4020845e801b 0x1c406881a1034e)) (q (w 0x9e2518473020a 0x9a068c43b05fd 0xbc42fa855b029a 0xaec21080d108c6) (w 0x7e4006849f050a 0x3462248408804f 0x5e415980510861 0x10ca071c17901c6))) (q (q (w 0xbfc02840f581ea 0x3407180f50862 0x12aa013c0270566 0x127c25382030ac2) (w 0x8f41c7405183f2 0x38e0bc84090982 0x38c222823d0891 0x3d611e846a81c7)) (q (w 0x3d20abc2b308ad 0xacc0718157049e 0x724259405180a2 0x9c00680510962) (w 0x146023859c804f 0x38e045820b0521 0x3d6101827d03ad 0xae20d3c5d50905)))) (q (q (q (w 0xcec0b6836704a6 0x7e425541d7862a 0x7e40eb84a70392 0x34607380d103af) (w 0x9c068815703ad 0x7242354157801a 0x75c0dd82b3049e 0x34013815701a2)) (q (w 0x1104260835e804f 0x344127846681a3 0x7e425082b3001a 0x22410f400d804e) (w 0x6720abc04f01a3 0x2ec290419d83a6 0x726044809c8377 0x74e25f82670671))) (q (q (w 0xc32077c07d01dd 0x10120ebc321063e 0x13c20fcc5ab0486 0x7141cb420b8326) (w 0x3421c41c5867a 0x1c42c2841e843f 0x146c0a281108473 0x107a088c0df009e)) (q (w 0xacc05080bb0b92 0x113c02784610472 0x16fa0a1c00d0286 0x76423c84f10102) (w 0x107c0c984610a7a 0x10e40f380b9096e 0x6e20ecc00d0286 0x7640e0825d09e6))))))) (q (q (q (q (q (q (w 0x50c0c9800d0872 0x12430c41438566 0x27c00d809a8093 0x17e066805e8037) (w 0xc420dcc2a1042d 0x15f404f802b005a 0x65422a81868057 0x766119820c805b)) (q (w 0x13b20f3c0d50601 0x49c296420d848e 0x1102093c34509b6 0xb3417e42398406) (w 0x9460df8580847b 0x5a129c2a10b4d 0x63c0c48067094a 0x3c005843901aa))) (q (q (w 0x354128425d8026 0x64c09340d584ba 0x79c1fd83190406 0x14dc1c4843d0652) (w 0x11241bb80d706ae 0x4c005800d088e 0x52c2a84251801e 0x136c2a382050bfe)) (q (w 0x6a40d18441068a 0x10d4224837704a2 0x111c06a84010886 0x3c009800b001a) (w 0x94624b801681ab 0x4c00780d507e1 0x155414140d58016 0x164c0f986050526)))) (q (q (q (w 0x354112821b0442 0x6ac038851c84bb 0xa0e14f82b5002e 0x1fc06a84b707a9) (w 0x7cc0bc8283050e 0x8842c9800d07ca 0x97406a82250436 0x7340c8818c80ff)) (q (w 0xc4c26d808101ee 0xd1429782890a9e 0x341f283770406 0x89410d82210b26) (w 0x46c276417981aa 0xaac15281a5035a 0xf9c0bc83fa8237 0x1fe1ea807f0802))) (q (q (w 0xad414380670391 0x86c110859303e6 0x5e602780d5044a 0x5e40c8c0d1002d) (w 0x164c03f804f04ba 0x354112821b0442 0x9ec17d828a80ff 0x5e61b5828e81ab)) (q (w 0xf2402681ad0711 0x56421483888393 0x46c29b4159835a 0xcac1bb85490c1e) (w 0x6b603583a48237 0x3d6023804101e9 0x86e12f82a705d5 0x88603881ab0305))))) (q (q (q (q (w 0x324030825500b5 0x5860b08090844b 0x956277810307cd 0x2ec17880f5013d) (w 0x41407684b3097a 0x163c21780810916 0x163c0ab842e84bb 0x127412e815788b6)) (q (w 0x18c03280aa84bb 0x16c112803880c7 0xe60908137027a 0x54078819303b9) (w 0x1c05f84130072 0x26c04e80b90076 0x88421780810892 0x127400684cd08da))) (q (q (w 0x131c26b403981b2 0x324255841304ca 0x12f40f080b90196 0x10bc262844901e2) (w 0x36400684cd0442 0xf8202dc46d056e 0x135c1d382e90482 0x104c01e85f904ca)) (q (w 0x32c064809f0956 0xadc24584c50172 0xa74053403d893a 0xf42698063015a) (w 0x20402d8123027a 0x342668221085e 0x1ac03380d9093a 0x1c236803900e6)))) (q (q (q (w 0x122411b8388800f 0x1cc14783e9048e 0xdb41b9817709be 0x67c25e817d0306) (w 0x20412e846d000e 0x3426680d90916 0x16405b4007893a 0x734209808905d2)) (q (w 0x77c28980b90bf2 0x12ac0b6849d03c2 0xe60c984490762 0x3242fc826d0825) (w 0x132c22481e10172 0xf425b84aa807b 0x88421784490072 0x127400684cd08da))) (q (q (w 0xd2c048403981b2 0x11240c980390276 0x13342368221085e 0xe606c849d001a) (w 0xa414f8067050d 0x67c09d84890306 0x36400684cd08da 0x104c04480488053)) (q (w 0x17a4255403d8192 0xf4056829f056a 0x342668221085e 0x19c299403d81b2) (w 0x116c0118029007a 0x8e24e846d0072 0xa601181570939 0x13c40c6845504a9)))))) (q (q (q (q (q (w 0xa407480eb002a 0x11240038023031e 0x8e11681fa800f 0xa60ca816d0229) (w 0xe6096812b0305 0x14d201ec15300ad 0xab41c340498686 0x7440e781c9009a)) (q (w 0x15e10b83dd07de 0x81c107405986ee 0x11a40b0816680b7 0xf612b803c80c7) (w 0x1960238041074d 0xb92053c2cd0be1 0x14d2055c2c904b6 0x13840cc8387045e))) (q (q (w 0xcba05bc37709a2 0x31405b40e982e2 0x3c6166856e816f 0xb9a090c30f0735) (w 0x96c16540b7816e 0x4ae03981ac8247 0x4a209bc24103f1 0x107a094c19b0272)) (q (w 0x21c1d3413980e2 0x34243413b8106 0x55e03f83ea82a7 0x176a0b0c199035d) (w 0xd84271419b80e2 0x8c42a041ad8ab2 0x14d20d7c1d90a92 0x77626881d9829e)))) (q (q (q (w 0x6120fcc1d50415 0xc740b04185837a 0x6f618f833082c3 0x3d2046c5cf0119) (w 0x64c08a40f5809e 0x2940ce420b82da 0xab42a440918122 0x85c1bb804d0392)) (q (w 0x103a026c3c107da 0x90c29a40a5848e 0x9c216419d848a 0x52c0a78312804f) (w 0x844011820e8393 0x6cc00481148047 0x2618a819501da 0x80c16285b50211))) (q (q (w 0x26c11a80a08367 0xcd406981728443 0x89616281dc81a7 0xf1403285630421) (w 0x8be1a983f707f2 0x7de0fb85110425 0xe2a11ac0890521 0x5861bb854902c2)) (q (w 0x90604482d90bf5 0x90e13382a90b79 0xa9c1728231070d 0x119c073846c848b) (w 0x95e22a825588c2 0x143a0e0c1c104a9 0x13bc2c142338466 0x6542238455005a))))) (q (q (q (q (w 0x20429c84d8805b 0x111c0c28015031a 0x96e00684bb032a 0x96c08081030059) (w 0xc9c2b4402d801a 0x163c216844708aa 0x20405d851884b7 0x163c216818f031a)) (q (w 0x62406c85768177 0x63c05d80f700ce 0x129412d845903aa 0x2ee24d858f085a) (w 0x13ea11dc1a30475 0x96e28f81ab0552 0x95212ec00d0991 0xcfc12a418f831e))) (q (q (w 0xdc01a818c84cf 0xde0b8805e806b 0x60a02fc58f04a9 0x6a40b981338266) (w 0x126c01680ba84db 0x2ee0068492805b 0x72a141c00d091d 0xdb41c441cb80e6)) (q (w 0x162412a428582fe 0x18e06480628513 0x17aa0dec2490379 0x92621180c50552) (w 0x157203dc07b04a9 0x6fc12a428b8782 0x3240b88054837f 0x11c039809c80ab)))) (q (q (q (w 0x5c616185908193 0x98611982610425 0x9520c4c18904a9 0x62c12a4187830e) (w 0x1e603c82548317 0x95203bc07704a9 0x65412a407d80fa 0x3ae0758254832b)) (q (w 0x952076c0ed04a9 0x15cc12a428f8a2a 0xa4e2bd82548523 0x95214ec54d04a9) (w 0x12bc12a4025804a 0xace2428254855b 0x9520c2c18504a9 0x3bc12a40298052))) (q (q (w 0xb6016825481df 0x952127c24f04a9 0x29410840098012 0x154c0b94255833a) (w 0x9ca0edc19f03b6 0x32c10c821d05ba 0xd4418580228433 0xf2411f83db07fa)) (q (w 0x24406e80db0b26 0x14fc0878615032e 0x78c0aa816902c6 0x7340a7834303b6) (w 0x173415e84d10a6a 0xad40a1849b092a 0x32c0f0844f009e 0x10e41d88219093a))))))))) (q (q (q (q (q (q (q (q (w 0x44427640918932 0xe2c2f081a30b16 0x8cc14a860d0a92 0x141c2cd8593014a) (w 0x864048825904e2 0x784227849d06ee 0x125416f80a90196 0x126c24c846f0872)) (q (w 0x12c0cd40918286 0x2a613b840b014b 0xaf407480490939 0xe2406682ed0652) (w 0x14741b6840b053e 0x2a409c851f014a 0x50c24d841f0356 0x592024c4990122))) (q (q (w 0x30c00a80d90102 0x1484033828f0312 0x622048c04b031e 0x124403382f10032) (w 0xa7c04080090132 0x95c27081f90202 0x124c00a82b3033e 0x2442278185093a)) (q (w 0x2e4066840b0096 0x17c133818f083e 0x10e40a1849b0092 0x1cc27b40098932) (w 0x6640a383248033 0x5cc307835b05f6 0xddc10285350abe 0xb4c16d80588093)))) (q (q (q (w 0xe9c30083e080b3 0x4ba048c0730126 0xfc1a3409381b6 0x134272403f8442) (w 0x7440e7823503fe 0xadc073829905b2 0x8dc1bd404d8a8a 0xf7c0ec837c8133)) (q (w 0xfcc1fa858b0756 0x2a61c283370156 0x113a055c2cd0721 0xb6c10b40dd836e) (w 0x5141b4411185a6 0xb54125412f828e 0x3720a2c19d069a 0x3b406e4147855a))) (q (q (w 0x46608c80dc81db 0x55619982330ae9 0x372026c2df0099 0x1320b1c3fb0562) (w 0xf9411581e90452 0x7cc22483f1001a 0x55c18a8162809b 0x8e4285416383ea)) (q (w 0xfc40f981f501ba 0x7cc06b83830416 0x7f41f8816302ae 0x6c2dd404d809a) (w 0x30404482c7056e 0x18240f482290037 0x1341ff81f50456 0xeba0b1c3f103fa))))) (q (q (q (q (w 0x1ac039806500b6 0x67c10b83e10316 0x15240b982a70542 0x112403383770446) (w 0x1341ff83fb0652 0x8a40f481f50706 0xac41f8405b83e6 0x79c18a816581ba)) (q (w 0x7d40ab83fb00b6 0x37202dc1f302c6 0x79c11883150b36 0xf9c2a483290152) (w 0x55c28e81a90346 0xbcc0f4822900fe 0xffc0fa816303e6 0xb8c29040a9809a))) (q (q (w 0xb8c10941698b36 0x5bc08b803b0142 0x2a40b480dd062a 0x100c06b838302ae) (w 0x7d40b181f30a46 0x372026c04d07fe 0xc5401440a9832a 0xfec026816501ae)) (q (w 0x7cc1c181f502ae 0x111a014c05b02c6 0xa60f98029043e 0x1361f2800d07e1) (w 0x15201bc277006d 0xc7c272405584ea 0x35e18e858a80b7 0x51208bc149025d)))) (q (q (q (w 0xbc4015412f8412 0x5160af80dc8057 0x3720a4c16d01b9 0x64c06e415f862a) (w 0x3ae07580dc82c7 0x372080c10101b9 0x45406e41038206 0x37608980dc822b)) (q (w 0xc62079c10501e5 0xc7c1174105820a 0x59615085288227 0x9e4091813b07c2) (w 0xc0a022c045013e 0xd3c090416981da 0x5a60af81688243 0xd941b1815f0681))) (q (q (w 0xdc030803d00a6 0x100c02a814904ee 0x2e405f803b009e 0x125c04d809d002e) (w 0x1341c081570112 0xa4143401787e2 0x94200bc01700ce 0x5e1f88017056a)) (q (w 0x5c1ff85e907e1 0x6c0608122806f 0x8a40f48037054e 0x5c1ff83f1009a) (w 0x9ec1f483fc802f 0x9f41018323035a 0x27406180748037 0xf7410b83b3010a)))))) (q (q (q (q (q (w 0x6c0d9826304d6 0x3d405482110b56 0x80c13e85a900a2 0x5c03f822903d2) (w 0xfc402683fb05e2 0x4bc13180e0806f 0xfec178826f04fa 0x7a41f3804f03ee)) (q (w 0xdc1f8804d0452 0x17c0c8403787c6 0x5c01b8169009e 0x5e1f881570052) (w 0x1cc04e801d0301 0xa61ed8022803b 0xce030803300b9 0x14e424d80bd0975))) (q (q (w 0x7404640378992 0x7741e1808909be 0xe4415783770a4e 0x3401b401d85b2) (w 0x16200ec357003a 0x136c2a38205092a 0x3fa01bc377068a 0x2740bb810b005e)) (q (w 0x13c06f860b01ca 0x8b4135403b8a4a 0x14e0768188809b 0x19202ac1a309d1) (w 0xc3c106405984fa 0x70c1cd84e30a6a 0x38a030c37705e2 0x4dc00d4075858a)))) (q (q (q (w 0x3d42d480510422 0x16ea00dc2f10406 0x133c1b9827b0032 0x1fe01a80dc8033) (w 0x3f2046c0f70aa1 0x3ec02140bd829a 0x1e42ab818a8087 0xe2c09a838680f3)) (q (w 0x30402780448187 0x2c0078016808b 0x12c134400b8026 0x4e2e0842c801f) (w 0xc1206ec065041d 0x11e206fc11d01ae 0xbdc27640e18202 0x4c40c040e38386))) (q (q (w 0x81c0e540e582fe 0x58c2ca40f78402 0x840fd40fb828a 0x2c0b1806281ff) (w 0x2c0b183b08203 0x63407081de8217 0x43a070c00b02c6 0xb0407b411d8796)) (q (w 0x4c600582568247 0x59a09ac00b04cd 0x2c23f41578016 0x56005801482cf) (w 0x18a0b4c00b0861 0x2c09440638016 0x17401e80e88017 0x5409f81410066))))) (q (q (q (q (w 0x9dc066815703ca 0x3e408b810e8067 0xd140468126807b 0xb5429a405d8406) (w 0x194151408d8692 0x28c00840e98142 0x5ec1c6401185a2 0x21401440a3891a)) (q (w 0x2160a683108053 0x3e625e823d0971 0x8f40b181b30931 0x1334006849c822f) (w 0x3c09184f4824f 0x104c2e880c704ca 0x49c12d842f00c6 0x122c26581d302c6))) (q (q (w 0x1284007c0f9022e 0x11cc02e803680c7 0x3e414184a881f3 0x12ac03184a702c6) (w 0x91c047400f801e 0x140c13c8071052e 0x13c2b5852109fe 0x15ac02280c10a0a)) (q (w 0x1262031c00f03a6 0x18c02284c9001a 0x3e00781d30ad6 0x12ac253801d091d) (w 0x2ec25d400f801e 0x18e0a1849a808b 0x69c01b408f801e 0x3c16f808f093a)))) (q (q (q (w 0x74266408f8926 0x12f205dc08f001a 0xdbc07a401d803a 0x224245854f013a) (w 0x3e6047801d01ce 0xa2c1f0806d041d 0x23a08bc26100db 0x3d408b401d803a)) (q (w 0x153c0bc82d706de 0x80c0eb8089046a 0x3543064117856e 0xcac14d85a90146) (w 0x45c10181d705e2 0x1ac05d81eb003a 0xb7c07c807300e2 0xa200ec08f001e))) (q (q (w 0x2c42684029812a 0x12e2047c09d015e 0x23c0504095803a 0x28600e8498811f) (w 0x70c27681c90abd 0x4bc13181af04da 0x182051c0550406 0x1b41b9823b0bc6)) (q (w 0x1c402c83e90c1a 0x28c1f0821700e6 0x80c0978263035e 0x1324265805984fa) (w 0x3c16f80a1001a 0x25400e84bf0906 0xcc0528410801f 0x5240858163085a))))))) (q (q (q (q (q (q (w 0xce064828c803b 0xa840ce814f00b5 0x29c122853509a2 0x1861bb82cd01e2) (w 0x5ca036c5e505e9 0x18204ac1a9066a 0x3c250847b06ae 0xd5c0044061808a)) (q (w 0x18603080a1801e 0xce04482d90065 0x2be18f85e70945 0x18430981ef0065) (w 0xce25e800f06ae 0x26c040801501c1 0x7140a481390182 0x5600780f1053e))) (q (q (w 0x5a400a81c701f5 0x3a200ac0f1053e 0x4c216808300e2 0x40424382cd0182) (w 0x125405380150c06 0x50c00e4013891e 0x4e24e8013001e 0xb340b2821b01c5)) (q (w 0x561bb82230182 0xcc1368055092a 0x48407e40618026 0x7b400181f10622) (w 0xddc02a826d00c2 0x1860198013092a 0x97c10d8233012d 0xa8403680de80e3)))) (q (q (q (w 0x5d40ad83050476 0xf8414580dc80db 0x2542f082a101ee 0x1c403580730446) (w 0x1254036801506ee 0xddc038806b0446 0xcc009806108de 0x284247800f06ae)) (q (w 0xac0114013893a 0xf641d68065040e 0x81c01140158786 0xf1a015c3d9075a) (w 0x89c0724015802a 0xdcc1b7814b01ea 0xb1427e81250212 0x18610181d70146))) (q (q (w 0x72032c00d0951 0x18400ec065001a 0x18610181d70146 0xa0426c834d0121) (w 0x75c13e82c500ea 0x72036c2630406 0x75c030806d00b2 0x10401140618406)) (q (w 0xed41db83a107b2 0x153c01780bc8083 0xdc41b985f50622 0x80c0eb80cf0302) (w 0x17d405e8310805f 0x60c0c081a906e2 0x4023820f0042 0x602a820303ae))))) (q (q (q (q (w 0xbc0d481330509 0x15400d80010082 0x72000c27d0406 0x1841ab800106ba) (w 0x93404281128003 0x153c296836f04f6 0x6e13e820309b2 0x22c014812b0771)) (q (w 0x18400080730036 0xd4a000c20306ae 0xefc07e83fd04da 0xc4423e8055029a) (w 0x54c2e281eb0bea 0x410a800303e2 0xd5c009820303ae 0x14fa000c033001e))) (q (q (w 0xe72001c0db0072 0x6ec009c11f0162 0x81c226809d0a42 0x1254027803d0006) (w 0xdc4018401d8ad6 0x14fa010c44d02fe 0x14ec1e583d901fe 0xc01080a50342)) (q (w 0x8b42b5804f013a 0x1484009850b0a0e 0x125401e80210076 0x15ac027809d0006) (w 0x1274027808f003a 0x4019800f06ae 0xf405580148007 0x4e2b58495009e)))) (q (q (q (w 0xdd200ec5010239 0xc2c184839904fe 0x141e6815d021e 0xdfc0ba82070256) (w 0x1ac01e8495003a 0x862b5804f00e6 0xe841e7815d0085 0x13e401183d707b6)) (q (w 0x8428382e1073a 0x4c063801d02ea 0x13c01e806b00e6 0x6c2009c56b092a) (w 0x73c1c8858704fe 0xdfc0ba8207000a 0xe441a38110800b 0x141c285822d010e))) (q (q (w 0x1cc04f8015000a 0x1254027803d00d6 0x149401540058ad6 0x13c2b58501078e) (w 0x142a00ac06b00e6 0xb4c16d8507009a 0x1405f83910042 0x125400a83570026)) (q (w 0x16027803d0ad6 0xe6c1cc80b30169 0xf6c1b680230616 0x15c4096834702fa) (w 0x24c29f85f3021a 0x15ac039800501b6 0x3c001849d009e 0x9a001c0010066)))))) (q (q (q (q (q (w 0x1940cd80b90ba6 0x85c02c826b007e 0x13c1ab8263058a 0x8b400c82bd04b2) (w 0x141c09b856b0562 0x6a002c20303ae 0xd5c2b580050112 0x3c01980010006)) (q (w 0xe031848e8003 0xa9c0dc4005801a 0x27c00f8028801f 0x13c15885210406) (w 0x56000802c8027 0x5400081c10a85 0x6e000805e8033 0x26c04085f9060d))) (q (q (w 0x63c033841f018a 0x1264022829100be 0x400a800d0032 0xc00a800d093a) (w 0x42001c015001a 0x622008c27b054a 0x166a00cc00100ee 0x30c06b82310466)) (q (w 0x152200ec3770a92 0x16a00fc32d0556 0x3c15083bf059e 0xb9c0b88225015e) (w 0xb7c16285e7048a 0xafc00e400f86ee 0x40278255016e 0x7d40b58048803b)))) (q (q (q (w 0x861588345020a 0x45408c800b0069 0x2e00081030152 0x90c24e846f006d) (w 0x57c249841f0932 0x6400b81470016 0x14c03d80ef01da 0x8e00080030152)) (q (w 0x10ba013c4a50855 0x4054842500ba 0x19c0118027094a 0x57c001805300f6) (w 0x3bc00c80170016 0x407681470152 0xaa400e849c8017 0x26200ec56b05e6))) (q (q (w 0xebc1c883d1034a 0x21c03481590786 0x27c037840b0276 0x4d405c80cd0a42) (w 0x123c01e837704aa 0xd5c00e8493093a 0x42b5804f0006 0x76121801c8047)) (q (w 0x124c24c80370939 0x15ac20f8023003a 0x2c00184950036 0x15140088056803b) (w 0x4d2008c01f06ee 0x109421580130172 0xbcc06880010ad6 0x10ba009c01b009e))))) (q (q (q (q (w 0x15ac21284270042 0x6c00980d106ae 0x2c001801d009e 0x2e12a805a8007) (w 0x61a009c0010311 0x40c7401d8002 0x86000818a803f 0x1f2011c00100f5)) (q (w 0x409840278002 0xae00081348053 0xa72016c0010525 0x4012402f8002) (w 0xc60008288804b 0x93a019c00102c1 0x40df40358002 0xe600080ea806f))) (q (q (w 0x72000c00100f1 0xe4009403b806e 0x8c01d4013804e 0xc6018848e804f) (w 0x59c01a80b902a1 0xc412e801f002a 0x9e0b18026806b 0xb141d1841b001d)) (q (w 0xd401380c10062 0x6d4027800a801f 0x91401982a1003e 0x179c11284d10746) (w 0x3c1bb82c50bae 0x922005c031006a 0x34a007c0030036 0xe7412284ed0482)))) (q (q (q (w 0x53c18f856704a6 0x159430784d10a6a 0xcac1bb8381058a 0x3400a401f8006) (w 0x7c007400d8062 0x2e006800b0062 0x2c01880e70941 0x3600184908017)) (q (w 0x108c206804b01a1 0x12c4015801b019a 0x36001800d0016 0x52004c0090015) (w 0xbba002c2df000a 0x80c13180b900a2 0xbc4004802b01ea 0x7bc309400f801a))) (q (q (w 0x7e18f8298802b 0xddc0aa812f001d 0x24006801f002a 0xe440ee81bc801f) (w 0x2416c8299046a 0x541b780d2802b 0x2400780158c26 0x3e0058005001a)) (q (w 0x3ca002c0050015 0x60008021027a 0x8615a80370049 0x3600480150019) (w 0xc01180010159 0xc06580208003 0x24073800c802b 0x26007800904ba)))))))) (q (q (q (w 0x9a006c0630015 0x46c20f80cb0002 0x15240b9829f033e 0xcac24a846f0016) (w 0xc00680090922 0x42006c01f0003 0x12b400d8423011a 0x2c00482df08ee)) (q (w 0x600180050002 0x58c00e80230849 0x3408d8049068a 0xcac17c8173033e) (w 0x2e00280090002 0x159408d801b0849 0x419581070702 0xc00480050016))) (q (q (w 0x15b406c802e8007 0x42b3819f0006 0x1fa000c0050012 0xa4081814503aa) (w 0x4c0178019002e 0xe0008163000e 0x133406282a90bf9 0x12ac00d802d085e)) (w 0x1272002c001000e 0x54217804f01a2 0x280030002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2733205 : (runProg 5 (evenMask 217) (s2733205,get4 s2733205 0) p2733205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h36 h44 h52 h58 h59 h64 h79 h91 h96 h100 h106 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733205 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u36 Z1771 36),Z3866,(R u1 Z3 1)⟩,⟨Z512,(R u106 Z2154 106),Z4093,Z512⟩,⟨(R u91 Z967 91),(R (R Z2589 u113 113) u122 122),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3158,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z45 1),(R u101 Z1894 101),Z3952,(R u1 Z45 1)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2332,(R Z4134 u115 115),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R u37 (R u21 Z2719 21) 37),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1506,Z3317,Z1506,Z1506⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u37 Z1959 37),(R Z4004 u115 115),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u15 Z2386 15),Z4155,(R u15 (R u12 Z784 12) 15)⟩,⟨(R u85 Z1111 85),Z2804,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u96 Z1539 96),Z3517,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨Z405,(R u36 Z2023 36),(R Z4040 u107 107),Z405⟩,⟨Z899,Z2444,Z899,Z899⟩,⟨(R u96 Z1216 96),(R Z2907 u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u96 Z1655 96) u128 128),Z3665,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1782,Z3905,(R u65 Z21 65)⟩,⟨(R u15 (R u12 Z519 12) 15),Z2181,Z4100,(R u15 (R u12 Z519 12) 15)⟩,⟨Z992,Z2610,Z992,Z992⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R Z1904 u69 69) 101),Z3956,(R u65 Z71 65)⟩,⟨Z671,Z2345,Z4139,Z671⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2753,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1518,Z3322,Z1518,Z1518⟩⟩,⟨⟨(R u12 Z158 12),(R u37 Z1970 37),(R Z4016 u127 127),(R u12 Z158 12)⟩,⟨(R u96 Z817 96),Z2390,Z4163,(R u96 Z817 96)⟩,⟨(R u21 Z1133 21),Z2814,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1544,Z3525,Z1544,Z1544⟩⟩,⟨⟨(R u12 Z460 12),(R u36 Z2029 36),Z4045,(R u12 Z460 12)⟩,⟨Z920,(R (R (R Z2460 u44 44) u64 64) u176 176),Z920,Z920⟩,⟨(R u96 Z1223 96),(R u57 Z2923 57),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1659,Z3689,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3916,(R u65 Z27 65)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4125 u107 107),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u91 Z1422 91),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1908 37),Z3982,(R u1 Z103 1)⟩,⟨(R u15 Z731 15),(R u106 Z2361 106),Z4144,(R u15 Z731 15)⟩,⟨(R u21 Z1081 21),Z2769,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R Z1524 u32 32),Z3328,(R Z1524 u32 32),(R Z1524 u32 32)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1983 u167 167),Z4025,(R (R Z189 u76 76) u100 100)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z2395 15),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1157 85),Z2829,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u15 Z1573 15),Z3598,(R u15 Z1573 15),(R u15 Z1573 15)⟩⟩,⟨⟨(R u12 Z471 12),Z2045,(R Z4084 u107 107),(R u12 Z471 12)⟩,⟨Z930,(R u57 Z2490 57),Z930,Z930⟩,⟨(R u96 Z1228 96),(R u57 Z2927 57),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3756,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1889 101),Z3944,Z35⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u37 Z2287 37),(R Z4129 u107 107),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,⟨Z1039,(R (R (R Z2698 u100 100) u115 115) u124 124),Z1039,Z1039⟩,⟨(R u21 Z1449 21),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u101 Z1937 101),(R Z3998 u107 107),(R u65 Z125 65)⟩,⟨Z777,(R u106 Z2372 106),(R Z4150 u115 115),Z777⟩,⟨(R u85 Z1104 85),Z2777,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1533,Z3500,Z1533,Z1533⟩⟩,⟨⟨Z360,Z2011,Z4032,Z360⟩,⟨Z883,(R u15 Z2401 15),Z883,Z883⟩,⟨Z1194,(R (R (R Z2880 u52 52) u64 64) u184 184),Z1194,Z1194⟩,⟨(R u96 Z1635 96),Z3639,(R u96 Z1635 96),(R u96 Z1635 96)⟩⟩,⟨⟨Z502,(R Z2059 u100 100),Z4088,Z502⟩,⟨Z943,(R (R (R Z2562 u52 52) u58 58) u178 178),Z943,Z943⟩,⟨Z1288,(R u57 Z3111 57),Z1288,Z1288⟩,⟨(R u36 Z1728 36),Z3821,(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u36 Z1773 36),Z3868,(R u1 Z11 1)⟩,⟨(R u15 (R u12 Z513 12) 15),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z4095,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u91 Z970 91),(R (R Z2591 u113 113) u122 122),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3166,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 Z1896 101),Z3953,(R u65 Z67 65)⟩,⟨(R u15 Z622 15),Z2333,Z4135,(R u15 Z622 15)⟩,⟨(R u85 Z1062 85),(R u37 (R u21 Z2720 21) 37),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1507,Z3318,Z1507,Z1507⟩⟩,⟨⟨(R u36 Z151 36),(R u37 Z1960 37),Z4007,(R u36 Z151 36)⟩,⟨(R u12 Z788 12),Z2387,Z4159,(R u12 Z788 12)⟩,⟨Z1129,Z2806,Z1129,Z1129⟩,⟨(R u96 Z1540 96),Z3521,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u65 Z434 65),Z2025,Z4041,(R u65 Z434 65)⟩,⟨Z901,Z2450,Z901,Z901⟩,⟨(R u96 Z1217 96),(R Z2909 u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u96 Z1656 96) u128 128),Z3666,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1785,(R Z3908 u107 107),(R u65 Z22 65)⟩,⟨(R u12 Z521 12),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z4101 u127 127),(R u12 Z521 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2613,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z91 1),Z1905,Z3957,(R u1 Z91 1)⟩,⟨Z718,Z2349,(R Z4140 u127 127),Z718⟩,⟨(R u21 Z1077 21),Z2764,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1519,Z3323,Z1519,Z1519⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u37 Z1971 37),Z4017,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u96 Z819 96),(R u15 Z2391 15),(R Z4164 u127 127),(R u96 Z819 96)⟩,⟨(R u21 Z1140 21),Z2815,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1546,Z3545,Z1546,Z1546⟩⟩,⟨⟨(R u12 Z462 12),(R u36 Z2030 36),Z4046,(R u12 Z462 12)⟩,⟨Z923,(R (R (R Z2461 u44 44) u64 64) u176 176),Z923,Z923⟩,⟨(R u96 Z1225 96),(R u57 Z2924 57),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3703,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z3917 u127 127),(R u65 Z31 65)⟩,⟨(R u12 Z566 12),(R (R (R (R Z2274 u76 76) u100 100) u107 107) u124 124),(R (R Z4126 u107 107) u115 115),(R u12 Z566 12)⟩,⟨Z1036,(R (R (R Z2619 u52 52) u59 59) u179 179),Z1036,Z1036⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩⟩,⟨⟨(R u65 Z115 65),(R u37 Z1910 37),Z3984,(R u65 Z115 65)⟩,⟨(R u15 Z734 15),(R u106 Z2367 106),(R Z4147 u127 127),(R u15 Z734 15)⟩,⟨(R u21 Z1083 21),Z2770,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u96 Z1527 96),Z3417,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z287,(R u101 Z1987 101),(R Z4027 u115 115),Z287⟩,⟨(R u21 (R u1 Z849 1) 21),(R u15 Z2398 15),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1171 85),Z2830,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z3602,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩⟩,⟨⟨(R u12 Z473 12),Z2051,Z4085,(R u12 Z473 12)⟩,⟨Z932,Z2541,Z932,Z932⟩,⟨Z1231,(R u57 Z2928 57),Z1231,Z1231⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3810,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1890 101),Z3947,(R u1 Z37 1)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z2299 u173 173),(R Z4131 u107 107),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z1040,Z2700,Z1040,Z1040⟩,⟨(R u85 Z1475 85),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z141,(R u101 Z1938 101),Z4000,Z141⟩,⟨(R u15 (R u12 Z778 12) 15),(R u106 Z2374 106),(R Z4152 u115 115),(R u15 (R u12 Z778 12) 15)⟩,⟨(R u85 Z1107 85),Z2790,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1536,Z3501,Z1536,Z1536⟩⟩,⟨⟨Z400,(R u36 Z2016 36),(R Z4033 u127 127),Z400⟩,⟨Z894,(R u15 Z2402 15),Z894,Z894⟩,⟨Z1195,(R (R (R Z2881 u52 52) u64 64) u184 184),Z1195,Z1195⟩,⟨(R u96 Z1643 96),Z3641,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u106 Z504 106),(R u57 Z2076 57),(R Z4089 u115 115),(R u106 Z504 106)⟩,⟨Z946,(R (R (R Z2563 u52 52) u58 58) u178 178),Z946,Z946⟩,⟨Z1305,(R u57 Z3112 57),Z1305,Z1305⟩,⟨(R Z1737 u42 42),Z3823,(R Z1737 u42 42),(R Z1737 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u36 Z1774 36),Z3899,(R (R u1 Z18 1) u5 5)⟩,⟨(R u12 Z516 12),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z4096,(R u12 Z516 12)⟩,⟨Z989,(R (R Z2592 u113 113) u122 122),Z989,Z989⟩,⟨(R (R Z1336 u89 89) u122 122),Z3178,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 Z1898 101),(R Z3954 u115 115),(R u65 Z68 65)⟩,⟨Z654,Z2339,Z4136,Z654⟩,⟨(R u85 Z1064 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1510,Z3319,Z1510,Z1510⟩⟩,⟨⟨(R u12 Z155 12),(R u37 Z1961 37),Z4010,(R u12 Z155 12)⟩,⟨(R u12 Z790 12),Z2388,(R Z4160 u127 127),(R u12 Z790 12)⟩,⟨(R u21 Z1130 21),Z2811,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u96 Z1541 96),Z3522,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z443 65),Z2026,Z4042,(R u65 Z443 65)⟩,⟨Z903,(R (R (R Z2456 u44 44) u64 64) u176 176),Z903,Z903⟩,⟨(R u96 Z1219 96),(R Z2910 u128 128),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u96 Z1657 96) u128 128),Z3668,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3910,(R u65 Z23 65)⟩,⟨(R u15 Z525 15),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z4102 u127 127),(R u15 Z525 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1906 37),Z3959,(R u1 Z92 1)⟩,⟨Z723,(R Z2351 u42 42),Z4142,Z723⟩,⟨(R u21 Z1078 21),Z2767,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1520,Z3325,Z1520,Z1520⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1972 37),Z4021,(R u36 Z160 36)⟩,⟨(R u96 Z823 96),(R u15 Z2392 15),(R Z4167 u127 127),(R u96 Z823 96)⟩,⟨(R u21 Z1142 21),Z2823,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1553,Z3546,Z1553,Z1553⟩⟩,⟨⟨Z465,Z2031,(R Z4049 u127 127),Z465⟩,⟨Z924,(R Z2485 u128 128),Z924,Z924⟩,⟨(R u96 Z1226 96),(R u57 Z2925 57),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3742,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1878 37),Z3942,(R u65 Z32 65)⟩,⟨(R u12 Z567 12),Z2276,(R Z4127 u107 107),(R u12 Z567 12)⟩,⟨Z1037,Z2686,Z1037,Z1037⟩,⟨(R u96 Z1431 96),(R (R Z3209 u122 122) u125 125),(R u96 Z1431 96),(R u96 Z1431 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1911 37),Z3991,(R u65 Z116 65)⟩,⟨(R u15 Z743 15),(R u106 Z2368 106),(R Z4148 u115 115),(R u15 Z743 15)⟩,⟨(R u21 Z1085 21),Z2771,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u96 Z1529 96),Z3488,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨Z288,(R u101 Z1988 101),Z4029,Z288⟩,⟨(R u85 (R u65 Z862 65) 85),Z2399,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1182,Z2842,Z1182,Z1182⟩,⟨(R u96 (R u91 Z1584 91) 96),Z3613,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩⟩,⟨⟨(R Z484 u42 42),Z2053,Z4086,(R Z484 u42 42)⟩,⟨Z934,Z2548,Z934,Z934⟩,⟨(R u57 Z1242 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1712,Z3816,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1891 101),Z3948,(R u1 Z38 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z2311 101),(R (R Z4132 u107 107) u127 127),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1046 21),(R u37 (R u21 Z2710 21) 37),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u12 Z146 12),(R u101 Z1939 101),Z4002,(R u12 Z146 12)⟩,⟨(R u15 Z781 15),Z2382,(R (R Z4153 u115 115) u127 127),(R u15 Z781 15)⟩,⟨(R u85 Z1108 85),Z2794,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u96 Z1537 96),Z3505,(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨Z403,(R u36 Z2017 36),Z4036,Z403⟩,⟨Z897,(R (R (R Z2434 u79 79) u107 107) u127 127),Z897,Z897⟩,⟨(R Z1206 u32 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u96 Z1653 96),Z3661,(R u96 Z1653 96),(R u96 Z1653 96)⟩⟩,⟨⟨(R u106 Z505 106),(R u57 Z2080 57),(R Z4090 u115 115),(R u106 Z505 106)⟩,⟨(R Z957 u27 27),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z3117 57),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R Z1761 u100 100),Z3825,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1775 36),Z3901,(R u65 Z19 65)⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z4099,(R u15 (R u12 Z517 12) 15)⟩,⟨Z990,Z2606,Z990,Z990⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1901 101),Z3955,(R u65 Z69 65)⟩,⟨(R (R Z670 u69 69) u79 79),Z2343,Z4137,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1068 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1517,Z3321,Z1517,Z1517⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u37 Z1969 37),Z4014,(R u36 (R u12 Z156 12) 36)⟩,⟨(R u12 Z795 12),(R u15 Z2389 15),(R Z4161 u127 127),(R u12 Z795 12)⟩,⟨(R u21 Z1131 21),Z2812,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u96 Z1542 96),Z3524,(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩,⟨⟨Z459,(R u36 Z2028 36),(R Z4043 u115 115),Z459⟩,⟨Z906,(R (R (R Z2458 u44 44) u64 64) u176 176),Z906,Z906⟩,⟨(R u96 Z1222 96),(R Z2911 u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u96 Z1658 96) u128 128),Z3670,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3913,(R u65 Z26 65)⟩,⟨(R u15 Z530 15),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z4124 u107 107),(R u15 Z530 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1907 37),(R Z3960 u127 127),(R u1 Z102 1)⟩,⟨(R u15 Z730 15),(R Z2354 u42 42),Z4143,(R u15 Z730 15)⟩,⟨(R u21 Z1080 21),Z2768,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1521 u32 32),Z3327,(R Z1521 u32 32),(R Z1521 u32 32)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u37 Z1974 37),(R Z4024 u107 107),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2394,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1144 21),Z2824,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u15 Z1569 15),Z3551,(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩,⟨⟨(R u12 Z470 12),Z2035,(R Z4083 u107 107),(R u12 Z470 12)⟩,⟨Z929,(R Z2486 u128 128),Z929,Z929⟩,⟨Z1227,(R u57 Z2926 57),Z1227,Z1227⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3746,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R Z1888 u5 5) 37),Z3943,(R (R u65 Z34 65) u69 69)⟩,⟨(R u12 Z576 12),(R u37 Z2278 37),(R Z4128 u107 107),(R u12 Z576 12)⟩,⟨Z1038,(R (R (R Z2697 u100 100) u115 115) u124 124),Z1038,Z1038⟩,⟨Z1447,(R (R Z3210 u122 122) u128 128),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1913 37),(R Z3997 u107 107),(R u65 Z117 65)⟩,⟨(R (R u15 Z749 15) u143 143),Z2370,(R Z4149 u115 115),(R (R u15 Z749 15) u143 143)⟩,⟨(R u85 Z1103 85),Z2776,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u96 Z1530 96),Z3495,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u101 Z2000 101),Z4030,(R (R Z352 u69 69) u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u15 Z2400 15),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1189,Z2859,Z1189,Z1189⟩,⟨(R u96 Z1634 96),Z3632,(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨(R u106 Z495 106),Z2057,Z4087,(R u106 Z495 106)⟩,⟨Z936,Z2560,Z936,Z936⟩,⟨(R u57 Z1245 57),(R u57 Z3106 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z1724 36),Z3820,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1892 101),(R Z3951 u107 107),(R u1 Z44 1)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2329,Z4133,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2716 21) 37),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1500,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1500,Z1500⟩⟩,⟨⟨(R u12 Z149 12),Z1958,(R Z4003 u115 115),(R u12 Z149 12)⟩,⟨(R u15 (R u12 Z782 12) 15),Z2385,Z4154,(R u15 (R u12 Z782 12) 15)⟩,⟨(R u85 Z1110 85),Z2803,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u96 Z1538 96),Z3506,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨Z404,(R u36 Z2022 36),Z4037,Z404⟩,⟨Z898,Z2435,Z898,Z898⟩,⟨(R u96 Z1213 96),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z3663,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩⟩,⟨⟨(R Z506 u76 76),(R Z2086 u42 42),Z4092,(R Z506 u76 76)⟩,⟨(R Z962 u27 27),(R (R Z2588 u113 113) u122 122),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z3118 57),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1770 36),Z3854,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2733205 ok2733205)
