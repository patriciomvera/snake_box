import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2737702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652339056726) (lf 57349) (lf 57349)) (lf 12819226791) (lf 14967038151) (lf 69826371108926)) (node (lf 95117487743109) (lf 7010591510958326464662) (lf 6913040483) (lf 3309875)) (node (lf 119859250946194) (lf 1613893) (lf 1941613) (lf 117657408552976)) (node (lf 6715398561535624495238) (lf 1695823) (lf 9445818464106941382832) (lf 136350717116456))) (node (node (node (lf 1089541) (lf 136354877866086) (lf 1089541) (lf 1089541)) (lf 7583703081) (lf 6241869907) (lf 141304358904033)) (node (lf 6493974569610265067656) (lf 4228341811) (lf 1062975421309026468) (lf 3293511)) (node (lf 1335331) (lf 12027736546106338197510) (lf 132507057627309) (lf 15033171996)) (node (lf 128104984289447) (lf 16040845519) (lf 1859795) (lf 12214362166))) (node (node (lf 13221798021) (lf 3691405331) (lf 16980353229) (lf 3350935)) (node (lf 1946329093) (lf 1024029) (lf 9076870068535266394310) (lf 3342675)) (node (lf 88255274414894044026257412) (lf 14027399305) (lf 13503584177088541343790) (lf 1335363)) (node (lf 1342104577880981538) (lf 132505178546321) (lf 2056315) (lf 15033172035))) (node (node (lf 7305658333200028598407) (lf 101167217918116) (lf 17114587355) (lf 3162407)) (node (lf 12282159251) (lf 12819292335) (lf 132506789388489) (lf 3211631)) (node (lf 30239321546759) (lf 1925339) (lf 62129856716849) (lf 16644333688)) (node (lf 892973) (lf 1728661) (lf 68727664902236) (lf 14362935382)))) (node (node (node (node (lf 548871) (lf 131956428636256) (lf 548871) (lf 548871)) (lf 16040452239) (lf 1843415) (lf 140204578824383)) (node (lf 11745239183) (lf 9076653869361651826838) (lf 59380406698052) (lf 3211583)) (node (lf 6241361933) (lf 13758963909) (lf 68727060930637) (lf 136349106503696)) (node (lf 26940786663461) (lf 6375989319) (lf 1007667) (lf 12080144436))) (node (node (node (lf 4630585349) (lf 16644923512) (lf 4630585349) (lf 4630585349)) (lf 97318524493969) (lf 16846135515) (lf 1157564759124410592)) (node (lf 1543675923) (lf 12550824091) (lf 61029808136231) (lf 3244363)) (node (lf 811043) (lf 127007083520135) (lf 139104127393965) (lf 16107044892)) (node (lf 128105521160357) (lf 53331750412305) (lf 17114800375) (lf 123157516910646))) (node (node (lf 2617368583) (lf 12148170899) (lf 69825498701915) (lf 3326217)) (node (lf 12147925139) (lf 1564735) (lf 9076870068535266164902) (lf 3293533)) (node (lf 99517145063557) (lf 745549) (lf 132507192058031) (lf 14362001443)) (node (lf 1532079) (lf 8855446076609772716176) (lf 8523833435) (lf 15435874371))) (node (node (lf 2751537157) (lf 101167217803412) (lf 17114587343) (lf 3309863)) (node (lf 14429642887) (lf 1144019321196298414) (lf 136905372803273) (lf 3342703)) (node (lf 56628540137479) (lf 6241787981) (lf 62129655382064) (lf 17046986878)) (node (lf 15906218149) (lf 1613973) (lf 1153060609606910172) (lf 1925320)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 16711868617) (lf 9445881521099197104318)) (node (lf 216182128902242312) (lf 136901614297257) (lf 128108474425509) (lf 3178821)) (node (lf 12819030159) (lf 125907571875973) (lf 13429734148748914294828) (lf 1335324)) (node (lf 26391030841380) (lf 7449731087) (lf 67076786634802) (lf 123157382692916))) (node (node (node (lf 4630683653) (lf 138554572243056) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 68725987057755) (lf 3162371)) (node (lf 10134659219) (lf 483357) (lf 60480052314150) (lf 3178833)) (node (lf 1859747) (lf 127008023044231) (lf 69826572574823) (lf 11274616867)) (node (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 17114783959) (lf 131953610063926))) (node (node (lf 10134560903) (lf 1482805) (lf 69825364451415) (lf 3277077)) (node (lf 3691175955) (lf 8523341879) (lf 128108608659657) (lf 3318163)) (node (lf 125906229436549) (lf 1486237360290627650) (lf 140203773452495) (lf 15301640227)) (node (lf 1053944579064430754) (lf 12470404365078690807826) (lf 16980599003) (lf 16107044931))) (node (node (lf 110510650499207) (lf 34088551858198) (lf 53332622934096) (lf 3244331)) (node (lf 180244) (lf 565315) (lf 9150666052579048063144) (lf 3309947)) (node (lf 100617059377319) (lf 7315497029) (lf 141303419347153) (lf 13087604776)) (node (lf 3288719399) (lf 52232641470535) (lf 140754468831452) (lf 17047289982)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 3288703017) (lf 16711950537) (lf 141304359002353)) (node (lf 88520417992845) (lf 136351858458792) (lf 130307497435301) (lf 3342661)) (node (lf 999903581619536014) (lf 1630279) (lf 132507057823949) (lf 548892)) (node (lf 97318121824421) (lf 16040730831) (lf 2023603) (lf 131953475846196))) (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (lf 1466419) (lf 68725987057693) (lf 3252619)) (node (lf 7748434236364146507923) (lf 434205) (lf 131407143526599) (lf 3293521)) (node (lf 55528088969221) (lf 13490512069) (lf 69826572574767) (lf 12214255651)) (node (lf 385069) (lf 132505178595473) (lf 16577650871) (lf 1638467))) (node (node (lf 13355835527) (lf 101716973740197) (lf 140202833862871) (lf 3178789)) (node (lf 5838921751) (lf 11732696719070832541742) (lf 132506789404841) (lf 3260781)) (node (lf 8412526040113556504708) (lf 1695939) (lf 9372026984762365821102) (lf 1925155)) (node (lf 7315267629) (lf 14698602707) (lf 16846119099) (lf 16912449603))) (node (node (lf 110512261111941) (lf 105015777091751) (lf 6510313552) (lf 3178801)) (node (lf 1270064576834265106) (lf 1614019) (lf 1941739) (lf 98965710602256)) (node (lf 127004935774343) (lf 15906480325) (lf 9445818464107210014928) (lf 125355600674856)) (node (lf 7449468967) (lf 51682885648454) (lf 69826438225983) (lf 15772336214))))) (node (node (node (node (node (lf 286725) (lf 125359358771296) (lf 286725) (lf 286725)) (lf 11745419407) (lf 14430036119) (lf 141304358887615)) (node (lf 112161729912964) (lf 9076653869361651925158) (lf 15504023779) (lf 3178813)) (node (lf 6241361947) (lf 55530505150469) (lf 68727060930661) (lf 123154966773776)) (node (lf 8486322024707362447522) (lf 5436465223) (lf 9445818463007429755056) (lf 138549740404776))) (node (node (node (lf 872488965) (lf 138553901154406) (lf 872488965) (lf 872488965)) (lf 62125695639569) (lf 8255152219) (lf 141304224751857)) (node (lf 7674638247921714299016) (lf 8254906427) (lf 1062977070777794724) (lf 3342663)) (node (lf 303139) (lf 127007486189767) (lf 139104127590605) (lf 15301640220)) (node (lf 101716705222821) (lf 8781650092566125265038) (lf 1859763) (lf 13087719478))) (node (node (lf 1543577607) (lf 92484965266054652776169490) (lf 1135030266232520908) (lf 3178761)) (node (lf 3557007381) (lf 3557138461) (lf 9076870068535266394278) (lf 3178845)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 13503584176538181550126) (lf 1597603)) (node (lf 1417379) (lf 132506252353681) (lf 8523849851) (lf 15033983072))) (node (node (lf 1122313) (lf 101167217918100) (lf 140202699579599) (lf 3211559)) (node (lf 14429642899) (lf 140200551833775) (lf 132506789388457) (lf 3244399)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 62129789829200) (lf 16912449571)) (node (lf 11879686309) (lf 14161584277) (lf 141304224768237) (lf 15034024032)))) (node (node (node (node (lf 548883) (lf 136354475212896) (lf 548883) (lf 548883)) (lf 8781505959783715618958) (lf 1761481) (lf 9445881521099734106334)) (node (lf 13892722831) (lf 9076653868811560468630) (lf 59380406698020) (lf 3277119)) (node (lf 414347110381682700) (lf 125907840344261) (lf 68727060930605) (lf 138548129792016)) (node (lf 22542605918217) (lf 7449731143) (lf 811091) (lf 13087703092))) (node (node (node (lf 1409392645) (lf 16913358972) (lf 1409392645) (lf 1409392645)) (lf 132503030849705) (lf 16846119067) (lf 1157564759124345056)) (node (lf 3422724115) (lf 16845856923) (lf 60480052543558) (lf 3260747)) (node (lf 1351843) (lf 127008023109831) (lf 8855504637150434525356) (lf 16643981340)) (node (lf 101716705222793) (lf 62128917192781) (lf 16712130791) (lf 125356540198966))) (node (node (lf 2617434119) (lf 12550856883) (lf 53332690001999) (lf 3326221)) (node (lf 12147925125) (lf 4228341815) (lf 9076870067985174806694) (lf 3342685)) (node (lf 125906229469349) (lf 647235) (lf 140203907735759) (lf 14362632278)) (node (lf 1925295) (lf 1728595) (lf 8523833403) (lf 15436636262))) (node (node (lf 2751602697) (lf 1499191) (lf 9371954918371161194702) (lf 3326247)) (node (lf 14429905047) (lf 516145) (lf 136905372803241) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 132507192107241) (lf 98967321215016)) (node (lf 15906218125) (lf 14832672917) (lf 140754468946156) (lf 16107765872)))) (node (node (node (node (lf 1597573) (lf 15772450916) (lf 1597573) (lf 1597573)) (lf 3288719377) (lf 1843401) (lf 9445881518900173848766)) (node (lf 360297316978098184) (lf 136901614280873) (lf 130307497681061) (lf 3195205)) (node (lf 855771900466610318) (lf 15369609413) (lf 13429788193594314162220) (lf 11274616860)) (node (lf 22542538801160) (lf 4058707078566841466894) (lf 2056439) (lf 125356405981236))) (node (node (node (lf 4630814725) (lf 139654083887216) (lf 4630814725) (lf 4630814725)) (lf 797232803100295312) (lf 53332555816989) (lf 3187075)) (node (lf 10403094675) (lf 1024059) (lf 131407277777095) (lf 3211601)) (node (lf 1351717) (lf 7896134315035445444742) (lf 62129856897103) (lf 11275624488)) (node (lf 8560118005452542083208) (lf 12396716465226540220432) (lf 17114783927) (lf 136351656640566))) (node (node (lf 11208302727) (lf 3557187621) (lf 69825364418639) (lf 3162391)) (node (lf 5838659603) (lf 8523341871) (lf 128108608659625) (lf 3342687)) (node (lf 6641602578041397330052) (lf 1695949) (lf 140203773452463) (lf 15302156388)) (node (lf 1417261) (lf 1761491) (lf 16980598971) (lf 16107724912))) (node (node (lf 110512261111943) (lf 30239925518358) (lf 6510329948) (lf 3260715)) (node (lf 1476558856) (lf 581699) (lf 8855486620552901755048) (lf 9663905808)) (node (lf 127005338443943) (lf 7315628109) (lf 141303419347121) (lf 13423149096)) (node (lf 4228259887) (lf 52232641470487) (lf 2089087) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 7583703085) (lf 136354475983048) (lf 141304359002337)) (node (lf 97316511015049) (lf 516155) (lf 1062977070778040516) (lf 3162439)) (node (lf 999903581216882830) (lf 56630687948871) (lf 132507057823917) (lf 1597468)) (node (lf 101716168335525) (lf 14966972615) (lf 2056419) (lf 136351522422836))) (node (node (lf 13221568645) (lf 3691421747) (lf 12839492372788972978204) (lf 3260675)) (node (lf 1220629) (lf 1024053) (lf 127008828350631) (lf 3342673)) (node (lf 55528357404677) (lf 14027399367) (lf 69826438291535) (lf 12215148598)) (node (lf 368675) (lf 132505178579145) (lf 2039929) (lf 1638595))) (node (node (lf 11208417415) (lf 101716973740181) (lf 140202833862863) (lf 3227941)) (node (lf 47832446984211) (lf 12819325111) (lf 136904835915945) (lf 3309933)) (node (lf 1368103) (lf 1794255) (lf 9372022478413690945710) (lf 1925283)) (node (lf 368677) (lf 14430134419) (lf 9372081034554964132026) (lf 16913031292))) (node (node (lf 110512261177481) (lf 101717107859607) (lf 17248821471) (lf 3195187)) (node (lf 12550627475) (lf 1630403) (lf 1958123) (lf 100065222246416)) (node (lf 127005875364007) (lf 13758931085) (lf 9445818464107210014896) (lf 126455112319016)) (node (lf 7449600047) (lf 51682885648406) (lf 69827176546398) (lf 131955757547606))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 16040452263) (lf 122609976533143) (lf 141304358756543)) (node (lf 1216014783430647814) (lf 9076653869361651925142) (lf 8634112179769926238370) (lf 3277117)) (node (lf 1946329101) (lf 1459221259950268482) (lf 62129722662989) (lf 15771762704)) (node (lf 8486285992611741450374) (lf 6376005711) (lf 1007715) (lf 139649252048936))) (node (node (node (lf 1409359877) (lf 139653412798566) (lf 1409359877) (lf 1409359877)) (lf 7583703057) (lf 6376087635) (lf 141304224751841)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 1892455) (lf 3162443)) (node (lf 319523) (lf 113812943986823) (lf 139104127590573) (lf 15435874332)) (node (lf 128104984289445) (lf 1712209) (lf 1728691) (lf 13423263798))) (node (node (lf 2617319431) (lf 12282405043) (lf 1826911) (lf 3211529)) (node (lf 3556941829) (lf 8389042221) (lf 8781695141208057757862) (lf 3244381)) (node (lf 95119098552453) (lf 647245) (lf 140203907735783) (lf 1638435)) (node (lf 1532077) (lf 8855446076609906966728) (lf 8389615707) (lf 15301640259))) (node (node (lf 2751537159) (lf 828761849185206420) (lf 14967038159) (lf 3227943)) (node (lf 118209782145171) (lf 17114325175) (lf 136904835899561) (lf 3285391)) (node (lf 56627600613383) (lf 1679437) (lf 62129789829168) (lf 16912769148)) (node (lf 15906250925) (lf 1810629) (lf 141304224768221) (lf 15302459492)))) (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 2040023) (lf 9445881521099734106302)) (node (lf 13892706439) (lf 101717107974313) (lf 55531914428452) (lf 3326271)) (node (lf 10805797007) (lf 15369576645) (lf 62129722466349) (lf 139647641436176)) (node (lf 26940786663433) (lf 5302181903) (lf 811059) (lf 13423247412))) (node (node (node (lf 4630618117) (lf 17047576702) (lf 4630618117) (lf 4630618117)) (lf 97318390276241) (lf 9224371956933029675162) (lf 1157564758855909600)) (node (lf 5570207763) (lf 1126004372998078618) (lf 60480052543526) (lf 3293515)) (node (lf 1368227) (lf 118211393151111) (lf 9298240007368015970476) (lf 16912449564)) (node (lf 128105521225897) (lf 53331750395921) (lf 16712130743) (lf 126456051843126))) (node (node (lf 4764917767) (lf 12282388627) (lf 69825498701911) (lf 3293455)) (node (lf 98966046916740) (lf 8523341883) (lf 132506789404901) (lf 3162463)) (node (lf 125905424130181) (lf 745551) (lf 140203907735727) (lf 15033172003)) (node (lf 1532067) (lf 6107619411) (lf 13946306041455445753914) (lf 1925187))) (node (node (lf 9740061023700435124228) (lf 34638307581975) (lf 1843297) (lf 3162411)) (node (lf 118209782145159) (lf 507952) (lf 132506789159081) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 141303419363565) (lf 100066832859176)) (node (lf 1062946280693858444) (lf 120960373522580) (lf 140754468946140) (lf 16644636792)))) (node (node (node (node (lf 1204359) (lf 131956697071716) (lf 1204359) (lf 1204359)) (lf 7583703087) (lf 2040033) (lf 9408965512754617893054)) (node (lf 360314359609671688) (lf 136351858475188) (lf 130307766132901) (lf 3227973)) (node (lf 999887088542466190) (lf 13758931077) (lf 13429788191944442740780) (lf 12080021532)) (node (lf 26391030841352) (lf 14027448519) (lf 2023651) (lf 126455917625396))) (node (node (node (lf 2508919334607006007301) (lf 138555109113976) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1080961229026328744) (lf 68725987057741) (lf 3195139)) (node (lf 14161191059) (lf 8389091381) (lf 131407277777063) (lf 3244369)) (node (lf 55528357437477) (lf 8486430125394151096454) (lf 62129856897071) (lf 12080021539)) (node (lf 8560118009301034123400) (lf 132505178595529) (lf 16577781975) (lf 138550679928886))) (node (node (lf 13355786375) (lf 3557072917) (lf 12913288357382577635406) (lf 3277083)) (node (lf 3691175943) (lf 69823216705591) (lf 136905372803303) (lf 3178861)) (node (lf 8412490009117514285188) (lf 1679555) (lf 131407143362735) (lf 15435874339)) (node (lf 3288703013) (lf 1794259) (lf 17114816731) (lf 16643981379))) (node (node (lf 92918464454789) (lf 34088551759894) (lf 53332622934096) (lf 3309867)) (node (lf 180232) (lf 680003) (lf 9150666052579047833768) (lf 9663963152)) (node (lf 100616656707719) (lf 6241755149) (lf 132507057660081) (lf 117659019165736)) (node (lf 7449485359) (lf 47834326425623) (lf 69827243663455) (lf 125358687682646)))) (node (node (node (node (lf 1597587) (lf 15772467302) (lf 1597587) (lf 1597587)) (lf 62125695672337) (lf 1794139) (lf 141304358969585)) (node (lf 97317584773263) (lf 483379) (lf 1062977070778040484) (lf 3211591)) (node (lf 15100813457) (lf 56630687883271) (lf 139104396091597) (lf 1638428)) (node (lf 92919941079177) (lf 16040714439) (lf 2056403) (lf 138550545711156))) (node (node (lf 13221601413) (lf 3959857203) (lf 16980353243) (lf 3293443)) (node (lf 1946329107) (lf 368669) (lf 131407143297191) (lf 3162451)) (node (lf 55528894275589) (lf 15638012103) (lf 69826438291503) (lf 548899)) (node (lf 483373) (lf 114912724066449) (lf 17249018041) (lf 14362001475))) (node (node (lf 13355901063) (lf 99517816152213) (lf 17114603743) (lf 3309861)) (node (lf 47832446984199) (lf 140200551866551) (lf 128108608430249) (lf 3342701)) (node (lf 30239724216359) (lf 1925327) (lf 1974385) (lf 16107044899)) (node (lf 7315234853) (lf 1810643) (lf 2072701) (lf 17046683715))) (node (node (lf 900812293645844612) (lf 105015642742935) (lf 17248821409) (lf 3227955)) (node (lf 14698111123) (lf 1728707) (lf 1925347) (lf 13087408144)) (node (lf 127005338427527) (lf 15906611405) (lf 8892402629997261095088) (lf 15771959336)) (node (lf 11879702695) (lf 47834259308566) (lf 69827176546366) (lf 136353804124246))))) (node (node (node (node (node (lf 286727) (lf 15772418144) (lf 286727) (lf 286727)) (lf 16040583343) (lf 9076798001593970114710) (lf 140204578824415)) (node (lf 9731956871) (lf 9076626847213796245654) (lf 1876069) (lf 3309885)) (node (lf 6241361941) (lf 1459208065340948484) (lf 62129722662957) (lf 131951059927056)) (node (lf 1384489) (lf 7449747535) (lf 1007699) (lf 100067638165556))) (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 91882494582086001678942224) (lf 6376087579) (lf 141304224686305)) (node (lf 1204243) (lf 16845889723) (lf 56631493189671) (lf 3195211)) (node (lf 417827) (lf 127008023060679) (lf 130307497500845) (lf 1925148)) (node (lf 101716168319113) (lf 62128917192783) (lf 1126035161941164210) (lf 117659958689846))) (node (node (lf 4764803079) (lf 12550840499) (lf 53332690034775) (lf 3227913)) (node (lf 10182836931262867980292) (lf 11658900732827557789724) (lf 9076843046387410583718) (lf 3277149)) (node (lf 125905692598437) (lf 630851) (lf 132507192058063) (lf 1638563)) (node (lf 1925293) (lf 8855446076609906933904) (lf 8389615675) (lf 15302418532))) (node (node (lf 1140924421) (lf 99517749035156) (lf 17114587351) (lf 3260711)) (node (lf 12282159239) (lf 17114325167) (lf 128108474212521) (lf 3309935)) (node (lf 56628540203047) (lf 5436448837) (lf 62129789599792) (lf 17046683683)) (node (lf 11611185293) (lf 1810581) (lf 141304224653533) (lf 15436677222)))) (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 3288719401) (lf 15101255881) (lf 9445881521099733975230)) (node (lf 1187857) (lf 136901614297269) (lf 59380406452260) (lf 3350935)) (node (lf 12819112087) (lf 13490495621) (lf 68726792429645) (lf 286748)) (node (lf 26940786647049) (lf 7449862223) (lf 679987) (lf 117659824472116))) (node (node (node (lf 2483200005) (lf 136355548954736) (lf 2483200005) (lf 2483200005)) (lf 132503030833321) (lf 1810525) (lf 1157563659344281824)) (node (lf 1812127763) (lf 483381) (lf 56631426072614) (lf 3342667)) (node (lf 1466531) (lf 127007486173319) (lf 1957999) (lf 17046683676)) (node (lf 8560118009301034123428) (lf 62128917192721) (lf 17114783975) (lf 15772074038))) (node (node (lf 4765048839) (lf 12550824083) (lf 69825498701903) (lf 3326223)) (node (lf 1237015) (lf 4228309039) (lf 136904835916005) (lf 3211615)) (node (lf 125906229502117) (lf 745539) (lf 132507191861423) (lf 15033720928)) (node (lf 1925307) (lf 5839151123) (lf 17114833147) (lf 1925315))) (node (node (lf 92918464454791) (lf 34088551858214) (lf 53332690051153) (lf 3195179)) (node (lf 1543675913) (lf 1597507) (lf 136904835670185) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 141303419347177) (lf 11274838056)) (node (lf 1433647) (lf 1761367) (lf 139105000063196) (lf 16913072252)))) (node (node (node (node (lf 1335431) (lf 136354743648356) (lf 1335431) (lf 1335431)) (lf 62125695688721) (lf 2040009) (lf 141304359002361)) (node (lf 360314359609655304) (lf 136351858475176) (lf 128108474179749) (lf 3293509)) (node (lf 999903581619568790) (lf 15369543813) (lf 139104396091621) (lf 12214255644)) (node (lf 26391030824968) (lf 14966989007) (lf 2023635) (lf 15772057652))) (node (node (node (lf 10000343173) (lf 139654620758136) (lf 10000343173) (lf 10000343173)) (lf 1080961229026328720) (lf 53332555702301) (lf 3227907)) (node (lf 14161207443) (lf 434221) (lf 128108608413863) (lf 3260753)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 69826572574799) (lf 12080930868)) (node (lf 8560118009301034107016) (lf 114912858284177) (lf 16577781943) (lf 139650191573046))) (node (node (lf 11208351879) (lf 29140413874196) (lf 15101321435) (lf 3293467)) (node (lf 5838659591) (lf 69823216672815) (lf 132506789404873) (lf 3195245)) (node (lf 8412526037914533249156) (lf 1794253) (lf 8855513644349823500462) (lf 15436374118)) (node (lf 401453) (lf 1728659) (lf 17114816699) (lf 16644595832))) (node (node (lf 110510650499205) (lf 101717107957927) (lf 6510329936) (lf 3326251)) (node (lf 163848) (lf 811075) (lf 9150666052578913616040) (lf 10939924496)) (node (lf 127005875314855) (lf 15906513101) (lf 141303419314353) (lf 123156577386536)) (node (lf 4228243495) (lf 52232641372183) (lf 69827243663423) (lf 126458199326806)))) (node (node (node (node (lf 873787397950718084) (lf 131956831289446) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670225) (lf 6376104027) (lf 141304358969569)) (node (lf 97317584773257) (lf 1007675) (lf 1044961022799544484) (lf 3227975)) (node (lf 15033704592) (lf 12027664488512300269574) (lf 139104396091565) (lf 14362001436)) (node (lf 101716705222823) (lf 13893165199) (lf 2056371) (lf 139650057355316))) (node (node (lf 11074183301) (lf 3959873587) (lf 16980386013) (lf 3326211)) (node (lf 3556941843) (lf 1024045) (lf 135805189808295) (lf 3277139)) (node (lf 88253503491431971867082756) (lf 13490512009) (lf 13503521126143398363182) (lf 1597475)) (node (lf 385059) (lf 132506252353737) (lf 1153058410315186360) (lf 14362894422))) (node (node (lf 13356032135) (lf 101716973625493) (lf 14967070935) (lf 3326245)) (node (lf 10256777044238822162438) (lf 17114325179) (lf 136905372803301) (lf 3162479)) (node (lf 56628003282983) (lf 1794243) (lf 62129856946257) (lf 16107462768)) (node (lf 368653) (lf 1728709) (lf 8389501021) (lf 17047249022))) (node (node (lf 9887797121270329483268) (lf 135801968320663) (lf 1859683) (lf 3277107)) (node (lf 14698373275) (lf 1859779) (lf 2056427) (lf 13422952464)) (node (lf 127005875298439) (lf 15906480269) (lf 9445818464107209818288) (lf 131952670539816)) (node (lf 16040468655) (lf 51682885550102) (lf 69827176415294) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ee18d844b07f1 0xa2241ec2b90e55 0xa12140c2810b32 0x170c2ff4289848a) (w 0x21062c385fe907f 0x32421c4dd0685 0x130a422c06500d2 0x17f2423c5990b46)) (q (w 0x50c29548498a62 0xf8c1bc82670296 0x1624138484b8b4a 0x213e2c783fa909b) (w 0x402428c5cf0bd1 0x199a429c24d0496 0x185c42846678dca 0x215e24084aa90ab))) (q (q (w 0x1e6c42cc4170f19 0x217637786a690b7 0x17b236cc6e50db1 0xb94142485f8b9e) (w 0x145c24d48618b66 0x17ea432c30d10c7 0x21a61fc88678b0e 0x742435c5cf0bd5)) (q (w 0x4ac0a1814b1026 0x21be16885fe90db 0x217a438c17900c1 0x166413148738c36) (w 0x21de11d825690eb 0x21e621785010bdd 0x17c223ac44508e9 0x1b44356487b8a2e)))) (q (q (q (w 0x21f60e083510cea 0x21fe27d854d03a1 0x98a440c175050d 0x7a441c0c90492) (w 0xe4443448858192 0x10bc2f6438d871a 0x190433b43918216 0x16cc14246778382)) (q (w 0x221e42083f890d3 0x7a444c2c905d9 0x13223ebc7610fae 0xa02445c1770b6e) (w 0xb740e8488d82e2 0x99c2d283ec911f 0x16a430b85be9123 0x225614985be9127))) (q (q (w 0x225e095812d0365 0x17fa44cc5010be1 0x16cc143489b8b92 0x19d633a81c0913b) (w 0x6d244fc5310c01 0x160a450c4dd02f2 0xfea451c51f045e 0x16e414348a59082)) (q (w 0xcac19187e0914f 0x22ae23387f09153 0xbb2442c0cb1109 0x22be16888ad8442) (w 0xbb2458c4290885 0xb4413748b385a2 0x22de186849e916b 0xfe245cc5d90b4d))))) (q (q (q (q (w 0x217437048bb889a 0x22fe29f88bd86a2 0x4cc0c848c185a6 0x23162c4886e9187) (w 0x232622688c7916a 0x182a465c23b04dd 0x1bac31b48cd8b9e 0x14b2467c00d0ce2)) (q (w 0x234624d849f03d2 0x14b40f281e9036d 0x235609b819091a7 0xfb246bc5010ad1) (w 0x214c08d48d9885e 0x167c30a48db850a 0x237e21c847891bb 0x992470c1010235))) (q (q (w 0x8842b448e3848a 0x239e12381d091cb 0x1232474c5230935 0xa9417448eb826e) (w 0x18fa152c119022a 0x92405c463f8c82 0x23b612282628c83 0x169a477c24b03a1)) (q (w 0x14841b148f18ba2 0xbec2c0857b072a 0x16040f285788a43 0x23d6200861291e7) (w 0xffa47bc5d703a1 0x105c3d248f981b2 0x23f611d827291f7 0x113447c48ff81b2)))) (q (q (q (w 0x56c46488fa91f3 0x240e20b87729203 0x3da482c4170665 0x105c3f849078186) (w 0x242e46487a49213 0x23fe3db88ff0f3d 0x32486c3a508f1 0x1faa487c6390c6e)) (q (w 0x3d2488c7e50a06 0xf6445c491380d6 0x22e633b86e887b3 0x178248ac0cf01e1) (w 0x834176491786e2 0x5ec47782849233 0x91413048ef825a 0x92c15385a69237))) (q (q (w 0x5ec09681d111de 0x247e124801e923b 0x702490c17303a1 0x14042f048cf919e) (w 0x249633881c09247 0x1222493c58d04dd 0x1aa41a849298b0a 0x98c0a4891e8d53)) (q (w 0x18c07b491f84d2 0x24b611088d49257 0x246a497c03f04c5 0x18dc4224931851e) (w 0xa3c14449338c72 0x24de292849c926b 0x22d449cc5890bfd 0x18cc318800c9277)))))) (q (q (q (q (q (w 0x18ce06c83fc8c63 0x23da49ec0cf07fd 0x118430a48f789fe 0x11ca4a0c5d5127f) (w 0x35407a4943888a 0x251e05d80f0928b 0x173c3064949819e 0x253616482749297)) (q (w 0x10344a7c2fb1209 0x254e02f88a912a3 0x105c480c9010fe1 0x8040bd894b12a6) (w 0x22e24a9c5ab097a 0x17fc0fd853f059a 0x31407b48b98bf6 0x18dc006884512ab))) (q (q (w 0x1d140e086710c72 0xc8c3b9863790b6 0x174c0e881d3129e 0x169c16682d309fe) (w 0xf2c1e7884101ae 0x11341fc83ff05ea 0xfbc25d83190b76 0x4b40c08277051e)) (q (w 0x12dc2d585bf00be 0x60413c894b1212 0x16fc02f812d12a6 0x9de2d584bd096e) (w 0xe6c466890b11fd 0x105c1f782fb0666 0x56c13b81770526 0x16ac2df84bd00be)))) (q (q (q (w 0x10343f04277896e 0x9dc338c4170c73 0x2116226867084ef 0x210416682d30c6d) (w 0x18de06b80d31176 0xf2c31b81d31239 0x12ec18c88bb07fe 0x5dc3b987b906ba)) (q (w 0xbec1998319127a 0x103420b87e100be 0x21142d585bb0b7a 0x23243f0463784ee) (w 0x18dc20684170f4a 0x364139463782b6 0x185c31b8908908b 0xa4c48f463784ee))) (q (q (w 0x242248fc12d11ff 0x103419949538c2e 0x10bc239495785f6 0x6024adc44d12b3) (w 0x242a4aec12d11da 0x1f842de895d02f6 0x56c20b89570656 0xbec096805f110a)) (q (w 0x61c13b863712a6 0x242e20b87e884ef 0x221413b891f1205 0x17c09682fb0c6e) (w 0x17c44288fe84ef 0x9ca31bc2fb025a 0x36447fc3fd0b1e 0x254e18b849e923f))))) (q (q (q (q (w 0x16f430989011151 0xccc1cd84bd0b56 0x7a2dec05f05f6 0x169412483ed0082) (w 0x22142de826304d2 0x80417d812d00be 0x110c206841702f6 0xd6c1a9846d04ee)) (q (w 0x105c17d840d0666 0xa3c47645bd80be 0x221431b85bd0302 0x16f602f812d05f6) (w 0x24f231bc2e50c29 0x10bc23c49018632 0x255e06180f0927b 0x11ca4afc58f1175))) (q (q (w 0x250c30a4961889a 0x9dc19187ee9287 0x241602f82fb120a 0x9dc48283270fdd) (w 0x241602f894e84ef 0x1e1213bc2bb04ed 0x169a4a7c775089a 0x1e324b1c3d7049a)) (q (w 0x254419185bd04ee 0x2cc08a427780be 0x16f628185e0822b 0xaa615582a90b4d) (w 0x1b3a155c0cf07f9 0x1b3e22a835110ba 0x175c0c082dd0c29 0x1fca42ec12d0392)))) (q (q (q (w 0xc6420a87a9123e 0x2546206827702b6 0x24b440185270935 0x23cc3bb87911012) (w 0xccc19d83390832 0x175447b839b06c6 0x23d4306861309fe 0x5dc0bd8279051e)) (q (w 0x16ac096815b12a2 0x12ec25b805f05f6 0x16ac2df8277097a 0x10544074279896e) (w 0x9e613b82790677 0x127220cc28f0b7d 0x159225dc49f06f2 0x9dc19d48f58a02))) (q (q (w 0x187c19187e28677 0x241413b82790676 0x241419387e2920b 0x9dc13c833b0c3e) (w 0x95c2c6848a84f3 0x16041bb857a8677 0x24162c584aa8c3f 0x14c42fd495187fa)) (q (w 0x259e2a981d092cb 0x24be122892f1261 0x183a4b4c06b0dfd 0x1204256496b88ba) (w 0x1a4e377869292db 0x17c143496f8d66 0xe742ac497180ba 0x14ec29e887c92e7))))))) (q (q (q (q (q (q (w 0x25de2c584ae92eb 0x130a442c2fb1109 0x14c425649798906 0x1fa4274882692f7) (w 0x25f62e185fa89d3 0xff24bfc3190995 0xc64257497792ee 0x260e21f85f09303)) (q (w 0x9a24c2c3010919 0x17aa4c3c0370072 0x15426349898a2e 0x2636298897c9317) (w 0x9824c7c59b0c19 0x16bc26349918b46 0x18fe31f800c9327 0x17824cac5af0985))) (q (q (w 0x16d426349978b86 0x223a4ccc483099a 0x54413242e385c6 0xa241008286911f) (w 0x174c0e88201848a 0xb24140499b8b26 0x14c42b2499d82b6 0x26862978614933f)) (q (w 0x12ba4d1c2e30511 0x17042f749a58902 0x268e2d989a2934f 0xa0a4d4c08b0745) (w 0xc2c24d49ab80b6 0x120c26049ad8a32 0x26c62e185fc935f 0x1ed44d9c2c10e2d)))) (q (q (q (w 0x208c1608724936b 0x26e6160871c936f 0xb2430749bb8fde 0x26f62c485c104e2) (w 0x183a4dfc59b0941 0x270647b81d105be 0x184630885930c25 0x176a0c1c12d0305)) (q (w 0x13ec2ad45db89fe 0xcde17d83368ab7 0xcd22abc4fb0aad 0xbfc242433585f6) (w 0xcce17d8332890b 0x6120c0c12d0301 0x13ec2ac4185825a 0x14ae27c852a8ab3))) (q (q (w 0x552296c4f90a59 0x4ac0a941558256 0x55e095815682a7 0x24d20acc12b02b1) (w 0x16b420c46138b5a 0x24d627d89728833 0x5ba0b5c12502d5 0x4940b6416f824a)) (q (w 0x90e093824282db 0xc121e8c2f507a1 0xbcc18f430585e2 0xc861798320863f) (w 0xc1a09fc123027d 0x48c0a0430785e2 0x228603988a08283 0x23ba497c28f125d))))) (q (q (q (q (w 0x71c29048ef8b6e 0x234e27c88d28a43 0xe32425c4f91095 0x16dc48e438d88a6) (w 0x18f631e800c923b 0x3231ac6350019 0x19b40e0400d8c76 0x19b633781c08c77)) (q (w 0x90a0e0c6730381 0x19fc121466f8cfa 0x19ee33d82428ce7 0xd42121c6810485) (w 0x1a9c1a8467d8d4a 0x1a0635583508cff 0xd42352c6ad06a1 0x1afc1e843518d5e))) (q (q (w 0x1aae36083d08d4f 0x17321e8c6bd07a1 0x1bb432945cd8de2 0x198637686608ca7) (w 0x1b3234dc6ed0d35 0x1bb436f46ad8dda 0x18ee376863a8d5f 0xf4233ec6ed0cf9)) (q (w 0x1bbc36b43d18dda 0x18d637786348d7b 0x19ea336c6ef0cd9 0x1bbc33f467b8dde) (w 0x191e37586468cff 0x199232dc6eb0cb5 0x1bac34a46658dd6 0x1a7e375869e8d2b)))) (q (q (q (w 0x1ada337c6eb0cdd 0x1b9400646b78dca 0x70637281c0801b 0x1932340c6e50d01) (w 0x1b4432b464d8da2 0x1a5e36886968caf 0x1ae2350c6d10d41 0x1b4436446b98da2)) (q (w 0x18f6368863c8d7f 0x1a32352c6d10d49 0x1a3c327468d8d1e 0x197e347865e8c9f) (w 0x1922335c68f0cd5 0x1a3c32546498d1e 0x1a3e3e7801e8c97 0x7a1acc359003d))) (q (q (w 0xbe400f42fd85fa 0x1b0639f801e85f3 0x7a177c2ef003d 0xbfc00f42fb85f6) (w 0xd561aa801e85ff 0x7a1afc35f003d 0x1f1c00f46c98ee2 0x1b463dd801e8d9b)) (q (w 0x7a36bc7db003d 0x1f4c00f46df8fbe 0x1bae3df801e8dcb 0x7a376c7a3003d) (w 0x1f0c00f46ef8f96 0x1cfe3c5801e8de3 0x7a37ec6fd003d 0x741b1401f8e36)))))) (q (q (q (q (q (w 0x1c6e3a18362803b 0xd8a009c01306c5 0x1d6c38d40198032 0x1a3e3ad868e86c7) (w 0x1b02242c1310909 0x1d0417746c18242 0xbfe09882fe85df 0x1b32364c7330d91)) (q (w 0x1d1c36846cd8ea6 0x1b5e3b286d68da3 0x1b9236fc7690dbd 0x1d2c37546e58ebe) (w 0x1bb639d86ec8dd7 0x1bc2377c7570ddd 0x1cdc39f46f18e9e 0x1bde37b86fc8e37))) (q (q (w 0xa0200fc711003d 0x163412b46fd91de 0xcee09b833a8e7f 0x123a3a1c5010941) (w 0xaec3964771826e 0x743eb478b8572 0x1e8e41480130032 0x5dc3ddc5b7098d)) (q (w 0x6cc0f181588f7f 0x1f0e0bc84dd1142 0x21a23e3c59f04c5 0xdc443e47cb85c6) (w 0x1f3e245848d03b2 0x9923e9c22505d9 0xb0438a47db8292 0x5dc26147df8576)))) (q (q (q (w 0x65a450c5451053 0x17f2111c22300d6 0x166c2e084cb0a5e 0x25ce1d280a491df) (w 0xc1a4e1c03f04c1 0x122433e81390d22 0x16142f049c58916 0xeac23c49c78916)) (q (w 0x272e0f4852a9393 0x17ac2f6826106fa 0x233a4e6c5930b32 0x183a4e7c15f02ca) (w 0x14bc2b249d18b9e 0x7a40aa49d38a02 0x167c1308263007e 0x243a4eac5f10bda))) (q (q (w 0x112444d49d781a2 0xe9c1d583509137 0x276e06080f693b3 0x15a24eec16312d9) (w 0xb6243cc47910f2 0x277e14d866d0d12 0x278607a826d0329 0x278e09281230321)) (q (w 0x2e61ed80e30171 0x279635286db0a29 0x3444f3c24104e1 0x27ae224847293d3) (w 0x27424f6c16f0321 0x27424f7c5b108ce 0x10bc44c49f18b62 0x21aa4f9c4790ad2))))) (q (q (q (q (w 0x1f7424489f58a02 0x27de17882f70f8a 0x65a4fcc58f04e1 0x174c2f649fb80c6) (w 0xb1c0e0868493fb 0x1946006865093ff 0x20a4f5c43313d5 0x4e4183408386f6)) (q (w 0x16141bdc4890916 0xa6c16986769403 0x27ac4ec89e3057a 0x2816205871c9407) (w 0x1fc2503ca0305d9 0x28145038a098816 0x1574236862d13e6 0x34405e80f0940f))) (q (q (w 0x278449989249417 0xaf417682cb059e 0x1212499ca0b13c6 0x3ac2d384070972) (w 0x27fa505c7a5048a 0x102c5054a0d83c2 0xbb4164861509f6 0x16c450284671266)) (q (w 0x281e1e98a070b9e 0x282e06480cb05dd 0x281c507c40b0f71 0x2846499871e940f) (w 0x280c38f4a138f7a 0x11b4400862d13e6 0x281c17687bd0aba 0x99c1f385ee93e7)))) (q (q (q (w 0x6442b281330a02 0x1c7a501c1f703f6 0x173c50189df057a 0x91417689f30be6) (w 0x278c5038a130f4e 0x27ce1be85ec93bf 0x12aa501c0bd0c79 0x9ba503c4810a62)) (q (w 0x6436f4a138b12 0x1d4250ac82d0026 0x285e09181290916 0x275a50cc38f0ac5) (w 0x8844ef49d781aa 0x286e281848893bf 0xbc417b87c50fb2 0x159c1c78476943b))) (q (q (w 0x271250fc9d906a2 0x1fba4e2c5850b8a 0x1a41834a218816 0x20fa511c197091e) (w 0x28962a186770536 0x2894513c1fb05d9 0xdec2408a23026a 0x19f433f86910dc2)) (q (w 0x1784218846f143e 0x15941d383ab138a 0x27164f185030ad2 0x185250fc23f0b21) (w 0x102c3f24a258b62 0x88451089c51453 0x1c7a515c9df143a 0x8844e24a2d8872)))))))) (q (q (q (q (q (q (q (w 0x287451587f50ffe 0x57c25649c593be 0x7d42fe49df8a6a 0x7d43004a2b83e6) (w 0x2ec07b4a2f83e6 0x99c12282969463 0x12c0c94a3384d2 0x144a51ac06501ea)) (q (w 0xdac51bc67d0daa 0x1a40c94a3983b2 0x28f60ec8a369477 0x7cc0f88a131455) (w 0x28fe018848e9427 0xecc520c67d0d61 0x9ba522c7d11487 0xbdc1bd4a4785aa))) (q (q (w 0xecc35986930cfe 0x16340c4826e9493 0x144a525c489091e 0x8fc5234a4d83b2) (w 0x1b54246863b0312 0x144c39e82f105ee 0x18fc34c4a37946e 0xbc40188a47860e)) (q (w 0x1af45268a48949f 0x2332524c3b30d66 0x16d42a28a518c32 0x294e3d887ad0f6e) (w 0x9ca52ac2e513a1 0x3da52bc0f5031a 0x1a42478a598062 0x34406a86350272)))) (q (q (q (w 0x285c1bd858d14ae 0xd3c34986bd149a 0x295e1d98a490d66 0xcc400e80130da1) (w 0x169c3f385d10656 0x1224203847f0902 0xd941b385b9048a 0x1e9451c83d301d6)) (q (w 0x27143dc87e91492 0x296e2248385088a 0x28e416883671495 0x271452d87b91492) (w 0x121252dc449070a 0x233412285a70a8a 0xf4c2e785b10c32 0x1fac3f487f10f4a))) (q (q (w 0x297e337892494bb 0x271452e42a18542 0x297610f8a5b088a 0xdac30782c91495) (w 0x18642e785b106ce 0x29743f587f114ae 0x2714205821f14b6 0x11e42398385088a)) (q (w 0x296e29f85fc9497 0x288252ec58d095d 0x7c413a4a4b9496 0x4e40c94a6183e6) (w 0x1f443ae887c94c7 0x18a42fe852f0afe 0x177410682eb0566 0x75c2e18a2b0be6))))) (q (q (q (q (w 0x11242f085010a1e 0xe944e2846d0b86 0x1782532c479070a 0x24a628783671252) (w 0xe1433a86b90765 0x299e15984791252 0xc1c4b7c96f0765 0xc0918129091a)) (q (w 0xe140eb820f14ce 0x31a533c4791252 0x87c53340c78ca2 0x28ca328ca4b138a) (w 0x19442394a4b8266 0x294e52987b48ca3 0x25b2533c04d095d 0x122a534c1f503e2))) (q (q (w 0xe3c2554a6b8902 0x1a452c4a6d8712 0x3d4054863e94b3 0x29be0c7813901ee) (w 0x1232533c04b14cd 0xc1a538c1390062 0x119c41c4a7386ce 0x29de240848894eb)) (q (w 0x28ea51fc139147d 0x1b5436e863114de 0xd341a483b29477 0xdbc1b9848e8693) (w 0x29e605e843a94df 0x1aa4340890f0d8e 0x16e4075828a94f7 0x99c2cf85ec94fb)))) (q (q (q (w 0x1b5432980de94ff 0x194e1b98a3c81bf 0x3dc540c0bb1465 0x61c541c133031e) (w 0xb343708a5a950b 0x29ac2c2887d0cfe 0x285c5428a6f0916 0x271420f844f0ca6)) (q (w 0x296e10c820f0ca2 0x2934543c6770db9 0x194c166889a9513 0x161445c46539512) (w 0x194e329848b14d6 0xb342c28a890915 0x194c1c386010bf6 0x1a5c183465386d2))) (q (q (w 0x285c2468a4d0db6 0x2a1432980030252 0x271452d847706d2 0x296e10c820f0ca2) (w 0x17f429f848106f5 0x1b8434a82cd0b96 0xdee33f86a910fa 0x2a2e16685cb0bfd)) (q (w 0x194e23b8a850ca5 0x293451b80df01e9 0xd3c2468489031e 0x2c17882f7068e) (w 0x86452d834b0012 0x1b3a06fc9c5041e 0x1514308434f883e 0x20c441c882314ea)))))) (q (q (q (q (q (w 0x1a54362843a946f 0x1b165278307017a 0x151426b83c10af9 0x20e438588230fde) (w 0xc9c2604a5b9062 0x2a362a284d714eb 0x28da547c48114cd 0x185251bc83905ca)) (q (w 0xf4c1f64a9188ce 0x1edc2338a529527 0xd3e537834e952b 0x1af41838a4d091d) (w 0x11dc1d986b30d26 0x1a41a7ca6f069e 0x1afc53c46bd81ea 0x123c52686db1476))) (q (q (w 0x63435e834d0d8a 0x28d407a80f100d2 0x29ac0b746bd94de 0x1b743318a4d1477) (w 0x3dc054863f0c6a 0xf041a14a798326 0x1c3426b8327152f 0x2a6641987f1104a)) (q (w 0x1b6c35f82b10875 0x1faa544ca4d1512 0x2a6430c8a9b8816 0x29bc544848f0602) (w 0x130423f848a953b 0x151426b83270a02 0x20e441187ef14b6 0x294c2dc8a9d1062)))) (q (q (q (w 0x217c54c4a5b841a 0x17c4280848f0602 0x294c52d8a37946e 0x10bc2228389134a) (w 0x119c54c4a53869a 0x296c544848f0602 0x269454a8a3714de 0xd3452984770706)) (q (w 0x29e4031818d069e 0x29bc51a8219085e 0x63610f820f0d7a 0x120436a866102dd) (w 0x64c247848d149a 0x29bc0c6806914b2 0x19444e28a85146a 0x9a20c6c20f01be))) (q (q (w 0x4cc0c780f70176 0x2934523848e869f 0x28de537863f0dba 0xd3420f8a5708ed) (w 0x293436d86bf0876 0x296407b848f0182 0x1af40688a3700d2 0xa5c1a78a3514de)) (q (w 0x27140c3818d04d6 0x63610f80df0ca2 0x18642e785010bd1 0x1d9c3ae8a17069f) (w 0xd3c24446bd8ec6 0xbdc3ec87d10fba 0x37c35e818d05e2 0x37e328842f138a))))) (q (q (q (q (w 0x113c23b83870bf5 0x11541d98476831b 0x1af605480c6869f 0x281251bc04105f1) (w 0x102c3d24a478872 0x194452380de949b 0x194606486cc81bf 0x2512529c51f02a9)) (q (w 0x37c514494580ca 0x295e017819281bf 0x4c00e80190d99 0x64451a8a3a94b3) (w 0x19b4333813503c2 0x28ee4f186890d16 0x1a942898a010319 0x1b541638433086e))) (q (q (w 0x18ec33a86830d22 0xa6c51d82d913c6 0x19ac34c4a0185da 0x28d45358a2302de) (w 0x4d40f0819114de 0x1a40cb4a019402 0xd2423b4a358272 0x115423b4a3b883e)) (q (w 0x28ec21d834506d2 0x1a1c35686b70d7e 0xd1616386830d0a 0x28242e786190721) (w 0x2a6c08381031442 0x65403583450212 0x9440dc82d303ee 0x144a081c2ed0536)))) (q (q (q (w 0x1c6424482bd150e 0x280417882f7068e 0x278c1288a470206 0x9ca081c2ed0536) (w 0x288c12080d10316 0x18ec33a86910c7a 0xafc38c8a3513c6 0x42621a84390bbe)) (q (w 0x3c43598a3b0d89 0x29bc511826d0d26 0x4d40f08191091e 0x9b64a28a3513c6) (w 0x1ac4369834b069d 0x19dc2198933086e 0x42413683450c76 0x278416782d100d6))) (q (q (w 0x278c1288103128a 0x37c4e282ed0536 0x42606586d68207 0xa2a136c133032d) (w 0x2ec525434582fe 0x17fa1a5c0f7032e 0x4ac51b434f8592 0xd2e0c3834a8bbf)) (q (w 0x17fa048c0850121 0xb045024687889e 0x29cc1b3896e8d7f 0x123c0fb8a0c8d8b) (w 0x1b4e14d89e30322 0xd2422a82d313fd 0x1a0c34286ad0d6e 0x278c3698135058e))))))) (q (q (q (q (q (q (w 0x5ba22ac29b070a 0xbdc24086651266 0x64424681f7124a 0x1aea356c2ed13c6) (w 0xdb403f83b30c96 0x341a383b280ff 0x109c07c86550d6e 0x3c403f810b015e)) (q (w 0x1ab40998a330176 0x1ac3628455057a 0xbb414d834b00ca 0x28d44f1818704a2) (w 0x3623c8473070a 0x1afc08180df138a 0x2be2e585fc80ff 0x21aa06fc54b1199))) (q (q (w 0x186442f41038a3e 0x11560ad828a8697 0x144203fc07f1451 0x14fa288c6a50db6) (w 0x83c513464b8dd2 0xc7c34f86e30a82 0x58c4ee89a50716 0x16cc3fb87a7128a)) (q (w 0x1c7a32ac5f30b5e 0xd2c3ff86ad8582 0x86433a46b78ff6 0xb4c43e46c5841e) (w 0x1b14369c2ed057e 0x10c40c686a50566 0x194a499c5c3086a 0xdea329c219041e)))) (q (q (q (w 0xdee10c820f147a 0xdea4b7c4370e3d 0x24cc329841f089e 0xb441698a0086f7) (w 0x24cc4b7837b05da 0xdee3de874904a2 0x1b4a329c2d305d9 0x1d24159892914ca)) (q (w 0x112423c83850f7a 0x1b4e03f87f508e6 0x24ce2a4817b0985 0x29241b38a83091d) (w 0x344b7c21f1472 0x11e41c284490da6 0x1adc400837b08e6 0x1fd43de89c5030e))) (q (q (w 0x27743fb437b80fe 0xb8c29785450f4e 0x1d2c3fc89d1119a 0x186408186550c32) (w 0x27143fd86ad0ffe 0xdec2178473088a 0x40a32ac07f0fea 0x61c4b746b78c32)) (q (w 0x112423c83850f7a 0x10bc006842f08e6 0x10bc32a88010da6 0x1fc3fa89c506f6) (w 0x4c00c86ea801b 0x11a403fc7f9003a 0x195634582d886f7 0x151420385a10981))))) (q (q (q (q (w 0xbb2345c4d7064e 0x166c30a46d3859e 0x40c171860e92df 0x101a4e2c5cf0c32) (w 0x231413849e187a6 0x2806240848c918b 0x14fa506c4410f45 0xdac2f04a218dce)) (q (w 0x289e1ad84429447 0x32514c5d30bd5 0xb4441f4a37881a 0x10cc21b8a429473) (w 0x74428f85ea9477 0x292609a848e948f 0x11ca52dc0190bbd 0x29e638b8a658872))) (q (q (w 0x1514305859b0985 0x1302541c4d50c3a 0x151413b860b0b36 0x2a0e30e84d51506) (w 0x1a924c0c981080d 0x1b4a542c44f0892 0x112435446d3841e 0x7450a4a87889e)) (q (w 0x185c4354a15905a 0x2a561ce86149513 0x98254cc3ad08f1 0x7a54ec12f0256) (w 0x643724a9f8196 0x1782550c827003a 0x32454f4aa38b8a 0x231616888c4953f)))) (q (q (q (w 0xbec09788f106c5 0x8140c04aa585fe 0x1212553c4c70982 0x270c131448589fa) (w 0x2aa60b181909387 0x81c2ab4aab8266 0x2a222abc9f1119a 0x10a42ed49f193e6)) (q (w 0x25b40c4856493e7 0x110442841898916 0xb9c3064aad8a3a 0x28dc3f04aaf8a9a) (w 0x99a51bc00d082e 0x294c13043eb87d6 0x164c2cc85eb1386 0x1204298818894a7))) (q (q (w 0xe661cc85588313 0x2ac63bc828d0f55 0x4fa559ca6905d9 0x11da55ac02f0cb6) (w 0x13c18f4a6d94da 0xb3c0b3826e956f 0x275c0b482729573 0x2aee33a89250c7a)) (q (w 0x2af61c383830955 0xbdc2444a6d94da 0x8e42c84abf85e2 0x2b0e0ee813e9583) (w 0x2b162a284d70981 0x2282546c5b11519 0x14bc25648a189b2 0x130413c84c2958f)))))) (q (q (q (q (q (w 0xcca13cc5a90be6 0x101602e839b080a 0xa0224cc49907d9 0xe6c19b4ac9819e) (w 0x2b3628185649597 0xfe2567c5b31295 0x145c2f44ad1888a 0x262e029898a95a7)) (q (w 0x61256ac05f0501 0x81602f8205097a 0x11e256bc3af0ad1 0x294c4e64ad9875e) (w 0x10424b815494a7 0x125e1d283428083 0xfb256dc5250bdd 0x11143074add87aa))) (q (q (w 0x146c0a7849c95bf 0x2b8e26a85be95c3 0x9de26082770985 0x9142d689ab0c25) (w 0x2b9629b85fa9357 0x27421c6c38d0725 0x39c14343938b52 0x2ba6223847295cf)) (q (w 0x49c1374aeb8862 0xbcc3194aed824a 0x15343084aef85ea 0x2bce20987b895e3) (w 0x1ee420586330f79 0x1e863d082f505e6 0x154457ac3230981 0x15143054af78b5e)))) (q (q (q (w 0xbcc45d4af98b5e 0xa7c50f4afb85ea 0x29d62da8a74943f 0x2bf600e801305dd) (w 0x184257fc1e902a5 0x11a43084b0188ba 0x120c45b4b038a96 0x2c1e18684a2960b)) (q (w 0x1f021c9c6170725 0x87c1764b0995f6 0x2c3629784aa9617 0x21221bcc3790a55) (w 0x3a42034b0f85a2 0xbd417983f89623 0x2c3e2e18b0e9627 0x126a58ac0d904e1))) (q (q (w 0x113451c4b17861a 0xcb619684069633 0x2c6e13181a904cd 0xca424181791325) (w 0x264e00c8afc82f3 0x264a514c5171451 0x120c24f49938f9a 0x2c76168827095fb)) (q (w 0x12aa58fc0d90476 0x2c8629882f705e6 0x2322591c2210acd 0xed42c048c982c6) (w 0x2c9e2a7857a964b 0x2bfe24f8aff0935 0x222430a4b298b42 0x2cb6172828a9657))))) (q (q (q (q (w 0xa2a597c62710f5 0x1ef411c8b318b72 0x17e42fb83f90b22 0xbdc17a82f30592) (w 0x7e42a045f78f42 0x2cd631185be9667 0x2cde21f861b10a1 0xa1a59cc177050d)) (q (w 0xb241a24b3b8b46 0x37e22d80de868b 0x1f0222dc66502dd 0xae438c4af395e6) (w 0x2cfe2d98636967b 0x1e842e085f50fba 0x297a2fac52f088a 0x9ac005873d053a))) (q (q (w 0x17dc16c4a5f8f42 0x1a240b5821905da 0x6f4339867b0cce 0x9ac005800914be) (w 0x16440fc815b0f42 0xbcc25584af0bea 0xfe406782f705ea 0x1ef417a82f307fa)) (q (w 0x16cc5964009967a 0x1ef457d8af28017 0x17d62418864837b 0x23dc17780fb0559) (w 0x22dc0a7815103a2 0x1f343a0848309a2 0x17de3d082e5048a 0x17dc3e28a4b0919)))) (q (q (q (w 0x5ec0bf87b91416 0xb94434800b051a 0xbc406781bd0fba 0x1e2412285bb05ee) (w 0x243e487a1167a 0x1ef417a82f307fa 0x52c4714009941e 0x237400541bd851a)) (q (w 0x12bc255815b0a5e 0x199e42782728bef 0x19ee198808710e1 0x982432c1ff0ab1) (w 0xa0a434c14b048e 0x16bc26048718b6e 0x15142d784c891bb 0x283e311887a9417))) (q (q (w 0x12ac25781f902d5 0x297e24187be9497 0x19024d4c3b71351 0x452579c3d70192) (w 0x186c4b541158162 0x2b3e1718ace92d7 0x2cb606c884f04e1 0x2a8641380131541)) (q (w 0x1d40a2822d0361 0x2cf629384a0828b 0xff252fc4d314bd 0x2d0606e8273009e) (w 0x1d9a5a1c3830641 0x11344524b45916a 0x8844f14b4785a2 0x2d2e20b87449693))))))))) (q (q (q (q (q (q (q (q (w 0x1d525a6c0e70d81 0x13443ae897b92f6 0x1d14094812509c2 0x19f41e6831e969f) (w 0x1d5425684af0a76 0x1d7434884d70d36 0x12342878503060e 0x2d3c2c88751142e)) (q (w 0x1c0018127024a 0x170c39e81290246 0x1a6e06587da800f 0x1d1239ec0ed1101) (w 0xa344764007800e 0x1b040ba8ae68fb7 0xa34440c7db0192 0x1c3b385b3048a))) (q (q (w 0x1a44357854095cf 0x26944b683070636 0x285c3aa848d0a1e 0x1d7427084d70ea2) (w 0x4944f187450442 0x6fc09481230006 0x1d2420587448007 0x1c57387310006)) (q (w 0x102c0018748837f 0x6fc06587db0e62 0x25ea001c745000e 0x1d12003c74509ba) (w 0x3ac14341bf89da 0x4a409280068d5f 0x16cc44040078eba 0x2206122828d0d36)))) (q (q (q (w 0x6fc44080070ecd 0x2b3c5638754800f 0x1d7430c84d70206 0x4944f187450442) (w 0x1d8c09487590242 0x6fe00387310006 0x1d5435c8a6d0765 0x1d7428984d70db6)) (q (w 0x6ec094822108ee 0x64c035874513c6 0x269a0ddc123024a 0xdc40dd46db885e) (w 0x34246848b089a 0x6fc3b38b4f0ea2 0x4a409180070e62 0x15fa006c0031696))) (q (q (w 0x135c2808755158e 0x2d3c3a887450916 0x6ee0948123024a 0x12b4081852f159d) (w 0x189c0dd87550ece 0x1d143ae83bf09ae 0x4944f1820d0442 0x1d8c09487590242)) (q (w 0xe006874d0006 0x1cc2006c4090e91 0x1b02001c003000e 0x5d406480078d36) (w 0x40e1468245050e 0xde0a480370365 0xc13e81bb969a 0x1a0dfc0b1051a))))) (q (q (q (q (w 0x2c40df828300b6 0x1e14682450206 0xc058827f0375 0x246a081c007051a) (w 0xb8414041bb851a 0x2cc36041bf82e2 0xb6c14082ad02ea 0xfc0a181bf03a2)) (q (w 0x1c2c981030376 0xa3412287590242 0x40e4c283ec800f 0x1a6a003c0070fb5) (w 0x25e20dfc28d048a 0x1404245427d82f6 0xf0413e857d0ea2 0x1d143ae86f50a92))) (q (q (w 0x278c1068221043e 0x1d542db81290246 0x1a6e34f86e284ff 0x1404535830d0ea1) (w 0x1bd41e0857d0686 0x18c18c852f0eba 0x12b41068221043e 0x4944f18193095e)) (q (w 0x1d143a8c1290246 0x9fc00387310006 0x9fe00387310006 0xc2c1ed88f10039) (w 0x145c24e849b0bbe 0x1134209874c9103 0x15143b385c30bf6 0x219c1fd48f18a5e)))) (q (q (q (w 0x17ec36d847290cf 0x160c3a68629089a 0x15f42a287670a5e 0x64c03586f50782) (w 0x1d741068123024a 0x1d443aa89e30442 0xc00387310e8a 0x1b6e3a284131696)) (q (w 0x14fc1d986b90dcd 0x11cc1b485fb031a 0x18a24bcc44d08ee 0xf2c20985a711ee) (w 0x21743b3497b8242 0x16441fc85c3088a 0x130c18c832912f6 0x1d8c47885810982))) (q (q (w 0x146c28b848303a2 0x1d541e085b7142e 0x140411087510eba 0x1d6409081270db6) (w 0x9fc00182450252 0x1bd43a289e3041a 0x4945a5819300d6 0x9fe00387310246)) (q (w 0x145c3b182c10e1d 0x1404110875d142e 0x1b6e003873113c6 0x103c0bf88810c51) (w 0x120c54685471332 0x1d523a8c5b9064e 0x15f42978751095a 0x8843ae83c10b06)))))) (q (q (q (q (q (w 0x8340948759024a 0x1cc40018b4b048a 0x103c3a64003800e 0x1d2436d8003146e) (w 0x1ac3a286f504fe 0x48c09289e30326 0x3da001c0070e62 0x11644e8400780d6)) (q (w 0x2bb43b382c90b62 0x48e0938125116a 0x9fe093812504e5 0x49c092861b1689) (w 0x49409388b488b3 0xc22c87388db7 0x9cc06c874888b3 0x116409381250246))) (q (q (w 0x2112091c0030e72 0x1ce222cc127024a 0x1ce4576800305a2 0xb244f747518006) (w 0x16bc4a5476395da 0x1d8c3a4485d8a8a 0x22d4139876701b2 0xc39c8127024a)) (q (w 0x8941d788788ec7 0x98c0a188e69103 0x239e3ac812104d2 0x1b040e880b30559) (w 0x4840a4814304ba 0x12f401b40b38eb2 0x92420386c10966 0x239c05982610b4a)))) (q (q (q (w 0x1be037867a806f 0x12b43aa8553006e 0x16c423386150a5e 0x4a409280d90e92) (w 0x1cc4164827f019e 0x220437a8aed1692 0x18643ae80030e72 0x48c3a687630b9e)) (q (w 0x169c25c8406806f 0x96e12d83d30167 0x2cc0a483db0d81 0x12f40a240b384ce) (w 0x101c36081d10966 0x2cc2d28249048e 0x1d542a9806f04b6 0x119c30a852f095a))) (q (q (w 0xdc06c87490b62 0xb2439888810dea 0x9fc0678aed1692 0x49430c85cf0eba) (w 0x1ce409487590242 0x1d8c091874d0006 0xdc3a88766806f 0x14bc2228610806f)) (q (w 0x2ce30e85be80df 0x4862e1844d0bf5 0x1ce420684590e91 0x116439c41238006) (w 0x36006825b8006 0x119c2d8868b0e89 0x9cc067825b0e92 0x1b6c3b38127024a))))) (q (q (q (q (w 0x1d1213fc0030e72 0x183c2ce8407064e 0x16c401b827f0c5e 0x3412d874908ce) (w 0x9cc0678aed0592 0x1b6c3b38127024a 0x3600187390246 0xde0948125158d)) (q (w 0xdc30a859d1301 0x1d2423385b10252 0x33c57682c904b6 0x1d9c093812504e6) (w 0xe00187390db6 0xe001800d0ea9 0x36261839d0665 0x1efa01bc30d07d9))) (q (q (w 0x152c5924123801a 0x49e06c8666824b 0x4a61bf81eb0a55 0x7ae036864913b1) (w 0xc39a82b90e1d 0x96e1b4843a8007 0x6341c185871175 0x9f62db827c84ff)) (q (w 0x26aa1bfc61d15c5 0x186442e43db851e 0xdfe2d7837e88b3 0x9da259c5af1505) (w 0x16bc45042778b56 0x19262dc873c8973 0x1f0a33dc5cf13e1 0x16cc4e2468b801e)))) (q (q (q (w 0x155e2d885568d83 0x289a36dc59311dd 0xd4c1e346f586a6 0x165426443c78792) (w 0x185c33d43c9898a 0x1326039868a898b 0x1f5a33dc3691251 0x23aa345c78100e6)) (q (w 0x304501470f8902 0x167424c47318006 0x12662f685f114fe 0x233a39ac01d14b5) (w 0x7cc14d80a914ce 0x232c139819104ae 0x1ce600181630476 0x58c39c81d70321))) (q (q (w 0x1ce401282568e73 0x64c13587a10476 0x1ce609b848102c6 0x1cf63548695060d) (w 0x64a3a2c13d04ad 0x16fa3a4c16500ca 0x9ca2dfc5ad0522 0xf9c131474d82c6)) (q (w 0x34c1fe475193aa 0x13ac2df4755879e 0x1d762d98a548eb3 0x1d8e14d829d04dd) (w 0x7d40f989270959 0x1d9e06c80f283e7 0x169a3e1c81314b1 0x22862e7885d8b66))))))) (q (q (q (q (q (q (w 0x293a465c51f0be1 0xc07b80f50152 0x239e06983fa919f 0x2214475c33907d9) (w 0x36c120827291df 0x249e0fc854291e3 0x24a637984390e15 0x259a4bdc5530c29)) (q (w 0x259e2d784cb09f6 0x123424481dd0a25 0x23324c0c58b0a27 0x161c57249858c2e) (w 0x109621286a69333 0x122c1b8850710f9 0x17ea353c003091a 0x17f24d3c5c908a2))) (q (q (w 0x1a8c19049ab909a 0x1144229887c938b 0x186c3ae49e38006 0x27c62d083ec93df) (w 0x280e23b836908e5 0x25d245cc0031171 0xc4e749758006 0x1f3e00187ce939f)) (q (w 0x18d2318c0030c61 0xc31f46358006 0x243e001890e8c7f 0x19d231ec0030c79) (w 0xc33b46758006 0x249600189248cef 0x19b231dc0030c75 0xc0e0466d8006)))) (q (q (q (w 0x21f6001887c8383 0x1b12150c0030541 0xc4ff46c58006 0x285e0018a4e93ff) (w 0x31a513c00314f5 0xc35e40c78006 0x275e00189d68d7b 0x1d62001c0031575)) (q (w 0x19a40b647598c46 0x1a043634a4f8c7a 0x1fda52ac25b0d8f 0x29663f087f5160a) (w 0xa1a52dc63d0ce9 0x134c2614a7b908e 0x15f253fc48302ee 0x190a541c1e903c6))) (q (q (w 0x5aa321c06d0c62 0x2612546c9250cca 0x114c30049858b52 0x4c00c86f09577) (w 0xd42563c807003a 0xe40d74ae38c7e 0x4b44904ae5836a 0x17ec1c285629243)) (q (w 0x70432a4ae78a6e 0x112c22386a88cab 0x2c160fa853e95db 0x2ce2592c2e30c29) (w 0x32c1f64b398b6e 0x2d262e18848968b 0x132a5a5c23b1629 0x13fc2f54b4d82ee))))) (q (q (q (q (w 0x134458b4b4f89f2 0x20fa5a8c4fd09f2 0x10e43934b53889a 0x15602a833296ab) (w 0x4cc09b84a31025 0x13040ad83390322 0x13f427c84fb0986 0x2d5e20988068673)) (q (w 0x130a414c5b71051 0xf842d34b59899a 0x130c02f84c087c3 0xc825adc4fd09f6) (w 0x2c425aec6a90d3e 0x2d3c4154b118662 0x13f427c8b16969f 0x2d7e0b18194962f))) (q (q (w 0xec227ac30d09e9 0x1134229836b1482 0x267c4338567134e 0x1282520c7cd0a62) (w 0x13f427c849d09ea 0x214621f885089eb 0x23f2285c50b10f9 0x1e5a5b0c0d902c6)) (q (w 0x4cc09b8b6384c2 0x16cc3d781630322 0x58c0934b658b32 0x125e18c849696cf) (w 0x2da63d780eb0501 0xf225b5c5af0c19 0x11345ab4b6d8632 0x1e5a5b7c0d907fe)))) (q (q (q (w 0x18fc4e24b71946e 0x2406480828a938b 0x1eba5b9c5b70996 0x56c0bb8319123e) (w 0x29d43fc84c30982 0x17a25bac4fb09fa 0x12822f4c4f909fe 0x36c1fd4b77862e)) (q (w 0x16c02b88e096f3 0x137411a4b7b802a 0x2df60e581c709ae 0x13f427f83cb0b4d) (w 0x2e06160872696ff 0x16dc5c1c8b30f5d 0x20b410684fd0982 0x13e41e185790c42))) (q (q (w 0x71c119823509f6 0x1641524b858396 0x2dbc19942a580ba 0x16d43d787f9054a) (w 0x20b41ae81cb0b6e 0x104c19942a58632 0x1fa25b7c35d07de 0x2dbc3fc8b87864e)) (q (w 0x11ec23e82a516b6 0xf0c2bc8621170a 0x8cc11a84f909f6 0x25e2152c1cb038e) (w 0x22ec2c3884105a6 0x11ee18c87f9089a 0x23c252882d170e 0x8d415288070aba)))))) (q (q (q (q (q (w 0x25e60e581c70466 0x13fc19984010c6d 0x18da5b7c35d09f6 0x18de27d84ff088a) (w 0xce43cb824516fd 0x13f453a87f907f2 0x25e45b7863709f6 0x13ec2618b5b0302)) (q (w 0x72c3be820d09fa 0x11ec41643398632 0x129419c85af0b6a 0x8cc11a855d011e) (w 0xa9440381cb038e 0x6042358b7a8673 0x23742db85b505d2 0x73c27d84c10792))) (q (q (w 0xa9427e836106ba 0x36446242a58396 0xce415242e9889a 0xce61608b4e854b) (w 0xa9423dcb7d0fd1 0x25e615d8b4e854b 0x127253ac2c91231 0x73c0e5881310da)) (q (w 0x20a2436c4fd09f2 0x2e0c414c4fd09f6 0xa94106847b105a 0x11ec2d78b2a88f7) (w 0x11ee10684fb09fe 0x3644fcc9f90c65 0x2d3e15c87269657 0xb4441685af0c29)))) (q (q (q (w 0x2dbe27d84ff0592 0x25e25bdcb4f0f2d 0x1e5c2ff882d0c0a 0x2ce414082450592) (w 0x181623d8445054a 0x161c30280d90f5d 0xa940d683f907fe 0x11ec2028319088a)) (q (w 0x101619887f900be 0x16bc41682d1110d 0x20a426187af0c0b 0x17c19887f9080a) (w 0x111415284fd09f6 0x19b2202c31908f6 0x5b4353866303b6 0x14dc29c85850b92))) (q (q (w 0x2a2c300886f0096 0x1f34168893b118a 0x11ec2228187094a 0x136441384d31026) (w 0x231c41646a7854a 0x10142008332910f 0x2d32200c47b06ba 0x101627e84fb0b6e)) (q (w 0xf244b386a71059 0x73c3ad84fb038e 0xa9420287af09fa 0x68446e88868d4f) (w 0x10143d786a702b6 0x111415284fd09f6 0x12fc5ba41a188f6 0xa940d0840116fa))))) (q (q (q (q (w 0x12fc30284c2897f 0xc9c41487f90f5e 0x68418c840116fa 0x13ec152847b088a) (w 0xadc54641a189fa 0x100610688b2854b 0x161425583f71481 0x209c29888490c02)) (q (w 0x207410687050462 0x83452042318342 0xa0223dc1a1103a 0x1e5c14682631292) (w 0x1ebc48c82c9169e 0x99a25fc5990802 0x3c405d82630346 0x1fe42cc860581b2))) (q (q (w 0x20b42d987af0b62 0x20b225fcb7b097e 0x1852353c2d11522 0x524347488788ba) (w 0x231e1fb8274918b 0xf843ed4949934a 0xf8627e84ff048a 0x3c24bcc02f027d)) (q (w 0x9c41658925156a 0x29060c381db01b2 0x111422e8477100d 0xb24168882d0c2a) (w 0x2c52548c4fb09fe 0xf843d786050472 0x12fc5a787970ff2 0xc641e683f8956b)))) (q (q (q (w 0x18541a186a5088a 0x19d441683a5157a 0xb2416582d11522 0xc041b881e1156a) (w 0x13fc520848d0916 0x2ae424087cd09f6 0xf843d786050472 0x1e5c0d0881d10da)) (q (w 0x21b63fc84bf169e 0x6ac4c380730d1d 0x1ebc302824910da 0x1e5c25f87f907c2) (w 0x1a9a1f0c7e9169e 0x181627d84ff0592 0x1a9e0ed81e10915 0x834436c60505d9))) (q (q (w 0x192446281b2930f 0xa1c072828d048a 0x261c3d7828d048a 0xf845a78797097e) (w 0x231612286ae8c93 0x6ac462886d0f5d 0x2d3c3cb83e10c92 0x20b20d5c20d097e)) (q (w 0xf8630282d10b62 0x1fe225fc1fb10f9 0x297445a46058812 0x104c3f4464982c6) (w 0x273a462c80710db 0x1f3445d89a5079e 0x39c5a387ae930f 0x1c40438061019e)))))))) (q (q (q (q (q (q (q (w 0x25b429e89249483 0x1a3c05389cf121e 0x261c18c8a41063a 0x120424681350272) (w 0x1f3458b830f1026 0x2a2c0e581c70466 0x68440e877d089a 0x261e18088c50356)) (q (w 0x25841eb811511b1 0x26c04f80770d1e 0x8cc1e083431482 0x11ac0e581c7046a) (w 0x11b41b0835d0be6 0x1fe44c388c50356 0x27e16488e08137 0x22ec00a80871082))) (q (q (w 0x26c18c833700ba 0x73c3fc846b089a 0x71c119836106ba 0x6840d585f30396) (w 0xa6204dc8c508da 0x1a3e1408115848a 0xb443d780eb1662 0x83404d82ed0592)) (q (w 0x2dea04dc90b0356 0x26c3f448d9848a 0xf0c31085788137 0xbb2470c4f909f6) (w 0x25da4c3c20d07c2 0x24924bbc31d01ba 0xb3c4bb890f03b6 0x1fe447882ed0596)))) (q (q (q (w 0x207410687cd130e 0x1c9a4c3c0270342 0x18542228a4194ca 0x261c3d785b305ca) (w 0x83427f8191032a 0xf042bc86191056 0x1df43f484fb09f2 0x26c41688e1100e)) (q (w 0x71c0d58233046a 0x12044094a5d8396 0x10c45218b17157a 0x1f3423b84731406) (w 0x2a463f481a1103a 0x16cc1728615088a 0x20ac52e81630f5e 0x1fa41e085790c32))) (q (q (w 0x207427c84fb09fe 0x1574047877d0342 0x26c41688e1100e 0x71c0d58233046a) (w 0x261c0c8409b8396 0x6ae3d7816316be 0x68440e820d0b66 0x183417281aa91c3)) (q (w 0x83427d84ff11c2 0x2d8a0d5c1a1103a 0x29d43068599169e 0x6b40d284fb09fe) (w 0x6ae04d81ab0efa 0x98421785991285 0x18bc15c87970bde 0xb2439387e909de))))) (q (q (q (q (w 0x8d40d281ad1232 0x71c23681ab0aee 0x13e40e584fb09fe 0x2e0441541a58136) (w 0x694403861b0357 0x13ec1648b0091c3 0x13e442881aa9287 0x6960d2880711c2)) (q (w 0x71c11a855d09d1 0x1fa20d5c09b0396 0x6ae04d81ab09de 0x13a616482d116d1) (w 0x10060d284011059 0x13a407581150515 0x20b40d589190592 0x10043d785b9034a))) (q (q (w 0x6b446c86ae822b 0x1ebc2dc809b022a 0xce439341158802 0x2b220d5c09b0aee) (w 0x6b4118847b0592 0x209c11b8235011e 0x26c0e581c70356 0x4543fc81a5105a)) (q (w 0x45411887f88357 0x72c11b808f046a 0xb440d2882d038e 0x69441681ab0f5e) (w 0x8c627687e8835b 0x24ea04dc1ad0136 0x58c1688649118e 0x1ebc04d877d035b)))) (q (q (q (w 0x20b40d0881d0356 0x26e08a87f9034a 0x104c235809f05d9 0xd841ae81cf0be6) (w 0x15c02d8015041a 0x26c3f4840b030a 0x20aa02dc1a10396 0x183430c85771522)) (q (w 0x13ec27f863705ca 0x21b440385b30aba 0x60c11a805b105a 0x26c0e38233011e) (w 0x1ba202dc1cb0342 0x8e4422408f8cee 0x1e5c0dd82610f5e 0x56c20587f9169e))) (q (q (w 0x16c0cc819f0fd2 0x14d443e405b8136 0x27e0fb887c8137 0x4cc08ac2211551) (w 0x66631b84768307 0x17820cfc43112e9 0xb245a441a196aa 0x11cc21785ee834b)) (q (w 0x141c282887c8357 0x16602c8334846b 0x2d2a11bcb5508f1 0x2fc00143398592) (w 0xd8606880f086bb 0x1222200c0c50e89 0x17ea235c48d1586 0x31a23dc44f0a76)))))) (q (q (q (q (q (w 0x13a6532815b14c6 0x13be09a8219032d 0x15de1df8237100d 0x13ec276857d074a) (w 0x21163f4805b09f2 0x3d454788cf0e1d 0x18dc274800a8e1f 0x3643d785b3048a)) (q (w 0x2a43878797146e 0x3d407b80cf151e 0x2dc2274c8130f9a 0x10c423984470576) (w 0x29b4274806b1486 0x138440984810cf6 0x13ec11b83a50afa 0x209c02d87cd09f2))) (q (q (w 0xe940cc42378fd2 0x2d6c261857d0302 0x8dc40e85af09ae 0x72c27d846d0c52) (w 0x177402d84fd09f2 0x21143be87e91216 0x1b140ca4199904e 0x29c43e6863d139e)) (q (w 0x3dc2778a8f0152 0x26920e5c48101ea 0x2d5a0b2c165063a 0x1fa20ccc7e90332) (w 0x13ec2bf83a50aee 0x664413805b09f2 0x1ac51d87268333 0x258454584770396)))) (q (q (q (w 0x120453687cd089a 0x135c40e84e11026 0x13e427d805b0afa 0x1fe20e5c8270fd2) (w 0x1df40e582378816 0x201c3f48619105a 0x209c0cc882b0c4e 0xac1ba8a268397)) (q (w 0x25c0ca80f70092 0x113c10f806b012a 0x11e423b8705083e 0x1f340e583a50782) (w 0x201c30c882d0efa 0x209c0cc882b0c4e 0x4144ff40498fd2 0xa6c0ed82d304aa))) (q (q (w 0xbb407b8197012e 0x21444164095843e 0xf0c3828969012a 0x1df40cc882b077e) (w 0x13ec024857f074a 0x256413805b09f2 0x201c23c842f0bd1 0x1242bf83a5012a)) (q (w 0x209c02d84f909f6 0x1fa2024c1991056 0x113411b40958816 0x13b42be83a508ee) (w 0x16c27c84fb0fd2 0x189c4038619105a 0x15ea04bc8271056 0x66402480970462))))) (q (q (q (q (w 0x16c27c84fb104e 0x16e16680ae8093 0x25e1c1899907f1 0x140c4098b510fd1) (w 0x18f2082c81d0092 0x243a0ccc0f700d2 0x17a20e5c92502c2 0x1574239842f0c5a)) (q (w 0x242c23680490be6 0x2543fc42319056 0x8c411bc44d012b 0x25940824231918a) (w 0x68411b85c30092 0x41646282310b86 0x68641684f9166d 0x243a118c2e5110d))) (q (q (w 0x2aac27a4237879e 0x16cc2d787af103a 0x17821bac77d1216 0x6aa1e1c5c5083e) (w 0x6ae46284f909fe 0xdd414b8b651025 0x18345b585b3103a 0x157427d84ff0c5e)) (q (w 0x1df42368105105a 0xb24024890b118a 0x10c44ec43758356 0x18fa274c47308ee) (w 0xbb227ac0d301ae 0x77433a437586ea 0x2764256856903f6 0x18f431f858d047e)))) (q (q (q (w 0x1940c888f104e6 0x3645af816300d2 0x1fe43d7881d088e 0x18542d885b30b5e) (w 0x1f3427d84ff0592 0x23143be8105105a 0xbb41ba84450092 0xdd61648610820b)) (q (w 0x1243be82210209 0x207418c8404820b 0xf344b2840587f2 0x15de08280490b92) (w 0x1fa440e84dd1051 0x1c161b5899f0bd3 0x14142db8a7f1025 0x14c429b887d103a))) (q (q (w 0x13ec2b4856703c2 0x1c3e08280490f9a 0x21f23bec2bd0e4d 0x1c3c04b877d0e0a) (w 0x41402487cd0aee 0xb443d782cd05a6 0x1c1630d89428aef 0x15de4038577105a)) (q (w 0x21043d785310809 0x4140248b2d0c02 0x1c3c59b882c8e1f 0x20ac40384f90aee) (w 0x15de1b5851489f3 0x13e640384f90c09 0x161406b8a8d0959 0x1c3e298896510ce))))))) (q (q (q (q (q (q (w 0x61c02482cd0bd2 0x1ebc2f4c26b020a 0x1c16382882d05a2 0x2a2c420870f0809) (w 0x2cb43d781870092 0x85438281a1020a 0x68641580490436 0x21f2202c28d0511)) (q (w 0x684302470583ae 0x17a20d0c80709f2 0x28e416987af057e 0x13fc2d9888689f3) (w 0x13e441682c909f6 0x21f22f4c8070342 0x12a418d85650a12 0xf345b782bf103a))) (q (q (w 0xb3c1ff83fb08ba 0x1ebc06c82cb0cce 0x12440387cd0bd2 0x13e60d084f9105a) (w 0x13c1e78025121d 0xfec07a80f1124a 0x364165866707fe 0x86c10a85e90f5e)) (q (w 0x13e602487cd09f2 0x16cc27d84ff0461 0x20fc596882d0f5e 0x6860d0880709f2) (w 0x2dd2118c3e10ff1 0x102440343e189ba 0x1fa20d0c1a10ff2 0x7642b143e187c2)))) (q (q (q (w 0x6ac41544f98ace 0x6ac52081a08357 0x6ae10a86748343 0x113441685b30c6d) (w 0x11c02288fe8bd3 0x191c036460581b2 0x4140c387cd15da 0x1c9a31bc0250342)) (q (w 0x1c3e1d58479086e 0x3d444086050c6d 0x17a43d780d901e2 0x231438781a109fe) (w 0x25604a80491056 0x158a31bc66d0cc5 0xda628485e106d2 0x21f231bc63702d9))) (q (q (w 0x69440e470f86d2 0x16e40758b39080a 0x254082828d048a 0x113411847278092) (w 0x16d41f042318342 0x1ebc1188b49103a 0x41422687f90e4e 0x12404a88c50342)) (q (w 0xb243178610820b 0x1774222855d09f6 0x20b4024809508da 0x684462890b020a) (w 0x59c15f870e8463 0x56c4b3881d0952 0x9c413a8319047e 0x3641188b2b109a))))) (q (q (q (q (w 0x112c22385e90f5e 0x13f40e7875b038e 0x25446281a10f9a 0x71e082882d0092) (w 0x1fe42d8862f0c15 0x13fc082882d038e 0x684222855d09f6 0x254462846d0bba)) (q (w 0x19d2024c90b0092 0x2dea04ac2d3059a 0x172c42440498092 0x6860ad8274820b) (w 0x14c44b285850959 0x73e223887c838f 0x159a118c4351531 0x5a44bb43e183f6))) (q (q (w 0x7dc0fd84ac82d3 0x13f60f0856889f7 0x3ce03280d701e5 0xc84023804f0329) (w 0x115622a819089ff 0x17a61c783850acd 0xff222ec45d13dd 0x182e27a863f063a)) (q (w 0x1c3e38b800b0e5d 0x1502339c6730b21 0x1642393c9a50716 0xe2c4be475b8846) (w 0x1e5e5a183f88efb 0x5ba3d7c2e508b1 0x1f360c9819703e2 0x17ea3f4c04f0325)))) (q (q (q (w 0x2a3fcc5ef0b82 0x1ed441c8807848a 0x207625385909027 0x26ac413c4a904e9) (w 0x20ae25488d49053 0x90a416c8610f3d 0x11743f842438c7a 0x5040c848458f4a)) (q (w 0xc6c0af887c90a3 0x116e22d892490db 0x221e0e3899d113d 0x131a462c0491335) (w 0xd3c14248c782fe 0x295a1a7c5930b82 0xbc0cb48d5804a 0x135c50548d9804a))) (q (q (w 0x242e29284a091c3 0xa2a030c08700c1 0x138425140878b66 0xa8c2c849198a2e) (w 0x24ee2c485e08547 0x2022470c8e11045 0x26224a1c61b0c32 0x11c3f449698b9e)) (q (w 0x12c02181928fd3 0x12c2025c7e907fa 0x15145ac47e982be 0x126a4bac5af0906) (w 0x133424d49778b36 0x36e06d89e6930f 0x18fc01980290325 0x14940a9499991e2)))))) (q (q (q (q (q (w 0x26760b183209337 0x7424c3c483130d 0x12437e41d18092 0x2476024891c8dfb) (w 0xb8a468c04911a1 0x1244e042e38092 0x268e02489a29383 0x4a3e5c0490f95)) (q (w 0x12400c40138092 0x76024801c8033 0x291a360c0490d81 0x12456749cf8092) (w 0x1cd6024873493cf 0x24824f7c0491649 0x76c4f640498092 0x27b6009871a9243))) (q (q (w 0x19d2505c0e70501 0x743764a3b859e 0x7436b4a418026 0x7400c86ee948f) (w 0xdd44a44a578026 0xdd64ee81630a5e 0x27b24a4c31907f9 0x128a4f6c01d0032)) (q (w 0x297627181470a36 0x298e009801d0d91 0x2bc2538caaf1381 0xb9c0e84a9185ce) (w 0x91c43f86149533 0x299c525487f8b3e 0x299e2698afc9497 0x291e0098019148d)))) (q (q (q (w 0x2aa615782b70ce9 0x1b32555c2c10e25 0x18644b44aaf81c2 0x16bc173897a956b) (w 0x2b0e15b887c92f7 0x299a564c503091d 0x8bc0e84a678296 0x7ec16c422b8456)) (q (w 0x2bf60a581ba959f 0xb6e17082db03a1 0x4c00e8019003d 0x4b444e873a9603) (w 0x11a4563489d825e 0x8bc2bd4b1588c2 0x298a2bdc4d90a8a 0x645204a638032))) (q (q (w 0x2c5e29a85669483 0xbb2592c2451671 0x2d361678b37842a 0x137459c85a30f7d) (w 0x2d460fb816c969f 0x282a5aac4dd0f7d 0x8ac0da4a0b82ea 0x38407386f096af)) (q (w 0x1c745aa872496b3 0x6ec0a182da96ab 0x297c49a8a7e96b7 0x92c5ab4a5f8b6e) (w 0x5dc5a78b39067e 0x14e42b2433f89da 0x4bc59c875694ff 0x138c28b8976969f))))) (q (q (q (q (w 0x19943544b5795a6 0x39c07087d696c7 0x3600684c696cb 0x50c1714b6989b6) (w 0xcfc02a81b496d7 0x24d41ce81d1045e 0x136c42387bf040e 0xa1c12585a30502)) (q (w 0x51c49b40558b5a 0x8be2a484c2828f 0x1e8a19fc0d901e1 0x189c5694b6f88c2) (w 0x145c271849c96e3 0x264449b81d096eb 0x6cc0db81fd10d2 0x13142958a888367))) (q (q (w 0x52c44b81b290d3 0x24de5158a7e8367 0x22562d486171129 0x9a4123814303a1) (w 0xc6c1ff499184c6 0x12b25bec44b16f7 0x142a5bfc53502ce 0x12a44e245098a12)) (q (w 0x142e31985fd009e 0x2e0628c830b0945 0x8aa5b7c46916dd 0x85453f4b8385be) (w 0x2e1629783c894ff 0xd425bdc45316f5 0x5dc5b44b8789ea 0x2e262ca849e96d3)))) (q (q (q (w 0x2ce41408603108d 0x25c417d4b8b82ee 0x2e3626d8b8a92e3 0x1b5a5c7c045095d) (w 0xa2a5c8c0e101ce 0x5dc52f8b9385c2 0x2da62d68b6894bf 0x2e5603183190685)) (q (w 0x2e5e525866515d9 0x2b8e18e831b15c5 0x5e25c2c3191709 0x16dc52f417989ce) (w 0x8961128ad694bf 0x252a51dc2cb1475 0x2b5e2d7855305ce 0x25525ccc52510d5))) (q (q (w 0x8bc0e84b9b80ce 0xb6c14585a30496 0x1d7441b4b9d8b6e 0x25425cfc445089a) (w 0x2a325d0c0d7063a 0x11a45204ba38436 0x2dd43af4ba588c2 0x14043b84b758256)) (q (w 0x33c4434ba78be2 0xe844e8488787f6 0xcea306c5cf0c1a 0xedc1a148999132) (w 0xb9c5cc89c09753 0x151c1e449c193a2 0x2e662a3858093a3 0x266e24d899b093d)))))))))) (q (q (w 0xc461888151093d 0x214a5d5c5530985 0x44e08c811308ae 0x259222bc52b0bdd) (w 0x643684bad8b0a 0x27425d7c01d0026 0x147c2bd49d18646 0x7440248baa8af7)) (w 0xbab8b5e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2089251614792761475328357739675652),(3,2751627281),(4,991299),(5,1148518522240155798),(6,609136625549358436973267959942),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(27,1031445275041407124),(32,1049447026616762533),(36,1040433780048076967),(37,391858250309730311),(42,42208039758155370701052577470511071382),(44,1035941177416278159),(45,8523726907),(48,7305658333200229924999),(55,1153061705090981983),(63,981902380337037398),(65,108313439215748),(67,9408695262138332397718),(71,201764276387884),(72,668511197038682439720064057350),(74,222109872152620),(75,4685981953163004616783),(77,2292187139034520732659592775286828),(79,222852783929053306168516378663),(87,69826370846779),(89,9408961009155191931064),(92,968371786755506323),(99,19949194611137382822494212),(109,47832917008403),(111,77380661434359820882550991),(121,47831507435527),(129,8117513229724589768740),(130,572019281995743291),(132,9297974246605583335548),(137,68009087940328049544970382),(138,508963386433019940),(144,572025879535558743),(145,40878466961410820634091620507504132230),(146,77380661380308926490812592),(147,51682885427238),(148,131957302001805),(159,10773132750418941878276),(160,10773348927599370608644),(162,8560068465856640852101),(163,9335097462319832473769),(169,810742502202318980),(170,1026915284316102788),(171,1026919682362613892),(172,1026919682631049348),(178,463926292795170823),(180,56630687752199),(181,10846928735012546469894),(182,10847144907794660253702),(183,10847144912193109417990),(188,9408879935013365555335),(192,819750800968704134),(193,743156067835764777),(194,1035923583082487942),(196,4685981960860659916841),(198,69827176439887),(204,14942159959821473955846),(207,21104030009139818081447655068085469228),(208,91813382119446),(210,860257356205662311),(213,1819516375757365292),(214,572013783363805225),(217,76473118411300978417803400),(221,100617462030500),(222,1031424932129874068),(223,100617462030469),(224,220455974060076),(227,572019281996005414),(229,1338782651509994670429265524310020),(231,1967628966458690864378656904822828),(232,102266259734690),(245,18777313057047181171163413843917455364),(249,463901001477644326),(256,9076626847213997645974),(258,131404995559591),(273,62125158727697),(274,62129655521297),(277,1085469776657326242),(279,74357830281905344559308966),(280,68725986926609),(282,279807395833728110513388732462),(283,14647106653327127003140),(289,163425616602537183589726994436),(301,12839492372788973019164),(310,90712930852872),(315,9187550532977523703905),(316,9408961004756541432034),(318,8781695141208258961583),(319,572010484829134927),(320,855785096552431766),(324,9076653869361651949718),(336,19042574141505591390339090),(337,441397847687389234),(338,17531416871488155367563270),(340,1108009767241474203),(341,83018967040070),(365,105015642783906),(369,1148522920622260386),(372,69825498636343),(375,80273342496835),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(386,178127595208773),(387,178125984538628),(392,8560320698774204096645),(399,1468220762757849094),(400,1468229558850871302),(406,74357129229057803783684231),(409,963883583378350214),(410,1035941177416278150),(411,1035945575865442438),(412,105009199374389),(413,486444288650321940),(415,5838921748),(418,74357461126318346468384831),(420,1513271053555212304),(421,140204713058524),(423,75866884406893704238850142),(424,1837518131225526338),(426,923326993851793540),(428,932334193106534532),(430,17115149228382302116588386545446330372),(431,986377388634980484),(432,3691151379),(433,119860593524899),(436,563017031214809165),(442,5192928275054046645277593252061225),(444,1080994217999245484),(445,9408843900169905340502),(447,1148554810352263352),(454,38387453479846891496267846),(456,77380587633753415720534028),(457,1148557009912316094),(460,1144046262788169902),(481,68726725271643),(483,1080987069898621072),(484,1071984270166769830),(488,1751949738842415122),(492,9076816018191838306482),(493,1121500773102297223),(496,508950742586228783),(501,995403831692378276),(512,55528894382085),(514,9076653868811761819798),(524,1153058409375260853),(530,1801492083522560018),(554,609123930057148844314129145892),(555,76473782543651419736080556),(556,1148557009375518910),(557,30829748465705265861550086),(558,140204712927415),(565,88255311515560969450618884),(570,122602056810576),(573,572024229798355023),(578,15436906723),(587,8560194581487600410695),(588,9445872502353861976212),(601,9408961006405741690977),(604,9408924972110828724393),(605,1044961022799618212),(607,274849892430330135542518726700),(610,140204713124045),(612,69823878703367138647023751),(628,15053106176229332729922),(631,55528357437448),(634,1842020080779714564),(636,62129789599789),(637,56631426015279),(638,62127776071725),(639,12027736546106338050089),(644,309519165997544756919495245870),(645,172883714887545140667082944837916496642052),(648,277331515718263861816842534956),(649,110016824881920225047052356),(656,633898146676441616215547707565),(661,1080994217999302828),(662,1135039063399170220),(683,633902378470248625024578281678),(684,1144046262788145326),(685,1144045712428351662),(699,13429788191944442781740),(701,77380661434357071431966889),(734,563017031214735452),(735,1153058409375260841),(742,14905536733288342437946),(749,1144052860663316666),(751,108312969494662),(756,62128782958640),(762,9335137996366082253001),(763,5172623582532897940802930366758982),(770,47832446869511),(773,123616465476733269268643844),(774,9445881522749001294014),(776,1153061708313116862),(777,1121500773102297238),(783,9445818464106941358256),(792,1751936540138848260),(793,47834259308599),(794,1769950938648330244),(795,30829748429675369062522886),(796,16711745622),(797,213858904293420),(798,1823994134176776196),(799,1842008532686258180),(800,7748447747163028619411),(801,19948751844240868136501252),(803,3252489),(804,572013782222954537),(805,15053047628335000698926),(806,3318031),(807,3350799),(808,8412530531066719535204),(809,8523218991),(810,4648863265240792809516),(811,3318043),(813,3252517),(815,3350821),(816,3186983),(818,3252519),(819,423386197419933718),(821,3350823),(822,216057927548972),(823,14646976032994075500562),(824,2039894),(825,990388907281733631615105925138),(826,222105241501740),(827,224854020571180),(829,68726255394893),(830,1751949738305486914),(831,1769964136814968898),(832,1805992933833932866),(835,572024229395554366),(837,74960817064825511073480744),(838,3350847),(839,74960411403112167836532886),(841,3219781),(842,3252549),(843,3318085),(845,3006791),(847,3252551),(848,3318087),(850,1824007332343414850),(851,6778798125),(852,1783474935697080386),(853,1837518131762454546),(854,14362320982),(855,9076766459352336187558),(859,140204713058477),(860,3318097),(862,19949194611138482535448580),(863,1761405),(864,9408979020803646873762),(866,222105241526313),(867,1571805753210667074),(868,756685010740740136),(870,1026900988382969956),(871,38084668604606074516504642),(872,109960961769604),(873,3691372585),(875,1134987379439861884),(876,3285357),(877,9261305965378909757502),(879,1143994578694602878),(882,1080944183911415920),(885,963850593599782998),(886,819735405523927094),(887,1035908187637710950),(888,1008886589873487968),(890,138553499295951),(891,657604719426961424),(894,8523251547150365327510),(898,27203708975714514577530926),(903,6567788570250572120092),(909,810728206269186100),(915,906210194052786850746367066150),(920,1823994134915096582),(922,981897982156251301),(924,463926290647785513),(926,3320765255824727097348),(927,54429382639636),(929,1031448572636463213),(930,454892702778163205),(932,56627600588807),(934,463901001544704022),(936,77380587534759446472704168),(938,5839044627),(940,1139547611097129129),(941,441403896880578610),(942,1153061709319749815),(945,3959873574),(947,47832446959624),(952,486444289657053225),(958,572025878461669447),(965,2064437),(971,98531217857769513719308294),(976,1491011),(977,1117012568181407864),(983,1148557009375518903),(989,8560329705973257527462),(991,8560329705973257527465),(993,1026940575633997924),(995,138001058799764),(997,77075810226508334890238102),(998,88859811120683203371794438),(999,2048766033420227578026672261546020),(1001,7583809553),(1003,1116972980930379896),(1005,100617462030484),(1007,1474685),(1012,495452588557590569),(1020,9335115471763895337054),(1027,1148518522441482390),(1033,76169005104756330836492342),(1038,4501469469831491633191),(1043,4095641094161963606038),(1044,4685936904520669257750),(1045,33551491978487742350098473),(1046,55617340021349719261298740),(1053,463924093772251215),(1054,16643981365),(1055,69827377741886),(1056,69825297276990),(1057,69823140833611887920095368),(1058,1139534414205665334),(1059,1071984270166614182),(1060,572024230469492798),(1061,8855504624503970242729),(1062,67624126308374),(1063,51682885394454),(1064,722987208006830026910370938884),(1065,119859049816219),(1066,1148557009912430812),(1067,60480052568134),(1068,16711581748),(1069,12080578612),(1070,9408965501757622247602),(1071,140754603188444),(1072,1148519072331612310),(1073,9335137996365948010692),(1074,1144046262788145329),(1075,572017632124526614),(1076,9408979025202901713068),(1077,140754603188460),(1078,17115636078019659559938444871445323815),(1079,69827176415287),(1080,8523251547150365376678),(1081,140204712927452),(1082,135802035544212),(1083,30240126828564),(1084,9335178463332792926256),(1085,1153060609002873052),(1086,27203708975714514577506348),(1087,5172623588276476207135381280620706),(1088,1139548152262303761),(1089,12349513875),(1090,896315842521899142),(1091,455617247499249268558897274962),(1092,1564720),(1093,8781695141206178586793),(1094,7010591510958125162646),(1095,8449437547608159715461),(1096,990899682309079188),(1097,1148557009912398008),(1098,9408979025202364457129),(1099,1044936279962443912),(1100,77380587498685011130130452),(1101,69825498669118),(1102,1148519070989205558),(1103,572019281996005438),(1104,9408979012556504359090),(1105,77380587593332631719485609),(1106,572008835561537558),(1107,7932928714643804045462),(1108,127007486173270),(1109,122609976541310),(1110,7583809577),(1111,69826572116009),(1112,1135045109840847052),(1113,8523276336),(1114,69822679760934),(1115,1044961022799585444),(1116,38387896282777701094899756),(1117,572010484829143110),(1118,1652870546503336002),(1119,277332120254960645426268094510),(1120,2576143351784017104486727181418559),(1121,90712930852902),(1122,626473526762809314453939830934),(1123,74357498236005667501957255),(1124,4685936918815998140457),(1125,1153060609002799277),(1126,9445881522749001547998),(1127,41786072432646),(1128,76171182117838041390874820),(1129,623994324093810174514053849224),(1130,22542538678277),(1131,130299711848496),(1132,26391030702085),(1133,609133602755031908403482116238),(1134,9408911461862038323398),(1135,68725986951197),(1136,631425591254415637752457429094),(1137,828762948898160788),(1138,62129655382057),(1139,51682885648403),(1140,9335097462319832735940),(1141,990907380232937620),(1142,101167352160404),(1143,66498668616648501276983430),(1144,47832447107091),(1145,9445818464106941382829),(1146,130299712094256),(1147,1148555905367113890),(1148,572010484829044791),(1149,16711598134),(1150,30240126844950),(1151,391851654179504150),(1152,609126650398519927660924878935),(1153,16711483432),(1154,60480052420678),(1155,3557007368),(1156,17047691390),(1157,9335083949869669654692),(1158,14026547292),(1159,1787965337157812228),(1160,1080989268317282413),(1161,2751643665),(1162,1237012),(1163,563017029805252677),(1164,9335137994714801275044),(1165,101167352160420),(1166,571996610207115187458072174742),(1167,47833453879334),(1168,727939572700668332719173083142),(1169,130300517498972),(1170,217707194990636),(1171,13503584176538181550119),(1172,1134986277444886544),(1173,1122324),(1174,508962286787174438),(1175,136901480063109),(1176,136901480063140),(1177,74357830281905344559374511),(1178,1144046262788087982),(1179,572024230469533743),(1180,69825297104947),(1181,68726725247027),(1182,14831853648),(1183,9408965512754617868478),(1184,1148553160883396798),(1185,1157565308946219104),(1186,3691323399),(1187,1220630),(1188,109407246106646),(1189,9445881522749001547966),(1190,105007051751446),(1191,9371909852130196578344),(1192,495452589698629654),(1193,1044961022799282309),(1194,3556835333),(1195,3557007382),(1196,14831853662),(1197,121504558489687),(1198,55617266207346330241761414),(1199,572010484829044787),(1200,69825498677335),(1201,1126035161940942995),(1202,572024230469492830),(1203,631419243840446821342454792354),(1204,1153061709319905509),(1205,9408979025753060155582),(1206,60480052568102),(1207,9408947493957323702462),(1208,609126650177158998776142250116),(1209,6493974569610130817105),(1210,1148550411634647206),(1211,1130533264413204676),(1212,10773132750418941878293),(1213,1148555359436914863),(1214,69827377872990),(1215,9076870067985174544455),(1216,110016824881920224040419396),(1217,140754468831457),(1218,1148557009912447198),(1219,1085497268072390852),(1220,1153060609606951141),(1221,9076843046387410083975),(1222,572025879736934494),(1223,9445881518900173889726),(1224,6789217066326523396244),(1225,119860593524803),(1226,9408911461862038323366),(1227,69827377856604),(1228,1012661248817965633038679588870),(1229,626467786025566774630070681732),(1230,98530332310453589293457414),(1231,572019282331623472),(1232,9408965512753543889007),(1233,77075810226509984157679766),(1234,56631627399206),(1235,69826371084375),(1236,8781650092015966797969),(1237,572017629976780822),(1238,8892375604550803497161),(1239,9076870068535266418886),(1240,69827377872958),(1241,12214837302),(1242,16912924726),(1243,16913317990),(1244,1638525),(1245,2064584),(1246,77380661402821421431185430),(1247,1130533264211607716),(1248,77380661434359820077220002),(1249,101167217918085),(1250,30830486412040401280090116),(1251,563009333827960868),(1252,62128917282893),(1253,1080994217999302821),(1254,77380587620358628872487093),(1255,77380587633869974691758242),(1256,8892375605649040023718),(1257,131407545245744),(1258,77380587534779237883355304),(1259,1787965339640979460),(1260,15053052124237241393218),(1261,1946222597),(1262,495452590638030889),(1263,508963389318750249),(1264,1108007568553853078),(1265,314465485176778215952195371052),(1266,307042076661112988414421516332),(1267,77380661434355418943291554),(1268,4161200147),(1269,69825498669085),(1270,981897982156111924),(1271,631424986976139917556459077794),(1272,124809335308436),(1273,1144052860663341242),(1274,140754603188333),(1275,1153060608129613891),(1276,391851654649405462),(1277,75319768064036),(1278,140754468700347),(1279,4575053767648745979932),(1280,56631627382820),(1281,6510329933),(1282,1761308),(1283,572019281996062790),(1284,17047412862),(1285,855785096552456327),(1286,9335169515515287289976),(1287,1139547611097506012),(1288,7895593809403217051689),(1289,69822679752751),(1290,1144034165945630846),(1291,342311506240749574),(1292,508966137896763471),(1293,563012082607079492),(1294,138553766846531),(1295,53881573171255),(1296,14905473675745324285998),(1297,563017029805285453),(1298,9408965508355497582782),(1299,2515249074903823189015102490722308),(1300,1153060609002873019),(1301,69827176046639),(1302,963839046244343894),(1303,69825296998447),(1304,1220616),(1305,1116992224665829524),(1306,55528558764037),(1307,1026920227353051177),(1308,69827377741879),(1309,222105577119788),(1310,307042983687519092713074475057),(1311,486444287844851717),(1312,981897982156128310),(1313,33853243727977340482371600),(1314,72539681652918763341316112),(1315,1135026966690889852),(1316,486444289656987689),(1317,88859848212345678522023959),(1318,14429896758),(1319,252559716987521837668862312452),(1320,9408979023553701462238),(1321,77380587620352028849905832),(1322,307037240588859116026885324828),(1323,1035947774888738918),(1324,8560253110688288637014),(1325,19949416053143705013501956),(1326,1085493417432424617),(1327,628946084029577244384978870422),(1328,30239858483222),(1329,981897982156013608),(1330,68725987065885),(1331,1040457421158785193),(1332,56631627227183),(1333,59380540940324),(1334,56631426293839),(1335,55531578957860),(1336,633902378359595188227398795426),(1337,178126320082948),(1338,1564849),(1339,59380540940356),(1340,819723858168496182),(1341,609138438975003848568770707606),(1342,968378385771675814),(1343,69826572550191),(1344,1116992224665829397),(1345,8892402627796626940069),(1346,14942434710190102773826),(1347,14610393316863330844738),(1348,140204713124076),(1349,8523595835),(1350,17531416839961858464342022),(1351,56631627014151),(1352,1153061708514443439),(1353,120960709066900),(1354,77078245480477032680317118),(1355,72846340826363998915141768),(1356,1148522920823586978),(1357,16107888752),(1358,12349513891),(1359,99515802632220),(1360,1080983771162443888),(1361,68726725247067),(1362,5132058759699407531524040141357188),(1363,609136625549358428175966994566),(1364,27112415278),(1365,11275313192),(1366,1153061709319905485),(1367,8412539539365485903972),(1368,8412548563055132721192),(1369,56631627333679),(1370,140204713058533),(1371,1468220762757849127),(1372,56628540227631),(1373,572017631654699070),(1374,56631426162767),(1375,7248584771),(1376,98414478770258),(1377,27203708975714514577563694),(1378,77078097884011393944461510),(1379,1008926177124515936),(1380,563012082606833700),(1381,1035950524204638342),(1382,563012083211083824),(1383,11732696745459447185462),(1384,122601385640006),(1385,9445872513900143747292),(1386,7342659926432953843847),(1387,1153061709319823535),(1388,62128917282833),(1389,1139548160047939757),(1390,120960977502356),(1391,9445881521099733712991),(1392,8892375604550803300525),(1393,255042852133805447219884736516),(1394,8560118009301034123397),(1395,572024230469533775),(1396,53332488708183),(1397,68725987041367),(1398,14610258207774461231170),(1399,5839020087),(1400,9445881516150320775343),(1401,99516138307731),(1402,74357719601440902302261449),(1403,9408884439714182586569),(1404,9445881521099398504670),(1405,69825498636355),(1406,125906363785385),(1407,70126147164355531113824388),(1408,119860593524764),(1409,1153061708514320574),(1410,13503521126143398363185),(1411,1062977070777835684),(1412,123153825849411),(1413,4161085457),(1414,131398552535110),(1415,572025879736934455),(1416,9076838537839242788999),(1417,6308945987),(1418,1148541065248735328),(1419,508963388110798895),(1420,572025878663061559),(1421,1049438230926401684),(1422,69822679760918),(1423,69824827285557),(1424,69826572509251),(1425,62129789599785),(1426,8523224525002711048342),(1427,77380144848956864486310063),(1428,70126147096801536703266948),(1429,47833453936695),(1430,51682885484599),(1431,1139543212245655772),(1432,7932955736241568268438),(1433,13503584177088541343783),(1434,9335174032860353724600),(1435,7583809583),(1436,8523224525002509721750),(1437,9076820502547864535190),(1438,8449626711987856973988),(1439,1148555359906676919),(1440,391858251249369095),(1441,1468229559052197894),(1442,990907379897245829),(1443,572010484828921878),(1444,572025879736934462),(1445,47832917008437),(1446,7583752239),(1447,6789226070776596316262),(1448,10847144917140509089798),(1449,572025878663061566),(1450,8338820134659592863772),(1451,77380587593330983257538729),(1452,1008906931979452512),(1453,860288146289795234),(1454,30830929165428868816322566),(1455,463901001410486280),(1456,463918594066391081),(1457,1328611373332660290),(1458,1116993323036344440),(1459,463922444504588329),(1460,616563963369094323335022846086),(1461,77076068480927015890100386),(1462,1071984270166507591),(1463,1148554259388268664),(1464,9335178533710396661980),(1465,4827785482278566801817606686490711),(1466,9335083949867857633392),(1467,1062975421308764293),(1468,423386199232012307),(1469,572013783364001814),(1470,463924093772226582),(1471,508963389318815791),(1472,8892375604549394178212),(1473,9408924950117307719842),(1474,1044962118283944007),(1475,27204041026120538698997764),(1476,1112516666678870180),(1477,636378257774015576790543966358),(1478,636378258401204875296668721302),(1479,463924642386616327),(1480,1135007721545826428),(1481,9076622340865188479126),(1482,8560226109437797523465),(1483,140212620182003978624970460279140971249687),(1484,77380144830941916288377008),(1485,3556909061),(1486,596757225156310956348273868950),(1487,633901773822614611312606175319),(1488,60480052453383),(1489,279791980295349415884060155910),(1490,1148540514217672758),(1491,77380587498685012136861737),(1492,70125335395027397794472072),(1493,631419546256495266526410383522),(1494,572019281996046430),(1495,119860593524936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737702,get4 s2737702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e62474c30b11d1 0x151c50a4b99876a 0x147c0e84bb18a8a 0x166c2e989330be2) (w 0xb7c0e84bb38bda 0x29ee2db8a7a976b 0x279a57ac54715e9 0x2dbc3ae4bb78a9a)) (q (w 0x15ae2b589e696df 0x15aa5c2c15b1709 0xb7c54c456b8a3e 0x2ee6222875c9533) (w 0x2aa25ddc2db0df9 0x2c543ae4bbd8c7a 0x11842348bae962b 0x2f062308a62977f))) (q (q (w 0x3d25e1c36b13c9 0x34c31e4bc580ca 0x2f262308a56978f 0x2aa25c9c17b1725) (w 0x154c13e4bcb842a 0x26e299809a979b 0x20a5c9c5b71725 0xa345924083807a)) (q (w 0x2e062708b80964b 0x37a4e8c4d713a1 0x4c45ba40df8c36 0x24ce2db893296eb) (w 0x27ba57ac4d715e9 0xbcc4e249ef8b66 0x2e361488b8c938b 0x15aa4c8ca9d1321)))) (q (q (q (w 0x117458a456b8ade 0x2d761798b5c962b 0x2b8a2ccc59910fd 0x59c0f9487f85e6) (w 0xd3e2cf834e83e7 0x25a436c2f310d9 0x4bc2cc4097870a 0xb242228b2c8b33)) (q (w 0x2f3e16f89ce95c7 0x2f462e7875305ce 0x1c4a5e1cbc30acd 0x167c1454bd38572) (w 0x2e0c3084bd58b26 0x17ba092c54b024a 0x25dc2f74b838b36 0x218e270886292ef))) (q (q (w 0x23cc119c9a90465 0x27125ebc3231732 0x15925ecc5370a62 0x1a6c29f4bdb83c2) (w 0x2b5c5e784588d37 0x26a256bc6190b9e 0xab25eec4690aa2 0x50c48d4bdf81fe)) (q (w 0x150e047854297c3 0x27445cc81fd0301 0x18c1a1418189ae 0x13145df4be381ea) (w 0x185c2d485cf14e2 0x154413c4be58d6e 0x3d213cc483099e 0x224c3f84be78c0a))))) (q (q (q (q (w 0x16542d182849127 0x11642bd82e297d3 0x14845d5457b8c32 0xb7c46e84610456) (w 0x186422c854515f2 0x3fc21645218b9e 0x15ec09884b891bb 0xa2c16486008973)) (q (w 0x131c1e485a30a5e 0x22ec1fd8319019e 0x1b7a2bdc44d0b6e 0x1cec56b4beb81ce) (w 0x27f64fe81d095af 0x4c43b485451329 0x4c17f4995825a 0x17b25f6c019003a))) (q (q (w 0x105c3954bef8b36 0x105c15c879a97e3 0xae438e4bf197e2 0x23025fac78d17e7) (w 0x230642085fb031a 0x2fde3f684150fc5 0x1cba5f8cbf117e9 0x63445c4bf98572)) (q (w 0x25417648b98b12 0x2525fec6c517f7 0x3c25ffc63d056e 0xadc5fd4c0181a6) (w 0x301606b80f09807 0x1a945a1842107f1 0x2f2c6014b438d42 0x108406b83fa9807)))) (q (q (q (w 0xe9c603c6a51686 0x302e209880a9813 0x198c0b7c04502dd 0x2fda606c1970cda) (w 0x11045314bf7882e 0x240c3c04a63887a 0x1860388060981f 0x135c47989951775)) (q (w 0x2ee44194c119762 0x304446687f09827 0x10f42208c131762 0x11cc23c8445074a) (w 0x30462db842f12c2 0x2ecc57a851d06c5 0x17c45f785b709ae 0xd3a60ac5ed0ba2))) (q (q (w 0x30544194c17889a 0x17b42e78c170fe2 0x304607880cf1822 0x11cc0fd89f7039d) (w 0x1494217856512c2 0x17b41d583a70a02 0x74c2cf88790bd6 0xa6c06786fd050a)) (q (w 0x88417680f10592 0x1c5a608c5b71822 0x306e3c38c198572 0x2ee43c24c119822) (w 0x17b25dcc96108e6 0x217c3c28c1d982e 0x3c40678bb9085e 0x16ec14c8c110eda)))))) (q (q (q (q (q (w 0x18fc4ec4bb997e2 0xb942a886149823 0x2584239872f088a 0x45a60fc5b71602) (w 0x33c222828510a6 0x266a08bc0f108e6 0x1cd430a8157096a 0x22c0f68a150026)) (q (w 0x47c46d8099013a 0x11b408b8be90502 0x111407880cf0b6e 0xae43cf409988e6) (w 0x26437e409d85ca 0x10f42268c1f013a 0x17942f384730882 0x3c40678299085e))) (q (q (w 0xabc36240998b76 0x20b43ee82ed0c7a 0xb94164859f182e 0x4bc0968286813b) (w 0x1c5419d8722822f 0x1e6419d881482af 0x15941588ace83db 0x55c0f6822105da)) (q (w 0x17cc00486350d12 0x140428f85250c5a 0x167c2f7846d0b76 0x17ba0abc5b7050a) (w 0xb9404e862d0a3e 0x11b404c8bbb02ae 0x3dc03480f31772 0x3c4067811701a6)))) (q (q (q (w 0x16dc5f885bb0532 0x2645e9876a8133 0x27613f84768133 0x18204cc0991835) (w 0x2712030c17f0652 0xe2c25f41578716 0xffc43383cd1082 0x11345458a0307f6)) (q (w 0x12fe0bd81d0896b 0x1bf6280855f0ff1 0x1fc239ac1fb0c75 0xae439047f98826) (w 0x7b246dc43f105b 0xbb428f85250442 0xa1414382c9123a 0x17c42ce859f0a02))) (q (q (w 0x236c2db8bef0bda 0x2f4c2dd80cf0532 0x189c30c880e83db 0x1cbc4398720850b) (w 0x2ff228fc8db0572 0x1f0415b863d055e 0xd1c1d8491d8c4e 0x1ae431e80971337)) (q (w 0x14043948c0311ca 0xd3e15c834f0bde 0x1ae431e899b1645 0x88417680950bf2) (w 0xae41a784530e52 0xa6428f891d056e 0x1ac03485bb11b6 0x3dc06b80d3019e))))) (q (q (q (q (w 0x2f2c17641ed83da 0x104c3b9434f812a 0x2fc404c81ed0eee 0x147e209878c83db) (w 0x306c04c81ed0f22 0x45c5dd409981e2 0xe244e241178b6e 0x236e209871c83db)) (q (w 0x134445b491d8e42 0xc4c250499b8906 0x2e7c2394acf8a46 0x2eee26d85be9773) (w 0x225c02a4bb99772 0x5dc26d8291171a 0x225e07b8063107a 0xa445c68b4f00a9))) (q (q (w 0x2ee202ac177094a 0x10bc1f780cf112e 0x2d3e5dd8b9e912f 0x20da44bc89701e1) (w 0x2ce416482910bfe 0x167c0bb80cf17aa 0x2d3c07885cf0b82 0x1743df4b4f8bda)) (q (w 0x5625b4c4db16d2 0x5660d78ae503d2 0xa0c0ac81e505b5 0x168c09884830bde) (w 0x15420b8b690b36 0x16dc1f784db0522 0x225c5a7883d02ee 0x10f450641598132)))) (q (q (q (w 0x219643281b0835f 0x56444bcbf71015 0x1544520415990b6 0x56447d87b290b7) (w 0x18963128bba82b3 0x5dc5ce83bf1145 0x1efc5c98934877f 0x17b45f7859f0986)) (q (w 0x48a451c1770b6e 0x1e6a091c1770b6e 0x130a312c625107a 0x10543d943998732) (w 0x56604c81590c4a 0x21040c682d31585 0x2a2c5018587079a 0x2c02312c44d0af6))) (q (q (w 0x2744506c43d0882 0x25843974ac3982a 0x48a5a7c42f0e42 0x2e365d98bef002e) (w 0xfbc15c8ac3169e 0x2e7625c81770b6e 0x1e443cf895b1765 0x12e45ce85b70e6e)) (q (w 0x81c48a8bd48973 0x2fbc26187bf126a 0x5dc2db8b4f0bda 0x10f460f872092b7) (w 0x21ac2f6837d085e 0x256e15c895b0b9e 0x258421789151145 0x11844f64b9d8f3e))))))) (q (q (q (q (q (q (w 0x17b41be8b9f88d2 0x2e742e7886b0eba 0x12e625c895b0f22 0x2fe42bd82f50c49) (w 0xae430c872102ee 0x161c1e688c08c4b 0x1e7c2268a030af6 0x186431287890f22)) (q (w 0x18960bb84a50aba 0x6c40f28a0d0bdd 0x95c5d585510266 0x4bc2d1824b108e) (w 0x2c2e781770472 0x3dc067806302ee 0x106a460c2b901e2 0x1be40a2871b0652))) (q (q (w 0x9343df8bab1102 0x16ec1f785a30496 0x1e6439b85cf02ee 0x5344a941458f22) (w 0x514005424d8906 0x189431688c1122a 0x56425c81770b76 0x211c48041458132)) (q (w 0x17ec164852f0792 0x11342bd85871082 0x2b0c5c641598b6e 0x24d40bb85b7087e) (w 0x2f5426187bf040e 0x5dc2db85ed17de 0xe7443243c9887e 0x211c12b87bf0266)))) (q (q (q (w 0x12e60bb82390b46 0x9c014873f0919 0x1ca41a7863d0af7 0x297c39187190e5e) (w 0xf2431380630972 0x33c06980d7056e 0xae41f780f101ee 0xf261b889e2869f)) (q (w 0x17bc052859b0731 0x16dc0d881e903ce 0x1efa0d8c22d02ee 0xd3a0f3c2ff05f6) (w 0xefc3c6434f88ba 0xe6648a86270e6e 0xefe22e843f1145 0x1f4c37c811d0361))) (q (q (w 0xa2c5c982c905b6 0x117439b81770b6e 0x11f4089411d8f32 0x1efc49a82e10412) (w 0x11740bb85a3108e 0xefc07b8063023a 0xd3c21f8399122a 0x106a089c1450132)) (q (w 0x6208ec5bb07de 0x137438e4145865e 0xbb20d8c0990572 0x6ae15882bd0356) (w 0x3c4067828b0592 0xac415e86748413 0x13740d8878c85c3 0x1e92089c1130132))))) (q (q (q (q (w 0x11045d241b189ba 0xe66014848c869f 0x2d0a1dfc4130f49 0x11762268c03074e) (w 0x254036821305d9 0x18d431e86451552 0x22e43a24213856e 0x1eaa109c2b70426)) (q (w 0x11743d882130bea 0x113423b8a030f4a 0x3dc3d084a512c2 0x84e07880d701a6) (w 0x1eac440857b0c85 0x10b223ec7b10f42 0x29041eb80fb087a 0x23a457b86ed174a))) (q (q (w 0x9345d587a502f2 0x61c23e8483028e 0x173c06b80d30e76 0x2be41a78bee82f3) (w 0x173c0bc86190a42 0x3c407b82130f6e 0x1cec0c383bf0f52 0x26408987870362)) (q (w 0x132c2d188708133 0x210418c852f0592 0x16dc1fd83ff10ce 0x14bc4bf83f88227) (w 0x2caa0bcc6011082 0x3644d5852f16da 0x21ca0d0c0d90342 0x13740d041b1887e)))) (q (q (q (w 0x262109c78d05a2 0xf3c5274099867e 0x199c5c28866849b 0xb5c126434f91f2) (w 0x1e84596866707f6 0xd3a126c0d904d6 0x1f8a1a7c44d01b2 0x13c1ff43bf882e)) (q (w 0x12e606188da88fb 0x23ac3df45218132 0xf2c4a487be8af7 0x30c29087208beb) (w 0x7417c45218132 0xc5c18983630032 0x280c6048c028c4b 0x1ca438c896108ee))) (q (q (w 0x5623a2c4a5089a 0x56626c871702ee 0x106a3a2c0c30e89 0xfbc38b8b4f182a) (w 0x30c3a2846d0be6 0x79a290c5210132 0x12e431641e781c2 0x12e604c85210be6)) (q (w 0xc3c1f689f10be9 0x12e431387208beb 0x12e629080990186 0xe2c3a2c0471389) (w 0x31407783ff10ce 0x562077c44d017e 0x17cc236862d0186 0x211e061871c82b3)))))) (q (q (q (q (q (w 0x45c31e81d317f9 0x2a2c07a80cf01ae 0x3bc22687130e32 0x2fc06280c3094a) (w 0xa640ac80c30e2e 0x26429084b902b2 0x45e1e583fa81df 0x55a0acc0ef0a3d)) (q (w 0x3d41ff886700ca 0x1c54083896082af 0x3bc0ac87910132 0x56606b8bc481df) (w 0x22b43b544b98e62 0x84e16887990426 0x84c0d084d70f19 0x3be0778b1f05a2))) (q (q (w 0xfc413a84530a15 0x1e8406c8b2b165a 0x11f4126421384d6 0x16fa126c0d90cce) (w 0x211a02ac4db00aa 0x11f604c80ef082e 0x884285c2bd17f5 0x11f442c80ee8a3f)) (q (w 0x11f60fd88f481df 0x2c2d185a50af5 0x1cba290c17709ba 0x15ee04c80c301de) (w 0x27c41e5894916a9 0x39c00f830f07da 0x129429080cf01c2 0x7dc5de48478e3a)))) (q (q (q (w 0x9540cb819100ca 0x314389822105da 0x30c3948719017e 0xb3c3028a4e90cb) (w 0x8ec5a580f504e6 0x61c423871701b2 0x31405d84a510ca 0x211e0618719017e)) (q (w 0x185419cc3390e2d 0x2c042a88469167e 0x30c423843d0882 0x1d12423c5af0b9e) (w 0x1d161fd83fd0896 0x1e843b686050c85 0x22e618483ec9147 0x15ea460c2230e11))) (q (q (w 0xe8a423c099108e 0x236e0458323076e 0x30c07787af0e5d 0x1162475c8470132) (w 0x264061857b0672 0x261219cc8eb108e 0x17d438d445988d2 0x148406780e101ce)) (q (w 0x14bc59f452189ba 0x11cc28084450aca 0x1dac11081070bde 0x173c05d878d0a42) (w 0x1e443d787990132 0xce4077879f0362 0x15442348b3e8a43 0x148421e844113da))))) (q (q (q (q (w 0x3bc19c879f0b9e 0xb243e986f88a43 0x154419186151352 0x3d22bdc7990b5e) (w 0xc241f683cb0e8a 0x3f438d45f58f1a 0xfb421684c9061e 0x15ec4f683d5006e)) (q (w 0x173c25285f5173e 0x1e3406c81b10f22 0x25143988a3a81fb 0x1dac11082bd05da) (w 0x1e2405d829501fa 0x1e7c04c80c1017a 0x1e64290878701de 0x236c3c640998672))) (q (q (w 0x185416487d30df2 0x11044f6855108d2 0x173c3cc8099087a 0xce4077879f0b5e) (w 0x11a422089ec8133 0x186457c85ed08c2 0x26438a40fd8b9e 0xce4077879f01fa)) (q (w 0x159204cc33910b2 0xfea077c5f9046a 0xa5622880fd879a 0x192a19cc3cf16f1) (w 0x30c19f44c98cee 0x15ee2c583f88a43 0x40e1e5858b0205 0x1a643088a7308e9)))) (q (q (q (w 0x5a44ee89990a5e 0x58c53581390912 0x11d6240826b0f42 0x2c0a1f5c3eb0941) (w 0xf542d342df85be 0x4bc09883630beb 0x1dae15c8a0c8c97 0x1c9222cc54b08b1)) (q (w 0x174431247af8572 0x2f92423cad316ae 0xe4a46dc4170e8e 0x17aa475c163129a) (w 0x23d6134859f1396 0x14041f683010ee1 0x2ec2f685f10b3a 0xe842bf49019132))) (q (q (w 0x25365568b149293 0x23324adc4691199 0xa5c529894b15c6 0x2b1c2a589e70f52) (w 0x2ab435b834b087a 0x11a4548494b8e9e 0x15fc1dc870292ff 0x27f21dcc20d043e)) (q (w 0x10fc1a54985976e 0x37c32589849333 0x173c21f88cb0b66 0x2e4c41240df955a) (w 0x26643fc4985819e 0x266619f87a88ff3 0x25363c8894d0186 0x1604402839715f1)))))))) (q (q (q (q (q (q (q (w 0x4cc0d481a314d6 0x21ac123850104ce 0x2ec4bf8991139e 0x1ea406c85cf01e2) (w 0x152c3a786b713ce 0x10f42208ac68347 0x8ac59381d08353 0x145c2cd85d3028e)) (q (w 0x181431e422b89c6 0x16060d887f0872f 0x16024e5c6650dc5 0x8ac42349ed8826) (w 0x211e0b1891e8457 0x15540be832f0995 0xcbe20987ea82fb 0xbf208bc11707d9))) (q (q (w 0x232c4fe491f86c6 0xc8c04683a294a7 0x252c3c8408d8302 0x2c0c4bf8bb48303) (w 0x297e164806e9297 0x27d609b89f514d5 0x2be4234876b10bd 0x2f3a3b5c5cf0f5e)) (q (w 0x2f22561c6111522 0xb7c52b4ad388d2 0xd2c548843d139e 0x2ab42e7875715a6) (w 0x1f0c21e834a85bf 0x2b0a3abcbd11606 0x1adc2e789e7174a 0x92c16e8bde94af)))) (q (q (q (w 0x152c4e78baf0f4a 0x92e2e78a570a9a 0xa9216ec0991009 0x10dc23c454d951e) (w 0x295e10782ec939f 0x142a369c6d305c1 0x1b164f586a50d8a 0x18fa548c47704fe)) (q (w 0x2b0e1a88a4300ce 0x30c07b8c01180a 0x113423b8a0313d6 0x285c2178ba695a7) (w 0x12c0548a0308e6 0x226405d810307f6 0x226609b8473085e 0x2fe43b5873917a5))) (q (q (w 0x1d745818bc09603 0x1e143b68aad05ca 0x2c9e42f872e962b 0x11a4397875d0e2d) (w 0x2c9c596ca0d0e5e 0x2f3a580cb010572 0x25fe2e78b0312fe 0x1e144bf8a630695)) (q (w 0x1cc40784b278e66 0x7bc17080d9128a 0xd2c3b4872f14a6 0xb7a5aacb2715de) (w 0x173c2228af906ea 0xb8216fc42f08e6 0xb3c1d683758d4a 0xfdc4d482750e1a))))) (q (q (q (q (w 0x27744d2852f0632 0x11141c08aef02c6 0x2ec404649a9888e 0x11e422289a9104a) (w 0x1cbc50a83b508e6 0x10bc21e844105be 0x2361358b2716aa 0x1d7439d897f1481)) (q (w 0x10bc21e8473088a 0xffa16fcaad10be 0xe1c1c18857130a 0x11cc501843306ea) (w 0x25fe0f787dd08ee 0x26160f787dd06e9 0x120441284d71265 0xd9c1b5848908fe))) (q (q (w 0x111c4c2843708f2 0xb824bfc97f0896 0x1a945218b0b09f6 0xd9c1b58488930b) (w 0x2f5a4d4c481130a 0x26a441284d71762 0x11142258447074a 0x11042398479142a)) (q (w 0x25fc529842f087a 0x1edc3cf82450e5e 0x2c5416f87dd0ed2 0x4742ae8b01011a) (w 0xe2c34d8320811b 0x9bc45d84a903f2 0x37442086011272 0x3762268b4705a2)))) (q (q (q (w 0x9be226889917a5 0xb7e13f82bd10f9 0x280c2178a5303de 0x1c4c4f5847708e6) (w 0x11345458afb0e66 0x1a6e03484ee8717 0x1644121c2a10486 0x2e4c39280d30902)) (q (w 0x1c5c3888a53048a 0xb4c02680cf0e2a 0x172444d88bb07f6 0x9fc3628a55079a) (w 0x11dc2398a03085e 0x11345458afb0bba 0x157406e826f0716 0xae4391408d811a))) (q (q (w 0x234556875681bb 0x280c4f582de84df 0xb7e2268a8b08ee 0x1f143a98a5303de) (w 0x206c22689590e46 0x1daa046c08d04de 0x1ddc2dd818113ea 0x2b1a0c0c08d1006)) (q (w 0x17b45cc861f0ba2 0x201410684d70a92 0x9be16881ad05da 0x6663988c010331) (w 0x5940abc0d702ad 0xb840cc80050002 0xfdc0c589a48717 0x140407880f714d6)))))) (q (q (q (q (q (w 0x59417085f10e62 0xc3c5a2461f8716 0x2e4c4998b590b42 0x91430f880509ae) (w 0x1c840f7826f0f52 0x474480879114a6 0x200c3bb874f0f82 0x9be0468181101e)) (q (w 0x201410684d71731 0xc3e16881ad05da 0x3c23abc2d314ad 0x215c3b5c73107ee) (w 0x5ec119484182ca 0x2e644e8832311e6 0x8ce1da84d70a8e 0x3dc176818f0f9d))) (q (q (w 0xb8442087310bf2 0x201424081650562 0xe2c22284510466 0xe0418787a90eae) (w 0x47413781a90e42 0x203c40187770f82 0x2fe2046c08d0302 0x10bc4b0851710d6)) (q (w 0x13843f8418190f6 0x153c23c83a50af2 0x1e7c1f5814f03a2 0x166c2cf8769142a) (w 0x145c4c48a2910d6 0x21ec220843d085e 0x21ec21789610302 0x25a40464181811a)))) (q (q (q (w 0x1ea45ac828a831f 0x56c17682c905a2 0x7442a783b90322 0xfac0998151029e) (w 0x167c0d4882d0f22 0x28a443d85930b36 0x1ddc0c7880f1312 0x23428b81810e9e)) (q (w 0x65c0b78190811b 0x2bb434a8a7282df 0xcec3b88a3f06ce 0x63e36287288303) (w 0x6aa119c21505c1 0xeac3b686a51476 0x11cc23c875d088e 0x1c4c1c081d308d2))) (q (q (w 0xdf42178a630a56 0x1dbc2e7886b0bda 0x13445d41ab8efe 0x25443e8b43079a) (w 0x5ec0e881d3096a 0x14bc3bd876d16e6 0x17ec4b2886f0592 0x167c2e085d30bfe)) (q (w 0x9fc2f68bef14fe 0x11dc501842f0dfa 0x2a2c399876f08e6 0x6ac3c2894f04df) (w 0x207a0d5c3ef0efe 0xc3e30784750b5e 0xdb407c8a810721 0xac4170887d0cae))))) (q (q (q (q (w 0xb2417680db041e 0x6043d88799061e 0xe0422284471826 0x11e439481d303d2) (w 0x10f42958aa108e6 0x17b4280837d085e 0x205441985cf10d6 0x3e60d585bb0fa2)) (q (w 0x7ec397843306e9 0x14042e785650fba 0x10bc1d385f10bda 0xbb423984771406) (w 0xb8439741818442 0x1f741d581fb0d4a 0x14042e788e50aca 0x74e11085f10bda))) (q (q (w 0x1d743528a3b0f0d 0x3c2107c79f0f12 0x167c13380bb09ea 0x4cc09c85010bd6) (w 0x7dc0fd81910aca 0x8844fb89d910fa 0x111c1d582b9041e 0x1592107c4450896)) (q (w 0x279443e830f83f6 0xaf410787c506db 0x112c14d82210bba 0x1842107c3ab088e) (w 0x83c397886b13a6 0x111c0e9842f08f2 0xb240c084450896 0x6ac07c822105da)))) (q (q (q (w 0x147c4f586a481f3 0x19a449041819406 0x13422e8b4313fe 0x74e1e688bb07f6) (w 0x63c4b2818114aa 0x17042ff886f05d6 0x280c217827f0bda 0x17743ab847308ee)) (q (w 0x11345458afb0356 0xda07cc08d01f2 0x16bc39241ab8176 0x25942c38886841f) (w 0xe4654e873686eb 0x1e6404c8b61103d 0x267c2bb85668773 0x2ec43a445d8a62))) (q (q (w 0xa5c1dc833f1382 0x11cc2228c130f62 0x10bc3bf875f0b76 0xee641985cf0bda) (w 0x280c54587d1031d 0x1dfc226847704fe 0x63e04680f90772 0x3d406080bd1145)) (q (w 0x1d743b680d9067e 0x2204531871308d2 0xee63c285cf0bda 0x10bc2b2806f08e5) (w 0x173c43585ed0a02 0x111c1d5836c80df 0x10bc23984790896 0x12d60fd865488eb))))))) (q (q (q (q (q (q (w 0x140405d8565067e 0x1e7c23a85f10932 0x121c2ee82b9057a 0xb2403787dd0536) (w 0x1bc397822105da 0xee411082ed0592 0x9ba037c18f01f2 0x267c0e940f9889a)) (q (w 0xe9c37e818114aa 0x280c23b82d1085e 0x17743ab82ed08e6 0x11345458afb0442) (w 0x1be0c7806f01f2 0x159c1b582c313c9 0xb74298899f134e 0x63e037882c81f3))) (q (q (w 0x18342d982971399 0x16ec11082ed0592 0x6a404688090eee 0x1bc3c885cf0bda) (w 0x196c013814083a7 0x58c5af89250322 0x16bc4ad426f8a6a 0xaf4158826f100a)) (q (w 0x159429789e70f52 0x121c29282210e9e 0x20243bb818f03a6 0x6a44358501011a) (w 0x203c2e785ed0e42 0x267c402418f80de 0x27f456386f102fa 0x164c2e880c90196)))) (q (q (q (w 0x126428085250a46 0x1d3c2f885ed17de 0xbb42fc838a82fb 0x17c42808a7f0aca) (w 0x2024110818f0f82 0x200c390808d0eee 0x114407741d380de 0x1d5c176838b0562)) (q (w 0x1c840e981a90702 0x8840c787c11006 0x1bc3bb808d1012 0x14044cf82dc81df) (w 0x1ddc4048221031e 0x74e046806f04a2 0x17c40d4838101f1 0x1f042ee825103a6))) (q (q (w 0x2344048221031e 0x3bc243806f0eee 0x14000815681f3 0x267c17085f90332) (w 0x140417687570aca 0x1152002c2210f82 0x22cc3d482db16b2 0xfac099814f02a2)) (q (w 0x17ac2c9859b0b3e 0x3e43c8817d000a 0x2024110818f0e9e 0x3bc0378777011a) (w 0xbb2002c06f0e42 0x1be16f82d3145e 0xfbc30c8785129e 0x11f42f7408d8ede))))) (q (q (q (q (w 0x3e617680ef85c2 0xe9c0abc6a50466 0x280c23984770866 0x21e20bec77f0ede) (w 0x3e607c86a50756 0x5f20c7c3ab139d 0x3e20bec473085e 0x1dbc22586a50466)) (q (w 0x5f4223877f031e 0x2342dd862d0b9e 0x1dea0e9c46d000a 0x1db44b68b3f0aa2) (w 0xb8451d81fb03ee 0x298c11982ed057a 0x112c22386a503a6 0x173c0c7817d088a))) (q (q (w 0x16ec046862d0efe 0x1de43b7846d000a 0x18f45cd834882fb 0x226c1698aa90d72) (w 0x74e1e683fb01a6 0x10ea0bec17d0e25 0x1a427a426f8d8e 0x3d40328a2685bb)) (q (w 0x276a1a4c4f501e2 0xc6c42b43b980d2 0x9bc23943eb8a66 0x2a2c548443b9626) (w 0x11d630c872e88ab 0x2aa4175882b1685 0x11f623b847305a6 0x239223ac44d08e9)))) (q (q (q (w 0x7dc55444998a0a 0xd241a8451f925a 0x1b7453989808693 0xfe41ff84f50d32) (w 0xee41a4854f8706 0x280c23984770866 0x244c1d9459f9626 0xd2435884f508f2)) (q (w 0x1821a4c67d06a2 0x1b7c3db8657819e 0x324065833f01e2 0x123c0998a330176) (w 0xdac1b388250e1a 0x11e43f889a9075a 0xae43cf8349086e 0x112c22387dd0772))) (q (q (w 0x157430c859f089a 0x11b400285bb0bba 0x153c1a4459f82fa 0x153e5018b130772) (w 0xe9c17686a501dd 0x10bc219854f0442 0x2c4c501847308ee 0xee41a440ef8bba)) (q (w 0xf3c1fe454f8fa2 0x194358c4f50c7e 0x6544b6813909fe 0x1a7c0fb81fb0322) (w 0x112c576835110fa 0xac415e82ed088e 0x15444c941398442 0x215c21e84410f92)))))) (q (q (q (q (q (w 0x2cfc280855f0bde 0x4e417987a1157e 0x17742a7822110f2 0x3bc223844b088a) (w 0x195c3d841398b9e 0x32c19f80f10dca 0x4cc51980bb0192 0xd9c40f8707091e)) (q (w 0x26a43cc83ad06d6 0x63c15c84790fd6 0x111c09c8347086e 0x18b42e780ef0896) (w 0x11b400285bb0b3e 0x177421d40ef82fa 0x301c510413981de 0x11f412185910902))) (q (q (w 0x2a2c44d89a70eae 0x108c06c80d30e5e 0x13458980ef08e6 0x11dc1e683f907f6) (w 0x11b400286190272 0x1cba09cc17d0aba 0x1864077847704fe 0x280c09c846d000a)) (q (w 0x3dc51e8a3e8273 0x90e1a48069146a 0x186409c844d0e5d 0x4e6077846d000a) (w 0x9fe09c80ef0e51 0x1a644e28a7314ed 0x13d4280804d01a6 0x28d42f783f907f6)))) (q (q (q (w 0x11dc217826f079a 0x88458985dd08e6 0x173c0be80ef04fe 0x142dd81390c5a) (w 0xe9c23b427f88da 0xeac24c43478e52 0xd1c501827e8693 0x90a13fc13901de)) (q (w 0x141c52442438fa2 0x1a0c28f8a73058e 0x2bb433e86a50d2a 0x28d414d84470896) (w 0x9bc11082ed08f2 0x4e422582430e32 0x9fc22380ef02fa 0xd2439442438bba))) (q (q (w 0x5f407781390486 0x4e6226845481df 0x186440d87c502fa 0x1c8c077846d000a) (w 0x113404e424381de 0x90c2268a0284ff 0x11b400286191036 0x10cc07c424381de)) (q (w 0x111c1b64347885e 0x21e41d3834708e6 0x177417682bd0562 0x16ec31685cf0f8a) (w 0x2054110846d000a 0x1c8c121817d01de 0xdcc23c434981de 0x20541a483ab11ca))))) (q (q (q (q (w 0x3be0be80ef0486 0x5f62fd81fb0a7d 0xfe41fd804d16b9 0x19430589c48487) (w 0xff407880f5017a 0xd441a4c3b909ea 0x4cc4fd834286cf 0x10ee186899b09a2)) (q (w 0xfcc0d5c1ab01e1 0x57c2a044558796 0x111c219847288fb 0xc3e4f2830e8933) (w 0xbb415e82b10cee 0x11dc11089d9074e 0x18643f844ff9406 0x13fc3f581390a3f))) (q (q (w 0x13fe24c85dd1406 0xc3e15e830f05c1 0x2c4c3f584ff0119 0x291427a891289ff) (w 0x184372453f86a2 0x1ec406480cb103e 0x36401b8a6d0f32 0xf2c2c582b9019e)) (q (w 0xea41fc83ff0e0e 0x1dfc1dc853f0706 0x2c4c50184770932 0x2612030c473085e) (w 0x11fc241882514da 0x1384046849b0272 0xc3403086190a2e 0x11dc5018b1309fe)))) (q (q (q (w 0x3bc243846d000a 0x113428f40618932 0x8dc57641398fd6 0x8de1dc844b06ce) (w 0x12ac25786e908f9 0xd9e1e783f10c7e 0x13fe18c83f717c5 0x13fc255847d095d)) (q (w 0xe941b383490dd2 0x1d2411b843708f2 0xee423f8483104a 0x2343ee849b0266) (w 0x186428b84e11232 0x4e4225844d0932 0x17bc24a8a32811b 0x3c405d88650f32))) (q (q (w 0x3bc18683f709fe 0x142dd862d0b9e 0x56c403423788da 0x14bc15c84b10f32) (w 0xff43d880cf167e 0x111422a82370c66 0xe942dd862d0b9e 0x1dfc2a7843708f2)) (q (w 0x4e4077830d011a 0x184225846d000a 0x228211bc5dd0932 0xf742488367848a) (w 0x1e643698a330f62 0x3c405d88650e62 0xc341fb831d09fe 0x1f442dd862d01de))))))))) (q (q (q (q (q (q (q (q (w 0x115623680050efe 0x56c08d88530015 0x14bc4a884b1019e 0x211c3d882e5167e) (w 0x10f4550808b08aa 0x18b42e78445046e 0x1c1c1d283650b76 0x153c21b8479075a)) (q (w 0x177424c844b0efe 0x18409c830d011a 0x22e236800501de 0x7442f383d511b9) (w 0x2bdc0a7849b1542 0x266c268809912f6 0xd94045881f0906 0x1dfc3af85cf0a9e))) (q (q (w 0x4e4186808d0c5a 0x177403084450896 0x3bc23680050b76 0x12640ab40618932) (w 0x11cc2178b13031e 0x8ca045c477074e 0xbb2046c18f0d4a 0x1dbc352808d061e)) (q (w 0x1f2209cc18f0bba 0x2c25582050876 0x2cfc12280cf0a5e 0xbdc3dc878907fa) (w 0xdb417987a105ea 0xaf41588879074a 0x4e411082b905da 0x173c04584450896)))) (q (q (q (w 0x1842ae818f0c5a 0x142dd85dd0932 0x186077848708da 0x4cc53680690f99) (w 0x162c06b80d909ea 0xfe41ff830d1232 0x2741c186610fe2 0x96c13786c30d96)) (q (w 0x2c4c50184770bba 0x27c40318a308117 0xc34270849b0686 0xf341fc83190e3a) (w 0x10bc30c85170116 0x1ca423b83a508e6 0x3bc23680050e26 0x184389408b80c2))) (q (q (w 0x1a446c8034813b 0x18d418281df03b6 0xb6434486930cda 0x15940fd80d301b2) (w 0xfec1fc8501009a 0x295414d83cd0bde 0x173c04e822105da 0x15741d3862d0be6)) (q (w 0x280c589842f0116 0x16ec2ee847308ee 0x3bc243846d000a 0x11d4394403580c2) (w 0x15940b18926809b 0x1a3437382d90322 0x1a940dc81db03c2 0xeac14d836d13b2))))) (q (q (q (q (w 0xbb42e788790e32 0x1342ae82210c5a 0x11342258447013a 0x16ec2ee8061006a) (w 0x3bc243846d000a 0x169c12e8036806b 0x11cc21989d8809b 0x14c44d3406188ee)) (q (w 0x2765a682e08117 0x6f43d240ef8d4a 0x55e0c780ee8273 0x494520843d10bd) (w 0x2ab4276875d0e76 0xdcc13741258c32 0x10cc51341df8ac6 0x11cc50183ff0706))) (q (q (w 0xeb44e7420588ee 0x1914036820515da 0x9405e890f0c6a 0xfec1e6825a840b) (w 0x2072119c47708e6 0x22042a0895107e2 0x112c22385cd0c86 0x18f437086c30466)) (q (w 0x181452786350c62 0x31405f82cf0596 0x3c45a580f504e6 0xd40c385dd01b2) (w 0x9ac2e785f30f42 0x31a119c5210476 0x1e8419c8473020e 0x81211bc02504d6)))) (q (q (q (w 0x3d401a81870bba 0x2c0c506834a84b7 0x27a416487290c32 0x943d0825b018e) (w 0x36407880f50c0a 0x185212dc26b0466 0x83e29784a9041e 0x7ac0efc1df08f1)) (q (w 0x27a41fe82c9041e 0x81406383cf11e2 0x112c223825b1102 0x18140128237088a) (w 0x177406c80f101ea 0x173c3d08035030e 0x1cba0f5c23304d6 0x1a84334420f840a))) (q (q (w 0x3d4302820e8467 0x7ac06c80f105d2 0x61c2ee826b0f42 0x2b0404341eb806a) (w 0xd0a043c15b094e 0x29aa107c4e7061a 0x6ca11bc55f04a6 0xfc425541b389ce)) (q (w 0x314321425b8b16 0xfec07880f5079e 0x9761ff831d1626 0xb0c043809b0959) (w 0x95c2c4858d047a 0x10cc07b8643004e 0x314513409b8186 0x2c4c1fd80f1079a)))))) (q (q (q (q (q (w 0xea40238a0308e6 0x11dc12e80f507fe 0x290c033887e847b 0xc6c061849901ee) (w 0xc1606987290587 0xf3415c8a6d14a9 0xc141fc830f8b16 0x280c589834b047a)) (q (w 0x61c23b8473085e 0x2952182c5dd006a 0xdb61fc83cd0572 0x16421d4c1eb1831) (w 0x8de240896d046e 0x1c8c107807b0de5 0x108c043871d046e 0xfd4172809b14aa))) (q (q (w 0xd40c385dd0632 0xe9c2e78881074a 0xdb406980d7019e 0xea41d38a031626) (w 0x11dc239888104ba 0x173c2ee8035030e 0xf3c0634087860a 0xffc0128047040a)) (q (w 0x2c4c07a80f107f6 0x19ac0b5896c8137 0xd1c0308561042a 0x8de23b83a708e6) (w 0x173c58987930e2a 0x61c04d80d70f32 0x2d8c525425d8bba 0xc641fc858b079a)))) (q (q (q (w 0x1ec04d825d041e 0x22041d386f90f1a 0x173c043834b0f32 0x7ac01a81870bba) (w 0x11dc1d28a031626 0x2952043c473085e 0x1edc13f8ad303a6 0x8f406b8a031626)) (q (w 0x17740c3847708e6 0x35c0e987f084bb 0x8f406982c314aa 0x11dc5018b13030e) (w 0x74e23985dd0636 0x4f64aa813d0731 0x1a6436e8a730a25 0xc16240813d0c7e))) (q (q (w 0x69c0ce85951675 0xc3410784a30936 0x74c27687230a2e 0xc1412e80cf074a) (w 0x34c161831901ae 0xd40c381eb047a 0x177423b8a031626 0x8f406982c30e52)) (q (w 0x11dc5018035030e 0x1cba0e9c5dd1626 0xae452a842312ca 0xc3c41d83f903a6) (w 0x11dc5018b130bba 0x28bc28541d388e6 0x2c4c24c82df0d4a 0x1c5411ec27f1406))))) (q (q (q (q (w 0x21e04381d30f3e 0x21c0e9c7af0f29 0x1cfc52540878132 0x3dc1fb84f5004e) (w 0x1994061825d81e2 0x112c576835104de 0x77c0c782c3888e 0xc16223844b08f2)) (q (w 0x182a12ec66b04b9 0x97612e80c5017e 0x97422389d90609 0x2cb41a5425b84b6) (w 0x21c22681eb0c32 0x1cba12ec2b90e52 0x9745fc4305886e 0x1c5a12ec087089a))) (q (q (w 0x11e41618437167e 0x96c29785cf088a 0x61c0f5808704ba 0x2aa2187c5dd006a) (w 0xc3c1b6c3ab0d4a 0x61c2ee825b0a6a 0x111c22581eb006a 0xb0a187c25d010e)) (q (w 0x61c2ee8479060a 0x96c29a836d089a 0xd40c385dd061e 0x21c223844b03d6) (w 0x173c4d0425b84ba 0x1f742d982e50956 0x97617987a105ee 0x112c0ef808d0acd)))) (q (q (q (w 0x120427d41df888e 0x159417082bd0a2a 0x1b54352808d05da 0x77c1d587150cfa) (w 0x185430c852f0f32 0x16cc172875d0b9e 0x97412d87870f3e 0x113422281eb0bba)) (q (w 0x74c04384470896 0x16cc20240878132 0x33c1a587b105ca 0x9440c385dd0136) (w 0x7ac0438473085e 0xc6425841d3806a 0x158410a820f02d6 0x8dc1a3866b0f56))) (q (q (w 0xe94239818700c2 0x1bec03d8477074e 0x173c38b87a51102 0x7ac04d80d703a6) (w 0xd40c3808704a2 0x2f844d141d38bba 0x33c0e9828d113a 0x9440c385dd0136)) (q (w 0x74e01a81eb010e 0x7ac3db823d0e2d 0x2bf436641df83a6 0x15cc53581b502ea) (w 0x18c31685010ade 0x231407b85ed0bde 0x2ec06481330286 0x6fc3ed891b153a))))))) (q (q (q (q (q (q (w 0x8de23685bb051a 0x26c21780cf03be 0x61c2ee81d308e6 0x74e0438251006a) (w 0x186455681250495 0x7ac39d8035088a 0x4cc1808890824b 0x17bc2808a6b0912)) (q (w 0x21fc5c741df8902 0x1c5c1d580bd040a 0x940ef842f08f2 0x177407880f50176) (w 0x21c2408447030e 0x77e0e9803503d6 0x19fc181850514ed 0x34c52586630c6a))) (q (q (w 0x12040ef83f701ae 0x74c223844b030e 0x22da0efc1eb006a 0x63c5cb420589ce) (w 0x2ec078871707ee 0x8142d1847f04ce 0x77c3d5814b0f4a 0x74c0c381250f62)) (q (w 0x173c01a81eb010e 0x50c48a87ca824b 0x1f6c48d8a9d0176 0x4940efc28d048a) (w 0x2faa092c035010e 0xb6c505423d81c2 0x3240a183590497 0x11043ed891b142a)))) (q (q (q (w 0x6fc11e8237087a 0x4943b487b7051a 0x7ac01a81d3089a 0x111412e4125810e) (w 0x4960928b1315f6 0x162c08180330911 0x1264030824309ea 0x11dc1d38a030e2e)) (q (w 0x2b5c3d885ef0a02 0x17740c382510136 0xd404381250f5a 0x7ac239842f0b9e) (w 0x9c014848e8207 0x2ec07b864303a7 0x140406980d70206 0x2b5c3d888810bde))) (q (q (w 0x17740c382510136 0xd404381250f5a 0x7ac239842f0b9e 0x1eac0a5899a8207) (w 0x21c01a87a50206 0x40e09281eb0f5a 0x40c3db806f0e2d 0x216c30a410383d6)) (q (w 0x3e4164843d0882 0x112c222808d05da 0x2b5c3d885af088e 0x4943d687b70b9e) (w 0x1c5c0f58103089a 0x33c04d408d83d6 0x9440c3881f164a 0x1c94037882481f3))))) (q (q (q (q (w 0xd2c04d80cf164a 0x9440c385dd01f2 0x2092037c473085e 0x26c0678b25183a) (w 0x1bc2ae81df0c5a 0x16ec2ee8473085e 0x494128818708da 0xd4043808d051a)) (q (w 0x209411e8b2480df 0x6fc037844d03be 0x4940438035011a 0x1f241558b2480df) (w 0x1bc17987a105ea 0xd601a8087024a 0x169a037c30d1231 0x16bc5d582471096))) (q (q (w 0x282c55740878b9e 0x5d43288990811b 0x26e0df828d02e2 0x16545f4819b0515) (w 0x52c04c40f98b46 0xd43f141039336 0x5c614b89d4824b 0x66e3988c010c79)) (q (w 0x3dc0efc73105c1 0x1ddc3e087210eae 0xc34270897683d7 0x1dac1c542378a2e) (w 0x200c390875705c2 0x1ddc3e0831d046e 0x8f601a8005050a 0x1d24401813300dd)))) (q (q (q (w 0xe2a037c03502ca 0x123453582b10792 0x1f040f5818b0e42 0x200c24086a70eee) (w 0x215c4d2853d006a 0xa1411e82371006 0xd43bb800500de 0x1d5c0cd82e083d7)) (q (w 0x1bc0f58b4f0772 0x1ddc30c8285023a 0xd43e08805000a 0x294c0f7861e80df) (w 0x1ee43f287470e3a 0x10fc3b987f90fce 0x10fc597806f0c4e 0x1be037841300de))) (q (q (w 0x21cc280899f0fe1 0x1dcc3f582211306 0x7ae08e843f00de 0x12b44d3805b10d9) (w 0x6242838505140e 0x1f943f884810a62 0x186c03787730fd6 0x27920f7c11d03d6)) (q (w 0x2c8c1b5809703c2 0x14c411089a7133e 0x1dcc3dc87eb0fe2 0x7ac30d81ef090e) (w 0x1f9c08e806f0bba 0x1acc3e983b0812f 0x1414352867f012a 0x4762b285670a0e)))))) (q (q (q (q (q (w 0x25c01a84130eed 0x13ec0cd867483d7 0x1c8417682b1057a 0x12040b28221146a) (w 0xd440487c11006 0x20b20b2c06f03d6 0x1d240cc41ef806a 0xb84492865b0282)) (q (w 0x14042b281418a6a 0xee415882bd0bde 0x173c11084870f82 0x16ec31681ef0e42) (w 0x66601a8809000a 0x14541e683490db9 0x2c8c2b2836b13ca 0xaf40a08221057a))) (q (q (w 0xe0415c83b90562 0x121c0cc81a90e42 0x17743e0880902ca 0x1be0f5806f006a) (w 0x1ba0a0c0e70515 0x2012037c0970826 0xd404b806f0826 0x16141fb84aa80df)) (q (w 0x8d410d899e812f 0x25b44d3831d151a 0xb342988a0707d6 0x68c4a6416585a6) (w 0x203c42f81a90e42 0x66601a8803050a 0x36416888291655 0x6a60698bbc8347)))) (q (q (q (w 0x25b442b831d0549 0x8f616982cd03d7 0x90e254854d07fd 0xb4c16685f903d5) (w 0x2234064899083d7 0x6fc5058b590de2 0x34c52d425b851a 0x229429e82b7151e)) (q (w 0x4a12ec6011516 0x972142c3b50776 0x96a12ec9390802 0x1e4212dc74f16b6) (w 0xa963d4825b03de 0xaae01a81990346 0x2ffa161c06f13da 0xc740d483fb079e))) (q (q (w 0x68c11e8243095e 0x4f416982cd0902 0x6a624081a303d6 0xfcc07841eb8012) (w 0x170412982550b22 0x29a415785ed0f9e 0x114c228848105da 0x7ac313843f04ba)) (q (w 0x38436841eb8012 0x6fc4fe8a0b111a 0xb6c3d28747051a 0x1e3446587a50e8e) (w 0x61c0f5843f0c4e 0x1bc15582c30346 0x7ae03782ab0826 0xaac0f584130fc9))))) (q (q (q (q (w 0xc741ff41eb80de 0xf3c473423d81ae 0x94e0ef80f08487 0x2dfc39080d902d2) (w 0xa9401a87c10902 0x7ac4f680351012 0x6c440d42a580de 0x6c601a82a51006)) (q (w 0x1ca2152cb210fa1 0x29a454642ab8572 0x2bc18e82b7023a 0xaac2988a0712da) (w 0x6a412e845308a2 0xa940d18187006a 0x97619788088353 0x68c0c3803502ca))) (q (q (w 0x92c3724165854a 0x1f6c0dd80c90286 0x1ec43cc828d037e 0x29a45d1424b8ebe) (w 0x25b4057831d023a 0x14c41f58a07134e 0xd40d481650496 0x47615281a3030e)) (q (w 0x7ac0d8806f01ba 0x2d6c046828081bb 0x1e4c55881bf0136 0x4743a987ab01ba) (w 0x61c0f581b10346 0x8ac5b8408d80de 0x189c2ae8b75087e 0x212404b889e8137)))) (q (q (q (w 0x14344cf40978a62 0x2a34331821b0cfe 0x94c39040dd82d6 0x1f8c102847f16fe) (w 0x2bf43d480d902d2 0x52c3e08ab51012 0x47601a81ef0f22 0x68c0b2c25b0f51)) (q (w 0x7bc3c8811d101e 0x5ae4f6811d806a 0x11720d4c06f011a 0xabc31d86d505d6) (w 0x12b42c28849056e 0x6c629882af01ba 0x6e410a8bc314fd 0x269c18d81b1037f))) (q (q (w 0xb4c06e41b18a62 0x2eb4424845303d7 0x6c425884ab0b0a 0x14c45d089a7055e) (w 0x6a458f82a50e52 0x121c0c385dd0572 0x1bc046811d0136 0x104c09c878c8353)) (q (w 0x71c54580dc8273 0x269c18d83f7037e 0xb340f540dd8a62 0x16145d6884908a6) (w 0x251c06e84b10956 0x14c45d089a70272 0x5ac0d182a50496 0x121c0c385dd0352)))))))) (q (q (q (q (q (w 0x1bc046811d0136 0x23620987e680df 0x37601a806f100a 0x1cc208ecbe704a5) (w 0x1c8407886d3128a 0xd43bb87c101b2 0xbb40fb82e08273 0x33c39080f10e62)) (q (w 0x644032815b0516 0x1ddc11087c1032e 0x2a0b5c2e5048a 0x32c5ac86f102fe) (w 0x5ac0998a330192 0x26409c87a9048a 0x16ec40785af1286 0x2e01a800501ba))) (q (q (w 0x2494099866502dd 0x1ddc2dd82bd1466 0x161417585fc82d7 0x2c1451981330f9e) (w 0x5ac10c866d0dc2 0x114c04c855d094a 0x1f043ab838b08a2 0x17cc31682b10eee)) (q (w 0x3cc5e3416b8b76 0xb840b580bb01e2 0x143e087570772 0x4e406e800b0eee) (w 0xd439080351006 0x4e604c80dc8017 0x3d45a6860504a5 0x1f040cc80d91012)))) (q (q (q (w 0x21c20b5c0350016 0x5dc122826116d6 0x203c0b587a9051a 0x2c01a874f01ba) (w 0x304109416b8272 0x36c06c833f109a 0x2c0b5816505a2 0xd43908139006a)) (q (w 0x59616881a08017 0x10fc2dd826b02e1 0x5ae09c800b0c4e 0x16dc313843f1765) (w 0x5c631385ec82df 0x16741f680411465 0x232c2dd816f02e2 0x189c0b587a501ba))) (q (q (w 0x1d1c09c800b087e 0x132c0a282fa8083 0x17c45f785d10a3a 0x294c2a4817b0bda) (w 0x5ac3d287470b6e 0x189c02080c90196 0x2c09c843f01ba 0x3740b285808083)) (q (w 0x16ec02084f70016 0x5ae0058845028b 0xac43ab8c0d0321 0x1c743f58221057a) (w 0x5ac3b98a330266 0x37425285bb028a 0x2f1a0a2c0410272 0x5fc07882090772))))) (q (q (q (q (w 0x1fac36885b7048a 0x3cc19f87a50e3a 0x2ec06480cb0ee6 0x3740048041028a) (w 0x5fc0a040418272 0x2c209804081e7 0x5063ab89248083 0x5160e681c914a5)) (q (w 0x1cea0b5c7f90015 0x48e00b81310246 0x17b45f785930985 0x5940918a530a92) (w 0x232c0b581450092 0x3741f784d90c4e 0x126020800b087e 0x126024832f0015))) (q (q (w 0x1e8406c811d0e5d 0x16bc4b5411d84d6 0xb24167811d0b9e 0x124439811d166e) (w 0x126005843f01ba 0xb4413882391635 0x37406c804902ca 0x1e92024c0410272)) (q (w 0x10409c80490fb6 0x33c59287a48093 0x12405d833f01e2 0x104c020813901ba) (w 0x5445bb400b8016 0x12605d833e8083 0x21cc3f588af0fe1 0x4763b9843f165e)))) (q (q (q (w 0xa2c07080e70da1 0x5440c882db02b6 0x9143a38133029e 0xbb406783448247) (w 0x32406580f10da2 0x8840918a330176 0x16dc1228b2f0fd6 0x4e43b9811d0f4a)) (q (w 0x10fc00580dd0b76 0x5943d2411d824a 0x1d1c04387f115fa 0x4e40a58a67093a) (w 0x474269809b028e 0x3740058483024a 0x2b1c1948ba8810f 0xf5c1ea82fd1316))) (q (q (w 0x16dc4cc409b8b2e 0x26c01b804d0176 0x179c2f182230e06 0xd400287771012) (w 0x23a408181330256 0x1344186849b0a2e 0x266c09c81510906 0x104c00580dd010e)) (w 0x5810e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2089251614792761475328357739675652),(2,16979533911),(3,2751627281),(4,991299),(6,609136625549358436973267959942),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(27,1031445275041407124),(32,1062975421308903557),(36,9999933495),(37,391858250309730311),(42,9187518997881305768086),(44,1035941177416278159),(45,8523726907),(48,15053052124237509705757),(55,1139537157682946135),(63,981902380337037398),(65,13221855373),(69,572019281995980887),(70,15436882022),(71,201764276387884),(72,668511197038682439720064057350),(74,222109872152620),(75,4685981958110806786071),(76,139103724535895),(78,222108932562973),(79,222852783929053306168516378663),(87,69826370846779),(89,9408961009155191931064),(92,968371786755506323),(99,19949194611137382822494212),(109,47832917008403),(111,9445881522748665897143),(119,34155475169369098711130141),(121,9076838520244908998791),(124,8375677594009993519254),(126,51683154124822),(130,572019281995743291),(132,9297974246605583335548),(137,571983915489803958286568579094),(138,508963386433019940),(139,8117450179329336729622),(144,572025879535558743),(147,51682885427238),(148,131957302001805),(158,55531914305541),(159,10773132750418941878276),(160,1783495275319754793),(169,810742502202318980),(170,1026915284316102788),(171,34155733477830425684926493),(172,5838807047),(178,1044962115666501687),(180,56630687752199),(182,10847144907794660253702),(188,609136323133165828765366542398),(190,906210496653181138927253831743),(192,314470925711982434648571846685),(193,743156067835764777),(194,1035923583082487942),(196,4685981960860659916841),(198,69827176439887),(199,62128917159965),(205,14942254549158147964932),(207,21104030009139818081447655068085469228),(208,8560329651539981877303),(210,860257356205662311),(213,1031445275041406998),(214,572013783363805225),(215,1139547059999326328),(217,76473007604735746594119816),(221,100617462030500),(222,1031424932129874068),(224,220455974060076),(229,1338782651509994670429265524310020),(231,1967628966458690864378656904822828),(232,102266259734690),(233,59380405968901),(239,297262866120220678),(243,574474000446768720773330813060),(246,3763563672035219521540),(249,56628540219439),(256,9076626847213997645974),(258,1031448572972048548),(263,8449545644995675234440),(274,62129655521297),(279,74357830281905344559308966),(280,68725986926609),(281,2679079),(282,279807395833728110513388732462),(283,1139543212245614793),(286,56631157776391),(289,6308945939),(294,38387158331941710465400836),(297,297262866120228870),(302,16107044960),(310,90712930852872),(311,37480131907818066910134300),(315,9187550532977523703905),(316,1148554809681158351),(318,8781695141208258961583),(319,69825498636367),(320,855785096552431766),(322,1085487370991116421),(324,9076653869361651949718),(330,69825095983126),(336,19042574141505591390339090),(337,441397847687389234),(340,1108009767241474203),(365,105015642783906),(366,15089828501748629823497),(367,4685909891719266418717),(368,27112357917),(369,1148522920622260386),(372,69825498636343),(375,80273342496835),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(387,178125984538628),(392,8560320698774204096645),(399,1468220762757849094),(400,1468229558850871302),(406,74357129229057803783684231),(409,963883583378350214),(410,1035941177416278150),(411,1035945575865442438),(412,51682885427219),(413,486444288650321940),(415,5838921748),(420,123615875158402713403072541),(421,140204713058524),(423,8560329651540653170743),(424,1837518131225526338),(426,923326993851793540),(428,932334193106534532),(430,17115149228382302116588386545446330372),(431,986377388634980484),(432,3691151379),(433,119860593524899),(435,9408979012556504359093),(436,563017031214809165),(442,55617339782623201728381015),(444,1080994217999245484),(445,9408843900169905340502),(447,1148554810352263352),(454,38387453479846891496267846),(456,12349366324),(457,1148557009912316094),(459,122406949266717842585231364),(476,2751700997),(479,16711942240),(481,68726725271643),(483,1080987069898621072),(488,1751949738842415122),(492,9076816018191838306482),(493,1121500773102297223),(496,508950742586228783),(501,508963389520404559),(524,1153058409375260853),(530,1801492083522560018),(555,76473782543651419736080556),(556,1148557009912471759),(557,30829748465705265861550086),(565,88255311515560969450618884),(573,572024229798355023),(578,15436906723),(587,8560194581487600410695),(588,53332421566493),(601,9408961006405741690977),(602,4649079440771954163756),(604,14942254549158953459733),(605,1044961022799618212),(607,8523233532201361793186),(610,140204713124045),(612,33854018585804027250196524),(628,15053106176229332729922),(631,55528357437448),(634,1842020080779714564),(636,62129789599789),(637,56631426015279),(638,62127776071725),(639,70125372288514438923477063),(644,309519165997544756919495245870),(648,277331515718263861816842534956),(661,1080994217999302828),(662,1135039063399170220),(673,38085258954455229361668140),(683,633902378470248625024578281678),(684,1144046262788145326),(685,1144045712428351662),(693,77078356138431724882682018),(699,13429788191944442781740),(701,54432134520902),(716,77077913330979720920457388),(734,563017031214735452),(735,1153058409375260841),(749,1144052860663316666),(751,108312969494662),(756,62128782958640),(762,1126035161941237938),(763,5172623582532897940802930366758982),(770,47832446869511),(773,123616465476733269268643844),(774,9445881522749001294014),(776,1153061708313116862),(777,1121500773102297238),(786,125908712800453),(792,1751936540138848260),(793,47834259308599),(794,1769950938648330244),(795,30829748429675369062522886),(796,16711745622),(797,213858904293420),(798,1823994134176776196),(799,1842008532686258180),(800,7748447747163028619411),(801,19948751844240868136501252),(803,3252489),(804,572013782222954537),(805,1126035160598937763),(806,3318031),(807,3350799),(809,8523218991),(810,4648863265240792809516),(815,3350821),(819,423386197419933718),(821,3350823),(822,216057927548972),(823,14646976032994075500562),(824,2039894),(825,990388907281733631615105925138),(826,222105241501740),(827,224854020571180),(829,68726255394893),(830,1751949738305486914),(831,1769964136814968898),(832,1805992933833932866),(835,572024229395554366),(837,74960817064825511073480744),(839,74960411403112167836532886),(842,3252549),(843,3318085),(845,55528357437445),(847,3252551),(848,3318087),(850,1824007332343414850),(851,6778798125),(852,1783474935697080386),(853,1837518131762454546),(854,14362320982),(855,9076766459352336187558),(856,15089828503949330661380),(859,140204713058477),(862,19949194611138482535448580),(863,1761405),(864,9408979020803646873762),(868,756685010740740136),(870,1026900988382969956),(871,38084668604606074516504642),(872,109960961769604),(873,222105040134173),(875,1134987379439861884),(876,3285357),(877,9261305965378909757502),(879,1143994578694602878),(882,1080944183911415920),(885,963850593599782998),(886,819735405523927094),(887,1035908187637710950),(888,1008886589873487968),(890,138553499295951),(891,657604719426961424),(898,27203708975714514577530926),(903,6567788570250572120092),(909,810728206269186100),(915,906210194052786850746367066150),(920,1823994134915096582),(922,1751961282170798124),(924,463926290647785513),(926,3320765255824727097348),(929,1031448572636463213),(930,252569087675446006927650267140),(934,463901001544704022),(936,77380587534759446472704168),(938,5839044627),(939,8523210793),(940,1139547611097129129),(941,441403896880578610),(945,3959873574),(947,47832446959624),(958,572025878461669447),(965,2064437),(971,98531217857769513719308294),(976,1491011),(977,1117012568181407864),(989,8560329705973257527462),(991,8560329705973257527465),(993,1026940575633997924),(995,138001058799764),(997,77075810226508334890238102),(1003,1116972980930379896),(1007,1474685),(1012,495452588557590569),(1033,76169005104756330836492342),(1043,4095641094161963606038),(1053,463924093772251215),(1054,16643981365),(1055,69827377741886),(1057,69823140833611887920095368),(1059,463918595073040425),(1062,67624126308374),(1063,51682885394454),(1064,722987208006830026910370938884),(1066,1148557009912430812),(1067,60480052568134),(1068,16711581748),(1070,9408965501757622247602),(1071,140754603188444),(1072,1148519072331612310),(1073,9335137994716479037636),(1075,572017632124526614),(1076,9408979025202901713068),(1080,8523251547150365376678),(1081,140204712927452),(1083,30240126828564),(1086,27203708975714514577506348),(1087,31133160660864922755940356),(1088,1139548152262303761),(1089,12349513875),(1090,896315842521899142),(1092,1564720),(1093,8781695141206178586793),(1095,8449437547608159715461),(1097,9335174025161020473470),(1098,9408979025202364457129),(1099,15033368672),(1101,69825498669118),(1102,1148519070989205558),(1107,7932928714643804045462),(1108,127007486173270),(1109,122609976541310),(1110,7583809577),(1111,69826572116009),(1112,1135045109840847052),(1113,8523276336),(1114,69822679760934),(1115,1044961022799585444),(1116,990907380501389460),(1117,572010484829143110),(1118,1652870546503336002),(1119,277332120254960645426268094510),(1120,9150233644884560257060),(1121,90712930852902),(1122,626473526762809314453939830934),(1123,74357498236005667501957255),(1124,4685936918815998140457),(1125,1153060609002799277),(1126,9445881522749001547998),(1127,41786072432646),(1128,76171182117838041390874820),(1129,623994324093810174514053849224),(1130,22542538678277),(1131,130299711848496),(1132,26391030702085),(1133,140204713124081),(1135,68725986951197),(1136,631425591254415637752457429094),(1137,828762948898160788),(1140,9335097462319832735945),(1141,631425893781112969947026628630),(1142,101167352160404),(1143,66498668616648501276983430),(1144,47832447107091),(1146,5192923328738667841960448525492372),(1147,1148555905367113890),(1148,572010484829044791),(1149,16711598134),(1150,30240126844950),(1151,391851654179504150),(1153,16711483432),(1154,60480052420678),(1155,3557007368),(1156,17047691390),(1157,9335083949869669654692),(1158,14026547292),(1159,1787965337157812228),(1160,1080989268317282413),(1161,2751643665),(1162,1237012),(1163,563017029805252677),(1164,9335137994714801275044),(1165,101167352160420),(1166,786460),(1167,65894242622850078675615876),(1169,130300517498972),(1170,217707194990636),(1172,1134986277444886544),(1173,1122324),(1175,136901480063109),(1176,136901480063140),(1177,8892375605650314944687),(1178,1144046262788087982),(1179,572024230469533743),(1180,69825297104947),(1181,68726725247027),(1182,14831853648),(1183,9408965512754617868478),(1184,1148553160883396798),(1186,3691323399),(1187,1220630),(1188,77380144848951916751347888),(1189,9445881516149313994914),(1192,495452589698629654),(1193,1044961022799282309),(1194,3556835333),(1195,3557007382),(1198,55617266207346330241761414),(1199,572010484829044787),(1200,69825498677335),(1201,1126035161940942995),(1203,631419243840446821342454792354),(1206,60480052568102),(1207,9408947493957323702462),(1208,609126650177158998776142250116),(1209,6493974569610130817105),(1210,1148550411634647206),(1212,10773132750418941878293),(1214,69827377872990),(1216,110016824881920224040419396),(1219,1085497268072390852),(1222,572025879736934494),(1223,9445881518900173889726),(1224,828761848916811924),(1226,1085495069048594558),(1227,69827377856604),(1229,127008962584740),(1230,98530332310453589293457414),(1231,572019282331623472),(1234,56631627399206),(1235,69826371084375),(1237,572017629976780822),(1238,8892375604550803497161),(1239,9076870068535266418886),(1240,69827377872958),(1241,12214837302),(1242,16912924726),(1243,16913317990),(1244,1638525),(1245,2064584),(1246,77380661402821421431185430),(1247,1130533264211607716),(1249,101167217918085),(1251,563009333827960868),(1252,62128917282893),(1253,3006759),(1258,77380587534779237883355304),(1259,1787965339640979460),(1260,15053052124237241393218),(1262,495452590638030889),(1263,508963389318750249),(1264,1108007568553853078),(1265,314465485176778215952195371052),(1268,4161200147),(1269,69825498669085),(1271,77078245444448234050519202),(1272,124809335308436),(1273,1144052860663341242),(1276,391851654649405462),(1279,4575053767648745979932),(1280,56631627382820),(1281,6510329933),(1282,1761308),(1284,17047412862),(1287,1139547611097506012),(1288,7895593809403217051689),(1289,69822679752751),(1291,342311506240749574),(1292,508966137896763471),(1293,563012082607079492),(1294,138553766846531),(1295,53881573171255),(1297,563017029805285453),(1298,9408965508355497582782),(1301,69827176046639),(1302,963839046244343894),(1304,1220616),(1305,1116992224665829524),(1306,55528558764037),(1307,1026920227353051177),(1308,69827377741879),(1309,222105577119788),(1313,33853243727977340482371600),(1315,1135026966690889852),(1318,14429896758),(1319,252559716987521837668862312452),(1320,9408979023553701462238),(1321,9445872508950931685538),(1324,8560253110688288637014),(1325,19949416053143705013501956),(1326,1085493417432424617),(1327,1153061699789250623),(1328,30239858483222),(1330,68725987065885),(1332,56631627227183),(1333,59380540940324),(1334,56631426293839),(1335,55531578957860),(1336,633902378359595188227398795426),(1338,1564849),(1339,59380540940356),(1340,819723858168496182),(1341,71939646596753318401589398),(1342,968378385771675814),(1345,8892402627796626940069),(1346,14942434710190102773826),(1347,14610393316863330844738),(1348,140204713124076),(1349,8523595835),(1350,17531416839961858464342022),(1351,56631627014151),(1353,120960709066900),(1354,77078245480477032680317118),(1355,72846340826363998915141768),(1356,140200551743650),(1357,16107888752),(1359,99515802632220),(1361,68726725247067),(1362,5132058759699407531524040141357188),(1363,609136625549358428175966994566),(1365,11275313192),(1366,1153061709319905485),(1369,56631627333679),(1370,140204713058533),(1371,1468220762757849127),(1372,56628540227631),(1373,572017631654699070),(1374,56631426162767),(1375,7248584771),(1377,2271852729299684337513170236153862),(1378,77078097884011393944461510),(1379,1008926177124515936),(1380,563012082606833700),(1381,1035950524204638342),(1382,563012083211083824),(1383,1139536614974398628),(1384,122601385640006),(1386,7342659926432953843847),(1388,62128917282833),(1389,1139548160047939757),(1390,120960977502356),(1391,9445881521099733712991),(1392,8892375604550803300525),(1393,122608365002807),(1394,8560118009301034123397),(1395,572024230469533775),(1396,53332488708183),(1397,68725987041367),(1398,14610258207774461231170),(1400,9445881516150320775343),(1401,99516138307731),(1402,9076883578784056991945),(1403,9408884439714182586569),(1406,125906363785385),(1407,70126147164355531113824388),(1410,13503521126143398363185),(1411,1062977070777835684),(1412,123153825849411),(1414,131398552535110),(1415,572025879736934455),(1416,9076838537839242788999),(1419,508963388110798895),(1420,572025878663061559),(1422,69822679760918),(1425,62129789599785),(1426,1040432131384615062),(1428,70126147096801536703266948),(1429,47833453936695),(1432,7932955736241568268438),(1433,13503584177088541343783),(1434,9335174032860353724600),(1436,8523224525002509721750),(1438,8449626711987856973988),(1440,391858251249369095),(1442,990907379897245829),(1444,572025879736934462),(1445,47832917008437),(1446,7583752239),(1448,10847144917140509089798),(1449,572025878663061566),(1454,3763541157889266212870),(1458,1116993323036344440),(1459,463922444504588329),(1460,616563963369094323335022846103),(1463,77380661434360917910806648),(1469,572013783364001814),(1470,463924093772226582),(1471,508963389318815791),(1472,1085493418036633764),(1473,139104060465372),(1475,27204041026120538698997764),(1476,1112516666678870180),(1477,636378257774015576790543966358),(1480,1135007721545826428),(1482,8560226109437797523465),(1495,119860593524936),(1501,1153058409308151977),(1502,2435208933799886897156),(1503,140202699489480),(1504,9408843893572164190248),(1510,9408884439714383716527),(1516,38387564236863727164506116),(1517,62129789337645),(1518,9408879922918737887377),(1526,124809201172684),(1529,1638453),(1530,1638580),(1536,5838635027),(1541,136352931709024),(1543,11275272232),(1544,279803768650400358007316725764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e2005caad16dd 0x1fb201ac2270c76 0x21e002804d882a 0x80447683e714a5) (w 0x280c5bd8a428137 0x3d403589eb08ee 0xa3c2d6809b019e 0x1fc422682e90f4a)) (q (w 0x1ee43a3855d11b6 0x143f6871d0ee6 0x1114333409b8fc6 0x36417487f111d6) (w 0x13cc20c87a502c6 0x143f68bf50136 0x26e3b987e70fc6 0xba43d2828f06e9))) (q (q (w 0x188c3f887eb089a 0x1f9c3f1809b0c2e 0x26e5fa80050fda 0x26a06ec0050fd9) (w 0xd3c3d24087810e 0x21c26a80990832 0x26e06e83bf0c46 0x37404d88db0fe1)) (q (w 0x2ebc444860c8137 0x88442f843d0882 0x16ac3b987f10fd6 0x40e043809b01ba) (w 0x1e9208ec099010d 0xf9c47a412385d2 0x4964ea87510882 0x474092828f0245)))) (q (q (q (w 0xefc06e809b0206 0x324368410381ba 0xa0c0bd895d125e 0x16ac147824507b6) (w 0x48c3f8411d8132 0x21e04382c9023a 0x21c3b988ad0fd5 0x40c04d87e30c2e)) (q (w 0x143f6841501ba 0x172c16a85fe810f 0x376065888e8137 0x12540f4856b0a55) (w 0x10644988a89098a 0x4762a389ae8207 0x15ea092c15d0395 0x169a09ccabd070a))) (q (q (w 0xa2a0a2c12f0262 0x143a5405f80be 0x5761ce857e828f 0x120c265812d097d) (w 0x113c29b860082d7 0x3d401280f082df 0x4ee09d848a804b 0x5c61228b650515)) (q (w 0x65e15f82b313c5 0x66615f82b31249 0x17c42f785cf0c59 0x6a621883508347) (w 0x63422689611406 0x19b434482d90b86 0x11c25741b18cee 0x11e54780f5008a))))) (q (q (q (q (w 0x296a0dfca6105d9 0x9407a823f008a 0x27a40df827104ea 0x10bc2378116838f) (w 0x213404f8272822f 0x24ec0ed85c70b8a 0xe9c08b89c70bc2 0x1b7428a409f8cf6)) (q (w 0x143c741178cee 0x73626f8afe8397 0x7ae18f869f1249 0x4d453581d90321) (w 0x7be16885fc83b3 0x17820a2c3d30289 0x173c0a24201886a 0x4b400b800c828b))) (q (q (w 0xb444d5400d8262 0x84e2ea864a8413 0x51210ac2211599 0x145c25041458b62) (w 0x22da10cc1310256 0x88e098812b09c2 0x12ea115c3950669 0x127429681310256)) (q (w 0x5160a286ea8497 0x4c409581c30495 0xd6c1ab82128497 0x96e16a80ae8427) (w 0x14375840b0e8d 0x5c00d80110fae 0x12b455b84aa854b 0x4bc13387368557)))) (q (q (q (w 0xb3605d82c38256 0x1d2c27a8aed07f5 0xc1c20586990d2a 0x123c24584350b16) (w 0x9543a38741138e 0x1d9428182cd018a 0x10c45514255854a 0x20ec3058351059b)) (q (w 0xd941be80370796 0x1bbc25085010a5a 0x102c4cd830d0e96 0x6c0e180c5017e) (w 0x4c409580170022 0x70e05d87650e82 0xb66095812f04cd 0x9543a981c30585))) (q (q (w 0xa943a3855d0176 0x27641a4874a8387 0x161c2e2840b074e 0x140421c85e108f2) (w 0xc3416c84a1153e 0x157412584e70d92 0x1d1c3a081310256 0x6c00882a50eca)) (q (w 0xaec3b2412b802e 0x44095871b054a 0x4ae3a980170036 0xacc15f81fb0361) (w 0x88419f82ed159a 0x1b2419d8737146e 0x4ac28184870e82 0x4415287650386)))))) (q (q (q (q (q (w 0x1da2098c0170036 0x1bbc44e8281034a 0x6c3768b25051a 0x69609680170022) (w 0x3440d282bb0e35 0x10c0e982250c86 0x1d0407880f7019e 0x1d940e1812b0a06)) (q (w 0x5c00d8011054a 0x1d1a021c131030e 0x1c42021c043082e 0x104c368412b8582) (w 0x6c00880430e9e 0x102c3684043802e 0x696281833a8263 0x134449289df0ddd))) (q (q (w 0x2fc02588d1121e 0x16142c387c3018a 0x17844e382c504ae 0xbfc2ae842f1276) (w 0x1b5c15a82f905de 0xd64098807f000a 0x1f5c021835f06aa 0x12c50b41b1882e)) (q (w 0x122c1b780bf0b16 0x1b3456481a5138e 0x1b5c17e81b1006e 0x1f5c098807f000a) (w 0xd641af8baf082e 0xda025c04306aa 0x4dc0d2c7c30886 0x1fc209800505fa)))) (q (q (q (w 0xd7c1aa83590262 0x4de20b87d70086 0x4dc02585030349 0x1436b841305fa) (w 0x105c3eb813100fe 0xd541ac835f175e 0x12e12880cd0086 0x3c402380d30c85)) (q (w 0x21f2066c48101ee 0x85c10e81378896 0x8c42b484770862 0x4da0d2c3af15b2) (w 0x11dc0fa84350862 0x4de2b1856908f2 0x233c32180bf0199 0x120453b8047027a))) (q (q (w 0xe941d588430dde 0x1bdc03d82fb05f2 0x1b5c28182b5034a 0xbbc098807f000a) (w 0xd541ac835f175e 0x33602586c90086 0x3342b481d7026d 0x1b5c28182b505de)) (q (w 0xd64098807f000a 0x2b1c021835f06aa 0x2ebc20b84130fae 0x10c1aa835906be) (w 0x1427388d0819b 0x105c06687d70f86 0x1fc17c82ff0aba 0xd641af8baf0262))))) (q (q (q (q (w 0x12c364804306aa 0xd7c20b8bae8097 0x336021835506b2 0x10bc21c8a9f07d9) (w 0x158c39a8658826f 0x3641d2813f04e2 0x286c37683430066 0xa7c0ed85850376)) (q (w 0x271c2de893b0266 0x157446886cd0a06 0x1bdc03d818705f6 0x2b1c17e813715b2) (w 0xbe4025871b0826 0x1fc00286d705fe 0x2ebc06687d70262 0x10c1aa835906be))) (q (q (w 0x19645bf863a827b 0x1a9c0dd813f0dda 0x120409985c70066 0x140c4e385bd14ee) (w 0x139c26e86cd0dde 0x104c5638137027a 0x1b5c0c38baf05fa 0xbe406687d7000a)) (q (w 0xd541ac813100fe 0x12c38d804306be 0x2ebc20984428067 0x10c1aa835906be) (w 0x111c5c340cd8bba 0x11cc0c780f1074e 0x2ec54f83b908f2 0x3342098037158e)))) (q (q (q (w 0x12c38d82fd05de 0x4c403f80330d92 0xd541ac835f175e 0x27c23c40338086) (w 0x140c177804901b2 0x104c56380330d9a 0xd54098807f175e 0x10c1af82f906b2)) (q (w 0x27e122885c8093 0x1b7c04f80490dd9 0x140c2de89970b82 0xbf417f80330d9a) (w 0xce025871b0086 0xcc09b8413158d 0xd7c5d782fd05f2 0x1c6c021835506b2))) (q (q (w 0x105c3d140338096 0x1fc01986d7000a 0xd641af8baf0262 0x2b7a019c04306aa) (w 0x161c1fe40498592 0x169c215801c8097 0x28ca066c4830656 0xaa209ec1bd02a2)) (q (w 0x5c20d2caf307ae 0x1f5c0bf876105b6 0x17542fa417182a2 0x36c5a580c68363) (w 0x2aca0ddc26b0f42 0x30020e1c48109f6 0x242441b41db817a 0x87621a8478842f))))))) (q (q (q (q (q (q (w 0x1cba08ec32b0239 0x1cc4369424b8582 0xa9628c849a84ab 0x20e2161c38916b9) (w 0xb6640080050496 0xeca10bc2171412 0xbce23c8473070a 0x21a17ac45f0c49)) (q (w 0x75453542f7882e 0x9da0eac507133e 0x49213bc5a9131e 0x16d408e4301847e) (w 0xc0e106857c823b 0xc1607585b9080d 0x19c049802b01ed 0x1e6c20581ca8057))) (q (q (w 0x16c4528409390b2 0x4720e5c54b08c6 0x5f42ff411d899a 0xc3e30c8aac82fb) (w 0x83e0398325041d 0x21f205cc0fb0171 0x7ec07dca8b057e 0xc762e185ff12fa)) (q (w 0x71c18fc1d705d9 0x2a4a19ac2d1065f 0x3a4196433b862e 0xcb6103855881d3) (w 0x1204534804714b5 0x4e61c18138868b 0x2554062802710ed 0xa60148306868f)))) (q (q (q (w 0x231a1a4c0050fb1 0x291a194c5b70652 0xdf4296842915ea 0x258c24d814f07da) (w 0xc344cd83d70192 0xca418886d70b6e 0x19021adc4d10906 0x9ee122826304f6)) (q (w 0x9f41b6c2070515 0xcca13ec5b702f6 0x24d4072801d135a 0x1eec261828b073a) (w 0x23dc15385d9002a 0x120c12283d70b4e 0x7140e4801b0b6e 0x714064827a838b))) (q (q (w 0x120c2db83d70552 0x9ee0648266838b 0x9140bd81d1029e 0xcb2154c1c50036) (w 0x97c304849d0a36 0xa2c14385a703a2 0x91405880b504fa 0x1eec1ce81c50036)) (q (w 0x16dc24182a90986 0xe0e0a78266816b 0xe2e47485d10039 0x169c1c589f311dd) (w 0x9f407280b70666 0x2d41c181d1179a 0xaa43dd84c3073a 0x16dc00a801b038a))))) (q (q (q (q (w 0x3205ac2450906 0x36021875f0446 0xf5431282a50031 0x17414582a70b4e) (w 0x74412284bd0666 0x34241893315c2 0x1b4205bc5470b6e 0xa960bf81c582a2)) (q (w 0xaa624f895305f1 0x2dc263817f054a 0x16dc0068483016a 0xbec0a882a8816f) (w 0x120c26184c102fe 0xa962db800d016a 0x544199c0330dc9 0x127a1ccc2a90717))) (q (q (w 0x169c0a7838307c6 0xa2c49a860905c6 0x5fc3dd805d04fa 0x2d412284830732) (w 0x3615285b7001a 0xd6c20981210de1 0x85c375849b0a2e 0x15141948311061a)) (q (w 0xa94297800d016e 0x102c006c0b50906 0x2d40e282a8816f 0x2dc3a380b70906) (w 0x16dc19888c6816b 0x36241800d016a 0x176a021c0430ebd 0xa9c293852305c6)))) (q (q (q (w 0x38417d40b586ae 0xb6c145805d016f 0x7161228151029e 0x3426880051375) (w 0x3426784d10fda 0x9f600684d10fc2 0x4a0e2c1c50941 0xcec020842906fa)) (q (w 0xc4c05a81c48083 0x3945798b31019a 0x22142d3804105f6 0x9f4198832b07a6) (w 0x91424185b7096e 0x10600684cd0086 0xfb422084670bb5 0x2d621583d30626))) (q (q (w 0x10ac05a84650039 0x39457981a5080e 0x9141e985a70082 0x99a05ac5b70906) (w 0x181c19640cd82a2 0x101c2658b310742 0x7162db80ed02fe 0x2d213ec0cb0199)) (q (w 0x71413e81310192 0x120c2db83d30b4e 0x10400684cd048a 0x5ac0bd836c816b) (w 0x10c12285b703a2 0x5ee020800d099a 0x32412281a50706 0x69607084830b6e)))))) (q (q (q (q (q (w 0xe0a0e2c5d712cd 0x39c17c427d848a 0x5ec4f983ed027a 0x9142d381a50086) (w 0x133c26685b70906 0x39c1ac42a5801a 0x1564133828b02a2 0x71415281c9054e)) (q (w 0x3426680430996 0x9142d381a50082 0x99a0e2c5b70906 0x9f40e2817f0716) (w 0x9140d2800d099a 0x1fc22083ec838b 0x5ac0e885550c4a 0x17442e98383000a))) (q (q (w 0x342668043038a 0x9142d380b50082 0x99a0b5c5b70906 0x133c0b5827d02e2) (w 0x16dc12281a5001a 0x5c6160872a82d7 0xbf2079c5b701e5 0x69412280f3019a)) (q (w 0x34266804302d6 0x5ae0a78b3c819b 0x7162ac82e301e5 0x133402182db0199) (w 0x120c189816b001a 0x9140e481c4819b 0x39c0bd41c58086 0xd540bf84cb038a)))) (q (q (q (w 0x10c2db80cd0196 0x694020800d099a 0x120c189816b06a6 0x640d8832c819b) (w 0xb644d887ee82d7 0x6c600287e082f7 0x13443f6417b82f6 0x15440bd800d099e)) (q (w 0x133412282c902d6 0x5fc265852f019a 0x2d402084830b6e 0x914079800d09a2) (w 0xccc065813c8083 0x3426784cd0082 0x53c485400d834a 0x2d6312849a8083))) (q (q (w 0x2d42066c68f0515 0x243a09ec3210466 0x5120b5c3b902b2 0x5c008801b000a) (w 0x26945998856828b 0x514095876482f7 0x9402781ba828b 0x364595833f04ea)) (q (w 0x1614586861482ff 0x284c04741a58b82 0x7ec4be408f960a 0x265402141c5907e) (w 0x86610c80428467 0x1ba111c2230085 0x93c05c406f894a 0x37e30c80de8173))))) (q (q (q (q (w 0x4f2081c6170205 0xb3c0df413d809e 0x5160a282e2837f 0x1e32127c0130665) (w 0x9c213ec7a5001a 0xfea14ec29d0536 0xa9606c86330586 0x25f2153c3890ef9)) (q (w 0x1cb2154c387070a 0x7ec258406f80de 0xa8c4f442c383ee 0x18ec318823f015a) (w 0xbc0ee846b0cb2 0xbe2408a0114ee 0x1cb2056c4a910cd 0x2fc4ff41dd857a))) (q (q (w 0x77433a863d0e62 0x181416582cf0fb2 0xcbc07880f5004a 0x9da0eec0d90fb2) (w 0x183a13bc61d0a8a 0x182151c5d508c2 0x243c31f82d995da 0x9144534313818e)) (q (w 0x18f439883608653 0x55a198c3b90da6 0x3dc033822702de 0x18ec31e87310cf2) (w 0x22cc44d8a1305c2 0xac415e80d501a2 0x2ef20abc2d1066a 0x5be13587a1068e)))) (q (q (q (w 0x1cb40abc33102ad 0x9ac3d0833501aa 0xcd406a81568677 0x2a920abc26b0f42) (w 0x1b6c454801d0032 0x17b42c9859d0ba2 0x27643168479085e 0x1ba41b28b050aba)) (q (w 0x84331866b0cfe 0x1a1c0ad8a4f02da 0x27fc14f876300b6 0x17cc2dd846d0676) (w 0x5bc0eb889b05d2 0x9ac3d0833501aa 0xb444f488b31426 0x802010c4a502ae))) (q (q (w 0x1a1c047887d0a12 0x842e189b10566 0x284c13587a1094a 0x22cc0eb82d11136) (w 0x840ab87248043 0x3c416e80f68043 0xd444ec821c811f 0x5be274844b088e)) (q (w 0x9da0e2c44d0389 0x185210ec4b315c6 0xa7e2ce83cb15a2 0x18ba16ec37d11a1) (w 0x1f7c3ce43358b9e 0x12c2049c78d0126 0xb0c17681f103ea 0x7d62d985f683e3)))))))) (q (q (q (q (q (q (q (w 0x11c2161c02510fd 0x18ea19dc4351446 0x11242844357859e 0x1661cf805886b7) (w 0x245a1b0c3890955 0x324084436d86de 0xe1e06880028213 0x1cf21c5c8d5018d)) (q (w 0x133457040318062 0x243ea439f8906 0xe863e380928013 0x1d32180c2410601) (w 0x299438e43a981b2 0xf2600288308767 0xcca1f1c4650609 0xcca072c0ed01ca))) (q (q (w 0x280c13743f181c2 0xfce00287f684df 0x1fd21fac0050fe5 0xdc40144401800a) (w 0x67a1b8ca6b1402 0x10343d3419f886a 0x108e4b087b6880b 0x1fba02acb6900a9)) (q (w 0x3404984298576 0x2643f0442b882e 0x1034006842b0877 0x1c82215c8fb082e) (w 0x10541df44558582 0x1efc201805488bb 0x180c14180558b46 0x5dc14885ab1716)))) (q (q (q (w 0xa02201c4db0b7e 0xa442d5828300aa 0x18aa02ac4db02ee 0x78c22b445f8876) (w 0x117c4c8826107ce 0x16fc14884150c56 0x168c2cd832d06a6 0x15410389350f7e)) (q (w 0x136c21584170806 0x1440f341e3881a 0x10c0f18ae5036a 0x1efc2d18b3902ee) (w 0x100c02a8207126a 0x78e14884db082e 0x15620b8a7500a9 0x10c02a8ae5016d))) (q (q (w 0x17426d81770522 0x5dc0f1888b14f6 0x15647d84db0522 0x1faa05bc2bf0ced) (w 0x10ec21441e3882e 0x23c0b741e78126 0xa4651b8092840f 0x79e128840d03cd)) (q (w 0x79a196c2b90e3d 0x21c4dd41e7882e 0x24c4818a37082e 0xefc02a842b03ce) (w 0x113453c4055882a 0xd4e52687a683cf 0xd4c25981e70f6d 0x11720f3c05508ba))))) (q (q (q (q (w 0x79e0f3844514f2 0x10ac04382930131 0x105c2d584d5166a 0x10140f387b500aa) (w 0x1fba0f3cbbb0133 0xb9413b43538876 0x1064206835284ef 0x105c04c805509aa)) (q (w 0x15426a827686a7 0x132213bc09908ba 0x48415f82b5031a 0x129404985c30eae) (w 0x10641a986710aba 0x15426a845d0132 0x2640f389028133 0x1fba04cc2771212))) (q (q (w 0x48602a80990c46 0x18e422e844d0765 0x187448484170242 0x9ea02ac0550132) (w 0x111c07e40998492 0x293c02280f481fb 0x2fc06c826b0f42 0x2d2c1678187018a)) (q (w 0x129411d80d904e6 0x15406c80f100aa 0x5bc5a68676808b 0xacc090c26b0f42) (w 0x1ca20f3c2bf00aa 0xdfc0f382498582 0x1fba0f3c0930526 0x22540f38277882e)))) (q (q (q (w 0x242426d80450126 0x9c41808274808b 0x2f720f3c26b0f42 0xafc090427b8646) (w 0x4c48f41218566 0xc8e55587828603 0x93e00e8019049d 0x2422180c0190601)) (q (w 0x10343f0834f043a 0x135422e8055082e 0x15422e812103c6 0x10f45d741e38ce2) (w 0x21c13c85ed098a 0x11448485cf082e 0x242430b867108ba 0x19c44b081e304ee))) (q (q (w 0xba4338404588ba 0x217a02ac45d00aa 0x9dc02a89090c2e 0x1160f18045085e) (w 0x15621e8441049d 0x24a0f1c1ed07f5 0xb2c1ab41ed8526 0x9e62e08922843b)) (q (w 0x2f0209bc1370125 0x270c049429388d2 0xd5e45c841a86a7 0x11ca1bfc6130125) (w 0x50c04943b38862 0x98613080928287 0x24a132c2650125 0x98c04942898512)))))) (q (q (q (q (q (w 0xa3e147809284c7 0x24a133c2670125 0x324049426984d2 0x32e06580928193) (w 0x24a12fc25f0125 0xa3404941498292 0x9161228092851b 0x24a12cc2590125)) (q (w 0x52c0494247848e 0x53e0a780928297 0xa620a8c1510125 0x9440a9429984a2) (w 0x100e48d809282a7 0x24a202c9310125 0x1064049440d91da 0x10a651980928833))) (q (q (w 0x24a215ca9f0125 0x94459443db87b6 0x6f60de80928877 0x24a22bc8e30125) (w 0x2214049445d91de 0x11865a2809288bf 0x24a231c8c50125 0x1664049446f9026)) (q (w 0x11d6592809288e3 0x24a23ecafd0125 0xc44049448b912a 0x6ce0d980928623) (w 0x732081c1030125 0x27c04941cd84a2 0x9464418092813f 0x24a1b3c3670125)))) (q (q (q (w 0xe64049400d801a 0xe0e1c180928733 0x24a06ec0dd0125 0xca404940418082) (w 0x26604c80928653 0x24a084c1090125 0x3843754093873e 0x28ac38240e181ce)) (q (w 0x2b9c2b283c30536 0x170c1b4897d1362 0x185419a8610873f 0x19ec43e43358b5e) (w 0x12362d889e08787 0x5aa05bc2b3016d 0xa420edc1db0faa 0x138424d448f801a))) (q (q (w 0xaa185c30b0a32 0xae1138085075a 0x128a042c1e902a5 0x2c5a0f4c4e70296) (w 0x145c05a42118422 0x1ffa05ac44317da 0x10fc1fa43ad8576 0xbf41da820e887f)) (q (w 0x88c1eb83010876 0x1eca107c4e1061a 0x1c3c1443b867e 0x2ec15d870b0943) (w 0x11e421783d5006e 0x126a258c3a50782 0xa145f688b7010a 0xeec270830d0962))))) (q (q (q (q (w 0xbf409b4085876a 0xa1400c801d148e 0x1c4a142c3b50776 0x10e425044b1800e) (w 0x2b7405d89290962 0x11e42178085050a 0xf041d2830d0446 0x10f45188036810b)) (q (w 0x1fc38085a100d6 0x145c002849b0eea 0x102c270830d010a 0x2161da83bb0782) (w 0x214142c2bb0295 0x1c7c19f87168943 0xdc05d84790872 0xaec146893d0816))) (q (q (w 0x12842518575036e 0x2141a083a509c2 0x15c40f441b7861a 0x3fc0e882b915e2) (w 0x175454c842d0e5a 0x1ffc523844d1072 0x11dc2178445046e 0xeec1d2822308f2)) (q (w 0xc340428a5d076a 0xc02042c40b036e 0x203207fc3d707aa 0x6de20583f508aa) (w 0xeec1da80ff010a 0xf9c13340858826 0x6de20981b68603 0xa8e151856d127d)))) (q (q (q (w 0xd0c02980510515 0x14e02e805e80a3 0x17628d814f0945 0x219c15384a9117d) (w 0x10d4218812711f2 0x1e845a9899705ae 0x17e06c844d04d6 0x102c3ff8a2d132d)) (q (w 0xa2e28b8501036e 0xa2c280855d00bd 0x12a4411405f836e 0xd3c09388f910ce) (w 0xa2c226805f01b2 0x17e0db84e10a2e 0x49c47c80ad0499 0xcb4062844d01b2))) (q (q (w 0xcec18e40ad830e 0x7a40568876849b 0x128c09981b70816 0x2b6270830d00be) (w 0x58c0c98b95095d 0xba43ba87f70517 0x128c23f8133015a 0xc3402f849b130e)) (q (w 0x6dc042840b09c2 0x1a42c7874480bf 0x3640c988f104e6 0xa740f08124815b) (w 0x243c57684350bc2 0xc641ff87550096 0x1e8403180690686 0x3d40b080d904d6))))))) (q (q (q (q (q (q (w 0xa2c41180ad0327 0x6dc04284e1061a 0x1d52056c0d9000a 0xaec063824309fe) (w 0x3c401281690582 0x1e84056877b0f06 0x21406c800504d6 0x208a056c30d09c2)) (q (w 0x3f425382a50402 0x163406c863304e6 0x126c280858b0b0a 0x16342c5847f1682) (w 0x6dc270830d015a 0x13fc31940ad800a 0x36409382730b1e 0x29c42b68614824f))) (q (q (w 0x64c3c282931532 0x146c0ee812701b2 0x2e0445b84a30b36 0x88c05681331712) (w 0x6dc04284e1061a 0x49a056c00500be 0x2b410b897502b6 0x17c04284e1061a)) (q (w 0x49e2ca896e815b 0x1dd44a283310e3d 0x2b4205826b0f42 0x64e2348126815b) (w 0xa8c03f81dd8a96 0x2e0445b84a30b36 0x1ffc54c82851712 0x13841118801156a)))) (q (q (q (w 0x2b452e805f0816 0x88c54c407f861a 0x77418680ad14ba 0x7741518bec83bb) (w 0x16542708b810946 0x2b452e8a990b36 0x208a0eec223061a 0x21dc061828500de)) (q (w 0x7740a581330906 0x30e03f8005015a 0x30e061805f042d 0xa0eec3d5041d) (w 0x25d41428823056e 0x23f40fb829b02b6 0x21dc05f80c51696 0x4cc002826b0f42))) (q (q (w 0x52c11d805f042e 0x30c05684e1116e 0xcb203fc07f01b2 0x2b63c5840b000a) (w 0x156a05fc9610ffd 0x108c3d340c38dea 0x10bc03f81b70816 0x15e40ff80c2818b)) (q (w 0x10bc4cb85010b06 0x18a410b842f017e 0x6442978302817f 0xb6c066815b095a) (w 0x1dd42ca847f01c2 0xfcc24d813302a2 0x2fc28b8919000a 0x88c062800d037a))))) (q (q (q (q (w 0x21420984170816 0x2b402e83e7036e 0x66205fc30d09c2 0x12b4155815f0d3e) (w 0x30e23f81270a5e 0x30c24d8279013d 0x11e42398385088a 0x343ba87ff0fee)) (q (w 0x104c458809e8187 0x2fc55a80ad07ba 0xa8c221409f8a32 0x16cc209809f0b36) (w 0x2ad4111805d05c6 0xc3427080ad017e 0x13fc0d2409f8a32 0x17844db8473088a))) (q (q (w 0x111c28840c5885e 0x11cc15f838506d6 0x1574062842f08f2 0x111427f81f4818b) (w 0x31441184731722 0x126c251847f02a2 0x10bc24380c3013e 0x138402e82e307ba)) (q (w 0x342d98223061a 0x241f381bd0816 0x2fc55a81b7015a 0xa5a04fc417010a) (w 0x11c413382630296 0x27c54c8473088a 0x105c0db842f07ce 0x1384056805d0446)))) (q (q (q (w 0x26d204fc0bf061a 0x1fc20587a7000a 0x2b615c872c80ff 0x14205fc2bb156a) (w 0x257c12b405180a6 0xa02061c3ad0632 0xd0c0d3819d05b6 0x2ec04280b10186)) (q (w 0x85c28b81330816 0x146c0a981b7017e 0x22dc01f830d0936 0x2c611184e100fe) (w 0x2c417d892b0685 0xc3405d80850446 0x2c627088b7007e 0x2c403980c30685))) (q (q (w 0x85c28b851b02a6 0x22dc24d8133007e 0x6dc04284e1061a 0x1ce20580bf0176) (w 0x27c2058b830759 0x54a058c0730926 0xb240678a8301f2 0x17ec2ff884f0a5e)) (q (w 0x95c2c480b1089a 0x2ec03f808509c2 0x85c01f813300e6 0x11da01fc1b7017e) (w 0x3dc13f8a031586 0x2c6226824313d6 0xbfc061c2db00a1 0x8f4058872c818b)))))) (q (q (q (q (q (w 0x1ffc41c8823089a 0x246400482bb0176 0x2fc0398483007e 0x105c205855d061a) (w 0x1fa433b403f836e 0x10d41628351033e 0x1dd415a89970862 0x2445d87ff0fee)) (q (w 0x2b2c1ce89ef042e 0x3c01c83430632 0x145c28d838115ea 0x3fc0ee814d0a02) (w 0xc2c2cb859d0796 0x27c401b88b70936 0x13841868223007e 0x6dc04284170816))) (q (q (w 0xbf201cc07f013e 0xc442cb83d70186 0x21411189f1006e 0xc34270805d013e) (w 0xde03f8039048a 0x18c12f8ad50685 0x39c02880f71712 0x174042822305b6)) (q (w 0x2ec122830d09c2 0x42401c803700fe 0x8da01fc0370072 0x11ec07d4073813e) (w 0x1ab439281c5089a 0x265c2188439086a 0x126c10b85010b86 0xa22058c5950b66)))) (q (q (q (w 0x97c16d80b1122a 0xc34270805d0446 0xdc05d840b001a 0x1fc01c81b70012) (w 0x26039803f082e 0x245c480c5116d 0x91401b80c90196 0x21403f803900ba)) (q (w 0x26270830d0446 0x5c201bc961106d 0xda01cc4170012 0x166c2f7842f156a) (w 0xe441a85170936 0x104c40584e1061a 0x102c20b80090ffa 0x4cc3a185648013))) (q (q (w 0x1cac0318906806f 0x52c04c868a8073 0x2b6201fc78100f2 0x26202ec0f7020e) (w 0x1f5c039c22104da 0x174384807700e2 0x20bc3958063007e 0xe660580390012)) (q (w 0x18ca01fc0bd0625 0x1ff406c81ab0796 0xb0441a405d8816 0x17b403fc72b00f3) (w 0x25c42c985b30c5a 0x3c02e87b3048a 0x104c0048223002a 0xcf41cc400f8632))))) (q (q (q (q (w 0x117c22e89f107ae 0x241868223001e 0x12540d18078801f 0x1ecc11c83a8802b) (w 0x5600a840304c2 0x1e0202ec18f05b1 0x13442738821002a 0x104c20587fd0012)) (q (w 0x235c0d140158e56 0x20bc11088df106a 0x234a03cc72b1016 0xc340f481b306ee) (w 0x1e43c040858012 0x541a183a5010a 0x104c01c8009061a 0x60c134400f801e))) (q (q (w 0x126c02a82dc802b 0x20dc24184d115ee 0x1ecc00a82e91042 0x20bc007830d081a) (w 0xf9c209880b0012 0x102c3fe4015801e 0x234a00ac01500f3 0x139c0f481b306fa)) (q (w 0xc3400780150f02 0xc02007c0390012 0x560a582050b46 0xc941a183b71181) (w 0x1940348c10810b 0x29c574807308f2 0x6bc3fe80850732 0x53c249852d0816)))) (q (q (q (w 0xc3411183010266 0xe43ea8009105e 0x1e04209880b085e 0x22da032c37d002a) (w 0x18b2039c5a304b2 0xe7442387b313de 0xd0a042c3190736 0x6bc2f58085121a)) (q (w 0x1ff403f880b085e 0x120c0a788210816 0x19424d84a30b36 0x24186822300e6) (w 0x1e04209800f0072 0x2f40474039802a 0xf741b3406582d6 0x11cc405844d106e))) (q (q (w 0x102c3fe807f052e 0x202c217800f0922 0x10a401c80150826 0x17200ac3e7002a) (w 0x3c404780d302d6 0x1cac21d828d0f02 0x1ff400787d50176 0x3e004882f0816)) (q (w 0x34c27a816b05b1 0x3c201cc18f0772 0x5640c78039007e 0x102c3fe87d50772) (w 0x1cac3c08009105e 0xe40a582048073 0x54186800f13e2 0x24141fc400f9816))))))))) (q (q (q (q (q (q (q (q (w 0x5622585330636 0xc8a01cc06901ed 0x11241d9403f800a 0x1dd4205877280bb) (w 0x2a3201fcc0f007e 0x1a741554073809e 0x2bc2fe866d0b0a 0x29e2ef849c810b)) (q (w 0x278a057c53d1361 0x26341b4805b05a6 0x170c15f85311692 0x14ec229838c8163) (w 0x11f401f40bf8552 0xf6c1f8837e8187 0x24fc1bd8614818b 0x39e20987e0819b))) (q (q (w 0xd4405b8a2b0ca5 0x1762e1823100ba 0xab207cc14b007d 0x17c3f140fb848e) (w 0x23fa02fc80f0f52 0x1304261831902b6 0x35432140ff81b2 0x41e07880f701a2)) (q (w 0x49e0f7838f0991 0xd4a0a5c5891272 0x8520a9c28d048a 0x5c6159815f896a) (w 0x29da0c1c0050e3d 0x11d20cec50f06da 0x123c01f815301ca 0x143d3415387de)))) (q (q (q (w 0x2bb40328350833f 0x6964df85ee80cb 0x1bc20d3c7390521 0xfbc37781a7081e) (w 0x2a9a0d3c03f0d9a 0x69c26b85b5064e 0x69e19982ff04d6 0x145c27080a710c5)) (q (w 0x29e17f8333034e 0x1b5a0d3c1310dd5 0xbe40d380050256 0x6ae20b8760834f) (w 0x69e36882f9034e 0x1aba0d7c4170da1 0x104439d82990b72 0x1bc41488747014e))) (q (q (w 0x4b409783ef0812 0x29e0d38219007e 0x1bac0a381ab010d 0x1b5c05381a70432) (w 0x84c22c8362814f 0x1bc2096c5a9061e 0x4b436f82e9082a 0x51c3b087590dda)) (q (w 0xccc05381310dd6 0xba436f40a78dae 0x13ac3ac848b0dda 0x137c05a412d8666) (w 0x1bc40968087141e 0x143d18415082e 0x29c1aa835906be 0xbda043c6d70666))))) (q (q (q (q (w 0x255c00f40b5839a 0x2d43ac86ed01b2 0xccc00287a3010e 0xd7c1ac81a705fe) (w 0x7e36b80a706aa 0x7c375840b175d 0x29c1aa835f06b2 0x21e276803e803f)) (q (w 0x1cf2053c0eb01c1 0xbc401840b585e2 0x38602283348063 0x2fa096c597053d) (w 0x120402340bf8636 0x4be275803e808f 0xfa0a3c22d007d 0x139401f41438286))) (q (q (w 0x6ce271803e8357 0xfa0dbc4d3007d 0x136401f41bd89ce 0x73626e803e838b) (w 0xfa0eec229007d 0x1d401f407b80f6 0x5260a4803e80eb 0xfa0f4c28d007d)) (q (w 0x5dc01f417382e6 0x5360a6803e82ef 0xfa0bac175007d 0x6d401f41ed83da) (w 0x6160c38184807f 0xa5a0aac18702a9 0x61c27841b5830e 0x1f60c3807c83eb)))) (q (q (q (w 0x131a0c3c0f9093d 0x1ec54b41ff82ee 0x6bc3eb4087810e 0x8062d78ac4835f) (w 0x80437781c30785 0xfb420d809f0d9a 0x112c22382c10856 0xacc15f847308f2)) (q (w 0xbec17f833305de 0x69c00f82fd026e 0x27e3eb86f107de 0x7fa0c3c1b3030d) (w 0xbec26041b38b6e 0xbfc19985450466 0xaec00f41ff8dbe 0xccc0e281fe8403))) (q (q (w 0x2ce2d480b283ff 0xd2102c5af03fd 0x7e40a540359456 0x52e1388275047e) (w 0x1baa0fcc2050dbd 0xbea102c13102ca 0x1bb40f481b30722 0x71410082ff040a)) (q (w 0x11aa0d9c1f90666 0x9c07b40b5816a 0x233a013c20112f2 0x40138a0106e2) (w 0x19f432e8691016a 0x1a9c10082ef0d4a 0x2fc2e1819d0902 0x1bac00f81b30dde)))))) (q (q (q (q (q (w 0x36415040278262 0x14f41fd883f0486 0xf344d384510b22 0x8042e186a7004e) (w 0x7c0d986ef0902 0x169a013c1310dd6 0x3c417e80bb0742 0x16cc4308391019e)) (q (w 0x2d610082ff03d2 0x36407e84130de1 0x164411c80b50dda 0x1bac00f85c5079a) (w 0xb0a05ac6d10262 0x163c1208633033a 0x9c36f80b50b12 0x7c0d986ef0902))) (q (q (w 0x7e609886eb01b2 0xcfc1188031005d 0x21c20986f70de2 0x69c17783190636) (w 0x2d419986d10402 0x5a424080270dbe 0x3640fc827302ce 0x1bac00f81b30dde)) (q (w 0x22f40bd402f8262 0x12c1ff838f033a 0xbbc06c802f12a2 0x9c36f80b50066) (w 0x7c0d986ef0902 0x27a017c1310dd6 0x1bb40f483910826 0x1b4401386df005e)))) (q (q (q (w 0x1bac0d785bb0402 0x4ac04f40278262 0x7c2dd82010826 0x1b7c0d781310dd6) (w 0x90c339402f8da2 0x67435289e3079a 0x19d42e18481017e 0x9fc0be40318382)) (q (w 0xc420986f1089a 0xacc15f86770dd2 0xcc17786d10eae 0x9c09886eb0402) (w 0x1b34017801f0b86 0x2d9c52f8274805f 0xc606c816313ba 0x16bc07f84d70da1))) (q (q (w 0xccc01886ef0a8a 0x4c4375802705fe 0x6d41c8809e8063 0x80419980310c42) (w 0x4c437581af0b76 0x52a018c26b004e 0x170c16881ef057e 0xc436f81ad0097)) (q (w 0xcc013802f01b2 0x1b3409886eb003e 0x7c00486d0803f 0x1d4052401f8666) (w 0x382013c081028e 0x5e2017c2e70aa6 0xa0414382c90b46 0x16dc0bb8113019e))))) (q (q (q (q (w 0x120c0a689528063 0x3e422b4033836e 0x5dc0e2803e810f 0xff41c483fa807f) (w 0x296064801e813f 0x2ca05ac12f1669 0xb4c05740b3825e 0x3fe1ca815c815f)) (q (w 0x3fe07f8949080d 0x44e0e28173045d 0x7400c8013003d 0x660a184028027) (w 0x7a40ba80ed0651 0x660f48018803b 0x215a076c1d709f9 0xdcc08b887d0712))) (q (q (w 0x1854297856309f2 0x1e8416482cb059e 0x4ae20f844504d6 0x1d6a097c2b7070d) (w 0xd4c07241318842 0x9140f480190f96 0x41c011810a81cb 0x8e4001402381ee)) (q (w 0x2ec05e80c104ce 0x2d3415e82b10046 0x6e416781c68007 0x3640b4802384a6) (w 0xe9c22584768183 0x41e24c818f01de 0x15942b1820d12e5 0x2240ee820a8217)))) (q (q (q (w 0x2262a9817305ce 0x15920a5c2030309 0x14bc36a8b230aee 0xaf4164821d144a) (w 0x14520a6c22105da 0xb1c0e186850db2 0x15941b581e113fe 0xa6c512852f0ace)) (q (w 0x57611082ed0592 0x27220b3c24707b1 0x8544284173886a 0x2dc46c81fb03ee) (w 0x5bc10382bf0cbe 0x1ac20b7c22105da 0xe9c1d589d916ba 0x15e02b814a82f3))) (q (q (w 0x52e03488d90ecd 0xce43aa85e90641 0x8840b18161024a 0xafc51d86a10596) (w 0x23c41cb8194824b 0x52c15f8a3b024a 0xafc0a581e70442 0x9ca092c0d90442)) (q (w 0x1ed2054c2410152 0x4bc078416185ca 0xd1c1ae823b1572 0x1f9c55c82b7055e) (w 0x1e843d2812f8476 0x11dc095847882f7 0x109c07c80028257 0x10cc24084730fca))))))) (q (q (q (q (q (q (w 0x4ac1d380ef0556 0x1c740c782e10d42 0xb2416786150a5e 0x22042ee85b107de) (w 0x1f92001c7eb0b9e 0x2a641b78adb14ee 0x14bc2998a250d9e 0x107c0d185010ac6)) (q (w 0x16ec23b8479085e 0x173c02183ef0be6 0x1074077412b8fd6 0x1fac1ce871d049e) (w 0x2b6c1f28040832b 0x2b3c0ca8a251532 0x12ac3f2847f01f2 0xe9c1d5856110ae))) (q (q (w 0x33c20383190256 0xc176831f038e 0xf4c2d887eb0fce 0x5ec2e787a10086) (w 0x119c2dd862f0f4a 0x33c0e340418fc6 0xc1ce831f091a 0x1e842d88557119a)) (q (w 0x17cc3d288ab0fce 0x1e843d2812f1376 0xe20587e30082 0xc0218bf301c9) (w 0x10f400940038816 0xc3c0e5834b0083 0x4400b801e8087 0x102400140118036)))) (q (q (q (w 0x5e2058bf28007 0x2e404c814303a1 0x28a00dc0110192 0x1bfa013c027021a) (w 0x9c3f587e31102 0x93c1e281e5085a 0xc5401e803b06f2 0x6c0ff803308c2)) (q (w 0x16ec0178b110346 0x102c1e985b10be6 0x1542e780170006 0x9e20589ba8037) (w 0x51c050401b8036 0x7fc1e380750102 0x44454c80e30746 0x15442f980e9021e))) (q (q (w 0x442d8832b080e 0xf4c00d855101c2 0xe20480030816 0xe0018043004d) (w 0xa4438e84870299 0x1fbc2e780430fd6 0x5c00183ef0f4a 0xa6c15e86548037)) (q (w 0x88417689df02ba 0x54c3f5847f0fce 0x1fbc2e786c106ce 0xf4c2f9801b04d6) (w 0x102c00880170006 0x102c3f140038d7e 0x119c2048003002f 0xacc02e80348007))))) (q (q (q (q (w 0x9e23282f48037 0x1fb2017c3ab10f9 0x15c59840338816 0xd602c83050b4a) (w 0xb8a01dc01103a1 0x44231403d8022 0x15600882da8087 0x2a6202bc0110205)) (q (w 0x444a540758022 0x3ac01a81188023 0x2660b586a88103 0x2a050c4130fd9) (w 0x105c41e400b8c32 0x243c16c40b997e6 0x63c06b80d309ea 0x38e1db801281c3))) (q (q (w 0x1f9a072c26f08e5 0x75c5ed4103882e 0x14dc22785fa821f 0x4661f988228223) (w 0x12b2095c1830e59 0x2b2039c4ab00e6 0x1441c40ad800a 0x209400187f6825f)) (q (w 0x1e9c00187b6828f 0x20e400187fe829b 0x1b8c543817c82a7 0x5ee001872e82bb) (w 0x5f63f98003101d 0x20320bdc17b0e3d 0x67c3da4183800a 0x1062208040832b)))) (q (q (q (w 0x1c7a0cfc40f0e41 0x20ca0d3c2b9140a 0x64a0d6c7fb0006 0x69a0c9caf70aa2) (w 0x29f2056c0b9015a 0xef407140b980aa 0x18042c2836081c7 0x21616881ef010a)) (q (w 0x1fc2056c2bb0159 0x2c1a0d3c7e10006 0x10d40d441af837a 0x112c09c84768353) (w 0xfe406b83208273 0xd3422883cd052a 0x6ce160817a81af 0x59a0dbc40b0ffd))) (q (q (w 0x61c312803b015a 0x120c049811d0226 0x1fba049c0ad0b6a 0x4144ff4113836e) (w 0x2b416881570042 0x7a40c080e4820b 0x14c400a8375134e 0x4643f780091062)) (q (w 0x11341748195001a 0x2b408983ef0fb2 0x218406e8b90802b 0x1fba08ec0ad048a) (w 0x166c02441678012 0x22dc0dd80e51712 0x30407e830d037a 0x2df407887ef004a)))))) (q (q (q (q (q (w 0x5441c87d902d2 0x11b42dd81670c5e 0x2b407c811301b2 0x4644cd841a8093) (w 0x11b42dd80f90092 0x126056811307de 0x27fc08a817901d9 0x3f40838133059e)) (q (w 0xbb414e8025128a 0x6d407880bb04d2 0x9ac06c80490442 0x20c408987d90b76) (w 0x11ba024c0ad02ce 0x5440c88b9102b6 0x382076c0ad0266 0x3c407b812b00d2))) (q (q (w 0x88407682670176 0x654122811d03d2 0x20e40b388310092 0x1f6408983ef002a) (w 0x13c5ec4015815a 0x82459589e904ea 0x8840a580d905a2 0x203420987ee8093)) (q (w 0x55c38e4015802a 0x69c076c7e301c3 0x54204840b000a 0x7cc08287288227) (w 0xb4401082ed063e 0x21c06e80a4820b 0x2b412281e9003a 0x21e20581130f4a)))) (q (q (q (w 0x158a052c1570209 0x33429784ab092e 0x894380807500f6 0x143fd80a51002) (w 0x166c23f84130fe6 0x22dc28085250a46 0x6f40d78b8914b2 0x121c0d88009061a)) (q (w 0x54002808701f2 0x2b406140a5815a 0x2940618194819b 0x47a043c0ad010e) (w 0x6140fe80830146 0xd4029822b00fa 0xc5c01383050102 0x15407585b907a6))) (q (q (w 0x9e05682450172 0x40407f85e512c5 0x46c0e481fd08fe 0xc6402c8185095e) (w 0xf8c23280e9074a 0x10bc21e804108f2 0x2e40ad80271526 0x16e41e9838300aa)) (q (w 0x2b40758517048a 0x53c12f8042804f 0xfa41f381a50bde 0x1f8c28b80eb004e) (w 0x9f420487a50fce 0x5404381130816 0x43c08b4027815a 0x2c8c3ab899f0756))))) (q (q (q (q (w 0xd6298822100b6 0x1f8c3f380270fd6 0x102c0d3840904fa 0x5400284870226) (w 0x52013c0ad010e 0x10e01380090362 0x10c00288af0ff5 0x14e00a8027010e)) (q (w 0x121c00680350231 0x9c04380430ff6 0xd60568015000a 0x9c01a80530329) (w 0x1ef41108a10806b 0x10c3fd8053800a 0x9c00a8005010e 0x11fc01b819080b3))) (q (q (w 0x19544ef81f70a6a 0xc3438f82bd006f 0x884176829b0362 0x6540068119000a) (w 0x10c3fd803500b2 0x9c00a8005010e 0x104c0d84035815a 0x1401380350fe6)) (q (w 0x3c3f64015802a 0x560568015001f 0x48c3f1402784ee 0x19c420b80cd006b) (w 0xd2021c015082a 0x2431184df0832 0x1faa02cc0ad082a 0x23ec147841706ea)))) (q (q (q (w 0x40c05688c9089a 0x16420a83bf008a 0x9c00a86710086 0x2455a87f08087) (w 0x6ac20b889280b3 0x215203ec0ad03da 0x18345df80410a46 0x16a445682c90726)) (q (w 0x105c3f887eb0c2e 0x9c021807d00b2 0xafc00d4015802a 0x1f9c23d82d105da) (w 0x69c3f180930b86 0x9ac3d080090fc2 0x2a6c3fd4027802a 0xd6a013c0270087))) (q (q (w 0x170c3f1839f0222 0x6bc280839e80b3 0x263416a82d700b2 0x1e8400a8b490a62) (w 0x16605680f904d6 0x1f620580210fc5 0x1f43f081bd14b1 0x9c07c848700b2)) (q (w 0x6cc00a4027815a 0x6c1764027804e 0x1e8416882bf0d0e 0x202200dc5c304d6) (w 0x9ac2f98b1900be 0x2438e4059802a 0x6f45c489bc80bf 0x1fac419862f061a)))))))) (q (q (q (q (q (q (w 0x4f4253859100be 0x90c3aa809f088a 0x31c12083cf11e2 0x3d4012817f0c0a) (w 0x1e842ee82c101e2 0x36400a80f904d6 0x166056802700b2 0x16401381210029)) (q (w 0x2014060872080b3 0x3e413587a11336 0x16401387e3015a 0x177400489ba804f) (w 0xafc33a4059802a 0x6fc05e86050c7a 0x3c407a80250566 0x104c4dc801480bf))) (q (q (w 0x9e056800f004e 0x1d5c15982a703d5 0xafc0d387e70c92 0x49c51c407d928a) (w 0x69c2e187570566 0x2403e84a5057e 0x1f600a8249002a 0x88416088b302f5)) (q (w 0x1f6013801500fa 0x23c43aa809f1339 0x1e8434f890f079e 0xafc49280d904d6) (w 0x6fc159802502b2 0x1f400a808181b2 0x67c38e4027804e 0x20e056838a80fb)))) (q (q (q (w 0x9e0568027001d 0x21e01389b30029 0x2a1203ec07d0e3d 0x1f404a898d02e6) (w 0xbb438c817b0e4a 0x10c11082c1057e 0x164056800d002a 0x5ba021c087019a)) (q (w 0x2412482c10e32 0x97405680151372 0xc3401b400980b2 0x1c7439282b30162) (w 0x88416082ed0e32 0x33400682bf0012 0x9c04380ad002a 0x26056800f0086))) (q (q (w 0x22006c0b70351 0x2600a89b9082e 0x3e0388077003d 0x99200ac0ad04c1) (w 0x2b41314027815a 0x10e0568266806f 0x32202cc0ad04d1 0x2b40654071815a)) (q (w 0x1f6056813e80ef 0x100a043c0ad0489 0x2b42024093815a 0x2e6056840c814b) (w 0x19ba060c0ad0741 0x2b415040c3815a 0x32e05689fe8193 0x1af2063c0ad018d))))) (q (q (q (q (w 0x2b414840cd815a 0x3a605683da81bb 0x11ba075c0ad06a5 0x2b402b40f9815a) (w 0x3fe056813680af 0xd9a080c0ad04a1 0x2b40844103815a 0x426056828e820b)) (q (w 0x312087c0ad03d9 0x2b407d40c5815a 0x446056814881f7 0x50a089c0ad03d1) (w 0x2b400c4115815a 0x76056801c8033 0x3da056c0ad02dd 0x19e40ef822700ce))) (q (q (w 0x249431d80d513ae 0x284c0eb82b1038e 0x382033c2d11166 0x1a02070ca4d0816) (w 0x19e4327863f0056 0x3741e886ab084a 0x272c582402b8012 0xac50f848102da)) (q (w 0x1d8c12d809b031a 0x3540eb80cb0b96 0xcbc4f48a131136 0xb4400d82ed00ce) (w 0x37407087a70fea 0x1fca00dc0090f42 0x6e00d802b802e 0x19e08080eb003d)))) (q (q (q (w 0x1c60388077003d 0x76089801d0172 0x9a04dc00901ba 0x19a013c0770222) (w 0x6402a828102ea 0x29c065c113010e 0x29e06e8113004e 0xac004801b010e)) (q (w 0x14c410d80848037 0xb440108b4d05da 0x2934004802181ba 0x1ff2042c0330036) (w 0x6c04287a70042 0x5a00dc02b0012 0x1fca00bc01b0136 0x6c0438017014e))) (q (q (w 0x44402c40178012 0x6e080801f00ee 0xba400bc671002d 0x70c16f812a8043) (w 0xd241f780051032 0xc408c40858012 0xfbc0ca8113010a 0x5d400d4031889a)) (q (w 0x2d94065401b8226 0x1ecc0898087004e 0xc600b80210062 0x11dc02e84311485) (w 0xcec584818d12c2 0x1762e18017089a 0x105c01a40858062 0x43c13b80b50b5a)))))) (q (q (q (q (q (w 0x1541414035802e 0x21c2d6801b0032 0x43c01a87b100ab 0x1c8a01ac0850042) (w 0x17401a408594ca 0x12a40ec80c8806b 0x226c4d3813107f2 0x26e240844d079a)) (q (w 0x266501809901c9 0x574264869b121d 0x2642e489a70136 0x2a2c13f89611406) (w 0x1f643ab81590486 0x26e004844d1032 0x76c15e82b10281 0x26c053c0050e56))) (q (q (w 0xd400b82e9002e 0x42405c409b80ba 0x232c0aa80a4816b 0x1e9405a807707ce) (w 0x1fbc3f580090c46 0x26c01a841701da 0x6543d9403580ba 0x26e1e4882e80bb)) (q (w 0x206202cc11500b1 0x29600488170802 0x26434e808b01ad 0x28d4121827f0c6a) (w 0xfbc05287d902b2 0xc4053844d0442 0x932018c017006a 0x21204ccae7059a)))) (q (q (q (w 0x262042c009089a 0x170c2ee844d143a 0x5c04280090a06 0x1e92018c031006a) (w 0x84087841700aa 0xb2406240558062 0x1e9405a82ed00ee 0x8402a84170442)) (q (w 0x8601880350aba 0x8400b8183112d 0x27e4413804a802f 0xc606c82d10412) (w 0x5e0108455002d 0xf3c3aa809f0641 0xe2010c15901a6 0x102400b40358106))) (q (q (w 0x12e00487f50073 0x12c1f784150149 0x2439182c1002e 0xe407380168097) (w 0x18c106803e8073 0xa1c06780f505da 0x16dc0bb82830592 0x59201fc0870226)) (q (w 0x2cac2548119038a 0x36416889ab04ea 0xe202ac3ef032a 0x1de4d980318062) (w 0x216089803900aa 0x1a5c07b813306e1 0x11c17081df0126 0x464037804b0386))))) (q (q (q (q (w 0xfbc1a48055007e 0x30c2c840558072 0x278c49283cd0486 0xb04037c71910fa) (w 0x12040ce80af017e 0xacc2e182bf0062 0xfc046804b0072 0x21402a801700ee)) (q (w 0x1560508016807f 0x30041a2403f807e 0x4ac1dc82b103be 0xd241f7831f05da) (w 0x66c04a407782b2 0x1dc09582bd0772 0x1d5c0ac834907de 0x18f203bc0390096))) (q (q (w 0xee417086a10042 0xd241f780770256 0x1de01c875702b2 0x12040ce80bf00dd) (w 0x12e01c85c30096 0x1a8c0108035121d 0x56433b892508b6 0xb0402587190043)) (q (w 0xe415f87570566 0x15401f80770062 0x26a018c017082a 0xc401c80358492) (w 0x19a018c017082a 0xfe084808701d2 0x70c0ea805b00e5 0x12e01885310902)))) (w 0xa1c0678947006d 0x1562db8177006f 0x19e31d865900f9 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114521721),(2,16979533911),(3,2751627281),(4,229),(5,9408979024653212639352),(6,4612122918723768565806),(7,110510717673609),(8,1153061708514320556),(9,14631420108),(10,12349489316),(11,1835135),(12,12282339368),(13,12282290216),(14,14429904936),(15,9798992004),(16,2069021201088722128584055367999516),(17,297267813922553862),(18,180229),(19,101167016222760),(20,178125984538633),(21,15033172054),(23,2292152472784079786865525914976300),(24,1040496),(25,16644759672),(26,136355548889175),(27,1107986675685277862),(28,1040470),(29,12483674284),(30,140200551833772),(31,16711663799),(32,16980353230),(33,11946721428),(34,2040039),(35,6913040391),(36,572019280921944105),(37,572013784303321128),(38,15101132920),(40,4990047229548098434626918186107015),(41,9335016338145327636521),(42,1040432681274720296),(43,140204713124023),(44,101166680801320),(45,8523726907),(46,1117010367546884150),(47,4612077867882544078870),(48,15053052124237509705757),(50,1967628967365717279495652907491357),(51,2140029502325107499012),(56,1220742),(58,17114325164),(59,69827310854185),(60,136352931709014),(61,110510650499112),(63,16913465464),(64,68725315657769),(65,19948788827807605978185734),(67,1499315),(68,1148544910317723688),(69,572019281995980887),(71,1842020080779862036),(72,668511197038682439720064057350),(73,12349530276),(75,4685981958110806786071),(77,1117024657305632855),(78,222108932562973),(79,47834259382294),(80,16644841592),(82,136353804157028),(84,30239120072723),(86,4612194978517433729065),(88,4686036006804967317570),(89,1148554810351878184),(91,27448549422),(92,12349530260),(96,16845832340),(99,2435096330065307287556),(102,2435096331165020241924),(109,47832917008403),(110,125350835830825),(111,1148557009375469751),(113,119860794826897),(115,15101247574),(119,34155475169369098711130141),(121,1040435979809603719),(124,9297906693159586332726),(125,137451705688218),(126,53332421566486),(127,7748515290160644759645),(129,1148557008368713911),(130,138548465418364),(131,4169401057655399047197),(133,48362382970945264964976748),(135,16711622696),(137,12416639016),(138,11611185192),(140,1035945570361876582),(144,563012082338553911),(146,4612194973018466213929),(148,131957302001805),(149,117656066662428),(150,9408911450314413629510),(151,1143983582907146327),(156,56631359103055),(157,486444291670253573),(158,3763487110844574400551),(162,1148522920622260345),(163,1035897191648772182),(166,819724409534857270),(169,1134976383652405334),(172,5838807047),(175,2555893129225812748660907943755817),(176,1148556456263385142),(180,56630687752199),(181,14647106643979600633874),(184,311998673001197845295252471849),(186,100616522227752),(187,127005875298344),(188,2292164854300424906927846253969412),(189,69277353426972),(190,1008875593884500054),(191,47832917008412),(193,1008874494372872279),(196,4685981960860659916841),(199,62128917159965),(201,9408884439712907468990),(202,963870384137904182),(203,38388006886672702141644846),(204,26576134190),(208,8560329651539981877303),(209,9335169525961855860956),(211,109959619485782),(212,15053106167432971141186),(214,1080933187922559062),(216,139102583849081),(217,69277622149206),(223,3691372566),(225,6913040431),(230,128108608430120),(231,1967628966458690864378656904822828),(233,59380405968901),(239,297262866120220678),(241,252566065176379990021716885508),(248,6912786479),(250,9150666052579048063017),(260,69826370789398),(264,508963388110790697),(267,2080894),(280,68725986926609),(282,279807395833728110513388732462),(293,17046683773),(297,297262866120228870),(298,2435217938251100889094),(317,1148544912465666193),(330,69825095983126),(341,12027772588649064611918),(377,12396716474023572766736),(387,178125984538628),(411,1035945575865442438),(415,5838921748),(420,68177841807427),(421,140204713058524),(427,74961665948361610571128980),(438,68727664648261),(440,1459222910895161353),(476,2751700997),(496,508950742586228783),(501,508963389520404559),(506,1139533865389334624),(543,1139532216121892960),(554,15033409632),(578,15436906723),(588,53332421566493),(604,14942254549158953459733),(631,55528357437448),(634,1842020080779714564),(637,56631426015279),(673,38085258954455229361668140),(770,47832446869511),(793,47834259308599),(795,30829748429675369062522886),(798,1823994134176776196),(799,1842008532686258180),(803,3252489),(806,3318031),(810,4648863265240792809516),(826,222105241501740),(827,224854020571180),(829,68726255394893),(848,3318087),(851,6778798125),(859,140204713058477),(873,222105040134173),(903,6567788570250572120092),(915,906210194052786850746367066150),(920,1823994134915096582),(930,252569087675446006927650267140),(938,5839044627),(939,8523210793),(971,98531217857769513719308294),(976,1491011),(1055,69827377741886),(1071,140754603188444),(1076,9408979025202901713068),(1080,8523251547150365376678),(1081,140204712927452),(1086,27203708975714514577506348),(1088,1139548152262303761),(1092,1564720),(1110,7583809577),(1114,69822679760934),(1121,90712930852902),(1132,26391030702085),(1135,68725986951197),(1136,631425591254415637752457429094),(1141,631425893781112969947026628630),(1144,47832447107091),(1160,1080989268317282413),(1161,2751643665),(1166,786460),(1179,572024230469533743),(1184,1148553160883396798),(1201,1126035161940942995),(1206,60480052568102),(1216,110016824881920224040419396),(1227,69827377856604),(1240,69827377872958),(1241,12214837302),(1242,16912924726),(1244,1638525),(1245,2064584),(1260,15053052124237241393218),(1265,314465485176778215952195371052),(1292,508966137896763471),(1294,138553766846531),(1306,55528558764037),(1319,252559716987521837668862312452),(1330,68725987065885),(1333,59380540940324),(1334,56631426293839),(1335,55531578957860),(1354,77078245480477032680317118),(1373,572017631654699070),(1375,7248584771),(1380,563012082606833700),(1381,1035950524204638342),(1382,563012083211083824),(1395,572024230469533775),(1397,68725987041367),(1398,14610258207774461231170),(1415,572025879736934455),(1422,69822679760918),(1429,47833453936695),(1446,7583752239),(1454,3763541157889266212870),(1470,463924093772226582),(1480,1135007721545826428),(1541,136352931709024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2737702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xe410482d1012d 0x622037c0310a62 0xfac045805b046a 0x2941a481c30096) (w 0x1bc01885310b76 0x2aea025c03907de 0x16e01c80310a6e 0x18dc52782350275)) (q (w 0x13c29c858d047e 0xa541048b1d04ea 0x12c1a480d91656 0x294018805b01b6) (w 0xb442dd803907de 0x12601880390092 0x654043811300a9 0xfbc02581190092))) (q (q (w 0x22d2024c0770072 0x19c2c680010c6e 0x278c1b68a6f0912 0x20fc15982bf0a72) (w 0xe428189971362 0x1240188b0f0b86 0x7343f2404b85a2 0xe402588110342)) (q (w 0xb440248031161e 0xc416888ad0012 0x1242ee87a1136a 0x13e16087228097) (w 0x24202ac0090092 0xc1c0148001005a 0x20fc17585690762 0x65c34c86bb0c9a)))) (q (q (q (w 0x2b2453780b70cea 0xafc159801708da 0x12428185c3126e 0x24a000c0310072) (w 0x2afc57380010266 0x44c02a8503132e 0x12c02485c30062 0x287405880208003)) (q (w 0xafc16082b30eae 0xc4025826b0002 0x2402485dd0072 0x5c20a80a08003) (w 0x2402740018002 0x205c40d8003014a 0x25b200bc0010012 0x69a010c0010e4e))) (q (q (w 0xb600080298816 0x1adc00880410695 0x157c0e940118c32 0x18f423c82ab01ee) (w 0x34421986a10e62 0x94c0c780ef013a 0x29b402381c30e3e 0x200400881ad0902)) (q (w 0x534000802d07ea 0xb407380010f42 0x1cb2016c00102a6 0x70c06c80f103be) (w 0xfbc02e8169000a 0xb600b87a1005a 0xb4018c0330ff9 0x400888368067))))) (q (q (q (q (w 0x11e016872a8073 0x11c04e8731067d 0xe404d87a102d2 0xcc01687b3106a) (w 0xce00081b3005b 0xce01987ed00f2 0x3423982bf039d 0xacc0e18a6d0462)) (q (w 0x191c0cc40398902 0x3d4012803900da 0xe60b480d90386 0x1e8401c82c11239) (w 0xcc00b802d1366 0x7c0608962802f 0x16cc01e8282803f 0x21c40080190036))) (q (q (w 0x41200cc0010226 0x21c14380b902ea 0x441c85b30226 0x7400c80051722) (w 0x5c0438113004e 0x6e038801e8033 0x6a00ec0010495 0x5d401b401b8b66)) (q (w 0x742d9801b8036 0x129424280270032 0x2400b8113010e 0x21c013801a8033) (w 0x20dc00dc5b30226 0x129424280170032 0x200200bc0090002 0x1cba00cc0010052)))) (q (q (q (w 0x20e406c805f0002 0x1edc00c8001000a 0x5ea00cc0010f42 0x276450c401d8002) (w 0x43407d401f81de 0x83401d80750146 0x4c08585650a52 0xd3420e854301c6)) (q (w 0xac433b8061003e 0x4a428085cf057a 0x68c00480010022 0x1ec13d80890082) (w 0x63c5a688810e02 0x54c2e78011035a 0xc236801d0582 0x760008017028e))) (q (q (w 0xb040a9843f10e5 0x1e8400e817d02f6 0x400c80030f4e 0x4f200ec001034e) (w 0xf3c3aa88f1013e 0x940bf8605018e 0x1e8406c80f101ea 0x163c0f18632803f)) (q (w 0x2f43028a4f04e6 0x3c407a81bf004a 0x7e3d080d9003e 0x5c00f89b300b9) (w 0x6600c801d0006 0x4403f401d8062 0x400c8837003f 0x11dc1d380ee804f)))))) (q (q (q (q (q (w 0x3ba014c4370932 0x126421b80290896 0xb6083872a8053 0x1ecc00e8027105e) (w 0x6460580190f42 0x209200cc0190fda 0x2400084850036 0x7600082168037)) (q (w 0x740a281150029 0x5c00d817710e2 0x5600c8113010e 0x20840bb82e510e1) (w 0x21c0898015106e 0x5600080170032 0x43c059805910d1 0x105c00a40178012))) (q (q (w 0x5a00cc0010fe2 0x1fbc30b885f07ce 0x5e00a8019082e 0x5c00a84171371) (w 0x10c0fb88c2802b 0x20406e40178caa 0x2bb200cc009002a 0x5ac53288df0cf6)) (q (w 0x20da013c0bd0037 0x644704031882e 0x2a418c815b02c6 0x56401280c70eaa) (w 0x5406e80d901e2 0x236406640338012 0x540038913043e 0xcc0ac8254800f)))) (q (q (q (w 0x5406e80d901e2 0x37400287a10012 0xce0048015003a 0x19ec1c2844700c9) (w 0x17438b88df14ca 0x1e8406e80330f56 0x5400e80030b76 0x12e407840338012)) (q (w 0x5406c80378da6 0xcc3d487f30e42 0xce00e80030f42 0x1ec40d680190135) (w 0x42dd80331012 0x5400480dc8033 0x7420b801e8067 0x5a40118728803f))) (q (q (w 0x1ec402280d9103e 0x1e84019801f105e 0x105c405401f8032 0x6600c801f0047) (w 0x18f41fb81f10ce9 0x6a403484730566 0x4e4041808f01ee 0x37406982bf02b2)) (q (w 0x11e200fc009002a 0x21f40d480338cf6 0x70c2c885c70cee 0xca01cc2bf0902) (w 0xce01c8b5d086a 0x1e5a010c1c30041 0x2bb418384771302 0x25040c9801306ca))))) (q (q (q (q (w 0x84411854509ae 0x1a8c36e86e902b6 0x3e40b581610d32 0x16cc06780d309ea) (w 0x3741dc826b02b2 0x542dd8003014a 0xdc201cc0090002 0x8600a80210316)) (q (w 0xd5c1b2842f05e5 0x9ec1e589410026 0x8441187450a8a 0x1b9c35a869902c2) (w 0x1cc4385816b0c7e 0x3d448980bb017a 0x2941dc803901e2 0x16ec2d9826b0e5a))) (q (q (w 0x140ac801d0006 0x2400a801901ba 0x3fc18c812c8043 0xd9418482f30686) (w 0x1aec03189410026 0x151426b80f304f6 0x20c392808f01ee 0x34c387815b003e)) (q (w 0x16cc043826b019e 0x1bcc1e0801d05ca 0x3741608159000e 0x1e0048001002a) (w 0x2ac3aa809f0065 0x3f401280c7079e 0xb04391800701e2 0x6406e81590042)))) (q (q (q (w 0x1c62003c0150012 0x37400383490582 0x37401a8009002a 0x1e00480150b76) (w 0x1c0be84550305 0x2c41a40078002 0x15c418400b882e 0x6a005c00b105e)) (q (w 0x37440b87d501a6 0x4e0048015082e 0x1f54009802701e1 0x5420b80dd102e) (w 0x2c20b872b0012 0x8c00c8007003a 0x444dd4007800e 0x1e00387eb003a))) (q (q (w 0x1ed43968255067d 0x1a005c0150f42 0xdc38e40118826 0x1e943dc81a701b2) (w 0x1c0268001002a 0x37c4dd40138022 0x1c00887eb0026 0x4840974007803a)) (q (w 0x54000800701ba 0x203c3db80310012 0x2a008c0010fe2 0x37402980ad02b2) (w 0x5400480030f42 0x5f409281828017 0x400a87a10016 0x654056814c8017))))))) (q (q (q (q (q (w 0x1e84001800b0f52 0xb2005c001002a 0x2400a80dd0f42 0xbc23c4013882e) (w 0x4400580128033 0xa42394013800e 0x1fbc475871d088a 0x1143f380dd01b2)) (q (w 0x6200dc009002a 0x2bac535800d026a 0xb3c165801b1222 0x1143f38b7d05da) (w 0x157400987e50fda 0x4400587a10442 0x5406e80d9000e 0x3740be400d8012))) (q (q (w 0x4600080150012 0x12040e186a70ca9 0x1952009c0010536 0x126415e817907c2) (w 0x28740ac829b0256 0x16ec0528013146a 0x9ac11082ed000a 0x60c00480150002)) (q (w 0x4400e800b0006 0x57c4014003800e 0xa6c13580ad057e 0x54008822105da) (w 0x287400180090002 0x1c0058011000a 0xaa001c009003a 0x1600a800901ba)))) (q (q (q (w 0x2e406800d0f69 0x2c1358161007d 0x2e00e8003106a 0xfbc006841700b9) (w 0x460018023000a 0x1a009c29b0ca9 0x4a00cc015115a 0x1ac1d784ef0422)) (q (w 0x5440b880b0e12 0xcda009c0090002 0x1441a18acb152a 0xf7c009800f01c6) (w 0x7d4081896307aa 0xfbc2ae84a5090a 0xb942d9826b0b9e 0x2400a808700ae))) (q (q (w 0xa6c15e8016801f 0x1c400080150442 0x1cac007882101e6 0x21c02b82e50032) (w 0xc005801104d6 0x16003801d000a 0x1fbc00d80570f49 0x143dc87e30fda)) (q (w 0x16001801d000e 0xa6c15f84fb0ca9 0x1143d6848105da 0x88400687ab0f66) (w 0x400380050006 0x1422a8009002a 0x19540fd8acc8017 0x205c176829b057e))))) (q (q (w 0x1c00280030442 0x24000801504d6 0xc444803e8007 0x5400580070442) (w 0x6c2002c4130007 0x143f787ed0812 0xbb2005c003082a 0x69c09282bf02e2)) (w 0x1f943dc84150fda 0x884001800b000a 0x2400a8001000e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h30 h32 h36 h44 h52 h53 h58 h59 h64 h78 h79 h96 h106 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2737702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1166 85),(R u108 Z2201 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z285,Z1388,(R u57 Z2490 57),Z3560⟩,⟨(R (R Z669 u69 69) u78 78),Z1712,Z2753,Z3908⟩,⟨Z983,Z1958,Z2910,Z4031⟩⟩,⟨⟨⟨Z35,Z4151,Z35,Z35⟩,(R u32 Z1200 32),(R u37 Z2281 37),Z3298⟩,⟨Z400,(R u21 Z1458 21),(R Z2592 u122 122),Z3649⟩,⟨Z830,(R Z1788 u36 36),Z2795,(R Z3952 u78 78)⟩,⟨Z1022,(R u101 Z1998 101),(R u121 Z2942 121),Z4051⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),(R u106 Z2372 106),Z3328⟩,⟨(R u12 Z470 12),(R u32 (R u30 Z1516 30) 32),Z2641,Z3706⟩,⟨Z908,(R u108 Z1862 108),(R Z2830 u53 53),Z3991⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2056,Z3105,Z4085⟩⟩,⟨⟨Z139,(R (R Z1336 u94 94) u122 122),(R u79 Z2424 79),Z3498⟩,⟨(R u79 Z550 79),(R u79 Z1596 79),Z2685,Z3820⟩,⟨Z944,(R u101 Z1901 101),Z2869,Z4012⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u108 (R u106 Z2147 106) 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4104 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4137,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1171 85),(R u108 (R u106 Z2250 106) 108),Z3252⟩,⟨(R u79 Z334 79),Z1392,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3608⟩,⟨(R u30 Z691 30),(R u106 Z1749 106),Z2767,Z3915⟩,⟨Z990,(R u37 Z1969 37),(R u57 Z2925 57),Z4036⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4157,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1214,(R u101 Z2310 101),(R Z3313 u96 96)⟩,⟨(R u1 Z408 1),(R u85 Z1490 85),Z2613,Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),Z1801,Z2799,(R Z3957 u78 78)⟩,⟨Z1030,Z2020,(R u121 Z3026 121),Z4056⟩⟩,⟨⟨(R u1 Z100 1),(R u121 Z1271 121),Z2385,Z3359⟩,⟨(R u106 Z495 106),Z1553,Z2645,Z3747⟩,⟨Z923,(R u37 Z1875 37),Z2839,Z3997⟩,⟨(R u85 Z1066 85),Z2063,(R u57 Z3117 57),Z4089⟩⟩,⟨⟨(R u12 Z155 12),(R (R Z1340 u94 94) u122 122),(R u79 Z2428 79),Z3505⟩,⟨(R u79 Z556 79),(R Z1601 u96 96),Z2690,Z3825⟩,⟨Z956,(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4016⟩,⟨(R u85 Z1109 85),(R u108 (R u106 Z2158 106) 108),(R Z3205 u122 122),(R Z4109 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1189,(R u108 Z2257 108),Z3261⟩,⟨(R (R Z374 u16 16) u136 136),Z1429,Z2571,Z3632⟩,⟨(R u79 Z767 79),Z1754,(R Z2776 u53 53),(R Z3942 u78 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4041⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4163,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2332,Z3317⟩,⟨(R u65 Z434 65),(R u32 (R u30 Z1503 30) 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3689⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,Z2811,Z3981⟩,⟨Z1038,(R Z2033 u36 36),(R u121 Z3037 121),Z4061⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2394,Z3417⟩,⟨(R u12 Z515 12),(R u32 Z1560 32),Z2676,Z3756⟩,⟨Z929,(R (R u37 (R Z1888 u5 5) 37) u53 53),Z2849,Z4001⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2086 u42 42),(R u121 Z3137 121),Z4095⟩⟩,⟨⟨Z174,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3521⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2695,Z3871⟩,⟨Z967,(R u37 Z1911 37),Z2899,Z4021⟩,⟨(R u21 Z1130 21),Z2181,(R (R Z3210 u94 94) u122 122),(R Z4113 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1193 32),(R u108 Z2266 108),Z3292⟩,⟨Z381,(R (R Z1446 u76 76) u96 96),Z2586,Z3641⟩,⟨(R u79 Z775 79),Z1765,Z2791,(R Z3947 u78 78)⟩,⟨Z1016,(R u101 Z1987 101),(R u121 Z2938 121),Z4046⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4167,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,Z2345,Z3322⟩,⟨Z455,(R u32 (R u30 Z1512 30) 32),Z2632,Z3694⟩,⟨Z899,(R u108 Z1846 108),Z2815,Z3985⟩,⟨(R u21 Z1044 21),Z2047,(R u121 Z3041 121),(R Z4079 u36 36)⟩⟩,⟨⟨(R u65 Z127 65),Z1316,Z2414,Z3488⟩,⟨(R u12 Z522 12),(R Z1579 u15 15),Z2680,Z3814⟩,⟨Z934,(R u101 Z1894 101),Z2856,Z4006⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),(R u121 Z3150 121),Z4099⟩⟩,⟨⟨Z183,Z1372,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3545⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z972,(R u101 Z1937 101),Z2906,Z4026⟩,⟨(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3231,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4133,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1167 85),(R u108 Z2205 108),Z3246⟩,⟨(R (R Z298 u69 69) u78 78),Z1389,(R u121 Z2516 121),Z3598⟩,⟨(R u30 Z681 30),Z1731,Z2764,Z3909⟩,⟨Z984,(R u37 Z1959 37),Z2911,Z4032⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,(R u37 Z2284 37),Z3301⟩,⟨Z402,(R u21 Z1462 21),(R Z2593 u122 122),Z3651⟩,⟨(R u21 (R u1 Z836 1) 21),Z1797,Z2796,(R Z3953 u78 78)⟩,⟨Z1026,Z2009,(R u121 Z2943 121),Z4052⟩⟩,⟨⟨(R u1 Z90 1),Z1256,(R Z2379 u78 78),Z3351⟩,⟨(R u12 Z471 12),(R u30 Z1517 30),Z2642,Z3742⟩,⟨Z920,Z1867,(R Z2832 u53 53),Z3992⟩,⟨(R u85 Z1061 85),Z2057,(R u57 Z3106 57),Z4086⟩⟩,⟨⟨Z141,(R (R Z1337 u94 94) u122 122),Z2425,Z3500⟩,⟨(R u79 Z551 79),Z1597,Z2686,Z3821⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4013⟩,⟨(R u85 Z1103 85),(R u106 Z2152 106),Z3186,(R Z4105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4138,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1180,(R u108 (R u106 Z2251 106) 108),Z3258⟩,⟨(R u79 Z335 79),Z1393,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3610⟩,⟨(R (R Z693 u16 16) u142 142),Z1750,Z2768,Z3916⟩,⟨Z992,(R u37 Z1970 37),(R u57 Z2926 57),Z4037⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4159,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1215,(R u101 Z2322 101),(R Z3314 u96 96)⟩,⟨(R u1 Z414 1),(R u85 Z1493 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3666⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,Z2802,(R Z3958 u78 78)⟩,⟨Z1032,Z2025,(R u121 Z3027 121),Z4057⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),Z2387,Z3380⟩,⟨(R u106 Z505 106),(R u32 Z1554 32),Z2646,Z3749⟩,⟨Z924,(R u37 Z1878 37),Z2840,Z3998⟩,⟨(R u85 Z1068 85),Z2064,(R u57 Z3118 57),Z4090⟩⟩,⟨⟨(R u12 Z158 12),Z1341,Z2429,Z3506⟩,⟨(R u79 Z557 79),(R u32 (R u30 Z1608 30) 32),Z2691,Z3854⟩,⟨Z957,(R u37 Z1908 37),Z2886,Z4017⟩,⟨(R u85 Z1112 85),(R u106 Z2161 106),(R (R Z3206 u94 94) u122 122),(R Z4110 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4143,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1190 32),(R u108 (R u106 Z2260 106) 108),Z3262⟩,⟨(R (R Z375 u16 16) u136 136),Z1435,Z2574,Z3633⟩,⟨(R u79 Z771 79),(R u106 Z1755 106),(R Z2777 u53 53),(R Z3943 u78 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1983 u167 167),(R u121 Z2935 121),Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4164,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1229 u96 96),Z2333,Z3318⟩,⟨(R u65 Z437 65),(R u32 (R u30 Z1504 30) 32),Z2626,Z3690⟩,⟨Z883,Z1813,Z2812,Z3982⟩,⟨Z1039,(R Z2034 u36 36),(R u121 Z3038 121),Z4062⟩⟩,⟨⟨(R u65 Z117 65),(R u30 Z1293 30),Z2399,Z3422⟩,⟨(R u12 Z516 12),(R u32 Z1562 32),Z2677,Z3757⟩,⟨Z930,(R u101 Z1889 101),Z2850,Z4002⟩,⟨Z1076,(R u121 (R u106 Z2093 106) 121),(R u121 Z3138 121),Z4096⟩⟩,⟨⟨Z177,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3522⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2696,(R Z3896 u78 78)⟩,⟨Z969,(R u37 Z1913 37),Z2900,(R Z4022 u36 36)⟩,⟨(R u21 Z1131 21),Z2183,Z3211,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1197 32),(R u108 (R Z2274 u76 76) 108),Z3293⟩,⟨Z385,(R u30 (R u21 Z1449 21) 30),(R Z2588 u122 122),Z3642⟩,⟨(R u79 Z776 79),Z1782,Z2792,(R Z3948 u78 78)⟩,⟨Z1017,(R u101 Z1995 101),(R u121 Z2939 121),Z4047⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R Z2354 u42 42),Z3323⟩,⟨Z459,(R u32 (R u30 Z1513 30) 32),Z2636,Z3696⟩,⟨Z902,(R u108 Z1849 108),Z2823,Z3986⟩,⟨(R u21 Z1045 21),Z2049,Z3052,(R Z4080 u36 36)⟩⟩,⟨⟨(R u65 Z128 65),Z1317,Z2416,Z3491⟩,⟨Z528,(R u79 Z1591 79),Z2682,Z3816⟩,⟨Z936,(R u101 Z1895 101),Z2858,Z4008⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u121 Z2106 121),Z3155,Z4100⟩⟩,⟨⟨Z186,Z1375,(R u108 Z2467 108),Z3555⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3902⟩,⟨Z980,(R u101 Z1938 101),Z2907,Z4027⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1168 85),Z2214,Z3247⟩,⟨(R (R Z326 u5 5) u15 15),Z1390,Z2537,Z3602⟩,⟨(R u30 Z688 30),(R (R Z1733 u36 36) u42 42),Z2765,Z3913⟩,⟨Z985,(R u37 Z1960 37),(R u57 Z2923 57),Z4033⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1202 32),(R u37 Z2287 37),Z3302⟩,⟨Z405,(R u85 Z1487 85),Z2594,Z3661⟩,⟨(R u21 (R u1 Z842 1) 21),Z1798,Z2797,(R Z3954 u78 78)⟩,⟨Z1028,Z2011,(R u121 Z2944 121),(R Z4053 u36 36)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1265 121),Z2382,Z3352⟩,⟨(R u12 Z473 12),(R u30 Z1518 30),Z2643,Z3745⟩,⟨Z921,(R u37 Z1873 37),Z2837,(R Z3993 u36 36)⟩,⟨(R u85 Z1062 85),Z2058,(R u57 Z3111 57),Z4087⟩⟩,⟨⟨(R u12 Z149 12),(R Z1338 u122 122),(R u79 Z2426 79),Z3501⟩,⟨Z554,(R u79 Z1598 79),Z2688,Z3823⟩,⟨Z946,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4014⟩,⟨(R u85 Z1106 85),(R u108 (R u106 Z2154 106) 108),Z3187,(R Z4106 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R u108 (R u106 Z2252 106) 108),Z3259⟩,⟨(R u79 Z344 79),Z1422,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3612⟩,⟨(R u79 Z752 79),(R u106 Z1752 106),Z2769,Z3917⟩,⟨Z995,(R u37 Z1971 37),(R u57 Z2927 57),(R Z4038 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4161,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1220,Z2325,(R Z3315 u96 96)⟩,⟨(R u1 Z415 1),(R Z1496 u94 94),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,Z2803,(R Z3959 u78 78)⟩,⟨Z1033,Z2026,(R u121 Z3029 121),Z4058⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),Z2388,Z3388⟩,⟨(R (R Z506 u76 76) u78 78),(R u32 Z1557 32),Z2674,Z3750⟩,⟨Z925,(R u37 Z1879 37),Z2841,Z3999⟩,⟨(R u85 Z1069 85),(R u57 Z2076 57),(R Z3129 u53 53),Z4092⟩⟩,⟨⟨(R Z164 u36 36),Z1358,Z2435,Z3517⟩,⟨Z558,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2692,Z3866⟩,⟨Z959,(R u37 Z1909 37),Z2887,Z4018⟩,⟨(R Z1128 u94 94),(R (R u106 Z2168 106) u122 122),(R (R Z3207 u94 94) u122 122),(R Z4111 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1191 32),(R u108 (R u106 Z2261 106) 108),Z3263⟩,⟨(R (R Z378 u16 16) u136 136),(R (R Z1443 u76 76) u96 96),Z2580,Z3635⟩,⟨(R u79 Z772 79),(R u106 Z1756 106),(R Z2778 u53 53),(R Z3944 u78 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R u121 Z2936 121),Z4043⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4165,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1230 u96 96),Z2343,Z3319⟩,⟨(R u65 Z441 65),(R u30 Z1507 30),Z2627,Z3691⟩,⟨Z896,Z1814,Z2813,Z3983⟩,⟨Z1040,Z2043,(R u121 Z3039 121),Z4063⟩⟩,⟨⟨(R u65 Z118 65),(R u30 Z1305 30),(R Z2408 u15 15),Z3446⟩,⟨(R u12 Z520 12),Z1566,Z2678,Z3810⟩,⟨Z932,(R u101 Z1890 101),Z2851,Z4003⟩,⟨(R u21 Z1077 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3143 121),Z4097⟩⟩,⟨⟨Z179,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3524⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2698,Z3898⟩,⟨Z970,(R u37 Z1914 37),Z2901,Z4024⟩,⟨(R u21 Z1133 21),Z2185,Z3225,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,Z2276,Z3295⟩,⟨Z387,(R u30 (R u21 Z1452 21) 30),(R Z2589 u122 122),Z3644⟩,⟨(R u79 Z812 79),Z1785,Z2793,(R (R Z3949 u36 36) u78 78)⟩,⟨Z1018,(R u101 Z1996 101),(R u121 Z2940 121),Z4048⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R u106 Z2361 106),Z3325⟩,⟨(R u12 Z460 12),(R u32 (R u30 Z1514 30) 32),Z2639,Z3697⟩,⟨Z903,(R u108 Z1852 108),Z2824,Z3989⟩,⟨(R u21 Z1046 21),Z2050,(R u108 Z3097 108),Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1322,(R u79 Z2418 79),Z3495⟩,⟨Z532,Z1592,Z2683,Z3817⟩,⟨Z941,(R u101 Z1896 101),Z2859,Z4009⟩,⟨(R u21 Z1083 21),(R u108 (R u106 Z2144 106) 108),Z3158,Z4101⟩⟩,⟨⟨(R Z191 u76 76),Z1384,(R u108 Z2480 108),Z3557⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3905⟩,⟨Z981,(R u101 Z1939 101),Z2908,Z4029⟩,⟨(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4136,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1170 85),Z2222,Z3251⟩,⟨(R u79 Z331 79),Z1391,Z2541,Z3603⟩,⟨(R u30 Z690 30),(R (R Z1734 u36 36) u42 42),Z2766,Z3914⟩,⟨Z989,(R u37 Z1961 37),(R u57 Z2924 57),Z4034⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1205,(R u37 Z2291 37),Z3304⟩,⟨Z406,(R u85 Z1488 85),Z2610,Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),Z1799,Z2798,(R Z3956 u78 78)⟩,⟨Z1029,Z2019,(R (R u121 Z2945 121) u122 122),Z4055⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),Z2383,Z3353⟩,⟨(R Z484 u42 42),(R u30 Z1525 30),Z2644,Z3746⟩,⟨Z922,(R u37 Z1874 37),Z2838,(R Z3994 u36 36)⟩,⟨(R u85 Z1064 85),Z2062,(R u57 Z3112 57),Z4088⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1339 u94 94) u122 122),(R u79 Z2427 79),Z3503⟩,⟨(R u79 Z555 79),(R u79 Z1599 79),Z2689,Z3824⟩,⟨Z954,(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4015⟩,⟨(R u85 Z1108 85),(R u108 (R u106 Z2156 106) 108),Z3198,(R Z4107 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1187 32),(R u108 Z2254 108),Z3260⟩,⟨Z353,Z1424,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3613⟩,⟨(R u79 Z756 79),(R u106 Z1753 106),Z2770,(R Z3941 u78 78)⟩,⟨Z1001,(R u37 Z1972 37),(R u57 Z2928 57),Z4040⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4162,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1221,Z2329,(R Z3316 u96 96)⟩,⟨(R u1 Z417 1),(R u32 (R u30 Z1501 30) 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),Z1810,Z2806,(R Z3960 u78 78)⟩,⟨Z1037,Z2031,(R u121 Z3036 121),Z4060⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1280 121),Z2390,Z3390⟩,⟨Z512,(R u32 Z1558 32),Z2675,Z3752⟩,⟨Z927,(R u37 Z1882 37),Z2842,Z4000⟩,⟨(R u85 Z1073 85),(R u57 Z2080 57),(R u121 Z3132 121),Z4094⟩⟩,⟨⟨Z173,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2437,Z3519⟩,⟨(R u12 Z567 12),Z1659,Z2693,Z3868⟩,⟨Z962,(R u37 Z1910 37),Z2896,Z4020⟩,⟨Z1129,Z2170,(R (R Z3209 u94 94) u122 122),(R Z4112 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1192,(R u108 (R u106 Z2263 106) 108),Z3291⟩,⟨(R (R Z379 u16 16) u136 136),(R (R Z1445 u76 76) u96 96),Z2583,Z3639⟩,⟨(R u79 Z773 79),(R u106 Z1758 106),Z2790,(R Z3945 u78 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R u121 Z2937 121),Z4045⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4166,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1232 u96 96),Z2344,Z3321⟩,⟨(R u65 Z447 65),(R u32 (R u30 Z1511 30) 32),Z2630,Z3692⟩,⟨Z898,Z1817,Z2814,Z3984⟩,⟨Z1041,Z2044,(R u121 Z3040 121),Z4064⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3447⟩,⟨(R u12 Z521 12),Z1571,Z2679,Z3811⟩,⟨Z933,(R u101 Z1891 101),Z2855,Z4004⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u121 (R u106 Z2100 106) 121),(R u121 Z3144 121),Z4098⟩⟩,⟨⟨Z180,Z1369,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3525⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2699,Z3899⟩,⟨Z971,(R u101 Z1934 101),Z2903,Z4025⟩,⟨(R u21 Z1140 21),Z2188,Z3226,Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4150,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1199 32),(R u37 Z2278 37),Z3296⟩,⟨Z396,(R u30 (R u21 Z1456 21) 30),(R Z2591 u122 122),Z3645⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z1787 u36 36),Z2794,(R Z3951 u78 78)⟩,⟨Z1020,(R u101 Z1997 101),(R u121 Z2941 121),Z4049⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),(R u106 Z2367 106),Z3327⟩,⟨(R u12 Z462 12),(R u32 (R u30 Z1515 30) 32),Z2640,Z3703⟩,⟨Z904,(R u108 Z1853 108),(R Z2829 u53 53),Z3990⟩,⟨(R u21 Z1049 21),Z2054,(R Z3100 u122 122),Z4084⟩⟩,⟨⟨(R u65 Z130 65),Z1328,(R u79 Z2421 79),Z3496⟩,⟨(R Z538 u15 15),(R u79 Z1595 79),Z2684,Z3818⟩,⟨Z943,(R u101 Z1898 101),Z2862,Z4010⟩,⟨(R u30 (R u21 Z1084 21) 30),(R u108 (R u106 Z2145 106) 108),(R u30 Z3178 30),Z4102⟩⟩,⟨⟨(R Z270 u5 5),Z1387,Z2488,Z3559⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z3906 u36 36)⟩,⟨Z982,(R u101 Z1941 101),Z2909,Z4030⟩,⟨(R u85 Z1159 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
