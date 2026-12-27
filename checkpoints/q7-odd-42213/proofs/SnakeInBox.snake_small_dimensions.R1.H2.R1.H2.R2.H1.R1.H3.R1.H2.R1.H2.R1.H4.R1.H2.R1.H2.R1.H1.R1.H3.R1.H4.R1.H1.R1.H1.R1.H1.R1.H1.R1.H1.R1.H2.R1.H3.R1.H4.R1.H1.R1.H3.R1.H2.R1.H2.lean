import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2731187 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488437388) (lf 8255168603) (lf 3342675)) (node (lf 94567664820356) (lf 846777897163571348) (lf 9076870067985174806694) (lf 17046986878)) (node (lf 10805797013) (lf 1144019871287689390) (lf 129757943038128) (lf 15435874400)) (node (lf 2751782919) (lf 647235) (lf 3252619) (lf 2751782919))) (node (node (lf 1409359877) (lf 16040583343) (lf 17114587351) (lf 3260783)) (node (lf 7674566190327676371080) (lf 136351858458792) (lf 15638257833) (lf 13087703092)) (node (lf 999903581619536014) (lf 869299194305118384) (lf 1859763) (lf 139653412798566)) (node (lf 26940786663433) (lf 7449862223) (lf 3293473) (lf 26940786663433))) (node (node (lf 4764803079) (lf 106114751766697) (lf 59930162274341) (lf 125353990062096)) (node (lf 1243022085866012676) (lf 68723839311931) (lf 68726792429645) (lf 12885778496)) (node (lf 811043) (lf 5167947781) (lf 136904768684216) (lf 811043)) (node (lf 8560118009301034123428) (lf 6510223377) (lf 3178801) (lf 8560118009301034123428))) (node (node (lf 73735) (lf 12550840499) (lf 56631493189671) (lf 14362001443)) (node (lf 14429642899) (lf 1564735) (lf 17114718415) (lf 1925315)) (node (lf 99517413531813) (lf 127007486173319) (lf 2089087) (lf 99517413531813)) (node (lf 1925307) (lf 51682885648454) (lf 3342661) (lf 1925307)))) (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 53332690034775) (lf 3318163)) (node (lf 9731956871) (lf 4228276247) (lf 57731273498665) (lf 13087604776)) (node (lf 846764701211852940) (lf 35738356162593) (lf 811091) (lf 1015904)) (node (lf 6912598055) (lf 1695939) (lf 3350935) (lf 6912598055))) (node (node (lf 4630683653) (lf 35737416622097) (lf 6510329936) (lf 3252619)) (node (lf 1543675923) (lf 4094124083) (lf 136904835899561) (lf 126455917625396)) (node (lf 6509830161) (lf 869298094524989600) (lf 16712130791) (lf 1925244)) (node (lf 468400752277372936) (lf 14027448463) (lf 3326245) (lf 468400752277372936))) (node (node (lf 9597689991) (lf 12953460909) (lf 486445941139210276) (lf 9664692240)) (node (lf 12147925125) (lf 68723839311917) (lf 13429788191944845393964) (lf 139650862661696)) (node (lf 1859747) (lf 125357547602052) (lf 8389615675) (lf 1859747)) (node (lf 8560118009301034107016) (lf 6107619411) (lf 3178813) (lf 8560118009301034107016))) (node (node (lf 2751602697) (lf 1482805) (lf 4058752127208773959718) (lf 15301640227)) (node (lf 1543675913) (lf 8523358271) (lf 140203773452463) (lf 1597564)) (node (lf 125905424130181) (lf 1035945575395639430) (lf 69827176415294) (lf 125905424130181)) (node (lf 4094042157) (lf 135804250415303) (lf 3293511) (lf 4094042157)))) (node (node (node (lf 1597573) (lf 4228243471) (lf 69825498701903) (lf 3178861)) (node (lf 13892706439) (lf 4161159190) (lf 8121032805) (lf 126455112319016)) (node (lf 12819062927) (lf 292768064666468384) (lf 2056439) (lf 15772450916)) (node (lf 127005338443943) (lf 7315529805) (lf 3178773) (lf 127005338443943))) (node (node (lf 11074084997) (lf 11215841098488869093392) (lf 1859683) (lf 10939924496)) (node (lf 3025491222364862709779) (lf 4501284810151336230938) (lf 909419) (lf 12080611380)) (node (lf 1319057) (lf 680003) (lf 16577781975) (lf 139654620758136)) (node (lf 128104984289447) (lf 16040845519) (lf 3309863) (lf 128104984289447))) (node (node (lf 11208351879) (lf 11879653521) (lf 1062977070778040516) (lf 12080021539)) (node (lf 1237015) (lf 11658900734477227950124) (lf 69826438291535) (lf 1597536)) (node (lf 29139809902597) (lf 6912925767) (lf 114248139091603012690067514) (lf 29139809902597)) (node (lf 876603) (lf 1761491) (lf 3326269) (lf 876603))) (node (node (lf 92918464454791) (lf 32988906012692) (lf 135805324288199) (lf 1925155)) (node (lf 1476558856) (lf 11732696719620923932718) (lf 16040960233) (lf 125358687682646)) (node (lf 6641602578041397330052) (lf 5436383241) (lf 1148555360443547838) (lf 6641602578041397330052)) (node (lf 7315234853) (lf 8191327264458147414166) (lf 3244363) (lf 7315234853)))) (node (node (node (lf 1335443) (lf 11879702671) (lf 12913288357932669026382) (lf 3342701)) (node (lf 2951695242168969052168) (lf 136902151184565) (lf 15638257893) (lf 11275305000)) (node (lf 855771900466610318) (lf 106115691421873) (lf 2056419) (lf 15435915366)) (node (lf 1035923583015338118) (lf 6376005711) (lf 3293461) (lf 1035923583015338118))) (node (node (lf 11074183301) (lf 11879702697) (lf 8634112179769926238370) (lf 9664225296)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 1958123) (lf 117660629778496)) (node (lf 1335331) (lf 1728707) (lf 136905708339416) (lf 1335331)) (node (lf 101716168319113) (lf 6510223439) (lf 3244331) (lf 101716168319113))) (node (node (lf 13356032135) (lf 434227) (lf 1062977070777794724) (lf 548899)) (node (lf 5838659591) (lf 106115557138605) (lf 13503584176538449985582) (lf 15436636262)) (node (lf 55528894275589) (lf 56630687883271) (lf 8389607532) (lf 55528894275589)) (node (lf 1925293) (lf 14564237461) (lf 3350935) (lf 1925293))) (node (node (lf 1207006484530069517) (lf 103916265447589) (lf 9076870068535266394278) (lf 16644333688)) (node (lf 155037179789339) (lf 140200686117039) (lf 130857723297968) (lf 136353804124246)) (node (lf 8412526040113556504708) (lf 57179973926920) (lf 3162371) (lf 8412526040113556504708)) (node (lf 12684992677) (lf 9076798001593970114710) (lf 3293521) (lf 12684992677))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 6376087579) (lf 3211615)) (node (lf 1171471) (lf 828761849185206420) (lf 1908841) (lf 98967321215016)) (node (lf 12684845197) (lf 1581121) (lf 1007715) (lf 876640)) (node (lf 6912548903) (lf 745551) (lf 3260675) (lf 6912548903))) (node (node (lf 2483101701) (lf 8781505959783715618958) (lf 17114587343) (lf 3285391)) (node (lf 7674638256168252850316) (lf 136352328261800) (lf 136904835915945) (lf 117659824472116)) (node (lf 999903581216882830) (lf 869299194305118368) (lf 1728691) (lf 16643981419)) (node (lf 26940786647049) (lf 14027448519) (lf 3178789) (lf 26940786647049))) (node (node (lf 2617434119) (lf 97318390276241) (lf 486445941139456068) (lf 126453501706256)) (node (lf 12147925139) (lf 68723570860085) (lf 68726792429613) (lf 15772155968)) (node (lf 1351843) (lf 6778560517) (lf 2056315) (lf 1351843)) (node (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 3211569) (lf 8560081976655523119240))) (node (node (lf 1140924421) (lf 12148170899) (lf 61029808136231) (lf 14362632278)) (node (lf 14429642887) (lf 4362592315) (lf 17114718383) (lf 16643981379)) (node (lf 125905692598437) (lf 127008023044231) (lf 69826438225983) (lf 125905692598437)) (node (lf 1053944579064430754) (lf 51682885648406) (lf 3162439) (lf 1053944579064430754)))) (node (node (node (lf 1106053) (lf 4228243495) (lf 69825498701915) (lf 3342687)) (node (lf 11745239183) (lf 3422871575) (lf 8121032807) (lf 117659019165736)) (node (lf 12819112087) (lf 35738221944865) (lf 811059) (lf 17046683744)) (node (lf 6912532487) (lf 1925327) (lf 3195149) (lf 6912532487))) (node (node (lf 4630814725) (lf 35737416605737) (lf 6510329888) (lf 3187075)) (node (lf 1812111379) (lf 8254890043) (lf 16712016041) (lf 12080472116)) (node (lf 6510092321) (lf 1597507) (lf 16712130775) (lf 17046683755)) (node (lf 468400752277356552) (lf 14966972615) (lf 3211559) (lf 468400752277356552))) (node (node (lf 10134560903) (lf 11879686289) (lf 128108474425509) (lf 139647641436176)) (node (lf 1220741) (lf 68723570810925) (lf 15906676909) (lf 14362001475)) (node (lf 1351717) (lf 1630279) (lf 8523833435) (lf 1351717)) (node (lf 483373) (lf 5839151123) (lf 3244349) (lf 483373))) (node (node (lf 139273) (lf 33538661834789) (lf 468430992672604198) (lf 15302156388)) (node (lf 2214780937) (lf 69823350956079) (lf 131407143362735) (lf 17046683715)) (node (lf 99517413499013) (lf 5436399685) (lf 69826371108926) (lf 99517413499013)) (node (lf 7315267629) (lf 119311441649815) (lf 3342663) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 69825364451415) (lf 3195245)) (node (lf 13892968591) (lf 3355754518) (lf 66527500738601) (lf 11275165736)) (node (lf 14966841499) (lf 35738289045536) (lf 2023651) (lf 136354743648356)) (node (lf 127004935774343) (lf 7315497029) (lf 3195157) (lf 127004935774343))) (node (node (lf 13221568645) (lf 11215908654132681342992) (lf 6913040483) (lf 92368640737296)) (node (lf 10134659219) (lf 12685107379) (lf 876643) (lf 139650057355316)) (node (lf 1581217) (lf 811075) (lf 2039929) (lf 17046683772)) (node (lf 128105521160359) (lf 16040714383) (lf 3326247) (lf 128105521160359))) (node (node (lf 13355835527) (lf 12953460881) (lf 1062977070778040484) (lf 12080930868)) (node (lf 188435) (lf 106115557187765) (lf 69826438291503) (lf 15301640259)) (node (lf 55528894308389) (lf 5839052807) (lf 17114816699) (lf 55528894308389)) (node (lf 10994736881380318609442) (lf 1728659) (lf 3211583) (lf 10994736881380318609442))) (node (node (lf 92918464454789) (lf 29140413874196) (lf 128108608413863) (lf 1335403)) (node (lf 2147663880) (lf 12953575611) (lf 16040960177) (lf 126458199326806)) (node (lf 8412526040113757855906) (lf 57179973926980) (lf 1148555359906676926) (lf 8412526040113757855906)) (node (lf 7315365933) (lf 9076798002144061571222) (lf 3260747) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 12913288357382577635406) (lf 3162479)) (node (lf 2951695242168969035784) (lf 136901614280873) (lf 136904835916005) (lf 139649252048936)) (node (lf 999887088542466190) (lf 106115691389105) (lf 2056403) (lf 15772467302)) (node (lf 1384489) (lf 7449747535) (lf 3195163) (lf 1384489))) (node (node (lf 13221798021) (lf 106114751783057) (lf 1876069) (lf 13087408144)) (node (lf 1220629) (lf 9224227824150620029082) (lf 1925347) (lf 12885688384)) (node (lf 303139) (lf 1859779) (lf 136905708339384) (lf 303139)) (node (lf 128105521160357) (lf 6510223437) (lf 3260715) (lf 128105521160357))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 1892455) (lf 1597475)) (node (lf 712727) (lf 12953559221) (lf 17114718439) (lf 876611)) (node (lf 88253503491431971867082756) (lf 98531217821735768159698950) (lf 68727664902204) (lf 88253503491431971867082756)) (node (lf 1532079) (lf 118761350267028) (lf 3178821) (lf 1532079))) (node (node (lf 9731940485) (lf 101716973625493) (lf 8781695141208057757862) (lf 1015843)) (node (lf 1269907) (lf 17114341567) (lf 1071986469257216176) (lf 14362312790)) (node (lf 1368103) (lf 57179973910536) (lf 3187075) (lf 1368103)) (node (lf 11611185293) (lf 16711885015) (lf 3162451) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 549490837693284378) (lf 3244383)) (node (lf 1216014781417381894) (lf 846776247694688404) (lf 66527500755045) (lf 105564391079976)) (node (lf 1269901) (lf 35738356260913) (lf 1007699) (lf 1925216)) (node (lf 56627600613383) (lf 745539) (lf 3293443) (lf 56627600613383))) (node (node (lf 1409392645) (lf 1450033) (lf 139652943757518) (lf 3309935)) (node (lf 7674638256168252850312) (lf 1531963) (lf 16712016101) (lf 12080382004)) (node (lf 1318945) (lf 869299194305052832) (lf 1126035161941164210) (lf 16644923512)) (node (lf 468400752277372964) (lf 14966989007) (lf 3195173) (lf 468400752277372964))) (node (node (lf 4764917767) (lf 11879686313) (lf 486445941139456036) (lf 15771762704)) (node (lf 1220755) (lf 35738221977645) (lf 68726792233005) (lf 136352327729216)) (node (lf 1368227) (lf 11953940561512599404548) (lf 8523849851) (lf 1368227)) (node (lf 8560118005452542083208) (lf 14027448465) (lf 3244337) (lf 8560118005452542083208))) (node (node (lf 2751537157) (lf 12550824083) (lf 495453140528414790) (lf 786467)) (node (lf 117657878806662) (lf 69823350956091) (lf 16040714415) (lf 16644595832)) (node (lf 99517145063557) (lf 963883583311200390) (lf 69827176546398) (lf 99517145063557)) (node (lf 1417261) (lf 47834259308566) (lf 3211591) (lf 1417261)))) (node (node (node (lf 1204357) (lf 3154436111) (lf 53332690001999) (lf 3195235)) (node (lf 13892722831) (lf 4228177943) (lf 66527500754985) (lf 11275075624)) (node (lf 14966841505) (lf 35738289143856) (lf 679987) (lf 126459138850916)) (node (lf 88859811084653856798556166) (lf 15705161922) (lf 3211535) (lf 88859811084653856798556166))) (node (node (lf 2508919334607006007301) (lf 35737416605713) (lf 53332622835744) (lf 3219847)) (node (lf 3422724115) (lf 4228341787) (lf 1925227) (lf 15772057652)) (node (lf 53330676293649) (lf 565315) (lf 17114783975) (lf 17047576702)) (node (lf 97318121824421) (lf 16040714439) (lf 3227943) (lf 97318121824421))) (node (node (lf 11208302727) (lf 106114751733905) (lf 128108474179749) (lf 11274616867)) (node (lf 1482901) (lf 11658630518499585720364) (lf 130307833233580) (lf 14362894422)) (node (lf 29140078370853) (lf 5839118407) (lf 8523833403) (lf 29140078370853)) (node (lf 483375) (lf 6107586579) (lf 3277117) (lf 483375))) (node (node (lf 2751602697) (lf 33538661720085) (lf 495453140528185382) (lf 15435874339)) (node (lf 2214764553) (lf 8523341883) (lf 140203773255855) (lf 17047249022)) (node (lf 125906229502117) (lf 4765294601) (lf 1148555360443678942) (lf 125906229502117)) (node (lf 4094009381) (lf 135804250415255) (lf 3162443) (lf 4094009381)))) (node (node (node (lf 1335431) (lf 4058562945784431820814) (lf 69825364418639) (lf 3244397)) (node (lf 1187857) (lf 4161060886) (lf 7047258153) (lf 15771959336)) (node (lf 14966841495) (lf 35738154827808) (lf 2023635) (lf 15301836900)) (node (lf 127005338427527) (lf 1695823) (lf 3227925) (lf 127005338427527))) (node (node (lf 11074117765) (lf 11215908654132547092496) (lf 106993846205060452603936802) (lf 98965710602256)) (node (lf 10403094675) (lf 12819325083) (lf 1007723) (lf 12885450816)) (node (lf 12953329809) (lf 1614019) (lf 136905775456441) (lf 12953329809)) (node (lf 101716705222821) (lf 8781650092566125265038) (lf 3162411) (lf 101716705222821))) (node (node (lf 11208417415) (lf 7084346957107568115856) (lf 1044961022799544484) (lf 12885426211)) (node (lf 5838659603) (lf 12953559227) (lf 13503584176538450182222) (lf 15302418532)) (node (lf 55528088969221) (lf 6912794631) (lf 139654822969530) (lf 55528088969221)) (node (lf 1433773) (lf 14430134419) (lf 3244351) (lf 1433773))) (node (node (lf 79174032212100) (lf 32988905898004) (lf 131407143297191) (lf 1925283)) (node (lf 2147647496) (lf 140200686117051) (lf 16040927409) (lf 14362173526)) (node (lf 8412490009117514285188) (lf 43985163288584) (lf 1148553160883421374) (lf 8412490009117514285188)) (node (lf 11879686309) (lf 9076770979996205891734) (lf 3293515) (lf 11879686309)))) (node (node (node (lf 873787397950718084) (lf 11745419407) (lf 140202699579599) (lf 3211631)) (node (lf 97316510998665) (lf 136902151184553) (lf 128108608659625) (lf 105565196386356)) (node (lf 999903581619568790) (lf 106115557171377) (lf 2056371) (lf 136354877866086)) (node (lf 26940786663461) (lf 6375989319) (lf 3244315) (lf 26940786663461))) (node (node (lf 7231862348606289805445) (lf 12953460911) (lf 59930162520133) (lf 117657408552976)) (node (lf 3556941843) (lf 1548349) (lf 2056427) (lf 125357211287616)) (node (lf 319523) (lf 1613893) (lf 136905708208312) (lf 319523)) (node (lf 128105521225897) (lf 5436448785) (lf 3309867) (lf 128105521225897))) (node (node (lf 1122313) (lf 483379) (lf 57731273252903) (lf 1335363)) (node (lf 5838659603) (lf 12953559213) (lf 16040911055) (lf 1925187)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 8389607484) (lf 88255274378863047984037892)) (node (lf 1925295) (lf 1761367) (lf 3227973) (lf 1925295))) (node (node (lf 11611021453) (lf 103915996881045) (lf 9076843046387410583718) (lf 1335420)) (node (lf 1532059) (lf 17114325179) (lf 130857723101360) (lf 139652339056726)) (node (lf 3154452519) (lf 647245) (lf 3195139) (lf 3154452519)) (node (lf 15906218149) (lf 16644776150) (lf 3227987) (lf 15906218149))))) (node (node (node (node (lf 548883) (lf 4228259887) (lf 1826911) (lf 3293535)) (node (lf 1216014783430647814) (lf 846777897163456660) (lf 7047274597) (lf 11274838056)) (node (lf 1548443) (lf 35738356260897) (lf 1007667) (lf 16643981408)) (node (lf 3154436103) (lf 12175328519692063703106) (lf 3326211) (lf 3154436103))) (node (node (lf 2483200005) (lf 35737416622121) (lf 53332689952801) (lf 3342703)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 15638241449) (lf 125356405981236)) (node (lf 4362346513) (lf 869299194036617376) (lf 17114800375) (lf 1015915)) (node (lf 468396903785332744) (lf 16040730831) (lf 3227941) (lf 468396903785332744))) (node (node (lf 4765048839) (lf 106114751766673) (lf 468429893160960036) (lf 136349106503696)) (node (lf 12147925139) (lf 68723839311925) (lf 13429720636300764741676) (lf 12885917760)) (node (lf 1466531) (lf 15369543813) (lf 8389615707) (lf 1466531)) (node (lf 8560118009301034123400) (lf 14027440272) (lf 3326257) (lf 8560118009301034123400))) (node (node (lf 73733) (lf 837768498751226002) (lf 495453140528414758) (lf 1335392)) (node (lf 2214780949) (lf 4362592303) (lf 140203773452495) (lf 1015875)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 69827176546366) (lf 125906229469349)) (node (lf 3288703013) (lf 51682885550102) (lf 3227975) (lf 3288703013)))) (node (node (node (lf 1335429) (lf 7449468967) (lf 69825498701911) (lf 3228003)) (node (lf 11745222791) (lf 4161159206) (lf 7047274537) (lf 125355600674856)) (node (lf 12819062935) (lf 35738289143840) (lf 67076786634802) (lf 15301697636)) (node (lf 96218610196615) (lf 5436448837) (lf 3244303) (lf 96218610196615))) (node (node (lf 10000343173) (lf 35737416572945) (lf 6510215200) (lf 3277179)) (node (lf 5570207763) (lf 8254906427) (lf 893035) (lf 136351522422836)) (node (lf 1297089473536073744) (lf 581699) (lf 17114783959) (lf 16644014200)) (node (lf 101716705222823) (lf 13893165199) (lf 3260711) (lf 101716705222823))) (node (node (lf 13355786375) (lf 12953460905) (lf 130307497435301) (lf 11275624488)) (node (lf 12147925125) (lf 11658900736126696767532) (lf 1957999) (lf 786499)) (node (lf 55528357437477) (lf 6912860231) (lf 8255135803) (lf 55528357437477)) (node (lf 876591) (lf 12470404365078690807826) (lf 3309885) (lf 876591))) (node (node (lf 335881) (lf 32988906012708) (lf 495452590436827174) (lf 15436374118)) (node (lf 2147663892) (lf 8523341871) (lf 9372022478413690945710) (lf 14362083414)) (node (lf 125906229436549) (lf 5436399625) (lf 1148555360443678910) (lf 125906229436549)) (node (lf 3020201997) (lf 9076798002144061571270) (lf 3195211) (lf 3020201997)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 12913153249393756520526) (lf 3309933)) (node (lf 2951623176328392572936) (lf 106115288703145) (lf 8121032745) (lf 136350717116456)) (node (lf 14966841487) (lf 106115691421881) (lf 2023603) (lf 139653278580836)) (node (lf 783718705347707014) (lf 5436465223) (lf 3277077) (lf 783718705347707014))) (node (node (lf 13221601413) (lf 106114751783081) (lf 15504023779) (lf 105562780467216)) (node (lf 12013756563) (lf 12550824091) (lf 1941739) (lf 13087801408)) (node (lf 12953329809) (lf 1630403) (lf 136904835801273) (lf 12953329809)) (node (lf 128104984289445) (lf 1712209) (lf 3195179) (lf 128104984289445))) (node (node (lf 13355901063) (lf 1466419) (lf 1062975421309026468) (lf 12886237248)) (node (lf 188423) (lf 12685107381) (lf 13503516619794991923246) (lf 15435874371)) (node (lf 55528894341157) (lf 56630687948871) (lf 68727732019261) (lf 55528894341157)) (node (lf 1532077) (lf 1777861) (lf 3277119) (lf 1532077))) (node (node (lf 92368171745412) (lf 103915996995749) (lf 9076870068535266394310) (lf 16643981347)) (node (lf 155037179535378) (lf 12953575599) (lf 130857723298000) (lf 15772336214)) (node (lf 8412526037914533249156) (lf 57179302821896) (lf 9408965512754617893054) (lf 8412526037914533249156)) (node (lf 15906250925) (lf 9076798002144061472918) (lf 3342667) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 14967038159) (lf 3244399)) (node (lf 6493974569610265067656) (lf 105565532881064) (lf 16712016103) (lf 12080144436)) (node (lf 999903581619568782) (lf 7121298999747529801888) (lf 1859795) (lf 15436054630)) (node (lf 22542605918217) (lf 7449731143) (lf 3211553) (lf 22542605918217))) (node (node (lf 2617319431) (lf 11879702673) (lf 59930162520101) (lf 9664462864)) (node (lf 3556941829) (lf 35738222026805) (lf 1941613) (lf 126456722931776)) (node (lf 417827) (lf 6778626117) (lf 1121531562716496056) (lf 417827)) (node (lf 128105521160329) (lf 53331750395921) (lf 3326251) (lf 128105521160329))) (node (node (lf 2751537159) (lf 417811) (lf 61029808365607) (lf 1597603)) (node (lf 5838659591) (lf 12685058221) (lf 16040911023) (lf 1597547)) (node (lf 88255274414894044026257412) (lf 118211393151111) (lf 8389492796) (lf 88255274414894044026257412)) (node (lf 1532067) (lf 52232641470535) (lf 3293509) (lf 1532067))) (node (node (lf 11610988677) (lf 846777897163571364) (lf 9076870068535266164902) (lf 17046683683)) (node (lf 12550627475) (lf 17114325167) (lf 130857454665904) (lf 15301640288)) (node (lf 56628003282983) (lf 745549) (lf 3227907) (lf 56628003282983)) (node (lf 15906349229) (lf 6376087635) (lf 3277139) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf822a8c4b50aa1 0xb7c143473586a2 0xa1a39bc0c902d6 0x15a239cc0c902ca) (w 0xbe40f1473b8a8a 0x14142b442f585ea 0x11ac285829285f3 0x1cfe1a883e68e7b)) (q (w 0x74c177817d051d 0x16042d185b902ba 0x242bc857f0af6 0x1d0e06d80ee8e83) (w 0x1d1628a851b0ad9 0xa423a3c06b01e5 0x14341f147498a0e 0x1d3612c82908e97))) (q (q (w 0xfc61f8851507ed 0x78a1fbc6230b5d 0x119228ac2f305ee 0x18b42f745af8866) (w 0x1d4631685b68e9f 0x15923a9c2fb0ae1 0x1c440f147558a0a 0x1d5e0a1816102ce)) (q (w 0x166a3acc2e90ad1 0x145c140459b8c5a 0x1d7612081e28eb7 0x836108820d051d) (w 0x9ca108c24f0651 0x14ac37e475f84b2 0x18242fa47618a4e 0x1d8e0e983870b7a)))) (q (q (q (w 0x1d9625c84e303c5 0xa023b3c52b0a79 0xa1a3b4c0c704c6 0x16242df476b82c2) (w 0xbe41f045bf83a6 0x1dbe28584468edb 0x1b9633c86e50039 0x14ea3b8c5270a75)) (q (w 0x93c0e447738536 0x5140e2477582ce 0x152c2b441c58286 0x1de605a81188eef) (w 0x14f22dec5bd03a5 0xba414a477b8a4e 0x1dfe12c82708efb 0xc4a3c0c5450ab9))) (q (q (w 0xba4147478385d2 0x1e1e16387808f0b 0x1e2609083ab0849 0x18723c5c5070ab9) (w 0x1e3626b83870e9e 0x1d623c7c14b0349 0x1e4e3c287918a0e 0x15fa3cac21709fd)) (q (w 0x1e5e00485b90c52 0x9ba3ccc1310241 0x140c222479b84b2 0x1e7e12c828e8f3b) (w 0x48408d82b50601 0x161e2c48586856b 0x6922c4c2630171 0xba43cf47a182a6))))) (q (q (q (q (w 0x1e96283828e8f47 0x13da3d3c12b0855 0x14e20fbc4ff03ee 0x7dc26647a987f6) (w 0x6bc0cb41f789ee 0x78a3d5c217035f 0xb1c18a47ad8aa6 0x5140d784fe8f5f)) (q (w 0xcdc1b283a30f2a 0x6be239847500b2 0x103c23ac0db07cd 0x1ec61d184fe8f2b) (w 0x6ba3d9c1310c71 0x6be23985290f52 0x14523dac2250f5d 0x4cc194832705ba))) (q (q (w 0x1ee606880f28f6f 0x1bc3ddc495034d 0x6bc29d47bd82a6 0x1e0a0d7c4730a52) (w 0x15142ac44738256 0x16042bf80088f7f 0x65e0a281968aff 0x3d22c0c3c709ed)) (q (w 0x133427c47c18256 0x1bc24a83768f87 0x1f1e07e811c8f8b 0xa523e4c06901e5) (w 0x16fc31347cb81a2 0x1f3e1c985588f9b 0x78a3e8c06f0351 0x1e5c0e947d38322)))) (q (q (q (w 0x1f561e0842e8f2f 0x74a3ebc50704e1 0x142c14745b98b72 0x1f6e28184428fb3) (w 0xe1a3eec06f06ed 0xb4c0f145f18be2 0xb7c16b81e28fbf 0x1f8e282855c8fc3)) (q (w 0xa023f2c03100ed 0x2dc13347e783f2 0x1fae03e82008fd3 0x18ca3f6c12b0859) (w 0x14ea3f7c06f00d6 0x141c2b447f18a52 0x223fac7850fe7 0xf922bcc57b0af2))) (q (q (w 0x1f84140457b81b6 0x1fe609587428fef 0x18f23d6c4bd0f59 0x35c07947fb80d2) (w 0x1ffe09a831e8ffb 0x1eaa400c0bb01dd 0xcdc1b247ab828a 0xa4a401c7a906cb)) (q (w 0x54c3dd480584b2 0x201e02e80f28f77 0x20261f2850d0525 0x13ea405c34708a9) (w 0x1bc079480d889e 0x2046207842a901f 0xc7a409c0bf01e9 0x1d4430148158266)))))) (q (q (q (q (q (w 0x1f4051475183a6 0x20663c58270902f 0x28a40dc0db1011 0xf04216481d8496) (w 0x208603780f4903f 0x208e345840f0d35 0xde2412c2fd0aed 0xadc292482780ba)) (q (w 0x8bc18a48298572 0xe1c3a786029057 0x154c412474f8836 0x1f7e16c87de904b) (w 0x14fa416c3d107b5 0x1424232482f87f6 0x8ec3ef483187ca 0x14ea419c3270646))) (q (q (w 0x22c0524835894a 0x20e624f853a906f 0x1ca43ef483b8a52 0xb5416e81e2907b) (w 0x9840ba827e907f 0x134c3b141d783ae 0x1424235484189a2 0x211624f85409087)) (q (w 0xc8c19482490a29 0x145410b8326908f 0x1452424c2d90fbe 0x212e1918329048e) (w 0x145411d808b0445 0x212c16c87df1092 0x213642183e49093 0xa1a15dc0fd0575)))) (q (q (q (w 0xf92018c02f0062 0xcc22a484f86a2 0x214e28c856e90a3 0x15b242ac52104fd) (w 0x1484141485789b6 0x161e2c3800890b3 0x11f242dc52d08f1 0x217621b84990a62)) (q (w 0xa0a42fc43308cd 0x10cc23547e78fce 0xed2431c35110c3 0x1eb42b74865811a) (w 0x21a621b847690cf 0x1eb2435c5450acd 0x21b62ba857109c6 0x1eb40f182fd0ae1))) (q (q (w 0x15cc288857490df 0xd40fd81748ae7 0x51c13345758286 0x155625e855484cf) (w 0xd9a277c4b909dd 0xcec21c4367866e 0xd2619a83488873 0xda20ccc1450331)) (q (w 0x12dc2664369866e 0x5d60a18174899b 0x5da0b8c14302e1 0x50c0bc41778286) (w 0x5ce0a1817282f3 0x1fa23d4c52b0f51 0x14ac41742b7856e 0x132625784c88fd3))))) (q (q (q (q (w 0x632263c4af098d 0xcc41e7418d827a 0xd161968344879f 0x56a1adc32f06b5) (w 0x12c426c415b8276 0x135625884d489b3 0x10d226bc4b109ad 0x4ec0ae44358966)) (q (w 0x57e09d815e82bb 0x75a417c48710c5 0x4d442541d783be 0x2106258884083bf) (w 0x1d02424c1351091 0x161400447418276 0x15f62be80088b0b 0x74a004c5830011))) (q (q (w 0x16dc0e945838b6a 0x74e2dd81d28b6b 0xe1a2dbc5ed070d 0x17cc1c345bb8bde) (w 0x17be2fa83868bdb 0xf3a1c3c5f7070d 0x17fc1e745f38bfa 0x17de30083ce8beb)) (q (w 0x10d21e7c5fb079d 0x183421a45fb8c1e 0x15463178550886b 0x186a2f1c62b0bc5) (w 0x18ac2c145fd8c56 0x16de31585b68b07 0x162a1e7c62b079d 0x18b42c9458b8c5a)))) (q (q (q (w 0x169631685a48b27 0x15f22ffc62d0c25 0x18b42da457d8c5a 0x16ee31685ba8b6b) (w 0x165221ac62d0869 0x18a42d345958c52 0x16b631485ac8b4f 0x179a2eec6290bb9)) (q (w 0x18a42f945e78c52 0x17ee31485fa8be7 0x22300c6230c41 0x188c0e940098c46) (w 0x17b631185ec83a7 0x16822ccc6090b31 0x18242ef45a18c12 0x17a630485e88bbf))) (q (q (w 0x181a2fcc6090bf1 0x18242c246078c12 0x17be30485ee8b0b 0x16ca2d4c5d90b51) (w 0x17642e845b38bb2 0x171e2ec85c68ba3 0x722ecc6e10039 0xce400e43898712)) (q (w 0xcd619a801c8673 0x72304c65b0039 0xcac00e460d8dbe 0xcde19b801c8657) (w 0x7219dc33b0039 0x1b5400e460f8d12 0x186e35b801c8c27 0x72310c6e90039))))))) (q (q (q (q (q (q (w 0x1b3400e46238dda 0x18ae36c801c8c53 0x72316c6d10039 0x18ec00e462f8d42) (w 0x6e00d838c803b 0xe3231dc65f0719 0x5c1c640118022 0xe3633a863a802f)) (q (w 0x10e22ecc6750bb1 0x51c15b44398292 0x182609c8608856f 0xcaa306c6730c19) (w 0x52419d432b8cba 0x10d60a084348677 0x183a2fdc1410bf5 0x19ac309460f8c9e))) (q (q (w 0x186e32b861a8c27 0x188a310c67d0c41 0x198c31446238d02 0x18ae337862a8c53) (w 0x18ba316c6670c59 0x18c400e462f8ca6 0x5c0088338803b 0xce61e9874509c2)) (q (w 0x18c60a9876f04dd 0x4400b801b0dc9 0x98c141463b8e4a 0xe4c3b1465b82ce) (w 0x111422384af03d6 0x19ce1a886a88cbf 0xf9c1e583530afd 0x124438b467587c6)))) (q (q (q (w 0x1a8624886a68d13 0x159a35bc4910e29 0xe413f46cd899e 0x15620ebc1d704c2) (w 0x14f2368c4450a06 0x1e5a29ec52b07f6 0xa0236ac17f030a 0x78a0ebc26103ae)) (q (w 0x29a11dc2470476 0x52c2ba81ab00ba 0x34c2bf42478336 0x1b7e170831e8db3) (w 0x1dda370c3b70145 0x60c42f46e98816 0x1d1613082ba8ddb 0x1dde079828d0351))) (q (q (w 0x212e09e813b0349 0xf5405cc0e10171 0x30c07d826310c7 0x19402f858690e3) (w 0x974069829090e7 0x6040be85bf0b0e 0x6ac0d48155029e 0x21de12f829090eb)) (q (w 0x21cc43a487981a6 0x1434148487390f2 0xb440e985cc90eb 0x35c004859685a3) (w 0x6ac43c80270182 0x165e3bb80f501e6 0xd223bbc1310c6d 0x60c235487b8076))))) (q (q (q (q (w 0x21fe067832a90fb 0x107c31d4881818e 0x5c00d861a9107 0x1ec05348858022) (w 0x222606883f2910f 0x4ec14980eb034d 0xa4a445c13d027e 0x5c311488d8302)) (q (w 0xc92447c72d0022 0x1f404f489185f6 0x35c36c48938112 0x3c244ac2930db3) (w 0x2254144825f0182 0x22562ca81a702aa 0x160c44bc5c90599 0xa3a44dc2ab1133))) (q (q (w 0x68c0ce85b9112a 0x141c2818549088a 0xbc40e985d6912b 0x12d444d489d854e) (w 0x156244dc55f0ab2 0x151c3a7489f896a 0x143a450c7810aba 0x15242ae48a384ba)) (q (w 0x38407186e4914b 0x81c1048566914f 0x81c104856a9153 0x159c26784fc9157) (w 0x22be1518286915b 0x170a458c1331121 0xe4411984c90bfe 0x184426445ff83d6)))) (q (q (q (w 0x12bc0f583910b6e 0x22d628a83249167 0x81c10287a51151 0x10cc023835a8f4b) (w 0x72c0f3865f034e 0x170c2f287a50466 0x22de1ce840b0b76 0x109c1bd8379067e)) (q (w 0x10cc26b85649173 0x72c0f3865f0a06 0x16ec2e1861d0466 0x22f62c185c09177) (w 0xa422448bf8466 0x101430e80ab0afa 0xa3428484d701e2 0x69c22281830302))) (q (q (w 0x159417688bf03ce 0x17fc45d854b0dd2 0x22e421483bb0772 0xb6c44887330f4a) (w 0x19ec37386c700de 0x49409581290e4e 0xbb414740ab844a 0x142c0ce828e880b)) (q (w 0x10122a5c4430892 0x1644060440584ba 0x68414948b98af2 0xa407a41a181e6) (w 0x15e42e082329177 0x1114196834303ce 0xd0c3e248c18886 0xccc1c388b70b0e)))))) (q (q (q (q (q (w 0x2a406b88c10966 0xe6403780f501e6 0xeec3d285ff0816 0xcbc19687c48bff) (w 0x23061a188b8916f 0x17fa461c3430af9 0x17fe33d83030782 0xd0c2c880c101e9)) (q (w 0x152c1c785b700de 0x17fc36382e910f2 0xe64134840b1166 0x11aa2a5c6e70e4e) (w 0x23043e245918a16 0x34406b83f90696 0x1bc07a80f30152 0xf442a587330a5e))) (q (q (w 0x10ac203867b0dce 0x2ae13480ab085e 0x130411985c7070d 0x156445481e9095e) (w 0x15143c0840b0822 0x81c10282948a97 0x22fc154850e8bff 0xcc432c86db0666)) (q (w 0x1e042a588a903d2 0xb42bf48b38a8a 0x10fc07580e701ae 0x143c1488079087a) (w 0x170c2e282a90b16 0x227411988bf10f2 0x5540d3402d83d6 0x173407580d70012)))) (q (q (q (w 0x8141668879052a 0xffc01681cd040e 0x13043a788a10a8e 0xa3a03cc88b03d6) (w 0x22540ce843f840e 0x156436881e90a0e 0x21e41e7458b8abe 0x15242ae802d113a)) (q (w 0x7ac11988bf0b82 0x15fc2e543cf8982 0x69c2ae8155059a 0xa3c07580d70a0e) (w 0x81443c85cb852a 0xe0c1e781cd040e 0x222c2c581eb00f2 0xf3e257889e80f3))) (q (q (w 0x1ad437582db1121 0x4ac09488b300f2 0xf3c1128269024a 0x89418288ac80f3) (w 0x4ec0d343058a8a 0xf04459458b827a 0x1e042ac84bf060a 0xc1621783b70a8a)) (q (w 0x130c44ac1e90abd 0x162e037858a913f 0xd6a450c2c11149 0x41a187c50dda) (w 0x3d407980a90182 0x17f4456c4d900de 0x170c2e085930bc6 0x10bc1cc889f0466))))) (q (q (q (q (w 0x178e1ad87c48b27 0x35c37685870bd6 0x69c06981550882 0x151c2ac806f01e6) (w 0x17f61cc83cf0e9e 0x1f7c459c1351121 0x1b7435a86390dd6 0x13f22fec5fd0cba)) (q (w 0x110c36b84bf09b6 0xcb419986eb08d2 0x17f42174469865e 0xe3c3ed85588bfb) (w 0x8142fe47db8982 0x9a42c982030412 0x1e421787db044a 0x189c45645938b16))) (q (q (w 0x16f42df85990bd2 0x22842178399079e 0x164c113858b0bd3 0xf0403c889f04d2) (w 0x2ac03c842f060a 0xa9c44588be80f3 0x164e3c0873b1156 0x172a2fec14b115d)) (q (w 0x824102887908d2 0x227c11281cd040e 0x604461844688d3 0x14241e6828f033a) (w 0x157401685bb113a 0x152412e83b9116e 0x8cc44d88bf0b86 0x4ac44f83cf08d2)))) (q (q (q (w 0x222c3ed83b70252 0x10a409581290b26 0xf3c44f80790856 0x11aa016c2690156) (w 0x81442f4079808a 0x10cc22240ab8412 0xe741d0846488d3 0x222e03288ba8b97)) (q (w 0x3d407980a90b0d 0x1e244fc1a302aa 0x4d445a40798086 0x22ae340872d0c96) (w 0x110a456c4db09fd 0x4fc3c248b58866 0x136c2b948bb827a 0x230e21980789183))) (q (q (w 0x1592462c06f06f1 0x231e208842d0736 0x232626181e90ab5 0x22e2465c2e5061d) (w 0xec19a48cd8152 0x23461e0837a919f 0x1e76261879d1191 0x1ff2464c183034d)) (q (w 0x222c1a248d380be 0xd2c03783bb06ee 0x69a445c3d107f2 0x3d40c188d5804e) (w 0x161429880650e1a 0x19a406880d31116 0x161246bc8d30da6 0x684079825f00ca)))))))) (q (q (q (q (q (q (q (w 0x16fc2de85e111ae 0x234c36986690e1e 0xc3c160871491af 0x89c09588d705c6) (w 0x10ac21784070456 0x14c41fc48d78256 0x60c309870d06c6 0x3d401381a710e2)) (q (w 0x19a42c3801f00ca 0x34c06888d30da6 0x236e1dd838691b3 0x222c29787170816) (w 0x1c3c06888d90bc2 0xe6420383d10da6 0x97c03288b89117 0x222c0d080f301de))) (q (q (w 0x9a4469842b085e 0x184a0d0c6d30cd2 0x222e008801b002e 0x171c1bd8393070d) (w 0x8cc21384110816 0x1e042ac81e90b26 0x1e9403787150a8a 0x4a416d88910e2e)) (q (w 0x1c3c11281a1024a 0xb446b86bd0da6 0x6862638558805b 0x6aa2c9c1eb1129) (w 0x23322e3c15500ca 0x6a407980f50086 0x33c31048959096 0x20f633e883c91af)))) (q (q (q (w 0x171c45b806f1129 0x17f246cc02d04d2 0x17f607a81ab0176 0x233a46ec3b90859) (w 0x101c1f848cf8286 0x17f60cd85fc91bf 0x3ca442c6c31109 0xd2c46f48899112)) (q (w 0x153c44e855c91bf 0x17ac2dd85b510e6 0xdec1dc835b0bca 0x226c22084c106ee) (w 0x4ac0c1817d0302 0x6ac0a781a91096 0x9a41adc3cf00de 0x135c15387cc8a9f))) (q (q (w 0x15942b4821308c6 0xddc1bd84270772 0x1e042a285590882 0x6a442583cf0a9e) (w 0x110603781ab029e 0x15a22a7c61f09ad 0xa9c14845e58822 0x1f36129864a8bd7)) (q (w 0x1b1a425c54d0acd 0x4ac35a826906b6 0x7d411f81e286b7 0xaf40eb88af048e) (w 0x1b1c4428781078a 0x1b0c32b819b019a 0x8fc0eb81e2848f 0xa8c12341d78496))))) (q (q (q (q (w 0x494016819b06b6 0x2364094812b0c6e 0x46c08280a2848f 0x22400b841f078a) (w 0xf14051435b81c6 0xd741da489b811a 0x107c04683c509ba 0xd6c310801111c3)) (q (w 0x94c43887290e3e 0x60c0948649024a 0x1bc45b81a90882 0x91e01688d9048e) (w 0xc5415e806f0bf9 0x91c35e802d0256 0x21b412483248883 0x165a2fec2fb0266))) (q (q (w 0x1b4c334826900de 0x17bc30b84c68b2f 0x238e31384d691b3 0x1c441ad80110c25) (w 0x6a40c1870d11c2 0x1904438825300de 0x11042cb81250252 0xb624b802d048e)) (q (w 0x10ac113822b0bd1 0x1e3c45742478926 0xb242f480cd0416 0x91c18a8313057a) (w 0x110616088ca848f 0x165e113822b0b79 0xc4c16482eb0ec5 0x1e3e17583128bd3)))) (q (q (q (w 0x22843ed83050bd1 0x1bd436586610f02 0x10ac205842f0732 0x17a601686f10926) (w 0x19840cd8269048d 0x1bec24986b90856 0x91e2b0802d0de2 0x91c37e85e90df5)) (q (w 0x22c2123c02d0d72 0x232e11285e985b6 0x17a403482530c79 0x124c2e38269112a) (w 0x17a637888cb0d96 0x6c00880170c51 0xbb416648958dee 0x17bc1c385cf10e6))) (q (q (w 0xc143ed84c31197 0x10bc3c085590816 0x9a42a288c70856 0xc0c37a86cb0cc2) (w 0x124c12385e90dfa 0xb437d802d0de2 0x102c2a588ca848f 0x130c26087810822)) (q (w 0xc162a284930ab2 0x1cec17682ef1131 0x1e042ac84c3060a 0x1b2c33082690a8a) (w 0xb6c45886fd0dea 0x1ae4094863d04a6 0x91c37d86f10256 0x13042ac402d805a)))))) (q (q (q (q (q (w 0xc16037837a848f 0xd6c2ba87e5014d 0x152e09880cd115e 0x1d3c2a3855d057a) (w 0x10bc1db83990776 0x1c8c112822f0c8e 0x1b140cd86e30e4a 0x152a2f4c02d0df2)) (q (w 0xc5432382bd03ae 0x17a421783b70782 0x1b1437c87250cf2 0x75e016819b0546) (w 0x152e16082e3061d 0x1d8a0ebc1d70855 0xc4c113822b048e 0xba42a284110816))) (q (q (w 0x75c2a287591142 0x1c4c37187230cee 0x15da0ebc02d0d8a 0xf441fc42478a32) (w 0xb40eb872e8bd3 0x1d663c8829083af 0x219a3c8c2f510d9 0x219e124823d05ea)) (q (w 0x111a44cc34306ed 0xd6c37248cb8866 0x3cc4668871003e 0x94c09a88d301ea) (w 0x9a421783c10c8e 0x1be437187250cee 0x75e016806f03ae 0xc92472c3910ab1)))) (q (q (q (w 0x28a473c253026a 0xf141c488e980f6 0x19e431d835b011a 0x191c12988710e4a) (w 0x49409581290d8a 0xb601686f903ae 0x31c0ebc34907b5 0x4c4050400d801a)) (q (w 0x10aa475c08d078a 0xba439d48ed8732 0x23c626f847e91df 0x2222479c33d06ed) (w 0x222629583d107f6 0xd2247ac017119d 0x21ec14248f78022 0x23de47b83da90f7))) (q (q (w 0x136c2b6851908f1 0x146423b48f9893e 0x23e426d81af0ada 0x133c42f48f9893e) (w 0xbfc43648fb8ada 0x23fe16f87e111fb 0x2406208840b0bdd 0x21cc469889f034d)) (q (w 0x104420585f090e7 0x240e37485f0913f 0x1b6444f87ed0772 0xba414a8343067e) (w 0x21ce4398386920b 0x1254483c3bb06f5 0x10442058873120a 0xba43fa82e9092a))))) (q (q (q (q (w 0x21ce36c80f28feb 0x227c37488dd0be1 0xba41a1833f10e6 0x227c2f385e290e7) (w 0x60c24a89070822 0x178e3fa818110e6 0x89427f84cf0ad5 0x178c21683b70626)) (q (w 0x1bc444802c8bc7 0x21ce12e828e8bcf 0x2226396801b111d 0x10aa447c49f0f51) (w 0x179e2f388dd880e 0x2212482c4210dd5 0xeb42bb4907883e 0x20cc11087de9213))) (q (q (w 0x20ce09a81df1092 0x78a1dfc3bf085d 0x9fa424c249047a 0xa0a485c1470286) (w 0xd2c1fc490d8a3a 0x282488c0d1121f 0x1ec019808d0746 0x241c1a4888507de)) (q (w 0xf441fd80cd07b6 0x14f414c86370a56 0x241e094812b024a 0xca2489c4210f21) (w 0x94c322491584a6 0xb448385e6922f 0xa142ba81088bcf 0x24662a38558920f)))) (q (q (q (w 0x65a3acc2e90eb1 0x246e23e8477043e 0x10e248ec4070859 0x31c1ed491f8976) (w 0x1f2e3e583f09243 0x2252491c5450ac9 0x13840fb49258846 0x7de37b8895078a)) (q (w 0x18f2493c3bb0e9d 0x179c09581f70faa 0x23ea0fbc5e70d72 0x24a647f82810a3a) (w 0x24ae11f808b0145 0x14dc06689251251 0x149c24a86630dee 0x24a624f86f30306))) (q (q (w 0x23ec1ed851d10f5 0x3340c188ff0672 0x125433186f7124a 0x1bcc29389290de2) (w 0x1bc40fb802d093e 0x3343fb41f78bce 0x1b2c33085e28673 0x4ac378806f0dea)) (q (w 0x1ae40fb86fd05d2 0x60c3fa45e38bce 0xb42f1849f0de6 0x4ac37a86cb0cc2) (w 0x7dc37e86f100de 0x14e20fbc5e70d72 0x4a43ea45e38a4e 0x1bdc419863d0feb))))))) (q (q (q (q (q (q (w 0x7dc14c85e70cc6 0x1ac468402d805a 0x1fde1ce842c8bcf 0x18aa43dc2c90629) (w 0x294053808900f6 0xa12468c13110e2 0x2ac18948fb819a 0x1304221492585ce)) (q (w 0x56a496c33f1253 0x15da497c0270b4e 0xcb41b949318842 0xd3c1b94933865e) (w 0x172c21649358772 0x23b6476842e926f 0xa3a45ec8bd0461 0xa4a49cc2e70312))) (q (q (w 0x161436c893b8316 0x119249ec5bd0b72 0x24dc1cbc39b072e 0x24fe26c885e926f) (w 0x1b5c20d89250ea1 0x13621c2c659070a 0x136c27d47518c3a 0x8b418a49418942)) (q (w 0x25160f8815a9287 0x11dc0d7c1af08f1 0x156a4a4c527128f 0xeb41b3494b858e) (w 0x207e094881e929b 0x253e29684db10cd 0xd9a4a8c08b0231 0xf541fa83f30756)))) (q (q (q (w 0x122c34843d58a56 0xec226817492a7 0x255e03e80a692ab 0x114a39ac8430e69) (w 0x114a421c4cb02da 0x31c3074959886e 0x149c41a495b819e 0x126c21b8946906b)) (q (w 0x8ec18f495d8a52 0x1024215495f826a 0xb242c9831492c3 0x4f409f828e8b27) (w 0xcc4197857a92c7 0x84614b821092cb 0x3ba4b3c1830525 0x259436549698256))) (q (q (w 0x1b5c43e868692d7 0xcbc241849f0956 0x138c2b9496d8666 0x1b5c242846492df) (w 0x1bac2b684cf09b6 0xcc4197850f0a8a 0x1b4a4b8c6d30666 0x124402e86870eea)) (q (w 0xdcc1ba8483092e 0x1b2a3bac32d065e 0x14bc3a949738af6 0xcaa3a9c5450dd6) (w 0x111a4bac0b50196 0x14b442b49778926 0x25e615588a290af 0xccc19882590a1d))))) (q (q (q (q (w 0x6b60d6847892f7 0xdda4bec9770d0d 0xcb4197897f892e 0xccc197887c9303) (w 0x2606037898090fb 0x5944be49838d0e 0x59c4c1497d8656 0xccc1968976930b)) (q (w 0x261e16d828092ef 0x2dc4bb8687052e 0x2614369897d0da6 0x2de199832d0296) (w 0x15144bbc9050ea5 0xa1412b851d0a1e 0x1b9c199833105b6 0x2de440896b016e))) (q (q (w 0x25f627084230ae5 0x143c2a2854312ed 0x259436583330662 0x2dc34f82590dce) (w 0x1484253880a816f 0x5bc0838285115e 0x22be29980fb0656 0x2d645780b510fd)) (q (w 0x12fc34384a708b1 0xd1c0a5855f1302 0xb1c07d832b04de 0x1ad405a869f04b2) (w 0x8944a08384816b 0x4ac18a83b70856 0x1b6c1c086cf1266 0x1a1c0ab84bf0dd6)))) (q (q (q (w 0x9bc22185450a92 0xb1c248850f0c62 0xcb4198869f04b2 0x2d436989650666) (w 0x221a1c0c0b70d6a 0x18e43d9805d04a2 0x24cc1db83c106ee 0x1b3c01686870922)) (q (w 0x1b4c4b2832d065e 0x2dc3738381016a 0x2d407d832a816b 0xa140b282a2816b) (w 0xc3205bc8810502 0x1ac07a438185d2 0xfcc1d583f4870b 0x14ac1fd83f287eb))) (q (q (w 0x21fe174830e8c63 0x23aa443c251038d 0x1b740088033020a 0xf6c09587d50c72) (w 0x22be367832b12ea 0x22bc4a0c3d112e5 0xf6a457c331065e 0x2506198832f1282)) (q (w 0x22dc3f4829d0d0d 0x1b4c4b286cb12da 0x22bc35a8941068e 0x2d4371832b12ea) (w 0x22bc1fd8972915f 0x2d43718331065e 0x123c43e40b581f6 0x1b5c267846490fb)))))) (q (q (q (q (q (w 0x14a424f8538915f 0x25062528538916f 0xfce1f7805707e5 0x25ce29583d107f6) (w 0x241243ec87d0d0d 0x14e24bac40711de 0x1b344ae49778a56 0x38c1fc49858a8a)) (q (w 0x25b64b687a89313 0x252247cc52911f1 0x25b44b5498b89b6 0x263606d829092db) (w 0x133c31c825109fd 0xdcc23283b70782 0x263e199832d065e 0x23ba4c8c0db01e5))) (q (q (w 0xd7c1fc4993881e 0x18e41e08774932b 0x1b7432e82971066 0x29a3bac9810d0e) (w 0x10ac1db8125020a 0x18e412780710852 0x265e4c08687103e 0x25ec2a187530dcd)) (q (w 0x1dd434f4753880e 0x1d4e4cb896b0ea6 0x1bac170852f0ae1 0x150c2a28775861e) (w 0x25d44bd82c7132f 0x14924ccc9650d96 0x129c4b8843904ae 0x1b5c343848b131e)))) (q (q (q (w 0x1b741fc83631302 0x10e64b286cb07a2 0xa8c0dd848b131d 0xaf40668281050a) (w 0x1bac36b82e9061e 0x1b2c28b852f0a62 0x4ac4cc869f12ca 0x1b8c05a87530d6a)) (q (w 0x6ec142497192da 0x334245898f0502 0x155436b868711fe 0x147415c83631302) (w 0x25d44b8843907f2 0x38c1e889990d3e 0x197437389650d96 0x1d4c35a812b0dba))) (q (q (w 0x2d64b686e3016a 0xae6288851b07e5 0x1b5c1b1819310b9 0x2d436743f38916) (w 0x10e603480f4816b 0x1264253887d0dad 0x21f621b84548ea7 0x25c6196832f06ed)) (q (w 0x263e1d283a70ae5 0xa424ccc4ab0a81 0xf64141499b85d2 0x267e14c853a933b) (w 0x19740ea89050f21 0x20fc375852f0dba 0x1b2c35a86dd0cba 0x24142fe49a192ca))))) (q (q (q (q (w 0x1bac29786b50cba 0x19764d089650d96 0xb6c09982111305 0x15144bd869f0d6a) (w 0x25b437186e70cba 0x156c0f588bc8423 0xa24079806b0dce 0xaf4187831505ce)) (q (w 0x95c283825d016e 0x4ac18186db0cb2 0x1b8c36782111302 0x265c28740b792da) (w 0x4ac199833112ea 0x42232cc6cf0422 0x1f5431c87b300f6 0x2dc3738659057a))) (q (q (w 0x844440812b016a 0x98c05c40b78d9e 0x2d444080b70656 0x124422340b587a2) (w 0xccc19681670da6 0x260c0a5896d0dc6 0x22ba05bc96d0dc6 0x94428084fd0942)) (q (w 0x179c25f83b70c72 0x1b4c24884431266 0x1b3c199832d065e 0x1b5a05cc96d0dc6) (w 0x70c0bd819308d6 0x179c02e863904a2 0x2e43a983f312e2 0x1b8c199832d065e)))) (q (q (q (w 0x2dc05a86cf12da 0x25ac4b686e31306 0x15144ba8774816b 0x4ac3738543058e) (w 0x1b3c4b286cb12f6 0x2d605a869f0422 0x11e205bc36707dd 0xb8418640b9832e)) (q (w 0xcb626584588423 0x1152197c20f09b1 0xb1c18743d987b2 0x150e3a5829287e7) (w 0x1f8431cc2fd0e89 0x92c11f81e30f5a 0xb8c05487968cb3 0x197614789390526))) (q (q (w 0x1ad60b3826104fd 0x71a11bc2370eb9 0x11da369c1910472 0x14b423f46db8a5a) (w 0xbbc3b1474589b6 0xec0b8475385da 0x1dd606682828ebb 0x16261e980c70b11)) (q (w 0x36c3d9c74b0521 0x22be165855c9103 0xb2c13781f10abd 0xa4c02383e4917b) (w 0x98c304490581be 0x25ae06d82929267 0x162a4b6c49f133d 0x162c32649718906))))))))) (q (q (q (q (q (q (q (q (w 0x1d563aa83e292eb 0x25ae09f813d12d5 0x258a4c1c4a50059 0xe4c1b9499785c2) (w 0x17b62f685f49343 0x268e26784070ae5 0x1934247829b12e9 0x136c33f49758536)) (q (w 0x25d4336895d1176 0x193432a866503ee 0x7de1ee829b0532 0x25d62bb851b07f1) (w 0x14ec25589830c99 0x19940fb852b07ba 0x1514207856483ef 0x260e4b586608ccb))) (q (q (w 0x243c23741f783ee 0x2302237c4cf0a36 0xb844b586610842 0x269645d867f12c6) (w 0x4f42b9846f0ae1 0x1984210852f0282 0x3444b182e112d6 0x19fc09f813d0526)) (q (w 0x2694336413d9176 0x1ad40f1413d827a 0x114c0c884cb0fbe 0x10dc14b81670382) (w 0x125c334864d049e 0x19c409c84830922 0x4f432a81f70cee 0x9fc01889328283)))) (q (q (q (w 0x7240c981910fbe 0xa5c33881390382 0x1952018c13d0caa 0x1d2237c13d102a) (w 0x11fc111804f0116 0x1f7c0c884df0da6 0x1284018816508de 0xb843268297049e)) (q (w 0x4e40a089630b16 0x14c409e86550ce2 0x5060c888f08063 0x1ad2018c0311305) (w 0x1de2169c29705a6 0xbc07a8609024a 0x182235ac05d0176 0x13432d885910a2))) (q (q (w 0x8dc25381c10392 0xa5c338813905a6 0x196e0b3813d0caa 0xbc30480b30d69) (w 0x66410d821d0cb6 0x129c0e481c1009a 0xa5c0b382d3046e 0x4f432a86710272)) (q (w 0x12342c540b38062 0x7dc33b80b30c9a 0x244a059c0310cda 0x4e633881390a5e) (w 0xb6409c87810cfd 0xa5c127846f057a 0x258c2c582e10c9a 0x198409e86550cf6))))) (q (q (q (q (w 0x19b4334848512d6 0x2cc0fb86770062 0x2ce1d683648063 0x125c2c5413988f2) (w 0xd4423a41f78cee 0x10b2237c40f05a7 0x4ac18a458b876e 0x196e24f898a8c13)) (q (w 0x1984334c4ab0f51 0x25c43d4466d92d6 0x25ac330866d0c9a 0x19b61a588268cc3) (w 0x13e428083a709dd 0x93c4cb83248ce3 0x7da33bc13d0caa 0x4cc33b41f78cc2))) (q (q (w 0x4f432a81f70c9a 0x194409d826f057a 0x1492018c13f0062 0x20a415b813b8aaa) (w 0x4fe19985fa827b 0x18c20fbc3330869 0x14b441c42b787a2 0x10d624288608667)) (q (w 0x230a2aac48510bd 0x94c45945fb890a 0x193629489468c63 0x502328c4a10da5) (w 0x121423441418942 0x4e00983d488d3 0x1e721eac4890dd9 0x4c41ad465583ce)))) (q (q (q (w 0x11ec289847e86b7 0x361e9800c88f7 0x22fa23fc1530ebd 0x198601882c30596) (w 0x254a33bc01b11e9 0x1e43cb467b892e 0x9bc10382a70152 0x1e7c14981a504e6)) (q (w 0x19fe018818304b2 0x19fc0d281e904dd 0x9ca33fc18304b2 0x2d412c867f0042) (w 0x10cc0c18489034e 0x564139467f82a6 0x61402f81a68d6b 0x1b4e1258500830b))) (q (q (w 0x3c2376c183105d 0xf923bcc0db00de 0xd443cbc3cb01aa 0xa9c154828e8f3b) (w 0x81c3ec8466902b 0x11341a447d98412 0xd44232444d8076 0x3c2414c433104f)) (q (w 0x1c44445483981b6 0x218606a83e290a3 0x1062445c4930d35 0xa4a459c5bb0c06) (w 0x57a45dc0dd04be 0x36c2a1415f83ce 0x13a6274857691e3 0x7247ac02906f5)))))) (q (q (q (q (q (w 0x191400b80110036 0x17d61ff85f49227 0x250a499c2c90ab9 0x1d242b34943824e) (w 0x104c20a8762928f 0xc442049538062 0x1b5601886d49083 0x15e232fc0310cbd)) (q (w 0xc400445798062 0x15f6018857c8013 0x15fa2c3c0310b0d 0xc42c2457f8062) (w 0x16f601885bc8b0b 0x16e22dfc0310b7d 0xc42c145b98062 0x16d601885b48b07))) (q (q (w 0x19d20e9c03103a5 0xc43b146758062 0x165e01885968ec7 0xb4245fc031117d) (w 0xc445c42d18062 0x233601888cc9173 0x1b6244ec0311139 0xc449e46d98062)) (q (w 0x1976018865c927b 0x183a018c0310ea5 0x16c40c64753818a 0x16142de45b18b0a) (w 0x25ae1e0864892c7 0x25c629385290e41 0x6c00880170c59 0x142c23349838e0a)))) (q (q (q (w 0xbbc3cf498b8526 0x13043b149978312 0x15742af85490a8e 0x1f4e0a287d2934b) (w 0x55c13749a788f6 0x103420485f09353 0x26b610484d69357 0x26324b6c52912d9)) (q (w 0xc6c41d49af84b2 0x26ce03689169363 0x12024dac24f0d29 0x125c4da49b782f6) (w 0x26ee207873a9373 0x10a448bc3c1122d 0x26fe0278364937b 0x11e24e0c2e1135d))) (q (q (w 0x54c0d549c38932 0x13dc24c8851138b 0x94c489806d078e 0x8944dc824f0d2a) (w 0x1c9425b838b0972 0xd8c1fe48519362 0x98c06784810bb2 0x5ec13f82870a2e)) (q (w 0x12e40d581a90296 0x95c4c649c78976 0x1a5403489c69393 0x894129824f1226) (w 0x2144356831b0716 0x26c439289b90632 0x12e40db81ac9363 0x16423b41ad8976))))) (q (q (q (q (w 0x6b44aa81b788f2 0x148c13183db119e 0x76414382810a2e 0x26c406684bb0972) (w 0x2144356831b0632 0xc661b18988835b 0x6a2428c183051d 0x96442849898306)) (q (w 0x12e4129858090a3 0x26d24d8c4b70716 0x26cc0d449c7891a 0x1c6c11281831397) (w 0x27361278695035a 0x273e0d6871b138e 0x1c6c4e684891369 0x12942c041ad835a))) (q (q (w 0x1c940d6871104a6 0x12dc1c584b9139e 0x160625289b0835b 0x26224dac129085d) (w 0x244c34a822500da 0x1c944e3838b04a6 0xf4405b406d8b02 0x1c4205bc52b12e6)) (q (w 0x60c478406d80da 0x244e24489888b03 0x89448989b30d29 0x1e82036c06d0d2a) (w 0x158c14a47a18306 0x26ce161877e9227 0x1c6a036c24f00d9 0x12e4326806d093e)))) (q (q (q (w 0x271e036871b0976 0x11ea4e6c52d0add 0x93432249cf8696 0x23141bc869500d6) (w 0x26e64e387251372 0x5ec0d889cb0d29 0x238a4e3c483044a 0x245c4dc48e38b7e)) (q (w 0x12e429884810696 0x245e036871b0976 0x2734396840f1379 0x12e40d6806d0e36) (w 0x271c48b86f7097a 0x1b64d8838b1306 0x6b6229875d08a1 0x1d7625d84b90c99))) (q (q (w 0xad602b80530569 0x1e6248bc4970fa1 0x65c212805500a2 0x11ec36d85310602) (w 0xe2c0f084b908ee 0x7740ec82550976 0x4c415a405180da 0x36c3ac42b583ba)) (q (w 0x1b0c3828425881e 0x2e23acc06d0e5a 0x1d6437b853106c6 0x14425d81dd0972) (w 0x11e40bd891680a3 0x1d7439280510a5a 0x1a5411284bb0972 0x2e6163872880a3))))))) (q (q (q (q (q (q (w 0x9640a9875984de 0x101c2b682b48ebb 0xd2c238836507c2 0x1bdc1c584b9097a) (w 0x1cb410889cc856b 0x89425c84bd0702 0xad2108c06d0d86 0x5f402d87630792)) (q (w 0x17643ed83b902f6 0x27403d8429051e 0x42437b870504ae 0x45c21089070b12) (w 0x454203810d0226 0x14b44e6856d05c2 0x1b7425684b9097a 0xb04164848304aa))) (q (q (w 0x84415e8729019a 0x1264388875d0d5a 0x1a540ee81d900a2 0x1c12028c06d0d86) (w 0xba4189805b8256 0x894028872d013b 0x1284028c06d0d86 0x4b41288644821b)) (q (w 0x1c443ab8452822b 0x12ec25b81e103ba 0x7660958312822f 0x1c1411284730e59) (w 0x7620eec06d0d86 0x774296857705c2 0x89425c84bd0e0a 0x9fa0eec06d0d86)))) (q (q (q (w 0x21d42bd41e184ae 0x1db212ac0db0423 0x11e4296872d05d2 0x1641b186f7021a) (w 0x1b436184bb0972 0x9fe1a581dd080e 0x1cb215ac42103b9 0x1b0c15a84718f26)) (q (w 0x5ec0ee840700da 0x14c425c84bb08f2 0xe2c13f8365021a 0x12e4086847a84ff) (w 0x6c436d8470821b 0x12ec25c810d02f6 0x101c028806d0d86 0x1912028c27f03ba))) (q (q (w 0xc4c086c251024e 0x1b0c11282e90363 0x1b0a13fc06d03bb 0x43618a806d021a) (w 0x2ec14081b50509 0xaf418380db01de 0x4340dac06d0d86 0x14bc37b8517044a)) (q (w 0x1b4361827f0e5a 0x1b436182250362 0x10044d28550821b 0xf941f1850f06ae) (w 0xa4c0c5857f0796 0x74c2dc84330dba 0xa3432e42b5895a 0x55c0ac82b501be))))) (q (q (q (q (w 0xc34137827105c6 0x24e411286dd095a 0x1b0c028871b04b2 0x1b436180b900da) (w 0x114c0a58758856b 0x1ab412c82b50e22 0x1cb429786f7021a 0x1b0c25d84b704fe)) (q (w 0xb9c3b1410d80da 0x1b405c86c2856b 0xba4498872c8173 0x45608a831288e3) (w 0x89438280b90c11 0x1c1205cc06d0d86 0x1b436182250c12 0x8940da81b088e7))) (q (q (w 0x3ba0dac06d0d86 0xb8c18385b9125e 0x12b40f680db0522 0x10b438244bb8336) (w 0xc1c3968577080e 0x12e425e82e105d2 0x11cc4e481b48aa3 0x162605c86ad0dee)) (q (w 0x7cc2da83970ea1 0x111417182e90aa2 0x24e441384bb0b12 0x1bdc23981b504ae) (w 0x43403686c3095a 0x1ab408b84850866 0x2e6028871b0172 0x12e425e82e108e1)))) (q (q (q (w 0x7b40f98444822f 0x89408b81b0836b 0x2e4086806d0d86 0xba4297872c8173) (w 0xb1c186410d822e 0x1dcc2b786ad05c2 0x149c11284b9097a 0x1c94394806d0d86)) (q (w 0x77439640b98172 0x1e8205cc06d0172 0x89404e41178912 0x262204ec06d0d86) (w 0x12340d8c22500de 0xe5e1a8873483bb 0x14438d81dd0d29 0x4340ec40b98172))) (q (q (w 0x43603686c3044a 0x7761ac80df1099 0x16e409581ed0629 0xb8c17381dd0afe) (w 0x43437b88bb03b2 0x1c6c11286dd095a 0x8c03686c300a2 0x101c1db87ec821b)) (q (w 0x1c94293856d09ee 0x27439687050172 0x1b0c25b84b9097a 0x4340d2409d80da) (w 0x1c6c11281831312 0x2e604e848300a2 0x14bc20382d30ded 0x12f4086c56f0ae6)))))) (q (q (q (q (q (w 0xd66028871b0972 0x8941ac82e10229 0x2e434a806d0d86 0x4562d385b88173) (w 0x6c438d435982b6 0x164414741b180a2 0x6c434a44718306 0x2e605c87048363)) (q (w 0x6c2239c2251389 0x274255809d0906 0x2e413f872c8363 0x1ab40a581e084ff) (w 0x1e1442881a5057a 0x27424182250702 0x1b0c05c872d05d2 0x9fc34a818300da))) (q (q (w 0xa8a028c0510e36 0x6c404e8051037a 0x1bc0d5405180da 0x2762df862680db) (w 0x156a05cc26d0629 0x54c13741b18a8a 0x9fe163879a83c3 0x111a194c2db0651)) (q (w 0xd9a1c0c1550686 0xbec4e6405380a6 0xca225dc4b9097a 0x1441c583c7026e) (w 0x12f417d810c8653 0x43625d871b0972 0x12ee016840f0851 0x6ac0be86610e51)))) (q (q (q (w 0x54c12c87bb04de 0x1bc25684bb0d5a 0x1b0c086872d0906 0x1c442508695076e) (w 0xf1c04a87050932 0x14427c84fd0716 0xca225dc4b70972 0x19c36c4329852e)) (q (w 0xa44231889f06f2 0x12b43cf886b05f2 0x24f225ec2590dba 0x26a42a8c0bf017a) (w 0xbb419282bd04e2 0x143c09a84bd05c2 0x1ca42a2892d132e 0x10cc19486ad04b2))) (q (q (w 0x1b7425684a70e22 0x1cb424183c7076e 0x13e438d8705021a 0x12dc25c84fd0716) (w 0x21e42be432980a2 0xac45f85c305da 0xd540f387d90466 0x23140d481a706f6)) (q (w 0xca434a818300de 0x12b41c583c7012a 0x1c6c27e83b70dba 0x12e402884f90906) (w 0x1b0c086872d096e 0x161c2fb410d8976 0xe2e17088788653 0x110e22389450885))))) (q (q (q (q (w 0x22fc256c25b04dd 0x101445f44bb8cc2 0x10442688564880b 0x134601488cc897b) (w 0x16262c385e10689 0x258a2c8c5fb0b09 0x160c30845a78caa 0xedc21787048bb3)) (q (w 0x12dc25c84fd00b6 0x10ba028c10d00a2 0x15f42e1405b8776 0x436118806700c2) (w 0x16fa25bc2e51095 0x6042bf44b9841e 0x3642c345c38b72 0x4ac1f940d581aa))) (q (q (w 0x10401f88088bc3 0x16d42d545f781b6 0x16f232ec18d0c8b 0xa52172c2eb05ca) (w 0x140c233466182f6 0x7760c581dc8a07 0x1a56105821308cd 0xc343cf819d04dd)) (q (w 0x364078419d84b2 0xe7c491405f80be 0x1ab6261855a81b3 0xbc2361c0690355) (w 0xba42b346dd8ba6 0x12d425886c10def 0x69c0af81a88e0b 0x1c46231829482bf)))) (q (q (q (w 0x12bc25a894b0d81 0xb3c0e985cc8e37 0x17f416e886c8b9b 0x1c96095842e8bfb) (w 0x16f2356c2c90d59 0x8446a472984ba 0x12d4259850e8e5b 0x1d5e0f581aa8e6b)) (q (w 0x54c12c814d0e81 0x153415385688e83 0x136c21b86da8eb3 0xb0c256475d8932) (w 0xa2c10a85b8895b 0x2c2144c25d0512 0xe4c26340b181ba 0x10dc26d89c28727))) (q (q (w 0x1264228476d8a5a 0x37606e88768f27 0x1a9c359876d0d51 0x1e4e21b87928f33) (w 0x78a17ac05105e9 0x14428a41e380a2 0x1e8602887b68a2b 0x1f823dbc0510f85)) (q (w 0x1443ef47c380a2 0x1f86028883e8fbf 0x77a3f6c051108d 0x14443741df80a2) (w 0x460288010907f 0x5a11dc0510475 0x14400d401780a2 0x211e02888668037)))))))) (q (q (q (q (q (q (q (w 0x23da1adc05106b5 0x1443c8484d80a2 0x219e02888fe8f23 0x20ca19cc0510671) (w 0x144424483380a2 0x21be028894e9093 0x8da43bc05112bd 0x14432c423780a2)) (q (w 0x19de02886768cb3 0x1f4a46ac051134d 0xf3c393405180a2 0x1a043b6866e8fa7) (w 0x228a335c1450cd6 0x44317466f8a92 0x23de17385bc9147 0x22ca44bc583112d))) (q (q (w 0x141c2ad48ff8062 0x1dde0998776922f 0x1f82482c2591209 0x93c2b988b109c6) (w 0x5c451492f85f6 0x58c19648a38036 0x8dc18f432d894e 0x6c30749318a2a)) (q (w 0xbfc4b749458022 0x257e17f81e2929f 0x147413087650aed 0xf603d803c8ecb) (w 0x9ba4b7c2c70abd 0x127443e49a58a0e 0xafc16285bc90fb 0x26a64d2855c934f)))) (q (q (q (w 0x26c62d7832f0869 0x13a24dcc35307c9 0x15ca274c52d05fe 0x37c4dc49bd899e) (w 0x270e160830e9373 0x57243ec16710f9 0x93c19249c58b46 0x27262118884938f)) (q (w 0x143a055c0ab0621 0x5c4a243118a8e 0x272e105818c928b 0x24c24e8c8bb01ba) (w 0x934040493181fa 0x24c428a8109063e 0x90612085148103 0x135a498c1e70629))) (q (q (w 0x7ec0bc49d38426 0x27560f8826e82f3 0x11f24ebc24f0f41 0x7cc44b41398272) (w 0x4224edc21313b3 0x128c3f8407f80fe 0x277609380f28fe3 0xb6c39c876b0101)) (q (w 0x1dae26f84788e73 0x18e60f187ad0c71 0x1b923eac12d0fa9 0x1c444949df809a) (w 0x278606d884e9127 0x78a366c2e90d99 0xa04143826102c2 0x90e121889293c7))))) (q (q (q (q (w 0x1d1a449c8350e65 0x6f405249e5824e 0x13b42bb41bd837e 0x23f647e883e89db) (w 0x1f8416e84e30f6d 0x78c028876a93cf 0x27a612c899a80a3 0x11ea4f5c06101e1)) (q (w 0x144c22a49ed899e 0xad617182b493df 0x14fa4f8c17b0525 0xaf436f49f38952) (w 0x2276105889c93eb 0x176426349f78526 0x1f1e17e87c68bb3 0x14ea4f4c0db13d1))) (q (q (w 0xb2c44e49f98952 0x50c0a281c093f7 0x62e0c5896293fb 0x2924f6c34b13d9) (w 0x4540ae49ff811a 0x23de17188f6822b 0xa9c2e6c1ed0b99 0x280e1e083789403)) (q (w 0x4cc3d082410645 0xc8e0a887408483 0x1d0621981530889 0x246a27ac4f5108d) (w 0x4a421c40b38166 0x211e09487c88873 0x78a502c6530f41 0x15423e4a07811e)))) (q (q (q (w 0x71411b81c69413 0x8de4458716838b 0x1afa01cc03902ed 0x137444441778916) (w 0xbf40f1488b89b6 0x20de11f88369417 0x114a3a0c4890e81 0x27b20d6c1ad03ea)) (q (w 0xbf44af49ed82f6 0x256624c895885fb 0x20824afc585134d 0x5341374a0d8256) (w 0x26262468988941f 0x2c205bc3fb016d 0x1f0c31c40b184be 0x242e48589e28c73))) (q (q (w 0x1ce23b2c5170ec9 0x6243ec4739852e 0x17f617d85fc8fb3 0x212a002c00513a1) (w 0x4cc040484b85da 0x20a624388288103 0x90a058c3cb0161 0x51c3b242438262)) (q (w 0x1ce609987388ecb 0x274617084071101 0x11da117c22f0351 0x49c1c249e38746) (w 0x284e0a882729423 0x13b24eec06913b9 0x2522276c42305fe 0x252621b849b09ce)))))) (q (q (q (q (q (w 0x1a3a50ac8b70d51 0x1f5a50bc4970922 0x125c34d47d7860e 0x1c5c24287209433) (w 0x2876245870c9437 0x287250fc48b0d51 0x136c42d4a1d8922 0x216e0a281490d02)) (q (w 0x137c32889bf11a9 0x4419d48d583b6 0x165a4dfc0170036 0x89c3c74a21857e) (w 0x288e0468120844f 0x23409083a50149 0x2896039809e874b 0x1dba3f8c29d0fe1))) (q (q (w 0x1dbe0ac86b50686 0x3e6201859b01f1 0x952201c25b04e1 0x36c4a384cf139e) (w 0xf8a2cdc0db0cc2 0xf2c05885ab01f2 0x19c15385b1031a 0x20e43bf820b00c2)) (q (w 0x2d412c89af0526 0xf2c2d840f981b6 0x273e4f687548cc3 0x18ba4f6c7950a86) (w 0xbbc3304a27818a 0x2d4440854307c6 0x24c413a466181b6 0x36c4f64931858a)))) (q (q (q (w 0x28a624f89ed881e 0xcd2515c04707cd 0xd1c1c680170036 0x28be095830e945b) (w 0x1d5433a839f0a9d 0xe3c1bb454f87ce 0xf8c10982f88ceb 0x22e22a7c54f0eaa)) (q (w 0x28ac3304a318302 0x6aa330c0db0a86 0xe3419b40b98172 0x241410585b09457) (w 0xdc01980a0920b 0xf241f14a338692 0x218251bc413146b 0x5f43cf48618796))) (q (q (w 0x37c4464a3985de 0x223612c81e081bf 0xd924b3c25912cd 0x5140a484810756) (w 0x12540d54a3b802a 0xa5c1904a3d82a6 0x1ac3234a3f849e 0x27e614e89f89483)) (q (w 0x253a521c205117d 0x12541c04a458846 0x291e17d897c8703 0x29260c183511035) (w 0x13ac0ca83610901 0x20c417089bc832b 0xf9a275c0db04aa 0x36c27589bd880e))))) (q (q (q (q (w 0x292e17685bc89d7 0x282e4be8a451415 0x1f724d1c2e11345 0x8fc0f147dd86a2) (w 0xf2406d83e2948b 0x1960328812949b 0xbe44e9c9d30ac9 0x20a438c42f98a0a)) (q (w 0x83c3a84a4f8962 0x293c414882f0b76 0x120628c84808ea3 0x161a275c35109d5) (w 0x1ce2414c0bf017a 0x1b243598739819a 0xf7c2324a4f8d02 0xcbc23543df8a12))) (q (q (w 0x124435e432f87be 0x150c22e83e687bf 0x2946245872088bb 0x213a529ca490d7d) (w 0x19c44c484f90ea 0x2266014837690eb 0x2956418828d08d9 0x954418856307cd)) (q (w 0x19c1bb4a5781b6 0x22cc301857d0682 0xf2425883a10832 0x15ec05a883107ce) (w 0x1e741a880db03ba 0xd06174859a83bb 0x10660b7834708ad 0x180e11885830b81)))) (q (q (q (w 0x2642459c3bb06f1 0x15a252cc06f0256 0x20aa52dc54d05da 0x1234233482b825a) (w 0x21a2259c4b30962 0x2fc2bf486989ba 0x170e0be85c294bb 0xa4a52fc24b03c5)) (q (w 0x2f405f85c30db2 0x62442f4a6184b2 0x144428b82ba94c7 0x3cc488837894cb) (w 0x88611083009223 0x1bc3dd82050355 0x5c1b3430182a6 0xd7436d4a678746))) (q (q (w 0x8407746db89ce 0x8ac43d402181e6 0x10341df838690f7 0xb0411485bf1102) (w 0x258418783130592 0x164c45085b894d3 0x10dc24d847694d7 0x1643b64a6d8a52)) (q (w 0xb2c5074a6f8eba 0x5bc42c880a941f 0xfc020846a90b3 0xc4a020c5fb01e6) (w 0xfc4b145fb8bfe 0xa5401080f304ba 0x17fe43c85fb0522 0x19924b1c49b08a9))))))) (q (q (q (q (q (q (w 0xb1c0f04a71899e 0xa5c3ef890a94e7 0x29d6016868a8fbf 0x29ca53bc41d1145) (w 0x93c4fe4a7384b2 0x51400a813893fb 0xba44a341398292 0x5240a1845294f3)) (q (w 0x29ee146873e8293 0x25d253ec39d0ec5 0x48429783af0766 0xd9e1d183668767) (w 0x1dd60a181470ee9 0x194a4bac34d07cd 0x1dd432948fb91f6 0xaf416388fa8eeb))) (q (q (w 0x162a47dc143028e 0xfec1ed458b880e 0x2a0603e810894ff 0x3d2541c50507c9) (w 0x15f2542c0f309a2 0x1a540554a87817a 0x79c1ac40ab8866 0xc3c157865f0346)) (q (w 0xc00380ab062a 0x67c49f40078866 0x151431385a302b6 0xc16885bf0b06) (w 0x155c22240ab8556 0x6d449282d10156 0x1cd420080070556 0x3bc05e80ad0a1e)))) (q (q (q (w 0x25c2003c43301e6 0xf6a055c7611492 0x56e14380ad889a 0x14fa0cfc78b03c1) (w 0x26620adc52302b6 0x1fe452741a38536 0x7861fd86fd0e16 0x1a041e088330c95)) (q (w 0x12ac0e242af8536 0xa6c02e881b02f6 0x76c1fd86fd06a2 0xde405d86810fbe) (w 0x1c2c35986c9055e 0x1bf41a88717090e 0x12ac44341c587f6 0x174035864b055f))) (q (q (w 0x4ac40d817b01e6 0xa6c06d81e1038a 0x1bf41a8870b0d66 0xa6c15741c587f6) (w 0xabe0958a4e83c3 0xce21acc9910df9 0x1a041ac805d0ca2 0xfec13b87310536)) (q (w 0x78213bc7310346 0x1da431180710326 0xa6c0b2864b04ee 0x36c15787470e62) (w 0x1c2c37e81c50e42 0x1acc0b381a307f6 0x1bc4c841a38e62 0x7861fd86fd038b))))) (q (q (q (q (w 0x9de13c883b0e61 0xf4419cca490df9 0x2ac29f435987b6 0x9f434d835912aa) (w 0xce213cc1f904f2 0x1c8434d827907f6 0x1c8213bc73104ee 0x78434d42799492)) (q (w 0x192c14c81de83c3 0x78409581290d92 0x21a20f0c70b0d02 0x25cc311427d86ba) (w 0xf6c5168871083e 0x1bf401683d102de 0x203c34d43398d36 0x222c4ae435981b6))) (q (q (w 0x9ec1ac8338889b 0xce645b827884f7 0x7540fa81fd0ce1 0x1acc0f0827a86b3) (w 0x1d6c0ad828084f7 0x1cc406d880102b7 0x12943f4453f8d66 0x1a6c29f86fd005a)) (q (w 0x68c13b827b03c2 0x56a13dc7310d66 0x4ac3648299019a 0x68c13b81e104f6) (w 0x56e38587310d66 0x1a6a0d1c27f0e65 0x129401c41e18672 0x1bf41e88539015a)))) (q (q (q (w 0x1a6c13480ab03c2 0x123c3ee40398e62 0x52c0d186c88157 0x29c1d4809e83c3) (w 0x222c27c4277826e 0x9ee0fe81f506b2 0x1a0413d85370f41 0x784134817303ea)) (q (w 0x9ec226827884f7 0xe434d83fb0dfa 0x8b447b40398e62 0xb1c12086c8845b) (w 0x1a04399879b057a 0xa740f042418296 0x10341f341e18482 0xc9c0fc85148483))) (q (q (w 0x77e09a81df049a 0xe20fcc29d13ad 0x29fa01cc73103c2 0x38c31141e187a2) (w 0xe40ad427b81c2 0x2ec3af86b28073 0x28b20adc0cd0296 0xce6528853104fa)) (q (w 0xf441ed803b04f5 0xec41f8403b82b6 0x237c2144359875a 0xd6433b437386e6) (w 0xcf41b983b709ee 0xe40568339089e 0x56c1e883db0076 0x1bc464403b8e16)))))) (q (q (q (q (q (w 0xce61db8500815b 0xd66298888b08ed 0x22221b9c3d70075 0x294421b835906ba) (w 0xeec20d842886b3 0x7a42df87630c16 0x1bc0d3806d040a 0xec609488aa875b)) (q (w 0x1cac1d88927085d 0x4821d8c3950dd6 0x49420f808d0a2a 0xec440f842b0c96) (w 0x1acc4b786c9049e 0xe541d6869b02ce 0x151c2a482bd1112 0x7f439985590abe))) (q (q (w 0x1bac3958681097e 0x1c2c1ac83dd0296 0x6e41d243ad8072 0x20428a82531112) (w 0x4a4095864b0d92 0x462040c681024a 0x41c28a88890126 0x4ac04086c90fc2)) (q (w 0x3ca040c681024a 0x29721d2c0610086 0x187c1d2875f017a 0x11ac232820f09b2) (w 0x101c2e583f90696 0x58c35980810856 0x52c375816702d2 0x2b434d408187a2)))) (q (q (q (w 0x144c21887210102 0x52c1d684510f26 0x1c2c1b9815b06b2 0x214439040818072) (w 0x4f434d86b30a62 0xb8428a816302da 0x107c04681210236 0x4ac32586c91112)) (q (w 0xf4434081250252 0x56e040844b0e16 0x120c05684a70d35 0x2040a585310e42) (w 0xa4054858886b3 0x20840c2837701e6 0xfe434d834b00de 0x10ac1dd8407094e))) (q (q (w 0xf440a586eb085e 0x204241870b0876 0x24420adc35902b6 0x56c390418580de) (w 0x1a6a040c0810932 0x5bc0b486b312ce 0x56e04080d104f6 0x1acc23e825913e1)) (q (w 0xfb40688167093a 0x10dc01d808107d6 0x246a13dc15b0e42 0x9ec21b84991412) (w 0xfb41f5815b0e42 0xb201dc03b0102 0x1fd445f408187ba 0x26a403683010586))))) (q (q (q (q (w 0x794399872b0346 0x52c04086b302e6 0xec11b869b0e2e 0x232a040c70b0072) (w 0x56e38b87211436 0xdb41b5891d1221 0x192c470888882e7 0x4ac21783c10347)) (q (w 0x7ac18a41e58e16 0xdc4217423783e6 0x161406980f304f7 0x23dc4e184c886b3) (w 0x8dc1ac86170b7a 0x11a4020833f0686 0x1c840ad8433124a 0x1bac395812b03ca))) (q (q (w 0x1a2438b870b0296 0x10aa0f2c0390076 0xa2c23543598bea 0x143c1b8836b01e6) (w 0xd642158401085e 0x24dc2bf80090be2 0x3bc05e8a4e86e7 0x16c1a1837301a6)) (q (w 0x116c219804102b6 0xf740a586eb0e56 0x20434487170e16 0xdce0f280390076) (w 0x1ff2188c3590621 0x9ec223435980c2 0x29c01a817884f7 0xaf409989c6806b)))) (q (q (q (w 0xb843648a4f0f36 0x5e604081e50296 0x135426482890621 0xf042f88085046a) (w 0x18542e2858f0772 0x9ec1bc40858c3e 0x11142238173010a 0xf441ee814b0e56)) (q (w 0x1b640f2870b0336 0xdcc39085310012 0x1a241ac817910f2 0xe401d87170102) (w 0xa5c35940098dd6 0x17407481c70ebe 0x6e414b8034810b 0xf04325813503be))) (q (q (w 0xd2c0428379076e 0x5ec250824f08fa 0x242858431051e 0x1b24385814b0d02) (w 0xdcc390853103ca 0xec040868902f2 0x106c21540098072 0x1814004837d06fe)) (q (w 0x1c2c1ee86eb0db2 0x19c4098a4e8013 0x260f280810012 0xa44079850b04f5) (w 0x1c2c0a581790012 0xe401d86890e2e 0x1e6c16587328013 0x2401ac14b149e)))))))))) (q (q (q (w 0x2272004c1e50102 0x39c1488293006a 0xabc3af82590f36 0x52c39581e50012) (w 0x28fa004c0810e16 0xb6c0b086810a2a 0xee1e98920806b 0x26bc14989fb0f35)) (q (w 0x96406d83030e56 0xd4359814b0e66 0x170a01ac0090dfa 0x2f405f80818586) (w 0xa4c3af879b141e 0x1bac39586b304b2 0x1a6c06d87330296 0x157c15e88aa810b))) (q (w 0x5ce3e68793097e 0x1a6c0bcc8470e15 0x29c1d488888373 0xf1444441c7813e) (w 0x15d43f280490146 0x15d40dc864b038e 0x93 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114371378741267),(3,17282053283485685419283165918626234387),(4,139652406485118),(6,125358822563987),(8,1687685),(9,9187514495383337353363),(11,1687687),(13,1687699),(14,657604719426961424),(16,2147663877),(22,1026920227353051177),(24,314468809833471633322033012780),(26,1144020419566936190),(28,139649050722424),(29,118760410620051),(30,7231862348606625349765),(32,36573843430036157654892551),(36,628942455222701822915321511958),(40,609136625549358421578226147490),(41,126457663250575),(45,6510190624),(47,47831507435527),(50,29139809861637),(54,57177826205732),(60,468430992672219143),(63,6936754982421592703109),(64,20771337532983820851159295846537904132),(66,9371756729747429638231),(78,1652879341253935148),(85,56630687858729),(86,57181517193252),(88,47830500802579),(89,609138741206458775317888958598),(90,67),(91,1121522765952377038),(92,257511175171498902040569094152),(106,1842020080779714564),(108,572025878461669447),(110,5838979091),(111,47832111587335),(124,459414994304696340),(134,163422896224259110650398244873),(138,262473513614020486333089488900),(139,463926290513526825),(156,1108013067185864867),(157,9372053999211693686962),(158,9372053999211693637787),(159,218259904036963),(160,1108012515215138985),(164,129757943210147),(173,76775276074692851381338148),(174,10773348923201055662084),(175,722988418703555085364703068164),(184,810742502202318980),(185,5152304036843909299273314157436944),(186,1026915284316102788),(187,1035933475532513344),(188,1143983577336299537),(194,609133602644441471966393999392),(197,2150190453584585906418744278794244),(198,10847144907794660253702),(202,9076838540037728886919),(203,95668787273862),(204,126455515504774),(206,292768064666509353),(207,563005482785480745),(208,13429792702690895691820),(209,1144041313374552080),(214,71335183677961894102442152),(215,75264709141079201391853767),(216,69827377856572),(218,468429893160902701),(219,9076870068535266394247),(222,70427603671345663134802062),(226,5838807072),(233,1806001728584532012),(235,1026939476390346884),(236,53330676531248),(238,567510734566326359),(240,136903627669652),(241,102266259734690),(251,216060880781411),(252,136902151053474),(262,3355828239),(264,47833453936662),(272,1144045709878091962),(275,571992889958408224),(278,14905446628856175140881),(279,3837215523849904463880),(283,59927746158624),(285,869296994543485073),(288,436896997912920086),(289,95119098388615),(291,9408947493957323702462),(298,5839044670),(307,102266662445202),(315,7637821338010592051336),(316,1144040757645729833),(318,9076843046387612049615),(319,68723839246372),(346,262470492037476332793661743148),(347,136904097587350),(348,1130525566757953671),(349,1126004373065261234),(360,37480611392548597437677612),(361,6912983127),(370,14905541226988472623148),(378,1148524020670759074),(380,13503588675189469765710),(382,140200551743650),(384,468429890140889129),(386,57179973910569),(396,9076838537839242788999),(401,2576128482901506729126833940480006),(404,27204004155144888637243396),(405,80273342496835),(406,125907236135081),(407,60814736648292622923026492487753121862),(409,140204444541112),(410,887298196832829572),(411,896305396087570564),(412,129757942775889),(413,124804368744580),(416,1044962115666501697),(418,1459221259950268420),(420,15302434948),(428,262151),(429,118209312333959),(434,117661570228358),(435,126457864577158),(436,126458200121478),(448,55531914207237),(450,2147647505),(451,15053020595190753755202),(452,932334193106534532),(453,1564691),(454,1687715),(457,1639370194458026028),(459,468430992404308006),(466,2617507847),(473,77077212323189069018562710),(479,53331481591825),(487,1024107),(490,60480052568105),(492,8560320698775277699221),(495,1026926276277772352),(504,999917878962077846),(505,562985691710398496),(506,9076770979996205965462),(507,3285287),(513,32989308690452),(514,314468808874110320605791567888),(524,1062975421308903557),(530,69825498636353),(538,544992186539229222),(540,53329065574417),(543,27491079413798),(544,572025876515348512),(545,722988418740655753939327975428),(558,472934592031678486),(564,544994935452770340),(567,69825901371479),(568,468430990793490473),(569,6530615831983322112008),(570,6308945990),(573,1071984270166769830),(575,55528894308372),(576,9261373541367915528358),(598,68723436593188),(601,544994385696464934),(603,69826370871355),(604,15089936610131060293671),(605,2535563663089555993019238494535696),(606,572024229798355023),(611,1639370194458083372),(614,15906668716),(616,2545947948336170573830),(619,1648378493358686254),(620,1648386740299874350),(628,1148555359436914863),(629,140194712707159),(630,1148555360443424943),(631,1144045712428351662),(634,9408947491206262562978),(641,554003234286264358),(650,106115691282594),(670,16711868600),(673,51682885287958),(677,68723839295520),(679,38387158331941711203450884),(680,2150190453584585937947240675246101),(682,544996034964398118),(697,140203706269886),(698,125355601207437),(700,1751936540138848260),(701,5839142982),(702,1769950938648330244),(703,1787965337157812228),(704,56631157776425),(705,1751958533056086060),(706,1823994134176776196),(707,1842008532686258180),(709,122609573044256),(712,1002768005627685544232784904196),(713,68723839180832),(714,3252501),(715,14905446628855839596585),(716,3318037),(717,1044962115666501694),(720,3318049),(722,3219749),(723,170158797841034064484128716721079984373764),(724,3350821),(726,3252519),(727,495453140528439366),(728,252559716987521837668862312452),(729,3350823),(730,1769972931565568044),(731,14352044320389790793794),(732,1783483730447679532),(733,14499618272979467206722),(734,1819512527466643500),(735,1842030525603495980),(737,262463237744544753136515039236),(739,468429889805295621),(741,468430992672809039),(742,37480611406061045989883941),(744,3350845),(748,32947139744644019507281964),(750,3252549),(751,3318085),(752,563003284097843253),(753,140204444549336),(754,572024229395554366),(755,57181114761233),(756,1108007568553853078),(757,33539064479766),(758,262470492332655769768214151186),(759,14942340130748496445506),(760,14610298737421724516418),(761,1787978535861379090),(762,1801492083522560018),(763,5838544903),(764,3318097),(765,292768063793922070),(766,1148553159809441954),(767,32038969482773466383122454),(768,3285359),(769,32038674262801896899411984),(771,3318111),(772,53330676514864),(774,80273342496875),(775,756685010740740136),(777,1026900988382969956),(781,864771401797632064),(784,80273342496892),(785,1143994578694602878),(788,963850593599782998),(789,1035908187637710950),(790,80273342496864),(791,810728206269186100),(792,140200686092433),(796,1148517422460141730),(797,16644685944),(802,1328620168083259436),(806,1121527164670107874),(810,563007134804353069),(812,1148517422661386385),(813,140204444541154),(814,262474118076930293647676858374),(816,4685932413567103205380),(818,572025879535558743),(820,16711868585),(821,89618654216292),(822,109410601730128),(823,68726054076475),(824,9372008966515296960686),(825,1035926876180766772),(826,468418896635412488),(829,126455112474729),(831,477438192128532521),(836,1144039658134380649),(842,468430992672546863),(848,1026919679208005684),(854,563017030409134125),(858,454892702778163205),(859,125352648056937),(865,468400752277356561),(870,131400163344449),(872,563009334029361188),(873,1062977069368320145),(874,2150190453584585897409895756611588),(876,218257487486980),(877,9408884439714182652111),(878,14462814842529937571886),(879,7121289990348714803263),(880,6493974569610265067601),(882,1116972980930379896),(884,69825498669118),(886,56631627538473),(891,69827176546369),(898,12885942379),(904,499956188252192790),(909,105561505751093),(914,6510215233),(916,1819512526996881452),(918,468396903785209861),(922,7181320242),(923,101167217877125),(924,106115020169378),(925,69827377741886),(926,468430990793293846),(927,56631157776406),(928,486445391383273513),(929,5838733332),(930,1148545463832068262),(931,2147663889),(932,8254898198),(933,51682885394454),(934,4161183766),(935,311992929939422362203222278210),(936,4665266200863350616088533407465538),(937,756686660008181800),(938,572017632124526614),(939,4021858607171692167176),(940,69825297096763),(941,1112492474403037332),(942,140203236565190),(943,3557064724),(945,262470492037476332793191841836),(946,9408839381174900383916),(947,136903694934200),(948,103366442524819),(949,9076843046387410395302),(950,140203236565158),(951,468429890140667909),(952,140204444549304),(953,1121531562716209321),(954,12349366324),(955,10805051408),(956,5838807060),(957,140204444418232),(958,69823350751254),(959,4026966036),(960,8523849788),(961,69823350833184),(962,69823350849574),(963,69827377504309),(964,76774685648313290471948430),(965,8389099571),(966,274854729019115366590001463342),(967,571992890025566240),(968,9408947485158948569250),(969,129757876101316),(970,69825498636358),(971,5839044627),(972,6641575533349660557364),(973,4026966052),(974,6912925715),(975,4161183782),(976,106115221553314),(977,69823350874150),(978,8523227183),(979,6510329921),(980,16712007895),(981,101716705206406),(982,1148555905367113890),(983,562985691106377760),(984,1071984268556165296),(985,51682885484566),(986,797205857883824160),(987,1071984269965263020),(988,10133700616),(989,454892702174330888),(990,55528894308390),(991,8523849836),(992,53330676187144),(993,103915996954786),(994,55530035380265),(995,1148539963320828054),(996,22542136033297),(997,8191327264457340993574),(999,68727664648261),(1000,57177826205734),(1001,107),(1002,6510092305),(1003,4538191810746502094868),(1004,57181517258799),(1005,563007134804615245),(1008,106115557081250),(1009,8389287996),(1011,828761849185280148),(1012,136904768676024),(1013,8707709976289488437393),(1014,869298094524874912),(1015,11275468809),(1016,136904701386921),(1017,69825297104947),(1018,794641),(1019,436893149622231072),(1021,963849490866184201),(1023,7121298999747529801873),(1025,9187586561772864725126),(1026,3557081110),(1027,9194176534),(1028,47833453740054),(1029,1044961022799282309),(1030,71939646587759314225987749),(1031,2751725590),(1032,69825498636320),(1033,29139205685253),(1034,4094124070),(1035,7674638263316085088398),(1036,68723503702036),(1037,5839044646),(1038,7674624745369370738828),(1039,6510329873),(1040,2751725588),(1041,9371909852130196578344),(1042,1148553160883421371),(1043,495453140528414807),(1044,1842008535035191302),(1045,436884902009708561),(1046,118761685811348),(1047,56631627538470),(1048,4058752127208035762198),(1049,869295895300292753),(1050,140204444524728),(1051,936844940499099784),(1052,5838635016),(1053,16711999672),(1054,869298644079460476),(1055,9408947485157673500834),(1056,314470321470415540720478142508),(1057,1044961022799421613),(1058,136904701575352),(1059,53329065590801),(1060,106115355779234),(1061,8523726907),(1062,1026939476390822036),(1063,56630687809558),(1064,56629010014249),(1065,1148553160883462334),(1066,1022420481855627428),(1067,140204511650014),(1068,8560320675683117465733),(1069,127558852305022),(1070,1040457422433992870),(1071,495453140528439334),(1072,6308945939),(1073,968371786755506323),(1074,8781650092566125265041),(1075,9408947485158680207522),(1076,9076843046387611984070),(1077,69827377872958),(1078,9408947485158747242658),(1079,1148544911525945506),(1080,14429888659),(1081,4161232934),(1082,57181383213061),(1083,58337681405932864185581713),(1084,507923),(1085,562985690569449504),(1086,1040457421158785193),(1087,69823350931488),(1088,6308945982),(1089,136354408882296),(1090,13825998912),(1093,16040910974),(1094,55529364168745),(1095,16711999703),(1096,1148524020469465248),(1097,1121522213645697148),(1098,14362984534),(1099,32038895677780574549164076),(1100,468412845562855429),(1101,932341890627543180),(1102,38085074315869460290175015),(1103,119688342092277903713206338),(1104,8389140539),(1105,13825900596),(1106,8389099579),(1107,1117010915222388856),(1108,69827176046639),(1110,1148545463832150192),(1111,68727664451629),(1112,140200686092464),(1113,468427692728434696),(1114,486445941273698372),(1115,16711999704),(1116,2435204416456364179460),(1117,5838782483),(1118,68723033915437),(1119,32038895664264827462058000),(1120,140203236507838),(1121,468430992873545735),(1122,57179973926953),(1123,572024229395554336),(1125,468430992873914404),(1126,2435204417556077133828),(1127,108312969494662),(1128,569517405508739995734220275814),(1129,2751725575),(1130,574474001590633498625774551209),(1131,815233455969321084),(1132,269902968788186869195566759980),(1133,123314344747334449559617602),(1134,14966071328),(1136,127008023109777),(1137,33551602663459632861003820),(1138,68727664681037),(1139,106115624304785),(1140,7674638256168252850309),(1141,113809185407112),(1142,6510207008),(1143,69827377741889),(1144,6308945958),(1145,108308875231240),(1146,468418343120994309),(1147,1819512527936544812),(1148,140204444541150),(1149,89618586804285),(1150,1148553159809269922),(1151,2150173131189928839054456693186604),(1152,122408425186410819356295234),(1153,980486898419940577872737484862),(1154,16949421718935311118204895954779389956),(1155,564557484106178380711456882836),(1156,77078245480477032680317118),(1157,6936804533563708219540),(1158,1130504673687797908),(1159,9076798001593969721415),(1160,609133602644441471966393925640),(1161,572018181947047958),(1162,869298094524858513),(1163,68726724984883),(1164,8389492827),(1167,15436906723),(1169,69827377872990),(1172,4612154448320548937796),(1173,936844940499099788),(1174,563007134804754509),(1175,1148539963723554978),(1176,292763115857379348),(1177,68727664549933),(1178,468430992605569092),(1179,3837386691975785865248),(1180,56629211316271),(1181,56628204453895),(1182,2150190453584585924434242635448324),(1184,136905708314840),(1185,35738154803217),(1186,13825802280),(1187,69826370846742),(1188,1148554809681158351),(1189,563017030878896181),(1190,131407076188294),(1191,17114579119),(1192,7010550965915685666961),(1193,2576128491667288936085707345477676),(1195,7674638263316085088392),(1196,129757876101284),(1197,815243901531111464),(1198,136905171460325),(1199,2150098845719558045365482201071620),(1200,53332421566496),(1201,9187519006130528878756),(1202,712771),(1203,56628405936150),(1204,53330676203540),(1205,79173159493713),(1206,136904701386933),(1207,68726725025845),(1208,136905774579814),(1209,136904097587335),(1210,51682885623830),(1211,136904768684247),(1212,53881573187643),(1213,8187830325),(1214,17114456254),(1215,544974042382540808),(1216,8120721449),(1217,1687648),(1218,9187519006123884519486),(1219,869295895300423828),(1220,544992182982221832),(1221,495453140527923222),(1222,5838979122),(1223,140201759989950),(1224,5838733320),(1225,572025878663061569),(1226,74357129229057803783684231),(1227,69825901010991),(1228,136903694680233),(1229,69823350849558),(1230,8006774238283755307172),(1231,1121531562716307637),(1232,490949539357368390),(1233,140195182403647),(1234,67623992074276),(1235,14905446628856040955950),(1236,68723503702052),(1237,119687567288493311217205314),(1238,1648378493358686257),(1239,5838979125),(1240,906210194384796718875747663942),(1241,68723436593172),(1242,6510215185),(1243,9076870067985174806567),(1244,5839142919),(1245,572025878663061566),(1246,122601385541654),(1247,1859790),(1248,12818505781),(1249,562985691710447648),(1250,14315123785353289572356),(1252,140202699391040),(1253,10847144917140509089798),(1254,1148555359906750654),(1255,574473998380395573308752715798),(1256,14966841431),(1257,110621398517228527652814911),(1258,490925348289396781),(1260,32947139582506186584784942),(1261,274855635860936928313903366196),(1262,35736879546385),(1263,9150337241971252297848),(1264,6912925778),(1265,74357719601440902302277839),(1266,4362256401),(1267,77077581316609641717039266),(1268,69824827367477),(1269,1476558855),(1270,1044962115666583639),(1271,1112516666678870180),(1272,11207589910),(1273,9187586560124268249257),(1274,7121271971551084273725),(1275,311992928795602618697516417046),(1276,1121531562514981033),(1278,1044941228771451043),(1279,7674777876553801015432),(1280,37480611406062145702838309),(1281,468427692258238472),(1282,869295895233298484),(1283,837764099563708551),(1285,140201625485474),(1286,53330676359188),(1287,562979093835259945),(1288,4362240017),(1289,238718270792957957),(1290,1121515066551484468),(1291,125355600846953),(1292,1144006672785547369),(1294,126459139006569),(1295,1035926878462746676),(1296,122105418783588687511167017),(1297,8191286718314249896081),(1298,53198971783196262018416773),(1299,810729855536627764),(1300,1121523309331882071),(1301,927850934444277892),(1302,15369617605),(1303,53330676531260),(1304,19949194669694073784385540),(1305,8412652154646682542222),(1306,51683154124822),(1307,69825095983126),(1308,69822545518633),(1309,9076870067984973611171),(1310,454892702644117512),(1312,136349106503689),(1313,32038895664264827327799312),(1314,837766849014022289),(1315,17114456257),(1316,6912925737),(1317,14905541226988338266156),(1318,6308978775),(1321,1035933473250476073),(1322,4058752127208035762239),(1323,572014334193623110),(1324,53332152950825),(1325,8523595835),(1327,837766849148240017),(1328,982956430162043181591093911573),(1329,495453140528439343),(1330,135802438254779),(1331,15436751047),(1332,2535563673064448460008581669060625),(1333,14610384314609864917024),(1334,1121527164602982598),(1335,140203236565127),(1336,1076430138319315031),(1337,563005483121025065),(1338,8412679167448890220630),(1339,1148540514955853876),(1340,69826370871318),(1341,463922444504653863),(1342,2150170653798176453410861072367660),(1344,6936754982421592703121),(1345,67625804152854),(1346,2545947948336774447110),(1347,14499438108649581494276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731187,get4 s2731187 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731187 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf422783390609 0x5cc39941b98932 0x1240b681b902f2 0x1c840798225024a) (w 0x52c524806f00da 0x2864042869b01b6 0xe400480350dfa 0xc243a4855c806b)) (q (w 0x1bc03680f30616 0x1b24399814b092e 0x1bf406d8039006a 0x59c35940498012) (w 0x52c368896f0e2e 0xdb445c8838810b 0x95406e8295008e 0x1e74002417381b6))) (q (q (w 0x16d41ac85850b56 0x5cc173830711ee 0x19144e541738686 0xa4414989b905ce) (w 0x111c22d850b0a12 0x56e38b872b02b6 0x151c3a4834d0569 0x5cc3f1855d07ca)) (q (w 0x1c5c26184c102b6 0x1bac395826902ce 0x21445080db0296 0xd436480490d36) (w 0xe400486fd0e66 0x9fc35981670d12 0xe439980350d92 0x26024869b0296)))) (q (q (q (w 0x17dc41c80050181 0x16642d589cb0002 0xb8c14988f70b6a 0xd606d829105ce) (w 0xa4201cc49700d9 0xe3c1a2404993ee 0x56e334829e810b 0x7020b9c43712c5)) (q (w 0x9d20bcc297049e 0x29b20dcc1e903ce 0x6be21b8971035e 0x71e11389010b79) (w 0x1ea20efc4a70a01 0x56c29e41e5894a 0x8d644d84ee82b7 0x1e8213ac1371229))) (q (q (w 0x1abc293865309ea 0x9ee35785270a76 0xa2629388530c99 0x170a157c7e10649) (w 0x279c45842b584ba 0x196c437849f086e 0x292435443078ca6 0xa7434183070623)) (q (w 0x9ee35786a304f6 0x149c183c4210bf9 0x9ee357827b0ca6 0xa743418a491429) (w 0xbbc44b43398d5e 0x130c39d836d85da 0x151435585590aba 0x9ec35986b10606))))) (q (q (q (q (w 0xdf64a086a686e7 0xce4351852b06e6 0x22dc35743738d5e 0x158c1a587ca871f) (w 0x122421983d508d6 0x101c1c786a90306 0x1a0c19c86a306e6 0x1abc13d86b3053a)) (q (w 0xce4351852b06fa 0x1bb435143398d5e 0x150425286a70a7a 0x1aa21b9c3390d5e) (w 0xce43578373108a 0xdcc4cc868286e7 0x281219cc6af0672 0xdce357824f053a))) (q (q (w 0xdcc341883b0621 0x1abc19c83fb0d46 0xb7426f87b68623 0x27b4354437d8fc2) (w 0x1a8c18885371492 0xce413d86b307f6 0x9ee1b986830d5e 0x1fb411ec23d0fc1)) (q (w 0xce63d081330623 0x11dc23c80590f55 0x9ee13d86a480b3 0x1acc2978653060d) (w 0x9f6298827c86e7 0x120c50f838f9146 0xeb609480f48753 0x1efa1d4c3a90d41)))) (q (q (q (w 0x12641c743b1897e 0xfae5168450871f 0x22e2200c0e10c5d 0x60c149872d04be) (w 0xfc434f80d101e2 0xea41bb834b06aa 0x1df220dc06f067a 0x1842bf44478306)) (q (w 0x14344f8444b80ce 0x1d745378364889b 0x1196392869c889f 0xedc1e289b50c69) (w 0xdb2235c8a30d4a 0x4ac534436d85d2 0x25c01280f48987 0x1e449d402580c6))) (q (q (w 0x1e620f88a280c7 0x15a204bc49904f9 0xee4214427d93a6 0x276c49144c98822) (w 0x1cec3c082a70ab2 0x2bc2f644d58a8a 0x4ac43f40af87fe 0x14cc13d815a89df)) (q (w 0x13d60658a2682b7 0x218a200c0e30801 0x7b422440ff81fe 0x12fc12881de8893) (w 0x1a0c31a86b10f7e 0xe3c354841b0bce 0xcf40ad86af0752 0x10aa0efc6a508d6)))))) (q (q (q (q (q (w 0x1a0c152812b038e 0x94c12881e30d3a 0x28cc05382190496 0x18d401980370262) (w 0x1aac34f85e70692 0x7cc260833d0ca6 0x1ac435387810f7e 0x1a941d4846b03be)) (q (w 0xf6c0ad86af00f2 0x1a542b340a787a2 0xfc41af88a2838f 0x29c27a807901c6) (w 0x77e36c85f0814f 0x1194451824d13fd 0x179c31a813108d6 0xc14341837b00ba))) (q (q (w 0xfec35783a90d4a 0x11ac0504219814e 0x4c402e88a3011a 0x46a1c7c06b0c6a) (w 0x1004098808d020a 0x228c035863500f6 0x28943174105871e 0x3ec28a824300fa)) (q (w 0x228c046811b0242 0x34434e8635049a 0x3c4092812b0252 0x1a94329810501ea) (w 0xb8443985b8820b 0x79c3ec81210db2 0x2b44c4808d0056 0x14c435488a30306)))) (q (q (q (w 0x18d409280d107f2 0x10e441080f10696 0x414341806f118a 0xf44355869f0432) (w 0xfec35783a90d4a 0x1f444d4105814e 0x3f411088490a2a 0xfa408d8121076a)) (q (w 0x866046813107da 0x3c403d805d0141 0x28609880d10802 0x1ec474892b14bd) (w 0x3ec07e835f0c5e 0x864050811b07f2 0x15841e88653011a 0xedc4518131014e))) (q (q (w 0x1a9408283c10c6a 0x1ec13b88a28143 0x4162008073049a 0x13bc08dc1e90625) (w 0x88609582e90bfe 0x28c2121c1290e8d 0x226a1c7c29510f2 0xb8408f80fd0476)) (q (w 0x1ec451808d071e 0x18d408281350d06 0x7c110869d0486 0x1aac34f80d10802) (w 0x41635280a10ca6 0xe3e090808d1145 0x424088846b0145 0x145411d807d05ba))))) (q (q (q (q (w 0x4ac34e838f05e6 0xe3a051c653024a 0x18434f88b90716 0x18d4051802101e6) (w 0x1a9405d81050486 0x90c31a81310142 0x11454240a38d4a 0x4261e085e706f2)) (q (w 0xe3c1dc82e11205 0x3041bc85950262 0x1aac34f8001008a 0x228a000c0a901d2) (w 0xedc1a583f90432 0x4542837b06ee 0x39c02d81090c6a 0x28408280a301d2))) (q (q (w 0x15841e886530d3e 0xfec35786a50752 0xc1a000c079014e 0x41b940458a5e) (w 0x2860f485fe80f3 0x1d7a051c0bf150d 0x8e40980bf0046 0x2422053c45b0ea1)) (q (w 0x25fa082c3650756 0xe443b1410980de 0xc54187855f040e 0x2762088c5931142) (w 0x15642ae8219854e 0x23c41f1820b0a0a 0x2c211dc0db1102 0x3b42ea82f1055a)))) (q (q (q (w 0x272c21785ad0256 0x374105879d06de 0x2c6430840f1176 0x26e206ec49b035d) (w 0x122c33541af8a1a 0xab6073830e854f 0xdce14889cb0525 0xe2e4d687a50139)) (q (w 0xb2418681eb0ab5 0x1efc1c889a0861b 0xfa61098922871f 0x116c06e43ed8e76) (w 0x3fe13280fe81bb 0x21a2132c0cf10b1 0x108c1d943f18932 0x86625782188767))) (q (q (w 0x902200c4b111c5 0x123c0564241869a 0x106e0ea88d4815b 0x29aa21cc2e70bf5) (w 0x1214020446b879e 0x4461e781108083 0x250a27ac48b0e3d 0x85c23c44f78592)) (q (w 0x85e29685190f5a 0x1e6a29cc4970d31 0x14fe16581b103e2 0x11122a0c5470ab9) (w 0x10fc0d2444583ce 0xaa615485ea834b 0x14a400b836107e1 0x3661ce80d887e3))))))) (q (q (q (q (q (q (w 0xe6e1cd83991245 0x10fe105821308d9 0x2161bc808506ed 0x1c7a2abc949089d) (w 0x60c39e45699492 0x4a43244589891a 0x166623187548b1f 0x171606d8a57081e)) (q (w 0x7440e582e30bfd 0xa2626d82888397 0x257a2eac16d0a29 0x26b22f5c0b50046) (w 0x17940c685b30c4e 0xb441558815096e 0xb042f2838a8557 0x7a4174854510d6))) (q (q (w 0x35c2f581e90556 0x1e0c3d280b50442 0x4ac27782e910f2 0xaae24288b48443) (w 0x16142cb85c30fa1 0x208401480a901ae 0x101c1fc834b0212 0xea42c988a10856)) (q (w 0x4ac34f86ab0d5e 0x1acc29783d101a2 0x29dc15b438b8002 0x34400086b30716) (w 0xea620784d48717 0x71a1f6c40f07d9 0x230225bc4331082 0x12e431344d585f6)))) (q (q (q (w 0xcbe284832e8973 0x187c2dd844b1165 0x10244f0832f0c3a 0x1a7c355840f081a) (w 0x11d43ce83510916 0x19d41bc432f86a2 0x187430f85bb0896 0x14241c0459789b2)) (q (w 0xcfc3ed837a8b67 0x135420388608bd7 0x3c4095869d1172 0x17b6037869f101e) (w 0x55421889b7034d 0x17b20aac4950702 0xd2c1a9815501b6 0x1aa429684db00de))) (q (q (w 0x1a920aac6a5065e 0xf841e485f10772 0x1a92197c69f0d56 0x1a7c355832f1356) (w 0x1f1419f806f06f2 0x30402f432f892a 0x21d419785950afe 0x17e24a869f0f2e)) (q (w 0x2912197c5450ded 0x12942f143538496 0x9ec37b869c87c3 0x17b635885450a66) (w 0x1acc47c89d10511 0x1a9435886a31326 0x127c299827b0d3a 0x21d422145fb82b6))))) (q (q (q (q (w 0x16a424384330156 0x1aac4768929070e 0x258424384330d3e 0x9ec34e86b10256) (w 0x10aa055c6a50a66 0x112c0794443881a 0xe1c2f880d50f3a 0x2ac19f83430886)) (q (w 0x4ac34f86ab12c2 0x14cc13d869d0d4a 0x1a9c0ad86a30ce6 0x21b2055c5fb0d52) (w 0x25f4516832d137a 0xb8410840d58ca6 0x14cc13d829f01aa 0x1aca06ac0db106a))) (q (q (w 0x1ac433980d51326 0x14cc13d869d0d4a 0x1b4a06ac0ab0bf6 0x10844a7883f0996) (w 0x21020adc4a50ca6 0x17b43c082c10592 0x56c359842b0816 0xedc1dd83c10c6a)) (q (w 0x1a94095869f085e 0x1aa4299827b0d3a 0x35435180ab0bf6 0x264c35140ab8d62) (w 0x2ac293852b0d66 0x14cc13d869d0d62 0x8dc0d840ab8d4a 0x1efc10c855c81ab)))) (q (q (q (w 0x1f440e415b8a8a 0x1e043ac84008433 0x55402f427b8992 0x17e35180ab0d5e) (w 0x1a74095838b101d 0x10ba0aac6a500f2 0x82423641118222 0xcb621f8313040a)) (q (w 0x160a1c5c8e50851 0x60c40a45a985ce 0xd2c3ae86728bdb 0x17fe523844e8bf7) (w 0xff43bc80bb1099 0x55402f86b28c0b 0x36c351405f8d06 0xf9422687988c17))) (q (q (w 0x1a9c2fd860b0b12 0x1abc0aa86a300be 0x17e35980ab0d06 0x435189930751) (w 0x1ac4352805f0d56 0x11742e2854280bf 0xe5e53d839682ab 0x17c35484a113d9)) (q (w 0x103c358873b072e 0xe5e35280010d46 0xe5c24189ed143d 0x1abc35280010d46) (w 0x36c4ba40018156 0x1e5a055c6a5081a 0x17dc01085870162 0x1a72058c0db01e6)))))) (q (q (q (q (q (w 0x2c446d4397925e 0x17c0cd869f0d56 0x2ae35289610156 0x2ac213812b0475) (w 0x2ae35886a50d56 0x10bc203812b072d 0x17c32980ab0852 0x2ae35280010d66)) (q (w 0x1a8a058c95703c5 0x1a7203cc0ab00f2 0x8ee35280790f4e 0x12fc45184e109f9) (w 0x18d4128874f1232 0x1a7c35583bb0782 0xedc00086b300be 0x1ac411d84650732))) (q (q (w 0x603c86a50156 0x27aa02fc04d0331 0x244c478407981ae 0xebc02940ab81b6) (w 0x6660be81a480a7 0x89412987fb1311 0x8ee33187e0834b 0x235a1cbc67d0e71)) (q (w 0x1f9c28a43a9818e 0x1c22213c0cd0cfa 0x17540164429805a 0xb6c0668709050e) (w 0x1bea226c67d07ba 0x95c170844d131a 0x992213c699084e 0x60c38f84290932)))) (q (q (q (w 0x1136148828f01b6 0x21da214c3dd0851 0x192413082db0cfa 0x1bec06d8709108e) (w 0x34c49e44298852 0xa4c0f382ed08bb 0x60c05689890e66 0x13c438f856f00de)) (q (w 0xa1c41e82030932 0x10a40b782650832 0x98c310801f089a 0x145c12b851d0a42) (w 0x261c1d486e70e4e 0x10661d48699084e 0x2172214c849063d 0x69c38f817b06c6))) (q (q (w 0xb4143814b015a 0xb6c03783dd0e12 0x106429c8699019a 0x10a633e84288833) (w 0x49409b87c90c91 0x33414082610852 0x106437d80db05b6 0x210a20cc699084e)) (q (w 0x37a213c4370932 0xf6414340df835e 0x25443f041af90aa 0x1f82081c1310206) (w 0x107431d43d985ee 0xad612f82b4883b 0x22fa188c3110f41 0x283c25d442980d2))))) (q (q (q (q (w 0x10a2226c8470356 0x12bc0f58a39102a 0x1d0408b888d034e 0x45e0c181530912) (w 0x145417b84cb0ce1 0xc741be44298636 0x6b627981ac863b 0x1a2a06ec4db01b9)) (q (w 0x101c2fe437d8f52 0x1d7c07481a688cb 0xbb406980d70646 0x12260c1879f12ce) (w 0x134c0c487d90429 0x1b62106c2ef041a 0xb0c45242158046 0xaa410585cc8977))) (q (q (w 0x15da278c2930522 0x82c0c544818902 0x62e12c874d0526 0x1e021cbc3970831) (w 0x13fa20cc73b13ea 0x14a44fc44f380b2 0xb2616485be8a73 0x16261ae841f07f1)) (q (w 0x27322e2c02d0001 0x196c2eac4db0a32 0x75411f87b68bf7 0x13741ae847a847f) (w 0x128c29487728c17 0x18be0c8876a8947 0x1dfa0ffc1ff0999 0x4ac3da4635858e)))) (q (q (q (w 0x5ec40381c28c8b 0x96439986450526 0x28d2322c7730002 0x66422644098812) (w 0xf5c45b419984b2 0x54c0cc873287af 0x1bf4385806f01b6 0x127c4cf87a90002)) (q (w 0xc0c3f8869b092a 0x5cc38b872b0a52 0x1a6a0b9c00907ae 0x36c09580090c8a) (w 0x5cc36485290e16 0x203c24f87a90dfa 0x1bf4385812b01b6 0x5cc364849f0f52))) (q (q (w 0x6660b381ae82e7 0x1621ebc1350241 0xa5202cc437035a 0x6b605a8291056a) (w 0x2020cec2c70339 0x9bc040c0b50596 0x44e0898906856b 0xbfe04582ff023d)) (q (w 0xbfc31c87c31501 0x170a061c0c301f6 0x1e5442d42ff8b8e 0xd2c19b862d0c52) (w 0x1f4416082fe889b 0x170e53a86ee85ff 0x1d12043c58d010d 0x128c000458d82f6)))))))) (q (q (q (q (q (q (q (w 0x3343e181128947 0x264411f8857024a 0x136c2fd85190a42 0x42b080dd0cb6) (w 0x18fc037849f0cce 0x1bbc06d868d13ba 0x44e45b86bb07f6 0x3f44c183531135)) (q (w 0x1f0c14289070aea 0x199c2908437047e 0xf14401423f819a 0x8fc27981b708ee) (w 0x127c2948991024a 0x18fc000883b00de 0x1bbc06d868d13ba 0x1b3445b86bb07f6))) (q (q (w 0x1aec08981730a8a 0x97c4dc88b88227 0x267211fc0b50a1a 0x21f40b380510566) (w 0x14621b84270332 0x199c0ccc7c30001 0x18b436681b68567 0xacc3b4890b019e)) (q (w 0x5cc2a286bb0c5e 0x424f829b0666 0x7fc27d40cf8a52 0x8e426f841b0746) (w 0x33414082b30282 0xa6c02880cf0a42 0x199c00085290226 0x1c2445b849f07f6)))) (q (q (q (w 0x2028c00112da 0x27b40b940cf92da 0x22dc41d85370512 0xfc4059411380a2) (w 0x29d421b895d0167 0x22dc000852907f6 0x128c089849f00a2 0x220421085c28227)) (q (w 0x128c08982e10002 0x23e4203856101ba 0xb44c286c681bb 0xb8402880010d0a) (w 0x44c25180dd02e6 0x5cc2a286cd019e 0xfec2e1402d81ba 0x22dc000802d12ba))) (q (q (w 0xfec37d402d8946 0x2202016c02d116e 0x3740b9802d081e 0xb6028811305c2) (w 0xa4a028c89f14b5 0x1eea067c259056a 0x2f405f888d0102 0x5ca040c06f08fe)) (q (w 0x2574267832f0aae 0x1ae206ec88f0df6 0x2cc44780dd0a72 0x257424d84370a52) (w 0x108c4df40b3911e 0x21fa06ec65b11f2 0x5060958113858e 0xce414e80810d15))))) (q (q (q (q (w 0x3740b981410d72 0x1bd433186fb005a 0x223c05986f10dde 0x16e453087788103) (w 0x36c149817d016a 0x28a404040b384b2 0xb2c4ea855a81bb 0x96450780b2836f)) (q (w 0x7fe4f486ba8167 0x283c3bf8a610b71 0xaba144c259016a 0x16621b80590ed6) (w 0xc7424a84730649 0xb840bd80590dfe 0x1bc09989af0526 0x7fc3f8853b0d1a))) (q (q (w 0x36c016825904d2 0x14a409c817301ba 0x16624f808107ba 0x16401689c10bf5) (w 0xa6c000402d8102 0x384071861a80b3 0x37617185a88103 0x4e631987ef1405)) (q (w 0x5ce295864f060d 0x20ffc7ef01e5 0x11941f3429b85b6 0x1a441a885270c9e) (w 0x5cc34580db005a 0xabe14c800082e7 0xdf211ec64f0479 0x1a4434784a508de)))) (q (q (q (w 0x1a340b9869b005a 0x1edc538837c8567 0xcbe3fa8632856b 0x384199c0110c1d) (w 0x47c08c841f01c6 0xf4409e832f0116 0xad429a846f0d16 0x8f418b82dd0fc2)) (q (w 0x10ec48f86910c9e 0xa64099802d0566 0x1a640b9869b0d1a 0x4ee133813a823f) (w 0x1a2c29583d101c2 0x1a6c17082f31376 0x239c1218632827b 0x10ec48f80d1027a))) (q (q (w 0x1a3414c802d0566 0x4f608f869902e6 0xf0409480830131 0x3f431987ef0232) (w 0x89442482530636 0x4ea041c1330c9e 0x14ac1e883fb0026 0xb8417989bb0d16)) (q (w 0x47c09e8083064a 0x5cc34d82990266 0x10ec48f86990d1a 0x193c19c802d0566) (w 0x98417982ba8027 0x193c2fe408385b6 0x26634d84210a5e 0x22c408cc2db0541)))))) (q (q (q (q (q (w 0x4c32783111092 0x4ee152811f8266 0x16ec1fb835706e5 0x4ec17885d30bae) (w 0x11c10585050716 0xf9c2a1874b07c6 0xc0c34986870812 0x1a6c34c80990d16)) (q (w 0x1a2c06d874b0522 0xb5453240998132 0xbec327811f0bfa 0x26604c869b080e) (w 0x3c208fc51b07b5 0xc9a09dc067017e 0x1a3208cc3250232 0x24042e740998132))) (q (q (w 0x4f61b682cd0e76 0x5ce33d8097142d 0x8f605288e900ed 0x205c04f804f06cd) (w 0x8f204fc05300fa 0x292133c05306ce 0x4dc133804f14ce 0xd2c029813904a6)) (q (w 0x248c109827a80a7 0xc209bc40b0dd2 0x99e04c86930d0e 0x734107879f0599) (w 0xc0c133886b0f1a 0x116c09b83870ba2 0x1e040f986870d26 0x264264838f0f7e)))) (q (q (q (w 0x14e34c80530696 0x48206ac0d505c9 0x13c02b80a50b16 0xebc11e40578112) (w 0x89402b83650746 0x4ac2f087af05c2 0x3d401480c080af 0x26ac2ca844b06ee)) (q (w 0x21c419940898f2e 0x224345835d06c6 0xeec21586930d0e 0x14c342812b085e) (w 0x2c2044c0010696 0x1dc07f883706a6 0x44098864f0c1e 0x2c61db835d06c6))) (q (q (w 0x1d4a02bc0570d31 0x15c1b180b10196 0xd2c09c81310112 0x14c342812b085e) (w 0x1864461839280af 0x1d8c2df857f1232 0x2a4450859308d6 0x3cc02d83b90052)) (q (w 0xcb41bb837901ea 0x1c26340898256 0x112c1ff89190c32 0xee41dd87630b7e) (w 0x10bc450859308d6 0x4ac19680e90256 0x15c34886990112 0x1a4c1a580530d0a))))) (q (q (q (q (w 0x1b6423540b18d0e 0x4ac19680b101de 0x1a4434c808900ce 0xd2c029868500ae) (w 0x4ac21586870d26 0x252a02bc0530d0a 0x1a12044c2c7134a 0x33400040b18256)) (q (w 0x33634282c70183 0x251207fc42111f9 0x4de1e8852b07ea 0x38c4ad81130001) (w 0x4c342812b026e 0x256c40c80008227 0x33405d842112e6 0x1a64089869b0026))) (q (q (w 0x48c0808120819b 0x31430780911382 0x251406084230196 0x204434d40918d16) (w 0x1a2c07780d10122 0x4c342812b0176 0x2441fd80cc8123 0x2c600980b08123)) (q (w 0x7fa062c41f1289 0x183c019803711d6 0x25cc05b80d101c2 0x2c401680c5056e) (w 0x205bc09103c2 0xb4c34840cb84c6 0x2dc3458407005a 0x406170897c819b)))) (q (q (q (w 0x2514408869b135e 0x2c605880b70d16 0x7d40fd81311135 0x147426182850c66) (w 0x15b443382e105fa 0x1a1c29384e112fa 0x4c342864f0d26 0x44c41187a68227)) (q (w 0x1a144a280b10002 0x2dc34580cd0026 0x295a009c6990122 0x2692048c3510916) (w 0x8dc18a894b03ce 0xb7c00040b1858a 0x3360b58000816f 0x2089c1610001))) (q (q (w 0x1cdc00041378506 0x58614080008273 0x20b5c2d90001 0xa1c00041f5850a) (w 0x326064800083f7 0x2063c0c70001 0x59400041ff852e 0x8de130800082cb)) (q (w 0x2130c2d70001 0x5b4000416782ce 0x5be0b7800082db 0xa7a131c2690541) (w 0x9a40b8426784d2 0x9a63f3800082e3 0x213dc8710001 0x20cc000400d801a))))))) (q (q (q (q (q (q (w 0xa0e46880008503 0x2142c6590001 0x18e400042878eca 0xa663ad8000852f) (w 0x2132c2650001 0xec000417982f2 0xa7e42180008077 0x2150c90d0001)) (q (w 0x6bc00042a5872e 0xace1d48000835f 0x215ac4270001 0x20c00040c38186) (w 0x20e0cd82628003 0xaee1cd80d906f1 0x1bca162c6d901e1 0xc8a0d2c86f034a))) (q (q (w 0x25f444a42d385da 0x81c2dc82ed0dfa 0x1a2c50786f505c2 0xabc12c86fb053a) (w 0x1b2c0a886d910a2 0xa74345802d0de6 0xa7434580ad055e 0x60c0d4802d0de6)) (q (w 0x1bc01686f3091e 0x60c149829d0d16 0x1a2c12c802d0de6 0x284a0a8c2af053a) (w 0x198c19c42d5817e 0x20d4378415182a2 0x154c11b852485af 0x8dc13081f485b3)))) (q (q (q (w 0xb7e29785e885b7 0xf9a160c2c10591 0x262a164c543139e 0x1112055c1830156) (w 0xc443541eb83d6 0xbc628b813685cb 0x4da179c14d0ead 0x3744e2431184ae)) (q (w 0x83c109879e81bb 0x4cc11d83248427 0x1ae4127831785f6 0x138c18b431b89c6) (w 0xc8e4c78894862f 0x20dc11d432d89fe 0x4941938325037e 0x1b6430f41bf849e))) (q (q (w 0xdac1b889b101e6 0xaac234802b126e 0x158436584910866 0x10b419184fd097e) (w 0x1bc211dc573080e 0xc8c0df823b094e 0x18f419684a10de6 0xbec2b98407103e)) (q (w 0x1ae4127831b0dde 0x8ee46e8572837f 0xbec11d81250231 0x69208cc6ef0a66) (w 0x4640d2c68b0cc6 0x1ae40df81a5062e 0x4640a886f88233 0x5b422c41198d72))))) (q (q (q (q (w 0x166433041a58996 0x103c06d88f10f2a 0x123405541bf817e 0x144c12340ab81b6) (w 0x91e1d6801c8477 0xc3a18bc40f0ea9 0x5cc4a240d581aa 0xc6e526878c82e7)) (q (w 0x1994343869306a2 0x103c2a2838b07da 0x1e54346869901b2 0x3340fa40d98d1a) (w 0x5b40fa40cd816e 0x2f449e865c8647 0x72c12c88050162 0xd4401a41cb8872))) (q (q (w 0x22e412f87970b26 0x8407980610396 0x1a64343869301de 0x36404c86850256) (w 0x226a01ac0db0d1a 0x279206cc28500f6 0x4ac01182310db2 0x81c2c185c10b72)) (q (w 0xb1c18a86870d26 0x1a3409580b10bc2 0x1a120e5c0990d0a 0x1a142f081cb05c6) (w 0x1e040e5c68d0132 0x1a444708944840f 0xf0424884b70c66 0x18443df842f098e)))) (q (q (q (w 0x1a1c34985b70ec6 0x151446380350d16 0x10aa12fc2cb0d1a 0x16c12f43278816) (w 0x1a340e58207064e 0xd40b9868a840f 0x98c36f874c84bf 0x94c12f837b01d6)) (q (w 0x151429983bb0f9e 0x4940e587870d0a 0x97e34681290c66 0x160c48083e90dd1) (w 0x1324308861711b2 0x98c20c432d898e 0x18cc12981250a66 0x159a131c68d0252))) (q (q (w 0x1d8c018832f8426 0x1a4c26482630816 0x1a3416585450d0e 0x1e1c34282bd04be) (w 0xed2103c2070396 0x5cc04683c500a6 0x1a2c062868d128a 0x81c2ae4053806a)) (q (w 0x1572103c1cb0a8a 0x72c2a282070586 0x19bc22f84d68397 0x17cc31281cd102a) (w 0xe4444f8901027a 0x21e42648687085e 0xdb439d86e910d6 0x15142ae869303e6)))))) (q (q (q (q (q (w 0x4a40298632827b 0xdb443584cf027a 0x1a4c3df855d03e6 0x2642a28303006a) (w 0x762029c1cb0d1a 0xe443b182eb1152 0xc9c3df842f1266 0x1a1c34985450882)) (q (w 0x23431940998256 0x10bc1db83c1076a 0x4ac0b984e100ae 0xd434580c50d1a) (w 0x1a3404c869b128a 0x25141ca80530d0a 0x4c34640358d32 0x100a009c0350d2e))) (q (q (w 0x46c1874035857e 0x22a4102850280a7 0x266269886a80af 0xaa414a8187112d) (w 0x10c3a640c581ae 0x7cc224411b8f3e 0x5ce39f86f8827b 0x7d20c3c3a713c5)) (q (w 0x3fa0e5c1470286 0xbbc19740ff8a5e 0xbe017882c840b 0xd6c28081bd0479) (w 0x6f61e2808d0262 0x81e06980d70af1 0x8f6177853f1495 0x1ae212fc87f0df9)))) (q (q (q (w 0x22a43c7415182a2 0x17bc1c380d50582 0x151409683bf064e 0x46608c86fc81ab) (w 0x7ea096c1c90025 0x14840b041c98536 0x93e127801284c7 0x4da0b3c1670025)) (q (w 0x27cc00942a98196 0xcbe2558012864f 0x136c227886f0f61 0x1352199c4990eba) (w 0x199c19943578842 0x263c4c1433386ae 0xbec333886f115a 0x4c523860486b7))) (q (q (w 0x14b417d856f0a36 0xd5c377833309b6 0xcce1ad84a1005a 0x11e41a5817b1011) (w 0x16321abc0db08ee 0x95414a835b8696 0x36c1ab823b05c2 0x260a1b1c52d09b6)) (q (w 0x9241004365883e 0xbd617a832486cf 0xdae37b83a10801 0x1bca1b8c5070fe6) (w 0x4ac31f4373805a 0xdfe1bf841686fb 0xaae26087cf0555 0xa8a0fcc1f90025))))) (q (q (q (q (w 0x19a400943938536 0x12fc3df8620872f 0x120c1a483350292 0xea614e89fc8747) (w 0xe8c1a4843b054d 0x40418742a7866a 0xea432b812b11f6 0x19e4516848f0026)) (q (w 0xe8c340866b054e 0x18b419a84830c42 0x28b2080c3490876 0x26bc34082e112fa) (w 0x195c47d862d09de 0xcd433486290752 0xa9e1a484a50c42 0x4c52487a90c51))) (q (q (w 0xb431584a5054e 0x60c00942a78692 0xd443ba80591036 0x18ac25287a90c52) (w 0xa9c1a48335005a 0x25641d8885a854f 0xd2419a88cf0932 0x23ec318861a8747)) (q (w 0x157c1d4c335057a 0x1efc34085e7003a 0xcf43168101097e 0xa9c1c943ad866a) (w 0x51c467813703ea 0x22bc0d04147866a 0x161c30c83870a8e 0xeec0a380bd017e)))) (q (q (q (w 0x424182834f06aa 0xeb40a484a70026 0x183405d83a30c56 0x1b94316833d0656) (w 0xcd41a4843b054e 0xc1400942a78202 0xcb40a48391094e 0xb0c31187bf097e)) (q (w 0x183440c82cb0752 0x179c00e843b0656 0xcf40808349066a 0x23ec2af41018c5a) (w 0x5e42298657097e 0x51a0a2c145094e 0xcec08081450182 0xa9c1a48335119e))) (q (q (w 0xdf2080c3350cfa 0x12541804127824e 0x51e25785d8828b 0x2ba0a4c4d314c5) (w 0x12c43c640af8662 0x40e1ec810282f3 0x15a061c0190185 0x12144d840578412)) (q (w 0x36600780d8854f 0x102180c4910bd5 0x91400940418866 0x44e0898012848b) (w 0x4a126c24d0025 0x129c00943058952 0xcc624e8012865b 0x4a19ac4a10025))))))))) (q (q (q (q (q (q (q (q (w 0x7fc009429d853a 0x946128801283ff 0x4a11cc2390025 0x1c4009407380e6) (w 0x5960b2801280e3 0x4a0ddc1bb0025 0x63c00941b38366 0x6460c88012831f)) (q (w 0x4a0c9c1930025 0x5a4009416382c6 0x16602c801282d3 0x4a0e0c1c10025) (w 0x66c0cb40138386 0x5d60cd8174832f 0xa8a0b8c19b02e1 0x66c03b41c38336))) (q (q (w 0x66e0cd826680ef 0xc3a133c4b10b2d 0x188a050c3130142 0x20c19c42a38f7e) (w 0xb2c17981b08693 0x132c07f82a286fb 0x2b40a58457097e 0xcec19684990c56)) (q (w 0x11521c8c6210202 0x40419d80ad0296 0x87c0cb43938722 0xcec298847d08ee) (w 0x18aa10fc391066e 0x115210fc21f0726 0xbd4311439382ce 0x12fc4d487bf057a)))) (q (q (q (w 0x1154228814b02c6 0xcec08083930c42 0xbd61c88133049e 0x52c17a80890c35) (w 0xe241f58455097e 0x4041c883930c42 0x5c2044c21f0676 0x5c6228845503fa)) (q (w 0x24f20e3c4d3038d 0xb0c135850f079a 0x15140e385ef0f02 0x87e1968454838f) (w 0x9ae0a5827f0c41 0x52c22b84bf0abd 0x86c0cb42f59352 0xe261968392832f))) (q (q (w 0x184a1c8c4a502e1 0xcdc23b43938922 0x188c19d84db10b6 0xea60a980ac8747) (w 0x18ac1cb83910c26 0xe4619d8101005a 0x28f425680430b4d 0x1bc0a987bd028a)) (q (w 0x69c36a862a8087 0xb2c161826d0932 0x10c30982f502e2 0x1bc410880f017a) (w 0xcec080860d0656 0x1b94310849700ca 0xcac0ef41458722 0x1fdc1bc41718c1a))))) (q (q (q (q (w 0x9b42a081710772 0x124407a80f300b6 0x5641c886e50c42 0x150447685f083bf) (w 0xcac05e826d0896 0x188a1d6c6210c1a 0x112c44f83af9162 0x93c306832b01a6)) (q (w 0xec607782bd0856 0x23b41d8854102e1 0x18840a283ad01de 0x3ca0efc1df02b2) (w 0x2fc05e844b02e2 0x102c1d741718be2 0x18341958170875b 0x5c41d880f482e3))) (q (q (w 0x10ac4d482bd075a 0x16c0ef842f0772 0x5c60a2824f0c42 0x184c10f81430111) (w 0xcec080814502e2 0x9d415e82f482e3 0x2240a1821f0106 0x188419d81010c26)) (q (w 0x5c4094801d0722 0x69c32a8a4283bf 0x54c256806f0356 0x1b94310860d092e) (w 0x77c0b881290722 0x12f40e341a78c36 0x151432e82ab0866 0x227401f82c30b7a)))) (q (q (q (w 0x1d34402877f0416 0x564306832b01d6 0xe4c310875f02ae 0x69c21d83910dca) (w 0xfe30d81df02e2 0x84c311823d10d5 0xaf416185b91162 0x34c3bf86d90b0a)) (q (w 0x94c306832b01ae 0x55c0ac8129003a 0xfc07881710ebe 0xfe310861b03be) (w 0xcd429887810745 0x22940c541598c42 0x1e6c0ab81590c56 0x2f405f860d0656))) (q (q (w 0x69c0b8803f01ce 0x566310861b03be 0x14c43058a2b08f9 0xb0c0c5862b066a) (w 0x20140bd81590596 0xfc05f80bd01ce 0xcac30d8171034e 0xfe310833b0c1a)) (q (w 0x4420acc3350745 0x5643158433126e 0x87c30983930a82 0x1e1c311852f04d6) (w 0xfc09582c7028a 0x188419d81010656 0xfe31683910dca 0x51601f89c10c51)))))) (q (q (q (q (q (w 0x93c00e8069048d 0x206415e832511ce 0x1a631081450266 0x93c00e84970d85) (w 0x9b419288e7044a 0x1a40a28133057a 0x241440241458c5a 0x67c06d89af0316)) (q (w 0x12fc0f884570c26 0x157c0a585050a92 0x2f40a289a90aba 0x18341958069017e) (w 0x18a4310833b0202 0x1a630d862d007e 0x18a4016846f0c55 0xa7429d4145807e))) (q (q (w 0x188c2938a49065e 0x1b94016862b028a 0xfc314861b00d2 0x13142af40698c5a) (w 0x16141c388f7028b 0x2f41ac82410b0e 0x1d0c4b08171817e 0x183419580db061e)) (q (w 0x18b403482c70256 0xfe01f86290c42 0x702034c52d02b1 0x5ec27c87b703fa) (w 0x19940acc82f099e 0x188c212861b049e 0x1641c487710c26 0x188419d8101065e)))) (q (q (q (w 0x2924016862b007e 0x1b94316802d0c56 0xcbc02c87e8833f 0x1b940cf8629007e) (w 0x12940a18454834f 0x1b9419d81010112 0x18b20d5c19f0c52 0x67c0d581a70b8a)) (q (w 0x22a4301419f807e 0x9741078370834f 0x17120d5c291052a 0x6f40ff838d0112) (w 0x12fc12983dd04ea 0xa6c31886230f7e 0x6f601f86210c5a 0x71e3168129003a))) (q (q (w 0x10bc0de83c10039 0x2220dec62d038e 0xfc2e281c30eea 0x18b41ee819f0a66) (w 0x22e4003865c8113 0x10e40108293015e 0x95c1fc80d101de 0x1e20383dd0a2e)) (q (w 0x44c0dd84cd0a01 0xcdc00381f502c2 0x2284306832b0396 0x10bc1cc83b70b26) (w 0x74128805b0856 0xe4c1ac86130faa 0x18b4095833b0712 0x18841e88101007e))))) (q (q (q (q (w 0x15040884007833e 0x1a00ec42f0732 0x7415e80c10112 0x188401f832b0856) (w 0x6f4316861b0256 0x760348622800f 0x18b2034c491033d 0x18a419a801d13da)) (q (w 0x172c053401d800e 0x15ec1f385630792 0x209c1a880db0422 0x10cc195892d0866) (w 0x1884034801d0c56 0xa5200ec0070c52 0x60c1ea85811346 0xff408f408981b6))) (q (q (w 0x67c299810110ae 0x26da053c0bb000e 0x101c51d88f1066e 0x136c2968779014e) (w 0x7419d80890c56 0xc6a044c0070c52 0x19943ca838b073e 0x29e2a2840f07da)) (q (w 0xba437b86ad0355 0x24b40bc41118a8a 0x104c107850b023f 0x251c14a8291082a) (w 0x1884034832b0f66 0x22431180ab01b6 0x740cf80070c52 0x14241e4811e82f3)))) (q (q (q (w 0x158c1f383e3069a 0x18a406d86210656 0x225a08fc2ef000e 0x13043e781b1027a) (w 0x53c01c413d8a8a 0x248c09e89530caa 0x5e417782ed023e 0x22431180ab0222)) (q (w 0xcac034801d01b6 0x18a4310803f0c1a 0x76309819f000e 0x50c19b875d0545) (w 0x1e4c24c84bf08aa 0x741c48a490c56 0xcec01f80070c52 0xa92003c6210202))) (q (q (w 0x155438a401d83fe 0xd4409d85b08073 0x3240664069808e 0x2dc03f40898a3a) (w 0x32408582fd021e 0xa84276829680ff 0xc82064c0c90272 0x8e40f140cd83fe)) (q (w 0x3040e44101848a 0x15ec23088048217 0x572087c50901b6 0x96c2568271004e) (w 0x47e2d285b50586 0x7ea09ec3330d75 0x108415b4143857a 0x5761f086fe829f))))))) (q (q (q (q (q (q (w 0x1c044b3832f0bc5 0x5e60a780d1005a 0x10ec0eb807f12f9 0x260c060814f0cce) (w 0x1c1c0ae83d102f2 0x10dc0b4880a80ff 0xabc3bd414f8662 0x1d9c0cd832e82bb)) (q (w 0xcc017416992ee 0x3f4503819e805f 0x3ee08e812101f6 0xa601580290ebd) (w 0xf8a015c5b50db9 0xd1207ec3e5073a 0xcbc3b8411d8bba 0x266175809882f3))) (q (q (w 0x16bc491869514f9 0x151421988410ace 0x6ae2458700833f 0x6ee2978667060d) (w 0x1340f181130259 0x6443b541bd831e 0x91428041c7866a 0xa9a0e4c32d0996)) (q (w 0x72e21a85af0972 0x1a0efc1bd0381 0x5e00d80170022 0x640078015007d) (w 0x58c26589588037 0xcc0c98074807f 0x59c1c4812d0382 0xbf2019c335086e)))) (q (q (q (w 0x25341f7409f813e 0x15c42b9851b0572 0x1c6c39341938a5e 0x7f6498845c83e3) (w 0x3fe19681a501fd 0x23dc06e85910315 0xb1c058830f05c6 0x23400b40dd84fe)) (q (w 0xbec2108192834b 0x3be10a80ee8327 0xb2c08a420f816a 0x4563bf875f1366) (w 0x14b40e3851909d1 0x85621b8356838f 0x162d680050afd 0x8961898a21061d))) (q (q (w 0xc8a122c2d903c5 0x168c0af40b7816e 0x3a6396820701d2 0xa54149825d0055) (w 0x91e03e836682bf 0x65e3b68a6f032d 0x156212dc259141d 0x16e20f9c55d03e6)) (q (w 0xb1c144425d858a 0x25a2135c2e705c6 0x4ac12c893903fa 0x9b6071899483fb) (w 0xd2c1b787b905bd 0x436035810c84eb 0x8c3bf82bf03f9 0x79c47b41fd8256))))) (q (q (q (q (w 0x28bc18a879b0513 0x7f405e8585134e 0xd6412c80231272 0xa7609580b50e3e) (w 0x23dc05e83590b09 0x178405886350046 0x7c405a812b053a 0x15dc10c87ac8163)) (q (w 0x13841e2808d0446 0x201400b82e102f6 0x49c07382510e9a 0x2f405f80dd024a) (w 0x2c438087090c6a 0x2d4297801b03e2 0x13640f5809c8037 0x202c38a80390866))) (q (q (w 0x88c304817b0366 0x7d414b82bd0126 0x15dc11d851d0112 0x158417082e705c6) (w 0x1c9c06483950182 0x43407a403982ca 0x14c18988b90fb2 0x1c00f803910f2)) (q (w 0x1384412810104da 0xf44297827b002e 0x3fa01cc12b06b2 0x2d401c4089868e) (w 0xe600d84f50e3e 0x4e0b3832d0025 0x10bc2c982750395 0x158421989371142)))) (q (q (q (w 0x4a04ec48b0256 0xd7c1fc80550096 0x233413a889880ab 0x14bc07980f51222) (w 0x4c406c40c987a2 0x2763e9809c81bb 0x1c04480dd0c81 0x27400b826d04f6)) (q (w 0x122c1ac80c900d6 0x4ac05a83d10a5e 0x190c1e28282813b 0xd64064805d00d6) (w 0x1c0808089143a 0x5c270826d104a 0x4ac01c809d04f6 0x6c05a83d10a5e))) (q (q (w 0x1ac06e863e8073 0x9b413d80c9000e 0x2761ac852f07a2 0x49c06180d9000d) (w 0x5c136809d024a 0xf4429780390356 0x1a00dc01b016a 0x3e00c800f002a)) (q (w 0x561f980e70e99 0x2014170817b0901 0xd741fc80d10e9a 0x661e8852f09ce) (w 0xe6007801b0d75 0xeca04ec26d002d 0x23a440b808105fa 0x1ddc1288017011a)))))) (q (q (q (q (q (w 0x3c1db83c10c6e 0xed433680a481bb 0x9441e284e1011a 0x4940948637002e) (w 0xe400d80dd085e 0x3c0224039801e 0x5a01cc03901bb 0x6ce01c80ff8032)) (q (w 0x5a0e5c6d91009 0x1b6c00b41eb81b2 0x6640fa81f18a42 0x78c08980c1001e) (w 0xcd4089c1c7104a 0x14bc0d9803909b6 0x1f843f54039801e 0x72427c84e1078e))) (q (q (w 0x120c50e84cb02c6 0x14bc3c881d5049e 0x2c40bb41b3801e 0x2c601c81ab0366) (w 0x3c01c801b02ed 0x64c0b581ae8037 0x59c00d879103fe 0x120c29780b1143a)) (q (w 0x3fc00dc00f0072 0xad40c882448163 0x3fe007876d086e 0x6c26d80b10225) (w 0x3c29780390906 0x1f6425d893c8037 0x9ac0ce403981a6 0x1bc05c88208163)))) (q (q (q (w 0x161447b82248173 0x203c469822b01a6 0xb5424b812b0172 0x11436340b984b2) (w 0x2d400d87270172 0x10c08e4113801e 0x2f41dc81090be2 0x61413a805b0a82)) (q (w 0x4ac407882100ca 0x125c1e8852f058e 0xe44c4411d8036 0x1c6c05a86bf12ce) (w 0xe612c82d504b6 0x47401c80191109 0x6c24b806f0e36 0x3c0898045016a))) (q (q (w 0x1aec38180b08033 0x64384801b0376 0x1bc46980c88033 0xecc00b40398036) (w 0x47609881ea8227 0x49c08e809d000d 0xfe418c809e813b 0x9ec04080070226)) (q (w 0x4a431b8285023a 0x14bc01c81250256 0x6c24b80b507a2 0x4944484081801e) (w 0x1e44124816b0072 0x6c29784970102 0xe600780b50032 0x38c1fc809f0225))))) (q (q (q (q (w 0x4c408e80070632 0x9ec1e8852f050a 0xd640644081801e 0x6c03784970d9e) (w 0x9ec04e80390032 0x1aec00c83d10a5e 0x108401c81bb0072 0x1d7c2e6877e8033)) (q (w 0x110406a81a68037 0x4c40d280a48073 0x2741e28016813b 0x12c437b409f84a2) (w 0x1f5c2b540a5896a 0x280413940c98aca 0xbf407d40e384e2 0x44e007807b00fa))) (q (q (w 0x114a08ec2090801 0x25c31d416b8662 0x64e20f8a2c830b 0x5a20cec19b0a79) (w 0x1c4003416987f6 0x6ce0948384834b 0xce20ddc00f03f1 0xb2c3b141eb801e)) (q (w 0x1fa0fcc77f1366 0x14c418c407f87f6 0xe9c03e83c68413 0x58c0e484f90402) (w 0xcb412782dd0996 0x726007834882c7 0x229c03d807304ed 0x934099808d0242)))) (q (q (q (w 0x80644d801680f7 0x3bc094864700fa 0x4cc12787070dc6 0x4cc12783250a2a) (w 0x265c16585b9057a 0x1cc43bf82c30e3a 0x3c391872f008a 0x89652080f481df)) (q (w 0x1ee441807b002d 0x894115c8e1002d 0x8ac323422581de 0x3bc38382250252) (w 0xb0c16585b881df 0x10bc1dd889e844b 0x8ee1ac857f0856 0x8ea122c6d90449))) (q (q (w 0x1cc4124c6e30e46 0x18ea126c00f008a 0x1ec28a807d1136 0x2f412681290c8e) (w 0x93c38380ef017e 0x1cba03dc00f0266 0x44c44d40ef8f0e 0x2740398017114e)) (q (w 0x101c1db82510262 0x1f54215842f0c8e 0x1b1407787310256 0x1cc203dc07b0e0e) (w 0x3be00780450f02 0x9cc28a814b048d 0x4cc0418259063e 0x156425f800f04a6)))))))) (q (q (q (q (q (q (w 0xaf402287310a8a 0x4a4323800f01de 0x1c1c03d872f1042 0x1ec3838a0d0d8a) (w 0x2f405f824881df 0x3c36280450e62 0x1c4c0a980ce808b 0x1c8c4b3871d030a)) (q (w 0x2fc02280e70e5e 0x802022c707017a 0x108408987c706a6 0x191c09887870e62) (w 0xb1c407882b01a2 0x114007812b0e5e 0x11603d870701de 0x145203dc00f03c5))) (q (q (w 0x3c3d040ef801e 0x54e00781988227 0x21ba0ccc00f0fc1 0x3c14b41e3801e) (w 0x91e00789e68403 0x85a124c00f05f9 0x3c2144217801e 0x40e0078102849b)) (q (w 0xa0212dc00f0639 0x3c505426b801e 0x3ee00780fa84eb 0x77a080c00f0201) (w 0x3c0de41df801e 0x3e0078088837b 0x6a2044c4bb0055 0x9120bfc17f00ae)))) (q (q (q (w 0x1dfc4cb896705aa 0x93c08941a984b2 0x9161cb80448227 0x17e0e0805f0259) (w 0x34447588470c85 0x7841fa802f006e 0x11fc05d884d03ae 0x1294295802d0e1a)) (q (w 0x1c5213bc3fb07a2 0x6a2140c2450752 0x23ac32041a9816a 0x8ec01780370252) (w 0x2f442681d703c2 0x1c5c16a81a90176 0xf4405a82590e1e 0x9dc14083a907f6))) (q (q (w 0x1ea41228045094a 0x45c385402f808a 0x129401687010dfe 0x914022802f0f52) (w 0x114122819d01ba 0xbc1818168805f 0x10dc0b5402f808a 0x112c41487c0806f)) (q (w 0x258420689ab070e 0x103c0b940458256 0x1c1c01786f90e3a 0x291c31d40dd8e62) (w 0xb2206ec6c501ba 0x45e2078779066a 0x103c08b80bf0a9d 0x20c19a411788b6))))) (q (q (q (q (w 0x78c0f588b1048e 0x1b8c08b87310bfe 0x374362802f0df2 0xbc37c80db0e0e) (w 0x36c0b883f281bb 0x4ac4b082c70c6a 0x1b8c391802f0df2 0x27c52040dd81ba)) (q (w 0x374397411780ba 0x283c20040dd8e0e 0xbb418b83e7073e 0x5a612c873b05de) (w 0x3ea0b5c33d13dd 0x291c00b40fb81de 0xfcc116831482e3 0x5142dc4173858e))) (q (q (w 0x2fc05e857f008a 0x1d0c1ac89390a96 0x11609582c704b2 0x51606e802f02a1) (w 0x5120a8c073013d 0x1bbc01786fb0282 0x18d437d4141805e 0x108c432419d805e)) (q (w 0xda400b84e1078a 0x5cc31e809f00e2 0x67405f80bd0b0a 0x1bf4377812b06b2) (w 0x1bd436581450282 0x37401786fb005a 0x29cc0cd82d682e7 0x51418181730df6)))) (q (q (q (w 0xbc06e81410dfa 0x1aec23786be8283 0x5562078154828b 0x6ec06e41738d92) (w 0x5040168145033b 0x16c1c3414581ba 0x6a606d824112c2 0x174035809f0c6d)) (q (w 0x13841e2886483c3 0x1c44e4801706d2 0xbc0948637013e 0x78407980dd005a) (w 0x1aec0a080db0d92 0x1a017c145033a 0x27a4017414582a2 0xb438f41518282))) (q (q (w 0x27c324419d81ba 0x3cc0f0c05d00d6 0x504384812b01b6 0x11423a41e3805e) (w 0x1c84395870b06a2 0x1c6c0d44045816a 0xc0c09583591052 0x6a60178141016a)) (q (w 0x174035809f0c7d 0x13fa116c0db01e6 0x94400b84e1078a 0x18d40d4822d024e) (w 0xb40a0832f008a 0x5440f1802f01ba 0x11600f8006805f 0x15a420780db02d1)))))) (q (q (q (q (q (w 0xbc06e802d0282 0x1c040a0802f1492 0xbc52480dd005a 0x5c439041518282) (w 0x37401681698d7e 0xbc0a08a4902a2 0x20d4539870c8353 0x3740168721033a)) (q (w 0x6a4181819b02a2 0xbc0a08a49005e 0x1f411a84f8805f 0x1f60ea824b0996) (w 0x205206ec1bf01f1 0xb3c2d581cd031a 0x81c06985c90afa 0x5060f680b509e2))) (q (q (w 0x8940a8c65d0395 0x5042a282c3040a 0x1e413986b503da 0x16e20a0c0b504b2) (w 0xd640a8c0b502a2 0x66e1568270831b 0x1d3407b86d90b39 0x296c17682b10816)) (q (w 0x1e6c01380b50a9a 0x3de12c8271017a 0x207c0cec4071221 0x6fe44f842a8353) (w 0x2a0c09581b70111 0x82c2d88069074a 0x26bc14980bf017a 0x22612c80f901b6)))) (q (q (q (w 0x5420dbc40d04cd 0x1e63bf80790596 0xb4a0e5c9b304b9 0x201414880cf0302) (w 0xb540e580bd01ce 0x82400340cf84b2 0x33e51c80ce8303 0x1f3c09783bd06e9)) (q (w 0x2ce25d80b28397 0x736324822b0df5 0x6a609483c10351 0x207c1e885310339) (w 0x1c2437d896b0b1e 0x1c7c0e6806b012a 0x67612881c0812b 0x73639080190de5))) (q (q (w 0x1bec01780190e65 0x78e27a802e83ab 0x1adc04bc097002d 0x1bec04a81e3005e) (w 0x1ccc00c86fa812b 0x25406e870883c7 0xd5c17085d48417 0x136c2968335135e)) (q (w 0x25410587330e3e 0x82e04b871e812b 0x1b1a115c13b0a9d 0x14cc04180b903d6) (w 0x25401787271302 0x102c17240838e12 0x16c463827d09ae 0x3bc47340958a8a))))) (q (q (q (q (w 0xe0c17c40b982c6 0x1e20b1c5f30bea 0x143c0b18003017a 0xb0c11281d3027e) (w 0x96408f861d0f02 0xe2a282050a7e 0x187430f80a3041d 0x81429f809506b2)) (q (w 0x5043c040958a8a 0xe6c13e411f81ce 0x11c1c783791202 0x1e40a8862701da) (w 0x2014176823d0b7e 0x25408f813b0e9a 0x814001849101db 0x1c6438087870a7e))) (q (q (w 0x47e05a802f0a8a 0x3b2001c3cf0005 0x14fc0018491079e 0x151401782050f0e) (w 0x8c0c64003816a 0x12443b7807881db 0x10f43df4079805e 0x2014023850f06ee)) (q (w 0x2f4073815102c6 0x4bc0358079017e 0x16e4313859f01da 0x12ec2df85b503a6) (w 0x47c04b86ff0922 0x8143c3853f04b2 0xc37787030a8a 0x252001c083005e)))) (q (q (q (w 0x1bc1be8981019e 0x20c1e7802f092e 0x25c37f40478006 0x19407980bd0086) (w 0x1c0437780cf1042 0xdf44c080470e06 0xc24b808300de 0x1840e54003805e)) (q (w 0x1a420a88ff0b42 0x8ac11e8585074a 0x2fc05e8a37100a 0x36c4d782050e06) (w 0x151406e80f90a7e 0x10e05a80030106 0x11e25886650e05 0xc04180430166))) (w 0x1bf2001c00313d2 0x10e12788910346 0x19636480190d71 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,137451907014708),(1,8523661365),(2,119989651124392436487471108),(3,9798992004),(4,17047003262),(6,125358822285364),(7,9408870920112965058600),(8,1687685),(9,8449401510561984184360),(10,562985691710398485),(11,206),(12,17114521721),(13,37480611406059396386897940),(14,869262905924026408),(16,2147663877),(17,3557031941),(18,360305563516649477),(20,4630945797),(21,38085074315869460088864812),(22,2040039),(23,983093),(24,314468809833471633322033012780),(25,69823915520289691937439784),(26,35738087759892),(27,1062976521021718568),(28,1416267481563032150041148046574120163411820576),(29,118760410341428),(30,7231862348606625349765),(31,127008962355240),(32,544992186538917895),(33,571986635757338509791249891344),(34,9798991877),(35,69827377848407),(36,38085074315868360040349718),(40,119688342092277902438055995),(41,35738289020960),(42,40878406091895764278397132244477444136),(43,572014334193311791),(44,136901613223976),(45,6510190624),(47,70126183868681498664402984),(49,468430992672440327),(50,864760405808562240),(54,57177826205732),(56,79723788034088),(57,79723788017704),(59,75325540171817),(61,12483674284),(62,76775349870732973813530769),(63,1148554808606523488),(64,1148539965199753268),(65,8322334773),(66,11953958589105315053572),(67,1765453937969848326),(68,2555893127110229610961785361702952),(72,69827109380183),(75,15504023767),(76,572025879065534511),(78,114361021636744),(79,9731899432),(80,3911007016940120309782),(81,1769950940997263366),(82,8523702337),(83,38388006936220545789386818),(85,572023680042459177),(86,6912548900),(87,32040039488516880866050069),(88,563008231900094505),(89,563008233376489513),(90,67),(91,1031422182813761588),(92,1031430430157578280),(96,1220660),(97,9408839364679943987252),(98,32038895682285823443959815),(99,10000425012),(100,38387453479834795056046100),(101,12013690932),(102,7121298999746991915048),(106,314474552821496182661750202385),(108,9408771810685399113780),(111,5838807047),(113,307041168638461093199873425428),(116,257521753752053890361208266773),(118,262474118076961819944848523296),(119,12953575596),(123,572010483017015349),(124,459414994304696340),(125,67102504206531477988475000),(126,47834259382294),(127,77078097838974297084166184),(128,12483698728),(129,869298641998848141),(130,77078245480472634096861318),(132,66525151658025),(133,106115221454900),(134,19949084011750379718066185),(135,56631493320757),(136,4686036000757518966806),(137,12953518120),(138,309517050045152387211523686404),(139,136347495235593),(140,117656200593472),(141,4161183751),(142,4095636594410358448172),(147,9664208929),(150,8560118009300698333224),(155,828760198978109492),(156,101166680678452),(157,3556950021),(158,140203235475520),(161,828752501322260532),(162,80274080710696),(163,4021840609816753848364),(164,572014334193737775),(167,127008962027560),(169,12685000756),(170,572013784035155990),(172,4706083584322183127904194363318312),(173,4686035979864247795758),(174,1148554808674230324),(175,38085074315860113300439062),(176,846777896961998900),(178,90718635196456),(179,125905154768936),(180,126452293746752),(181,1112516666678607941),(182,125905692565556),(183,125905155432500),(184,2089153),(185,76773873559177350833766422),(186,1026915284114505769),(187,1035933475532513344),(188,140204444155944),(191,4685941425711475925000),(192,8523395679382683140228),(194,1117019716550582392),(195,9076843046387410673871),(197,2150190453584585937943940529537028),(199,96218475716648),(200,127005338427432),(201,125909048418501),(202,9076838540037728886919),(203,1148544913941979177),(204,12953559214),(205,2398355985748044693527),(206,8560118003803140268072),(207,172884213733463819398723349341585698930732),(208,13429792702690895691820),(210,657605269384101928),(211,314473646126955815360006520848),(212,74356870952064492213772296),(213,126451958227040),(214,3910988990995329368068),(215,70126147123818736689381428),(216,69827377856572),(217,6509723665),(218,468429893160902701),(219,171520758076205289155981451964782668529682),(220,29140346839060),(221,16711688232),(222,574460400068223072287630721064),(223,119688342092277902438055968),(224,8560118009300832780328),(225,136352328261673),(226,5838807072),(227,1148544913472086056),(228,136352394289193),(230,1035897191648772182),(234,69277554753589),(235,1026939476390346884),(236,53330676531248),(238,567510734566326359),(239,574460400068223070638363279400),(240,8321826825),(241,69277555040342),(242,16711983319),(245,1581240),(248,1148545463832207539),(249,8389607469),(250,846774597487591476),(251,216060880781411),(252,2535563670948496279326199267049492),(253,846777896022474804),(254,32040334685952309398511636),(255,106115287646248),(256,140199410892852),(259,213859440975876),(260,1040453574143393927),(261,125908510802022),(262,572014334193319983),(263,218256615145492),(264,47833453936662),(265,7449518127),(266,9076870068535266418775),(267,77078282337941882249027756),(268,936843840987472014),(271,1031448572636463144),(272,4685950432364330491944),(275,571992889958408224),(279,3837215523849904463880),(283,12550823988),(284,11879702568),(287,391841758306279428),(288,53332153065494),(289,6509740049),(292,17114325164),(294,76775349870732975155962041),(295,12953460776),(296,11879456808),(298,5839044670),(301,8560329707072433660089),(303,9371909807048072069152),(304,12685107252),(305,1022420481855356980),(306,1044961019980455988),(307,2555858464184223903071265800699922),(308,828760199582089268),(309,106115221299252),(310,9076798001593970188423),(314,17114456236),(316,1144040757645729833),(317,14429610036),(319,68723839246372),(323,9408839381174766108724),(324,14905446628856175140901),(332,1112492474402766900),(333,12953559092),(335,1044961022799355956),(340,828752501322965044),(343,136902151184436),(345,81922609872948),(346,127008962355252),(349,572025879132758024),(352,15089999660526313381934),(360,37480611392548597437677612),(362,29140413915141),(365,102815344263220),(376,1112490274037334068),(377,4021858611570007154696),(383,170158797841034064484387025182408703287314),(384,563016480653418504),(386,136904835899432),(390,563017027993190445),(392,828752501322186803),(403,9187586560124268249128),(404,27204004155144888637243396),(406,15638241320),(407,16712015912),(410,15638257704),(416,1044962115666501697),(418,1459221259950268420),(427,9076870068535266394199),(428,262151),(429,1148545463831027751),(433,1148545463832264791),(434,14967038048),(437,314473645979548504753575411756),(438,4685950410921437724716),(441,136903559790678),(447,12913153249393488019533),(448,55531914207237),(451,15053020595190753755202),(452,1031448572635545640),(459,16711868456),(479,53331481591825),(487,1024107),(491,8191223667918795579534),(495,1026926276277772352),(496,140204444524760),(506,9076770979996205965462),(512,4095636594410358423596),(514,314468808874110320605791567888),(516,53332421566486),(526,1148554259388358776),(530,69825498636353),(540,35737282281494),(543,468430990793498671),(544,572025876515348512),(545,53332153065504),(547,572013781887295510),(549,218257487446025),(550,70126220897290277409046660),(551,1148544913942167758),(558,2150190453584585924434242635489284),(568,468430990793490473),(573,1071984270166769830),(580,38387305950939093246844969),(601,544994385696464934),(605,8389091381),(606,572024229798355023),(611,1639370194458083372),(616,2545947948336170573830),(619,1648378493358686254),(629,140194712707159),(631,69825498456124),(634,126452159684713),(635,68723839180817),(641,554003234286264358),(671,69827377405997),(677,68723839295520),(679,38387158331941711203450884),(680,2150190453584585937947240675246101),(692,126452159406121),(700,1751936540138848260),(701,5839142982),(703,1787965337157812228),(705,1751958533056086060),(706,1823994134176776196),(708,9076838533990616522902),(711,79173159493665),(717,1044962115666501694),(720,3318049),(729,55530907574277),(730,1769972931565568044),(732,1783483730447679532),(734,1819512527466643500),(735,1842030525603495980),(738,1026874047126208553),(741,468430992672809039),(751,3318085),(752,563003284097843253),(754,572024229395554366),(755,57181114761233),(758,56628942954537),(759,14942340130748496445506),(760,14610298737421724516418),(762,1801492083522560018),(763,5838544903),(764,3318097),(767,1148544913942167745),(768,3285359),(771,3318111),(772,53330676514864),(794,68723839246356),(797,16644685944),(831,477438192128532521),(836,1144039658134380649),(854,563017030409134125),(858,454892702778163205),(859,125352648056937),(876,218257487486980),(878,14462814842529937571886),(880,6493974569610265067601),(882,1116972980930379896),(884,69825498669118),(891,69827176546369),(898,12885942379),(904,499956188252192790),(909,105561505751093),(916,1819512526996881452),(922,7181320242),(925,69827377741886),(927,56631157776406),(934,4161183766),(942,140203236565190),(943,3557064724),(945,262470492037476332793191841836),(950,140203236565158),(951,468429890140667909),(956,5838807060),(959,4026966036),(960,8523849788),(961,69823350833184),(962,69823350849574),(964,76774685648313290471948430),(965,8389099571),(973,4026966052),(974,6912925715),(975,4161183782),(977,69823350874150),(978,8523227183),(991,8523849836),(1002,6510092305),(1004,57181517258799),(1012,136904768676024),(1023,7121298999747529801873),(1026,3557081110),(1029,1044961022799282309),(1030,71939646587759314225987749),(1037,5839044646),(1040,2751725588),(1048,4058752127208035762198),(1052,5838635016),(1061,8523726907),(1062,1026939476390822036),(1063,56630687809558),(1064,56629010014249),(1071,495453140528439334),(1077,69827377872958),(1084,507923),(1085,562985690569449504),(1089,136354408882296),(1093,16040910974),(1097,1121522213645697148),(1098,14362984534),(1103,119688342092277903713206338),(1107,1117010915222388856),(1116,2435204416456364179460),(1118,68723033915437),(1119,32038895664264827462058000),(1123,572024229395554336),(1125,468430992873914404),(1126,2435204417556077133828),(1140,7674638256168252850309),(1143,69827377741889),(1144,6308945958),(1145,108308875231240),(1146,468418343120994309),(1152,122408425186410819356295234),(1159,9076798001593969721415),(1163,68726724984883),(1164,8389492827),(1174,563007134804754509),(1178,468430992605569092),(1179,3837386691975785865248),(1180,56629211316271),(1182,2150190453584585924434242635448324),(1199,2150098845719558045365482201071620),(1200,53332421566496),(1202,712771),(1203,56628405936150),(1204,53330676203540),(1212,53881573187643),(1213,8187830325),(1216,8120721449),(1220,544992182982221832),(1225,572025878663061569),(1229,69823350849558),(1235,14905446628856040955950),(1239,5838979125),(1241,68723436593172),(1245,572025878663061566),(1249,562985691710447648),(1263,9150337241971252297848),(1266,4362256401),(1270,1044962115666583639),(1288,4362240017),(1297,8191286718314249896081),(1303,53330676531260),(1305,8412652154646682542222),(1307,69825095983126),(1312,136349106503689),(1316,6912925737),(1321,1035933473250476073),(1322,4058752127208035762239),(1324,53332152950825),(1325,8523595835),(1330,135802438254779),(1335,140203236565127),(1340,69826370871318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731187 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x702034c06b0351 0x10c0cc825b0322 0x4cc04b868900d2 0x6429883d10012) (w 0x19408c824f066a 0x46400c870b005e 0x14cc0e44043805e 0x7340328043005e)) (q (w 0x3b2021c02f0006 0x178438d82e305ce 0xc0c13f860903ce 0x1c2a03cc12b058e) (w 0x1e404ac6ef0032 0x1c6c0584079805e 0x20c02180790606 0x1bac04440438006))) (q (q (w 0x1c0203cc70b0e56 0x22638c86d70112 0x108c28f84371099 0x3e41b183570176) (w 0x22426d852d066a 0x20c017853307fa 0x1e402183dd0006 0x1e602180030106)) (q (w 0x27940bd819d0c95 0x7440e786dc8113 0x2cc3bc89af0146 0x10c017898101be) (w 0xe04180790006 0xc181871b0165 0xe041804300f2 0x2d400d820f00a1)))) (q (q (q (w 0x2f42bf81be8087 0x834011805b0086 0x9642198063016a 0x25e2011c02f0916) (w 0x1dbc43c86e90652 0x96400d80e304e2 0x2e4324401b816a 0x96413881b3057a)) (q (w 0x1ac1e0809a8087 0x40c370842c80a3 0x3cc02d80d1113e 0x7840cc808b0266) (w 0xd642bf80510c92 0x5a028c24f016a 0x20140bd822309ca 0x1442c780e70116))) (q (q (w 0x1e6c49e81e703de 0xc9415e819901ee 0x158422d8113049a 0xc12c848b041a) (w 0xbc099824f016a 0x10c05e80bf065a 0x55c0da879a8087 0x39c3a682ed127a)) (q (w 0x18c00d80bf017a 0x122c10684330046 0x6e05a802f04b2 0x6c36380430e29) (w 0x78c39387090006 0xb0c07b401b805e 0x10e12c85508047 0x24b428783cd033d))))) (q (q (q (q (w 0x4ec0c581150866 0x14fc2a2897b0086 0xbc12c848b041a 0x18e0a387be80a3) (w 0xa435a837b0776 0x83c02886d901d6 0x122c10685b90086 0x15144bd853f04b2)) (q (w 0x8e1e7802f0046 0x1ad41bd83bd00c5 0x1b64075812f0052 0x16e402885a1041e) (w 0x122c10689b30b7a 0x15144bd853f04b2 0x12ec0214051805e 0x25ec011870300a2))) (q (q (w 0x122c12c820d0a7e 0x6c0018545005e 0x7e426389188047 0x186449a837b0776) (w 0x16fc01480670d6a 0x9644d9848b127a 0xbc3bf875f03da 0x1ec53283f880a3)) (q (w 0x114c10f84cb0326 0xd2c38b8431065a 0x11b442f846705c2 0x80c0c482130f3e) (w 0x12406880d300a2 0x1cac375848b07a2 0x52c08c801904b2 0x1dfc15e875f03da)))) (q (q (q (w 0x46400c870b005e 0x18540d04049805e 0x1b64281885f00b6 0x62c0c4821301ce) (w 0x2fc017848b127a 0x22f425d8259017a 0x1cac024870b04b2 0x8c08c80190dd6)) (q (w 0x6e01780030036 0x118c1e1837f0191 0xa41bd8377069e 0x17e4303820f0896) (w 0x269c0fe85b9127a 0x2d443c81ed057e 0xba43af877f0f46 0x2942458259041a))) (q (q (w 0x762011c02f1422 0x6a014c05705d6 0x257a011c0030046 0x2f405f84ef06b2) (w 0xbc24580290256 0xd5402080848053 0x16e42ef85850896 0x2d405280288093)) (q (w 0x46c4af819a8053 0x96410682e91336 0x16f2028c0bd017e 0x142024c48b0092) (w 0x8c01780a50916 0xa436780030036 0x8e00d80030046 0xa604c84410091)))))) (q (q (q (q (q (w 0x12612c893908b9 0x6c00181fd0e11 0x1bd400c872a80a3 0x15c31a805080af) (w 0x146017801b0046 0x18e36580190dd5 0x1e6c3048289145d 0x4ac1ac8585134e)) (q (w 0x15c12c89390e12 0x2fc033c02f00c6 0x22f40214079817a 0x96449c801505c6) (w 0x15c031805100f2 0xbc001801b0046 0x6e048802e802b 0x10fc1e485cb04cd))) (q (q (w 0x43c2bd873f1062 0xd4424580db135e 0x259400d802f0f3a 0x122200ac003002a) (w 0x6e01781830966 0x8e0a681b900d9 0xbc24589810035 0x26243ec802a8037)) (q (w 0x8c037802f10a2 0x122c0f189b300ae 0x122015c02f0036 0xac01a825905aa) (w 0x3c4011801b00ae 0xbc4c080030916 0x143a011c01500de 0xd142f3402b8bea)))) (q (q (q (w 0x17042ed805b0466 0x262410380e70fb2 0x260424589670cfe 0x1c2c05f806f005e) (w 0x6c02b81190032 0x2c40334035805e 0x2fc01a802f00ae 0x9ba01ac01b017a)) (q (w 0x1b40f481d5122e 0x6c01a814d05e6 0xbc001848b0046 0x54524801500de) (w 0x6437840038006 0x107c51140158e2e 0x8e24886f08037 0xbe04e83c51129))) (q (q (w 0x434425846311e5 0x1e9416887850712 0x14c43c82570a42 0xc3c15e81f50f06) (w 0x4ac39386e70916 0xc0b381e305d2 0x1bec04b871f0182 0x65438f40358006)) (q (w 0x2b4003807b002e 0x52c0b6816f046e 0x7ec0b0829904c6 0x2ec18782bd04f6) (w 0xba401a88210386 0x1bec09583030a66 0x109401ac00303c6 0x1e7420482668087))))) (q (q (q (q (w 0xd4412a82e714aa 0x12606d82410916 0x53c07f83d30899 0x29bc3ae852d065a) (w 0x12641b140518006 0x1c7c227875d0756 0xd41ee86e70092 0x13d201ac0430e66)) (q (w 0xd43844043812e 0xacc1548006806b 0x9940e0812d009a 0x7fc0b3832d049e) (w 0xd4029c6c70006 0xa3c17688be80c7 0x7d428b825700d2 0x1b1c393829b0182))) (q (q (w 0x52c0bf818307a2 0x1bc4c480ad03ce 0x10c10587090006 0x18c0f186fb006a) (w 0x1ccc4f687088087 0x742b484990bfe 0x10c01a86c707ba 0x1c400940358006)) (q (w 0x10e0018239031e 0xf441a381930301 0x424070890e80c7 0xf4419e819300c6) (w 0x16419340638a62 0x79439740678006 0x14c42c4406d806a 0xd601a872e80f3)))) (q (q (q (w 0x16438484251125 0x1b437d80530006 0xb42b44053806a 0x14c03680350df6) (w 0x1c047807a806b 0x3bc0b780010242 0xfe405b81f50a22 0x101c1a580d104ae)) (q (w 0x1cec2388295051e 0xa6c060803507a2 0xc0c1827b0266 0x14e177815a8003) (w 0x202a036c003006a 0x1ca2041c00302de 0x21614a829102fa 0xc3406a89c3034d))) (q (q (w 0x2d417481d90256 0x7fc085408b8a8a 0x1a40b585e6811f 0xd1c039803c8133) (w 0x1f403d8043000e 0x30413d82db0262 0xf6001832d02ce 0x2642b0808b0c6e)) (q (w 0x59c01a83d1065a 0x4da021c7050006 0x1c039c0cb018e 0x9940e0805f031e) (w 0xcb402181ff049e 0x151425e800302ce 0x23d2021c45b006a 0x1ac5088029076e))))))) (q (q (q (q (q (q (w 0x40431f812709fe 0x133c06082db007a 0xba437b830d10f2 0x15840b380b50d76) (w 0x1c0c22d80350a8a 0x482014c003065a 0x1d4003813501c2 0x4b40c7821d0436)) (q (w 0x93c13281c100be 0xcb41b2802903fe 0xc22d81670086 0x10e04786b88053) (w 0x1bd437784bd0116 0xd42a281670052 0x23c35f40298006 0x59c04b87190442))) (q (q (w 0x1c0203dc0030052 0xa403d807d812e 0x1bbc110804280f7 0xa403d80438dea) (w 0x762014c00302ce 0x4ac18685e50072 0xe62a280b505d2 0x1c6401c808f02ed)) (q (w 0x122c01a8167012e 0x10c245807d0006 0xc0b380290916 0x25c00c803c8053) (w 0xf4400c80990c96 0x59c014832d012a 0x13440d940438006 0x1ee00185e70486)))) (q (q (q (w 0x27c06c80c30349 0x108c03d863d0262 0x4640958359112a 0x25405a80430dfa) (w 0x1bf2021c0030052 0x122c0e6809700a2 0x23a014c0290086 0x55405340438006)) (q (w 0xca03ec0db016a 0x7fc12782bd0ffe 0x12fc35d80ef0362 0x1c0401b8341007e) (w 0x11c03e832d0122 0xce001803502ce 0x141e587350be1 0x84030823f1172))) (q (q (w 0x25a402d844301e6 0x102405a80490256 0x6da002c00301b6 0x213c39f8a55087e) (w 0x5dc35f83510f3a 0xf7405a86c900a2 0xcc00280db0812 0xa4c05d8310806f)) (q (w 0x70402e817b1072 0x59c196824f025a 0xdc00181ff01b6 0x77438040378052) (w 0xdc38580510356 0xa601483dd0066 0x772019c521053d 0xf452040378916))))) (q (q (q (q (w 0x8a42da8086807f 0x1e0c22084f7004a 0x191c1e081b3119a 0x1c8c05a80d7007a) (w 0x151409584bd0ac2 0xa401a80970e3a 0xa401f40258006 0x3ca01ec561012e)) (q (w 0x1c1c01e812b004a 0xf5c03a40258052 0x6f410e88a71106 0x99409681db05ee) (w 0x7fc127805f0382 0xcb401480250d8a 0x96001809702ce 0x3c37280550c75))) (q (q (w 0x30416d810104f6 0x59c20e852f07a2 0x4a007c0030052 0xc02e8a4104a2) (w 0x9400787308027 0x3e01486f90052 0x36c095811701e5 0x4c07940258e0e)) (q (w 0x36c095881b02f6 0xf74028871d06a2 0x3c01a89930e62 0x1ca007c0290e0e) (w 0x277c0e040138006 0xcb41278265025a 0xc0b381ff0026 0x3e014800f0d8a)))) (q (q (q (w 0x21ac4e182bb0801 0x60c0be828d039a 0x1bc41080f301d2 0xc05a849710f6) (w 0x11041b588ee8053 0x50a01ec545044e 0xa343b6830f0012 0x3cc05d80e902f6)) (q (w 0xf424b806f1042 0x10ec014845b10f6 0xa60018035016a 0xc24185878b051d) (w 0x1c0403781831312 0x25c377403d8256 0x4ac01a803d007f 0x3c18181c30052))) (q (q (w 0xf652487008053 0x1c2c29684db0429 0xf424c83410932 0x3c01481c50256) (w 0x603680008053 0x187430081f70055 0xaec435873b09ae 0x5f40e6802b8a8a)) (q (w 0x3a4146828b0306 0x2d441080f30152 0x146001806f092e 0x5fc25981e70809) (w 0x125c0c180ad1312 0x13c1da405580de 0x107c43584cf000e 0xc01a827b00da)))))) (q (q (q (q (q (w 0xf14474809d0de6 0x190c1298017011a 0x49409480550d7e 0x13e21d803500a2) (w 0x1bbc38080010d75 0x6a000c04f092e 0xa3c068801705c2 0x4a412b815f0c96)) (q (w 0x2540fa81e70fb2 0x60c05689890012 0x73400c80c10536 0x402b811900ca) (w 0x144092806f092e 0x6001843b006a 0x13e004806308a9 0xa2c3b6802b0232))) (q (q (w 0x3a40bd817d051a 0x10ec41080f30152 0x1bc24b8035016a 0x424c843708b6) (w 0x1e2423d402b8006 0x23403b804b009a 0x94c00b802f09ba 0x25c35c863d01de)) (q (w 0x126404182b50252 0xc2b08125086e 0x64027402f807e 0x1264015802f0232) (w 0xa40078001086e 0xae023807c8003 0xd424c80530b35 0x2ac01587010006)))) (q (q (q (w 0x4014800f006a 0x1b2414d81f4805f 0xd5c28b852d0012 0xc24c84371116) (w 0x1de405d8a4902d2 0x40078029005e 0xa5407480f48003 0x1bc05a8183091e)) (q (w 0xa600182e90256 0xa4017c1850e39 0x3c00087070876 0x2041178646807f) (w 0x1bc0c1848f0842 0x401f8731001e 0xfe000802f0006 0x123c0c180b501d1))) (q (q (w 0x86407740478006 0x5c04683c50036 0x11c41081290c8e 0x6e383813301a2) (w 0x86447488a701f5 0x5c441808d078a 0x6c121864704a6 0x1b1401787070266)) (q (w 0x4007843b007e 0x11ea00dc0010df2 0xbe03b804d06c2 0x191c12983c50139) (w 0x36c4c986c50486 0xec10b880c807f 0x61c22681050026 0x29bc3ae81970386))))) (q (q (q (q (w 0xfc39885ff0a5a 0x126426e8083005e 0x1c7421b8035056a 0xff400b800f1492) (w 0xc000801b07ba 0x1a000c0010e0e 0x4b40e08265009a 0x59c009832d049e)) (q (w 0x30405b400f8006 0x794000401b8006 0x19c06082f0805f 0xc000816700b2) (w 0x1bf401486ee8077 0xb4379843b07c2 0xfe017803b0002 0x164095817904bd))) (q (q (w 0x6bc15e80030002 0x1bbc0b38059060a 0xc0178001007e 0x1294019801a807f) (w 0x5a00dc0030002 0x1bf400dc01b04ea 0x1bcc377803f0052 0x4016843b005e)) (q (w 0x1ae415781ea8053 0xc0148001005e 0x1c2c0ae86ba8053 0x8e40ef402f8006) (w 0x6bc001815304c2 0x59c00980070076 0x402c830504ca 0xb401e40138006)))) (q (q (q (w 0xd400080131376 0x9e2019c2e90052 0xa400980330036 0x1afa009c001005a) (w 0x164007817902e6 0xa406d8013005a 0x190a00dc0030002 0x1afc157824304d6)) (q (w 0x4016801b1492 0xc01480db0026 0x16400786ba8037 0xb401e80030002) (w 0x4c014801b0002 0x3e27b87628003 0x4e2009c003026d 0xc0b0401b8006))) (q (q (w 0xce00182ae8053 0x30201ac00303e9 0xc166403b8006 0xfe0018152807b) (w 0x9ea023c00304d1 0xc006404b8006 0x13600182d0801b 0x22e2027c0030535)) (q (w 0xc2e240518006 0x156001828680a7 0xdb202bc0030401 0xc0ad405f8006) (w 0x18e00180c480c3 0x7fa02cc00300b1 0xc0b240658006 0x76001801c80cf)))))))) (q (q (q (q (q (q (w 0x7aa001c0030199 0x52c01a406d8066 0x1d603281ea80e7 0x1be203bc04f0051) (w 0x254383407d86e6 0x1c6038809e8103 0x24dc52d80af12f1 0x13407a805b0866)) (q (w 0x1c5435b810d0442 0x1e9405281e90072 0x14c0ec830f10f2 0xe600082e90256) (w 0xe2026c5e50239 0xcfc1bd4039816a 0x8c448083c100d6 0x160c2de85c10856))) (q (q (w 0x134435406b8292 0x7a4035804d8a8a 0x4ac3c1830f0882 0x417487130e46) (w 0x11040f4804c80d7 0xba40958783061e 0x4389806b090e 0x14c05a80390e5e)) (q (w 0x1c402240398002 0x21e437485f10afe 0xbbc03040458096 0x1ec31b8045009b) (w 0x1b041ef835900b6 0x43638545118e 0x18c022405b8d8a 0x7cc3df87810982)))) (q (q (q (w 0x1b1c02685450bca 0x14c02d81290c6e 0xe435e86c10d72 0x232a01cc001016a) (w 0x4341a180f5004e 0x100424284330702 0x21ac2de83a10b0a 0x35c384844111de)) (q (w 0xc3c05087a503d2 0xba443c87030626 0x512013c0010dfe 0x136025804580e2) (w 0x1343c0830b05fd 0x124438485450d5a 0xba443c8027024e 0x1c1c37786bb0e06))) (q (q (w 0x405a80390dfe 0x1da01cc075004f 0x14c01c405b8076 0x1cc05640618002) (w 0x82413687010a2e 0xf42f6870080d7 0x15e406885c900f2 0x1ac003801f035a)) (q (w 0xd9402f806310f2 0x5c2a2878103e6 0xec027804b0e12 0xf4438186cf0606) (w 0x7e01c8061004e 0x1d201cc00100a5 0x9c00f86ef00a6 0xb04187401f8002))))) (q (q (q (q (w 0x121c4968149070e 0xf61cb801e804f 0x9a02fc8ef0df5 0x1b2c02f840b0822) (w 0x10cc37d812b0dea 0x14cc17486f100fa 0xf435c801f0002 0x7c1cb86ee804f)) (q (w 0x9e00f81bb004e 0x17e000803d80a6 0x5c1fa80d1088d 0x1c0429583d107f6) (w 0x9c00f802d00be 0x7c036805f0d76 0x7c01e86ee803f 0x1094363401f8002))) (q (q (w 0x5d2013c01f0056 0x74397403d808e 0x1cbc055871e803b 0xf8c2d9854e808f) (w 0x2d406d840f0e2a 0x74023845b0002 0x75a00ec01f004e 0xac00f40478a46)) (q (w 0x19c023401d803a 0x194021803b00b6 0x72015c3fd0002 0x1c5200ec02700da) (w 0x7438440278002 0x84438881108087 0x1bfc06d82e914f2 0x400f801d0d76)))) (q (q (q (w 0x17e03a805b8086 0x17bc0f980310109 0x124c03782bb0602 0x7c06d8a3700be) (w 0x10c2a287030d9e 0x400e87070dfe 0xd440ac88308063 0x93c1978001090e)) (q (w 0x7c01980db1492 0x7437f802d0e02 0x76000805b0062 0x4e000803d0025) (w 0x190407e83bf001d 0x17dc028809f0796 0x3cc2a5802100ba 0x4ac4b089690872))) (q (q (w 0x400a870f01b6 0x400a8037003a 0x2d43898027003a 0x12401b400f8002) (w 0x64026864a802b 0x34022401f803a 0x1ec00f83fd0c7a 0x121405a812b0082)) (q (w 0x7404a8001001e 0x1f540268646801f 0x74040800f0df2 0x7405a8014801f) (w 0x3e0078025001e 0x1a240408069003d 0xf4400787210a62 0x56000801d0dfa)))))) (q (q (q (q (w 0x1c2c002c01d0009 0x18f200ac01d002a 0x341ac807b008a 0x8c37783fd0256) (w 0x5405a80010032 0x160028700803f 0x101c478835b07cd 0x8606d833506c6)) (q (w 0x7c00a800f000a 0x19c0f88034800b 0x8240e38007007e 0xcd401d84210096) (w 0xf44398800f0e3a 0x1e00e80050df2 0x1600380050049 0x36c1a880891035))) (q (q (w 0x16419787e90dfa 0x24002802d0e42 0x1402c8179003a 0x1e02c8178800b) (w 0x7400280750d91 0x13c17d8002801f 0x18da001c6c5049e 0x36c0068243008a)) (q (w 0x64002811907fa 0xac00e8001001e 0x14001800f0032 0x8435f4003801e) (w 0x400283df09d6 0x1400780190232 0xc3838075003a 0xe4001c00f000e)))) (q (q (q (w 0x1e0b886c4800b 0x1c2c007ca5900a5 0x560008003003a 0x2342918a3307b5) (w 0x192c00b8035078a 0x494094803b009e 0x9e401683fd01e6 0x1bc02983dd01b6)) (q (w 0x1c2c00480150d92 0x26001801d0002 0xc00080470025 0x24c08381228027) (w 0x92402a80570052 0x4400d80e50846 0x3401d80130016 0x2e1fe81c30002))) (q (q (w 0xc18185330032 0x2e0058002801b 0x6000800f0005 0x1c04524807f0ddd) (w 0x340008707005a 0x2a000c0030012 0x2e00c853302e2 0xb40b88a530005)) (q (w 0x160058005000e 0x1c041fd8a490231 0x14383813d005e 0x7400080090016) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h110 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2731187 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1128,(R u37 Z2290 37),Z3706⟩,⟨(R (R Z296 u69 69) u102 102),(R Z1337 u122 122),Z2646,Z4016⟩,⟨(R u78 Z698 78),(R Z1601 u91 91),(R (R u120 Z2911 120) u128 128),(R Z4134 u112 112)⟩,⟨(R u27 Z944 27),(R u37 Z1878 37),Z3322,(R u27 Z944 27)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R u79 Z2427 79),Z3822⟩,⟨Z401,(R (R Z1444 u76 76) u91 91),(R u120 Z2680 120),Z4037⟩,⟨(R u79 Z775 79),(R Z1654 u128 128),(R u121 Z2943 121),Z4153⟩,⟨Z995,(R u37 Z1972 37),Z3473,Z995⟩⟩,⟨⟨(R u1 Z92 1),Z1219,Z2560,Z3910⟩,⟨(R (R Z484 u14 14) u42 42),Z1504,Z2770,Z4073⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1725 36),(R (R Z3104 u122 122) u128 128),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1037,(R u36 Z2029 36),Z3545,Z1037⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1268 121),Z2610,Z3997⟩,⟨(R u79 Z551 79),Z1553,(R u120 Z2840 120),Z4094⟩,⟨Z920,Z1810,Z3211,Z920⟩,⟨(R u85 Z1073 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3641,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1133 21),Z2383,Z3756⟩,⟨(R u79 Z331 79),(R u27 Z1353 27),Z2651,Z4021⟩,⟨(R u78 Z718 78),Z1614,(R u57 Z2926 57),(R (R Z4139 u112 112) u126 126)⟩,⟨(R u27 Z954 27),(R u101 Z1894 101),Z3328,(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z44 1),Z1190,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3854⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2688,Z4043⟩,⟨(R u12 Z795 12),(R Z1658 u128 128),(R u121 Z3027 121),(R Z4159 u126 126)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1988 101),Z3496,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1223 120),(R (R Z2567 u58 58) u178 178),(R Z3916 u126 126)⟩,⟨(R u78 Z502 78),Z1515,(R Z2777 u56 56),Z4078⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1761 u100 100) u102 102),(R u57 Z3112 57),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1041,(R u57 Z2076 57),Z3598,Z1041⟩⟩,⟨⟨(R u12 Z158 12),Z1288,(R Z2617 u179 179),Z4001⟩,⟨(R u12 Z567 12),(R u27 Z1560 27),Z2850,(R Z4100 u126 126)⟩,⟨Z925,(R Z1815 u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z925⟩,⟨(R u21 Z1078 21),Z2204,Z3649,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1143 21),Z2390,Z3810⟩,⟨(R u79 Z344 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u36 Z2661 36),Z4027⟩,⟨(R u79 Z764 79),(R (R Z1630 u64 64) u160 160),(R u121 Z2935 121),Z4143⟩,⟨Z969,(R u37 Z1908 37),Z3412,Z969⟩⟩,⟨⟨(R u65 Z64 65),(R Z1205 u56 56),Z2488,Z3899⟩,⟨(R Z429 u137 137),(R Z1470 u157 157),(R u37 (R u21 Z2716 21) 37),(R Z4048 u126 126)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 (R u1 Z1677 1) 37),(R u121 Z3039 121),Z4166⟩,⟨Z1022,(R u101 Z1998 101),Z3505,Z1022⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1227 120),(R Z2588 u122 122),Z3983⟩,⟨Z512,(R Z1525 u14 14),Z2823,(R Z4086 u112 112)⟩,⟨Z897,(R u36 Z1773 36),Z3129,Z897⟩,⟨(R u21 Z1057 21),(R u121 (R u106 Z2093 106) 121),Z3604,(R u21 Z1057 21)⟩⟩,⟨⟨Z173,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2628,Z4006⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1577 u15 15),(R u120 Z2886 120),Z4125⟩,⟨Z930,(R u36 Z1831 36),(R Z3260 u128 128),Z930⟩,⟨(R u21 Z1083 21),Z2218,Z3665,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1158 85),(R Z2406 u15 15),Z3817⟩,⟨(R Z378 u136 136),Z1433,(R u120 Z2674 120),(R Z4032 u126 126)⟩,⟨(R u79 Z771 79),Z1634,(R u121 Z2939 121),Z4148⟩,⟨(R Z988 u91 91),(R u37 Z1960 37),Z3418,(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1215 120),Z2537,Z3904⟩,⟨Z455,(R u85 Z1493 85),(R u101 (R u85 Z2742 85) 101),Z4069⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R (R Z3099 u122 122) u128 128),Z830⟩,⟨Z1029,(R u36 Z2016 36),Z3521,Z1029⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),(R Z2593 u122 122),Z3989⟩,⟨(R u12 Z521 12),Z1537,(R Z2830 u56 56),Z4090⟩,⟨Z903,Z1785,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z903⟩,⟨(R u85 Z1064 85),(R u106 Z2158 106),Z3613,(R u85 Z1064 85)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z1325,Z2642,Z4012⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1588,(R (R u120 Z2907 120) u128 128),Z4130⟩,⟨Z934,(R (R (R u36 Z1843 36) u44 44) u164 164),Z3317,Z934⟩,⟨(R u85 Z1107 85),Z2222,Z3694,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,(R u37 Z2291 37),Z3752⟩,⟨Z300,(R Z1338 u122 122),Z2647,Z4017⟩,⟨(R u78 Z705 78),Z1606,(R u57 Z2923 57),(R Z4135 u112 112)⟩,⟨(R u27 Z945 27),(R u37 Z1879 37),Z3323,(R u27 Z945 27)⟩⟩,⟨⟨(R u1 Z38 1),Z1180,(R u79 Z2428 79),Z3823⟩,⟨Z403,(R (R Z1445 u76 76) u91 91),Z2682,Z4040⟩,⟨(R u79 Z776 79),(R Z1655 u128 128),(R u121 Z2944 121),Z4156⟩,⟨Z1001,(R u101 Z1985 101),Z3488,Z1001⟩⟩,⟨⟨(R u1 Z102 1),Z1220,(R (R Z2562 u58 58) u178 178),Z3911⟩,⟨(R u78 Z491 78),Z1507,Z2771,Z4074⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1728 36),Z3105,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1038,(R Z2035 u56 56),Z3546,Z1038⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1271 121),Z2613,Z3998⟩,⟨(R u79 Z556 79),(R u27 Z1554 27),(R u120 Z2841 120),Z4097⟩,⟨Z922,Z1811,Z3231,Z922⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3642,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),Z2385,Z3757⟩,⟨(R u79 Z334 79),(R u27 Z1355 27),(R u36 Z2655 36),Z4024⟩,⟨(R u79 Z756 79),Z1620,(R u57 Z2927 57),(R Z4140 u112 112)⟩,⟨(R u27 Z956 27),(R u101 Z1896 101),Z3373,(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z45 1),Z1193,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3866⟩,⟨(R u1 Z411 1),(R u21 Z1456 21),(R u120 Z2691 120),Z4044⟩,⟨(R u12 Z796 12),Z1659,(R u121 Z3028 121),Z4160⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1995 101),Z3500,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1224 120),Z2571,Z3917⟩,⟨(R u106 (R u78 Z503 78) 106),Z1518,(R u120 Z2792 120),Z4083⟩,⟨Z883,Z1765,(R u57 Z3117 57),Z883⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),Z3601,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1293,(R (R Z2618 u59 59) u179 179),Z4002⟩,⟨(R u12 Z570 12),Z1562,Z2851,Z4101⟩,⟨Z926,(R u36 Z1819 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z926⟩,⟨(R u21 Z1080 21),Z2205,Z3651,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),Z2394,Z3811⟩,⟨(R u79 Z346 79),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2662,Z4028⟩,⟨(R u79 Z766 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2936 121),Z4145⟩,⟨Z972,(R u37 Z1911 37),Z3413,Z972⟩⟩,⟨⟨(R u65 Z65 65),(R Z1206 u56 56),(R u57 Z2490 57),Z3900⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),(R u37 (R u21 Z2719 21) 37),Z4049⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 (R u1 Z1678 1) 37),Z3052,(R Z4167 u126 126)⟩,⟨Z1024,(R u101 Z2000 101),Z3506,Z1024⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1228 120),(R Z2589 u122 122),Z3984⟩,⟨(R u27 (R u12 Z515 12) 27),Z1527,Z2824,Z4087⟩,⟨Z898,(R u36 Z1774 36),(R u121 Z3144 121),Z898⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2100 106) 121),Z3608,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z179,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2630,Z4007⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1582 79),(R u120 Z2889 120),Z4126⟩,⟨Z931,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z3261 u128 128),Z931⟩,⟨(R u21 Z1085 21),Z2219,Z3666,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),(R Z2408 u15 15),Z3818⟩,⟨(R Z379 u136 136),Z1435,Z2675,Z4033⟩,⟨(R u79 Z772 79),Z1637,(R u121 Z2940 121),Z4149⟩,⟨Z989,(R u37 Z1961 37),Z3443,Z989⟩⟩,⟨⟨(R u65 Z71 65),Z1216,Z2541,Z3905⟩,⟨Z459,Z1496,(R u101 (R u85 Z2745 85) 101),(R Z4070 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R Z3100 u122 122) u128 128),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1030,(R u36 Z2022 36),Z3522,Z1030⟩⟩,⟨⟨Z139,(R u57 Z1242 57),Z2594,Z3990⟩,⟨(R u27 (R u12 Z522 12) 27),(R u78 Z1538 78),(R u120 Z2837 120),Z4091⟩,⟨Z904,Z1791,(R (R (R Z3180 u58 58) u64 64) u190 190),Z904⟩,⟨(R u85 Z1066 85),(R (R u106 Z2167 106) u122 122),Z3632,(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1328,Z2643,(R Z4013 u126 126)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1589 79),(R u120 Z2908 120),(R Z4131 u126 126)⟩,⟨Z936,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3318,Z936⟩,⟨(R u85 Z1108 85),(R u106 Z2252 106),Z3697,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),(R (R Z2299 u46 46) u173 173),Z3753⟩,⟨(R (R Z322 u5 5) u15 15),(R Z1339 u122 122),Z2649,Z4019⟩,⟨(R u110 (R u78 Z706 78) 110),Z1608,(R u57 Z2924 57),(R Z4136 u112 112)⟩,⟨Z946,(R u37 Z1882 37),Z3325,Z946⟩⟩,⟨⟨(R u1 Z40 1),Z1182,(R (R Z2429 u109 109) u112 112),Z3824⟩,⟨Z404,Z1447,(R u120 Z2684 120),(R Z4041 u112 112)⟩,⟨Z777,(R Z1656 u128 128),(R (R u121 Z2945 121) u122 122),Z4157⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1986 101),Z3489,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1221 120),(R (R Z2563 u58 58) u178 178),Z3913⟩,⟨(R u106 (R u78 Z492 78) 106),Z1511,Z2773,Z4076⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1737 u42 42),(R u57 Z3106 57),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1039,(R u120 Z2047 120),Z3547,Z1039⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1280 121),(R (R Z2615 u59 59) u179 179),(R Z3999 u112 112)⟩,⟨(R (R Z562 u76 76) u91 91),Z1557,(R u120 Z2842 120),Z4098⟩,⟨Z923,(R Z1813 u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191),Z923⟩,⟨Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3644,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1141 21),Z2387,Z3767⟩,⟨(R u79 Z335 79),(R u27 Z1358 27),Z2656,(R Z4025 u112 112)⟩,⟨(R u79 Z760 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2928 57),Z4141⟩,⟨Z959,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3384,Z959⟩⟩,⟨⟨(R Z61 u130 130),Z1196,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u1 Z414 1),(R u21 Z1461 21),Z2700,Z4045⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),(R u121 Z3036 121),Z4161⟩,⟨Z1016,(R u101 Z1996 101),Z3501,Z1016⟩⟩,⟨⟨(R u65 Z117 65),Z1225,Z2583,Z3981⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1521 u14 14),(R (R Z2804 u102 102) u126 126),Z4084⟩,⟨Z894,(R u36 Z1770 36),(R u57 Z3118 57),Z894⟩,⟨(R u21 Z1050 21),(R u57 Z2083 57),Z3602,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1305,(R (R Z2619 u59 59) u179 179),Z4003⟩,⟨(R u12 Z576 12),(R u27 Z1566 27),Z2852,Z4102⟩,⟨Z927,(R u36 Z1822 36),(R Z3258 u128 128),Z927⟩,⟨(R u21 Z1081 21),Z2206,Z3661,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1154 u151 151),Z2399,Z3813⟩,⟨Z353,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u36 Z2663 36),Z4029⟩,⟨(R u79 Z769 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2937 121),(R Z4146 u126 126)⟩,⟨Z981,Z1958,Z3415,Z981⟩⟩,⟨⟨(R u65 Z67 65),(R Z1208 u56 56),Z2511,Z3901⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),(R u37 (R u21 Z2720 21) 37),Z4065⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1692 65) 101),Z3087,(R u79 Z811 79)⟩,⟨Z1026,Z2009,Z3517,Z1026⟩⟩,⟨⟨(R u65 Z128 65),Z1229,(R Z2591 u122 122),Z3987⟩,⟨(R u12 Z516 12),(R u78 Z1529 78),(R Z2827 u56 56),Z4088⟩,⟨Z899,(R u36 Z1775 36),(R (R Z3155 u109 109) u126 126),Z899⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3609,(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2639,Z4008⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1583,(R u120 Z2892 120),Z4127⟩,⟨Z932,(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z3262 u128 128),Z932⟩,⟨(R u85 Z1103 85),Z2220,Z3668,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),Z2425,Z3820⟩,⟨Z391,Z1438,Z2677,Z4035⟩,⟨(R u79 Z773 79),Z1643,(R u121 Z2941 121),Z4151⟩,⟨Z990,(R u37 Z1969 37),Z3445,Z990⟩⟩,⟨⟨Z87,(R u120 Z1217 120),Z2547,Z3908⟩,⟨(R u12 Z462 12),Z1500,(R u101 (R u85 Z2746 85) 101),Z4071⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R (R Z3101 u122 122) u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1033,(R u36 Z2024 36),Z3524,Z1033⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1248 27) 57),Z2604,Z3991⟩,⟨(R u27 Z528 27),(R u78 Z1540 78),(R u120 Z2838 120),Z4092⟩,⟨Z906,Z1808,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z906⟩,⟨(R u85 Z1068 85),Z2170,Z3635,(R u85 Z1068 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1331,Z2644,(R Z4014 u126 126)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1595 79),(R (R u120 Z2909 120) u128 128),Z4132⟩,⟨(R u27 Z941 27),(R u37 Z1873 37),Z3319,(R u27 Z941 27)⟩,⟨(R u85 Z1109 85),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3701,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u21 Z1131 21),Z2382,Z3755⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1340 u122 122),(R u36 Z2650 36),Z4020⟩,⟨(R u110 (R u78 Z707 78) 110),Z1609,(R u57 Z2925 57),(R Z4138 u112 112)⟩,⟨(R u27 Z953 27),(R u37 (R Z1888 u5 5) 37),Z3327,(R u27 Z953 27)⟩⟩,⟨⟨(R u1 Z43 1),Z1187,Z2444,Z3825⟩,⟨Z405,(R u21 Z1449 21),(R u120 Z2686 120),Z4042⟩,⟨(R u12 Z794 12),(R Z1657 u128 128),(R u121 Z3026 121),(R Z4158 u126 126)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1987 101),Z3491,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),Z1222,(R (R Z2565 u58 58) u178 178),Z3915⟩,⟨(R u106 Z495 106),Z1513,(R Z2776 u56 56),(R Z4077 u126 126)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1758 106),(R u57 Z3111 57),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1040,(R (R (R Z2059 u100 100) u102 102) u112 112),Z3551,Z1040⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1282 u91 91),(R (R Z2616 u59 59) u179 179),(R Z4000 u112 112)⟩,⟨(R u12 Z566 12),(R u27 Z1558 27),Z2849,(R Z4099 u126 126)⟩,⟨Z924,(R Z1814 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),Z924⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3645,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1142 21),Z2388,Z3769⟩,⟨(R u79 Z343 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u36 Z2657 36),Z4026⟩,⟨(R u79 Z762 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4142⟩,⟨Z968,(R u37 Z1906 37),Z3385,Z968⟩⟩,⟨⟨(R u65 Z63 65),Z1199,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3870⟩,⟨(R u1 Z415 1),(R u21 Z1462 21),(R u37 (R u21 Z2710 21) 37),Z4047⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),(R u121 Z3037 121),(R Z4165 u126 126)⟩,⟨Z1020,(R u101 Z1997 101),Z3503,Z1020⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1226 120),Z2586,Z3982⟩,⟨(R u106 Z505 106),(R Z1524 u14 14),Z2806,(R Z4085 u112 112)⟩,⟨Z896,(R u36 Z1771 36),(R u57 Z3124 57),Z896⟩,⟨(R u21 Z1052 21),(R Z2086 u42 42),Z3603,(R u21 Z1052 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2620 u59 59) u179 179),Z4004⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u27 Z1571 27),Z2858,(R Z4124 u112 112)⟩,⟨Z929,(R u36 Z1825 36),(R Z3259 u128 128),Z929⟩,⟨(R u21 Z1082 21),Z2217,Z3663,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),(R Z2404 u15 15),Z3816⟩,⟨(R Z375 u136 136),Z1431,(R u36 Z2667 36),Z4031⟩,⟨(R u79 Z770 79),Z1633,(R u121 Z2938 121),Z4147⟩,⟨(R Z983 u91 91),(R u37 Z1959 37),Z3417,(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1213,(R u121 Z2516 121),Z3903⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),(R u101 (R u85 Z2736 85) 101),Z4066⟩,⟨(R u78 Z817 78),(R u101 (R u65 Z1698 65) 101),Z3098,(R u78 Z817 78)⟩,⟨Z1028,Z2011,Z3519,Z1028⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R Z2592 u122 122),Z3988⟩,⟨(R u27 (R u12 Z520 12) 27),(R u78 Z1532 78),(R Z2829 u56 56),Z4089⟩,⟨Z901,Z1782,Z3167,Z901⟩,⟨(R u85 Z1062 85),(R u110 (R u106 Z2154 106) 110),Z3610,(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1319,Z2641,Z4011⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1587 79),(R (R u120 Z2906 120) u128 128),Z4128⟩,⟨Z933,(R (R (R u36 Z1842 36) u44 44) u164 164),Z3263,Z933⟩,⟨(R u85 Z1106 85),Z2221,Z3670,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1168 85),(R u79 Z2426 79),Z3821⟩,⟨Z400,(R (R Z1441 u76 76) u91 91),(R u120 Z2678 120),Z4036⟩,⟨(R u79 Z774 79),Z1653,(R u121 Z2942 121),(R Z4152 u126 126)⟩,⟨Z992,(R u37 Z1970 37),Z3470,Z992⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1218 120),Z2548,(R Z3909 u112 112)⟩,⟨(R u12 Z473 12),Z1501,Z2753,Z4072⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1724 36),(R Z3102 u122 122),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1035,Z2026,Z3525,Z1035⟩⟩,⟨⟨(R u12 Z149 12),(R u57 (R u27 Z1251 27) 57),Z2607,Z3992⟩,⟨(R u27 Z532 27),(R u78 Z1543 78),(R u120 Z2839 120),Z4093⟩,⟨Z908,Z1809,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z908⟩,⟨(R u85 Z1069 85),Z2181,Z3639,(R u85 Z1069 85)⟩⟩,⟨⟨(R u78 Z290 78),(R Z1336 u122 122),Z2645,Z4015⟩,⟨(R u79 Z656 79),(R u79 Z1599 79),(R (R u120 Z2910 120) u128 128),(R Z4133 u112 112)⟩,⟨Z943,(R u37 Z1875 37),Z3321,Z943⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),Z3703,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
