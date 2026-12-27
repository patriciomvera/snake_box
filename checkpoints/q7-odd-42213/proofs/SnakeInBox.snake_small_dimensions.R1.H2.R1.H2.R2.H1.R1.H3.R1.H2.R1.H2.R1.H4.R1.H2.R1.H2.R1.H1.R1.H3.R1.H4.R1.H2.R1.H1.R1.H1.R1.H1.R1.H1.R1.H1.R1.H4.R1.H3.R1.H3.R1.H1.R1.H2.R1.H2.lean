import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913358972) (lf 57349) (lf 57349)) (lf 1925293) (lf 6107603027) (lf 3383707)) (node (lf 1207006484530044932) (lf 1482931) (lf 12839492372788973043788) (lf 3359055)) (node (lf 5838659603) (lf 4362592303) (lf 1612345298024710182) (lf 3506559)) (node (lf 12953329809) (lf 4765294601) (lf 679987) (lf 15771959336))) (node (node (lf 4630814725) (lf 12684992677) (lf 1531270608053633044) (lf 3178789)) (node (lf 97317584773257) (lf 103915996881045) (lf 6376087639) (lf 3440987)) (node (lf 1261025489527668744) (lf 141300197744817) (lf 136355080077480) (lf 10200834072)) (node (lf 55528894341157) (lf 1925327) (lf 1024123) (lf 116561118134336))) (node (node (lf 4764917767) (lf 11879702671) (lf 999917878962176198) (lf 3309867)) (node (lf 1220629) (lf 16845873339) (lf 17248755921) (lf 3408231)) (node (lf 12684894357) (lf 1859779) (lf 7315497005) (lf 11275624488)) (node (lf 25841275035655) (lf 15906480325) (lf 1711436585126035516) (lf 1925187))) (node (node (lf 22541666164741) (lf 3288670225) (lf 6376104027) (lf 3178821)) (node (lf 12147957909) (lf 139100906021045) (lf 1603340847750594596) (lf 3252619)) (node (lf 10551960982613844508694) (lf 1026932878448541828) (lf 7449927727) (lf 1925155)) (node (lf 1333091880732508168) (lf 16040730831) (lf 17249050817) (lf 14362173526)))) (node (node (node (lf 1335429) (lf 1532067) (lf 14430150867) (lf 3457297)) (node (lf 112711552868493) (lf 1466515) (lf 139103053766869) (lf 3424597)) (node (lf 10268893319) (lf 12953575611) (lf 1071984270166999238) (lf 10939924496)) (node (lf 417827) (lf 180324605132808) (lf 2056371) (lf 12080144436))) (node (node (lf 13221568645) (lf 15906218125) (lf 972894631594852500) (lf 3227943)) (node (lf 7674638256168252850316) (lf 846776247694688404) (lf 778327) (lf 3318163)) (node (lf 7969714099905612644488) (lf 1153027620231151776) (lf 876643) (lf 105563317338136)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 1007675) (lf 12885778496))) (node (node (lf 11208302727) (lf 12819226767) (lf 999917328870719638) (lf 3391797)) (node (lf 29138736029701) (lf 1548349) (lf 1153043565163249824) (lf 3539303)) (node (lf 846764701211852940) (lf 5167947781) (lf 139104127590605) (lf 12886237248)) (node (lf 10847144907794593103878) (lf 1695823) (lf 1153060609606910140) (lf 2031811))) (node (node (lf 1677860873) (lf 97318524493969) (lf 104576584825608357357961242) (lf 3342663)) (node (lf 117110136316053) (lf 139101174472885) (lf 130307766132901) (lf 3375485)) (node (lf 2214797329) (lf 5302181895) (lf 7449976881) (lf 2031779)) (node (lf 128104984289447) (lf 13893165199) (lf 3187075) (lf 126459138850916)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 14430134419) (lf 3408153)) (node (lf 5301739535) (lf 33538661834773) (lf 1810645) (lf 3359063)) (node (lf 14429642887) (lf 35738356260913) (lf 1071983720075411622) (lf 13087408144)) (node (lf 1466531) (lf 745551) (lf 137454121795762) (lf 125356405981236))) (node (node (lf 11074183301) (lf 4228259887) (lf 1540282755446358086) (lf 3424553)) (node (lf 1543675923) (lf 12752142486) (lf 122610177982670) (lf 3342691)) (node (lf 972865490711117960) (lf 1597507) (lf 1925347) (lf 117657945423896)) (node (lf 125906229469349) (lf 6241755205) (lf 2072701) (lf 14227767363))) (node (node (lf 13355835527) (lf 3288719401) (lf 16711885015) (lf 3522869)) (node (lf 10182981044251920580612) (lf 35738221977645) (lf 1859683) (lf 3408241)) (node (lf 990895282450497676) (lf 55531042086981) (lf 1135037413930401964) (lf 14227767331)) (node (lf 15503581351) (lf 6375989319) (lf 7449862207) (lf 125358553464916))) (node (node (lf 92918464454791) (lf 106114751766673) (lf 16846119067) (lf 3457353)) (node (lf 117110136283269) (lf 12685058221) (lf 1062977070778040484) (lf 3473789)) (node (lf 12953329817) (lf 56630687948871) (lf 1657385143260282928) (lf 105564391079976)) (node (lf 1044931881915957412) (lf 663631) (lf 3293443) (lf 138553766936676)))) (node (node (node (lf 1089541) (lf 7315365933) (lf 51132995624981) (lf 3522841)) (node (lf 26939175854089) (lf 1387141674136125460) (lf 14832804045) (lf 3490135)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 136904835899561) (lf 126453501706256)) (node (lf 55528357437477) (lf 1794253) (lf 17181909208) (lf 16644472884))) (node (node (lf 2617319431) (lf 7449468967) (lf 12617996332616565440534) (lf 3162411)) (node (lf 12013723795) (lf 1531963) (lf 17248788697) (lf 3457381)) (node (lf 14698111123) (lf 811075) (lf 7315693645) (lf 15771828248)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 1711436586065690716) (lf 15301640259))) (node (node (lf 1122313) (lf 3288703017) (lf 14564368537) (lf 3473729)) (node (lf 12147925139) (lf 106115557187765) (lf 8634112179769926238370) (lf 3506545)) (node (lf 6375612439) (lf 117111747289221) (lf 7449927727) (lf 15301640227)) (node (lf 26940786663461) (lf 7449731087) (lf 210014103650366) (lf 16644735060))) (node (node (lf 92919001325701) (lf 864788446912544912) (lf 68725718556749) (lf 3244363)) (node (lf 47830433718291) (lf 1564735) (lf 1892455) (lf 3383707)) (node (lf 1581217) (lf 127008023044231) (lf 1007699) (lf 117659019165736)) (node (lf 385069) (lf 14027432081) (lf 3449251) (lf 138553901154406))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913465468) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 5704933395) (lf 3244301)) (node (lf 9731940485) (lf 12550840499) (lf 14832853205) (lf 3457359)) (node (lf 5838659591) (lf 532543) (lf 1612349146650951718) (lf 3539327)) (node (lf 1335331) (lf 5436399625) (lf 1666398938913718322) (lf 16644374568))) (node (node (lf 9463472261) (lf 11611185293) (lf 1531274456545656852) (lf 3227941)) (node (lf 6493974569610265067656) (lf 103366241173668) (lf 6376087639) (lf 3178845)) (node (lf 119307817394327) (lf 141300197744801) (lf 1925227) (lf 10939990040)) (node (lf 55528894275589) (lf 1794243) (lf 8389615707) (lf 117660629778496))) (node (node (lf 4765048839) (lf 16040468655) (lf 999917878962176150) (lf 3326251)) (node (lf 29138736029715) (lf 16845889723) (lf 17248755873) (lf 3424615)) (node (lf 14832378005) (lf 1613893) (lf 68726792429645) (lf 12080021539)) (node (lf 56628003282983) (lf 13758931085) (lf 139105067180253) (lf 1597547))) (node (node (lf 1677795333) (lf 4362477585) (lf 6241869907) (lf 3293509)) (node (lf 14295441557) (lf 16980091067) (lf 1603336999258325028) (lf 3449251)) (node (lf 10551960982613844508686) (lf 1630279) (lf 131407143362735) (lf 1335403)) (node (lf 1333091880732491784) (lf 14027448463) (lf 17249018049) (lf 15772336214)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 14698586323) (lf 3490065)) (node (lf 13758472325) (lf 12550824083) (lf 14832853205) (lf 3473749)) (node (lf 118207768879239) (lf 12953575599) (lf 1071984270166999206) (lf 92368640737296)) (node (lf 811043) (lf 180325276237832) (lf 1859795) (lf 13087703092))) (node (node (lf 10000375941) (lf 8707709976289488437388) (lf 990909030104334484) (lf 3309863)) (node (lf 7674638256168252850312) (lf 103366241058964) (lf 778319) (lf 3514795)) (node (lf 972865490711134356) (lf 9445602264933595480224) (lf 1007723) (lf 10201096216)) (node (lf 99517413531813) (lf 5436448837) (lf 16980599003) (lf 15772155968))) (node (node (lf 13355786375) (lf 16040583343) (lf 14564384981) (lf 3424565)) (node (lf 46730922074117) (lf 35738222026805) (lf 1153043565163184288) (lf 3309933)) (node (lf 990879889287708812) (lf 6778691653) (lf 139104127590573) (lf 1597475)) (node (lf 11745435815) (lf 5436465223) (lf 1153060609606779068) (lf 16912449603))) (node (node (lf 2751602697) (lf 106114751783057) (lf 16846135515) (lf 3375433)) (node (lf 12147925125) (lf 12953559213) (lf 128108474179749) (lf 3391869)) (node (lf 4362346521) (lf 6912925767) (lf 7315529777) (lf 16912449571)) (node (lf 128104447402121) (lf 16040845519) (lf 3195139) (lf 15301697636)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 14698569875) (lf 3424537)) (node (lf 9961593105863934074886) (lf 29140480991253) (lf 16980353229) (lf 3408215)) (node (lf 963853893275631750) (lf 11806208975238779502624) (lf 136904835916005) (lf 116557896908816)) (node (lf 1859747) (lf 12175328519692063703106) (lf 141303956185305) (lf 126455917625396))) (node (node (lf 13221666949) (lf 3288719375) (lf 1540282755446358038) (lf 3457321)) (node (lf 10134659219) (lf 11946737814) (lf 17248805085) (lf 3375461)) (node (lf 1269787) (lf 565315) (lf 2056427) (lf 125354526933016)) (node (lf 125905424130181) (lf 7315497029) (lf 68727732019293) (lf 14228676692))) (node (node (lf 11208417415) (lf 4362477615) (lf 14564384921) (lf 3375425)) (node (lf 10268876947) (lf 68723839311925) (lf 6913040483) (lf 3441009)) (node (lf 990895282853150860) (lf 55531042021381) (lf 1957999) (lf 14228414548)) (node (lf 15503515783) (lf 7449731143) (lf 210014909087838) (lf 126458065109076))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 9224371956933029675162) (lf 3490121)) (node (lf 7822230218758660702340) (lf 139100905971885) (lf 1044961022799544484) (lf 3506557)) (node (lf 1319065) (lf 98531217821735768159698950) (lf 202317522141232) (lf 11274838056)) (node (lf 8560081976655523119240) (lf 663629) (lf 3326211) (lf 15435915366)))) (node (node (node (lf 1409392645) (lf 11879686309) (lf 51132995510293) (lf 3244315)) (node (lf 82209907429036952849072136) (lf 1387137825643986964) (lf 16980353237) (lf 3539287)) (node (lf 1261025489527685140) (lf 1441187619047604256) (lf 136355080093924) (lf 15771762704)) (node (lf 29139809902597) (lf 1925325) (lf 16712007896) (lf 138550545711156))) (node (node (lf 4764803079) (lf 7449600047) (lf 119311441649815) (lf 3195179)) (node (lf 14161207443) (lf 4228358203) (lf 14832836769) (lf 3506533)) (node (lf 14698373275) (lf 1614019) (lf 7315693613) (lf 16644243480)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 1711436586065690684) (lf 15302418532))) (node (node (lf 22541666164743) (lf 4362477613) (lf 136903762026649) (lf 3506497)) (node (lf 14295408787) (lf 12953559227) (lf 1876069) (lf 3539313)) (node (lf 6375858209) (lf 125907840311429) (lf 909391) (lf 15302156388)) (node (lf 22542605918217) (lf 100949364644900102929432590) (lf 1720442135247568958) (lf 138552693194836))) (node (node (lf 92919001391241) (lf 1466419) (lf 12839492372788973043788) (lf 3260747)) (node (lf 1677910023) (lf 4362592315) (lf 61029808365607) (lf 3408255)) (node (lf 106113677861009) (lf 963883583311200390) (lf 1007667) (lf 125355600674856)) (node (lf 10994736881380318609442) (lf 114912791199888) (lf 3482023) (lf 2031723))))) (node (node (node (node (lf 1106053) (lf 1532079) (lf 6107619411) (lf 3293453)) (node (lf 11611021453) (lf 12148170899) (lf 16980353243) (lf 3375445)) (node (lf 10268893331) (lf 516155) (lf 13208364209366475784230) (lf 83572547584016)) (node (lf 303139) (lf 5436383241) (lf 2056419) (lf 138549740404776))) (node (node (lf 10000343173) (lf 15906218149) (lf 990910679573217476) (lf 3309861)) (node (lf 7674566190327676371080) (lf 103366241173652) (lf 778331) (lf 3277149)) (node (lf 119307280507017) (lf 869299194305052832) (lf 893035) (lf 92369177608216)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 8389615675) (lf 125357211287616))) (node (node (lf 9597689991) (lf 12819226791) (lf 972895731106496662) (lf 3178801)) (node (lf 46730922074131) (lf 12550824091) (lf 1153043565163249872) (lf 3457383)) (node (lf 12684796045) (lf 5704884293) (lf 68726792429613) (lf 12080930868)) (node (lf 56627600613383) (lf 15906611405) (lf 139105067180221) (lf 1925315))) (node (node (lf 2751537157) (lf 91880723694654925561987088) (lf 8255152219) (lf 3211591)) (node (lf 99516071190661) (lf 106115557138605) (lf 1603340847750348836) (lf 3187075)) (node (lf 10551960982613844475918) (lf 5839118407) (lf 131407344681134) (lf 1925283)) (node (lf 97318121824421) (lf 14966972615) (lf 141304157634752) (lf 16644751446)))) (node (node (node (lf 1204359) (lf 1417261) (lf 14295916691) (lf 3178773)) (node (lf 918828891648401540) (lf 1482805) (lf 14832804045) (lf 3490133)) (node (lf 14429659287) (lf 105565935583406) (lf 1044962122311188646) (lf 98965710602256)) (node (lf 1351843) (lf 180325276221448) (lf 1859763) (lf 116560312827956))) (node (node (lf 11074117765) (lf 1433647) (lf 990910679573102740) (lf 3375401)) (node (lf 7674638256168252833928) (lf 12819161239) (lf 14967070935) (lf 3228003)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 1941739) (lf 13087473688)) (node (lf 125905692598437) (lf 6241787981) (lf 16980598971) (lf 16644571200))) (node (node (lf 10134610055) (lf 1450033) (lf 136903762043093) (lf 3473717)) (node (lf 46732801155093) (lf 68723839311931) (lf 1153043564894748832) (lf 3285391)) (node (lf 990895282853200020) (lf 5704818693) (lf 130307497500845) (lf 1335363)) (node (lf 11342766215) (lf 6376005711) (lf 1139548160517701820) (lf 16913031292))) (node (node (lf 2751668233) (lf 106114751766697) (lf 14967070931) (lf 3408201)) (node (lf 14295408773) (lf 139101174472877) (lf 130307497435301) (lf 3416479)) (node (lf 4362346513) (lf 5839052807) (lf 202317522370640) (lf 16912769148)) (node (lf 128104984289445) (lf 16040714383) (lf 3227907) (lf 15772450916)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 8043744303020015894674) (lf 3473689)) (node (lf 113809185431687) (lf 33538661720085) (lf 1810637) (lf 3424599)) (node (lf 1253401) (lf 1441187619047702576) (lf 128108608659625) (lf 117657408552976)) (node (lf 1351717) (lf 1695949) (lf 140754200363224) (lf 12080472116))) (node (node (lf 13221798021) (lf 7449485359) (lf 1540278906820018198) (lf 3506473)) (node (lf 14161191059) (lf 12752044182) (lf 17248805081) (lf 3391845)) (node (lf 1270064576834265106) (lf 581699) (lf 1941613) (lf 126454038577176)) (node (lf 125906229502117) (lf 7315628109) (lf 68727731888189) (lf 14362001475))) (node (node (lf 13355901063) (lf 3288719377) (lf 136903762043033) (lf 3408193)) (node (lf 99516071190675) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 2214813719) (lf 97926681115943859833552900) (lf 909415) (lf 14362001443)) (node (lf 8486285992611741450374) (lf 5302181903) (lf 210014909087806) (lf 14227955796))) (node (node (lf 84122371432581) (lf 864788446912544936) (lf 1810525) (lf 3539273)) (node (lf 1237015) (lf 16980091061) (lf 1062975421309026468) (lf 3539325)) (node (lf 12953329809) (lf 127008023109831) (lf 202317387923504) (lf 13087604776)) (node (lf 1044928033423917192) (lf 663569) (lf 3350935) (lf 15772467302)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 1531274456545771588) (lf 3359007)) (node (lf 82209907429036952849055752) (lf 11363464594523139899412) (lf 16980353229) (lf 3359067)) (node (lf 1261021641035644936) (lf 1441187618913386528) (lf 128108541542568) (lf 16644177936)) (node (lf 55528894308389) (lf 1695939) (lf 140754200363224) (lf 12885450816))) (node (node (lf 1543626759) (lf 11879702695) (lf 118211661586583) (lf 3244331)) (node (lf 14161240211) (lf 12819341499) (lf 17248788689) (lf 3539301)) (node (lf 119859250946194) (lf 1630403) (lf 8389501005) (lf 138548666662936)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 1711436586065559612) (lf 15435874371))) (node (node (lf 1677795335) (lf 35737416572945) (lf 16711884953) (lf 3522881)) (node (lf 117110136283283) (lf 139101174472891) (lf 59930162274341) (lf 3359091)) (node (lf 4228079639) (lf 125908377182341) (lf 909359) (lf 15435874339)) (node (lf 1333091880732508196) (lf 14027448519) (lf 17249050873) (lf 125358687682646))) (node (node (lf 684626317392527492) (lf 3959857203) (lf 1567303803656110156) (lf 3293515)) (node (lf 5838675991) (lf 4362592315) (lf 1612349146651181126) (lf 3441023)) (node (lf 10805780625) (lf 1035941177349128326) (lf 811091) (lf 126455112319016)) (node (lf 1433773) (lf 1728595) (lf 3514795) (lf 2031851))))) (node (node (node (node (lf 1204357) (lf 1925295) (lf 5839151123) (lf 3293455)) (node (lf 13758505101) (lf 1532083) (lf 1810651) (lf 3391829)) (node (lf 118207768879251) (lf 516143) (lf 128108608413863) (lf 9663963152)) (node (lf 319523) (lf 180325276237892) (lf 2056403) (lf 105565196386356))) (node (node (lf 11074084997) (lf 15906349229) (lf 990910679573217428) (lf 3211559)) (node (lf 7674638247921714299016) (lf 99517749035156) (lf 6376054863) (lf 3293533)) (node (lf 720660063086346376) (lf 1153027620231151792) (lf 909419) (lf 98966247473176)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 1007707) (lf 126456722931776))) (node (node (lf 10134560903) (lf 16040452263) (lf 999917878962077846) (lf 3375413)) (node (lf 46732801122323) (lf 16845856923) (lf 999920078052524192) (lf 3506535)) (node (lf 14832607373) (lf 6778626117) (lf 110016824868412175078228012) (lf 12885426211)) (node (lf 10846892702916925472774) (lf 15906480269) (lf 1153060609606910172) (lf 2031683))) (node (node (lf 22541666230281) (lf 106114751783081) (lf 6241869851) (lf 3227975)) (node (lf 117108257235077) (lf 12953559221) (lf 130307766132933) (lf 3219847)) (node (lf 1318945) (lf 6912860231) (lf 7449976913) (lf 2031651)) (node (lf 128104447402149) (lf 16040714439) (lf 3162371) (lf 138552827412566)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 14698602707) (lf 3375385)) (node (lf 1140973575) (lf 33538661834789) (lf 16980353237) (lf 3539285)) (node (lf 14429642899) (lf 1581121) (lf 1071984270166769830) (lf 105562780467216)) (node (lf 1368227) (lf 647245) (lf 1728691) (lf 117659824472116))) (node (node (lf 13221601413) (lf 3288719399) (lf 1761367) (lf 3408169)) (node (lf 1204243) (lf 12752142502) (lf 14967038159) (lf 3309923)) (node (lf 972865490711134344) (lf 1153027620096835744) (lf 1958123) (lf 116558433779736)) (node (lf 99517145063557) (lf 7315529805) (lf 1135045110511911098) (lf 138551351017536))) (node (node (lf 11208351879) (lf 35737416622121) (lf 119311441764505) (lf 3506485)) (node (lf 46732801122309) (lf 68723570860085) (lf 1153042465383121056) (lf 3375473)) (node (lf 990895282853200012) (lf 6778560517) (lf 1067481769849749676) (lf 1597603)) (node (lf 15503532199) (lf 7449747535) (lf 1153060608667254972) (lf 117661971955796))) (node (node (lf 84122371432583) (lf 97318390276241) (lf 14698569883) (lf 3424585)) (node (lf 14295670933) (lf 16980123837) (lf 1062977070778040516) (lf 3441021)) (node (lf 35736342700049) (lf 6912794631) (lf 202317522370608) (lf 98967321215016)) (node (lf 792726454291169416) (lf 1712209) (lf 3252619) (lf 16644866148)))) (node (node (node (lf 873787397950718084) (lf 7315234853) (lf 1744981) (lf 3490073)) (node (lf 113261375774854) (lf 1387141674136125476) (lf 2072797) (lf 3473751)) (node (lf 10330320810210796666888) (lf 1441187619047702560) (lf 136904835915945) (lf 125353990062096)) (node (lf 29140078370853) (lf 1679555) (lf 17181909224) (lf 15772057652))) (node (node (lf 1105927) (lf 4228243495) (lf 1540282755446259734) (lf 3522857)) (node (lf 10403111059) (lf 104465551376534) (lf 17248805025) (lf 3424613)) (node (lf 12550627475) (lf 680003) (lf 8389501029) (lf 10201423896)) (node (lf 125906229436549) (lf 7315496973) (lf 68726792364093) (lf 14362894422))) (node (node (lf 13356032135) (lf 35737416605737) (lf 16711885013) (lf 3440961)) (node (lf 117108257235091) (lf 68723570810925) (lf 15504023779) (lf 3482023)) (node (lf 4228128791) (lf 125908377247941) (lf 7449927759) (lf 14362632278)) (node (lf 1384489) (lf 7449862223) (lf 210014908956734) (lf 15772319828))) (node (node (lf 92918464454789) (lf 797232803100295312) (lf 68725718605909) (lf 3162443)) (node (lf 1677910035) (lf 16980091053) (lf 1062977070777794724) (lf 3359103)) (node (lf 1319057) (lf 118211393151111) (lf 1007715) (lf 116559507521576)) (node (lf 1044931881915957384) (lf 14027448465) (lf 3416479) (lf 16644882534)))) (node (node (node (lf 4630683653) (lf 15906250925) (lf 1531274456545771540) (lf 3522847)) (node (lf 97316510998665) (lf 1387141674136010772) (lf 1826911) (lf 3391835)) (node (lf 1261025489527685128) (lf 106115691421873) (lf 136355080093864) (lf 138548129792016)) (node (lf 55528088969221) (lf 1794255) (lf 2056315) (lf 13087801408))) (node (node (lf 2617434119) (lf 12819243183) (lf 122609976533143) (lf 3260715)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 17248788641) (lf 3359079)) (node (lf 10805747853) (lf 1728707) (lf 8389500973) (lf 11274616867)) (node (lf 1368103) (lf 14832738501) (lf 14020088513050138345532) (lf 15436636262))) (node (node (lf 2751537159) (lf 4362477609) (lf 1794139) (lf 3547567)) (node (lf 10268876933) (lf 12685107381) (lf 1603340847750594628) (lf 3391859)) (node (lf 6375858199) (lf 954875284410613892) (lf 7449927759) (lf 15436374118)) (node (lf 1333088032240467976) (lf 14966989007) (lf 141304224751809) (lf 126458199326806))) (node (node (lf 756683911430455428) (lf 3557187603) (lf 1567320846287716428) (lf 3342667)) (node (lf 47830433718279) (lf 4362592303) (lf 1612349146651181094) (lf 3473791)) (node (lf 12953329817) (lf 5436399685) (lf 811059) (lf 11275165736)) (node (lf 1532077) (lf 5839167571) (lf 3547567) (lf 16912449643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1732402c36b0861 0xa0415848078936 0x202e2d085d69013 0x1072406c3ff0865) (w 0x1a2c407c5b90af2 0x1ae42fc85fb0dde 0x14dc1a584e50d6e 0x20462bc85d68bf7)) (q (w 0x1b44409c6ed0d69 0x18043488436902b 0x23240bc11f0c1e 0xb9c152408d8786) (w 0x206e37c86909033 0x1bb4375481d8cd6 0x20862c6850a903f 0x4f2411c5550ba9))) (q (q (w 0x52e0a58153057e 0x10cc15fc81b0c1d 0x209e2c08432904b 0x20a62e38587084d) (w 0x1bda415c3ff083d 0x20be374882d8df2 0x168425485bd0bae 0x20ce40f86d09063)) (q (w 0x176a41ac56d0b72 0x1bdc2ec45db8aee 0x178c3d748378c02 0x134c27e48398bba) (w 0xc4c41b86529077 0x1a4437c86848627 0x176e2ed84fc906f 0x1dda41ec6ed0ca9)))) (q (q (q (w 0x20dc210483f88b2 0x180436e85829083 0x180437b85d68dbb 0x1b8c32548438ca6) (w 0x1b1436b8696908b 0x21262be84e2908f 0x1e92425c6ed0d0d 0x21363b887ad0a32)) (q (w 0x1922427c6010c8d 0x192414d4851907a 0x16842e948538bee 0x215e371868890ab) (w 0x1a342fe864f0535 0x216e2bc85d290b3 0x16842ea485d8862 0x218637c865290bf))) (q (q (w 0x1bdc30086530635 0x1ba2432c5d510c7 0x9b410548678df2 0x21ae17c831a90d3) (w 0x1afc436c6f90d9d 0x21c637686d090df 0xe4c32086a90cf9 0x734159487383f6)) (q (w 0x21de14282a490eb 0xf6442e487981ba 0xba42e543d587aa 0x7ec2fa864290bb) (w 0x21ee20484268c87 0x138a43ec2890561 0xbd42e5487f8afe 0x220e1b184309103))))) (q (q (q (q (w 0x1e32442c5ad0415 0x1762443c0e101c6 0x126c21348898aaa 0x223614082a49117) (w 0x1922447c21b0415 0x1f2400b48918dda 0x216421047c98ed2 0x1ae436b868a90b3)) (q (w 0x225627184211127 0xa9244bc1cf0a1d 0x3bc44cc28105ea 0x227643086f69137) (w 0x155444fc8630bb1 0x228e428831c9143 0x7d2452c6ab0d19 0x173a453c18d031e))) (q (q (w 0x1be435f48a98a6a 0xaca456c6b31157 0x15ec2eb48af8b1e 0x22ce2c084209163) (w 0x1bda320c64103f5 0x22d62b9886d90da 0x21b42ea48b78bb2 0x22ee24b88809173)) (q (w 0x4e6209813908e5 0x19242eb857b0535 0x104e30085f70dee 0xaca239c8631045) (w 0x1bba300c18f0322 0x1b8c3774845908a 0xa7c42285bc917b 0x97c451829e917f)))) (q (q (q (w 0x16842de48a3833a 0x230e36885749183 0x18ba41ec83d0dd5 0x4c2462c6490dda) (w 0x1b8c32b48c781be 0x160414c48c98c62 0x1a5637186949197 0x233e21888cd8dfa)) (q (w 0x19ba468c3030635 0x1ac38248d38dc6 0x235e37085ec91ab 0x154246cc0030c7a) (w 0x236e27784f3044a 0x18c246ec2f30415 0x237e36986318dc6 0x19e246ec2e111b9))) (q (q (w 0x235e1c9800311ae 0xa9a470c57709c1 0x1bb433648e38502 0x152427848e58d0e) (w 0xb8c17b820a91cf 0xbde2fa85f285c7 0x137a2f9c285017d 0x1ad420e85f58afa)) (q (w 0x5a35ac5f70d0e 0xa0415280eb01b2 0x23a616482d30e4e 0x1a62475c2870b21) (w 0x36443b46998d56 0x23b606c889890ef 0x82a477c19d03b9 0x3ac44c48f1850e)))))) (q (q (q (q (q (w 0x23d62d085b891e7 0x139247bc57d0841 0xd2c3d248f9833a 0xa64428831691f7) (w 0x23f641e85ba90a3 0x16ea47fc2d3063a 0x1aac33949018a7e 0x18662ff86188ce7)) (q (w 0x23fe12f853711fd 0x47a481c06d0715 0x1b40ef490581ea 0x24261a5841c920f) (w 0x107a485c8570ddd 0x1a34486c5bd0af2 0x193c2fc85fd0dde 0x17b400145fd8c96))) (q (q (w 0x1a2420f45ed8bde 0xa6437785810bf2 0xc9a2f7c5fd0b7a 0xe22325c245047a) (w 0xd2c3c8468980da 0x33416985ee8d1b 0x24461d985b8921f 0x63c0e888f10561)) (q (w 0x245614082a29227 0x1e5a48bc2c30b21 0x17fc31b49198502 0x246e17c85d48c6f) (w 0x7ea2ffc5ff0ca1 0x6d448a48d991b2 0x15ec2fe8298923b 0x243c16980cd0bfb)))) (q (q (q (w 0x247e3b8876f121f 0x107a31ec63d03f5 0x137a490c5b91216 0x19e41c949238aee) (w 0x249616c820a8cf3 0x238a493c2e71119 0xb7c1054929832a 0x1b5c36a492b85e2)) (q (w 0x24b61a583868dab 0x24be44085890551 0x23ba498c8130cd9 0x22cc14d48ef84be) (w 0x24ce2fb86490d0e 0xa9249ac8130c5d 0x88415249378062 0x24ee066829a9273))) (q (q (w 0x1854338c6d70ce1 0x24fe496811b127b 0x1c2a4a0c8e50841 0x10824a1c06d00d2) (w 0x18424a2c4f30686 0x179c00149479096 0x1b5c31945e78bd2 0x46a319c6150bd3)) (q (w 0x17fc49d494981fa 0x6140c4893a9297 0x253637186129277 0x254608d894f8cae) (w 0x195c46849538636 0x17e609086130bf2 0x173a1bdc33d06f5 0x218434846138936))))) (q (q (q (q (w 0x23461ae84f290c3 0x47a4aac5810869 0x6740ef4957929e 0x256e04280a892b3) (w 0x1bac14c857b0b79 0x10b22fbc5f70c92 0x11342cd464986ba 0x257e036812092bb)) (q (w 0x16424acc06d12b1 0x16fa4b0c40d0512 0x116c2cd45bf8b42 0x259603a80a492c7) (w 0x16e24b3c6f90c59 0x102422149698a6e 0xb1c162859092d7 0x14fc16b85ba858b))) (q (q (w 0x25b634a8430858f 0x24924b7c6f312d1 0x2ec20a492585ca 0xb6c175820a92e3) (w 0x174c436856e85b7 0x25d62ae825112e7 0x25de27983c109e1 0x10b24bcc45d0b35)) (q (w 0x254418e497b8686 0x25f6204842892a3 0xc5a4bfc6f90d65 0xc0c2eb498182ce) (w 0x15fc27049838952 0x1adc4c3c29b130b 0x1bbc32f86e30ca2 0x18cc09046518dea)))) (q (q (q (w 0x7824c4c06d03c2 0x86c0dd498b80da 0xa94151832f01d6 0x15ba4c6c17905ce) (w 0x25c42c848b99172 0x14cc1d285310f8a 0x4c007811292e3 0xdac2548436931f)) (q (w 0x264e2be84fc9323 0x11442cc4995886a 0x162410d82a2932f 0xe2a4ccc21f0b92) (w 0x15542e9499b87ea 0x267e4bf86f6933b 0x1bf245ac8b50ba5 0x115c2cc49a18dc6))) (q (q (w 0xc324d2c5e31347 0x14324d3c1fd03fe 0x26ae28989a989ae 0x26b600380050225) (w 0x265a4d7c8e50719 0x22f435b49b18bc6 0x26ce27285bb117b 0xcb24dac4af0881)) (q (w 0x24dc48a49b782f2 0x11024dcc281126f 0x11124ddc40f095a 0x10824dec10f0822) (w 0x1f22424c34b1092 0x15dc2dc49bf821e 0x270e4b386909383 0x27164068837083d))))))) (q (q (q (q (q (q (w 0x1afa4e3c8fb0841 0x14dc27f85bb10ce 0x211c21a486789a6 0x6ec15149c98a06) (w 0x1b024e5c1ff0506 0x15c15949cd8dda 0xf9c2b249cf80aa 0x24c6498838893a3)) (q (w 0x21ca4e9c22302a5 0xe222afc55f0ac2 0x135c2854561903a 0x275637186d2903b) (w 0x7524ebc6c30ade 0x163c45782b1048a 0x276e367857293b3 0x275e29b89d709fd))) (q (q (w 0x219a4eec049025d 0x275a433c5a10aaa 0xa9a4ebc4d30aaa 0x277e0728131004e) (w 0x13f24f0c8150add 0xc2c16d49e38aaa 0x15ba4f2c32d065e 0x15dc27e49e78aaa)) (q (w 0x1ade37186b693d3 0x1bda4f5c89309bd 0x268436146f7909e 0x22d62d088b4909f) (w 0x1a1a362c6d70d89 0x1a342104687939a 0x43430049a187fe 0x12b424384c8939b)))) (q (q (q (w 0x1afe4b386be93db 0x14424b3c5370b75 0x14dc4d949ef86c6 0x12a43f349b38696) (w 0x27ce436857493e3 0x4aa35cc6d70d71 0x166a4fac12f004a 0x275433749f78a26)) (q (w 0xfd41c685750cdf 0x8f419649d580d6 0x27ee2c482a493f3 0x108423a80c10b96) (w 0x74415749fd883a 0x280624b85ca93ff 0x2032501c3090415 0x112c4b54a05919a))) (q (q (w 0x281e35f850292d7 0x1f7a504c5550fa5 0x13fa505c7d307fe 0x25fc3484a0d8aaa) (w 0xdac1a5843509c6 0x8fc447469189a6 0x25fe025850c911f 0xa941558283111d)) (q (w 0x3a42144a0f865e 0x16e441985749423 0x285601484f29427 0x133a50bc3f50719) (w 0xbdc0014a19877a 0x284e2d08a1285ef 0x87c27a4a1b87ea 0x287e035838c943b))))) (q (q (q (q (w 0x288616482f90651 0x27e618589f9055d 0xc32511c1d30565 0x23c04d4a25857a) (w 0x20c61818830944f 0xaba514c1b7054d 0x9141594a2b848e 0xc4a516c2811012)) (q (w 0x28b410543138aaa 0x15cc337838a945f 0x13fa518c3f50aaa 0x28b45124a3389a6) (w 0x24e41534a259012 0x12a418183129273 0x6fc17c82b48627 0x28de130870e946b))) (q (q (w 0x1bae37588710add 0x4c2438c53711f9 0x197c32e4a39897e 0x28ee38183190cbb) (w 0x15d251ec23d0569 0x134c2804a3f87ea 0x23342194a4186d6 0x1684466c4a91306)) (q (w 0x291610d82749487 0xa92523c0f51485 0x1c12524c281144a 0x178c2cc4a4b84c2) (w 0x293e1308712949b 0x1c5a528c0b50b21 0x14c1574a5384c2 0x295e42785d894ab)))) (q (q (q (w 0x1c12361c6e30d85 0xb7410546e387ea 0x28f419642ed85da 0xffc4e24a3d8616) (w 0x29662a98510938b 0x25b252dc0290851 0x26ca4b6c6fd0952 0x197c30f49b38b42)) (q (w 0x197e27385c68c3f 0x218a52ec5a11305 0x13d2431ca5d0606 0x172252fc5c70b0a) (w 0xa9450785890a5a 0x1fc2507c2e90652 0x12a44054a618696 0xb411181ba94c7))) (q (q (w 0x236017808c94cb 0x16ba532c18d14c9 0xcf41be45af8a66 0x13661a084d886fb) (w 0xd7a20ac33f0829 0xcec1b0435f8676 0x7560c781d486c3 0x153a2b2c52f0ac9)) (q (w 0x14b42a8454f8a5a 0x6ee0c681ba8aa3 0x6f20dcc18d0371 0x63444741bd831a) (w 0x274629789d0911f 0x151a40cc0e11031 0x61c0e345478a4a 0x7260c381c8838f)))))) (q (q (q (q (q (w 0xdca1aac33306a9 0x6140d24373866a 0x135629484d4834b 0x6a20d3c185034d) (w 0x3f44c841a9830a 0x266617989989323 0xf524e5c2091395 0x9844ea43d5894e)) (q (w 0x157e293855e93ab 0xa474c72d11d1 0x17ac00145f18be2 0x17ae31c81fa8007) (w 0x7ea31cc63b03f5 0x19dc1c941fb8c7e 0x18fe33d83928c77 0xe4a33bc67d0725))) (q (q (w 0x1a041ed43938cfe 0xf6e34183da8cf7 0x11a233ec69d08d1 0x1a84234467f8d3e) (w 0x1a0635684d488d3 0x1352341c6b109a9 0x1b7c2c144d58d5e 0x187637c861c8b07)) (q (w 0x19f233dc6f90cf5 0x1bb433f467d8df2 0x160e37685828cff 0xf6a304c6d70c11) (w 0x1aac30543db8dae 0x185e35586168c17 0x18ea2f5c6e50bd5 0x1b9c001463b8dca)))) (q (q (q (w 0x18e637386388007 0x18a2311c6e10c45 0x1b8433346298dc2 0x1a0637086808ccf) (w 0x18fa0fdc6cd03f5 0x1aa4302463f8d9a 0x181e35486068c0b 0x1a9a331c6a90cc5)) (q (w 0x1aa42f8469d8d52 0x19de35486768be3 0x5a34fc7c5002d 0xcfc00b439d873a) (w 0xcee19d8016867f 0x5a350c74b002d 0xcc400b46a78f86 0xcf619e80168663))) (q (q (w 0x5a1a0c341002d 0xe8c00b4397872e 0x1aa63ba80168747 0x5a355c7bb002d) (w 0x1e7c00b46ad8f66 0x1ac63e680168d5f 0x5a366c7b7002d 0x1cb400b46d78f7e)) (q (w 0x1b863c580168dbf 0xe9a00bc711002d 0x1d3c1d34015802a 0x2e00583a68dcb) (w 0x1b92008c011074d 0x1d9434f43a78eca 0x13660c984d88d3f 0x1a9a350c1830d41))))) (q (q (q (q (w 0x1d3419846a78ec6 0xd060c983408663 0x1352341c18b0d05 0x62c34044d58316) (w 0x1aa63a086a88d03 0x1ab2355c75b0d55 0x1d2435746ad8ea6 0x1ac63b686b08d5f)) (q (w 0x1b5a366c7570d99 0x1c8c36f46d78ebe 0x1b863a286e08dbf 0xad200bc709002d) (w 0x1c8c47446e59226 0x1bb60ce89868dcf 0x1be608481050d5d 0xa5a384c53509e9))) (q (q (w 0x2362388c19d10fe 0x66c396c27f04fa 0x6ea3a5c29f0532 0x1d3e1538939004e) (w 0x1c4644888130e21 0x2c00880150f91 0x204c27047638ffa 0x23fc18e85770caa)) (q (w 0x1f223b2c19d0a6e 0xa5a3bac109020a 0x1bbc2ff86b7130a 0x67429b85bb0dea) (w 0x1e7e0e7850c8f17 0x1ece2a782270b95 0x109c21683c10b0e 0x9e23dbc48f1052)))) (q (q (q (w 0xa141534279847e 0x39c35447bb8362 0x14dc51f47bf81ae 0xecc43947c384c6) (w 0x138427185250426 0x1f361b587928f8b 0x10dc203836d0bd9 0x15543c9487f8866)) (q (w 0xa040d782a691d3 0x22bc0e6833e91ff 0x1ece3d985c69227 0x1aa24c3c40d0675) (w 0x1b8251fc109020a 0x142a533c109020a 0x237c2ba4a69839e 0x193435c84e091bf))) (q (q (w 0x1e2c14b857714d7 0x280a536c537033a 0xcbc194826b04e2 0x29be185832c9407) (w 0x29c650182ed04d6 0x1d9612f82d30ec9 0x1e2e3c5857b14d9 0x28a536c3ef0159)) (q (w 0xa8a124c23f0492 0x272e4e582830062 0xca44cc823f0416 0x54a4ccca0f065e) (w 0x1382507c2ab14ca 0x2706409881f1382 0x235e201840111ad 0x4844a3c9470845)))))))) (q (q (q (q (q (q (q (w 0xaac0ca84e294e7 0x108c20e80c10afa 0xa6253ac84b1026 0x29de448884b1166) (w 0x173c2e5821f1109 0x17be2fe85ee843f 0x23622fec44d0b31 0x2662442c1c3038a)) (q (w 0x8940dd48d985d2 0x162415182a50062 0x7724ccc5cf0b96 0x272c1524a79837e) (w 0x9ac1054a7b8506 0x164056427184e2 0x29fe2b2851094fb 0xc72540c5890b99))) (q (q (w 0x149c2b74a8384be 0x6140ee4a858a4a 0x186436d4a87830e 0x1ff4138871c9513) (w 0x1b2c2a34a8b8ed2 0x3dc08d45478cee 0x30421046cb818a 0x15545194a8d9096)) (q (w 0x2a4603681e2951f 0xe32549c0ef084d 0x134c4f14a958cde 0x2a665448570952f) (w 0x2c00880150d5d 0x1b41a5838c9537 0x2a7e18285d6953b 0x47a53eca7d0241)))) (q (q (q (w 0x1d62550c05b01f6 0x2a8e0c2818b09c2 0x1f2c552c53709bd 0x2a9e19983390f72) (w 0x1f44554c5a112cd 0xa041544aab8fb6 0x23d629b88f4955b 0x17524dfc111137d)) (q (w 0x1392557c231046a 0x43c358401f803e 0x6140ef4ab18222 0x1042804ab3830e) (w 0x8d41178a328083 0x1840658120846b 0x10601f8040956b 0x58a55bc4d309bd))) (q (q (w 0x67c00f4135826a 0x2ae61748914803f 0x2aee1d883b509c9 0x17b435280c50901) (w 0x172a240c6790c7e 0x15fc26f4abd8b12 0x2b061da84de957f 0xc5a561c4090855)) (q (w 0x14d42e34ac58592 0x2b2649185ba958f 0x4d2565c0350675 0x4435541358466) (w 0x78a119c00b002a 0x78a0cfc19f00c2 0x2b3609086338c66 0x46a565c18d1595))))) (q (q (q (q (w 0x1eac54d4acf82be 0x149429484de9537 0x2b4e2d485d495a3 0x2b561d583af101d) (w 0x2b5e12782570c81 0x5400580110d99 0x3bc4464ad98fc6 0x23240f04adb85ce)) (q (w 0x26fc2214add8636 0x2b8632e831695bf 0x1072571c843062d 0x253c0904ae58802) (w 0x2b9e2d685cc929f 0xe22574c303113d 0x22f426f4aeb869e 0x2bbe2f481e295db))) (q (q (w 0x16bc578c2c114f5 0x10a41df836095e7 0x1c06e8af5884e 0xbd40dd891495ef) (w 0x272c1864af991e6 0x20245168a49144a 0x24544dc81ba9397 0x2bee4a7831a944b)) (q (w 0x2a843658ab50bd9 0x2ad61a183889543 0xd8257ec9a71449 0x109c21483bf0016) (w 0x23f647e831695ff 0x2c06204844d084d 0x6fc4a689050565 0x241618d8add0cae)))) (q (q (q (w 0xa8a56ec0c11131 0xb9c581c191031a 0x2c1e06e833c960b 0x1362584c83d0639) (w 0x18044ec44d98a62 0x1684239443d887a 0x28cc0ec856e88e7 0x111a300c6d509c2)) (q (w 0x24ac1524b0b8222 0xf842b24b0d81de 0x19a63348372961f 0x2c461a3854309bd) (w 0x13f2589c3c106c1 0xaba58ac3cf0796 0x85c0d24b178396 0x2c6616985ba834b))) (q (q (w 0x120c059800b0679 0x1542128429091a 0xf9421f837a9637 0xb0c2d7443f80aa) (w 0x2c7e05d8414963b 0xa92590c4550b31 0x168441a4b2381c2 0x16844b94b258aaa)) (q (w 0x17742cc49738aaa 0x14dc2d088b8964f 0x2ca622e8b269173 0x176a595c48f0859) (w 0x139c3d945db85f2 0x2cbe3a78130965b 0x2a561fa8a950f85 0x28c2598c10d0255)))))) (q (q (q (q (q (w 0x12c1be4b3386d6 0x2cd62218445095e 0x17624bfc04912fd 0x1240964a5994b2) (w 0x15e42194b378566 0x1a5c3628a969673 0x2cf608684429677 0x28fa59fc5df0b31)) (q (w 0x22bc2224b4180ea 0xf941be4b43821a 0x2d1620884450886 0x2d1e2ab836709f9) (w 0x2d2601a84eb0375 0x2d2e09580470261 0x2d3615389390375 0x1aa25a7c81b1019))) (q (q (w 0x13ba5a8c0d301be 0x28aa5a9c51309ae 0x10242224a2b8496 0x2d5e17c8a6296ab) (w 0x20225acc1d31355 0x75252ac28114aa 0x14c3544b5b80a6 0x2d7615882af0166)) (q (w 0x165a5afc0cd083d 0x3fc17b4b618a26 0x19e41c9887f01f2 0xd941ea867a96c7) (w 0xf56416881b0ab6 0x10dc33dc84709f9 0x2a962698aa496cb 0x2674436c86d0ad9)))) (q (q (q (w 0xd2c44a4b678aaa 0x1a45994b6989a6 0x21ee225887a96d7 0x26525b6c069142d) (w 0x28ba4cac81b1156 0x172c2e785ad044a 0xc244474a2f922a 0x19ac1c54b6f922a)) (q (w 0x2dce4f5842096e3 0x2472538c18114e1 0x3ac5144b7585e2 0x2d560888b5496ef) (w 0x10825bcc1111395 0x134c2704b7b8bea 0x2dfe26b859096fb 0x13225c0c2d30f15))) (q (q (w 0xcc2134b838bc6 0x251c08d4b85884a 0x2e1e0bf8b82928f 0x2e1a463c079118d) (w 0x5dc2634b8788ba 0x22e045814a9713 0x173a5c5c5a10db9 0x13b42154b8d85de)) (q (w 0x2e3e2ee88ba89db 0x1af2266c3f70999 0xf942224b918bfe 0x5fc0954b938886) (w 0x110a5cbc45d172b 0x191c14c4b99889a 0x267c26f4b9b8dba 0x2e7622b888a933f))))) (q (q (q (q (w 0x2e7e21383bf0851 0x16725d0c25d0635 0x13f25d1c45d0bc6 0xcd42aa899d109e) (w 0x16525d2c5a10672 0x5ac18d4ba78a26 0x110402a84429753 0x2eb6204844d1757)) (q (w 0x13ca5d7ca5709f9 0x20542b64bb186be 0xcd44f14bb389be 0x139c2ca49e38672) (w 0x4c25dac8291656 0x12a45d24bb782e6 0x2ee6071888a974b 0x2eee2d684710279))) (q (q (w 0x173a5dec5871755 0x12442134a199432 0x2f060b58316977f 0x171a5e1c40d084d) (w 0xee41de84250b0e 0x240616a89008773 0x2f1613183f50ae5 0x195a5e3c2270aa1)) (q (w 0x97c2b94bc991a6 0x2f3616982969797 0x10925e7c0e31601 0xdf42204bd18936) (w 0x2f56207844297a7 0x7d25ebc2890565 0x166c3e34bd9839e 0x2cde0848b3697b7)))) (q (q (q (w 0x2e965948ba50f95 0x22825eec1730255 0xbe4191879d04be 0x15c09782b502ce) (w 0x127c1f2837d0096 0x1ef43b984450886 0x15545d743e5821a 0xac422382f9093e)) (q (w 0xf944ec858f139e 0x1ef45d287b5021a 0xcd428c89f70b32 0x1f1c5ed83390e9a) (w 0x1d3643582b687cb 0xf961f2845d0f8d 0x21ae26f8475158d 0xdf2450c2930b05))) (q (q (w 0x3845244ac780ae 0x1bc44b382d30f12 0x1e742d08aa70d72 0x1ee408685990bc6) (w 0x2ca43e5845d07ca 0x2ebe4168a5c974b 0x178c3ce8aa70d66 0x1f2c22e83e50b32)) (q (w 0x1f1c5d287b51652 0x2a9e0e782b287cb 0x2d0a5d2c0e9054d 0x260a5edc0490096) (w 0x18a40e44bdf905a 0x2f8e11181b897c3 0x1ab25f2c1b111c5 0x1f5c008800b002a))))))) (q (q (q (q (q (q (w 0x35407286ac97cf 0x34c06f86ac97d3 0x2fb6121856497d7 0xe22434c26710d1) (w 0x76e520836b03b6 0x6e25f7c4570b29 0x8e40e34bf1806a 0x1e7a5f9c4fd0a02)) (q (w 0x3bc1534bf589ae 0xb8c5734bf78502 0x33c17b4ae78416 0x5436f4bf9818e) (w 0x2fee39c800b0022 0x17ce20680dd0be5 0x2ff6018802503dd 0x111a396c72d0531))) (q (q (w 0x13d25ffc10d08a6 0x14545fa454d8a9a 0x140435f8a8697eb 0x144c3ae836b04be) (w 0x2f32600c18b030e 0x1cfa5e6c1850312 0x98c12f870700f6 0xede1db80809807)) (q (w 0x3045eec45d17b9 0x5b403a8706980b 0x4143aa86a110c6 0x1daa603c047021a) (w 0x1d1c6018c070bba 0x23245434c038bc6 0x2ebc3234c078636 0x1d542ee876b179a)))) (q (q (q (w 0x30262f18747021a 0xa0432e8ac50549 0x1d541818a5d0e06 0x1d0c2f18747021a) (w 0x59c2ee876b1812 0x2b1422e8130958b 0x2b160608c051806 0x10da348c3ff0d21)) (q (w 0x300e1b58a41108e 0x2ace30a85e91565 0x1a82602c1cf055d 0x30264dc82a50166) (w 0x1d725fecbfd11fd 0x12a43ac8c039806 0x7dc3aa85190a2e 0x3d40c380470222))) (q (q (w 0x61c28b8c029817 0x30362ee85969807 0x1d64601c4a91806 0x43c05987bb0eaa) (w 0x3d45fe8c0b0d42 0x2ff60728a288f77 0xa0408481050d42 0x1c840b58c06981f)) (q (w 0x1cfc57c825f181e 0x91411f87470f76 0xbe40fe830b145a 0xc346018a7a8f77) (w 0x1d5407a8759061e 0xa9405986a10222 0x1eec46e89b90502 0x266257cc1830ec2))))) (q (q (q (q (w 0x2dbc1978c0b0286 0xab457c87470bbe 0xa0415280b30d42 0x1d843dd88dd1372) (w 0xb0c52841438306 0x73c10586a109b2 0x1d840c181ab039a 0x125c51742ad8502)) (q (w 0x1eec46e81430bba 0x2e3a0a1c1830ec2 0xa8c0da820b0586 0x60c3b087bb11ba) (w 0x1a820a1c1430502 0x202452a80b311e6 0x290a0a1c8990286 0x4443aa84d987fe))) (q (q (w 0x3bc07587510d42 0x2cc07a81430ed6 0x14c0f68c0a8f77 0x23762fd875883db) (w 0x13fa517c18710cd 0x1cfc12f898b0d7e 0x28bc2aa875917ca 0x50c3b5818b030e)) (q (w 0x28be14082a50592 0x262c1ff85830c5d 0x114412f87510eaa 0x2f944fb873f08ae) (w 0x16840c58189030e 0x28bc3ae81430ed6 0x259c45e8aa2945f 0x168451787590a6e)))) (q (q (q (w 0xa9416481430ed6 0x1d1a3ddc7bb0502 0x14c60487bb05ce 0x178c4c64a2f8502) (w 0x249410582a3036a 0x28bc157830b0612 0xa043b0818303ae 0x7da4c6c7bb0e8e)) (q (w 0x11c02981ed16de 0xa8c05986a114aa 0xa043b089b9054a 0x24941858b1683db) (w 0x1d1c4c6873f03da 0xa043b081830f76 0x1b4559812083db 0x1d840c1892a8f77))) (q (q (w 0x1eea4c6c1ed145a 0x1eee0f3873f0182 0x2bea156c1b10559 0x29a517c06704ba) (w 0x130452280ab027e 0x3643508049009e 0x165c5178707061e 0x1cfc0b587bb0b36)) (q (w 0x26e415182b3055a 0xa044c682a50182 0x7b44048a2d05f2 0x298c4d88754809f) (w 0xbe455186b3105a 0x1d1c184820b036a 0x28b40c18809009e 0x2634151876103da)))))) (q (q (q (q (q (w 0x14dc0a1876b0502 0xc2410581b50eb2 0xa041518a2d0306 0x7b440481430ed6) (w 0x13c3a38761131a 0x61c1b58500809f 0x14dc27040a78316 0x1b1437f8a5c827f)) (q (w 0x62c0c3855509fe 0x2a1c49a8aa283db 0x1cfc3ac825f0a6e 0x2022156c5170a26) (w 0x1b1408686ff1236 0x15540f684ff0eaa 0x29343a382ad0eba 0x62c0c3845d12f2))) (q (q (w 0x1dac2d0804f0e42 0x22f42dc404f8286 0x50e3ac85371546 0x1d720f6c10d0889) (w 0x61c48342ad941a 0xd2c27144c1830a 0x1eee08888748d43 0x21d60c581850d41)) (q (w 0x98454348bd8eb2 0x60c2f08a710e0e 0x39447f47078ec2 0x246e45580a6920f) (w 0x960d7802503e9 0x1d9a49ac0fd0239 0x20b4408404f809e 0x20760e8881c931b)))) (q (q (q (w 0xc9242dc85b0865 0x19c0904a2f82ea 0x29465ed812e948b 0xa9a559c25f150d) (w 0x130439f4af98b1e 0x2e3e559873e95f7 0x2a1a52bca5709fd 0xf041af4c038c5e)) (q (w 0x61428c88dc980f 0x302624f899c91bb 0x28360c581871419 0x302e3ac85371545) (w 0x303e28583e706f5 0x30460848073024d 0xa6c0608457177d 0x160c1fe8891030a))) (q (q (w 0x6240c5804f0e86 0x305628c8c0a9827 0x2f360278bcd0e85 0x1d9a60bcc0f0f3d) (w 0x2f32609c7511826 0x16846094c199122 0x11d41fe84269827 0x38c2d081430dba)) (q (w 0x1d742898c0b0d66 0x62c0c48963014e 0x1d9c22d8c130d82 0x115c2cd41438ea2) (w 0x2bea60dc7510ece 0x306c053875d0a2e 0x1b0431781430e42 0x21d20a1c7671826))))) (q (q (q (q (w 0xa1c1574875915a 0x14644d9875895f7 0x50c3b381851746 0x2e8c3598c149827) (w 0x62c0c485b50dba 0x16d446e8ba28b6b 0x1d9c0a183ff1826 0x1acc48d875c8b6b)) (q (w 0x300a46ecc150a2e 0x27942d0824d0b06 0x60c0c481710bc6 0x50c1ff818b0ec2) (w 0x60e2da873f0ece 0x1cfa2dac45d0b39 0x16623b0c8dd1802 0x1ba44b348dd88ba))) (q (q (w 0x62c0c485a10dba 0x13c3a182d307fe 0x246e0a181830e8e 0x166a5d1c45d0ecd) (w 0x246c3ac8ba30ec2 0x60e3b381830e8e 0x13c3a186471275 0xffc0c581891716)) (q (w 0x50e0a181830e42 0x153a0c1c2c91151 0x22f21e3c3c70452 0x1acc506875d0a26) (w 0x167c2c186dd0d82 0x1c1a3b0c18b0312 0x1cfc05386c90c6e 0x1dac28985190eba)))) (q (q (q (w 0x2422383c7670286 0x1c1c3ac8aa31126 0x172423a853507fe 0x165c17787610b96) (w 0x50c3b5876707fe 0x1d6443a80a68e0f 0x165c28b85190eba 0x19342f484c090eb)) (q (w 0x246e2cb87669127 0x172429a8c011545 0x224440982970592 0x97c3b08a870c5e) (w 0x1d1c43a873f1236 0xffc0c281890e0e 0x1dac3b3804f0e86 0x2b1439047078286))) (q (q (w 0x6140c4893b0536 0x1c1a3b0c04f0e86 0x50c3b587670bba 0x21d62ee8bee8e0f) (w 0x50c3b587070ea2 0x283624d85ca9237 0x126c40385870855 0xd0c29a82c90182)) (q (w 0x25ee060897a900f 0x29c14d85ff0d91 0x6140c485170eba 0x2e2e48d804f0e86) (w 0x2a1c429c8530c5d 0x2b145c5873f04be 0x116c59f85990e8e 0x13c3a181850312))))))))) (q (q (q (q (q (q (q (q (w 0x50c3b587070ea2 0x2b16600891a950f 0x1edc47780c110a5 0x1d640c28189030e) (w 0x177422b804f0e86 0x1d440a1876b158a 0x201c27148538e0e 0x204c14d82971546)) (q (w 0x290436486c10bfe 0x146428b87590eba 0x62c0c28189030e 0x1c1c3a8804f0e86) (w 0x201e48d81430ed6 0xa5c29a82c90c25 0x1d74289875909c2 0x224440988ab014e))) (q (q (w 0x177c260862f0c5a 0x201c39f88530e8e 0x1d0c0c581850312 0x1d440a1876b009e) (w 0x2a1c390891b0e0e 0x50e1ef84ce814f 0x1d9a1efc5a70b05 0xeb42ba40a7814e)) (q (w 0x13043904707876a 0x13c49d87428983 0x214e0608bbe900f 0x29c3aa844d0812) (w 0x1d0c0c281890536 0x1d52027c893009e 0x2f420c4c0a712ba 0x3054271876b0686)))) (q (q (q (w 0x155427f86c11026 0x146428b87590eba 0x61c027873f0312 0x1134204818b030a) (w 0xab2027c0a70eaa 0x10245dc41858a26 0x1c840538755089a 0x2f343b54189809e)) (q (w 0x30545c742ad8312 0x18bc156864d0d72 0x6260c4876b1832 0x22ac35c81851815) (w 0x62c0c386470c9a 0x1d1c2f18b20830b 0x1c8405387550312 0x13c3908963009e))) (q (q (w 0x19342f48ab2809f 0x1d4428c88bc830f 0x11442cd4189809e 0x62405387550317) (w 0x193435c81870e7e 0x6242f18596830f 0x61c3a3864d0d72 0x1d5422a84c08313)) (q (w 0x1cfc32685e9014e 0x1302156c59b0312 0x17a405387551642 0x6260c4873f0c9a) (w 0x6242ef81850ed5 0x6160c38747055a 0x61402787610ea1 0x13c4038750830f))))) (q (q (q (q (w 0x2c843aa404f830a 0x13c3908187014e 0x29e18582b4809f 0x28620c2c03506bd) (w 0x112c44541878926 0x213c4ce41898812 0x13e0278766855b 0x13521f2c3e50e55)) (q (w 0xce434044c18672 0xce619c868289ab 0x2fa2323c4091731 0xeec1dc468181d2) (w 0xeee0068b448773 0x29c22a3c5250a8d 0x129c1ea46838bc2 0x1c864d88b7887ab))) (q (q (w 0x2b52395c40d15ed 0xfc41ea473f88f2 0x24bc2c384ec87ab 0xbd424d85cb0b9e) (w 0xd458944ed81de 0x24bc2e785870856 0x126c07782f51102 0x1d1e03688d48e87)) (q (w 0x54a3a8c8a10841 0xa6a1e3c5cf078e 0x1a1c52047558346 0x1d761e085ce8eb3) (w 0xdac20380f90869 0xa6c5c884e28ec3 0x1dae15f880c8ecf 0x39437c48078236)))) (q (q (q (w 0xd427583608df3 0xdac27e44eb973e 0x8ca45ec4d31127 0x3e421942338fda) (w 0x1cc0e681f491ab 0x24be1b584349237 0x15f41a3853909bd 0x258e0788b069277)) (q (w 0x1072438c8710639 0x207c42584791222 0x11640bf81309223 0x238647089669433) (w 0x440058015002d 0x50c26440178e36 0x108c1a688d68287 0x13c2db853d083e))) (q (q (w 0x2a1e24b85cc94e3 0x2a8e11782390ae5 0x1bb2559c44b17a1 0x15c2234ac59026) (w 0x14ec4394ad580a6 0x13c27184e10766 0x169c25085d295ef 0x3f4254885a960f)) (q (w 0x3f425184329643 0x128425388728947 0x197418a4b45809e 0xfdc0054b798dea) (w 0x5ac08f4b8b87f2 0x13c2af4b8f81fa 0x1d2e027874a8abf 0x1f12442c04f1109)))))) (q (q (q (q (q (w 0x13c2f347c5809e 0xe02780028bcf 0xbda46bc04f11ad 0x13c2f642f7809e) (w 0x17c602785f08bdb 0x190a320c04f0c81 0x13c31e4643809e 0x17ae02785ea8c7b)) (q (w 0x7ea31cc04f0c71 0x13c43f41fb809e 0x21ce027887290ff 0x2a8256bc04f15ad) (w 0x13c2404aa1809e 0x2d8e0278b628903 0x2fe2396c04f0e59 0xc0c5e0404f809e))) (q (q (w 0x2e6606d86a89723 0x1f925cfc5190b35 0x1cc25d1c73b089e 0x2e8e5d1844d08b6) (w 0x2ee6439834709bd 0x2f0606980df0f91 0x58a5e6c63f0d49 0x140201ec161007a)) (q (w 0x24c0b14be986de 0x58e08184328127 0xaca5fcc5170b35 0x14542854c019042) (w 0x2a3a601c4d7039e 0x2b843814a8f837e 0xb409e815095c3 0x4d2605c0070062)))) (q (q (q (w 0x17c42f686410c36 0x186e03d812e826b 0x304e31e8629038d 0x4ba60ac451164d) (w 0x231c3ba87c900e6 0x306e17b83929833 0x3076208810f0885 0xa6a3aec3bf0eb9)) (q (w 0x9c0f84c1f833a 0x89c0a94c2183ee 0x24c426f42298452 0x18ec351847c9263) (w 0x18ee07e880688fb 0x72c47846a382d6 0x306a403c2b50562 0x18c437e48f1868a))) (q (q (w 0x2d8428b8a249847 0xc7c19082010b2e 0x12a407e8432984b 0x30a6342881b184f) (w 0xd0c1a58b530fd9 0x2fec0668c290842 0xe941d0839b08ba 0x1f8c614c3ff0a5a)) (q (w 0x268c3eb4c2b88a2 0x30943cb83211856 0x173a612c3210b32 0x14cc2e44c2b892e) (w 0x61427845c98a5a 0x14c4296839b09de 0x30b60df8510830b 0x29a6298852f14d1))))) (q (q (q (q (w 0x1ff2617c19d03c5 0x15c2844c25984a 0x30c6298852f0a16 0x4c2619c5c91001) (w 0x1ff261ac12f0166 0x1ff422e83210b32 0x30e62d08822986f 0x155445c4c3b905a)) (q (w 0x26444cb8ad8987b 0x15542ea86fd0d2a 0xe941d0839b0b42 0x1ff42e4880105f2) (w 0x30943fa8c3717f6 0xe841cd8321063e 0x33408e4c25874a 0x30fe0df82ae986f))) (q (q (w 0x1ff2620c6190239 0x25740c24c438bc6 0x311629f887292bb 0x155428186bf1315) (w 0x183c61b87968d7f 0xad407a89950502 0x1b435f81bf187e 0x268c22e87d717f6)) (q (w 0x265c3f1836b0b32 0xe941d0839b049a 0x1ff46218781184a 0x7541574c3f8aaa) (w 0x17262ef85c89887 0x2d6e1578b5b0561 0x310a623c9d71001 0x1722621ca550502)))) (q (q (q (w 0x312640085c985de 0x312e40085c90ff9 0x85415d846110e5 0x2d1c11b85b909c2) (w 0x275c29b8b1112ce 0x16843e0852309a6 0x2c461b5838693af 0x13bc4ae83430fc6)) (q (w 0x2576298852d0a32 0x17544ae89d70465 0x207c455882d11a6 0x1b4436786d31026) (w 0xe6c1fa88b50ae6 0x16842aa83a50742 0x9cc00b824d0ffa 0x312c1cd83a50742))) (q (q (w 0x24641574017987e 0x7840f181bf033a 0x178c0c084ce9233 0x16e42ba847507de) (w 0x18bc31b881f0db6 0x80428b8277049a 0x8cc29b85a1040e 0xe9400b87f50a26)) (q (w 0x200448c83a10736 0x8cc612824d167e 0xe841cd83a50a26 0x1fd428b878100da) (w 0x604194495d802e 0x30942d089670592 0x2464624862f103e 0x144c1198c25049a))))))) (q (q (q (q (q (q (w 0x9dc1d0839b074a 0x1e0403682070402 0x164c00b87f50a2e 0x11442ce495d92ba) (w 0x1424618837b0bc6 0x14c41d0852f12ba 0x262a00bc0170fea 0x5c3fe495d837e)) (q (w 0xe6c1d083a517f6 0xe6e019835e802f 0x171a4ebc5370add 0x2372612c52d0a66) (w 0x5c3fe8c3f8bc6 0x13c45f884ee802f 0x312606f812697e3 0xc52029c05313b9))) (q (q (w 0x30ca4eec2d30606 0x306a619c2c905a6 0x2c41d68461079a 0x10742188435070e) (w 0x148c1ff834b0842 0x80413a40b18f82 0x1f061038523802e 0x1ff2265c4910995)) (q (w 0x1f0453487c10a2e 0x312e075833c94d3 0x2aca626c45106f5 0x10245c24ab38812) (w 0xc0c5d44c4f891e 0x314645784429753 0x314e41185771125 0x138262ac281055d)))) (q (q (q (w 0xaca62bc2150432 0x1b0262cc28112e2 0xd2c54b82d314ee 0x6142ee87ed1002) (w 0x1fd400b87ab0b2e 0x1e5c06687d714d2 0xdac3eb87fd18b2 0x1ce453487f50fc6)) (q (w 0x1ff422b845d08a2 0x221262dc7fd0b36 0x21ca62ec27d04fe 0x11dc2dc4c5f85aa) (w 0x3f440b4c618b46 0x30544004c6382d6 0x14643f6824d187a 0x29a43fa8c5b0f82))) (q (q (w 0x5e00b87ab0606 0x123c3eb83ff1211 0x1774612847518cb 0x1b3c2b785371002) (w 0x224c36088ab1096 0x14643f684d3049a 0x1fd462d87c10aaa 0x5c3f147c194d2)) (q (w 0x77200bc7fd0f82 0x79427847c1910a 0x5c298852d03d2 0x30962bb898283cb) (w 0x1ff262dc2950639 0x7a600b81e90b2e 0x7943f685dd188d 0x6fc53487f5049a))))) (q (q (q (q (w 0x148c0f480170ffa 0x125c2e34017840e 0x30c4626850883cb 0x7a629883a10a5e) (w 0x134c45e88ad09bd 0xd2c0f487f50aaa 0x1f5c22887e30a6e 0x166c606880108ae)) (q (w 0x1fb422b818483d3 0x13fa0c2c59b03d2 0x204c3618b7d03b2 0x22ac35b860083b3) (w 0x134c37486ef0de2 0x30a4173879683d3 0x275438d8181065e 0x5c28b87810a6e))) (q (q (w 0xd2c4cb87e3030a 0x178c4d187d70b32 0x19cc45280b08a47 0x1aec031805d1036) (w 0x14dc26f89310d66 0x148c3fa84d306d6 0x1f8c22e87390696 0x172440089970b32)) (q (w 0x2c62f189a30fae 0x2a5a291c2c91365 0x5c4db452f86d6 0x7540068414802f) (w 0x14cc1408c590b22 0x146429883a5040e 0x26421d2c1850a26 0xbe461c86fd0d2a)))) (q (q (q (w 0x11743f18739002e 0x17244008599132e 0x2c43f685130fea 0x2b1c6284017830a) (w 0x5e2f180168163 0x110c223805713b1 0x212c632453198a2 0x155423a88bd0d82)) (q (w 0x17244cb87e28b93 0x1fd429685330b8e 0x61428c87ed0a2e 0x15bc18888228b93) (w 0x207c36786ff12ce 0x14dc36088ab0d8a 0x29da188c5a10aaa 0xd2c4cf4601819a))) (q (q (w 0x17f418187d71872 0x155418888bd0fc6 0x1eac2e488010a6e 0x14643f684d3002e) (w 0x17260c285170fea 0x172238dc86f1125 0x15b22e4c7810bba 0x204c36a84df06fe)) (q (w 0xc0c61c86fb0dfe 0x200429b8311152e 0x1fb426985550b92 0x1e0428b85190fea) (w 0x172600b87ab030a 0xb241698a250f2d 0x75c00b87ab0402 0x38c09547818b92)))))) (q (q (q (q (q (w 0x14ec29c887290df 0x1e5c1648a249263 0x20042d0876510e2 0x7924cfcb270ecb) (w 0x6142c9852d0a66 0x22744ce41e58eca 0x200416985a1063a 0xbe46218b270f2e)) (q (w 0x97c1038555113e 0x17240eb80170f56 0x8044cf42078fea 0x75c00b87ab04be) (w 0x8040f287ed0b92 0x75c00b87ab04be 0x183a0f2c7ed0b92 0xad407a811f132a))) (q (q (w 0x2c9c400847305f2 0x97c1b586bf037e 0x172403680170f56 0x79428987f50aaa) (w 0xc0c2394201830a 0x1f8c60a88010a5b 0x5c3d5825f0402 0x79428987f50b92)) (q (w 0x253c18e4201830a 0x1e5c61980cd0a67 0x115c22887d7074a 0x79403682010b26) (w 0x5c3d5825f030a 0xbe448c41e58b92 0x1bd432e8637062a 0x1eac12f878112ce)))) (q (q (q (w 0x8063f685c9002e 0x5c3d5816b03c9 0x16e4485890883cb 0x164e467899c874b) (w 0x25c235fc311152d 0x4c4097828101d2 0x21c402c879702ce 0x97c3c082010f16)) (q (w 0x1fb42e480170f56 0x117459388010b42 0x80621781e50e72 0x79439c810d1395) (w 0x75c3f68b810f2e 0x1f8c00b87ab0b92 0x117459388010402 0x224a00bc1e50e72))) (q (q (w 0x164c37e857d0d86 0x8061b58555133a 0x16843fa85938952 0x27d45ed869e8b93) (w 0x59c08683bb025e 0x5c0c28513040e 0x81e0f2873908ba 0x127c08680b117fd)) (q (w 0x5c28983a1040e 0x79439c845d030a 0x2c42e487e28163 0x1ce422e8b271002) (w 0x61400b851303ca 0x30e444e8314802f 0x146028837c8163 0x4fa0c2c3030161))))) (q (q (q (q (w 0x108209fc4d3033a 0x69426f41e58696 0xd2c53b41a589c6 0x11dc5724207819a) (w 0x221428043a18696 0x66412b81e28a03 0x1a7e17e8ad28b93 0x15ca39ccaa10cf1)) (q (w 0xf361e687658ab6 0xc523c0c06d0719 0x11842dc479784be 0x3fc17b47ab8b46) (w 0xb3c2dd47d781f2 0x1fb643987e38b4a 0x26723fac55d0c79 0x5c3fe48018b42))) (q (q (w 0x18fc352847e802f 0x19023fec3b10c7f 0x208a438c30105fa 0x2442467c55513d2) (w 0xa4098491987fe 0x2656014842c92e3 0x13fa324c0ed0c91 0x15544ce899f8aee)) (q (w 0x272e03c8c48936f 0x276611b823b09fd 0x17b2437c17110dd 0x3fc08e49e9819e) (w 0x17c4438405b80b6 0xd44560841c944b 0x10c41e9885486a3 0xe4423f4a69894e)))) (q (q (q (w 0xbdc1d083928723 0x15162a285ba9543 0x77c0f1822f0391 0x2b1e03381e29583) (w 0x26620efc04303bd 0x16ea572c2e90bc2 0x7e40e445a58b4a 0x30c612f81e09853)) (q (w 0x30ce16881a1053d 0x283a2a2c2d50a89 0x2262507c0e105ce 0xb342d24c4381c2) (w 0xd341b28c1a988f 0x283e0b88a0e9837 0x28d64db8a351111 0x82a624c1d30a19))) (q (q (w 0xacc184830b031e 0x15b262cc0170562 0xa7a632c3cb07a6 0x2a7a633c19705a2) (w 0x169c1c94a9f8b52 0xf4e2ec85d707a6 0xaee2d482bb0bad 0x9440f082390ae1)) (q (w 0x964128863c8ae3 0x11e423b867898d3 0xb4416587c098d7 0xbec17f863c8f83) (w 0xe461c7839085f7 0x306a636c57b0b71 0x77a637c34506da 0x77e08184350076)))))))) (q (q (q (q (q (q (q (w 0x2f8a383c7070c7d 0x11843834be3805a 0x63c15743cd879a 0x17c1c447078322) (w 0x4243584c7186da 0x31d62a581b898e7 0x1b92105c0170415 0x5c17146e5802e)) (q (w 0x24ae00b892a85c7 0x249246dc01711b5 0x5c16d4925802e 0x279600b89e485b7) (w 0xbb2447c017111d 0x5c00542ed802e 0x236600b88d88017 0x87a501c0171405))) (q (q (w 0x5c138421f802e 0x4600b801084e3 0x2bfa00ac0170029 0x5c5864aff802e) (w 0x2c6e00b8b1a961b 0x2dba341c0170d05 0x5c4344b6f802e 0x2b9e00b8ae690d3)) (q (w 0x201a5c5c0171715 0x2c3704017802e 0x31de26a8c6a900f 0x1ac263cc25f0ae9) (w 0x4436b4c7b802a 0x24ba63ec00b002a 0x444034837906e 0x543544807802a)))) (q (q (q (w 0xecc2b64c7f8016 0xca418488688767 0x21a45374c81865e 0xb7664082dd05da) (w 0x1702537c04117e5 0x4463d45c185a6 0xb443204bf38016 0xdb421a4c7b8596)) (q (w 0x320e26984e2886b 0x32163c880cd0e65 0x1392643c07b0261 0x263c1594c898a6e) (w 0x2fd43e6498f831e 0x40c21a4c8b86c6 0x32360d88914886b 0x1b7a647c17905b9))) (q (q (w 0x19fa36fc0d901d6 0x11c0f745a38b46 0x32461448aa68cff 0x82a63fc01118fd) (w 0xa045534c938612 0x325e07e8726992b 0x31ba64cc0b30dc1 0x326e21883330202)) (q (w 0x217617489fb10b9 0x324a647c5e1191d 0xd344784c938616 0x31406582f691e3) (w 0x327e2ae85d4993b 0x300a1efc33907bd 0x15ba650cbf513a2 0xbb41944ca38aba))))) (q (q (q (q (w 0x33c2f68c6a994b 0x329e210841d018e 0x15861b585610861 0x1cf43918c8f0e51) (w 0xce42c14ca9819a 0x32ae07e873c8673 0xe1a656c0d30d61 0xbdc1ef4caf875a)) (q (w 0xf7e1a6834b11e2 0xb6a19cc2f70671 0x320664089e504ce 0x238c3a24cb182e2) (w 0x211c5204cb3831a 0x23a44e44847925e 0x1e424e4c7931916 0x211e3c989c9108e))) (q (q (w 0x145c4e4cc0f0a19 0x14344e8850a981f 0x175265bc517196b 0x1a642c1870109f6) (w 0x1e4c423892f0d26 0x11744638a6689f7 0x241c3ba4cb982e6 0x15dc53084e2920f)) (q (w 0xbe440585d70fe2 0x226449581cb055e 0xa041528be51966 0x32ee06088e3032a) (w 0x4240828b290d61 0x204c3808cba997b 0x3d440686930d32 0x12a418780c11492)))) (q (q (q (w 0x32fe1ff8a469977 0x1bf434a87cd0861 0x211c07f85f09983 0x8340df81cf0c82) (w 0xc0417e8017056a 0x1e4200bc78905f2 0x3fc64583651542 0x246434a880d0862)) (q (w 0x202c37d86fd1096 0x1c9c06280cb002e 0xffc2d08cbf17ba 0x1e2425480c11966) (w 0x10c200bccbb0f32 0x1e4c3e687911676 0x17742cb85170a32 0x12a41ff80170f36))) (q (q (w 0x175a00bccbb0f32 0x203417c86990e02 0x72c2d080f5055e 0xb9c49587af1492) (w 0x2a8614082a51132 0xa0449c8c591491 0x32cc2548aa09677 0x3202645c0c11543)) (q (w 0x1e1c65dc1790bc6 0x3046598c8b0f32 0xd2c2b04017802e 0x5cc09384a900b2) (w 0x1fdc5f287ef07fe 0x290a483c907192a 0x241c39d8c8b81fa 0x241e1ff88991006)))))) (q (q (q (q (q (w 0x17641ec84670ff9 0x1c040b281610842 0xc0c0b5861f1096 0x1a6c34986991486) (w 0xffc07a89c5101a 0x1c0451a4cc38f8e 0x28d634b86990d8a 0x32543fb80fd101a)) (q (w 0x2df2661c4a91986 0x1cea662c1951026 0x5c48380e11986 0xf642bb87c4920f) (w 0xd2c0348a948f8b 0x4145218c729987 0x24ac0d78a2d01ea 0x310c5918cb311c6))) (q (q (w 0x1f12591c28101c2 0x260c54f85d908ce 0x1c0418c816102ca 0x1a6432e861f1026) (w 0x20340b5869b0d26 0x1fc43e589f1138a 0xabc17c84d90e7a 0xb24495822d0396)) (q (w 0x226447182a5032a 0xa042178cb317ca 0x44a18cc3ff1646 0x72c157823f0cfe) (w 0x1aaa33fc2811256 0xd0c1a5853509ea 0x212c40f84210b76 0x1d7c1ff892f0d26)))) (q (q (q (w 0x63c00785a1196e 0x19fc3b682030326 0x10bc16482f50542 0x1f1607580d901ea) (w 0x169c2ae855b15ed 0x260c54f85d90aee 0x1a4c34c88130e02 0xf9439984a9101a)) (q (w 0xf6419987fc95ef 0x59421085d908ce 0x187c425870102c2 0x203434d86930d32) (w 0xffc254816b138a 0x295417c8af702cb 0x32340ca8cbf0226 0xc6406c87c5122a))) (q (q (w 0x2c8c00b842f01ea 0x245a18cc3ff120e 0x3ac18689130682 0x63c0e68b3b01b2) (w 0xc644048a2d0566 0x19fa18cc30f0502 0x140a150c0d90542 0xf662aa8c39109e)) (q (w 0x212c07c88f10841 0x128425385030d82 0x6ac649467f81fe 0x1a4c42589c68f8b) (w 0x3d41ff84a9101a 0x324c52a8112920f 0x32340d5842f120e 0x38421782a1122a))))) (q (q (q (q (w 0x2c143a442a181b2 0x24543e286ae8e93 0x28b4159892b039a 0x3ac3a482a11012) (w 0xa0400b8aa101b2 0x324c58b42a18632 0xa041528939124a 0x3d418181648633)) (q (w 0x156c232863e82cb 0x10842ec85d70762 0x1a4c34c884b0e02 0xffc25489c5101a) (w 0x59439344658f12 0x1e6400b8cbf1972 0x168427d41658542 0x177450044fb87fe))) (q (q (w 0x5c27d84648e93 0xbe415082b304f6 0x2742232c165056a 0x145c410879f0496) (w 0x13ee159858d056a 0xffc52e84a91981 0xa843cc816509f6 0x241e5948c968f8b)) (q (w 0x1e6a489c96d14b9 0x13ec23289070f8a 0x5960b282a10f32 0x11963c887591341) (w 0x73c0df83ff108d 0x1c9c33f82008eb3 0x14642cd845d11d2 0x5c1ff87cd08ca)))) (q (q (q (w 0x1e4c0df87990f12 0xa843ac85a1039e 0x119428c8c0c8cff 0x73c3cc8793037e) (w 0x59400b867f0f36 0x1a1c54b40178542 0x1e1c3a28cba82cb 0x5e1508799002e)) (q (w 0x259a150c5170b2d 0x1a438e44659066 0xfdc1fc87628cff 0x1d6609b820a8d0f) (w 0x1f161ff88371211 0x20ce1ea836516e1 0x25a241bc54b0415 0x1cc35848479246))) (q (q (w 0x30ec374490780f2 0x5960b28420922f 0x1b6a491c567070d 0x154c285496d8cba) (w 0x239c1af49a18baa 0x2a865578ca291cf 0x301a557cc410d35 0x2bde27984f10066)) (q (w 0xaac14181ab0415 0x14f462241ab854a 0x2c161268b6a8507 0x25ba4f5c9eb0839) (w 0x10744f588a50aee 0x21ac20e496f8a6e 0x15d41e7856e90d7 0x27ae16f82a8879f))))))) (q (q (q (q (q (q (w 0x320258bc35f11b5 0x14642cb4b2382f2 0x1a4c425875096d7 0xd2c1ff892f0d22) (w 0xa4c271469189a6 0x212c40985830842 0x6540278b688527 0x2c540df81f50726)) (q (w 0xe1c520804100b2 0xa4c33686c10712 0xffc269869106d6 0x2972020c34b002e) (w 0xc3c2f247518df6 0x259c5ef86e8962b 0x328a5b8c01705a6 0x2ebc3744bdf84a6))) (q (q (w 0x2dc62d08b70975f 0x5cc4638cbd17b9 0x241a5f2c45d0182 0x11740978bdd01a6) (w 0x5cc4638cbd02e6 0x27c4351490788ba 0x5c603c0cd085e 0x2c545b889070e7a)) (q (w 0x143e2a9850e920f 0x1cf227dc1cf09f5 0x4143554c07980e 0x5cc4638bdd1696) (w 0xa340608c8508ba 0x108460d84309883 0x11e423b884b0d2a 0x40408186fb0dfa)))) (q (q (q (w 0x260c52188310952 0x31041ff85a10f72 0x1fc400b82d31837 0x1f22483cb15120e) (w 0x304403c81eb17ae 0xffc6454bd7824e 0x303e0e78c0e9883 0x1cd2622c6110239)) (q (w 0x322c2d084fb0b26 0x14642cd845d07fe 0x31ce58a8907197e 0x14642cd845d180d) (w 0x241c58a8c73002e 0x73c52087f6920f 0x273c19e4a41837e 0xdac1ff8912962b))) (q (q (w 0x31ce2bf8298980f 0x300c43983a10fdd 0x1fdc18385530ab6 0x26745318855153e) (w 0x207c48c8701058e 0x203434986991096 0x4541f280f50952 0x146c02049198b42)) (q (w 0x1bea020c7ef0fee 0x1f245318c11151a 0x2a9c15a828905f2 0x11e423b8041039e) (w 0xffc3f7834b12de 0x16844e5811507ca 0x73c0538ca08083 0x10425482010fee))))) (q (q (q (q (w 0x1eb40bf85a11232 0x16842c94041802e 0x178c22e8bf90f4e 0x164e16d8324814f) (w 0x10648380a70081 0x21ca053c51517b1 0x2a7c18389198ab6 0x1c041638a630ba6)) (q (w 0x1a6423c8477103e 0x12a440689c50d26 0x21ca2e9c5a1019a 0x174a546c47908ee) (w 0x1f1c39d85d381fa 0x1e742e94c81802e 0x1ca400b89070bc6 0x1044838c810bc6))) (q (q (w 0x10441c88028083 0xd2c4b74041920e 0x241e14487c88ba7 0x19ea4b7c0fd1389) (w 0x8041b588050aee 0x21a41908afa8cf7 0xd946378ca68643 0x11dc42586950862)) (q (w 0x40408186fb0dfa 0x290c52e84a91062 0xb4c3e383ff1487 0x137a637c0171006) (w 0xd2c34887c50b66 0x24bc349881309a6 0x31bc3d64c8187fe 0x1a4131853298df)))) (q (q (q (w 0x1da4658453382de 0x1043b48b22992f 0x2d3c3424c6f98de 0x31044e380fd0952) (w 0x46a4e3c0cd07fe 0x2dc460d4b4f82d6 0x16725b8c01705a6 0x145c3d34c1b8a2e)) (q (w 0x1174254859d0402 0x2dac5b887290b42 0xaca5b8c04118de 0x2f940b24ca3820a) (w 0x1fe41b58a6107fe 0x167428c87f10a2e 0x1045b8873d08ba 0x271c00b416598de))) (q (q (w 0x5940208c6f16d6 0x22f44918b728b3b 0xa843fc84d306d6 0x1a1434588ab0ce2) (w 0x2dac3f88a610842 0x594066859d07fe 0x5966378041002e 0x32ea2cec3110a5d)) (q (w 0x1c8c65d475f8ebe 0x31bc0b2804111ba 0x5c416d832e9247 0x1d7e150875e938f) (w 0x1043af80fd1901 0x5c4918c6f02ca 0x2dac3ad8cba96e3 0x104637816516e2)))))) (q (q (q (q (q (w 0xa844c887f882cb 0x29825b8c6851036 0x2dc45f2c42116d6 0x594637804107fe) (w 0x10600b8923019a 0x169c2ad83510c7d 0x24244c185d90aee 0x1a6442588130e02)) (q (w 0x12a4181880d0d26 0x3040b98bd701ea 0x1f1c02085b107fe 0x2a9c2c6851082cb) (w 0x176407a83630aa6 0x12a4181880d0862 0x1084342881b105a 0xffc28d81cf02ca))) (q (q (w 0x17843d6834b09b6 0x213c44441658082 0x309427143518a5e 0x1a640ca88130e02) (w 0x4944068bd90d26 0x138e254834b01ea 0x146e4e58907154d 0x146c08284e31831)) (q (w 0x138e06081731822 0x10c42ec83630a1d 0x1084342881b105a 0xd443fb81cf09c6) (w 0x1eb40b284a90606 0xd2c02083ff0bc2 0x28d421841658e76 0x92c15a435186d6)))) (q (q (q (w 0x138e0e78c031942 0x1fda1a8c3510fee 0x1a6405387011112 0x1dd440680790366) (w 0x12a4181835101ea 0x1cec1ff85e10f5a 0x12842d38200814f 0x10405387ee8a1f)) (q (w 0x19bc2b640a782ca 0x9bc134820a82cb 0x154c268850a8cdf 0x10843fe841e920f) (w 0x5c06686a28ffb 0x12a402085e10f5a 0x15843fb40a7814e 0x21aa28dc0590a36))) (q (q (w 0x1044c1859f0aee 0x1c041ff834b014e 0x1a4c34c884b1026 0xf1a2b0c4a9101a) (w 0x5fc060849705de 0x2034349884b03ca 0x1041ff85610f5a 0x12a426d873b014e)) (q (w 0x304428d8126878f 0x5cc06084a907fe 0x1cec1e380f50696 0x2a9c2c68a588a37) (w 0xdac15a87f705f2 0x20b42188a4106c6 0x1084342881b1156 0x12a407a83ff0696))))) (q (q (q (q (w 0x1eb21e3c51b078e 0xc0c444451b992e 0x17642a98c028ac3 0x1a6438085610fee) (w 0xd42491c303101a 0xd4649180f507fe 0xd42491c2c902a5 0x146c1e387ef0952)) (q (w 0x1a8a053c0a70e76 0x29c06683518952 0x1da464740a7802e 0x10405387ad078f) (w 0x146c2ee80408a37 0x272e1f9863e8d47 0x1a143358387083a 0x19ee2aa867a946b))) (q (q (w 0x290659482a10e69 0x146c02083ff0cf6 0x12a400b80cd0d46 0x19ec1a88a4094b3) (w 0x146c02083ff0952 0x21aa020ca590d46 0x1a4c2cf884b1026 0xd2c1ff892f0d22)) (q (w 0x167c435469189a6 0xa4e42588130526 0x1b0449685671075 0x134c5b982930cda) (w 0x18ac537486b8696 0x3e407f85f10d82 0x134c34881a30526 0x3341ff8b690696)))) (q (q (q (w 0x3f45a7469186d6 0x32a4435873294b3 0x29041b58b2916d6 0xa4a435c5b107fe) (w 0x21aa149c4d30696 0x1d6a435c0170d46 0x15542ed475b96d6 0x172c2d68869064e)) (q (w 0x107c23a875b05de 0x212c14986c50e02 0x10c434986970d32 0x12a41b580cd07fe) (w 0xa4e351886b002e 0x1e742cb86911099 0x21ac00b81d70526 0x1d7c3d342938d46))) (q (q (w 0xa4e35182930542 0x176e194823f043d 0x2162348cb290e49 0x78a3adc19d0696) (w 0x14d447c475f849a 0x21ae23a841b0b9e 0x125c2edc5db13c9 0x1c8c17781791483)) (q (w 0x1ac50b4a6f9652 0x29bc5948728969f 0x236425d899894df 0x17745374b6985d2) (w 0x2dc62bf889494df 0x2f5e0ce875b8eb6 0x26aa601caaf1019 0x31a2608c363037e)))))))))) (q (q (q (q (q (w 0x309656081e30c52 0x1d6e0ce834b0eb5 0x472557caaf125d 0x12a460146338c66) (w 0x1c1c6524c6f81fa 0xcce19988f09903 0x334478c06d18dd 0x1c2c0348c6e991f)) (q (w 0x33464787410d06 0x2abe0368aae98df 0x27942c489f9043d 0xbbc3a4849702f2) (w 0x23c42ef80c11966 0x2d740da8c92991f 0x226455c8b691372 0x1dbc3a082e90502))) (q (q (w 0x31bc64785df0b32 0x1bb25b4ca6f0526 0x1a3c34585ff0d72 0x204c29a86ec98df) (w 0x1a6c34985cf0bfe 0xffc4e2843308ea 0xa7c0c186ec991f 0x325e0368c028ddb)) (q (w 0x33414988f10ee1 0x22ea478cb6914de 0x1e1c17a80c113f6 0x325a45dcb6911e2) (w 0x1dc453788bb0952 0x29bc07e8b690526 0xd2c5b942938bba 0x1cda478c7eb1177)))) (q (q (q (w 0x117459f49fb81fa 0x1dfc55787f294df 0x22ec3f58b6b0a26 0x14941ff85971177) (w 0x1cdc06685df0a52 0x29bc4fd4aaf94de 0x30424b885c93f7 0x14941ff85971176)) (q (w 0x29bc39b85df0a52 0x2abc3ca485d93f6 0xa4c3d489fb10ba 0x21761778a008527) (w 0xbbc0bf87691481 0x22ee2f082930e76 0x13be2778c7509e5 0x21a6453886903ed))) (q (q (w 0x229e455882d136d 0x20724dbc51b0f05 0x1fec28d42438486 0x266423a896e93f7) (w 0x324c545832a92df 0x173c2e5854b0b5a 0x27143f7806708ea 0x3343b48c8f1806)) (q (w 0x22ec0bc80fd0f32 0x18ea4e2c4a90526 0x6d4649832902ce 0x2ae40eb876912de) (w 0x12a414988bb15ba 0xa4c3fd89b7138a 0x1f231dc2ef0bc2 0x18ec3d648bb808e))))) (q (q (q (w 0x18ee1a882938526 0x22c24b7c3510e65 0x9f428049b7913a 0x78a280c57f04fe) (w 0x1b442b749c39386 0x28064f08b7c938b 0x2b4052824104e9 0x18bc34981de9483)) (q (w 0x18dc34a81de94df 0x20da0efc7030dfa 0x12742e345ad8b5a 0x16145f848378a92) (w 0x1b5463c4a8b8b8e 0x2cfe1d78546955f 0x1eca5b4cbcb0ade 0x16b42e743bd877a))) (q (q (w 0x1402171c2e30b96 0xef42e34501869a 0x1b546338b68877b 0x97c347868b0bfe) (w 0x129c25087fd0b5b 0x25ba5b4c5550cf6 0x25be14983ff0eb6 0x240c688e709dd)) (q (w 0x141af84ee91cf 0x26ac2b1854906f6 0x7f40e8881d1516 0x135c4738a8b85c6) (w 0x10bc20b896f0a26 0x473cb29092e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,761166616981053492),(15,13134568224769045602309),(18,8560104494653659848837),(30,10551960982613844508679),(32,761166616981053505),(39,15089819494550180372486),(40,126457663250575),(41,972869339471618183),(45,10330568516986596392967),(69,66498963782546636447826053),(70,108313439240333),(73,47525377332660032134062993429586116614),(83,9150346227176918655041),(88,4612149924927296208944),(154,26125523834746536901935366280785028205212256485380),(156,1126021967399051411),(159,13134644787066249322537),(161,1153042465383112864),(165,8117549265121833009292),(177,1540282755446358023),(178,180877045629008),(193,1153060607592603709),(194,563006582632710192),(195,9445872495206029820064),(196,139102651064468),(197,16712007895),(207,10920927381589449711621),(210,881501563282706316697627066372),(211,10773348923201055662084),(212,10773348927599370608644),(213,6936791018916199809172),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(227,1324083581899038726),(228,1324114368627269638),(234,1035923583082487942),(236,8539926918379562255679575762018345),(237,886464203846024866999950450725),(239,14130597818711826268167),(242,1531279404348096532),(244,14056914439506230026281),(246,972895731106496665),(253,1806001728584532012),(256,67077122277463),(259,15385039467769401614361),(261,102266259734690),(271,77380587498732848208527522),(276,1067474069577007252),(281,1026940575633997924),(282,1612345298225864751),(289,1044962122512343215),(292,7047444454062500708488),(312,869296994543485073),(316,864796143695265936),(321,309517956961044677848063229998),(329,139094060081216),(336,140754200354985),(342,197370525311070),(349,210013029638203),(351,2810137),(354,124258908332187),(355,1711436586065240109),(365,106115557081250),(366,9445872482559229968544),(369,9445872502353861918882),(374,1139516821281816738),(379,1842008532686258180),(381,1783483730917580844),(392,1616860992615784513),(393,3800421128089903693856),(396,869294245227544724),(400,9482495745932913852578),(408,80273342496835),(409,32039855016569794759639046),(412,69288483986830379564173899543330471940),(413,887298196832829572),(414,896305396087570564),(415,950348591616016516),(416,124804368744580),(424,391859901187694612),(426,11953940565911115702276),(431,116561924366468),(432,125358017388676),(441,12027736550504854511622),(445,117661570228358),(446,126457663250566),(456,191323345494095),(457,15053020595190753755202),(459,923326993851793540),(461,116561924366485),(462,932334193106534532),(464,1531292599561445461),(465,986377388634980484),(466,37783433354955438108090450),(467,119860593524899),(473,1657385141381210181),(475,1207024626471903236),(476,9445872495206566863053),(477,1035946675980648595),(478,9445872513899271258321),(483,139104865493161),(486,111225750674509957587025968),(487,202317387915312),(489,1010274528383776625181474701374),(490,27716673615),(492,563006582968270886),(493,128452427041132916653998094),(495,567608602364085761357231023489148872966150),(498,548888),(521,126045754128802428943106068),(522,981902380739747986),(538,188022327492615),(542,8486470663838111170694),(543,14966907031),(562,1661896990164557884),(564,126941712488478997090025498),(569,4612149924927296110624),(574,32039965719555534293139522),(576,168797668150216573936684183442075429158916),(593,1540281106178916377),(608,222108194734179),(613,1153043564693422240),(614,9445732883617715323025),(618,218259904036963),(620,562997787881906198),(625,127008962322582),(629,70427898945374174525563028),(630,1153060608197435573),(631,626467786025566774630070681732),(637,136904701190294),(640,487301963791026689956416772804038889930793),(647,6912958551),(653,1116985623434682453),(657,851249055828451364),(662,563006582632611872),(663,196819494412375),(664,69521425955105632874152086),(665,292766962805800977),(674,14020088513049668362285),(675,307042076661112988414421516332),(678,8449626711987856973988),(679,130307430383788),(680,138554371571884),(687,33551491928950896100589612),(688,210013633888321),(690,16040706222),(696,111232096363470263503101960),(705,1878068121400131634),(713,7121298993149788831904),(718,563006585048850497),(721,126035128804232467466305562),(722,1711436585125773371),(726,464165753745407401973322726913511864475668),(727,138555311210682),(730,140754200363161),(735,1711436585126035516),(736,14020088505352482988085),(740,10920927390935567114248),(745,563005484933226578),(749,77380587498735597725696160),(755,1751936540138848260),(756,3481897),(757,1751958533056086060),(758,1787965337157812228),(759,4612100396326377136148),(760,1823994134176776196),(761,959366236768223379),(762,1603340847750471748),(763,15385147558008749203476),(764,2398292919958219423752),(765,563005484933226532),(766,140754200223957),(767,3547445),(768,15384967400829514850329),(770,3318029),(771,3318031),(772,3481873),(773,3514641),(777,1153060608667197628),(779,3514649),(780,3547417),(781,7969754636150751019153),(782,3383583),(783,3547423),(785,3252517),(788,3252519),(792,3449129),(793,14508622630532926236950536),(795,3547433),(796,1769972931565568044),(797,1139458540185002004),(798,1783483730447679532),(799,37480611536681379444654146),(800,1819512527466643500),(801,1842030525603495980),(803,1121518367436087446),(804,1031445275444158597),(805,1153027620096827559),(808,14056905428455328612372),(814,3547457),(815,77380587633865579531305157),(817,3318085),(819,3252551),(820,15053002578593220976646),(823,837766848812695697),(824,3481929),(825,3514697),(827,14942340130748496445506),(828,14610298737421724516418),(829,56631157776466),(830,124826092304153396034289690),(831,136349105725449),(832,815235655193903188),(833,139101174251665),(835,136354073288849),(836,1477219165248233497),(838,1026919676791791668),(840,1139547606197010456),(842,3449175),(844,3514711),(846,3318109),(847,210014103412795),(848,1603336999258464292),(849,1157518020081016917),(851,80273342496875),(852,756685010740740136),(853,1026900988382969956),(854,954843394345042004),(855,864771401797632064),(856,1134987379439861884),(858,15385071001765033975876),(859,3449189),(860,3481957),(863,563006585048711233),(865,3449191),(866,3481959),(869,1261054627055607827),(870,963850593599782998),(874,3481969),(875,1035908187637710950),(878,1860053722890649650),(879,815235105438089240),(880,810728206269186100),(881,83572548050968),(882,127006345101462),(883,5608413749481610649624),(885,209464347951152),(886,59156893428488453847937601113900220436),(891,3137845),(892,7084364959959796064320),(899,1556643),(900,1031448572636463213),(904,15385039458423552778281),(909,1661888742552256599),(912,9187505487632045244551),(917,1026939476591943827),(918,51177427936563469212387987540404125700),(924,46525130010744942251767831227258896409),(927,14021056788617746849869),(929,1153060608130326709),(931,83572547723273),(932,139105000169660),(933,51177427936563469212387987541813526534),(934,96720633357740580454924320),(935,8412530547011919970441),(936,228706807898177),(938,11363649242107861958661),(940,783720904035360915),(941,3726625153941189763092),(942,1153060606586691772),(943,1333162799232483336),(944,1540287703248216083),(945,136354073264332),(946,202315508867120),(947,30528992813381748808515604),(949,1265563178176782358),(954,136349710737540),(960,1477224662806372377),(965,563005482785480745),(971,1441187619047702569),(975,1044962122311188649),(981,1711436585126060123),(985,9445872513899271258316),(987,9445872501803837989012),(989,118209446748295),(991,7859069664260307075112),(992,3300654586221255948571070830489630961832181764),(993,1657393389127606289),(994,3800484193329906098198),(996,136349240836228),(998,1035926876180766772),(1003,15089828501747556081668),(1009,1711436585125765173),(1014,517249969098023311461261407400700556984364),(1018,1783486482448072748),(1022,6896326306411165735022234807320596),(1024,210015110357086),(1026,1540287703718486098),(1027,981897982156111924),(1028,12752167062),(1029,210015110283326),(1030,1540282755446382614),(1031,114860497212369227316109380),(1032,210013029818430),(1033,3416421),(1034,3023205),(1035,28412966809682178847457288),(1036,106115020243097),(1037,3383639),(1038,1071984270167023791),(1039,3416445),(1040,1071984270166614182),(1041,210014909030462),(1042,1265563178176757782),(1043,1540282755446104086),(1044,77380587570808037050065044),(1045,1531274456680013844),(1046,3383679),(1047,3137917),(1048,563000536795193404),(1049,47834125164552),(1050,4612235518062315143248),(1051,1153060609606852813),(1052,141303955292224),(1053,1612349146651205702),(1054,3121473),(1055,977373488384475176),(1056,1544781406935744532),(1057,176479804309566),(1058,3121461),(1059,114861087508179586625798212),(1060,13135613059885548470292),(1061,3416405),(1062,1049444273005002792),(1063,3137895),(1064,19647332235247982129446932),(1065,118761551708181),(1066,210015110414430),(1067,3449173),(1068,25692699239112873404039188),(1069,14094852763866106617878),(1070,140754468946113),(1071,210015110414398),(1072,2810177),(1073,562997786539589664),(1074,4501500985682430394400),(1075,563006585048629286),(1076,8560158547195238596744),(1077,59155838735741774290433435736448770069),(1078,210563859578960),(1079,972894630453649558),(1080,1819512527936544812),(1081,262470492037476332793191841836),(1082,139104932921557),(1083,12617949331),(1084,117110606307475),(1085,120960709206164),(1086,12751913107),(1087,119998505593084561080893444),(1088,1153060609606779061),(1089,1540340480276619346),(1090,2150190453584585897409895756611588),(1091,84122639433780),(1092,210013633888318),(1093,1139529467276443796),(1094,12617949332),(1095,105015844151461),(1096,3416373),(1097,1612349146651181143),(1098,30528992889958886600376340),(1099,1071984270166769833),(1100,16980025492),(1101,16980287669),(1102,3137857),(1103,4058707070319363227680),(1104,126035018141776923609833493),(1105,30527775292244086355132436),(1106,3514709),(1107,227056064118822),(1108,1153060607593250925),(1109,3383655),(1110,2941285),(1111,14161330326),(1112,210013029646387),(1113,1531270607113969684),(1114,563010432869728304),(1115,495447641426477104),(1116,563010433339342896),(1117,684630166153011332),(1118,1612349146651205719),(1119,37783433282875301464145940),(1120,208915598639164),(1121,228705666990128),(1122,2531625),(1123,972870438983245957),(1124,2629929),(1125,1387154318989631508),(1126,549486988798468118),(1127,1720571877149687870),(1128,8560320698775009263749),(1129,3449161),(1130,12617996332616565071891),(1131,262468981064678267941168398340),(1132,633901773084789917900367741088),(1133,9298203974172413624516),(1134,17181909145),(1135,163284725137456),(1136,114861087508179586625536036),(1137,12148048020),(1138,2793801),(1139,348491185613299658566252342685260633677844),(1140,126455917699124),(1141,137454121795771),(1142,16980025491),(1143,10920927390936103985190),(1144,68912756696692826124730388),(1145,16980025477),(1146,208915598712924),(1147,1531278304836354068),(1148,13134568224770857803817),(1149,1026926273861558336),(1150,37783433354935644885319712),(1151,99517144924293),(1152,1711436586065338413),(1153,1477224662940590105),(1154,440726301317776576052411441160),(1155,1044962118283944035),(1156,1531279404817883218),(1157,3121493),(1158,114860497212360430753120276),(1159,4612100396326712680473),(1160,15385147574503101579341),(1161,562997787680620609),(1162,12617949348),(1163,209465354543166),(1164,274854728576330451827911147564),(1165,1044928033289609351),(1166,125906699329709),(1167,475423382946137693177195593753),(1168,37783433354950489835978772),(1169,990879888884990013),(1170,869298644079460514),(1171,12953493652),(1172,12147916837),(1173,103915996954786),(1174,1477236208819634246),(1175,1540287703248683030),(1176,269902968825080357342314709038),(1177,15384967400829044949012),(1178,1261055726097432584),(1179,103366241173637),(1180,99517749108884),(1181,195719848419405),(1182,2695449),(1183,250089580561107947760893739028),(1184,1481731012152557588),(1185,92368640614409),(1186,841869352861222924863956205588),(1187,27808430103891370167156756),(1188,1261055726567235604),(1189,15975263202941212065817),(1190,3449113),(1191,1445673074249859080),(1192,19647258394216945212899348),(1193,19647332181193240051105812),(1194,1540278906014556182),(1195,1445673074249875464),(1196,10920927384338228887577),(1197,7674638263316085088398),(1198,1333157302144147481),(1199,1261030437799796756),(1200,137454121820307),(1201,7859209291242790887558),(1202,62870046267194771252543621),(1203,1711436586065633340),(1204,1711436586065633372),(1205,122060220833942),(1206,3023169),(1208,7969880736940317376645),(1209,563009333962194992),(1210,549498534475718697),(1211,1044961022799618212),(1212,16712007833),(1213,990910679572062229),(1214,972895731307806868),(1215,1044962122310688903),(1216,1441240395807178812),(1217,210014908899393),(1218,1603340847750209572),(1219,7859263343234412232836),(1220,1771072099553707761684),(1221,1333091880732508185),(1222,227055460048958),(1223,117659690885272),(1224,188023401275417),(1225,1612349146651058246),(1226,8117540287059636330629),(1227,17181909207),(1228,77380587534779238151790760),(1229,180324604715016),(1230,210014909030494),(1231,1612356293946564646),(1232,115460976102903057293983806),(1233,17181909205),(1234,16711852225),(1235,12886466733),(1236,1044962122512515238),(1237,1121523316177813670),(1238,117657945956485),(1239,187472101801992),(1240,16711868609),(1241,563005484463259684),(1242,972895731106570438),(1243,176477924999219),(1244,12617949317),(1245,120411020517574),(1246,118761685827731),(1247,136353871487108),(1248,15385147566807594008612),(1249,1544761063218905096),(1250,228705801437232),(1251,9445602257236074447001),(1252,8560329705974331129990),(1253,37480611536681379645997122),(1254,14429741209),(1255,13356122247),(1256,16040648878),(1257,8117414164280978440340),(1258,59378191638545),(1259,1657393389731881008),(1260,1612345298024652847),(1261,226506777952304),(1262,1441220604597805104),(1263,7969808689242353901701),(1264,196270208417840),(1265,24025817155),(1266,1153027619291414688),(1267,202317388111920),(1268,119989023840511190087385094),(1269,842272648067317908),(1270,1153041915627364512),(1271,1071983720075149383),(1272,138552827412575),(1273,210563725131824),(1274,972865490711134341),(1275,136904701681880),(1276,1153027619425738912),(1277,136350783955029),(1278,841876607301413200737071677508),(1279,127006345150639),(1280,4058770141607484588068),(1281,9445602263832338890897),(1282,1724930340168572950),(1283,1337629569381351462),(1284,126458065182804),(1285,1035945576267300947),(1286,1153060609606721724),(1287,8412706195644597207193),(1288,7969952822025031950489),(1289,563009333223882800),(1290,8560320698771720708229),(1291,180324470497288),(1292,959372833770864776),(1293,563009333223620625),(1294,8449626707038779580580),(1295,1477224662806372369),(1296,1153027618216861757),(1297,127005539614855),(1298,262463238002884740209226858500),(1299,82209907429036952849022983),(1300,1031423832416747653),(1301,16040476847),(1302,12148138134),(1303,869299194305052817),(1304,463909247747497992),(1305,1612349146651205670),(1306,68457757064184512557436411084362252354),(1307,864770297587703849),(1308,9482621868161883078792),(1309,14130498728526183006240),(1310,1153027619224289430),(1311,756688860172288040),(1312,515041091128496350622567727240),(1313,2535563670042060196053857889386549),(1314,10330361346455935025169),(1315,680112269048823873),(1316,105565264199828),(1317,684626311486185496),(1318,16711876801),(1319,954842291477291049),(1320,7969961801733610061959),(1321,1026899886588960809),(1322,12752167047),(1323,4058747620860099018790),(1324,1261055728781828116),(1325,7969952822021810364549),(1326,210015110225985),(1327,77380587570812985120686244),(1328,1135032458745126981),(1329,210015110225982),(1330,125355601207437),(1331,810732055700734004),(1332,14094852772111974023247),(1333,1391671665264181284),(1334,6493974569610130817105),(1335,15348082927576656674823),(1336,56494725391962349291945290659000385542),(1337,27808430103891370167140360),(1338,126037453485803870320500804),(1339,15384967400829514850324),(1340,1333157302144147492),(1341,1026924081684324520),(1342,5679589725277450111145773069705236),(1343,8523413688832585220262),(1344,1139540462862303411),(1345,1441187618913329184),(1346,24696938544),(1347,139105000063164),(1348,3023129),(1349,23386847580521850566022497055612249342594686189730),(1350,2535563671855448907461402672087084),(1351,196823789396069),(1352,1333091880732491801),(1353,990910679573217461),(1354,4612140919377509883912),(1355,196819494412358),(1356,1265571975679049776),(1357,981897982156210240),(1358,12101519022650443505689),(1359,25636356155),(1360,1720577375983206447),(1361,202315508604967),(1362,1603350193733673028),(1363,127005539770518),(1364,208915598712892),(1365,14020660528483909926972),(1366,103366241058964),(1367,1914089220629602345),(1368,1135025313731870844),(1369,139102651064516),(1370,180333127974920),(1371,1603340847884836932),(1372,139101174407332),(1373,1603336998922854436),(1374,1153060607593250995),(1375,1603340847750348851),(1376,89471357796387604540751878),(1377,990910129817288852),(1378,126041880375618785197236244),(1379,10920688686960572833809),(1380,114861087508179586625601596),(1381,108312969494662),(1382,14508622630536774728974344),(1383,10330604557878713065492),(1384,195720251220036),(1385,210014103388219),(1386,999917878961823879),(1387,14905446628855839596585),(1388,981902380337037398),(1389,14295769269),(1390,16980025365),(1391,9150584978438899777668),(1392,1724914395572043808),(1393,4501428928088392564768),(1394,9335079442971306139816),(1395,9335115471767049961634),(1396,495447640419729440),(1397,1477236207812411397),(1398,1715930838434857028),(1399,1914056232663285768),(1400,1130528863346401448),(1401,9298289542015040790696),(1402,8412688192243149996164),(1403,8560320698774942154901),(1404,116010624778388),(1405,12752216230),(1406,8412580093755989074088),(1407,68916815471344631917691028),(1408,1121517267924459668),(1409,12617949347),(1410,797193764732084241),(1411,210014103625815),(1412,1715907196182986784),(1413,999917878962077831),(1414,959366238379032738),(1415,16040730798),(1416,1477237308465479748),(1417,130307430326404),(1418,896314193254432900),(1419,76170886956420412948971652),(1420,14020088513050138124341),(1421,534854480019739119655786397847),(1422,138555311210687),(1423,981902380739747991),(1424,1720563081526566937),(1425,140750441750690),(1426,563009333962178640),(1427,16980582616),(1428,16980582553),(1429,1139529467276329108),(1430,633901773896644844117984641221),(1431,564565946586915683115679817876),(1432,972895727750684820),(1433,463918593596334088),(1434,8486475169637499846793),(1435,972875386315767943),(1436,1540298698834763798),(1437,12147933332),(1438,999917878962176153),(1439,307042076661112990063823175724),(1440,6198795142532256833576),(1441,972895730300928153),(1442,262472003526792244406432153644),(1443,196819494387791),(1444,1049447026616762533),(1445,972865490711117959),(1446,8412530547011919970436),(1447,180324470693905),(1448,756688860038086696),(1449,1121526065091354820),(1450,972895731307823239),(1451,210019539722327),(1452,1121523316177813639),(1453,1035932379846656168),(1454,7010564481112278597672),(1455,12544200348022960726041),(1456,140754200355045),(1457,56826646987983072070380302455355416580),(1458,33249260510085932839911446),(1459,549498535080083536),(1460,1382790499148312014802139569302940213198528532),(1461,140754200338601),(1462,180324470562833),(1463,869299744060907697),(1464,30528513261094473547677716),(1466,15369412781),(1467,125906229543045),(1468,1715907196317302832),(1469,107606942218116409841975316),(1470,1603340847884836900),(1471,1126026915805282482),(1472,563005483121025065),(1473,9187478468785409106080),(1474,990910679573217413),(1475,1121518367771467929),(1476,999920078052524177),(1477,119860794368133),(1478,1153060608667254977),(1479,1261055728781828104),(1480,175926223011865),(1481,972895731106570390),(1482,972883632652992660),(1483,1121502420356219028),(1484,7859069662060277170216),(1485,36875853429412795251048468),(1486,1139547609218302100),(1487,136904567357609),(1488,11806208975237504303121),(1489,119311306506264),(1490,959366238378950809),(1491,1153058409308528856),(1492,175926222913561),(1493,999917878962176135),(1494,1121518367436087431),(1495,209465354412097),(1496,70126147164364328817426564),(1497,4058770140507771895876),(1498,633901773859715320026452631700),(1499,118757524668552),(1500,484580037223544979833145699940831188074540),(1501,139105066508434),(1502,1130525566757953671),(1503,118761551708308),(1504,136349710721158),(1505,990910679572709523),(1506,202317522018321),(1507,138554371571901),(1508,2695489),(1509,1657385141381111849),(1510,12876304794493026664514),(1511,1121517267924459673),(1512,1139529467276443844),(1513,69521425955105635693084806),(1514,999919528296767638),(1515,30528513261094473681936404),(1516,1044962118485704840),(1517,972895727280791687),(1518,136899466543252),(1519,202317387800623),(1520,1787985130246430726),(1521,98967322140813),(1522,6896653166713195934289671603503124),(1523,981901280825409620),(1524,1612345298024448007),(1525,954847243642388564),(1526,16040706225),(1527,140754200363221),(1528,71335183677961894102401192),(1529,1135026966690889852),(1530,127008962560169),(1531,14295670948),(1532,136904701575337),(1533,981897982155882520),(1534,1031423832416788613),(1535,122060220711065),(1536,1071984270166507670),(1538,127006345150633),(1539,563006584109310017),(1540,210021687181415),(1541,8117549280517546090629),(1542,16980582632),(1543,9187519004480455909510),(1544,1121523316176773159),(1545,32038674249289998237229062),(1546,16980582615),(1547,70126220951341720818466950),(1548,9150557930998920847506),(1549,1153058409308422313),(1550,122060287959187),(1551,11363649242107862130708),(1552,1044931881915957381),(1553,3137833),(1554,732892543554561932770951626758),(1555,188022327492633),(1556,1324114368560160774),(1557,140754468831420),(1558,1071983720075411495),(1559,10920927384338698674184),(1560,1333101226581344264),(1561,11363649248705133256724),(1562,972865490711109768),(1563,10330559516384411435016),(1564,210015110357054),(1565,227057540587582),(1566,563006585048645680),(1567,16711688345),(1568,562997787881906201),(1569,16980025497),(1570,1873511190358032392),(1571,1711436585125814331),(1572,1044962122311188615),(1573,7342619381939397869702),(1574,1121515618052923526),(1575,1139529467410686085),(1576,999917878961815702),(1577,14094924821460748525630),(1578,12752167078),(1579,1603336999258267693),(1580,106114818867350),(1581,96716463884617087231197205),(1582,2150190453584401461496005454520324),(1583,20771337592410081520240230993746149422),(1584,1711436585126027349),(1585,3468379737512246190088),(1586,202317387915335),(1587,11363487112520941248532),(1588,1783483730447704105),(1589,119688268305299409180672066),(1590,1711436585126035507),(1591,12581165902558564524052),(1592,1477228511097069575),(1593,1387163115082653716),(1595,2535563674576085498506966995681346),(1596,1657384041869484073),(1597,14905446628856040955950),(1598,1035947774888738918),(1599,981897982156013608),(1600,9445872482560639352992),(1601,1603338098971279396),(1602,8412526029114077519893),(1603,7969754636150751002769),(1604,1603350193599184932),(1605,562997787680579609),(1606,125906699329705),(1608,127004935635091),(1609,106115691282594),(1610,127005741097110),(1612,6641507992001781465140),(1613,6936846556150277352345194207944727),(1614,15089819494548301324294),(1615,210014908694575),(1617,97867676197011),(1621,1134990677303287831),(1622,9297848145815211638908),(1623,1477231810236170308),(1626,1044962122310992038),(1629,136902151053474),(1630,1121480429989298300),(1631,680112269048848449),(1633,4612140928723358785553),(1634,1878091761571389541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b432e85d10629 0x1fca2d6c25f0d1e 0x149c2948a850e36 0xf945b487348e37) (w 0x16c412f871b0c76 0x2ca41ff875b0526 0xbec1e9463b91ce 0x13c2f6853b0a72)) (q (w 0x1ae4537843111f2 0x1a2c425881b105a 0xd2c0ce83ff0d0a 0x31c06683e5019e) (w 0x1c44164886a809f 0x12a433d43d39026 0x18ac55181c88e37 0x78c21885f10706))) (q (q (w 0x1a4c3688a6f11de 0x13c48483d30c5e 0xf9406380cf07fe 0x674149825f019a) (w 0x1cdc64284a90696 0x135c54541c9819a 0x1c8c24b81c90a26 0x18ec066842f082e)) (q (w 0x1cd20e4cb2909f2 0x2ca406683ff0e36 0x1c920e4c63b0392 0x2ca414981c906a2) (w 0xf4c066869087a7 0x278455d41c98392 0xe0c5e543d38a72 0x1a5436a81e30862)))) (q (q (q (w 0x1c0c37e86ff0c6e 0x97c1e9863f160e 0x2aec40a8c7887a7 0x260a31dc53907e6) (w 0x1a4663d85f103be 0xfc41ea855b13b5 0x20561298c7a8e37 0x1c9a0e4c5dd0391)) (q (w 0x1dac5c7486b9652 0xa4c03684a901fa 0x7260e4876f10d6 0xe417f8be105f5) (w 0xa543e0403985a2 0xbfe4db885085f7 0x10523e0ca231781 0x53209dc0bd0276))) (q (q (w 0xa1c475813b0f82 0x5cc24b842f082e 0x2f423784148277 0x1a2c1f98aae817b) (w 0x220a143c7fd10e6 0x158c37e85110d2a 0x117c2d387631306 0xffc11681d1050e)) (q (w 0x1c6c3e387fb0b62 0x2f02143c29304be 0x2f409d814d0212 0x1524143820b11d6) (w 0x105c54385350a96 0x135c24b8769085e 0xa3c612413b82e6 0x58c080838107be))))) (q (q (q (q (w 0x1a54210880d0862 0x1bec37e86371096 0x4ec2cf89830e06 0x1c6c3f783510e76) (w 0x1d6c16582d10592 0x1e0c149825f07fe 0x7243fd87c70f32 0x1fda09dc4a909f2)) (q (w 0xffc254813b0cf6 0xd4439d413b8392 0x22444588298850f 0xc543298655105a) (w 0xa4c09d825f0606 0xd460e487990f06 0xd4425085ad0ff9 0x1d6c3e387fb0b62))) (q (q (w 0x4ec12f871b07fe 0x7243cc87830526 0x15742d386908277 0x242431d83d30c7e) (w 0xffc3f784a9009e 0x33c3e387fb0b62 0x97c38d8295018e 0x28d2027c2930f06)) (q (w 0xd141b684351036 0x117c63d88730be2 0xa24105813d045a 0xffc2e685910a96) (w 0xb2c16882c90b62 0x10bc05e82c50526 0x77c19c413d882e 0x4f42cf89830df6)))) (q (q (q (w 0xffc02784db09ae 0x33c3b487c70ff6 0x1c6c14a8291018e 0x1cec0b9814d04be) (w 0x1e0c24b82c9019a 0x13e27c80c10526 0x155417d8885140d 0xb2c02787f706d6)) (q (w 0x97c3e387fb05a2 0x31c06787830526 0x13e0e487990276 0x190209ec5490fdd) (w 0x17c42ae8297032e 0x58c54f85d91162 0x195440d882d1122 0x12a418183150ca6))) (q (q (w 0x1e0c06780c704be 0xffc14987fb0f8e 0x7243cc813b009e 0x77e0718bea809f) (w 0x313a17dc28117f9 0xcdc46b43398896 0xf4e18f8b6e86a3 0x263a1efc4050945)) (q (w 0x2c0c0d541918322 0xa0e29282828357 0x20ca20ac5251261 0x2a141e6446f87e2) (w 0x128e2ee89a2879b 0x29c2276c4ed0e85 0x125c4cc45ad8a4a 0x13a42e745cd85ea)))))) (q (q (q (q (q (w 0x18ee17a8497122a 0x1472348c5130b99 0x1a442cb463b8c76 0x17742cb863b0bba) (w 0x1a4659f85728c77 0x7223a1c3f718fd 0x1e5400b41c98c76 0x1d6e39b80408c77)) (q (w 0x104292852911e1 0x5bc03481208a53 0xffc28c85288f83 0x14a60e48293181a) (w 0x1d223fec4a90ac1 0x29c09d48338592 0x29e29487fb0526 0x4ee1498529050d))) (q (q (w 0x29e09d8c43014d 0x1e0a09dc16b0e75 0x6fc3a6428792be 0x2f2c1f98b448a53) (w 0xbf418085d1042a 0x1b5432d831b063a 0x1b430a8617159a 0x1fec3c1828704be)) (q (w 0x1b0c28142158f8e 0x18bc209862c8ba3 0xbfe17f83168827 0x23323a6c55d113d) (w 0x1e64440859f01fa 0x1cec06684970526 0x310c0e480a707fe 0x2184406486b809e)))) (q (q (q (w 0x12a4181831b10c3 0x97c39d80fd02d6 0x21ac3c185e10f5a 0x310c02741c98392) (w 0x267c411404f8392 0x18ee31d804e8393 0x29c31d80cd0eb5 0xa4e5948293009e)) (q (w 0x29e1498add014d 0xa4e12d82530c85 0x29c3fd851b009d 0x29e36f8898809f) (w 0x18ee52c80fd1049 0x1bb23adc30305fd 0x1bb60ce88911026 0x1d36438874d0c81))) (q (q (w 0x1cb2412c2cb05a2 0x21ae619829f0346 0x2b12412c8151049 0x22c64e288839122) (w 0x1dda466c57b193d 0x17e246bc78310ea 0x239e12f806d02d6 0x3b4212818706c1)) (q (w 0xb24419858702ee 0x20ce24785dd08ae 0x21ac14c88711199 0x20b444885f11866) (w 0x2544329865501f2 0x1743858833063a 0x1dfc3b9806900c6 0x17e43bd804f0eee))))) (q (q (q (q (w 0xc5c07c8a2480d3 0x224430b86550236 0x18c02e886b0c9e 0xdb407f8954919b) (w 0x224440d886b0532 0x233409086110c1e 0x94c131870b1066 0x1dfc3b9806904b6)) (q (w 0x5ac3bd804f0eee 0x1ddc22b85dd0f6e 0x1a602788e70f06 0x1a603488e70edd) (w 0x97c45180390635 0x2fec2d587b28073 0x59c26781430772 0x18bc47781e30072))) (q (q (w 0x177424786ed0caa 0x1cbc0ce825f08ae 0x1c9c39287330e6e 0x13c27c80690e76) (w 0x1a61b18ab48073 0x65433889ab09e6 0x26245668615037e 0x1b428984d70242)) (q (w 0x1ece01c825f02d6 0x18f410a80f510fd 0xb2c17c8237056a 0x206c32d831d0636) (w 0x185c0df81970336 0xa1c4c48acd0c1e 0x97c03687c70ff6 0x235a10ac7b302d6)))) (q (q (q (w 0x13c10a87830a26 0x144c43a42158072 0x8543cc878d050f 0x1cba10ac039009e) (w 0xe410a873b050e 0x10344454039809e 0x20e42cb421581b6 0x1e023d9c5b1050f)) (q (w 0x133c00183ef069e 0x2b040b380f90c4e 0x19b402d8121023a 0x67437686110c5e) (w 0x1e9422b848f00da 0x20e402787a10f3a 0x1d4c34148338b62 0x6740368acd149e))) (q (q (w 0x222e02784a30fa2 0x1bb4197862f0ebd 0x674036849705de 0x222c25181670fa2) (w 0x13c2d888391066 0x1d7c251878c8ebf 0x1d7e01c804f09f2 0x20ce02784a30eed)) (q (w 0x20cc3af85130f65 0x126c5c6475f8072 0x1d7c251872e8f67 0xc4216475f809e) (w 0x222e37687ee9067 0x2336195826b043d 0xd0c0ca853514bd 0xfd45a78acd0aea))))))) (q (q (q (q (q (q (w 0x233246bc06d04c2 0x204414c82f90592 0x12a407e88270866 0x1da446b871d0302) (w 0x183c416881b1122 0x222c30a86d50ce2 0x123c3d685e10c22 0x1e644a4804f0fb2)) (q (w 0x15ac47c48278f06 0x19341a786b9071a 0x9f4313829b0006 0x78c6128ac101f2) (w 0x18bc336805b023a 0x1fbc445819d0c22 0xe03687c70ff6 0xbbc171830b1199))) (q (q (w 0x13e400181690e3a 0x1eb42f0848f0ed2 0x209c02787d902ce 0x1d7c3cc873b0f06) (w 0x9c405440038072 0x16e0e8820a8073 0x9c618b88150635 0x66c56042e390e2)) (q (w 0x20c0768152869f 0x260c2548b388c9b 0x303c02a879e8ebf 0x8fc10548158a2e) (w 0x222e2ee82a0904f 0x15b246bc1cf182d 0x263430748e787e6 0xc0c2548a590c76)))) (q (q (q (w 0xc44587ad0c77 0xf1c2ef82a091d7 0x21c22efc00311d6 0xcf43cf48eb84b6) (w 0x9fc14c48ef8682 0xc5c475831c91e3 0x10142d3846891d7 0x14e447344698942)) (q (w 0x19e2473cb070726 0x10cc43f84051276 0x23ac0fc8c7a9263 0x206c3af42e385c6) (w 0x9f414c475f905a 0x14442c682ae91d7 0x20441b1855305f2 0x20b4219843710b6))) (q (q (w 0x27bc21844339036 0x216e2ec88110aa6 0xc2ef888b0e75 0x16142cf89a08007) (w 0x177e07a84328b0b 0xe9c00880150675 0x2e3a4a4c35d06ae 0xcdc218495180da)) (q (w 0xdb440b4337866a 0x1d7c329481780ba 0x5ac40b85f105c6 0x1f1c3d684a901fa) (w 0xc06180c90ff6 0x176e0bc85da8ebf 0x8a40468c931199 0x10ac0bc82ef02a6))))) (q (q (q (q (w 0x126c3d985cb0b0e 0x13c3b487d905de 0x17843af80030182 0x176a046c7990ebe) (w 0x123c2edc2ef0bc2 0x1ece445808c8ebf 0x177422b8ba70f6d 0x196c62d81e2902f)) (q (w 0x47c30a86170bd2 0xc060881692ab 0x5ac4aa496f811a 0x1ddc12f806d01fa) (w 0x125c2ed4955809e 0x260e3a987a10bb7 0xc027896f12aa 0x205c3c647b38f66))) (q (q (w 0x23400180c1009e 0xbf456b408d8f66 0x3423d9c31d062e 0x3461f285e70c1a) (w 0x15d42b985410fe9 0x150633c8c6907e6 0x40e2f6810310fd 0x1cba306c08d0e75)) (q (w 0x1834060804f102e 0x38c001c08d0006 0x18360b98c18811b 0xfbc4a483eb098d) (w 0x12c1c685210a22 0x74c094805912fe 0x116421683430212 0x205e017814a8feb)))) (q (q (q (w 0xfd42a986d91795 0x1fd438e85110ce6 0x4a40e9806f0096 0x162c3ba87c90f06) (w 0x102c0b988170c1a 0x11642168427081a 0x98c3854129891e 0x414648460d84be)) (q (w 0x23409480028feb 0x11645ca87ac8253 0x1dd40bf8970902f 0x23459588170f5a) (w 0x236094800308b2 0x1b92094c9a704f1 0xd845e842799926 0x78c462829e902f))) (q (q (w 0x1f64251808c918b 0x2360018b29009e 0x2556244840b0849 0x23e24b7c2ef1419) (w 0x161c212497f8686 0x123c5c288169313 0x26362d5896e902f 0x263e22c817f0285)) (q (w 0x133c1dc898d0ec5 0x123c22c817f131e 0x205e2c38816931b 0x78a4c7c58717a1) (w 0x205a4ccc25f0e8e 0xef624783bd0772 0x267e22b848f1769 0x197e2d5865f12a9)))))) (q (q (q (q (q (w 0x184c2e584e7131d 0xe9c19f44e7891e 0x19242c388370022 0x123c4a48bd1042a) (w 0x115c2738874906f 0x25562548c6289cf 0x263e180824f0635 0x80610085790cf5)) (q (w 0x172a33dc1d3055d 0x8043be49899312 0x21fc08081029343 0x13dc26b851e8203) (w 0xd0c29a819509ea 0x1ac50f857503c6 0x179c330406b84c2 0x13de1b289308207))) (q (q (w 0xc26434830915f5 0x80228fc36b0d11 0x5f426346618952 0x21fe0318aea90d3) (w 0x314a203c40711a9 0x23562aa88ab105a 0x10da498c261158d 0x73c62a44f789ee)) (q (w 0x6dc1ae84f4936f 0x276e28e8596938b 0x25524f0c5eb0c89 0x281e1b589ef80da) (w 0x283633084a30fed 0x17a432d85291315 0x14a612f86150c2e 0xd2c3b385811129)))) (q (q (q (w 0x3c45144767833a 0x34c5ed86a6943f 0x5cc09589f5025e 0x2b4251ac453021a) (w 0x19745c84a598696 0x2c641698a5f8dea 0x29c60bc8b8294df 0xb244dc82d30f29)) (q (w 0xc0c0b588fc9373 0x1ffc29585251372 0x2a1452687a8950b 0x44456a8c50950b) (w 0x11445428c1d0d4e 0x2a1e0ad8ace950b 0x28d439b8a850ff5 0x30543fd4a858fc2))) (q (q (w 0x2a163f08a851517 0xa0443b87bb0d4d 0x2c6416489b90f2a 0x1dfc32e881f1722) (w 0x176412f87030df6 0x1ea40b58303113e 0x149c29585250bc6 0x1cdc54587ff0b32)) (q (w 0x11443fd45278ff6 0x28d4542849f0a4e 0x232c20f45278fc2 0x17b463580d08a57) (w 0x7ac2cd40d187ca 0x1ab414481050566 0x2aaa465c07900e6 0x26e62d88a5d105e))))) (q (q (q (q (w 0x28d60ee8c5d052d 0xe641cf817707f5 0x2a1624284c50992 0x2a2e3468b7b0f21) (w 0x2aae0b581690e1d 0x17842d582ef0b95 0x13c3c74aaf890a 0x1d1c5994ab58f1a)) (q (w 0x1f4c3418713149e 0x1f6255dc04f0ea6 0x26362f0873b131a 0x2b163ab804f0ea5) (w 0x1f6246cc2dd11b1 0x2b1e2f082dd13b6 0xca242ec5e110b9 0x2ae417481b51926))) (q (q (w 0x16244fc82ec85d3 0x2c1438e45898bc2 0x1fdc64988cd0656 0x173c273854b0e76) (w 0xba4001848f0b12 0x2aec3bb432b8bc2 0xb7417480030656 0x2b1a16ec85d0bc2)) (q (w 0x178416e88d90006 0xb7446c8003141a 0x128c3b442dd8bc2 0x5e416e42e98ea6) (w 0x265c3ec42dd85d2 0x1d7c16e85e10f9e 0x1d740a183a685d3 0x2acc24782ef02f2)))) (q (q (q (w 0x17843ab87530896 0xb7655782dd05d2 0x7da174c813156d 0x2ada195cc2100fa) (w 0x30541e345898696 0xf1c3ab8b22878f 0xf1e16e804f0bc2 0xca415784bb1579)) (q (w 0x192e2f0830b0c96 0xc9c64084bb043d 0x1f7210fc64b0bc2 0xc9e2e786ed0a96) (w 0x93419983f5144d 0xcbc20184010792 0x12ec211841f15b2 0x2abc2f084750926))) (q (q (w 0x1d5c34187150a4e 0x2b943c744bb809e 0x17842e783270a96 0x212c30484bb0ef2) (w 0x324c09086110c2a 0x1de403682ef043e 0x17842cc83c70e62 0x87e16e804f0eae)) (q (w 0x30406688990f1d 0x87c3f242ef809e 0xb74027873105de 0xbbe5358c1e843f) (w 0x87c34181690e29 0xb7402787570e62 0xb762f08996843f 0x87c16e87690bb5)))))))) (q (q (q (q (q (q (q (w 0x108429a85f4864f 0xf1e42588130b9e 0x135c288818f00b5 0x28f408684b080b7) (w 0x133c1fd818705da 0x2abc2f084c90286 0x61e193868302fe 0xbb656c804f17cd)) (q (w 0x1f621fdc04f0fc9 0x114c1fd83271652 0x61e1938b29030e 0xc9c0c389cd1589) (w 0x61c20b898c830f 0x125c1938b29022a 0xf74008837c830f 0xe9c19d8ab2864f))) (q (q (w 0x2e2c5f38011002a 0x12bc26643a787f2 0x13362568a848977 0x1786088810f0675) (w 0x17d616a82cd1689 0x25cc37d81d90df9 0x14dc26988010aaa 0x7fc102827683b3)) (q (w 0x2524246842484ef 0x1a0e077887a8c97 0x1aa3afc6f70ba9 0x221c152406b87ea) (w 0xc0c058885d8592 0x1f4c140825f051a 0x14642ce87d090f7 0x25e43e9887b0eee)))) (q (q (q (w 0x29343d08b290fb6 0xa3442e459d88ba 0x21744fb89b890bb 0x1f6c22e8a4d0f42) (w 0x16762ce82811652 0x1a0456a84b700a5 0x1f3c0868a490566 0x117452685990b3a)) (q (w 0x144c279459d8502 0x217661f87a08d03 0x1ddc59487db1702 0x25e42ce878d0a2e) (w 0x1f4422e89f690f7 0x2ca43ed487b90f6 0x1b941258c00919b 0x4ba46cc1fd03a2))) (q (q (w 0x1f3a465c8cb02e6 0x1d4c24f84a90a62 0x263616983148a63 0x27362f189dd0f41) (w 0x4bc095806f03bd 0x97c52787a102f6 0x1c0c32e8599139a 0x1ddc2ce878d1002)) (q (w 0x21ec46585310fa6 0x2c20bdc45d119a 0xc0c3bb81df84be 0x21ec3e9859b0a32) (w 0x2ca43ed82d308ba 0x26e42ce878d10ba 0x217459487db05a6 0x1e340bd810d0f9e))))) (q (q (q (q (w 0xb6c194417b8b3a 0x308c531453182f2 0x279417c824d03c6 0x1e2c16481790652) (w 0x27922cec753033a 0x5e4173832907a6 0x1f6c2ce878d07a7 0x5ec3a9821f0bc6)) (q (w 0x1ab210fc42f0fa2 0x744495893710ee 0x1d4c1408a55055e 0xc5c087da8b3b) (w 0x5ac48248778f1a 0xa042ce82f904be 0x1b410f87a110ee 0x87e3e8817b0e5e))) (q (q (w 0x16760eb85e313b5 0x25543d04877843e 0x87c3e9836b10ee 0x87e0bd872f00da) (w 0x30465d863b0f41 0x18ee0bd872f0ea6 0x8043ed888b0fa5 0x22343d082c91372)) (q (w 0x1ddc25487530632 0x87c3bb863b043e 0x18ee28b8bd88633 0xdac2698a0916c9) (w 0x1f4443bc4a90fa6 0x14dc537487b81ea 0x1f6c3d0888b8b42 0x21ec15080030bc6)))) (q (q (q (w 0x87c3bb817b0e5e 0xc663e883190f1a 0xc6427d80fd10ed 0x1ddc0bd872f0fa2) (w 0x1e4477421f843e 0x1fd40e781f51236 0x1d9c2be81e48633 0x63c0c9850c90ef)) (q (w 0x80c186870690f7 0x3c4e442038412 0x10920c7c193031e 0xec465742098922) (w 0x232e1da847c8e0f 0x137421684750b7d 0x31c4f444dd8686 0x23361ee837c8b7f))) (q (q (w 0x64e0c9818d12ed 0x992482cc3b0ca5 0x33443b491b93c2 0xd1429e880e90ef) (w 0x204c4c28754868b 0x642407c1a31122 0x178c2cc845d08a2 0x2556248842c8323)) (q (w 0x15ba0c8c1910405 0x14dc2aa85a108ca 0x20dc0a0814292ef 0x184c5898988930b) (w 0x1edc1de84cf0282 0x5bc18e49b9891e 0x5bc52249c984c6 0x1a0e2488682939b)))))) (q (q (q (q (q (w 0x137a4edc44b1371 0x15f423a88a99152 0x240c887c893bb 0x1102007c00f0026) (w 0x114c0f6419188a2 0xcf41d1816b17f6 0x3c19f8397073a 0x27a6099814c93c3)) (q (w 0x1442504c53d0b71 0x1b5c2a9863112ba 0xc6c239889f0cae 0x3c19e834104be) (w 0x283628b88ee92bb 0x2d9c513c37f09bd 0x1aac29b8a9709a6 0x1b0c2cd85a10a32))) (q (q (w 0x158437d86fd1026 0x25743548a0d0dae 0x64424f8c150d62 0xcfc19e830308a2) (w 0xd124aec9e1001e 0x25743e4434588f2 0x2fec22a87c892bb 0xe8c1ce839712ba)) (q (w 0xcf40f649e1801e 0x25745fd81ed867e 0x3c1d1839d072e 0x32c2f8495d93c2) (w 0xa0c2dc49e1818a 0x14241238564941b 0x1b461b42478a1a 0x25744d88a9a947b)))) (q (q (q (w 0x3c1cb83a3073a 0xca2535c7c9148b 0x15dc1774a8596ae 0x674328896918da) (w 0x2bcc2c842ef8a6e 0x2abe07784288ca3 0x2aba55bc517048d 0x1a9c00b86ad08ae)) (q (w 0x29ac56c833f0676 0x3c1d18397073a 0x8145ad4aaf851a 0x164455ccb1d0b5e) (w 0x2aee1a084f90502 0x1b5c14089f70ca1 0xd0422b8bd11576 0xe8c19d833f155e))) (q (q (w 0x2abc55c4651801e 0xe8c535865105da 0xa042c8839d072e 0x2ae61a0800f067e) (w 0x14d429b8b530465 0x16bc2898af09577 0xa042c88ab9048e 0x2abc19f833d0682)) (q (w 0xe8c535865105da 0x1946007839d072e 0xe74535866115b1 0x2abe00783a3072e) (w 0x2ae60dc855109e9 0x8a427a822113a5 0x139414a8ac88443 0x212c409881f03ca))))) (q (q (q (q (w 0x2e5c5fd42298696 0x1aa24e9c0c1019a 0x1ac43538b810082 0xe745358ad9009e) (w 0x10600783a3072e 0x1aec4e988a503c9 0x1aa24e9c34b11f2 0x2a6c4e98ab7956e)) (q (w 0x1b8419e83410082 0x2aec07a83ff0ca2 0x13c3588aaf0dae 0xe741cb8a6b15b2) (w 0x274e00783a30676 0x274c119851311b5 0xcec1a08aaf0dae 0xe745358ad9009e))) (q (q (w 0x274e00783a3072e 0x271a10dc21b1439 0x271e0fe800f0bc6 0x140621085010531) (w 0x11d40ca87090b81 0x3040678221146a 0x97c18e81670a02 0x2fec4e386af05a6)) (q (w 0x207c362821b147a 0x186431b85ff1096 0x1a6c34986970cba 0x2ae41b5892f041a) (w 0x144c28c86d70d52 0xcc4353834111b6 0x194437083ff0676 0x29ac56c804f0d62)))) (q (q (q (w 0x3c1d18397073a 0x12c4538433193a6 0x17ec5fd845d08ea 0x2a6c4e9819d147a) (w 0x14dc11486110082 0x13c35883310d56 0xe745358ad907fe 0x1b8400783a3072e)) (q (w 0x24bc36b8ab70ca2 0x1aac29b82290d26 0xffc35889d30662 0x2b6419e8341009e) (w 0xe8c1cb839d14d6 0x10632886e1001e 0xcec104c4570411 0x104356800f067e))) (q (q (w 0xcc62aa88928083 0x14821d1caa110e5 0x12c62888509039e 0x2552020c0410f91) (w 0x12bc5d5450188b2 0x1a9e2568baa8ca3 0x5236bc16b10c5 0x135c1ba859108e2)) (q (w 0x27145e38aac8e13 0xb12449c4d7036e 0x2bba4aac5f3081a 0x2544036861504be) (w 0x271e4f7878292a3 0x18843158c290351 0x7407c85e70be2 0x78c090811f007e))))))) (q (q (q (q (q (q (w 0x7612f806d1316 0x6a608281090d99 0x18ae03a806f0d99 0x1b3622b899f0f6d) (w 0x161c1e08b2d0b29 0x1ede213842d1052 0x20ca275c4eb0851 0xf8c0514035806a)) (q (w 0x9ac16d43e3815a 0x9c51c803484d7 0x97c4c6402781ce 0xa5c2bd89669053) (w 0x1af435c85ff0de2 0x47a14bc53716fa 0x2a01fc05d007e 0x26d208fc4990916))) (q (q (w 0x2dc0a4483386ea 0xeac1aa40b78166 0xb242be88a88293 0x212c40986010842) (w 0xeae1f889ca86ab 0x1a02454c4ad17a9 0x122c213468189ae 0x140607185008917)) (q (w 0xa7a22dc45b0255 0x25c2107c211041e 0x8465c28429097e 0x4c42138029130d) (w 0x5cc24885011696 0x1db4214c0e30053 0x2e924b8c4a308ba 0x2d2c19d80b909d6)))) (q (q (q (w 0x109c50884bf0256 0x2d2425f842c8173 0xcfc49c8ba51696 0x2e605c858f081a) (w 0x2e40138af90421 0x2e60b68ba0804f 0x30f2108c483100d 0x16ea275c9771442)) (q (w 0xcb416482f9122e 0x14dc275824d065e 0xfdc40344eb8b42 0x14642da491787f2) (w 0x168c0aa84388b6b 0x16dc141857d0bea 0x15bc19883af07e2 0xb3434a86c31796))) (q (q (w 0x11cc37d86fd0d9e 0x155461c88d50162 0x1e240e1830304be 0xbf414140b18f2a) (w 0x30e458383f10602 0x1b3c37f8bcb0ade 0x2c428188ab0d8a 0x155427c87890f9a)) (q (w 0x2f6c53540b184be 0x11cc0b389f5025e 0x1e3c08683bb0606 0x14643b7825f0162) (w 0x1e1c22e84f90b36 0x23742ee879b0bc6 0xe6424a808a8163 0x2c44fb87928117))))) (q (q (q (q (w 0x2ca43cd40b188ba 0x4c401580ac8663 0x1c340be88c68057 0x117412f82630ede) (w 0x1d450d870c8873 0x37c21c845d0262 0xcc423a87910a6e 0x1e1a21cc1730162)) (q (w 0x13aa21cc439187e 0x11942ba44eb8bc6 0x54c13083f50592 0x14dc03a80230e1a) (w 0x117409885a101be 0x10e419880b10f22 0xe92011c0df02e6 0x1bbc35b84df0afa))) (q (q (w 0x2ffc3c7446592d2 0xc4454b852f06c6 0x1e4421c8b870f0e 0x145c3c983310162) (w 0x10e6011876f12f2 0x934386817d0055 0x2d9c4b983ef07ea 0x1e4c2d08439093e)) (q (w 0x8c3b7851700f2 0x2c43c8845d0a6e 0x201a011c33112f2 0x27543b7402b892a) (w 0x1bc039870d0d1a 0x4bc06988870dc2 0x2c422e817317ba 0x1e4429b802314ce)))) (q (q (q (w 0x27cc2eb40238162 0xca419782f9049a 0xcbe2ad8a8c8163 0x2f72011c0230661) (w 0x70c20a433181a6 0x1b545198ad30ade 0x129425588ab105a 0xc6c44f86530cb2)) (q (w 0x10e612f816b0606 0x10ec46c89d11801 0x175e12f88b68a07 0x276a2fac51d0b35) (w 0x1e6a46ac5dd0672 0x128c55a4977982a 0x245a4bbc79b12ee 0x25e626484cf095a))) (q (q (w 0x25e424384bb0055 0x14b2015c70d02ee 0x1c9c4bb825f02d6 0x25e63b787930046) (w 0xae34689d50055 0x1dbc01589a30f19 0x2e9c3c885371836 0xae22889770bc6)) (q (w 0x1e4c4d886610f1d 0x20b42548800930f 0x1adc513883a931b 0x134c37486ef1156) (w 0x26d6031838c933f 0x15d24e5c37916a9 0x15f457649d384b2 0x1a3429b890912d2)))))) (q (q (q (q (q (w 0x9ac50149db8f22 0x177c374426b93ca 0xb6c4b386e5047a 0x1684164821d063e) (w 0x8f41fa80b0847b 0x279429b826b0e1a 0x25dc0bc85a10e8a 0x178c4c38b610f22)) (q (w 0xac4c340b18f32 0x12a4058402b8f32 0x202a015c02b0f1e 0xa2c05f40b19476) (w 0x8f63258806817f 0x1a9c2138b851931 0x20cc11e84831152 0x4b2145c44b0812))) (q (q (w 0xfc0e3412d910e 0x18c02e85ec863f 0xdbc1b383328bbf 0x113420484408c97) (w 0x186e0be861a910f 0x15f4220836309f9 0xec1b9498787fa 0x111201dc387071a)) (q (w 0x43c159437386f2 0x35c5df49f38512 0x39c52d4a118dc2 0x284622784091422) (w 0x2d52073c0e71329 0x26562278a110096 0x14dc174c2e90da1 0xc0c3c34a118f86)))) (q (q (q (w 0x265420b812c9437 0x20ea096c10d089e 0xdc049444f8622 0x29ac09986070f86) (w 0x53c3a6861d0daa 0x196406d855b0aba 0xb2416a82cd0ca6 0x97c47e8ba9113e)) (q (w 0x14dc2d087950ede 0xc0c4bb828b0f22 0x1e1c096872702d6 0x10941e18bf90056) (w 0x12dc4038aff170a 0x20cc24f84ad0966 0x24e2fe828b0812 0x2c041b080b3072d))) (q (q (w 0x842096c409170a 0x191c58d812d077e 0x20cc0498191175a 0x24e20487450516) (w 0xd8c2278b9f0f21 0x1e1c204819112f2 0x1e4c47489770056 0x204c552412d8126)) (q (w 0x109437d87910686 0x12bc2598801047a 0x1e4c096849f095a 0x17f44bb84090126) (w 0x191c059833c8127 0x4d2096c887175a 0x24c3cc413580c6 0x12b425788068127))))) (q (q (q (q (w 0x24c22687988423 0x8f61ae8ac28127 0x11345c2812d1601 0x2e8c213428b8812) (w 0x204c40f8ac8877f 0x17f61258564889f 0xba62aa82e90add 0x5cc00380df0115)) (q (w 0xbc1e1835e8117 0x1e4429b8a8a805f 0x2dea1e1c8131096 0x204c425834b0a6e) (w 0x8e41f888728c0f 0x97c4c587810ade 0x15844278a968c3b 0x325408486ac8c8f))) (q (q (w 0x874413474d8fea 0x94471421d857a 0x960d781cf0a2e 0x2452403c0eb11fd) (w 0x19be3a9866f057a 0x19bc0f885170fb1 0x7ba337c1cf136e 0x87448a48279176)) (q (w 0x26dc3a9866f104e 0x201c3a68c95039e 0x1d3610f87ce8cdf 0x6ac05986ad0222) (w 0x19bc0d881af192a 0x1d4c4db821d047e 0x154c616466f8fb2 0x1ab612f8bcb03c2)))) (q (q (q (w 0x28923a9c9430239 0x17b2403c0f701f6 0xada413c0f701f6 0x74440e88338496) (w 0xa0415e82a4903b 0x213c05d8808909f 0x43c1bd40b5816a 0x223405988088177)) (q (w 0x2d42c882c10586 0xaa205ac28109ae 0x6d4278822701b2 0xa0426b81d10416) (w 0xaca427c0b50026 0x221e42782810166 0x6d427882270551 0x82c05d881c844f))) (q (q (w 0x142c1f38887044e 0x4c05a884f0a1a 0x4e14084d7001a 0x2d60db8af71451) (w 0x135c0da8af7044d 0x273c28640bb8502 0x89e14084d703a6 0x89c19e839d048d)) (q (w 0x135c05a801309ae 0xcea05ac00f0502 0x6dc113c4f311a2 0x142c28481d3067a) (w 0x2d40c7801309ae 0x89c0db8040873b 0x15440e89d0844f 0x135c11381d30a1a))))))))) (q (q (q (q (q (q (q (q (w 0x2d40c780130502 0x4c11340b5873a 0x31220c7c00f09ae 0xb842a8422786f2) (w 0x2b2c1ad82a909e2 0xce26b833b0066 0xcc27981b714d5 0x21ec0e880bb0416)) (q (w 0x63c00982810a1a 0xce26b80b5044e 0x103c2c885c50aa1 0x2bdc1ad82a90016) (w 0xcf40db84f309e2 0x63c00982810176 0xcc1ba84d7044e 0x64c5d84013816a))) (q (q (w 0x63c0098009031a 0x2626b80b5044e 0x97c5d488c91521 0x4e3d6873b0f06) (w 0xa044f98b771629 0xce0048507001e 0xaca05ac9571505 0x2ee14089cf0226)) (q (w 0xa0417d8ca31629 0x63e44c85ae831b 0x2cc62541938586 0xe7c58f85910326) (w 0xabc4e782b306f6 0x3c283828109ae 0x1eb2019c0330012 0x1f9439d878312a2)))) (q (q (q (w 0x24920c9c5150a26 0x2ec43c82af0616 0x271c39d40bb8502 0x6341b185150a26) (w 0xb0e004800f0a0e 0x1f9219dc5290241 0x1eb400485130586 0x141c0c685130176)) (q (w 0x2ee0198009001e 0x271423583c50015 0x1264215418d847a 0x43c2f9870906ae) (w 0x258c2c8818d067a 0x2ec1bc83750812 0x3c14084d70066 0x2554238818e8067))) (q (q (w 0x10242c8810f0be6 0x2f1a05dc4d70502 0x271415485c3078a 0x17f20c6c23d036e) (w 0x112428882b707d6 0x6320c7c11103a6 0x37405d418d81e2 0x16440c7818d14d6)) (q (w 0xcc14084d70812 0x6d417982a88177 0x16c0e88832831b 0xcc00782810416) (w 0x746515805a831f 0x223449c82d9124a 0xb0e019800f0502 0xb04179c1d10415))))) (q (q (q (q (w 0xa0443c89390583 0x258406e8033001e 0xb04152435b89ae 0xa0426b85911272) (w 0x82a160c033001e 0xa0417943799456 0x27aa179c033001e 0x241408193032a)) (q (w 0x1de205dc2f30176 0x8142b241939862 0x6d60da854c873b 0xe5401981d314fd) (w 0xd5c0da82f3040a 0xbec05d420589ae 0xb0c1608205067e 0xd5c0da835b001e))) (q (q (w 0xe741bc40bb89ae 0x3c41cb81d30a22 0xcc00782810176 0xd5c0da839506b6) (w 0x249448e40bb89ae 0x59c26541b59926 0x1754381865d0636 0x226c2f288030b42)) (q (w 0xfac1f0878304be 0x92c0da87ad0bfa 0x154c007851505f2 0xcc26b81d30a22) (w 0x227a102c0090a26 0x81415742c18952 0x288a102c1d30502 0xb84179433f8212)))) (q (q (q (w 0x271444982a90a96 0x81402080f1036e 0xd6c14084d70176 0x19ec51581b48177) (w 0x74c288800f0502 0x6d2102c03309ae 0xbce0078809145a 0xb6449282e503a1)) (q (w 0xbcc0598041126e 0x3c14082c3040a 0x5ac09041d18066 0xb0e0758040840b) (w 0x10216cc1111445 0xa0417d82e5867e 0xb7c178818e85e7 0xb2454142df8552))) (q (q (w 0xbce06a82f285e3 0x2922161c0d90585 0x144c17d877505e6 0x4a179c1d10012) (w 0x144c28a82f3032a 0xb7c009c1d10012 0x5ac4ab42df8502 0x1eb412f833f9752)) (q (w 0xbcc39d806d03a2 0x2428985150f06 0x13d216fc2df01ea 0x15bc0528535005e) (w 0x154c0bb8047009a 0xfbc0ca85110586 0x1ab4548871d037e 0x19c436a806b1316)))))) (q (q (q (q (q (w 0x3d408e86150bd2 0x1e0c036825f09ae 0x16b418a435b8182 0xdc2a982f90ade) (w 0xfc41618511056e 0x196c4c586ad037e 0x185c42585e90daa 0x1f1c14086110c2a)) (q (w 0x814060806d04be 0x1b416f80c106b6 0x1eb440182f30e76 0x144c26b87d90f06) (w 0x2ec01980090a2a 0x1b419d403383a2 0x816060816b0177 0x1eb428a87830502))) (q (q (w 0x144c179873b03a2 0x4c15442b78012 0xadc0c6818f05c2 0xcfa009c0330502) (w 0x1b4009803381ea 0x1eb4179825f0e76 0x2428a85130f06 0x13c398400983a2)) (q (w 0x13c3bc40138e5e 0x97c51b418d8eee 0x7461fd87d8831f 0xaa620084770b45) (w 0xade241848d18fd 0x6dc15282850081 0x100c0f241b78556 0x188431285e713c2)))) (q (q (q (w 0x111216fc05d00c6 0xb863dd8aa706fa 0x8ee405823b10a9 0x139a0d4c10d0351) (w 0x103c35342f38bba 0xd6e2ee86cc8677 0x197a0dac30b0369 0xfdc1d343798912)) (q (w 0xe760848a50872f 0x13da080c3370201 0x3341aa4337866e 0x1ae0eb806a86ab) (w 0x2b40528241012d 0x12a45028a628483 0x1cf4066879a874f 0xf866498c04878b))) (q (q (w 0x2e421f3c00b0081 0x8ca1fdca5d113a 0x103e267814307f2 0x11ae1b181bf1685) (w 0x472241c0db1785 0x31f2065c0610196 0x12ec267848987f2 0x12660bb845113da)) (q (w 0x2fbc4dc8379106d 0x1f4c22b80ed0286 0x177424c87df009e 0xe5a24cc177092e) (w 0x5dc24b84cf13da 0x132e2ee87f6872f 0x5dc02787df13da 0x12261fb848889cf))))) (q (q (q (q (w 0x139c24484cb099d 0x1fda244c177092e 0x13c3ef848908a2 0xfdc25784c68913) (w 0x115c24c87b68997 0x12243e987f70bba 0x3043ad4489892e 0x2e743d382c902da)) (q (w 0x16ac236896f0b96 0x50c2648c7d093e 0x115c2448719092e 0x1fdc2ee84ed0f26) (w 0x50e3ef804f0fa6 0xef41ad814105e5 0x115c2ee83b90286 0x1f7c02787d30fee))) (q (q (w 0xbcc3ae83608287 0x133c07681411312 0x115c24b85dd0286 0x1f7c02787d30fee) (w 0x13c3e987f706b6 0x2f4a0a1cc150fbe 0xee62c38395177a 0x28220a1c1430fed)) (q (w 0xc0c160446d8762 0xe2c0a483888583 0xffc420892e8293 0x12661ff81e48913) (w 0x139e3fc89f10401 0x13b63f3878509f6 0x16d436288bd0fe1 0x1ffc49786a30d2e)))) (q (q (q (w 0x3345f244f187fe 0x1a4c35180171096 0x13ce1ff87ff125e 0x25c43ed855509e1) (w 0x1fe427680f50fce 0x1f6a278c7850542 0x1fe427680f509e6 0x1e14278873d0542)) (q (w 0x139a150c9a30fce 0x1f9c3c2845717f2 0x139c35187da89cf 0x1f9c15087850ffe) (w 0x11442488b848543 0x178422244e78812 0x12cc323842506c6 0x139c57a812d093e))) (q (q (w 0x265c41c876d0812 0x14643f88bf90ff2 0x1e1415084510b36 0x5842338480825b) (w 0x187c42581e51212 0x1c0c37d83a906a2 0x2fcc00c816b0606 0x127c2578a450ac2)) (q (w 0x6444de80f50222 0xd9c1b789bb088a 0x11443e587ff06c6 0x69406681e48903) (w 0xfc402e82df06a2 0x21fc49683890a72 0x212c40986730b12 0x134c41d86c10d8e))))))) (q (q (q (q (q (q (w 0x30447f83c4834b 0xe0c0b5811885bf 0x22bc60980f51546 0x1a7c2c481bf0a76) (w 0x20b435c86d51466 0x1a1434586191156 0x291416f81e50d1e 0x26f42c783fd0f76)) (q (w 0x4544cb88390902 0x29840d2836f06c6 0x1fc42aa812d0fb6 0x1ffc3e5859b0a32) (w 0xa842288bf90ff2 0x5f4643412d8f0a 0x28cc2358a96834b 0x15545e286cf1156))) (q (q (w 0x42c4638a4485bf 0x5f403d812f186a 0x4b439e82df0e3e 0x20e428c87f90fe2) (w 0x11444cb859b17f2 0xa2a096c7850542 0x218405c42a18922 0x37c09880750e3e)) (q (w 0x32f43f389f10606 0x237441c845d021a 0x2e60b980f5025a 0x1fc4530819d10b1) (w 0xffc59987f916b2 0x1c7c15987e704f6 0x1bc024804b17b6 0x4ac060812f00b2)))) (q (q (q (w 0x97c09589f5195a 0x237441c845d02e6 0x1f9a037c0b9025a 0x1fe456a85550582) (w 0x14c0e98167096e 0xacc06a80e50d62 0x178c22e82811492 0x4b446e883904be)) (q (w 0x1be03789770172 0x1be03789710fb5 0x2ea205cc06d067d 0x44c52442df84be) (w 0xa94003800505ce 0x25dc14080c1169a 0x1a3c30c89348707 0x75c3f883830932))) (q (q (w 0x1bc39e812d00da 0x115c3ed84510fce 0xb9c5c787ae8707 0x183c08e80c1054a) (w 0x1fe4655892f1036 0x25dc14083830012 0x1bc39e812d00da 0x1f6c22887e707fe)) (q (w 0xafc51e438388ae 0x147a15fc3ff125e 0xcca235c3ff1282 0x20ac4028461094e) (w 0x19b4335884b1036 0x143c199448187fe 0xdac240890307e2 0x1bc39e846b0ffe))))) (q (q (q (q (w 0xafc07c80ff025a 0x11443f3812d0ff2 0x1f6c037873d019a 0x212c4a242bf88ae) (w 0x4845668611032a 0x1bc0b5873c88d7 0x2dfc2388c0a8903 0xc40a880bd058a)) (q (w 0xa7c0dc827b0592 0x6545f182250536 0xd0c23a868116a6 0x224442584211056) (w 0xa1c24081210c22 0x75c15f851309ae 0x1f9c1ff812d00da 0x1cf4066828d08a2))) (q (q (w 0x115c3ed838300de 0x1fc45308bd6817b 0xffc1c180cd017a 0x114422b87e70fb6) (w 0x2f6037873d025a 0x1d9c347857f1295 0xa1e066819d10ee 0x18bc42588131091)) (q (w 0x11c124429b9522 0x24ac1618a2d13fe 0x14cc38f8177028a 0x65448a88e30592) (w 0x25dc140876d0536 0x97c037873d050e 0xcc524429b825a 0x97c28e829b0182)))) (q (q (q (w 0x166452688390b36 0x1b40eb828712ee 0x2f4037873d025a 0x124401a429b8fe2) (w 0x75c14088e3169a 0xa6c3ed812d017a 0x159c1e588e6857f 0x23e41c6868905ee)) (q (w 0x10b43f3834318e2 0x20b433986db1602 0x18d431b84911026 0x324617862f0c5a) (w 0x97c15f879b0186 0x1cf403687cb0ffe 0x4b43f880bd00de 0xb16060829b0fb6))) (q (q (w 0xb141e5c8390b31 0x5ac56642c5817a 0x1bc39e806d033a 0x288a238c12d04be) (w 0x3c428e86b10066 0xa0439582bf0b36 0x75c12f847112ee 0x1bc39e812d00da)) (q (w 0xa6c3ed83cb0fe2 0x522019c2c5017a 0x3f419f41038206 0x97c037873d00da) (w 0xa6e09680bd0796 0xd5c25784ad17e5 0x1db424882090516 0xcc14d87e70812)))))) (q (q (q (q (q (w 0x2ac41028a488413 0x816187828116ee 0xa6e05e84810795 0xafe30b865b1751) (w 0x8141e2829b0bf1 0xcc1e5825f00da 0x8243ed812d017a 0xf12102c06f0e7a)) (q (w 0x1fe214dc0c11492 0x11ac1e68513100a 0x1f2c05d858d1056 0x184442583ff04be) (w 0x185436a860f1036 0x91a05dc06d0242 0x5ac05d42c586f6 0xf2c187812d0536))) (q (q (w 0x1bc39e80bd0066 0x8243ed82050fce 0xf2c12f80b88067 0x1bc39e812d017a) (w 0x2162019c03301ea 0x155421c406f96e2 0x2ee01988028173 0x107c20084030665)) (q (w 0xa0415940bd8846 0x8163368a16825b 0x14dc1a285a50c39 0x204c36886730696) (w 0x22941d086b90de2 0x327433442098d76 0xc260e783088537 0x1b5a19fc0e30261)))) (q (q (q (w 0x2d1442a43c584be 0x207c488882d0a8a 0x1b44367830105fa 0xffc2d089d71172) (w 0xbf45bc85a48797 0xe142e44439859a 0x1adc36a8c890aea 0x1bd437786f10c6e)) (q (w 0x168429b89010332 0x11ae4bb8798870b 0x1e6401186d70e4d 0x97c3c680930f1e) (w 0x3f405a447188d6 0x2a740118726816b 0x14dc2ba86d311a6 0x1d64370448188d6))) (q (q (w 0xdc0418085045a 0x17b40a681530c86 0xe4c16482cd05aa 0x7c062847518d6) (w 0x1ad41d08ac90182 0x212c409881f0c0e 0x14dc3c487950e8a 0x2a3420e401f88d6)) (q (w 0x1aec10488a5059a 0x14441a884d109be 0xd8c02185530472 0x172434489d7037e) (w 0x19b4368819f1316 0x1b412f85370c5e 0x3140bb801e818b 0xfd438680230e4e))))) (q (q (q (q (w 0x1a3424083f307e2 0x11ac26d87890f2a 0x1e4c3cc847104be 0x7c0158786803f) (w 0x15640e184fe803f 0xf442368676818b 0x7640f488710f56 0xe1454b88e9187a)) (q (w 0x14dc3c487950b42 0x97c235801f09f2 0x11ac29b82e90622 0xac3c3825f003e) (w 0x150c23c83a4803f 0x67e1ac842c829b 0x1e4c3e686bf0f21 0x25dc2cd8bf90a32))) (q (q (w 0x72104c02b0f0e 0x11cc32b8631129a 0x1dbc00f825f0636 0xac3c387890412) (w 0x1e1c0b5845712ee 0x1a4340401d8056 0x2a440df81951356 0x1b4469863103c2)) (q (w 0x74620878c80d3 0xac3c380230e4e 0xac50d401d92ee 0x25e43c3401d803a) (w 0x195c5d441e18056 0x1dbc12f81e100d2 0x8c393802b0f0e 0x743c78451173e)))) (q (q (q (w 0x276c48588f480d3 0x2a320f0c7910b42 0x311c64f880b0956 0x19ac40f882d1202) (w 0x26ec1b1892d0cda 0x1e243ca83ef122e 0x78418185370b42 0x1a43c88cc30e1a)) (q (w 0x24c3c680230e4e 0x25dc00e878f08a2 0x248a104c02b0f0e 0x207c1e189670182) (w 0x2fe4474422d8f22 0x21c11686fb0bb2 0x824263849f0422 0x78423a81770606))) (q (q (w 0x7c661876f0e1a 0xac3c380690f22 0x168422880230e4e 0x1e3c049878d12ee) (w 0x2c242a2401d803a 0x1e6200fc2d504ae 0x3f421b401d803a 0xdd42578bfe8047)) (q (w 0x56c25587388057 0x14fc4e94069894a 0x1461f480508127 0x10aa0f0c9250039) (w 0x327c439420986c2 0x84640585d507ae 0x6e10c801b076d 0x72116c3730081)))))))) (q (q (q (q (q (q (w 0x36c020423985ce 0x25fc21640db81da 0x10212bc4750b6e 0xd6608882e7821e) (w 0xd8602480470569 0x29ba1c2cadb0039 0x239421143a18b42 0x263c63d87b2876f)) (q (w 0xf460bd872e8787 0x2fc21ebc81509f5 0x140c1eb442b8aa2 0x135c0e78b9f17ea) (w 0x1416244378a26 0x236c11281b9072a 0x144c26b8b530d02 0x8962f18b608373))) (q (q (w 0xb162ee84510999 0x2ba2235c45113ed 0x11c624f846d82d6 0x52a240c57b1631) (w 0x1c5b084c30972 0xd7c1cd802f0967 0x31340dc8395073e 0x74c284800908ae)) (q (w 0x27dc26b85130a16 0x2c5c1cd84b28973 0x135c1238395073e 0x240dc802f0a26) (w 0xf0421544b388ae 0x12cc4e881fd17e2 0x2428984d70372 0x6e623589f70972)))) (q (q (q (w 0x19b40c98c110711 0x1de403686010c5e 0x1c5dd81508327 0xe6c1af84970e92) (w 0xbc0c982c90eba 0xa7a017c7cf0686 0x59c44884971246 0xc40f18acd0c5e)) (q (w 0x1a04277819517c6 0x1f3c066806d005e 0x1de4398825f08ae 0x117400185dd0f46) (w 0x135c23589f70372 0x894004801d0a26 0xc616983fa805f 0xf5a017c437005d))) (q (q (w 0xad42c6879f0876 0x145c2cd81cf055e 0x17f41f5819082a3 0x92c4e8879f0b16) (w 0x1f720c8c51702a2 0x206c41686a11642 0x64e308860f1026 0x22520dccc410fb9)) (q (w 0x2252112c34b07fe 0x149c2fd847906a2 0x6e4031834b044a 0x1e8a0c9c1930232) (w 0x64a0dcc7a90d46 0x1a8c398419382d6 0xdc0dc81930e6e 0x30405981950682))))) (q (q (q (q (w 0x9433781ab0546 0x2a9c07a84d10792 0x8742ee803308ae 0x6440e7800f0642) (w 0x17f44e8879f0b1a 0x166c0a885530496 0x9628b802f0b2e 0x11c04f80b711dd)) (q (w 0x4a44d381bd0c76 0x8740e78321135a 0x166c2618151001e 0x163455385170b2e) (w 0x6e60dc87a08327 0x27443cf80250325 0x145c01781510496 0xc8c05440258322))) (q (q (w 0x6aa0c8c9a70446 0x64410581bd057a 0x11c03e88ef0166 0x9461081f103ee) (w 0x2c3c2cb81cf001e 0x163455385fd07da 0x54412589d10f3e 0x2592012c517005e)) (q (w 0x7dc4778129005a 0x48c09281090612 0x2a9c01283190fea 0x2c3c1f6879f0b1a) (w 0x3c12585fd13a2 0x54428b859b039e 0xb40528128804b 0x49458a830903ee)))) (q (q (q (w 0x3c18c87f50246 0x27c05b402d839e 0x22340de863b0142 0x44c09489a70166) (w 0x145c2cb8321135a 0x544007821d039e 0xdec1ee83e9005a 0x166c0a880550876)) (q (w 0x26cc3e7407d8a2e 0x136410f409f8fba 0xe0c10481b9013e 0xa3405488ed028e) (w 0x6f415284c30592 0x654059819107c2 0x30840f8832b067a 0x73c007802d00fa))) (q (q (w 0x3d42c581510b2e 0xdec1f483dd072a 0x15428b859b0876 0x225c2858c011042) (w 0x145c01781cf004a 0xb65d78aa8804b 0x1f613088df1261 0x270444180c104ad)) (q (w 0x133a04fc19d1026 0x11d41e340a187f2 0x2960908a730c22 0x1b8a013c0e9004d) (w 0x12f425f8a131482 0x2d34532803508ea 0x14dc47189390e9e 0x3bc52685990502)))))) (q (q (q (q (w 0x3c2cc859b004e 0x166c013872504be 0x9c394800f0b32 0xbc2cc8a4d0b36) (w 0x1ca2013c025001e 0x2ce4d185e30852 0x2de22d8b410261 0x3043df803710d5)) (q (w 0x2f7c385817d016e 0x1bc42ff86d50f86 0x1dfc3928aa90dea 0x740598b8105a6) (w 0xf94012800f004e 0x2afc14c40278a6e 0x1bd437785ff0d6e 0x2ce29b8aa90696))) (q (q (w 0x229435c86f31591 0xb4c05940b78d16 0x1c2c1a58a948167 0x4c451f805900ea) (w 0x2cc060817317ba 0xf440128b810e4a 0x6542914059804e 0xf44059c8e3054a)) (q (w 0x102091c01d0502 0x39406a81a91446 0x1c8436f41298502 0x317a094c1290e62) (w 0x53405b855d08ee 0x10e41e585d30e36 0x97c1a584990b42 0x14dc1f287250e6e)))) (q (q (q (w 0x354172414787fe 0x304094814701ca 0x16400e82810246 0x9c1e88025005e) (w 0x35451186ae80b3 0x293409186f901ca 0x1262091c28d0502 0x2a12094c77118de)) (q (w 0x126437d80b70592 0x178c1ff834b0452 0x2de29b812902fe 0x1dc447d89d50e1d) (w 0x4140208075149a 0x5cc0988b4b0256 0x48c00e80b70182 0x9401783d10a6e))) (q (q (w 0x1c1205bc02700b2 0xd2c0bc826b13aa 0x2dc39287290bc6 0x16429b8025001e) (w 0x7b2013c02707a2 0x27d4097833117b6 0x1ca43d1810d02e6 0x293402c8027001e)) (q (w 0x27d41988040804f 0x2e6a02cc1731446 0x30413d85ef18ee 0x1c6c523812b00b2) (w 0xb4c3f584f90b42 0x2cc17307fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139537711398584407),(4,15504023733),(5,119860593524869),(7,163),(8,119860593524871),(9,1139528367697231896),(10,119860593524883),(11,761166616981053492),(13,1207024627612819469),(14,1474612),(15,37783433323410446352719904),(17,1540282755446259737),(18,16711999657),(19,9187518998976924524568),(20,972894628373274772),(21,127008023109785),(22,563005484597518396),(23,16711999717),(24,562997786539630617),(25,16913473660),(26,990910679572848773),(28,515041393876433066745964642444),(29,99143944944950097314693188),(30,10551960982613844508679),(31,1261029338288168967),(32,9798992004),(39,16979255381),(40,15436669071),(41,972869339471618183),(44,22747195277406017842817948586656216757015199260720),(45,8781690636507039613100),(52,5679337161025920723973342289535001),(53,111233277801860082050605073),(55,30528513261094473681895444),(62,3984857030433857282065),(69,13758570629),(70,139103724535895),(73,1657393387718156329),(79,8458299659199629918006480336232489),(80,9445723876418326364305),(82,42540427780243015090040092231427325960),(83,1139510221728694296),(88,37782400143611083771740192),(89,6678523076788779524181),(90,26296534923586286569857032),(92,3800484179034778181657),(93,2064508),(94,102762605791365006471888902),(95,7748474768760792842387),(98,1612345298024521769),(101,10330559509787341668357),(104,2535563671855190409825249164050436),(109,14295408774),(115,8117540287059971874949),(128,1788117074863382532),(129,6652877963395630028434681800736772),(143,121510330744965),(150,12148064406),(154,214020291254243630300654520572190951057102654224277510),(156,1126021967399051411),(157,136349642924065),(158,1139547061073059940),(159,13134644787066249322537),(161,16980426854),(164,99143871148965503038455812),(165,8117549265121833009292),(177,1540282755446358023),(178,180877045629008),(189,136903425990740),(193,1153060607592603709),(194,563006582632710192),(195,2072769),(196,139102651064468),(197,16712007895),(198,1139528367697362984),(199,105562780344361),(207,8117540287063461625989),(210,972870438513442961),(211,10773348923201055662084),(212,84122774044758),(218,1031430430359199906),(219,1031427680908771462),(221,1026915284316102788),(227,1324083581899038726),(228,14094924821460748320806),(232,139104865665236),(234,1035923583082487942),(236,563006585048907817),(237,886464203846024866999950450725),(239,4612149924927296208937),(240,869298643609600052),(242,1531279404348096532),(244,14056914439506230026281),(253,1806001728584532012),(256,6912983127),(257,1573027),(258,228702982119432),(259,15385039467769401614361),(261,102266259734690),(263,1387137825576951828),(264,63473172402019598830568598410757619756),(266,139102718173331),(269,1031448572636569773),(270,105016045478050),(272,69219342092158518741434516),(275,1044962122311327879),(276,126035128867287809649164341),(278,69823436044574056038678660),(281,1026940575633997924),(282,1612345298225864751),(284,12953559092),(285,210015110283311),(286,8449599695888791535749),(288,62871743399174749788635270),(289,1044962122512343215),(291,1044962122311254214),(292,7047444454062500708488),(309,1153027618351874193),(312,122113314174702019548717088),(315,102816216842384),(316,1040437628338716822),(321,37782953658532082238308398),(323,454910295165706265),(325,9187478468785342161058),(329,1842030526073356337),(331,4612149944718371233828),(333,2069018730951779147328130038013958),(336,1121518367436087458),(340,15385147559110341468186),(342,197370525311070),(347,995412629463040040),(349,210013029638203),(351,154485746171929),(352,495443792129032224),(353,12147925126),(354,139104932815063),(355,1711436586065240109),(364,127008022872199),(365,106115557081250),(366,139104932782273),(367,175926222856217),(368,65289927305010853933555862),(369,14906410421716555046944),(371,118207634522244),(372,486445391383396400),(374,9335034403677772824780),(375,4612140932570844307476),(376,1441255788969795616),(377,1139547610292068540),(379,1842008532686258180),(381,125906229338245),(383,28412155116929533650141204),(392,1616860992615784513),(393,3800421128089903693856),(399,88866378125544097398915097),(403,1035947775090065607),(407,2535576055185145854442073225543724),(408,136899466543251),(409,32039855016569794759639046),(411,881516675039932465394288345092),(412,139102651064453),(413,120411020517511),(415,972894628239057032),(418,1711554783766814797),(423,732949363068061302342146899973),(426,8458398706495535794414775813185561),(428,14429642884),(429,139104932765844),(432,12751806599),(441,8523368657784918950023),(444,77380587557302186171629781),(445,117661570228358),(446,126457663250566),(450,14295769140),(456,191323345494095),(457,15053020595190753755202),(459,9445872495206700556372),(462,972895727750684807),(464,563009331411722265),(465,520012603617721477036034394184955246100524),(466,37783433354955438108090450),(467,562997787881881622),(469,4575269962973801226306),(473,1657385141381210181),(475,1481734860644581396),(476,9261301474976778084557),(477,1035946675980648595),(478,9445872501803837989073),(479,8117526774611486359576),(481,122113314174702018944639008),(482,562997786539532313),(486,13577362136837067915312),(487,202317387915312),(488,136903425425432),(489,140750441848994),(490,27716673615),(492,563006582968270886),(493,128452427041132916653998094),(495,188022595969049),(497,7637744768020833730696),(498,548888),(499,981897982155833478),(515,1540282755445891091),(519,633894217003382030520273739876),(521,10957789352236864012308),(522,32946955232168386186657838),(532,118761551315097),(537,15238051027663786270742),(538,188022327492615),(540,563009331411771440),(542,8486470663838111170694),(543,14966907031),(551,15385147566807593812028),(562,37783433354955438108090436),(564,1891562427138105370),(566,495447640419729433),(567,5839118344),(568,1004363194405617689),(569,4612149924927296110624),(574,32039965719555534293139522),(576,14020088505350670950451),(577,120960776315027),(580,3800421139085556629524),(581,986407079945846932),(593,16980582613),(600,9150657044280147460294),(605,9445705861470195286161),(608,222108194734179),(613,8117540288163107569809),(618,218259904036963),(620,562997787881906198),(622,7707850503865366739109016880250917),(625,127008962322582),(627,136903627808901),(629,9187347831404758884453),(640,14295793817),(653,1116985623434682453),(655,12101528030948404568089),(659,876630),(661,102770058275970783923052564),(662,563006582632611872),(663,196819494412375),(664,1153027620231037090),(672,980559736200540834082450784297),(675,307042076661112988414421516332),(679,130307430383788),(687,33551491928950896100589612),(688,210013633888321),(696,111232096363470263503101960),(705,1878068121400131634),(706,14094443003379419758654),(708,1603340847884836949),(713,7121298993149788831904),(718,1121522766354849833),(721,126035128804232467466305562),(726,6896328783197754171519024765239302),(735,14647097636781151133702),(736,14020088505352482988085),(742,1153060608130064552),(744,1896075923175292966),(745,563005484933226578),(747,4058707078565901877289),(749,16980123810),(751,1787965337627672585),(756,3481897),(757,1751958533056086060),(758,1787965337157812228),(759,4612100396326377136148),(760,1823994134176776196),(762,1121522766355038376),(763,15385147558008749203476),(767,3547445),(770,3318029),(771,1878069770868924436),(772,3481873),(773,3514641),(774,92368640942129),(777,1153060608667197628),(779,3514649),(780,3547417),(781,972870438513459345),(783,3547423),(785,3252517),(788,3252519),(789,7895895594564756512854),(792,3449129),(793,14508622630532926236950536),(795,3547433),(796,1769972931565568044),(798,1783483730447679532),(799,37480611536681379444654146),(800,1819512527466643500),(801,1842030525603495980),(803,463926293265170497),(804,1031445275444158597),(805,32040334654437557770166290),(806,8117526762517664243845),(808,972895731106570375),(814,3547457),(816,843863),(817,3318085),(819,3252551),(824,3481929),(825,3514697),(827,14942340130748496445506),(828,14610298737421724516418),(830,124826092304153396034289690),(831,136349105725449),(833,14430150837),(835,136354073288849),(836,1477219165248233497),(840,61147003097276738521830034948630118444),(842,3449175),(844,3514711),(846,3318109),(847,210014103412795),(852,756685010740740136),(853,1026900988382969956),(859,3449189),(860,3481957),(863,563006585048711233),(865,3449191),(866,3481959),(869,1261054627055607827),(874,3481969),(875,562997786539589657),(878,1860053722890649650),(879,815235105438089240),(882,127006345101462),(883,5608413749481610649624),(885,209464347951152),(886,1032519373351505834276999733268),(891,3137845),(899,180326148710470),(904,15385039458423552778281),(909,5839118384),(912,9187505487632045244551),(918,51177427936563469212387987540404125700),(927,14021056788617746849869),(929,8043721780620946448424),(931,83572547723273),(933,51177427936563469212387987541813526534),(934,1121521665903853652),(935,8412530547011919970441),(936,228706807898177),(937,10330933365181262250004),(938,11363649242107861958661),(941,3468280652822080651284),(942,1153060606586691772),(943,169882734673982),(944,1540287703248216083),(945,136354073264332),(946,202315508867120),(947,3726683702385613021204),(949,1265563178176782358),(954,136349710737540),(960,1477224662806372377),(965,563005482785480745),(971,1441187619047702569),(992,1261043631469527057),(993,1657393389127606289),(994,3800484193329906098198),(996,136349240836228),(1003,15089828501747556081668),(1009,1711436585125765173),(1014,517249969098023311461261407400700556984364),(1022,210013633830977),(1024,210015110357086),(1027,262463238002884740209696759812),(1028,12752167062),(1029,210015110283326),(1030,1540282755446382614),(1031,15385071001762416197637),(1032,210013029818430),(1033,3416421),(1035,9335183030162325938380),(1036,106115020243097),(1037,3383639),(1038,8560329707621182726294),(1039,3416445),(1041,210014909030462),(1042,122105418914195276265070624),(1043,1787965337627713540),(1044,11806479192865823432745),(1045,1531274456680013844),(1046,3383679),(1047,3137917),(1048,563000536795193404),(1050,4612235518062315143248),(1052,141303955292224),(1054,3121473),(1055,977373488384475176),(1057,176479804309566),(1058,3121461),(1059,114861087508179586625798212),(1061,3416405),(1062,1049444273005002792),(1064,19647332235247982129446932),(1065,118761551708181),(1066,210015110414430),(1067,3449173),(1069,945889561695021247652740915262),(1070,1121512865716142144),(1071,210015110414398),(1073,562997786539589664),(1074,4501500985682430394400),(1075,563006585048629286),(1076,8191345279406278123665),(1078,210563859578960),(1079,972894630453649558),(1081,262470492037476332793191841836),(1082,139104932921557),(1084,117110606307475),(1086,12751913107),(1088,1153060609606779061),(1089,15385071001762416369684),(1090,2150190453584585897409895756611588),(1092,210013633888318),(1093,563005483121025049),(1094,12617949332),(1095,105015844151461),(1096,3416373),(1101,16980287669),(1103,4058707070319363227680),(1104,126035018141776923609833493),(1105,30527775292244086355132436),(1106,3514709),(1107,227056064118822),(1108,120411020517526),(1109,3383655),(1110,2941285),(1112,33249444991014926211686420),(1113,1531270607113969684),(1114,563010432869728304),(1115,495447641426477104),(1119,37783433282875301464145940),(1120,208915598639164),(1121,228705666990128),(1122,18135842865286575351300104),(1125,32947139713126520442175554),(1126,126457864577158),(1127,1720571877149687870),(1129,3449161),(1130,1139547610224976085),(1131,8560329705974331154566),(1132,127558852403350),(1133,9298203974172413624516),(1134,17181909145),(1136,114861087508179586625536036),(1137,12148048020),(1139,8276169015705129729179693307510850),(1141,1387141674538803220),(1142,16980025491),(1144,1387141674135879699),(1145,16980025477),(1146,208915598712924),(1147,1531278304836354068),(1148,13134568224770857803817),(1149,1026926273861558336),(1150,37783433354935644885319712),(1151,99517144924293),(1152,1711436586065338413),(1153,1477224662940590105),(1154,176480005709886),(1155,1044962118283944035),(1158,114860497212360430753120276),(1159,4612100396326712680473),(1161,562997787680620609),(1162,12617949348),(1164,274854728576330451827911147564),(1165,262462633281657466569179332624),(1167,475423382946137693177195593753),(1168,37783433354950489835978772),(1171,12953493652),(1172,12147916837),(1173,103915996954786),(1175,1540287703248683030),(1176,1333088032106160145),(1177,15384967400829044949012),(1179,103366241173637),(1181,195719848419405),(1182,2695449),(1183,250089580561107947760893739028),(1185,92368640614409),(1187,27808430103891370167156756),(1188,1031444175731146949),(1190,3449113),(1191,1445673074249859080),(1193,19647332181193240051105812),(1196,10920927384338228887577),(1197,7674638263316085088398),(1198,968354193227153473),(1199,1261030437799796756),(1203,1711436586065633340),(1204,1711436586065633372),(1205,122060220833942),(1206,3023169),(1209,563009333962194992),(1210,549498534475718697),(1213,990910679572062229),(1214,972895731307806868),(1216,1441240395807178812),(1217,139102448681024),(1218,5192923325413826753183028059021461),(1219,108207052182773762571952211),(1220,77380587498748243787415740),(1221,1333091880732508185),(1222,227057540587607),(1224,188023401275417),(1225,1612349146651058246),(1227,17181909207),(1228,10921157117948614484004),(1229,180324604715016),(1230,210014909030494),(1231,14056914439506230026321),(1232,1035920279580893224),(1233,17181909205),(1234,16711852225),(1236,1044962122512515238),(1239,187472101801992),(1240,16711868609),(1241,563005484463259684),(1242,1477224662806241285),(1245,120411020517574),(1247,136353871487108),(1249,1544761063218905096),(1252,1441187618913198097),(1253,1040450275608535175),(1254,10330469437794794242065),(1258,59378191638545),(1259,1657393389731881008),(1260,1612345298024652847),(1262,881490688558545325553915420740),(1263,7969808689242353901701),(1265,24025817155),(1266,1153027619291414688),(1267,202317388111920),(1268,990895282853150747),(1270,1153041915627364512),(1271,391851654850617369),(1273,14429765779),(1274,972865490711134341),(1276,1153027619425738912),(1277,136350783955029),(1278,841876607301413200737071677508),(1279,127006345150639),(1280,4058770141607484588068),(1281,9445602263832338890897),(1283,463918594737381401),(1285,1035945576267300947),(1286,7707625171273088210691284502265902),(1287,8412706195644597207193),(1288,4612149944718908203025),(1289,563009333223882800),(1290,8560320698771720708229),(1292,959372833770864776),(1295,1031441424804364421),(1297,127005539614855),(1300,1031423832416747653),(1302,12148138134),(1303,869299194305052817),(1304,463909247747497992),(1305,1612349146651205670),(1310,10330559516385485201430),(1313,2535563670042060196053857889386549),(1316,105565264199828),(1317,684626311486185496),(1318,16711876801),(1319,954842291477291049),(1321,1026899886588960809),(1322,12752167047),(1323,4058747620860099018790),(1324,195720251220053),(1326,210015110225985),(1327,209461327659033),(1329,210015110225982),(1330,125355601207437),(1332,14094852772111974023247),(1334,6493974569610130817105),(1337,27808430103891370167140360),(1338,126037453485803870320500804),(1339,15384967400829514850324),(1340,1333157302144147492),(1341,1026924081684324520),(1342,5679589725277450111145773069705236),(1344,1139540462862303411),(1345,1441187618913329184),(1347,1261060126694121492),(1348,3023129),(1350,2535563671855448907461402672087084),(1351,196823789396069),(1352,1333091880732491801),(1353,990910679573217461),(1355,196819494412358),(1356,1265571975679049776),(1359,25636356155),(1360,1720577375983206447),(1364,208915598712892),(1365,105562780213273),(1369,139102651064516),(1376,89471357796387604540751878),(1382,14508622630536774728974344),(1385,210014103388219),(1391,9150584978438899777668),(1392,1724914395572043808),(1393,4501428928088392564768),(1395,9335115471767049961634),(1403,8560320698774942154901),(1404,116010624778388),(1406,8412580093755989074088),(1407,68916815471344631917691028),(1408,1121517267924459668),(1413,999917878962077831),(1414,959366238379032738),(1416,1477237308465479748),(1418,896314193254432900),(1426,563009333962178640),(1427,16980582616),(1428,16980582553),(1431,564565946586915683115679817876),(1432,972895727750684820),(1434,8486475169637499846793),(1435,972875386315767943),(1437,12147933332),(1438,999917878962176153),(1443,196819494387791),(1445,972865490711117959),(1446,8412530547011919970436),(1448,756688860038086696),(1450,972895731307823239),(1454,7010564481112278597672),(1455,12544200348022960726041),(1457,56826646987983072070380302455355416580),(1459,549498535080083536),(1461,140754200338601),(1462,180324470562833),(1466,15369412781),(1467,125906229543045),(1472,563005483121025065),(1474,990910679573217413),(1476,999920078052524177),(1480,175926223011865),(1481,972895731106570390),(1484,7859069662060277170216),(1485,36875853429412795251048468),(1487,136904567357609),(1489,119311306506264),(1492,175926222913561),(1493,999917878962176135),(1497,4058770140507771895876),(1499,118757524668552),(1500,484580037223544979833145699940831188074540),(1506,202317522018321),(1508,2695489),(1509,1657385141381111849),(1510,12876304794493026664514),(1511,1121517267924459673),(1517,972895727280791687),(1519,202317387800623),(1524,1612345298024448007),(1526,16040706225),(1530,127008962560169),(1531,14295670948),(1533,981897982155882520),(1535,122060220711065),(1539,563006584109310017),(1540,210021687181415),(1545,32038674249289998237229062),(1546,16980582615),(1550,122060287959187),(1554,732892543554561932770951626758),(1555,188022327492633),(1557,140754468831420),(1559,10920927384338698674184),(1564,210015110357054),(1566,563006585048645680),(1567,16711688345),(1568,562997787881906201),(1569,16980025497),(1570,1873511190358032392),(1576,999917878961815702),(1579,1603336999258267693),(1580,106114818867350),(1584,1711436585126027349),(1586,202317387915335),(1587,11363487112520941248532),(1588,1783483730447704105),(1589,119688268305299409180672066),(1592,1477228511097069575),(1593,1387163115082653716),(1597,14905446628856040955950),(1599,981897982156013608),(1601,1603338098971279396),(1604,1603350193599184932),(1605,562997787680579609),(1606,125906699329705),(1609,106115691282594),(1613,6936846556150277352345194207944727),(1615,210014908694575),(1626,1044962122310992038),(1631,680112269048848449),(1634,1878091761571389541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c0978bdb0d55 0x22a411981730662 0x1f72015c02b021a 0xae12f802b00b2) (w 0x2cba02cc00f0851 0x74140817301c2 0x1e9402c83d10056 0x9c399877b149a)) (q (w 0x9e1f28025005e 0x24a2015c5e307a5 0x204c3038c890182 0x6644d940598696) (w 0x1c6c21c887305aa 0x11dc02c86d117be 0x1ca412f85d308f2 0x1cdc1f2800f0056))) (q (q (w 0x22e1ff85370e4a 0x18dc3a38a4b185d 0x1af42f1817904d6 0x745c088f90e52) (w 0x14dc392800f0116 0xf4439987310696 0x9c22b845d08a2 0xa62013c025005e)) (q (w 0xdcc3ee408b8902 0x253408b80f501fa 0x3040b58a830cae 0x120c5c284270082) (w 0xb4c036849108ae 0x2d60b580b4816f 0x1b405b84090fba 0x253c54140b785a6)))) (q (q (q (w 0x334169806d02d6 0x222c3bd80b70fa2 0x157425488b6816f 0xca410682f90c82) (w 0x9f44fc82db0416 0x19dc26a8b9b04f6 0x1ee41ff871b18d6 0x9ac38b83f50fd6)) (q (w 0x17bc23b84790b42 0x45c4d887dc822f 0x268c3e8817909f2 0x2442d641178bc6) (w 0x1b5404d8575011e 0x184430a884b0c12 0x33408b81690242 0x1d1c13b87d107ea))) (q (q (w 0x27944d18a530e2e 0x1e942f1817904d6 0x45400787b90ef6 0x181c461408f816e) (w 0x280c126870b07ea 0x1dc42f1817913ca 0x2dc00782c9050e 0xbc012808f0a6e)) (q (w 0x812048c027019a 0x1c2c103834b1286 0x1dc42f1817904d6 0x2dc00780910f16) (w 0x9c0178025011e 0xdc0368c248123 0x24c4387864d0082 0xb24167809f0c5e))))) (q (q (q (q (w 0x67429b84f90f16 0x115c24187a9011e 0x2dc04887a10922 0x26e0178025004e) (w 0x204c441897b11f1 0x5dc38789310c5e 0x1e8422b84910136 0x6740488537016e)) (q (w 0xbc0128027011e 0x1c4c1fa807c8137 0x178c0bc826b1346 0x14dc007819d0136) (w 0xbc0128027011e 0x26943bb408f8122 0x2dc048808f0ee2 0x23e0138025005e))) (q (q (w 0x124407780351699 0xd6140845717ee 0x1de2048c2810165 0x2d7439082f914c6) (w 0xa0404880eb0586 0x1bec01a87770ef6 0xd43bd877700b2 0x1e944d987a08123)) (q (w 0x26640bb82488137 0x26c3cb86570c62 0xb2449589ff05f2 0xa943a7819514ca) (w 0x3c015828111c6 0x9243a9409b806a 0x3040a081451256 0x26640bb80a2813f)))) (q (q (q (w 0x29ec0ca8a65111e 0x18c44a6809f122a 0x45400787970cae 0xb2457e409f85f2) (w 0x2954007802b013e 0x164622409f8586 0x27c3d287a100da 0x288c02680f5008e)) (q (w 0x24404d80c10586 0x74140802b006a 0x94007802f011e 0x30ba013c027022a) (w 0x125c12f86ed0c5e 0x177403682870f42 0x1f4302801a8057 0xfd44e4809d0786))) (q (q (w 0x1c4c305865902de 0x30bc1cb86350bd2 0x1f3c12f806d08a2 0x67401580cd0f42) (w 0xc00e85dd030e 0x103c38b401b9652 0xafc09089cd02ce 0x97c0368451058a)) (q (w 0x1f443d287dd019a 0x17740c3801b092e 0x6e5948003003a 0x12ec26783f918fd) (w 0x18443e0870b02ee 0x1144162834b06aa 0x1dc40c68497019a 0x61c00d877b0eee)))))) (q (q (q (q (q (w 0x2fea00dc01d0bba 0x5dc25d84cf07f2 0x1c440c184e48057 0xac4cc862f1026) (w 0xb140ce834b092e 0x1ccc39483d108a2 0x149c00d80130e4a 0x94017801d0006)) (q (w 0xcc2ee81871652 0x9401785cd004e 0x128c01380330bba 0x27fa00dc0270066) (w 0xd6411640258616 0xbe24d8b00804f 0x1f9a01ac0a70039 0x10203ec7a31702))) (q (q (w 0x4c45a5810500ea 0x15f403740758256 0x1bc4554408f8ece 0x204c40f88e08123) (w 0x5ac3ad409b8a6e 0xd2c0ce808e813f 0x29e39f8872811f 0x14dc409881f108d)) (q (w 0x102422684248167 0x2c08f819e816f 0x47e16387ec822f 0x2cc30384190451) (w 0x16dc4ea40b38a6e 0x4a662b8bb88247 0x51624783bd099d 0x4400a895d05d9)))) (q (q (q (w 0x2e249848f0016 0x16841a5853708c9 0x536205848a828f 0x14dc22784dd0135) (w 0x38400e409b903e 0x546117831481c3 0xf9a0a5c49d0295 0x282008c0150022)) (q (w 0x12ec008401582ee 0x560bb801513da 0xe1a050c3f91711 0x1b4433683f118ca) (w 0x60e22887a282df 0xa0a0c6c92b0039 0xb2c42841918ab6 0x5261b681488327))) (q (q (w 0x20040cfc82f1551 0x15d41d6855e8357 0x1a7c60941b98ade 0xc0c4828b90837b) (w 0x16520fbc2d303db 0x2a3447a42058bba 0x6845004209903e 0x1df2105c25b0a76)) (q (w 0x1dc2106c01b0cc2 0x1c043fe421f82d6 0x6c3be89910d32 0x1c0c36488ce8447) (w 0x8b64a48424844b 0x19843bc4233856e 0x92600d877d1362 0x92e2be8b470179))))) (q (q (q (q (w 0x47212bc9370039 0x72064c0630192 0x12c4664277924e 0x144042895b0146) (w 0x1460768b988097 0x131c051c14d0e85 0x1244071883f06ae 0x5ac38587250a02)) (q (w 0x5363bb816702da 0x72077c0ef0039 0xb4c077427b8d06 0x6c3be42a38ee2) (w 0x10f215bc5e50aaa 0x2cf4628844700ae 0x202400e4057821a 0xa16142801c857b))) (q (q (w 0x155445a849f00ad 0x14b202bc01b0efa 0x1bd448642cb82da 0xa9c00e42e58d1e) (w 0xa96152801c854f 0x72074c0e90039 0xa3407942ab8556 0x3ae075801c81e7)) (q (w 0x7206cc0d90039 0x37400e40d581aa 0x396072801c81bb 0x72078c0f10039) (w 0xa0400e41af835e 0x6c60d8801c8503 0x72176c2f50039 0x245400e42f59102)))) (q (q (q (w 0xc2e146891e8613 0x7218ac8f30039 0x27f400e431991c6 0xc8e524801c8643) (w 0x72194ca2d0039 0x28a400e432b93be 0xcf653a801c8663 0x721a0c88d0039)) (q (w 0x295400e4351961a 0xd7e5ba801c86af 0x721b9cb770039 0x310c00e42fb85f6) (w 0xe1e507801c8707 0x721c4cb3b0039 0x1b7c00e43979032 0xef6646801c8737))) (q (q (w 0x721e0c89b0039 0xa3404643c391da 0xe1468002811b 0x72146c8790039) (w 0xb0c00e41b5836a 0x6de0db801c8587 0x721e3ca1f0039 0x4b400e40098012)) (q (w 0xf2e57c801c825b 0x721e9c8ff0039 0x2a4c00e405980b2 0xd4c4598754803b) (w 0x1f6400d87d286a7 0xbac10d832487af 0x235a10dc4d704f2 0x135c2718bf500aa))))))) (q (q (q (q (q (q (w 0x65c14f42798a2a 0x1a60348c3885d7 0xc9613183f5116d 0xacc02981eb03a9) (w 0x30fc3f24053825e 0xc0c13180b083d7 0x112c204822c8163 0xa622c8028845b)) (q (w 0x68616b81a1052d 0x22e448881f0115 0x252214bc04f0175 0x112c5598b931152) (w 0x17c4e143dd8812 0x13542f88c69086a 0xa5414885830982 0xa4640f85bd059e))) (q (q (w 0x298c07a82f90435 0xa4434986fb101a 0x136c1ff841d0686 0xa5c2d084a90402) (w 0x150210dc0c7019e 0x1bec0808a69153e 0xa4625486930da2 0x58c218836501a1)) (q (w 0x21542ad80d082c7 0x1a64338870118e2 0x86c20d81630d2e 0xa5c1ff80cf018e) (w 0x8ec48c40c78952 0x3462548855153e 0x1bf434a8c9b1019 0xa4440f82c701a2)))) (q (q (q (w 0x108423c8477069a 0x12a41ff80c71056 0x2832063c2970b42 0xb1c0ae8a8d08d2) (w 0x20345318a9f0476 0x206c41683d50de6 0x31c34288a510ae 0x16843fb82790f06)) (q (w 0xa5c21784a90402 0x4543b487c70ff6 0x19843fb40c782fe 0x31e063800901a3) (w 0x146c2e98475070d 0x1fbc3fd829707fe 0x23c63885be82bb 0x5bc3c1866d18d6))) (q (q (w 0x14dc28d8229074a 0x1fbc1a5815d0b42 0x1fec14b83ff018e 0x1dac51e408f8f8e) (w 0x146c07e84a90f06 0x31e047873b0ff6 0x11dc30880cb0521 0xa5c1ff85d300b2)) (q (w 0x1e0c07e87c70ff6 0x23c39d80c713f6 0x47406082768197 0x1fdc497869b0c32) (w 0x1b406587ef0012 0x3f406389fb0f06 0x23e1ff808f0e76 0x1fc1fc80890071))))) (q (q (q (q (w 0x2e4c04b82e10ec6 0x5fc22988a9025e 0x7fc0fe84110ed2 0x4343e4828918b2) (w 0x5c4229839c8073 0x114c4fa40398072 0xe60b88039021a 0x1fe448884b0a55)) (q (w 0xe604780390fc9 0x1f7a044c0e90681 0x2ca43f3801b0596 0x1e8a047c77904ba) (w 0x1c54047809783d6 0x23e00380790c56 0x1b441a5809b0f9d 0x69438a87c31422))) (q (q (w 0x31e22e8bb68137 0xb241698c2b0fcd 0x23c06f80c68197 0x1de4594807c811f) (w 0x1c5203ec30f0fba 0x22c36887c30c36 0xb4c29b809b0182 0x1f7c59481a90fce)) (q (w 0x1f4047845d0036 0x2a3a03ec7e50fba 0xa043f382b30622 0x1f7c03e8b290352) (w 0x1f743f2808f0036 0x22e0cf8c3880fb 0xe2203ec07d012d 0x6143d182d301c2)))) (q (q (q (w 0x17743f3825f0352 0x1de40f587a311ba 0x1f94047801b0fbe 0x1f9422e807d173e) (w 0x23e176830880fb 0x20c204bc281072d 0x314396409b85a6 0xa640cb819b0afe)) (q (w 0xe143d640c7853e 0x1294255847c82bb 0x144017878282c7 0xb143288232805f) (w 0xbc3c1844d0812 0x191c1b18b5480a3 0x6c3be80510ef6 0x2eac24f82490ee2))) (q (q (w 0x10243c1844d005e 0x1dec151808a805f 0x12b41198aff0606 0x1dc400d877d095e) (w 0x1e1422684090492 0x1d041508783005e 0x88c3b8402f8f06 0x1e0c01787790492)) (q (w 0x1440b9872480a3 0xa8c1fc80a280a3 0x115c16083170c1a 0x2974381865d0606) (w 0x1dc43c2802f0ef2 0x1dea051c7830492 0x1b0c051814d0a5e 0xadc3c28a5d0dfa)))))) (q (q (q (q (q (w 0x14426384c90bba 0x1dc400d877d082e 0x115c01787790492 0xc0c57040518f06) (w 0x124402840a394ba 0x1e0c00d89a080a3 0xbc3bc8051093e 0x4bc5ed8b50805f)) (q (w 0x1c92028c10d00ea 0x11440bb805103da 0x2f143bc87830e16 0x1bfc36a85550402) (w 0x2d2c0db40759002 0x53622e817301c2 0x1d416482d30681 0xaa409a41718ee2))) (q (q (w 0xc0c5d486cb0242 0x21c0a7821f0266 0x1c2c265833b18fe 0xdc1008bc50ef2) (w 0x1dfc0b880c10586 0x186432e85550ee6 0x1bfc36a87030c3e 0x168437d881f1202)) (q (w 0xb4c0a68725059a 0x1dc43c180750592 0x4ce01787771002 0x4d60bb860d1751) (w 0x4cc22882010ef1 0xb4c0a68725026a 0x1dc43c180750592 0x1d640087030cba)))) (q (q (q (w 0x1d4099c2490f05 0x1de4228878280eb 0x5360218c12826b 0x4d43c18b270f09) (w 0x1d40178777052e 0x4ce099877080eb 0x54a09ac0cd0f81 0x1e0a075c08301d6)) (q (w 0x1d43be814f8036 0x5c61f8856c80eb 0xdf20bfc45310d1 0x11440cfc9bb0676) (w 0xb143a184c4834b 0x21cc3c283a90bba 0x1c2c10984a50506 0x1dfc5e285730ada))) (q (q (w 0x1dc4228849f0ee6 0xb244c041a98492 0x167c2ee85cb0992 0x155461c85d50f0a) (w 0x1b6c32e82490ee2 0x114418186cf105a 0x2e220f5c2490ee2 0x2f140d4870b07de)) (q (w 0x11443b884ab03d6 0x1d424f87830492 0x6a60a7877d0aaa 0xfe41fb81a518fd) (w 0x1dc45e2870b1712 0x1b543c1824908a2 0x1df42aa8ad30dfe 0x151a0ffc49f060a))))) (q (q (q (q (w 0x7ac1298bdf08e6 0x1dcc1248771043e 0x1df403a849f09b6 0x1c943c181f9029e) (w 0xfcc1fa870b02fe 0x12ac252849f07de 0x53c0ff81a9060e 0x94c2b9417f80ea)) (q (w 0x1e0c124877103d6 0x15540ff81a902fe 0x53c3be8075093e 0x13141dc8326829f) (w 0x1de20bfc5870882 0x1d603a814f0952 0x6920a7ca891789 0x4820d2c01b073e))) (q (q (w 0xfd402b41a99512 0x1e0c028870b0c1a 0x1d424b878508a6 0x8343c1405182e6) (w 0x15c028877880af 0x1044087844880a3 0x11441bb8b0a83d7 0x31043bc41f9895e)) (q (w 0x12542438c7f03f2 0x1c9403a84970f0a 0x1e120fcc02f0eee 0x1c9403a84971916) (w 0x1de4017877707fe 0xdcc35441ff80a2 0x12bc2288281183a 0xc2c3c181f903fe)))) (q (q (q (w 0x1ddc18780510e4a 0x125c3c28475005e 0x1d424a848718fe 0x30244c3402f8266) (w 0xd4a028c5550af2 0x14740c54075819e 0xbe3c1802f0036 0xbe01780570ef1)) (q (w 0x94c12d82cd0411 0x121400540578df6 0x33e25687628017 0xc82099ca590fd5) (w 0x212c1a5833d13ba 0x1d7440b418b9026 0x7e624789890b96 0x2a5a0ffc5550649))) (q (q (w 0x20b40e44209855a 0x5320e4c5551156 0x83627f84fd04a6 0x2fa2109c3bd005d) (w 0x9fc0cd80c7110a 0xa6414f857f04fa 0x1f9410087f6818f 0x1f9426c87d88437)) (q (w 0x290a10fc45308b2 0x30aa111c3ff05a6 0x1774184859709d2 0x1d5c2ed422985da) (w 0x1b6c30c895e8467 0x1f7c03e873113ce 0x319c06342498036 0x194c32a88ab1122)))))))) (q (q (q (q (q (q (q (w 0x1f7c3da87e11506 0x1f439880cd0036 0x32c29a824884bb 0x1e8c12f80cd04ba) (w 0xbc03e87310466 0x25b454142498bba 0x1f7c17982c913ce 0x8cc3d1825f0036)) (q (w 0x1554458425d805e 0x6c3ef825d0fba 0xbc11987a304be 0x9243e7835b0182) (w 0x16ac4c287dc84bb 0x32c30985c71146 0x123c060825d0a6a 0x9243e7835b08ae))) (q (q (w 0x177401782330f46 0x165c114851c8197 0x5ac06585dd0036 0x8cc3d1807d0e62) (w 0x8a624b82f48197 0x208c37d82ed0315 0x2dac3ee83c10f9e 0x1f7c17c82290b3e)) (q (w 0x23a0c5c0cb0036 0x165c14082af03ce 0x1752047c0cb0316 0x1774047418b90da) (w 0x304c4ec8150811f 0x28cc54b869f0086 0x81c32a86c10df6 0x1f743e784d30416)))) (q (q (q (w 0x61c3d18b6b0946 0x1f439887e10bba 0x1f7c2aa80cb03ae 0x10e164808f0036) (w 0x1bec5ef81bd1465 0xd5429a86c10da2 0x29402e84970b9e 0x82c02181d70fc2)) (q (w 0xd2c06685550f46 0x1f742cc84570f9e 0x23c06585dd16d6 0x1f7c119807d0e62) (w 0x8cc3d1816b0036 0x21ba021c07d0e62 0x6c4017408f8216 0x35414282a6814b))) (q (q (w 0x54608683288197 0xba0d8c60b0db1 0xf443ec41bd973e 0x1ce039802e83cf) (w 0xe741dd89f50081 0x82e22a801b021a 0xeea114c1d70be9 0x41e22a801b020e)) (q (w 0x8ce08281090081 0xba014c0e30051 0x6c3ef41f583ea 0xc3c07083228493) (w 0xa04195804084bb 0x9740848105024a 0x117410f410982ce 0x424093813101ea))))) (q (q (q (q (w 0x59c1c180e10176 0x4960b587228213 0x44439884d9052d 0x5ac0f382a50736) (w 0x634140835101ea 0x77a092c109024a 0xd415280330592 0x6c39a82810736)) (q (w 0x175a01ac02f0606 0xbc39a83ef0aaa 0x49c11f80aa824f 0xd5c09287310952) (w 0xd4088804d008e 0x5ac181813b0036 0x1cd201ac1670212 0xf4a023c01b0cc2))) (q (q (w 0x1cc408883590736 0x4ec0b58035008e 0x5b438240358212 0xd60b580350212) (w 0x97c0e4862d03b9 0x734184802f032a 0xbe41cd81bf031a 0xe2439a82b30652)) (q (w 0x80c39d801b057a 0xd4084830f0502 0xe640a5403582d6 0x1361a58354808f) (w 0x282084c0ed022d 0x5d413540a1892a 0x49600d84b0822f 0x642093c3350535)))) (q (q (q (w 0x5b4058414b8aba 0x16242d988a08163 0xbc00b84d30f8a 0x1a5c362867103b6) (w 0x320c24484db0266 0xffc49786931026 0xba00bc34b052e 0x9bc017413384da)) (q (w 0x5d6133802e82db 0xba0c8c273005d 0x145401741db8a32 0x80e134802e83bb) (w 0xba03dc07b005d 0x1dc017407980f2 0x1c6038802e80ef 0xba0d7c1af005d))) (q (q (w 0x73c01741cb8396 0x6b60d6802e839f 0xba0d9c1b3005d 0x7c401741cd839a) (w 0x7be0f7802e83e3 0x752017c1f3005d 0x75c0dd41d583ae 0x7ce0eb82748377)) (q (w 0x147210fc1d70a41 0x149410841d783ae 0x8fe0e7850c8423 0x1e9a12ecc930b25) (w 0x99e00d8735187e 0x1b92067c4af019d 0x8fc649837b00aa 0x1c7433f899a84d3)))))) (q (q (q (q (q (w 0x9b606887e484d7 0x78c0e280210205 0x1a5431887611316 0x234c28f806d06d6) (w 0x9ac5e489c88043 0x155c0b841038e3a 0x9ae40d83de82e3 0x934189426f8dd2)) (q (w 0x9ce0e6836103de 0x11605680450151 0x13fc27e82370299 0x20b445585551872) (w 0x2a629282cf05ae 0x8de08280d70255 0x2b40e5808504b9 0x324a12ec19103de))) (q (q (w 0x163442d4275810a 0x3d415a82b305f2 0x20b440d81cf0866 0x4032834e84ef) (w 0x102032c6290202 0x2cc44fa839d01a6 0x9e625582828203 0x9fe0e681110569)) (q (w 0x2fa148c8d91969 0x2cdc02040bf826e 0x53209bc58f081a 0x13fc61c8aa1060a) (w 0x1b0436886fb09fa 0x25f214cc5a10aaa 0x14436e429b86ba 0x102028c8ab105a)))) (q (q (q (w 0x752150cb1516aa 0x43c4f982b1048a 0x19240eb410f8512 0x1a444f34137826e) (w 0x29418c41d58aaa 0xa8e16788ea848b 0xaa60e781dd1351 0x7c2048c6b90121)) (q (w 0x2312156c2af043a 0x102030c0610336 0x7ba03cc07300f2 0x9c215bc1cd00e2) (w 0x44409642c18be2 0xa4c1c942cb839a 0xb8647b84fe8527 0x2ac04380950021))) (q (q (w 0xfdc0084095808a 0x201a04ac09507f2 0x1cf2055c25b00c6 0x1d42f842f5830e) (w 0x16dc0dc407598f6 0x29c2ba41b988ee 0x28ba053cc61079e 0x5d4298430b8322)) (q (w 0x2ca189c179065a 0x93453640b38696 0xe2a190c56f0ada 0x17e1f8805f06d2) (w 0x6de11c82c3036d 0xc6a0e9c1d30081 0x10218dc829006a 0x8f2038c07100ee))))) (q (q (q (q (w 0x27cc013423d81da 0xd6443e8040864b 0x64e13e8192864f 0xf40b080f70be1) (w 0x76c2cb403d84e2 0x9c6071873482c3 0x1cca195cbcf02f5 0xcb624f82d3013e)) (q (w 0xcb40d5809f0e69 0x12b44a4849f05a6 0x2dc58080c1095e 0x3c019801b0516) (w 0xf5c0fb872e816f 0x30541958033016e 0x53c09a40b788ea 0x1c1418181fe829f))) (q (q (w 0xbc20ffc55508da 0x5fc36d85cb0cba 0x13140b383ef1796 0x3408741678992) (w 0xfc4141400d8036 0x43e2aa8973116a 0x253a0efc30303bd 0xb4c0ef42f180da)) (q (w 0x14fc416821083bf 0xe84195c1930ca6 0x97c0b583031752 0x77c3de8735019a) (w 0x11e423b85a10036 0xcb605b8c150066 0xcb4105c1730415 0x1ccc181808a865b)))) (q (q (q (w 0xcd616981bd03ee 0xc0c1d0832b1721 0x1ef439a80cd02d6 0xb4c00d85a1066a) (w 0x37c020416b88a2 0x1e409781310216 0xcb40b58173020e 0xcc23b847908a2)) (q (w 0x58a05bc0b7182a 0xc0c1d08ae3076a 0x1cec3e387fb0276 0x9a06fc5a105a6) (w 0x112c2048339042a 0x42e05b87d9020f 0x127c1b186470fdd 0xd6456f8b5507ba))) (q (q (w 0x1fdc19c844b0812 0x854020810b0263 0x2dc3ec844b0672 0x42c06f88028217) (w 0xbc45d440df816e 0x58e066813b0217 0x2dc06f825f0e76 0x93430c8a7c82d7)) (q (w 0x127c444889f0e06 0x1a1c3b184c7010e 0x1c740bb84cb033e 0x33427c8555029e) (w 0x91c21f881c833f 0x77426b8a81196a 0xf2123c1cf0a92 0x1a3c0d1865d0c3e))))))) (q (q (q (q (q (q (w 0x1fbc1a581e500de 0x11fc2008467048e 0xea416488250d3a 0x127c25780cf05fe) (w 0x3343e387fb08ea 0xf605b83030b62 0x90c0d98a15005d 0x135c1138cb50082)) (q (w 0x24fa017c1cf03ba 0x26ec454836301ea 0x284263801107de 0x24f45b6406f82ee) (w 0x132c03741a3826a 0xd2c0d1871d02ee 0xf460e802f0fde 0x5ac066819f0fee))) (q (q (w 0x1cec06f83030276 0x4f2037c0b708ea 0xb2437d85cf009a 0x33c25a809f0ac2) (w 0x1363fb80cd093e 0x10204fc5791045 0x5dc1f180950106 0x196436a83cc827b)) (q (w 0x67e1818ba9113e 0x89209ec0710279 0x177c1b181210c32 0x420d1c0af03d6) (w 0x1a1c09e80ad010e 0x7220f2c07102ee 0x1b6c3678619063e 0xeac31f83b50ada)))) (q (q (q (w 0xe440d181e508be 0x18e431e86a50c4e 0x93412d825303f6 0x4ec1818193033e) (w 0x15540a7871d009a 0x3343e387fb0fee 0x11d406f85b10e76 0x13605b806f02d6)) (q (w 0x80c0b6854f15cd 0xdd40f5813d005e 0x3ca037c00f0ec6 0x1c40238241000a) (w 0x1bc4f98087072a 0x160bb81cf0d0e 0x203c30c88270235 0xec20a86750cda))) (q (q (w 0x18f435286650722 0x96c12981fb0c72 0x1d410340478756 0x3ec07b88911096) (w 0x67c4a986550aba 0x1fbc1a580471752 0x117c2d58139005e 0x16c43e387fb085e)) (q (w 0xc0c0c9803d09f2 0x5ac026813b019a 0x2dc06f84750e76 0x98c15f8134808f) (w 0xf402380050e3a 0x11d40b5804d0276 0x2dc39d80df082e 0x52c416885e800b))))) (q (q (q (q (w 0xe845c881930ca6 0xb4c23b813b0606 0x3343e380051006 0x1605b873b01be) (w 0xc7408d80ab0241 0xf632a8611062e 0x114c0b9810d0201 0x62a002c005008f)) (q (w 0x22ac063404d8aaa 0x65c308860f1122 0x1c616b82ea80df 0x31a03ac4ab10e5) (w 0x18dc45586db0372 0x9440e1898b0c5a 0x11dc151807100ea 0x564090407588f2))) (q (q (w 0x1d43278617147a 0x99404c838a80eb 0x19141f8836707b6 0x155408785eb10e6) (w 0x200437e88d30dfe 0x2ae11a814c8133 0x14fc163820f0dd5 0x1b0c0e382e0816f)) (q (w 0x1bf4000834d1096 0xa742ea81a70df6 0x18a413e82cf060a 0x168463588730c46) (w 0x1d7a06fc47908ee 0x168443980df060a 0x26206fc47908ee 0x1c0c2ff80b70546)))) (q (q (q (w 0x2662d085551002 0x2de01781cf13e5 0x6fc0e788a70fed 0x12b4257822c81e7) (w 0x102411e8ade8203 0x2e1456f410f8896 0x11d408dc44b0812 0x1fdc0e78324826b)) (q (w 0x26fc22283630412 0x12b408081090fde 0x112c09a849f095e 0x200c2d084750812) (w 0x4d600287ad030e 0x1342b68a89150d 0x1bdc14f404d8aaa 0x37c0d38307193e))) (q (q (w 0x168402685b70a7e 0x31ac3118555019a 0x31cc52b404d8956 0x1c0c183822f0bfe) (w 0x200404c88b50b6e 0x16842aa804d16ce 0x13623c8477019a 0x142c0f8837517d9)) (q (w 0x135c0ee81cf047e 0x640d9804d0fee 0x143fd87c709b6 0x2662db856c8033) (w 0x19b43398a770db2 0x1341a68063071a 0xa42026c0cd0aaa 0x1fdc26b81dd039e)))))) (q (q (q (q (q (w 0x136c00c89bf009a 0x6600287fb0f8e 0x3c0d9807704b9 0x9fc13a8044809b) (w 0x12a022c00f0322 0x7ac4f98c93039e 0x1340228041064e 0xfbc1fa871d0322)) (q (w 0x143d687d90032 0x200c09a8179001e 0x1cec00287ad030e 0xfbc2aa803a8097) (w 0x20c03b80ad0642 0x134c0d0829880ef 0x11402040838a6e 0xec0e783ef13e6))) (q (q (w 0x64403b80830fee 0x2db4635871d0cce 0x2cc33686d102de 0x1fbc29b842f0696) (w 0x1eb43fd87c70fb2 0x5e4025803b800a 0x61c401873b026a 0x2cd2025c0050f5a)) (q (w 0x12d420889f3039e 0x21c0228241137e 0x644026811703ca 0x5e41f783f50e3a) (w 0x3c06784ad095e 0x200c09a87d90032 0xec00287ad030e 0x1cec0bc81350096)))) (q (q (q (w 0x143d681871006 0xee1a689b48033 0xfd40b481a90ae5 0x2a32022c06d04c2) (w 0x31c2db817112ea 0x1b0c36a80710546 0x1c0c37e86ff0bfe 0x1d4025c5a1133a)) (q (w 0x43c3ec80cd009b 0x1f1c3fd847500da 0x1eb40c388030e76 0x1d63fb8019000a) (w 0x65c44882a310e5 0x33451e86330c22 0x1574197407780da 0x15a440f87e30107))) (q (q (w 0x28f403b861104b2 0x15742ad8c6b104e 0x18ba043c47908ee 0xd343148ac11266) (w 0x21c63580010336 0x603680cd0ab6 0x21cc2db805f0e59 0x1b54151803b0ada)) (q (w 0x184430a88910ce2 0x94423c8477019a 0x2643a5405f84b2 0x1c0c37f85ff0daa) (w 0x3ec0ac81570bb2 0x96402f8a3d12be 0x3343e387fb04a2 0x5640ab88b680bf))))) (q (q (q (q (w 0x1b6c30c8a3d12be 0x17e066805f0ae6 0x21cc08f88450545 0x168412882590ad6) (w 0x16dc47882f6810f 0x15bc54681c10336 0x1c4151898b03c6 0x185444885e90daa)) (q (w 0xe4c03680cd0c22 0x2b0204cc47908ee 0x2b60ab819b0826 0x257c07d882702b2) (w 0x18a40438099147a 0x402f83f118d6 0x643e387fb00da 0x11dc39d80cd09f2))) (q (q (w 0x61c40187d908f2 0x1d408780050f5a 0x2b4413407588ea 0x26451e895f01f6) (w 0xfc463580870c52 0x1b4025800100be 0x11dc06687c70ff6 0x4041d480018fb2)) (q (w 0x11d403a849f019e 0x61c40180190e76 0x1f62025c0050f5a 0x17e23a82870236) (w 0x112c4e580db084d 0x200c23a80010812 0x1fdc00287ad030e 0x127c06781d90752)))) (q (q (q (w 0x1cec02587ef00be 0x143d681871006 0x4cc64940018032 0xc4c00cc00f13ca) (w 0x3c00085e302f2 0x17e60a80328097 0x11440de40758002 0x8d44cf811e810f)) (q (w 0xba40b78bb30d82 0x23ec26985370166 0x1e743d480870f4a 0x168400d87a70aaa) (w 0xa2c3d0847908ee 0x2aa043c00f08ea 0x82451989730fc6 0xb1c0de87a50a6e))) (q (q (w 0x1bec37e881f0d86 0x1684043849f1002 0x1ea43d3855500ea 0x114400d80050096) (w 0x26c4000404b8002 0x14d454c812080eb 0x5fc3d085c7019a 0x1e9c2aa84510516)) (q (w 0x21e00782c50036 0x48456682c900dd 0x1e842a480cd0b9e 0x21c25781010022) (w 0x1e743d481d707ea 0x814162801b0f4e 0x63c555806708a2 0xcc41c80150e1e))))))))) (q (q (q (q (q (q (q (q (w 0x1e92033c72908a2 0xa2c24f810103b2 0x1be007801b0f4e 0x1e743d4806d0099) (w 0x1e84066801b0f4e 0x19c394847500de 0x4002804b00ea 0x23c020400188ea)) (q (w 0x2e8c1df8b8501ae 0x11d421787d90812 0x143d68001022a 0x12c01c80008097) (w 0x410580050f5a 0x100c200864a8003 0xb3c16b863c800b 0x136080810e8097))) (q (q (w 0x4244f980270fed 0x12bc25680f31002 0x61c401811b093e 0x20b4248844b0812) (w 0x1343f788f50dd2 0x12440c388030002 0xd341db803a80df 0x16e42be80a88077)) (q (w 0x183c425881f083e 0x186417285a10c22 0x4641c084fc80eb 0x108c0af815b0afa) (w 0x215c2ea899d083e 0x1ba437788ab105a 0x6c404e40878aaa 0x12c04082550ae6)))) (q (q (q (w 0x46401d88270c06 0x1c7433f816907ea 0x12e06687c70ff6 0x324c04281ad0455) (w 0x14f402581910616 0x16f42dc82c90a6a 0x155403a8087058e 0x51c3f780b70fee)) (q (w 0x61c40180010b42 0x1eb403787d9019a 0x1fba025c00f0e76 0x4248804d05de) (w 0x102442981871006 0xc1c13c406f8896 0x10040a5821110aa 0x20b420f83450b72))) (q (q (w 0x1844307884b103e 0x3342f782d7059e 0x1d600087c70b42 0x212c361824b083d) (w 0x20640086fb0dfa 0x20442dc867d0295 0x229441686f30bb2 0x22da043c5a10d0a)) (q (w 0x156c1f885ed18d2 0x21c21180bd069a 0x55c0aa80f701f6 0x1d44af8a3d02b2) (w 0x17bc16787c70ff6 0x1f64000873b019a 0x12c0c3880300de 0x3c0c6404b8f5a))))) (q (q (q (q (w 0x1d600781e080df 0x2792043c00f05b5 0x3c08b408f801e 0x2a600781b4813b) (w 0xa2a055c00f0439 0x3c58a40ad801e 0xa600780288167 0xc4a05bc00f04d1)) (q (w 0x3c15040cf801e 0x3e00782ac81af 0x37e24b804d0fb1 0x1fec000807f0079) (w 0x1cec066804b0f8e 0x20b404f841e807b 0x1fe308860f1096 0x129425583331265))) (q (q (w 0xb8c41281a70caa 0x17403185f10c4a 0xb4406681210d96 0xa242c2859080bb) (w 0x77426b81cf07fa 0x20b43fb841f005e 0x1844307807f1096 0x401e830300ba)) (q (w 0x136c02587c70ff6 0x4ec06f873b019a 0x9c098402f8096 0x62419c821501b6) (w 0x9e02584090896 0x3ec07b80630581 0xc0c4a38a730cba 0xd2c211813b0d1e)))) (q (q (q (w 0x401387d9019a 0x1cec02587c70ff6 0x1f62017c02f0fde 0x1244026403d921e) (w 0x1c742f28014809b 0x170437a865d1392 0x124402687ef0a6e 0x200c169803d0896)) (q (w 0x12c1878001005e 0x297c46040158e76 0x12c169873b0002 0x58c06f402f9006) (w 0x54025825f0e76 0xa1c01387d8807b 0x5439d803d0fde 0x34c03c4015805e))) (q (q (w 0x52013c12f0256 0x20f44144015808e 0xbe16983031182 0x30e201ec4510029) (w 0x1a14141882d060e 0x12e04085ad094a 0x107a026c9af0845 0x183c42588ab1326)) (q (w 0x29cc090837f0c22 0x107c002890280bb 0x184430a884b0ce2 0x1602e806d009a) (w 0xa6a026c1db0b29 0x6c0a1405d81da 0x5401e8b2680c7 0x27e24880ac80ff)))))) (q (q (q (q (q (w 0x14dc47a899f1649 0x1e943d380ad8aaa 0x7b444587e881a7 0x6f44d880d305a6) (w 0x30e206fc0330036 0x2304374882d0606 0x1cd44d8872905a6 0x4019801b01be)) (q (w 0x1fe03f803d002a 0x178c0bc8019019d 0x1e9c48787d28033 0x4042468010819f) (w 0xbc3d340df895e 0x278c2ff80c681db 0x22fc36086f5032e 0x31e2d085f70b7a))) (q (q (w 0x69404fc0df013d 0x7dc06940df802a 0x8142f1803301da 0x406f81d70b2a) (w 0x5400d807f007a 0x2354056803281bf 0x1cd40d2809f0e66 0x5400d800101be)) (q (w 0x16c424b8066813f 0x125c238816680cf 0x155412f85dd0036 0x5416e806700c6) (w 0x5401e807f034a 0x1b4002812080c7 0x19e01787a0800b 0x12c30c80fb1479)))) (q (q (q (w 0x168420f89210d1e 0x28f2025c2cf019a 0x110c02880f50c1e 0x12c2c083fd0afa) (w 0x2aac05080110792 0x1e7406385a1034a 0x149c0668005121e 0x1742002c555085e)) (q (w 0x20437e836f038a 0x334002849f1002 0x10bc2aa852700ce 0xcc526801b019e) (w 0x1fc01e800100c6 0xaa002c09f002a 0x127c25781ff0016 0x542ee801b0e6a))) (q (q (w 0x2c24b81668017 0x97c2aa81a50bba 0x1fc01e8a4d0e52 0x2e00a801b0e6a) (w 0x1ca4005802f0065 0xf40008005149a 0x54105801500fe 0x160bc84ea8003)) (q (w 0x2da005c1790f59 0x32d428581fd0ac6 0x4626b81dd039e 0x5600087e501a2) (w 0x259c3f18aa10251 0x1ba435986cf0dfe 0x263423084a70d8a 0x1684100852f09a6))))) (q (q (q (q (w 0x154092402b8a6e 0xad42c682890226 0x215417c8553055e 0xcdc34c87011016) (w 0x9dc30786b30192 0x1f943fd80fd0952 0x61c401873b0002 0xac3fb81cf0fde)) (q (w 0x61c40180150fde 0x1eb43f287fb0f8e 0x59438340158002 0x9b2017c3b5075a) (w 0x12a4032403d8002 0x15c416387e30c7a 0x18dc40f881b0db2 0x19d4336866b0ce6))) (q (q (w 0xed41d883ad071a 0x168400087e50ff6 0x198c0a485f08097 0x2a7c11d80c30c82) (w 0x1c0408e80c9058e 0x1a6430c881f0ce2 0x309c34d86930d2e 0x11f4250846301fa)) (q (w 0x11bc2d084170096 0x1f9426d84f900da 0x1463e387fb0002 0x28f403b855d0131) (w 0x18202ac47708f2 0x3e43eb83330246 0x334130805501fe 0x1b423784770726)))) (q (q (q (w 0x94404c405588f2 0xa8c0388083151a 0x18606686111122 0x1f6403080fd1479) (w 0x1fec3e3803d00a2 0x1eb40c3880308de 0x5403680010fca 0x22b409f403d8e76)) (q (w 0x6fc48340518a5e 0x1c044ac84e111ce 0x1a6431b88130daa 0x309c34d86930d2e) (w 0x128423189750c86 0x1443fb804b08fa 0x14dc3c582cf05ae 0x1fbc10f8287033a))) (q (q (w 0x200c2d0846f007a 0x1f1c00a806d030e 0x43f2873b0ff6 0x12a43f240158f5a) (w 0x1a54613403d8002 0x2eca025c8010dfa 0x822028c3b1075a 0x1862d08371094e)) (q (w 0x12e1ff84a90095 0x11842538bcd08f5 0x1f1c1b58201005e 0x15543f282970ff6) (w 0x1461da8050805f 0x200c001802f0fed 0x1f92017c0010fca 0xbc39d80010062))))))) (q (q (q (q (q (q (w 0xc0684015802a 0xe00087e51006 0x19cc36783b31621 0xbe1f986c71156) (w 0xf45b180fd0191 0x1f1c40d86f50c32 0x16f437483d50ff6 0x1f9439d85a1002a)) (q (w 0x236a031c0030002 0x1ac5b681dd0686 0x1bbc46986f50c6e 0x19e26b86f10daa) (w 0x124411082b900b5 0xd2406085f10c82 0xd8c1b6874b0686 0x4448180930f02))) (q (q (w 0x101c033871d0302 0x2a842b6803d0aa6 0x1eb42d887fb0f8e 0x20b440d86f50bfe) (w 0x1b5437788d30dd2 0x1f942d085bd0de2 0xfcc29e83a90002 0x309a02dc7ef09ae)) (q (w 0x1fdc031805b1276 0x1adc374881b0e76 0xc2d085bd0dde 0x16e00087e5002a) (w 0x16c3ec80cd1055 0x1f942de86ef10ae 0x168400a873b0002 0x443d6405b8006)))) (q (q (q (w 0x1a5403240638002 0x8ec38186fd0c6e 0x1b423788730cf2 0x1fec3e3803d00c6) (w 0x1fbc00087f70fca 0xc39d82d7059e 0x1b541d1403d80b6 0x1ba4378882d07aa)) (q (w 0x1f1c01e853712d2 0x168400a87e50ff6 0x16c16b82cf0002 0x4008403d8006) (w 0x2bc0e940638fee 0x154c2f6864d0a22 0xd8c1b683490e3a 0x240c3c0806b106a))) (q (q (w 0x1fec3e380630a82 0xfcc1c782cf0592 0x1bbc46986f50c6e 0x12440bc86f10daa) (w 0x1f942d0853d0b72 0x1cec3fb84d70002 0x246a031c003002a 0x284c5508b6d11f2)) (q (w 0x1b5403187ef068e 0x1bc441688d30d6e 0xfcc2dc86e90dde 0x543fd803d0a7a) (w 0xb3c39d87ad0b42 0xf6001805b05ae 0x1b74008828f1521 0x21cc33c823109aa))))) (q (q (q (q (w 0x18dc41683d510be 0x1a3c342853d0296 0x51c41589210fde 0xf43ec80cd07fe) (w 0x1f1c02d82cf05ae 0x43f2873b0ff6 0x1eb400185a1002a 0x9bc3f2403d8fee)) (q (w 0x27a42d1405b8002 0xf7c08e86930182 0x1b4202849101fa 0x18c5af87d880c7) (w 0x9ac30786850016 0x16f43f782c90022 0x5439d805b11ea 0x1fdc3d680030b42))) (q (q (w 0x1f9401e84050942 0x19843f2400b8002 0xc04d800b0002 0xe00087e5002a) (w 0x18dc08e82951521 0x2d2005c06d0c32 0x232c2dd401180da 0xc6a00ac5a11182)) (q (w 0xf62d0825f1086 0x9c19f810500f1 0xc3ec845902e6 0x16c01c800280b7) (w 0x1fbc1b182a880c7 0x12a401689130436 0x1f9414b82d307fe 0x16c03187ad0002)))) (q (q (q (w 0x2d2c07387c8805b 0x5cc22c82371432 0x200a02dc0e30922 0x12a410d803d011a) (w 0x43f2802d0606 0x1f64001805b0f5a 0xe411187ac805b 0xa5c00187fb0f8e)) (q (w 0xe01680010fca 0xb640181870f59 0xe63998c3f0f49 0x34a01ec85d0e5d) (w 0x166c0de884d0056 0x1e9c3d4879d08ae 0xbd2015c0030036 0x1f4398405b987e))) (q (q (w 0x196251874c80c7 0xcfa033c5dd02c2 0x2c438b817d00f6 0x6f435f87330952) (w 0x1f9a035c36b08ae 0x5ec00940438086 0x6c09b859a8027 0x5040a2407181c6)) (q (w 0x115c2ee804d03f2 0xde44c2404d86b6 0x115c2ee849705e6 0xc251803280ef) (w 0xa5c033803280f3 0x19e00080030086 0x260c00d8a070285 0x10c14b80790066)))))) (q (q (q (q (q (w 0x19e03380010006 0x1ccc37686fb0ff9 0x38c394887500ee 0xd6c026805b0182) (w 0x177400d8143092e 0xcc03380130066 0xc0008043052e 0x263437480148027)) (q (w 0x109a00ac4a1094e 0xac009404d80e2 0xc4d280010f46 0xc0417e814c8057) (w 0x68435f808b10ce 0x1f843ef81bd0fba 0xb4c001801b0002 0xc22b802b0062))) (q (q (w 0x1ac39a405b8026 0xb4c02d80630052 0xc00d80010056 0x26943d1402b8026) (w 0x6c4d287a680b7 0x402d80678cc2 0x7dc3ef406b8006 0x1ac001801b0002)) (q (w 0xb4c00840718026 0x1c4015801300d6 0x269401487288023 0x1cd4138804c80d7) (w 0x77c035404d8036 0x4c0158011009a 0x46248800308ae 0x28c2015c0190005)))) (q (q (q (w 0x1b404e8713149e 0x178c00d87d306d6 0x1f3c01e87a10056 0xae00880030002) (w 0xc00080190f45 0x13600c87a6807b 0xc025806b8036 0x1c6009802b007a)) (q (w 0x6f407a80170071 0x1ca422e8173004e 0xac01e806b0032 0x11200bc0710006) (w 0x178c04e87150aaa 0x5c00087df0f46 0xac06680030036 0x1f5c13583928033))) (q (q (w 0x1a3c342800b0a7a 0x20ac2f789210076 0x168423783f500aa 0x23c04e824d0e32) (w 0x1e9c03681790bc6 0x33400d87bd0fe6 0xc00c804b07fe 0x2e00b802b0026)) (q (w 0x2c031866104cd 0x4a005c0030002 0xc00d87df03ee 0x403e87310016) (w 0x1ec400a8200802f 0xc00d87d30faa 0x4c00582d30022 0xc40054015802e))))) (q (q (q (q (w 0x9a00cc0170026 0x1cd422e8173197e 0x6400a8c070036 0xc009800b002e) (w 0x1fcc11187d2802b 0xc00d800b0022 0x64031801307ca 0x4c16981850002)) (q (w 0x600a800b04be 0x260a001c0370081 0x61c3d1400b809e 0x124408040118fce) (w 0xfc4149401392d6 0x11f200ac56d0ade 0x72c18640178942 0x10444f980bf0562))) (q (q (w 0x4341c440198512 0x2ec0008382804f 0xf1c06e80408057 0x414082cb048a) (w 0xde17682128063 0x35a01cc0010709 0x413d403b801a 0xde0008036807b)) (q (w 0x864541404f9006 0x195c369856f03aa 0x80401085550942 0x136c00480350fee) (w 0x1b4237825f0f8e 0xf43f284170002 0x1eb4027802b0e76 0x860198803030e)))) (q (q (q (w 0x84015c0010781 0xa1406e82a68043 0x3a401340558002 0x2ac1b040278002) (w 0x1ae0e681f103ea 0x1b600080ef0489 0x112c009805d06b1 0xd840ba81ee8027)) (q (w 0x84c05280a900ea 0x8202ec001039a 0xd404482c90146 0x9c3f280970f5a) (w 0xada013c0010e76 0xd408182730156 0x1f241b5805d0f5a 0x1541e387e50592))) (q (q (w 0xa0405280310426 0x401380090fee 0x4e00987e48063 0xdac01389ef0061) (w 0x400487f70026 0x72009c00102ba 0x1f7a00ec0010922 0x401a801b0a5a)) (q (w 0xa04226803a804f 0x97c01340318002 0x1b4018802100b6 0x40098281078e) (w 0x401a88628063 0x84018803b84be 0x19c018402180da 0x2f2009c0130042)))))))) (q (q (q (q (q (q (w 0x30407280d50006 0xa5c02140038002 0xc600082388043 0xa9202ac001054d) (w 0x4155405b8002 0x19e00080ee80bb 0xa02036c00101e1 0x418440718002)) (q (w 0x1de000831480eb 0xc62037c00100dd 0x419440798002 0x1f6000833080f7) (w 0xd5a03fc0010579 0x412b40818002 0x236000835e8113 0xbea047c00106e5))) (q (q (w 0x41c440938002 0x26e00083c28133 0x2a204ec0010519 0x4191409f8002) (w 0x2600080088143 0xf2a054c0010259 0x406c40af8002 0x2d600080e08163)) (q (w 0x16205bc0010585 0x407540598002 0x29600080a4817b 0x6ba04bc001012d) (w 0x401a40bf8002 0x30e0008150806b 0x84a063c0010195 0x412240c98002)))) (q (q (q (w 0x33600082ca8197 0x1d92000c001036d 0x26c43ec40cf87e2 0x26c43fb40d18f42) (w 0x9243f240d38f4e 0x3c0e5806e81ab 0x294038804f03b6 0x31c020404f8192)) (q (w 0x102037c0a50126 0x32c038808f0162 0x2c2035c06b0163 0x4c3ec40b1819a) (w 0xbc1418014818f 0x129c250830105fa 0x15541ec85050d9e 0x263410081bf09a2))) (q (q (w 0x76c0078af706d6 0x1f3c01b87db018e 0x4c3ea87b10fa6 0x324052800900e2) (w 0x7ba007c0b10196 0x1cc0e682730156 0x32416480a500de 0x1f9400487f7006a)) (q (w 0x12c00740158162 0x1f9400487f7009e 0x3e00a873b0162 0x3c00ac1db00d5) (w 0x1eb2007c0c9014a 0x5400780c90062 0x282007c0a50192 0x56038807d06b2))))) (q (q (q (q (w 0xebc43982171521 0x1b5406289e70ae6 0x16a425588ab0c62 0x195c32c85770b4e) (w 0x2ea4432889f0ca6 0xbe2aa825f0606 0x2ffa018c0b50141 0xde03880930166)) (q (w 0xc3c04987750061 0xc4017873a8063 0x10bc2938035001e 0xc600487f70f8e) (w 0x30c01b84b700a5 0x2403880930466 0x13e2968734806f 0xc3c00a80c10215))) (q (q (w 0x265c2cd8037009e 0x3054019800d08a2 0xd4007825f0062 0x74405d40318012) (w 0x16a027c0310026 0x1c405182c9016a 0xc4031873b006a 0x2a340014053809e)) (q (w 0x212c02d87f30e6a 0xb34127836b06ca 0x244c37d82c905aa 0x1c452e80a310c6) (w 0x3c1f280350012 0xc4031829707fe 0xe029801307a2 0x1f6462080310fc9)))) (q (q (q (w 0x13e0018013009e 0x4c3e987fd0f9d 0x194c41680310012 0x3c001825f1752) (w 0x11cc36b80d480a7 0xc0c12f80530042 0x3c0018031006a 0x25c3d64003809e)) (q (w 0xc639d80030043 0x26fa010c0210e75 0x1f9404f807f011e 0x13e00180710f5a) (w 0x2ec3ec804b0fed 0x24009804f0016 0x252005c0310006 0x2a403d804903e6))) (q (q (w 0x23c05b817706b2 0x540078071011a 0x114387800b034a 0x265c2cd80370e52) (w 0x155400a80c10306 0x3c00587a3001a 0x2e00480030f4e 0x2c00486610f4d)) (q (w 0x20400040038006 0x102000c003013e 0x152001c09d0112 0x102004c06d017e) (w 0x1cea005c09b00ee 0x2fc02e400f808e 0x33400540138082 0x4e05b80128017)))))) (q (q (q (q (w 0x1e404c80bf05cd 0x36a00ac0cd016e 0x35a018c2b3039a 0xde226807109ce) (w 0xc603880310131 0x2dc4df80190081 0x3c0314019819a 0x444373808a801f)) (q (w 0x6fc15782b305f2 0x1cd42aa83111466 0x2c9c01980470e66 0x6c031845100e2) (w 0x2a007c001001e 0xce05d800f05be 0xd2c01f81270d11 0x1fdc08387d912be))) (q (q (w 0x33c05c80010fde 0x1b54005825f1316 0x19644698631129a 0x1f1c05d80330cae) (w 0x401a800f0fde 0x6400380128017 0x33418188fd0592 0x14dc2d08035061e)) (q (w 0x29a003c0010fde 0x207c36a87d917be 0x195432c803d1096 0xd400f87c705be) (w 0x1c12f84390b42 0x2c00087ef0a6e 0x1fa2003c00f0a4e 0xd400d87b9005e)))) (q (q (w 0x3c0038527002a 0x20c4eb400b8002 0x1f4c40f86d511ea 0x30f432a86590f7a) (w 0x14dc21c830305be 0xdc005801f04be 0xd42938015001a 0x1c00d805f0b42)) (w 0x7801e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,117110606282886),(2,1121502418476785765),(3,14429110337),(4,117109934825512),(8,117656066375744),(10,1761320),(11,262472003748202722783794921538),(13,2040039),(14,14497259730),(16,16643522584),(17,1540282755446259737),(18,127006546477231),(19,9187442387752862621744),(20,1745049),(21,2072789),(22,16644014144),(24,14295416872),(26,532513),(28,1745089),(29,68725315739689),(33,136903559970902),(37,563006584109309977),(38,1121522757898076200),(40,495451490925387853),(43,63639325861877120715816453672412880945),(44,229256563826773),(45,12617924756),(46,12617810068),(48,563006585048850511),(50,1139547610224967764),(51,1745045),(52,519997982170610119105720456312996925612057),(56,179),(58,1540260),(65,309518561423967999809823391788),(67,12953559214),(69,563006585048645692),(72,196271214993468),(75,1581209),(86,68726389776476),(87,14161313940),(91,1220742),(93,2064508),(94,990895282853126277),(104,118211727753280),(105,126458266435648),(106,14362132566),(141,1117014768144277717),(163,68726255485013),(193,1121515617112473664),(213,563006585048907836),(221,1026915284114505769),(231,15503515688),(236,563006585048907817),(243,14227767320),(244,14056914439506230026281),(262,59485184138905808780402299437027000360),(276,1121522766355038249),(281,10268893316),(331,8322211925),(349,210013029638203),(364,127008022872199),(392,1616860992615784513),(467,562997787881881622),(482,562997786539532313),(495,188022595969049),(574,32039965719555534293139522),(659,876630),(718,1121522766354849833),(795,3547433),(816,843863),(842,3449175),(844,3514711),(936,228706807898177),(1030,1540282755446382614),(1033,3416421),(1039,3416445),(1066,210015110414430),(1146,208915598712924),(1150,37783433354935644885319712),(1181,195719848419405),(1209,563009333962194992),(1230,210014909030494),(1240,16711868609),(1258,59378191638545),(1285,1035945576267300947),(1305,1612349146651205670),(1329,210015110225982),(1340,1333157302144147492),(1364,208915598712892),(1546,16980582615),(1555,188022327492633),(1564,210015110357054),(1566,563006585048645680),(1604,1603350193599184932),(1605,562997787680579609),(1634,1878091761571389541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2e00380430fc9 0x30f416682d50419 0x6fc15782f911fa 0x155426983111466) (w 0x2c2d0853701aa 0x1c400387e10fba 0x1f92006c001006a 0x3412f800b004e)) (q (w 0x30540164007800e 0x2e00380110176 0x43f789b10f49 0x2f404281ba801b) (w 0x8a2007c05d02a6 0x1c3d6801b0306 0x1a2008c001002a 0x34402c86110df6))) (q (q (w 0x23d423a80510236 0x134c0ec81e9093e 0x5429b85270aaa 0x25c39d8007001a) (w 0x2c00889b10f8e 0x5e405b800e8027 0x51c4ea84750e3a 0x21c00180d10696)) (q (w 0x4c069802505b2 0x14dc00a80111362 0x2c0038071001a 0x1400540038002) (w 0x1e8c3f280d50fba 0xe0008003000e 0x65416480911911 0x163c057834300b6)))) (q (q (q (w 0x1244033801d085a 0x12c3f4400588ae 0x1e001801b0fa2 0x2ec14b802b0fb1) (w 0x331403a400b8006 0x2674006c2c90df6 0x2c29b85a10356 0x5a007c0010fde)) (q (w 0x134c056800f00a2 0x1fec001855500c2 0x43f7800b0f8e 0xd9449d847c801f) (w 0x23d40118c2707be 0x1bf4409881f0d2a 0x1cec53184a90df6 0xc4157823305f2))) (q (q (w 0x2400787f7039e 0x1fec0388003082e 0x400587ef0f8e 0x25cc02b80208013) (w 0x12a402581ab133a 0x14dc2d087c70ff6 0x1fbc005800300c2 0x3e00487d90002)) (q (w 0x1f6400583a70005 0xbe415980f50012 0x1fdc03881cf055e 0xf140014009801e) (w 0x1eb2007c0090016 0xa439d800f0072 0x2c01d8002801f 0x29e415740118012))))) (q (q (q (w 0x20c17c819904b2 0x23d415d8a6310aa 0x18dc40f87011552 0x203434d86930d32) (w 0x12a4008802101fa 0x1f1c3fd80710006 0x1f64004800b0fde 0x2ea004c001001e)) (q (w 0xc217829700ca 0x1fa2005c0010012 0x2400d80030cc2 0x24002800f8002) (w 0x1643a840058016 0x2c00181e7001e 0x1c004400f800a 0x22a003c0010016))) (q (q (w 0xabc17c8c39001a 0x15541888a33037e 0x36005853700e2 0x1c0068a0b1915) (w 0xc2178005001e 0x1600580090036 0x134001c6610005 0x1e004801b000a)) (w 0x1c004801b0b39 0xc3d340018002 0x2400d80050002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h60 h63 h64 h78 h91 h92 h100 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4159,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u57 Z2070 57),Z3341⟩,⟨(R (R Z272 u5 5) u14 14),(R u121 (R u91 Z1265 91) 121),(R Z2354 u14 14),Z3680⟩,⟨(R u15 Z525 15),(R u63 Z1562 63),(R (R Z2618 u52 52) u59 59),Z3885⟩,⟨(R u112 Z823 112),(R u36 Z1822 36),(R u57 Z2928 57),Z4029⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3488⟩,⟨Z396,Z1331,(R u63 Z2394 63),Z3737⟩,⟨(R (R Z591 u28 28) u44 44),Z1641,(R (R Z2699 u100 100) u120 120),Z3920⟩,⟨Z901,(R u101 Z1896 101),(R u63 (R u57 Z3106 57) 63),Z4068⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1158 85),(R Z2217 u123 123),Z3524⟩,⟨Z459,(R u85 Z1482 85),(R u112 Z2478 112),Z3786⟩,⟨(R u78 Z709 78),(R u101 (R u65 Z1704 65) 101),(R u56 Z2769 56),Z3982⟩,⟨Z942,(R u101 Z1937 101),(R (R Z3184 u58 58) u64 64),Z4092⟩⟩,⟨⟨Z155,(R u56 Z1201 56),(R u37 Z2278 37),Z3632⟩,⟨(R u78 Z497 78),Z1533,(R (R Z2563 u52 52) u58 58),Z3854⟩,⟨(R u15 Z747 15),(R Z1761 u100 100),(R u63 Z2824 63),Z4006⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1987 101),(R u112 Z3306 112),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),(R u121 Z2093 121),Z3395⟩,⟨Z289,(R u121 (R u91 Z1277 91) 121),Z2361,Z3710⟩,⟨(R u91 Z546 91),(R u91 Z1580 91),(R Z2641 u123 123),Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2941 121),Z4036⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1112 85),(R Z2167 u122 122),Z3501⟩,⟨Z403,(R Z1339 u122 122),(R u63 (R u15 Z2401 15) 63),Z3756⟩,⟨Z613,(R Z1655 u92 92),(R u37 (R u21 Z2719 21) 37),Z3925⟩,⟨Z908,Z1905,(R u63 (R u57 Z3118 57) 63),Z4073⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),(R Z2222 u123 123),Z3564⟩,⟨Z473,Z1500,(R u112 Z2484 112),Z3792⟩,⟨(R u78 Z718 78),(R u36 Z1725 36),Z2796,Z3988⟩,⟨(R Z962 u27 27),Z1958,(R Z3206 u122 122),(R Z4098 u60 60)⟩⟩,⟨⟨(R u36 Z159 36),Z1214,Z2299,Z3651⟩,⟨Z501,Z1539,Z2580,Z3873⟩,⟨(R u15 Z782 15),(R u36 Z1772 36),(R u56 Z2863 56),(R Z4012 u60 60)⟩,⟨Z1022,(R u101 Z1997 101),Z3318,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),(R u121 Z2106 121),Z3433⟩,⟨(R u15 Z309 15),Z1294,(R u112 (R u78 Z2368 78) 112),Z3716⟩,⟨(R u91 Z558 91),Z1608,(R Z2646 u123 123),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4042⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3510⟩,⟨(R u1 Z408 1),(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R Z2434 u79 79) u127 127),Z3774⟩,⟨(R Z617 u92 92),Z1659,(R u101 (R u85 Z2745 85) 101),Z3930⟩,⟨Z924,(R u37 Z1910 37),Z3158,Z4081⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1189 56),(R u112 Z2255 112),Z3570⟩,⟨(R Z481 u14 14),Z1511,Z2488,Z3827⟩,⟨(R u78 Z722 78),Z1729,(R Z2803 u120 120),Z3995⟩,⟨(R u91 Z980 91),(R u37 Z1969 37),(R u63 Z3231 63),Z4116⟩⟩,⟨⟨Z173,Z1222,(R u101 Z2322 101),Z3656⟩,⟨Z505,(R u78 Z1543 78),(R Z2589 u122 122),Z3877⟩,⟨(R u78 Z815 78),Z1782,(R u56 (R Z2882 u52 52) 56),Z4019⟩,⟨(R Z1037 u92 92),(R u56 (R u36 Z2017 36) 56),Z3325,Z4146⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1085 21),Z2124,Z3439⟩,⟨Z359,(R (R Z1311 u28 28) u58 58),(R u78 Z2373 78),Z3722⟩,⟨(R Z587 u44 44),(R Z1630 u64 64),Z2688,Z3911⟩,⟨Z896,(R u101 Z1891 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R Z2196 u59 59),Z3517⟩,⟨(R u65 Z446 65),Z1447,(R u112 Z2473 112),Z3780⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1678 1) 37),(R u56 Z2765 56),Z3935⟩,⟨Z930,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),Z4087⟩⟩,⟨⟨Z141,(R u56 Z1195 56),(R u112 Z2262 112),Z3617⟩,⟨(R u78 Z491 78),Z1527,Z2537,Z3831⟩,⟨(R u15 Z731 15),Z1756,(R u56 Z2813 56),Z4001⟩,⟨Z990,(R u37 Z1974 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4121 u60 60)⟩⟩,⟨⟨Z181,(R Z1232 u120 120),Z2346,Z3665⟩,⟨Z516,Z1553,Z2594,Z3881⟩,⟨(R u112 (R u78 Z819 78) 112),Z1811,(R u57 Z2924 57),Z4024⟩,⟨(R u21 Z1044 21),(R u112 Z2052 112),Z3333,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4165 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R u57 Z2074 57),Z3375⟩,⟨(R u78 Z284 78),(R u121 Z1268 121),(R u112 Z2356 112),Z3684⟩,⟨(R u15 Z530 15),(R u63 (R u15 Z1563 15) 63),(R (R Z2619 u52 52) u59 59),Z3886⟩,⟨Z830,(R u36 Z1825 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1108 85),(R (R Z2143 u44 44) u58 58),Z3491⟩,⟨Z400,(R (R Z1336 u92 92) u122 122),(R u15 Z2395 15),Z3742⟩,⟨Z598,Z1642,Z2700,Z3921⟩,⟨Z903,(R u101 Z1898 101),(R u57 Z3111 57),Z4069⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),(R Z2219 u123 123),Z3525⟩,⟨Z462,(R u85 Z1488 85),(R u112 Z2480 112),Z3787⟩,⟨(R u78 Z710 78),Z1712,Z2770,Z3983⟩,⟨Z943,(R u101 Z1938 101),Z3192,Z4093⟩⟩,⟨⟨(R u36 Z156 36),(R u56 Z1202 56),(R u37 Z2281 37),Z3639⟩,⟨(R u78 Z498 78),(R u78 Z1536 78),(R (R Z2565 u52 52) u58 58),Z3861⟩,⟨(R u15 Z748 15),Z1765,Z2851,Z4007⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1988 101),(R u112 Z3309 112),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),Z3397⟩,⟨(R u78 Z291 78),(R u121 Z1280 121),(R u78 Z2362 78),Z3712⟩,⟨Z547,(R u91 Z1584 91),(R Z2642 u123 123),Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2942 121),Z4037⟩⟩,⟨⟨(R u65 Z66 65),Z1128,(R Z2168 u122 122),Z3505⟩,⟨Z404,(R (R Z1340 u92 92) u122 122),(R u63 (R u15 Z2402 15) 63),Z3763⟩,⟨(R Z614 u92 92),Z1656,(R u37 (R u21 Z2720 21) 37),Z3926⟩,⟨Z920,(R u37 Z1906 37),(R u121 Z3137 121),Z4074⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),(R u112 Z2250 112),Z3566⟩,⟨Z474,Z1501,(R u112 Z2485 112),Z3816⟩,⟨(R u78 Z719 78),(R u36 Z1726 36),Z2797,Z3990⟩,⟨(R u91 Z967 91),(R u37 Z1959 37),(R Z3207 u122 122),Z4099⟩⟩,⟨⟨(R u36 Z160 36),Z1216,(R u101 Z2310 101),Z3652⟩,⟨(R u78 Z502 78),(R u78 Z1540 78),Z2583,Z3874⟩,⟨(R u15 Z783 15),(R u36 Z1773 36),(R u56 Z2875 56),Z4013⟩,⟨Z1025,(R u101 Z1998 101),Z3319,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),(R u121 Z2109 121),Z3434⟩,⟨(R Z323 u5 5),Z1296,(R u112 Z2369 112),Z3718⟩,⟨(R Z560 u79 79),(R Z1627 u28 28),Z2675,Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z3095,Z4043⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1132 21),(R (R Z2193 u44 44) u59 59),Z3512⟩,⟨(R u65 Z434 65),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u112 Z2464 112),Z3775⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3932⟩,⟨Z925,(R u37 Z1911 37),Z3166,Z4082⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1191 56),(R u112 Z2256 112),Z3614⟩,⟨(R u78 Z486 78),Z1513,(R u57 Z2490 57),Z3828⟩,⟨(R u78 Z723 78),Z1732,Z2806,Z3996⟩,⟨(R u91 Z982 91),(R u37 Z1970 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4117⟩⟩,⟨⟨Z175,Z1225,Z2325,Z3658⟩,⟨Z509,Z1544,(R Z2591 u122 122),Z3878⟩,⟨(R u112 (R u78 Z816 78) 112),Z1791,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4020⟩,⟨Z1038,(R u56 (R u36 Z2023 36) 56),Z3327,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1103 85),Z2135,Z3445⟩,⟨Z378,(R (R Z1312 u28 28) u58 58),(R u78 Z2374 78),Z3724⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R (R Z2694 u100 100) u120 120),Z3913⟩,⟨Z897,(R u101 Z1892 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4048⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2205,Z3519⟩,⟨(R u65 Z447 65),(R u21 Z1449 21),(R u112 Z2474 112),Z3782⟩,⟨(R u78 Z654 78),(R u101 (R u65 Z1692 65) 101),(R u56 Z2766 56),(R Z3937 u60 60)⟩,⟨Z932,(R u101 Z1933 101),(R (R Z3180 u58 58) u64 64),Z4088⟩⟩,⟨⟨Z149,(R u56 Z1197 56),Z2265,Z3618⟩,⟨(R u78 Z492 78),(R u78 Z1529 78),Z2541,Z3832⟩,⟨(R u15 Z734 15),Z1757,(R u63 (R u56 Z2814 56) 63),Z4002⟩,⟨Z992,Z1983,(R u63 (R Z3237 u59 59) 63),Z4122⟩⟩,⟨⟨Z184,Z1235,(R Z2350 u48 48),Z3666⟩,⟨(R u15 Z517 15),(R u15 Z1556 15),Z2607,Z3882⟩,⟨Z820,(R Z1813 u100 100),(R u57 Z2925 57),Z4026⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2060 u100 100) u120 120),Z3335,(R Z4156 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u57 Z2076 57),Z3378⟩,⟨(R u78 Z287 78),(R u121 Z1271 121),(R u112 Z2358 112),Z3707⟩,⟨(R u91 Z541 91),(R u63 (R u15 Z1569 15) 63),(R Z2620 u59 59),Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1831 36),(R u121 Z2939 121),Z4032⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1109 85),(R Z2164 u122 122),Z3495⟩,⟨Z401,(R (R Z1337 u92 92) u122 122),(R u63 (R u15 Z2398 15) 63),Z3746⟩,⟨Z600,(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),Z3922⟩,⟨Z904,(R u101 Z1901 101),(R u57 Z3112 57),Z4071⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1166 85),(R Z2220 u123 123),Z3545⟩,⟨Z463,(R u85 Z1490 85),(R u112 Z2482 112),Z3789⟩,⟨(R u78 Z714 78),(R u36 Z1723 36),Z2771,Z3984⟩,⟨Z946,(R u101 Z1939 101),Z3193,Z4094⟩⟩,⟨⟨(R u36 Z157 36),Z1203,(R u37 Z2284 37),Z3644⟩,⟨Z499,Z1537,(R (R Z2567 u52 52) u58 58),Z3866⟩,⟨(R u15 Z749 15),(R u36 Z1770 36),(R (R Z2856 u120 120) u127 127),Z4008⟩,⟨Z1016,(R u101 Z1995 101),(R (R Z3312 u120 120) u127 127),(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u121 Z2100 121),Z3412⟩,⟨(R Z296 u69 69),Z1288,(R u112 Z2366 112),Z3713⟩,⟨(R u91 Z548 91),(R (R Z1603 u79 79) u127 127),(R Z2644 u123 123),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2943 121),Z4039⟩⟩,⟨⟨(R u65 Z67 65),Z1129,(R Z2169 u122 122),Z3508⟩,⟨Z405,(R u91 Z1384 91),(R u112 Z2409 112),Z3769⟩,⟨(R Z615 u92 92),(R Z1657 u92 92),(R u101 (R u85 Z2736 85) 101),Z3927⟩,⟨Z922,(R u37 Z1907 37),(R u121 Z3138 121),(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z125 65),Z1182,Z2252,Z3568⟩,⟨Z475,Z1504,(R u112 Z2486 112),Z3823⟩,⟨(R u78 Z720 78),(R u36 Z1727 36),Z2798,Z3991⟩,⟨(R u91 Z970 91),(R u37 Z1960 37),(R Z3209 u122 122),Z4100⟩⟩,⟨⟨(R u36 Z161 36),Z1219,(R u101 Z2313 101),Z3653⟩,⟨(R u78 Z503 78),Z1541,Z2586,Z3875⟩,⟨(R u15 Z785 15),(R u36 Z1774 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4014⟩,⟨Z1028,(R u101 Z2000 101),Z3321,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),Z2112,Z3436⟩,⟨Z333,Z1305,(R u112 (R u78 Z2370 78) 112),Z3719⟩,⟨Z565,(R (R Z1628 u28 28) u64 64),Z2677,Z3908⟩,⟨Z883,(R u101 Z1889 101),(R (R Z3099 u122 122) u123 123),Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),Z3514⟩,⟨(R u65 Z441 65),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u112 Z2467 112),Z3776⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 (R u1 Z1672 1) 37),Z2753,Z3933⟩,⟨Z927,(R u37 Z1913 37),Z3168,Z4083⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1192 56),Z2259,Z3615⟩,⟨Z488,Z1515,Z2511,Z3829⟩,⟨(R u15 Z725 15),Z1737,(R u63 (R u56 Z2811 56) 63),Z3997⟩,⟨Z985,(R u37 Z1971 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4118⟩⟩,⟨⟨Z178,(R Z1230 u120 120),Z2329,Z3660⟩,⟨Z512,(R u78 Z1545 78),(R Z2592 u122 122),Z3879⟩,⟨(R u78 Z817 78),Z1808,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4021⟩,⟨(R Z1039 u92 92),(R u56 (R u36 Z2030 36) 56),Z3328,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R (R Z2138 u44 44) u58 58),Z3460⟩,⟨Z379,(R Z1313 u58 58),(R u78 Z2375 78),Z3733⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),(R (R Z2696 u100 100) u120 120),(R Z3915 u60 60)⟩,⟨Z898,(R u101 Z1894 101),(R (R Z3104 u92 92) u122 122),Z4065⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1156 85),Z2211,Z3521⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),(R u112 Z2475 112),Z3783⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),(R u56 Z2767 56),Z3938⟩,⟨Z934,(R u101 Z1934 101),(R (R Z3181 u58 58) u64 64),Z4089⟩⟩,⟨⟨(R u36 Z150 36),Z1199,(R u112 Z2268 112),Z3619⟩,⟨Z495,Z1530,Z2560,Z3833⟩,⟨(R u15 Z736 15),Z1758,(R u63 (R u56 Z2815 56) 63),Z4003⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1985 101),(R u112 Z3302 112),Z4125⟩⟩,⟨⟨(R Z189 u100 100),(R u57 Z1242 57),(R (R Z2351 u14 14) u48 48),Z3668⟩,⟨(R u15 Z519 15),(R u63 Z1557 63),(R (R Z2615 u52 52) u59 59),Z3883⟩,⟨(R u112 Z821 112),(R Z1814 u100 100),(R u57 Z2926 57),Z4027⟩,⟨(R u85 Z1060 85),Z2064,Z3337,(R Z4157 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u57 Z2080 57),Z3388⟩,⟨(R u78 Z288 78),(R u121 (R u91 Z1274 91) 121),(R u112 (R u78 Z2359 78) 112),Z3708⟩,⟨Z542,(R u63 (R u15 Z1573 15) 63),Z2630,Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2940 121),Z4035⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R Z2166 u122 122),Z3500⟩,⟨Z402,(R (R Z1338 u92 92) u122 122),(R u63 Z2399 63),Z3747⟩,⟨(R Z612 u92 92),(R Z1654 u92 92),(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3117 57) 63),Z4072⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R Z2221 u123 123),Z3563⟩,⟨Z469,(R u85 Z1493 85),(R u112 Z2483 112),Z3791⟩,⟨(R u78 Z717 78),(R u36 Z1724 36),Z2778,Z3987⟩,⟨(R Z957 u27 27),(R u101 Z1941 101),(R Z3205 u122 122),(R Z4097 u60 60)⟩⟩,⟨⟨Z158,Z1213,(R u37 Z2285 37),Z3645⟩,⟨Z500,(R u78 Z1538 78),Z2579,Z3868⟩,⟨Z777,(R u36 Z1771 36),(R u56 Z2862 56),(R Z4011 u60 60)⟩,⟨Z1019,(R u101 Z1996 101),Z3317,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R u121 Z2102 121),Z3432⟩,⟨(R u15 Z305 15),Z1293,(R u112 Z2367 112),Z3715⟩,⟨(R u91 Z554 91),Z1606,(R Z2645 u123 123),Z3903⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),(R u121 Z2944 121),Z4040⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1130 21),Z2170,Z3509⟩,⟨Z406,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u112 Z2413 112),Z3773⟩,⟨(R Z616 u92 92),(R Z1658 u92 92),(R u101 (R u85 Z2742 85) 101),Z3929⟩,⟨Z923,(R u37 Z1908 37),(R Z3155 u127 127),Z4077⟩⟩,⟨⟨(R u65 Z126 65),Z1187,Z2253,Z3569⟩,⟨Z479,Z1507,(R u112 Z2487 112),Z3826⟩,⟨(R u78 Z721 78),(R u36 Z1728 36),(R Z2802 u120 120),Z3992⟩,⟨(R u91 Z971 91),(R u37 Z1961 37),(R Z3210 u122 122),Z4114⟩⟩,⟨⟨Z172,Z1220,(R u101 Z2320 101),Z3654⟩,⟨(R u78 Z504 78),(R u78 Z1542 78),(R Z2588 u122 122),Z3876⟩,⟨Z794,(R u36 Z1775 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4017⟩,⟨(R Z1036 u92 92),Z2011,Z3322,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1083 21),Z2117,Z3437⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1310 u28 28) u58 58),(R u112 (R u78 Z2371 78) 112),Z3721⟩,⟨(R Z586 u28 28),(R (R Z1629 u28 28) u64 64),Z2682,Z3910⟩,⟨Z894,(R u101 Z1890 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4045⟩⟩,⟨⟨Z88,(R u21 Z1140 21),(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨(R u65 Z443 65),(R (R u91 Z1393 91) u123 123),(R u112 Z2471 112),Z3778⟩,⟨(R u78 Z650 78),(R u37 (R u1 Z1677 1) 37),(R u56 Z2764 56),Z3934⟩,⟨Z929,(R u37 Z1915 37),Z3178,Z4084⟩⟩,⟨⟨(R u65 Z130 65),Z1193,(R u112 Z2261 112),Z3616⟩,⟨Z489,Z1518,(R u121 Z2516 121),Z3830⟩,⟨(R u15 Z730 15),Z1755,(R u56 Z2812 56),Z3998⟩,⟨Z989,(R u37 Z1972 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4119⟩⟩,⟨⟨Z179,(R Z1231 u120 120),Z2335,Z3661⟩,⟨(R u15 Z513 15),(R u78 Z1546 78),(R Z2593 u122 122),Z3880⟩,⟨(R u112 (R u78 Z818 78) 112),Z1809,(R u57 Z2923 57),Z4023⟩,⟨(R Z1040 u92 92),(R u112 Z2046 112),Z3331,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3467⟩,⟨Z391,(R (R Z1314 u28 28) u58 58),Z2382,Z3735⟩,⟨(R (R Z590 u28 28) u44 44),Z1634,(R (R Z2698 u100 100) u120 120),Z3916⟩,⟨Z899,(R u101 Z1895 101),Z3105,Z4066⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),Z2214,Z3522⟩,⟨Z455,(R u85 Z1481 85),(R u112 Z2477 112),Z3784⟩,⟨(R u78 Z708 78),(R u101 (R u65 Z1703 65) 101),(R u56 Z2768 56),Z3981⟩,⟨Z936,(R u101 Z1936 101),(R Z3182 u64 64),Z4090⟩⟩,⟨⟨(R u36 Z151 36),(R u56 Z1200 56),Z2276,Z3620⟩,⟨(R u78 Z496 78),(R u78 Z1532 78),(R (R Z2562 u52 52) u58 58),Z3835⟩,⟨(R u15 Z743 15),(R Z1760 u100 100),(R u63 Z2823 63),Z4004⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1986 101),Z3303,Z4126⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1245 57),(R (R Z2353 u14 14) u48 48),Z3670⟩,⟨Z521,(R u15 Z1561 15),(R (R Z2616 u52 52) u59 59),Z3884⟩,⟨(R u112 Z822 112),(R u36 Z1819 36),(R u57 Z2927 57),Z4028⟩,⟨(R u85 Z1062 85),(R u57 Z2067 57),Z3339,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
