import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2696690 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107989974287311014) (lf 69825498701911) (lf 3178789)) (node (lf 6493974569610265067656) (lf 565315) (lf 57731273252903) (lf 117657408552976)) (node (lf 1351717) (lf 6241787981) (lf 140203773452463) (lf 138550545711156)) (node (lf 15906218125) (lf 46734747664404) (lf 68727664902236) (lf 138555109113976))) (node (node (lf 4630683653) (lf 12819341499) (lf 17114587355) (lf 3326271)) (node (lf 47832446984211) (lf 15369674949) (lf 9076870067985174806694) (lf 15033663584)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1007667) (lf 15033172035)) (node (lf 11745419407) (lf 135254360342726) (lf 69827176546366) (lf 11745419407))) (node (node (lf 13356032135) (lf 139100906021021) (lf 1153045214564942032) (lf 3178833)) (node (lf 14698373275) (lf 15503909063) (lf 893035) (lf 15302156388)) (node (lf 101716705222821) (lf 16040714383) (lf 16712130791) (lf 136353669906516)) (node (lf 3959873587) (lf 53332555817045) (lf 141304224751841) (lf 3959873587))) (node (node (lf 1207006482650996740) (lf 12819325111) (lf 59930162274341) (lf 3342701)) (node (lf 1319069) (lf 647245) (lf 68726792429613) (lf 1376363)) (node (lf 3288703013) (lf 6107603027) (lf 2056315) (lf 138553498501216)) (node (lf 846777897163571364) (lf 123709890928845) (lf 3178761) (lf 846777897163571364)))) (node (node (node (lf 1106053) (lf 136901614297269) (lf 12913153249393756520526) (lf 3211559)) (node (lf 7674638256168252833928) (lf 1614019) (lf 495453140528414790) (lf 136349106503696)) (node (lf 10773348927598900822020) (lf 5167947789) (lf 1144045712696787118) (lf 117659958689846)) (node (lf 4228259887) (lf 14295908548) (lf 141304224653533) (lf 4228259887))) (node (node (lf 13221568645) (lf 9224227824150620029082) (lf 17114587343) (lf 3293509)) (node (lf 12349341832) (lf 125907840311429) (lf 8121032807) (lf 1925276)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 2056439) (lf 876611)) (node (lf 16040452239) (lf 6241869907) (lf 141304358887647) (lf 16040452239))) (node (node (lf 9731907719) (lf 139100905906333) (lf 1153045214430625952) (lf 3277149)) (node (lf 990895282853224602) (lf 127008023044231) (lf 1941739) (lf 16644333688)) (node (lf 8560081976655523119240) (lf 6510223437) (lf 17114783959) (lf 125358687682646)) (node (lf 12148170899) (lf 68725987057749) (lf 141304157634784) (lf 12148170899))) (node (node (lf 112710479126669) (lf 140200551833775) (lf 486444291670442020) (lf 3252619)) (node (lf 1843361) (lf 876623) (lf 139104127393965) (lf 17047027838)) (node (lf 3020201997) (lf 102157552558725185994768402) (lf 8523833435) (lf 15772450916)) (node (lf 103366442524836) (lf 123709890863261) (lf 3227925) (lf 103366442524836)))) (node (node (node (lf 1204359) (lf 12416622761) (lf 123710025162959) (lf 3162411)) (node (lf 3025491222364862709779) (lf 1613893) (lf 495452590436827174) (lf 1335452)) (node (lf 125906229469349) (lf 14832771277) (lf 7315726385) (lf 12214689846)) (node (lf 7449468967) (lf 52232641372183) (lf 1153060609606910140) (lf 7449468967))) (node (node (lf 882795696314450053) (lf 68723570860085) (lf 53332690051105) (lf 3293511)) (node (lf 12349341832) (lf 56630687948871) (lf 128108608659625) (lf 1376291)) (node (lf 100616656707719) (lf 7449862223) (lf 2056419) (lf 17046683715)) (node (lf 401453) (lf 4501428942933745877018) (lf 9445881521099734106302) (lf 401453))) (node (node (lf 9731907717) (lf 4228341815) (lf 15504023779) (lf 3211615)) (node (lf 122056529363086) (lf 15638077639) (lf 1941613) (lf 12215189558)) (node (lf 483373) (lf 15101206735) (lf 16577650871) (lf 136353804124246)) (node (lf 6863008549520194945170) (lf 12839492374438441861196) (lf 3219847) (lf 6863008549520194945170))) (node (node (lf 9731956871) (lf 4228358177) (lf 130307497435301) (lf 3342715)) (node (lf 15100813457) (lf 1679555) (lf 8523735143) (lf 116560312827956)) (node (lf 11879686309) (lf 14698602707) (lf 17114833147) (lf 15435915366)) (node (lf 34088551858198) (lf 139103053717661) (lf 3277079) (lf 34088551858198)))) (node (node (node (lf 1597587) (lf 4228358203) (lf 15101321423) (lf 3309867)) (node (lf 46732801122323) (lf 11953940561512599404548) (lf 9076870068535266394278) (lf 1278019)) (node (lf 125905692565637) (lf 13758931085) (lf 60480119504944) (lf 139650191573046)) (node (lf 11879702695) (lf 51682885550102) (lf 2089087) (lf 11879702695))) (node (node (lf 4765048839) (lf 68723570810925) (lf 53332622934048) (lf 3244363)) (node (lf 10537361555) (lf 12027736546106338197510) (lf 16712016101) (lf 1597603)) (node (lf 127005338427527) (lf 14966972615) (lf 1859763) (lf 125358553464916)) (node (lf 1466419) (lf 14967070875) (lf 9408965512754617893054) (lf 1466419))) (node (node (lf 11342585993) (lf 8523341871) (lf 59930162520101) (lf 3342687)) (node (lf 122058542629006) (lf 1044949476048404616) (lf 8389501005) (lf 14362673238)) (node (lf 1532079) (lf 15101206673) (lf 1153058410315186360) (lf 126458870415456)) (node (lf 32988906012692) (lf 123709890977949) (lf 3293443) (lf 32988906012692))) (node (node (lf 13892968591) (lf 4161241120) (lf 1062975421309026468) (lf 98965710602256)) (node (lf 1351843) (lf 1794243) (lf 69826438291535) (lf 126455917625396)) (node (lf 11611185293) (lf 1744981) (lf 17114816699) (lf 16643981419)) (node (lf 855785096552530086) (lf 1826911) (lf 3293467) (lf 855785096552530086))))) (node (node (node (node (lf 155653) (lf 1107989974220161190) (lf 69825498701903) (lf 3227941)) (node (lf 7674566190327676371080) (lf 581699) (lf 61029808365639) (lf 123154966773776)) (node (lf 55528894341157) (lf 7315529805) (lf 131407143362735) (lf 139650057355316)) (node (lf 8707709976289488437388) (lf 50583239688212) (lf 68727664902204) (lf 139654620758136))) (node (node (lf 4630814725) (lf 12685107355) (lf 140202699579599) (lf 3350935)) (node (lf 47832446984199) (lf 14295801989) (lf 1908841) (lf 15302099044)) (node (lf 56628540203047) (lf 1695823) (lf 811091) (lf 15033983072)) (node (lf 16040452263) (lf 135254830145734) (lf 69827176415294) (lf 16040452263))) (node (node (lf 891803995215036551) (lf 103915996946589) (lf 1013431976714698912) (lf 3277139)) (node (lf 981886983818403986) (lf 14430036103) (lf 909419) (lf 15436374118)) (node (lf 128104447385737) (lf 8781650092566125265038) (lf 16712130775) (lf 138552693194836)) (node (lf 3691405331) (lf 68725987057755) (lf 141304291885304) (lf 3691405331))) (node (node (lf 86321394720901) (lf 140200551866551) (lf 486445941139456068) (lf 3211631)) (node (lf 10805813393) (lf 745549) (lf 110016824868412175078228012) (lf 1925288)) (node (lf 4094042157) (lf 5704933395) (lf 8523849851) (lf 139653010145376)) (node (lf 103366442524850) (lf 139103322218709) (lf 3211529) (lf 103366442524850)))) (node (node (node (lf 1204357) (lf 12416639145) (lf 12913288357932669026382) (lf 3227943)) (node (lf 1543675923) (lf 1630403) (lf 495453140528414758) (lf 138548129792016)) (node (lf 99517413531813) (lf 7315628109) (lf 7449976913) (lf 123157516910646)) (node (lf 7449485359) (lf 120960574963908) (lf 141304224653501) (lf 7449485359))) (node (node (lf 11074117765) (lf 1548349) (lf 9371954918371161194702) (lf 3342661)) (node (lf 1310856) (lf 125908377182341) (lf 8121032805) (lf 16644276344)) (node (lf 100617059377319) (lf 6375989319) (lf 2023651) (lf 16643981379)) (node (lf 8781505959783715618958) (lf 8255152219) (lf 141304358887615) (lf 8781505959783715618958))) (node (node (lf 11342520455) (lf 851282596235411612) (lf 1859683) (lf 3293533)) (node (lf 8117414157133615939724) (lf 8486466157489704943750) (lf 1958123) (lf 16912769148)) (node (lf 8560118005452542083208) (lf 53331750395921) (lf 17114783927) (lf 126458199326806)) (node (lf 12550856883) (lf 68725987057741) (lf 3162371) (lf 12550856883))) (node (node (lf 95118293049477) (lf 17114325175) (lf 486445941139210276) (lf 3187075)) (node (lf 15100813457) (lf 876635) (lf 1067481769849749676) (lf 100067638165556)) (node (lf 7315234853) (lf 14430150867) (lf 8523833403) (lf 136354743648356)) (node (lf 1499191) (lf 139103322218653) (lf 3277077) (lf 1499191)))) (node (node (node (lf 1335431) (lf 16711622837) (lf 140202833862871) (lf 3195179)) (node (lf 12013756563) (lf 55531042086981) (lf 128108608413863) (lf 1376412)) (node (lf 125905424130181) (lf 15906513101) (lf 60480388137040) (lf 15772074038)) (node (lf 4228243471) (lf 51682885648454) (lf 1153060609606779068) (lf 4228243471))) (node (node (lf 1105927) (lf 4094074925) (lf 53332689952801) (lf 3342663)) (node (lf 12349341832) (lf 56630151012359) (lf 16712016103) (lf 1376419)) (node (lf 127005875314855) (lf 14027448519) (lf 2056403) (lf 17047249022)) (node (lf 401425) (lf 14967087323) (lf 9445881521099733975230) (lf 401425))) (node (node (lf 9731907717) (lf 8523341883) (lf 8634112179769926238370) (lf 3244383)) (node (lf 122058542678170) (lf 14027382921) (lf 8389501029) (lf 1376323)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 2039929) (lf 138552827412566)) (node (lf 1482805) (lf 12839492372788973043788) (lf 3227907) (lf 1482805))) (node (node (lf 11745239183) (lf 4228259873) (lf 1062977070778040516) (lf 10470162448)) (node (lf 303139) (lf 1794253) (lf 7449927759) (lf 117659824472116)) (node (lf 12685025453) (lf 14430134419) (lf 16980599003) (lf 136354877866086)) (node (lf 30239925518358) (lf 139103053652125) (lf 3293463) (lf 30239925518358)))) (node (node (node (lf 873787397950718084) (lf 8254890043) (lf 17114603743) (lf 3326251)) (node (lf 46732801122309) (lf 14295867589) (lf 8781695141208057757862) (lf 1597596)) (node (lf 125906229436549) (lf 15906611405) (lf 59380607877168) (lf 14227767363)) (node (lf 12819243183) (lf 1108007568553951430) (lf 69827243532351) (lf 12819243183))) (node (node (lf 11208302727) (lf 11658900734477227950124) (lf 53332622835744) (lf 3260747)) (node (lf 12550643867) (lf 14430101703) (lf 15638241449) (lf 14228414548)) (node (lf 127005875298439) (lf 16040714439) (lf 1728691) (lf 126458065109076)) (node (lf 3691421747) (lf 14698569883) (lf 141304359002361) (lf 3691421747))) (node (node (lf 1187977) (lf 69823216705591) (lf 55531981545509) (lf 3309923)) (node (lf 1318945) (lf 127556637982856) (lf 8389500973) (lf 15033761888)) (node (lf 1925295) (lf 1008921229322190992) (lf 140754200477880) (lf 15033262176)) (node (lf 29140413874196) (lf 139103053766869) (lf 3318163) (lf 29140413874196))) (node (node (lf 927837190414786694) (lf 34088887386144) (lf 1062977070777794724) (lf 100065222246416)) (node (lf 1368227) (lf 1053962173398220994) (lf 69826438291503) (lf 12080472116)) (node (lf 15906218149) (lf 51132995510293) (lf 2072701) (lf 16644923512)) (node (lf 9076653869361651925158) (lf 53332690034775) (lf 3326235) (lf 9076653869361651925158))))) (node (node (node (node (lf 155655) (lf 101717107974313) (lf 69825364451415) (lf 3260709)) (node (lf 7674638256168252850316) (lf 680003) (lf 56631493189671) (lf 125353990062096)) (node (lf 55528894275589) (lf 6241755205) (lf 140203773255855) (lf 13087719478)) (node (lf 1433647) (lf 120960574963908) (lf 68727664771132) (lf 139654889193596))) (node (node (lf 9463472261) (lf 12550824091) (lf 14967038159) (lf 3178821)) (node (lf 1252030384766599174) (lf 15369543813) (lf 7047274597) (lf 15436316774)) (node (lf 56628540137479) (lf 5436465223) (lf 679987) (lf 15302418532)) (node (lf 12819226767) (lf 1108007568553951430) (lf 69826371108926) (lf 12819226767))) (node (node (lf 145136138895364) (lf 139100905971885) (lf 1153045214564941984) (lf 3178845)) (node (lf 846764701413228684) (lf 15503777927) (lf 876643) (lf 1335403)) (node (lf 6789194545579406164104) (lf 1712209) (lf 16712130743) (lf 139652204838996)) (node (lf 12282405043) (lf 68725718605909) (lf 141304291885280) (lf 12282405043))) (node (node (lf 112709673787525) (lf 17114325179) (lf 486445941139456036) (lf 3285391)) (node (lf 15100813469) (lf 876621) (lf 139104127590605) (lf 16644374648)) (node (lf 7315267629) (lf 6107619411) (lf 8389615707) (lf 126459138850916)) (node (lf 101167217918116) (lf 123709890928797) (lf 3244301) (lf 101167217918116)))) (node (node (node (lf 1335429) (lf 136901614297257) (lf 123710025195735) (lf 3309863)) (node (lf 3422724115) (lf 1728707) (lf 468430992672604198) (lf 139647641436176)) (node (lf 125905692598437) (lf 6241755149) (lf 7449976881) (lf 125356540198966)) (node (lf 4228243495) (lf 14765695172) (lf 139104127525053) (lf 4228243495))) (node (node (lf 13221601413) (lf 4094124085) (lf 1843297) (lf 3211591)) (node (lf 1507488) (lf 8412670172895966150788) (lf 136904835916005) (lf 16912711804)) (node (lf 96218610196615) (lf 7449731143) (lf 2023635) (lf 16644595832)) (node (lf 1450033) (lf 6376087635) (lf 141304358756543) (lf 1450033))) (node (node (lf 1122439) (lf 1135011022429913260) (lf 6913040483) (lf 3342685)) (node (lf 990895282853224588) (lf 14027382981) (lf 1925347) (lf 17046986878)) (node (lf 8560118009301034123400) (lf 6510223377) (lf 16577781975) (lf 14362173526)) (node (lf 12282388627) (lf 68725718556749) (lf 3187075) (lf 12282388627))) (node (node (lf 112711552966797) (lf 17114325167) (lf 130307766132933) (lf 3219847)) (node (lf 10805813393) (lf 12175328519692063703106) (lf 1135037413930401964) (lf 12080144436)) (node (lf 7315365933) (lf 14698586323) (lf 8255135803) (lf 138553766936676)) (node (lf 30239992635415) (lf 139103053717709) (lf 3293461) (lf 30239992635415)))) (node (node (node (lf 1597575) (lf 16711622825) (lf 15101321431) (lf 3244331)) (node (lf 14161240211) (lf 55531042021381) (lf 131407143297191) (lf 12080873524)) (node (lf 99517413499013) (lf 14832738501) (lf 60480388137008) (lf 136351656640566)) (node (lf 7449600047) (lf 51682885648406) (lf 1139548160517701820) (lf 7449600047))) (node (node (lf 2617434119) (lf 8389107765) (lf 53332555735073) (lf 3162443)) (node (lf 155035032051730) (lf 56630687883271) (lf 136904835915945) (lf 12080930868)) (node (lf 127004935774343) (lf 14966989007) (lf 2056371) (lf 117661971955796)) (node (lf 97318524493969) (lf 16846135515) (lf 9445881521099197104318) (lf 97318524493969))) (node (node (lf 11342520453) (lf 4228309039) (lf 1876069) (lf 3293535)) (node (lf 999903581619568782) (lf 127557309087940) (lf 7315693645) (lf 1597608)) (node (lf 1433773) (lf 15101206733) (lf 141303956185273) (lf 139652339056726)) (node (lf 33538661720085) (lf 123709890978005) (lf 3252619) (lf 33538661720085))) (node (node (lf 13892722831) (lf 4094042145) (lf 1062977070778040484) (lf 10939924496)) (node (lf 319523) (lf 1695939) (lf 7449927727) (lf 123157382692916)) (node (lf 15906250925) (lf 14698569875) (lf 16980598971) (lf 138553901154406)) (node (lf 34088551759894) (lf 9298167940976811344076) (lf 3326231) (lf 34088551759894)))) (node (node (node (lf 1089541) (lf 4228341787) (lf 140202699612375) (lf 3326269)) (node (lf 1243022085866012676) (lf 15369609413) (lf 9076843046387410583718) (lf 14228357204)) (node (lf 6641602578041397330052) (lf 14832738445) (lf 1007715) (lf 14228676692)) (node (lf 16040468655) (lf 122060220809414) (lf 69826438225983) (lf 16040468655))) (node (node (lf 13355786375) (lf 103916399665309) (lf 53332488618016) (lf 3293515)) (node (lf 14698127515) (lf 15503843527) (lf 16712016041) (lf 14362632278)) (node (lf 6715398561535624495238) (lf 13893165199) (lf 1126035161941164210) (lf 14227955796)) (node (lf 3959857203) (lf 9224371956933029675162) (lf 141304359002337) (lf 3959857203))) (node (node (lf 11342585993) (lf 69823216672815) (lf 59930430971973) (lf 3342691)) (node (lf 6509830161) (lf 127557309087880) (lf 7315497005) (lf 15302197348)) (node (lf 1053944579064430754) (lf 1728595) (lf 136905708339384) (lf 15772418144)) (node (lf 32988905898004) (lf 121510733455517) (lf 3326211) (lf 32988905898004))) (node (node (lf 1187857) (lf 4161142816) (lf 1892455) (lf 13087408144)) (node (lf 1466531) (lf 1679437) (lf 110621361574202983892762670) (lf 15772057652)) (node (lf 12684992653) (lf 50583239802948) (lf 68727732019293) (lf 16912449643)) (node (lf 1107989974287311026) (lf 69825498701915) (lf 3211553) (lf 1107989974287311026))))) (node (node (node (node (lf 9518817198302440767492) (lf 12416639157) (lf 69825364418639) (lf 3309861)) (node (lf 7674638256168252850312) (lf 811075) (lf 61029808136231) (lf 15771762704)) (node (lf 10773348923200854310916) (lf 7315497029) (lf 1076488969238724782) (lf 116560447045686)) (node (lf 3288719399) (lf 14765695186) (lf 68726725247036) (lf 3288719399))) (node (node (lf 11074084997) (lf 16845856923) (lf 17114587351) (lf 3227973)) (node (lf 1252047976952643590) (lf 117111747289221) (lf 66527500755045) (lf 1278059)) (node (lf 10846928735012479320070) (lf 6376005711) (lf 67076786634802) (lf 15436636262)) (node (lf 16040583343) (lf 6376104027) (lf 141304358985967) (lf 16040583343))) (node (node (lf 9731907719) (lf 139100905971869) (lf 1153045214564843680) (lf 3244381)) (node (lf 990879889489084556) (lf 127007486173319) (lf 1007723) (lf 1925283)) (node (lf 8560118009301034123428) (lf 6510223439) (lf 17114783975) (lf 123159664394326)) (node (lf 12550840499) (lf 53332555767885) (lf 141304291852512) (lf 12550840499))) (node (node (lf 95118293082253) (lf 12819292335) (lf 468429893160960036) (lf 3342703)) (node (lf 1319057) (lf 745551) (lf 139104127590573) (lf 16912810108)) (node (lf 4094009381) (lf 5839151123) (lf 8389615675) (lf 15301697636)) (node (lf 103366241173668) (lf 139103322218701) (lf 3178773) (lf 103366241173668)))) (node (node (node (lf 1597573) (lf 16711622839) (lf 15101321435) (lf 3326247)) (node (lf 5570207763) (lf 1859779) (lf 495453140528185382) (lf 1277987)) (node (lf 99517145063557) (lf 14027432133) (lf 7449747505) (lf 126456051843126)) (node (lf 3154436111) (lf 1761367) (lf 1153060609606910172) (lf 3154436111))) (node (node (lf 13221798021) (lf 8389107771) (lf 53332690051153) (lf 3227975)) (node (lf 1507464) (lf 1630279) (lf 15638257893) (lf 17046929534)) (node (lf 127005338443943) (lf 5302181903) (lf 2023603) (lf 16912449603)) (node (lf 401455) (lf 8255168603) (lf 9445881521099734106334) (lf 401455))) (node (node (lf 11342520455) (lf 1564735) (lf 106993846205060452603936802) (lf 3162463)) (node (lf 104464343318670) (lf 13356277897) (lf 2056427) (lf 12080971828)) (node (lf 8560118009301034107016) (lf 12396644407632502292496) (lf 16577781943) (lf 15772336214)) (node (lf 12550824083) (lf 12839366271999406669900) (lf 3195139) (lf 12550824083))) (node (node (lf 918828891648401540) (lf 4228358193) (lf 128108474179749) (lf 3309947)) (node (lf 15100813469) (lf 1695949) (lf 1957999) (lf 13087703092)) (node (lf 3984766962290204639244) (lf 14295916691) (lf 114248139091603012690067514) (lf 139653278580836)) (node (lf 34088551858214) (lf 121510330736797) (lf 3211543) (lf 34088551858214)))) (node (node (node (lf 1335443) (lf 1116994424628740264) (lf 140202833862863) (lf 3260715)) (node (lf 115460667555987) (lf 11953868503918561476612) (lf 9076870068535266394310) (lf 12215091254)) (node (lf 125906229502117) (lf 15906480325) (lf 60480387940400) (lf 138550679928886)) (node (lf 4058562945784431820814) (lf 47834259308566) (lf 1153060608667254972) (lf 4058562945784431820814))) (node (node (lf 4764917767) (lf 8389107757) (lf 53332622934096) (lf 3195211)) (node (lf 155037179789339) (lf 12027664488512300269574) (lf 15638257833) (lf 12215148598)) (node (lf 127005875364007) (lf 16040730831) (lf 1859795) (lf 123159530176596)) (node (lf 97318390276241) (lf 14832853147) (lf 9445881518900173848766) (lf 97318390276241))) (node (node (lf 1122437) (lf 8523341879) (lf 59930162520133) (lf 3318163)) (node (lf 122058542678158) (lf 114362498449544) (lf 7315693613) (lf 14228455508)) (node (lf 1532077) (lf 14027432081) (lf 140754200477928) (lf 125359358771296)) (node (lf 32988906012708) (lf 139103322218715) (lf 3260675) (lf 32988906012708))) (node (node (lf 11745222791) (lf 4161241136) (lf 1044961022799544484) (lf 11275468816)) (node (lf 811043) (lf 1794255) (lf 8523735087) (lf 125356405981236)) (node (lf 12684992677) (lf 8043744303020015894674) (lf 17114816731) (lf 139653412798566)) (node (lf 105015777091751) (lf 9298167940976811278492) (lf 3162395) (lf 105015777091751)))) (node (node (node (lf 2483200005) (lf 8254906427) (lf 14967070935) (lf 3277119)) (node (lf 1243039678052057092) (lf 13758931077) (lf 9076870068535266164902) (lf 14362574934)) (node (lf 8412490009117514285188) (lf 15906480269) (lf 1007699) (lf 14362894422)) (node (lf 12819226791) (lf 135254830145746) (lf 69827176546398) (lf 12819226791))) (node (node (lf 11208351879) (lf 139100906021045) (lf 123710025113761) (lf 3342667)) (node (lf 14698111123) (lf 13893165191) (lf 1117020816129425576) (lf 15033720928)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 17114800375) (lf 15772319828)) (node (lf 3557187603) (lf 1810525) (lf 141304358969569) (lf 3557187603))) (node (node (lf 1384585) (lf 11732696719070832541742) (lf 57731139018789) (lf 3309933)) (node (lf 158336117121040) (lf 127557309071496) (lf 68726792429645) (lf 15436415078)) (node (lf 1417261) (lf 5839167571) (lf 140754200363192) (lf 136354475212896)) (node (lf 103916265447589) (lf 139103053766813) (lf 3350935) (lf 103916265447589))) (node (node (lf 2951695233922430500872) (lf 4026925088) (lf 61029942616135) (lf 116557896908816)) (node (lf 1859747) (lf 5436448837) (lf 140203773452495) (lf 136351522422836)) (node (lf 15906349229) (lf 50583239802900) (lf 68727731888189) (lf 17046683755)) (node (lf 1107986675685277862) (lf 53332690001999) (lf 3244321) (lf 1107986675685277862))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe4a2b7c4c70add 0x1c3a3c3c2b107fe 0xfc435547898952 0x7e429782008f17) (w 0x8060e281fc83f3 0x168a3c6c10f03d1 0xd7c1ca478f8ac6 0x160428f837c8f23)) (q (w 0x1e5628f85a28f27 0x6a3cbc4b705b1 0x1ba3ccc04d00ae 0x108c1cd479b8632) (w 0x6a403d479d8a92 0xc741d982fa8f3f 0x126218ec0c50192 0x16823d0c52f0a72))) (q (q (w 0x14840f847a389e2 0x1e9e29983868f4b 0x6ec0f847a98b1e 0x1eb62b8858e8f57) (w 0xe7a3d7c35f06fd 0x2e406247b18a92 0xe7429683a28f67 0xe8e20882bb073b)) (q (w 0x12223dac0e90161 0x12f42af47b7889a 0x18da3ddc2150f73 0x15c42c947bd8cda) (w 0x84410986e48f7f 0x15c412285928f83 0x12a428c47c38b7a 0x1f1e13581f88f8b)))) (q (q (q (w 0x1f262a5826b03f9 0x12723e5c4bb08e5 0x1f36160854d0266 0xe7a3e7c2c10741) (w 0x147c2cf47d1882a 0x1f5614d83848fa7 0x1f0436782150dfd 0x1f662b885908faf)) (q (w 0x168a3edc2c30739 0x17bc05247dd84ae 0x1f8607080ce8fbf 0x1f8e35582150d25) (w 0x7ba3f2c52f03c5 0xe320c7c193031e 0x38406841938536 0x1fa60dd81da8fcf))) (q (q (w 0x1fae1df84d10b29 0x1fb629f85430ea9 0x15723f7c4270739 0x17ca3f8c4bd0a8a) (w 0x4840f745db8bb6 0x1fce27887c48be7 0xbb430c86570c79 0x7240f147f582a6)) (q (w 0x1fe625e855c8fef 0x7a23fdc2c30035 0x177c30d47fd8216 0xdac1c3461b82a6) (w 0x20062a581fc8fff 0x1ec2401c2470b25 0x3840554805884e 0x20261f88386900f))))) (q (q (q (q (w 0x202e367820b0dd5 0x202c10882070da1 0x1a4c10586969017 0xb6c18782dc901b) (w 0x17d62ef85f4901f 0x6a408c17102b9 0x1c42396c6c90e5a 0x1c52409c6e10416)) (q (w 0x78a40ac20b042a 0x98c0ae4817848e 0x14fc2dd855884c7 0x1fee14587fa9033) (w 0x206e07c80fb0295 0x1f6a40ec35f0701 0x3bc055481f881a 0x208e20a839c9043))) (q (q (w 0x7fa412c5690b45 0xef2413c52d0a76 0x14941c048298ae6 0x186630c81528a4b) (w 0x20ae074841b088d 0x532416c3b70889 0x200a417c4b7026a 0x71440b483187d6)) (q (w 0x20ce2698586902f 0xe3241ac3ef0325 0x1e6414d82df0622 0x20de1b6836f05f6) (w 0xf6c1da85b90b89 0xe1c14d82fb0766 0xece14588370712 0x2c21dac05b0155)))) (q (q (q (w 0x158c2c2483780b6 0x83c10986ea9073 0x20f610787069077 0x75a41fc25703dd) (w 0xee421548418376 0x10ae06b80cf0672 0x124c07d82bd0765 0xa8423b43b3892a)) (q (w 0x20fc29087dc9087 0x15c42d748458802 0x212633485d2908f 0x13b2425c0070c2a) (w 0x2136239847702f6 0x213e11f824502b9 0xbb400388490c71 0x173c2e887de9093))) (q (q (w 0x19a431c45d1800e 0x214e28e846490a3 0xe4a42ac1c503c9 0xf7c1de48578802) (w 0x13942394859817a 0x21760dd81ee90b7 0x217e120824902b9 0x25a2eec5df0bb9)) (q (w 0x5dc0ae45df8392 0x8040f281e304c2 0x72c29e4861838a 0xdf4148847290c7) (w 0x219e0e5815c90cb 0x2172434c35f0725 0x134c386486b84ae 0x21be16086f290db)))))) (q (q (q (q (q (w 0x9fa438c57902b9 0x136c2c14873846a 0x160a43bc23510eb 0x107c1cf48798a1a) (w 0x21f61a6843a90f7 0x1a43fc4d30b01 0x16122e9c5d50ba6 0x2ec06945d5846a)) (q (w 0x220e20088689103 0x7f2442c3070b01 0x221e07d813710ce 0x572444c1c503c1) (w 0x212c0a9488b825e 0x223629081d89097 0x54a447c1cf0a79 0x147423146158c2a))) (q (q (w 0x18e631c82ec9123 0x8f6121823d02b9 0x224e1be851f0b09 0x15dc21080bd0779) (w 0x225e0bb81e2912b 0x8a2049c09303a1 0x139c23a41d18176 0x20fc29085a29133)) (q (w 0x17342e580069137 0x173613585b88b97 0x16e2267c4cf10e1 0x22762bb88718842) (w 0x171244fc3750a79 0x211435748a1885a 0x15c42d848a38d2e 0x229e0dd81f2914b)))) (q (q (q (w 0x11da454c3bf070d 0x8d42c148ab8556 0x7bc127842a915b 0x19c0db80888857) (w 0x2160338084915f 0x22c60ec85210b09 0x1ba22fbc66b0bed 0x25a459c6d90802)) (q (w 0xdbc0e688b58172 0x22e613285b8916f 0x16ec381884510dd 0x48441d82130e02) (w 0x155c24985410aba 0x20a437c4930a82 0x83c2ae48bb80a2 0x22fe2a08493117b))) (q (q (w 0x230636888450db1 0x228a215c1bb0855 0x10b421548a381c2 0x23043aa87191146) (w 0x10407d813d0342 0x155c2ae82150b76 0x22fc16084930a82 0x33a215c12110de)) (q (w 0xa2c05587990172 0x4f40d0819f01f6 0x10407d855d042a 0x38445f85410926) (w 0x2c2215c42b0d5a 0x228e02d886f81ce 0x228245fc0e10159 0xeca450c42b0af6))))) (q (q (q (q (w 0x14f2460c13d033e 0x2b2113c227044a 0x1ef432848c3841e 0x18c45d47bd85da) (w 0x88e111824c9177 0x6a45cc5791171 0x34405480b900aa 0x67c135813d042a)) (q (w 0x34607d828b0082 0x23162dc85610b09 0x23140cf807b01a1 0x2ca03dc2350082) (w 0x231610a80d180be 0xc7405580b90f31 0x4f40aa8159049a 0xaf403d88c51186))) (q (q (w 0x150407d86870ce6 0x15ec24a80410516 0x37406d81d30856 0xd5c44e82fa863b) (w 0x6640d0819f010e 0x4f20d0c05b02b6 0x3ec46280b3041e 0x150415e805b0342)) (q (w 0x1a1e24a80410516 0x10ac45083c9063a 0x39c343431d81b6 0x38403d46879142) (w 0x10f41fc834d0ce6 0x1a1c15e83c90872 0x10ac4508495063a 0xecc36b407b8a82)))) (q (q (q (w 0x85409e815b033e 0x10b4020854101f6 0x15042ae81eb00f6 0x15042ae415b8926) (w 0x1c4c460431d8926 0xc741078215107a 0x1042a080fb02b6 0x157203dc07b085a)) (q (w 0x10b41d9415b8426 0x38434a431d8dfa 0xd3406e843c8767 0x19e237ec3c90d0f) (w 0xaf41d986fd0342 0x2114381831d0de2 0x854379813d033e 0x484107883b0426))) (q (q (w 0x104145854101f6 0xb0403d842b092a 0x1062a084930aba 0x100403dc5630fb9) (w 0x124c02085568343 0x105422140418a82 0xece1b58388863b 0x1a84215c0e11189)) (q (w 0x125610781fc8927 0x21a378c5230911 0x13c42cf46f380e6 0x12b4228849c8dfb) (w 0x19c06647138a82 0x20ee280815c8f33 0xe6a41ec1c503c5 0xe82422c371081a))))))) (q (q (q (q (q (q (w 0x22862a8889d86e6 0x7a2460c4b90ab9 0xcec28448c78202 0x13e427d87f49193) (w 0x2336291848c9197 0x1572467c4510931 0x147424448d18966 0xf9c1aa844891a7)) (q (w 0x235e02b80b291ab 0x128246cc4d30b05 0xe3246dc4ef055e 0x23341cb48dd877e) (w 0x237e05d80c8919b 0x1272408c19b1021 0x14e40f048e1807a 0x23962a3849c91c7))) (q (q (w 0x1a473c53903c9 0x104c1ce45dd8bba 0x23ae03980d691d3 0x7fa131c26904c5) (w 0x67e0e28201033e 0x802476c44d0915 0xb1416e48ef8a9e 0x225e44b81e491e3)) (q (w 0x7e23d8c4130f61 0x23d609088f3849e 0x231a47bc4f10a29 0x13bc2dc48c78456) (w 0x98c10048f9849e 0x23f601580cc91f7 0x23ea0cfc19f10c1 0x1d41a148618a96)))) (q (q (q (w 0x23ee1f183868687 0xa6417688510c4d 0x23fe26984d910a3 0x16ca480c1c50f91) (w 0x240e267815d04ca 0x16d62da85290b6d 0x1e6a2dbc3410f3d 0xa2c165402d805a)) (q (w 0x141e26585068597 0xdda229c28f08a5 0xa241564377851a 0x4f607d813c855b) (w 0x142209fc0fb027d 0x132427545098996 0x132626484ec89d7 0x47208fc0f9023d))) (q (q (w 0x894049411d81f2 0x89610389008127 0x2322276c0f91021 0x1304271479b8996) (w 0x49e07a812689c7 0xda207ac0f50251 0xa0414c4129850a 0xade14182b68533)) (q (w 0xa5a15cc2830571 0x130c27e42978502 0x113e262844e86d3 0x422083c0f3020d) (w 0x13c41740f381e6 0x13f6104883c8213 0x22ea24ac5450929 0x1504468479f81da))))) (q (q (q (q (w 0x1fc610687f09023 0x23fa417c54f110d 0x130c465483d8982 0x17662ec8006910f) (w 0x1a2e7c5cf000d 0x18440a940078bae 0x184630981528baf 0xbb20a9c61702a5)) (q (w 0x18dc17646138c6a 0x18d631d82ec8c2f 0xbb231bc63d05d9 0x190c09442ed8c7e) (w 0x18ee32e844e8253 0x15ba227c65b089d 0x19bc2b7463d8ce2 0x18fe335864e8adf))) (q (q (w 0x184a2ebc66b0bad 0x19b42e746138cd6 0x184633686108b9f 0x17a230bc66d0c2d) (w 0x19a430145e98cd2 0x182e334860a8c07 0x18ba313c6690c4d 0x1994302462f8cd2)) (q (w 0x1e33280068c0b 0x18d20a9c66502a5 0x195c2f646358cca 0x17e632b85f88bdb) (w 0x18c2314c6570c51 0x195c32546318cae 0x192e32b86548c87 0x18da2ecc6570bb1)))) (q (q (q (w 0x188c31046378cae 0x17ee31185fa8c43 0x1872307c6230c1d 0xbd400d461d8c46) (w 0xa36146801a85eb 0x6a144c2890035 0xa3c00d428b8516 0xbc6178801a851f)) (q (w 0x6a17cc2f90035 0x1c9400d46238daa 0x195638e801a8c9f 0x6a32bc7330035) (w 0x1c1400d465b8e3e 0x1996393801a8cbb 0x6a334c7230035 0x19f400d466b8dde))) (q (q (w 0x6e34d801a8cdb 0xbea00cc01905f5 0x3c17d466f8d72 0x5600a82fa801f) (w 0x114a17dc6c70cdd 0x3f4049445381fe 0xa3e07f828e8127 0x113a31dc0f70c75)) (q (w 0x1acc31140f781ee 0x188e360864e889f 0x195a327c6bb0ca9 0x1af432d46558d9a) (w 0x196e35b865c8caf 0x19a232ec6c30cc9 0x1ad433546658d7e 0x19ae33a866c8cd3)))))) (q (q (q (q (q (w 0x7e200dc6910035 0xa0441e466d905e 0x161c26884788cdf 0xdbc151828c8ce3) (w 0x19d61f18387071a 0x47a33ec2350d59 0x1a6e0f28897004e 0x3c00a80190e59)) (q (w 0x153c24e46b98ef6 0x164a363c1330d77 0x14cc36ac4eb02fe 0x6ec0ec46ef862e) (w 0x4440e481e48e0b 0x1c7e13188008e3b 0x9f2391c4f10df1 0x12ac37b47258366))) (q (q (w 0x1cce255876e8e4f 0x1a523bdc4ab0e19 0x1b542c7482f846a 0x20f62b587dc8dab) (w 0x22ee232851d0b01 0x21261b183611091 0x762464c17b09d5 0x15c42d945258a4a)) (q (w 0x20961fe88249197 0xd1e1a3834905d9 0xe82468c4d50a25 0x1fac28d48ff8a66) (w 0x71c0e847eb887a 0x130426185149203 0x107c1b88858920b 0xdcc04b48598ae6)))) (q (q (q (w 0x138a04bc0b90392 0x7c232fc6370cbe 0xf041be49078386 0x242e213839a9213) (w 0x1e7218dc31b0b25 0xfb43ea479d8576 0x113427884888fab 0x243e29081ee921b)) (q (w 0x144a488c3bf06fd 0xd4c044491389a2 0x14e0318053001e 0x144a48ac3490879) (w 0x144a48bc4c10986 0x160c3be49198662 0x236248dc4c1098e 0xf2445d491d8ac6))) (q (q (w 0x131c2c0491f89a6 0x248e212839c9243 0x1682492c5670b09 0xdf20c5c1890316) (w 0x62a493c2850502 0x243e0c48187121e 0x24a62a682c10735 0x8414b85dd0c55)) (q (w 0x9ac465492b8502 0x24be2628464925b 0x24c60c4818703e9 0x161a490c4c11241) (w 0x8bc492416382c6 0x123601b848c924b 0x2122499c44d08c9 0x249c1bf83830526))))) (q (q (q (q (w 0xcac1988488926b 0x123601a848c926f 0x24e6182830b08d5 0x24ee0f385350b25) (w 0x24f626384c30b3d 0x24fe129856b0b45 0x118a495c37b1255 0xb0424b49418616)) (q (w 0x2516226848c9287 0x100c21d83290b3d 0x24be260892e928f 0x15f422cc4590a4d) (w 0x224644885828afb 0x188a4a4c02f0511 0x188e0078019002a 0x58a4a5c30705d9))) (q (q (w 0xdac3e7416382ca 0x252607c8948929b 0xe724a7c22b04fd 0x118a4a8c2af07f2) (w 0x16824a9c4c1098a 0x6414549558ad6 0x256612c827c92af 0x6400780150cad)) (q (w 0x187c12f474f8e9e 0x256e1b0837c8c3f 0x25761f983df0d71 0x24a24afc5750b29) (w 0x544a4492986d6 0x100c1fe863892c3 0xd861b0890892c7 0x1f62484c4ef0b49)))) (q (q (q (w 0xf2421c47d98b76 0xd2e1a5843c92cb 0x259e07e80f903c1 0x12724b4c53503c9) (w 0x1c5a4b5c3a50a6e 0xb0c4ab496d8792 0x8dc13f49578576 0x25c6160839c92df)) (q (w 0x109615d84250735 0x25ce40782ad05b5 0x127424b81a30279 0x114e2668452827b) (w 0x133616e802905a9 0x141a4bac3f30199 0xc6c3ec4977834e 0x25e61b9828c8637))) (q (q (w 0x2024bdc5630b3d 0xcdc284497d80e2 0x24de49b843a92ff 0x7ba15bc039056d) (w 0x7ca4c0c2550246 0xc942444983824a 0xe6a194c9370652 0x13bc2454937883a)) (q (w 0x16142b0851d0b72 0x111e1a88446930b 0x13c44bd49878832 0x262e28385b09313) (w 0x113a4c6c5c10ab5 0xddc29e498f809a 0x264e1f1838c9323 0x23824cac4d31121)))))))) (q (q (q (q (q (q (q (w 0x8d44ca48e18076 0x265e11a8832932b 0x19da4ccc4ab0db9 0xa324cdc0ad01da) (w 0xd3421e499d809a 0x21be023886e933f 0x1f6a4d0c4f10b49 0x239c23b49a387f2)) (q (w 0x172c3128298934b 0x269e2db85b88c4b 0x47e0f28897023d 0x126244bc535134d) (w 0x1252020c4970082 0x1144239449584ce 0xdac1d049a7895a 0x12b422880409353))) (q (q (w 0xa841c249ab8a82 0x8dc0b1827e935b 0x26be2b185a082c7 0x16824d8c0e90889) (w 0x6ec293487990f2 0x16d40d480d69367 0x26de151838c936b 0x26e61ac80eb0885)) (q (w 0x125a4ddc3590885 0x26f62a384ff057a 0x26fe108811103d1 0x2706142828310ad) (w 0x20124e1c21103c5 0xd1422149c586d6 0x272602b80aa938f 0x2ac056805f042d)))) (q (q (q (w 0x273615083889397 0x2ba4e7c17b0239 0x15343e749d180be 0x11c6238838a8f9f) (w 0x1fe24e9c3f10b29 0x9405547f9842a 0x95c13b4025819a 0x275e074898693ab)) (q (w 0x2a24ecc0e70769 0x155a4edc0e700b2 0x277e25989dd8a82 0x27861c383150711) (w 0x155a4f1c23504f1 0x155a4f2c53f0b7e 0x95c2d049e78972 0x277625689dc93d3))) (q (q (w 0x13aa4f5c53f0aad 0x95c4d049ed862e 0xcd41b8801493df 0xb7440783a1073a) (w 0xee24e803b0a86 0x27c60dd825703e1 0x25de2d789770b65 0x95c3d149f38a7e)) (q (w 0x10044f749f58ac6 0x1fe629f87f893ef 0x23924fcc36b1011 0x27ee1628451026a) (w 0x1f6a4fec04d0155 0xee441649ff882a 0x20b61aa84428773 0x28061aa829d05ad))))) (q (q (q (q (w 0xe32501c11103c9 0x207c00a4a058542 0xdbc1c3481f8746 0xb0c500881e940f) (w 0x604264481f809a 0x28261eb83bc9403 0x11da505c36f1399 0x10642214a0d88a2)) (q (w 0x20a620688288833 0xc4c1c285330b1d 0x15c16b4a0f861e 0x21d611b88749423) (w 0x284e1f480e50885 0x157250ac5630f45 0x8d42c34a17896a 0x286e11a81d69433))) (q (q (w 0x4f250ec3730f9d 0x12cc16085430076 0x287e080847a8077 0x125a510c1b304fd) (w 0x17c4034a23858a 0x1a663698699144b 0xe7a43dc37110f5 0x3743924a2786e2)) (q (w 0x11dc4e784729453 0x3a405649cf8a6e 0x28b6099814a9457 0x2b2517c04d0161) (w 0x37413f4a3181de 0x17362a585cc9467 0x7ea51ac5bb0ab5 0x17c3da4a3784d6)))) (q (q (q (w 0x28ee09981fe9473 0x9da51ec5451179 0x6cc13d4a3f835a 0x151425c88bc84f7) (w 0x5e60bc811c917b 0x2152520c0ed0769 0x193a42ac2050222 0x1cfc00a800f0032)) (q (w 0x240613289008e7f 0xe741cf82c912f1 0x22c42549798a9a 0x7bc4c081f304a2) (w 0x290e0ce85089097 0x78608881c703c1 0xe5a522c54f03f5 0x151c24b4a4786be))) (q (q (w 0xc2c1d382ec9493 0x25362a6894c9497 0x1fd2431c54f10c5 0x472526c25b04ba) (w 0x11443634a4f805e 0xd0e1a983428d8f 0x257e0ae885f12bd 0x294604c809b0bb9)) (q (w 0x20a2449c3c91125 0x52414c3d706e2 0x572529c35106aa 0x163c0bf8a558442) (w 0x17745254a578b26 0x16140ec8583003e 0xdc449b4a5983ae 0x8e42c249378a92)))))) (q (q (q (q (q (w 0x6fc01185d094b7 0xdec0ec81dd0376 0x1b1e25886c68ba3 0x161a52ec3af0c79) (w 0xd042834a5f82d6 0x297c0eb4a618352 0x5641264a5f8472 0xe41cb415982aa)) (q (w 0xae2531c0a303e6 0x18dc2b74a65864a 0x233e09b88ce94cf 0x7923e9c7d30729) (w 0x45c44c4a698a76 0x29b6109855e94d7 0xefc268822b0b29 0x37421e851b04fe))) (q (q (w 0x250a537c1b3069a 0x18d4094494388a2 0x158c200859e8253 0x29ce1e487ae94e3) (w 0x28aa53ac21113b5 0x12c0544a778422 0x4d4162849c94f3 0x29f618982de94f7)) (q (w 0x156a53fc31308e5 0x13aa540c545041e 0x342541c31f0302 0xf1c48a4a858416) (w 0x2a1e20d8444922b 0x2aa379c1b50de5 0x28943474a8980be 0xcd4224468f8d62)))) (q (q (q (w 0xc9428f88568d63 0x153c467451f928e 0x1f3622887cc919f 0x18ea07bc28701ed) (w 0xc7c5004287850e 0x251e29f8a348c77 0x102500c4a71289 0xc4450740418a82)) (q (w 0x28d62608a4a941f 0x29e2525c2111405 0x12c43e64a798416 0x2436252890c8f9b) (w 0xc6a499c4a71265 0x130432f431b8ae2 0x25be0d8896e8cbf 0x126e24d852b093d))) (q (q (w 0xc6a24fc1c91495 0xc64065431b8b76 0xf1c17640cb862a 0x14cc23843158782) (w 0xfc42c985971276 0x644b04319848e 0x5ec4f6838a88e3 0x200c49d85970a66)) (q (w 0x33249dc3f1048e 0x27b62cb89619506 0x1892525c10503b5 0x8342ac46258d1e) (w 0x24442c74a8b8a8a 0x15cc1ef8802951b 0x24b62a5892c9007 0x1e12311c7690c45))))) (q (q (q (q (w 0x1da63808717044a 0x194630b86510815 0x35c06c80e10185 0x2840e181f28187) (w 0xf34442837c951f 0x2a460c88368910b 0x1a3c2e585e70139 0x2a5610880d09527)) (q (w 0x16e254bc5010935 0x214c46c4a998a02 0x132c41d485389a6 0x1ac635884448997) (w 0x20ee05080a31525 0x2a6e0c381910a31 0x144c28c81650cbd 0x2a7e11b8584953b))) (q (q (w 0x3240d2817d14a9 0x5f606987e7018e 0x7c40f78035014d 0xf601e839c834b) (w 0x5c005841512f1 0xc1c26b87f48017 0x1f9e347846708ca 0x21162a682c11089)) (q (w 0x25e62b484050b3d 0xae252ac7a50b41 0x101c3fa4aa18c66 0x24b2551c68f080a) (w 0x139c2c74aa58b7a 0xc0421c4aa78daa 0x1a3c4434aa98876 0x172e34785ca910f)))) (q (q (q (w 0x173a003c68f000d 0x1a3c42445cf8d1e 0x177634785dc9093 0x17622e9c68f0ba5) (w 0x1a3c30c45d98d1e 0x186e347861a8c33 0x175a30ac68f0c29 0x1a3c30845d78d1e)) (q (w 0x54e34781528c23 0x1fd249ac68f1269 0x1a3c49547f58d1e 0x212e347884a9257) (w 0x1742526c68f1499 0x1a3c52c45d18d1e 0x1a3e3478a5094b3 0x3d2528c2351071))) (q (q (w 0x1c5a555c5d90c1a 0x18d43244aad8416 0x250e2578942955f 0x2042558c5d90c31) (w 0x12c424c4ab3841e 0x181a55ac4510266 0x1c6255bc1070bb2 0x156654585590a7e)) (q (w 0x2a2e30a860b024d 0x299a55cc4070b49 0x299e29389350756 0x6400780150cc9) (w 0x15441cf46658eba 0x14bc25b84988ebb 0x5fc0664abb8a72 0x3ec4454abd8302))))))) (q (q (q (q (q (q (w 0xf601e80aa9117 0xf3e3098645079d 0x75c0ec801f156d 0x26bc0c8885c8c27) (w 0xf341e28a4d0fea 0x1f7a322c2390462 0x54c30f47df8b9e 0x187e102888882a7)) (q (w 0x18e2444c08b1525 0x219a526c3ff07f6 0x219e0fc871f0256 0x28ea55bc2630b71) (w 0x18bc15c4a3b8a9e 0x150c4604abf8c72 0x2a862ee8aa09183 0x11d2560c54f0405))) (q (q (w 0x293c2394ac38202 0xd9c2934a4f88ea 0x2b1e0508394958b 0x2a52564c25704f9) (w 0x209c1cf4acb81b6 0x2b3e10581f8959b 0x1fd2568c3bf06f9 0x8cc30d4ad3832a)) (q (w 0x2b5e18a8ad5845a 0x8bc56cc2370fe9 0xad405188cc95b7 0x2b760d6827c919b) (w 0x185256fc0db0165 0x2643ef4ae18c06 0x2b9630d866695c7 0x9fa573c4f50fe9)))) (q (q (q (w 0x2b2c13f4adf95be 0x158c2c14ae98456 0x2bb61e1888695d7 0xdf2577c401086d) (w 0x6e40f74af186be 0x135c26a87f495e7 0x237614888dc95eb 0x167a57bc1bd03ad)) (q (w 0x176257cc40309f2 0x94c4aa4afb9402 0x250e2a6894295fb 0x2bfe2b283a70b01) (w 0x10e421d83c3068d 0x80610282009603 0x2072581c1650a25 0x87405b4b058522))) (q (q (w 0x2c1e3088608843b 0x9e2584c3010a35 0xc042894b0b849e 0x3d2586c4d90b02) (w 0x94c30c4b07960e 0x234c3d14b0f84b2 0x28065008a468f47 0x123a442c35f1109)) (q (w 0x5840eb4b118242 0x14742454b138c26 0x2c5e27886fd162b 0xd2a58cc0e101a1) (w 0x28c2e9434b8796 0x2c7612886149637 0x17c2466c1251199 0x274258fc1a5000e))))) (q (q (q (q (w 0xf2441c4b218422 0x1aa451286e29647 0x1b8e04d85d28d53 0x2c9619883270a31) (w 0x2222593c0710ced 0xd7c3c88393006e 0x106c5524b298d32 0x2cae312837c954b)) (q (w 0x2506149894106f9 0x101c1c9832d12f5 0x280615a8a00965b 0x18d631a864907a1) (w 0xe4a173c2e707a1 0x15942c2464994ca 0xf0431c4565878a 0xe4c5548439064a))) (q (q (w 0x167a597c35f0876 0x1892598c5950ac2 0xc143124b338502 0x130426388ac966b) (w 0x1bd45528702966f 0xbb259cc6eb0e02 0x10142038563110a 0x140413688a49677)) (q (w 0x29842dc48a58a8e 0x81c40b4b3d81ae 0x2426484849a902f 0x292472c45111c9) (w 0xc5442885f50006 0x17d61e083050d32 0x23d658b88f51341 0x149a59fc13b0939)))) (q (q (q (w 0x23aa5a0c4c7098a 0xcb428948eb84da 0x26c5714b43864a 0xbb25a2c69915c7) (w 0x16942d1832d0ad2 0x15a41968634968f 0x1f7a5a4c5a30b4a 0x13dc2d247df8d32)) (q (w 0x2b8e01b8ae29697 0x1c40214b4d8d32 0x15ac10c85a2969f 0x2d4e31b80f696a3) (w 0x246e48d82350ef9 0x2d561e683c50c71 0xb9a57bc23115ed 0x22c3ef42e785c2))) (q (q (w 0xdfc59a83808fbf 0xb841738b2a966b 0xeac10d863c9657 0x17743268b2a96af) (w 0x2d664ec868a9657 0x2d6e0f7821f0a4d 0x2ca25aec5210b01 0x2ca61af837d0042)) (q (w 0x2d7e06b83410b71 0x146a5b0c06d0199 0xc2c5844b63860e 0xac0bc4b098c6a) (w 0x2c225b3c47916cb 0xbb2584cb25074e 0x11125b1c34716c6 0x2840484b6987d6)))))) (q (q (q (q (q (w 0xcac052839696d7 0x1a3c00382ed0be2 0x26404d869906be 0xa643148606800f) (w 0x8434c8850814b 0x241e05089068be3 0x5725b6c4e70239 0x1aa4336415d8d52)) (q (w 0x67e354819e8cdb 0x8f242fc6a910bd 0x1aa4426423d8d52 0x13b635484ec909b) (w 0x213a131c6a904c5 0x1aa4481484f8d52 0x218635488609207 0x3a38fc6a90e3d))) (q (q (w 0x1aa400a400f8d52 0x663548018802b 0x255a029c6a900a5 0x1aa440f49578d52) (w 0x295e3548a56903f 0x294a01dc6a90075 0x1aa44af4a538d52 0x5f6354817c92bf)) (q (w 0x2ada238c6a908e1 0x1aa44454ab78d52 0x1aa635488669117 0x2a4a433c1c116b5) (w 0x1aba5adc0210d32 0x9fa5b7c697044a 0x95430c4b7181be 0x231e463858696e7)))) (q (q (q (w 0x2af42754b759176 0x91c0668595063e 0x5b411d4b778ae2 0x163c1aa84ea8477) (w 0x16f42b887c30882 0x3c00c865a8f87 0x2dee07c81e496f3 0x2da25bec83b072d)) (q (w 0x5432e4b6981d2 0x2dda5bfc00f0032 0xc4c36a4b8181c2 0x2e1625b82d49707) (w 0x2dd25c3c2af072d 0x6ec5314b7589a6 0x194419389189713 0x1a3a48cc4d315fe))) (q (q (w 0x24544284b8b9712 0x3f45bd4b8d8502 0x2e3e52f861296f7 0x1a3c309816116c5) (w 0xd7c0dd8b8903ae 0x8ac3384b918132 0x19c608881e911ce 0x16ca354c26b0d51)) (q (w 0x152c13587c90a6a 0x276c44b80d69727 0x152c53c826b0f92 0xb84171840a912f) (w 0x3c00c844e94f3 0x5725cbca53172b 0xd7c5c54b9984da 0x174c05189309717))))) (q (q (q (q (w 0x24c612a890704fa 0x58e49281630c31 0x1b9c3688b9b9262 0x15bc2708586973b) (w 0x121430c85f10a4e 0x954128827101ea 0x140e18907151e 0x18dc2f4860b013a)) (q (w 0x841fd83ff149a 0x2e862308106973f 0x29340eb8a5f0c06 0x161c2c283070a42) (w 0x2e8e37386cf046a 0x58c13f818904f1 0x1bac38b8ba5846a 0x24c40b18700974f))) (q (q (w 0x844938ba71716 0x58e3d7835f06fa 0x48409989850df1 0x9ac07087c7105e) (w 0x24c62a58701112e 0x1ab44c2c0e1112d 0x18dc0b18931174a 0xbfc2198a4d05da)) (q (w 0x2e8c1fd83ff07f2 0xdf449387af0042 0x2e7c1cb4ba786be 0x2eae5c58ba99076) (w 0x2eb63758a190e2d 0x22142c382710f49 0x249c380883b175f 0xd7c1be83070042)))) (q (q (q (w 0x18dc5d48b9c9763 0x841fd83ff149a 0x9c441d87a4973b 0xc1c442843d0b0e) (w 0x1b9c3d2cb9d05fe 0x74c10882071016 0xd7c1be8021124e 0x10b42a985c8973b)) (q (w 0x2e4c3d286d09767 0x8449383f90dce 0x2ecc3d7835f06fa 0x2ed65d48b9a8f4b) (w 0xdf40108b751719 0x2b2c38b87af06be 0xd3453a868a976f 0x84493843d1736))) (q (q (w 0x2ea43d7835f06fa 0xffc5268637176e 0xdf4010892707f6 0x74c3d287af06be) (w 0x1c5c338870c9753 0xdf41838bae976f 0x12ec4d24baf86be 0x2ee63b689a58222)) (q (w 0x2ea417f8acb0879 0x74c3d2835f06fa 0x14840eb47a5844a 0x136c2c281071597) (w 0x1c5c5d6823509a6 0x180c5d4cbab0dd6 0xfec1ff8a4d05da 0xd7c1be89270042))))))))) (q (q (q (q (q (q (q (q (w 0x28644ed868a9757 0x2eac1838bad1762 0x2e8c5d3843d01ba 0x249c3d780210f4a) (w 0xfe45c9835f06fa 0x2e743d7468b9766 0x180c5d481628f4b 0xffc52682ed0c6e)) (q (w 0xdf4010892707f6 0x58e3d287af06be 0x2e2c5b182751721 0x10f45d68bb116c7) (w 0x58c14982ff060e 0x249c1fd83ff0f4a 0x1a2c3d7835f06fa 0x293431b8bb482c7))) (q (q (w 0x1e9601083fb07fe 0x1e9414986710edd 0xa4449381d3173a 0x1e14374835f06fa) (w 0x2e2c4a58a188ce3 0x1e1438c86710e06 0xd7c1be87af02c6 0x58e1ff83fb124e)) (q (w 0x1ba454a80e10d5d 0x19c60b182070d16 0x276c3d2c0dd0d19 0x1a2c3c28703174a) (w 0x1ebc01086711746 0x252e1af837d124e 0x1c0c31b83071431 0x82c345894b0f0a)))) (q (q (q (w 0x840b186711746 0xfec3d7837d124e 0x2eda0b1c35f07fe 0xdf414886d116ea) (w 0xcac5be467186be 0xdf401081d30d17 0x7d24a5c7af06be 0x179c01c85d704aa)) (q (w 0xa1a4edc09d1526 0x115c2428b7d8c36 0x241c547852704aa 0x20ec1cb89db011a) (w 0x19441d78aff153e 0x2494338894b153f 0x840e9869902c6 0x19c63d7835f06fa))) (q (q (w 0x19c43738a390ec1 0x192c5cd467182c6 0x20ec2058baf0ca6 0xdf417182e10042) (w 0x2edc5dc82e186be 0xa4c14881d30d32 0x1b42325c35f06fa 0x1a6432586e705c2)) (q (w 0x1ebc0b1867103a6 0x194e4ec86768c97 0xd7c1be80210d15 0x202c338ca9f0f5e) (w 0x840e9869902c6 0x192c3d7835f06fa 0x14e423b468b924a 0x44425d822b03ce))))) (q (q (q (q (w 0xb8438685870da2 0x58c3458293060e 0xa443d781d30d32 0x2832345c35f06fa) (w 0x844373494b8962 0x1c3a325c64b0d16 0xcc423d84890962 0x1184328870d0656)) (q (w 0x148428e81d70202 0x8d426885850aca 0x58c36886eb175a 0x192c1be82910d32) (w 0x1184309468b86be 0x286411a8a5f03ae 0xdfc04c8b890376 0x19c454fc35f06fa))) (q (q (w 0x8434c81630d16 0x24941af837f06fa 0x2eb450c82e08ce3 0x1a640b18671060e) (w 0xd7c325837d06fe 0x184c0b0827685c3 0x2a24373464b83ae 0x1a2e24280f48ce3)) (q (w 0xe440f881f304aa 0x8b41198618924b 0x1ab4077867095ff 0xb860b182e10ec2) (w 0xb84338c2250dd1 0xb841038b749723 0x2e6c112876e9737 0x8961708b9110aa)))) (q (q (q (w 0x118442acacb0b09 0x2e6e50c82351723 0x20bc4194b9d8d9e 0x2e6c37a80d101de) (w 0x1b7a417cb9d0416 0x404244847b095e 0x19440eb832b0662 0x16142b285210a3a)) (q (w 0x286411a84d1060e 0xa4449386cf0dba 0xd7c1be8225105e 0x1c0a419c16305c2) (w 0x82c11283f91262 0x41a419c2e11066 0x148452f81d7014a 0x286411a83070b0a))) (q (q (w 0x84112882f1066 0x58c1af87af06fa 0x3bc44b40a585c2 0x1e143b08aad0d5a) (w 0xb840f580a50dce 0x146a052c3f902c6 0x15bc293416384e6 0x241c1cb892504a2)) (q (w 0x27441d8005011a 0x15ec368808d8d32 0x1ebc01081d3014a 0x17a41fd83ff0c6e) (w 0xdf41498a4d0c16 0x2a52112c69906be 0x15be34b82e181c2 0x2940e9857b0119)))))) (q (q (q (q (q (w 0xffc31b87af0042 0x293430585e907f6 0x1a641af837d0526 0x2d6a112c2250ade) (w 0x9cc48381f50072 0x10cc5cf83070a36 0x74c41d8397171a 0x841fd83ff0d32)) (q (w 0x1b443d7835f06fa 0x91c34b456f844a 0x10f2417c70d137e 0x214417f830702c6) (w 0xdf40108699120e 0x5ba0b1c35f0f5e 0x276c21e822b04e6 0xc1c18480f303c6))) (q (q (w 0x6e40e081f505fe 0x298c01c88510c0a 0x58c04e8b5b0bd6 0x1a640e9883b072e) (w 0x1ebc1af837d0042 0x8942b7882f0422 0x3ce05283ff07f6 0x3a44158987172d)) (q (w 0x16f43e183d707ce 0x2941fc86e90db6 0x222c54b416381e6 0x28e417086a0844b) (w 0x11540b180f30422 0x119e226846682c7 0x213c297826d1195 0x4445bd89bf03ca)))) (q (q (q (w 0x17ae53080d68adf 0x5742a382650b6a 0x9b44da46059206 0x20be13685b48f87) (w 0x15c42de88310d25 0x11e2418c6e90db6 0x26fc2b788e70b16 0x1d5a2b7c2110222)) (q (w 0x15be108856f1472 0x8442b789a50edd 0xdf414883f91062 0x2941af80f302c6) (w 0x4ac1338ace81e7 0x78c5bd884f0ce2 0x2940798207038a 0x58e417885e81e7))) (q (q (w 0x1654033806909d5 0xaf43cb456f819a 0x9b454c467186a6 0x3432d482f8a8e) (w 0xf7c5bc4831802e 0x19ec338856f07e6 0x1ac32d483394de 0x32405d80b902ba)) (q (w 0x20ca035c831019a 0x1c3c417883110be 0x1c02f80331402 0xa441fc84550526) (w 0x38436883fb0ae2 0xd4c04348318d2e 0x196c0d68071002a 0x134405c80bd0a36))))) (q (q (q (q (w 0x1654064831f00c6 0x217a419c0e1019a 0x3fc2dc892584da 0x58a493c5710a56) (w 0x11dc23980f90b16 0xc1c28984ef124e 0x58e14884bb10a2 0x4342dc88b91731)) (q (w 0x11cc23d852b01fe 0x11dc07c815c924f 0x16d4295826d04ca 0x249c2c484e7108e) (w 0x20cc183851309de 0x16425d816310a2 0x2e3453784330cf6 0x84148869907f2))) (q (q (w 0x15c41af837f06fa 0x1c3436883fb07fe 0xdfc37586971062 0x2320b1c35f06fa) (w 0xbb42f4860b1716 0xffc1af8a4d0c6e 0x2d8c21e408d87f6 0xa4c17f86f70867)) (q (w 0x8434c857b011a 0xffc1af837f06fa 0x294079816307f6 0x7d401c8a928def) (w 0xe5c28d8273120e 0xc1c21e8b631076 0x1a642bd808d05fe 0xd7c1bf837d0042)))) (q (q (q (w 0x3cc0b183fb07fe 0x58e37b8455014a 0x1a5a219c2ff0865 0xfe438585bd16d2) (w 0x2da237bc163014a 0x1852418c6f50b7a 0x6c422b80f510ce 0x2c9428987b7035e)) (q (w 0x214619583270662 0x6bc42e81910a29 0x8b4119861504aa 0x149c22b845b03ae) (w 0x6ec4288651075e 0x29e4433c5d310a3 0x17643068b8b0cb2 0x1a641be80211712))) (q (q (w 0x1bdc1af837f0132 0x196453c829902c6 0xfe44188b8b0c56 0xdfc1be80210d32) (w 0x58c052835f01e6 0x3a454448318dee 0x1b3c498c6f5124f 0x29e43068850936b)) (q (w 0x19642ec85d30d46 0x26d45c58b890132 0xdf401086991062 0x58c1af80f306fe) (w 0x3a437a48318dee 0x1812428c0f302c6 0x214454446058f86 0x1a82428c0f30d9e))))))) (q (q (q (q (q (q (w 0x18924edc0e101d2 0x2e2404c865914f2 0x20c422a88511716 0x8434c81630dee) (w 0x58e1af837f06fa 0xfec04682930865 0x1a64052857b07fe 0x1c0c38c837d0042)) (q (w 0x58c1af80f306fe 0x176430688668867 0xdfc04c837d0042 0x19642198a790c4a) (w 0x1c0c5c58b890132 0xdf401081630e32 0x3cc1af869906fe 0x36c4cf867882c7))) (q (q (w 0x1b3c405889701ce 0x39c339443383d6 0x10f41a686f781c2 0x18c4ba483181b6) (w 0x1acc227885f001e 0x6a42db88370416 0xbf400341a98682 0x2f40d48033002a)) (q (w 0x1e1a081eb0172 0x1c40688970d25 0x9ac06980d70b72 0x152c2b881eb07f2) (w 0x10cc418800787f6 0x1efa219c3f90f5e 0x276c44b47bf90be 0xfe436d88318416)))) (q (q (q (w 0x3cc0528433154a 0x82c58c40a582c6 0x29437480f38d5e 0xb8435640a582c6) (w 0x38434941638dce 0x10ce53786f685c3 0x17cc0d548518ae2 0x9b403981c104a2)) (q (w 0x6bc33b861b09de 0x6c4289815d035a 0x1b4405d87eb14de 0x134455e89bf0d66) (w 0x3842ca80c916ee 0x2a522f9c571048e 0x58c2f9869310a2 0xffc34c83150792))) (q (q (w 0x2941df842f0862 0x2dbc40b876882c7 0x2941e4816303d6 0x84451c86a082c7) (w 0x1da654a86da8be7 0x2ac5298057089d 0x1fae05c80bd0886 0xfe4359886782fa)) (q (w 0x276c3b48a95077e 0x1da42f986928ed3 0x11aa0b1c163014a 0x8f43fe45f389a6) (w 0x26d2134c26904c6 0x1da60b180a50792 0x9fc28d82510475 0x1b3a11dc1b30e4a))))) (q (q (q (q (w 0x58c34a80e101a2 0x50403980808ffb 0x18c066803110be 0xe04148823b0cf2) (w 0xd7c00e8055011a 0x10c421786b5077e 0xffc18a861d078e 0x1b3c34a80e10dda)) (q (w 0x1ff405287690e02 0x572046c1630dea 0x35c136885f0f32 0x19a411d867900e2) (w 0x5f405d80b9011a 0xc5434a861d01c2 0x1bd41ff842f0862 0x1bb405283bf07f2))) (q (q (w 0x58c3b487010d6a 0x5062de87be811b 0x26c211dc3a70ca1 0x1c04046861d8b7a) (w 0x2941df83f90ed2 0x4cc530408d82c6 0x19e40718acf01ae 0x16e427785190366)) (q (w 0x1c0434a826b0ae2 0x2941fc83c9085e 0x234375854b0d9e 0x1da459c46ed82c6) (w 0x2360b1808d0dda 0xf2439083cd0475 0x6c40834163814a 0x172c3008995164a)))) (q (q (q (w 0x1c142e881d70136 0x1c845c481bb0142 0xcac1cb83c9046a 0x20c4385423b86be) (w 0xf2436d81630476 0x58e04680a507f2 0x174c483821d16d5 0x2e2c0ed83810046)) (q (w 0x17ec1af8b890376 0x1adc42f806a843b 0x29bc475867a80d7 0x1a5c070857100d6) (w 0x1b9a019c0330e2e 0x65412f406b912e 0x1c9413f85190432 0x2ab403542198366))) (q (q (w 0x384003806b8dce 0x18e410e868f0066 0x1a641ff8315078e 0xefc0468163074e) (w 0x225a003c3f9014a 0x1ab440685710866 0x1a3c01980070d26 0x8740b183bf07f2)) (q (w 0xffc18a83c70c72 0x2941d3808d0d32 0x7641168a66800f 0xa5422685d3037e) (w 0x6f412f423b8702 0x20cc115827903b2 0xd7c11d8a9d09ea 0xe9c34c8639077e)))))) (q (q (q (q (q (w 0x1b4402c8717014a 0x19c05d815c84bf 0x10ce42f80cd0192 0x1adc12f870f105e) (w 0x19ec2b8869701c2 0xfe41df80070432 0x10c431081630e2e 0xf1c31c821d085e)) (q (w 0x23434c83ff062a 0xfe401980a5074e 0x18e410e8163077e 0x1a641ff8315078e) (w 0x1e05283a7011a 0x6a2019c0e100d5 0x86405c80bd164e 0x9ac0be80d70b72))) (q (q (w 0x15c42a586b305c2 0x6a6105898480d7 0x10c421783bf00d6 0x87400380330c42) (w 0xffc18a83c70c72 0x2941d3808d0d32 0x2a72019c3f902c6 0x4cc27786a511da)) (q (w 0x9ac3e385b90242 0x1a4c356880d0ae2 0x874003854b0066 0x10bc1e383150c72) (w 0x2941d383f907fe 0x1e34c8163011a 0x298428382f70185 0x5540ab8133039a)))) (q (q (q (w 0x1aa43e387c90b72 0x152c2b886bf04d6 0xfe4019c70b0416 0x58c00387610db6) (w 0x1964347838080d7 0xe9c328840b060a 0x193410e86468433 0x2e241d3821905ce)) (q (w 0x1ac34c821986be 0x2340528163000e 0x1ae3008106800f 0x1a0b1c42d13b5) (w 0x34a12fc6d1124e 0xefc1fc826b0fd6 0x13d41fc81a889eb 0x29412f800702c6))) (q (q (w 0x58c1fc88968353 0x6a440686930d2e 0x2c4c5924163800e 0xe5c05082351232) (w 0xf341d386510656 0x2e240dd8699014a 0x1c216816306be 0x15f444841a9811a)) (q (w 0x13d6345852684bf 0x10b405281a90431 0x2340b18699000e 0x236088861e800f) (w 0x58e133826102b9 0x1abc0d4c0ef1511 0x1ba405283c90ec6 0x3cc38c4261800e))))) (q (q (q (q (w 0x141e00386e901e7 0x1c0a2bec0e90ec5 0x2934070821d152a 0xffc1e383150d5e) (w 0x1cc437480a5074e 0x15f410ec507000e 0xc7c03743a7800e 0x14d4085856f0b2a)) (q (w 0x270c4df80cd03d2 0x1abc10882470f1a 0x1e141d380a5077e 0xe9e00386e904c2) (w 0x8741d382190e05 0x1c39882610a0e 0x2d143d74007814a 0x1e441af8393006e))) (q (q (w 0xd7c594837e814b 0x10a428283428433 0x116c5ab8526843b 0x8c59a82618bba) (w 0x6ec38283810fd2 0x7645258260874f 0x5ba130c38103b6 0x8cc26b81030362)) (q (w 0x184293856d0c2a 0x6ec2f28981089a 0x174c3128aa105da 0x1a3c17f8325014a) (w 0x86406e808b0042 0x10e43d7843706fa 0xd7c1c980370d32 0x9a410040618f22)))) (q (q (q (w 0x1c5c35687010a96 0x29640586e70d96 0x1b4434988170d9d 0x914085861e82df) (w 0x1a5c34a869110c2 0x202c052816f1632 0x1b9c5908700814b 0x30c21480148403)) (q (w 0x19dc0318073089e 0x2f40ae8a6f04da 0x139455e80bb0172 0x2e042ca80c9019a) (w 0x1a4c36782e1048e 0x1f82122c5710d66 0x217c2d6826980e6 0x116e07080c902fa))) (q (q (w 0x135e09680770085 0x217c0ae8abd0b29 0x2ec05c866909ae 0x9b413444d78d6a) (w 0x19e426b80c910be 0x2a4c00e805f14de 0xe4c01b82af0d32 0x1ad42b880a106be)) (q (w 0x8041228b2101c2 0x1841df83c9014a 0x5433442698f22 0x2e405e835700a6) (w 0x146422d8797035a 0x1e1c19686790df2 0x18e41a380dd0646 0xabc2e985dd165e)))))))) (q (q (q (q (q (q (q (w 0x38435a83c7006e 0x9a41c0805f0522 0xd7c1c983c10142 0x8041228b210d32) (w 0x1841df83c9014a 0x116c33c40538f22 0x14c00e8a6f09ae 0x38435a8571055e)) (q (w 0x2c841af839300be 0xefc1e48201048a 0x12dc112405380c2 0x217c31c87870df2) (w 0x27b42e982410492 0x1ad41af8455052a 0x33c00e84d6844b 0x19e442f807304da))) (q (q (w 0x89459a8a6f0b26 0x9a41c0805f00a6 0x1a6459086b501c2 0xd7c1c98037055e) (w 0x15c405083c70782 0xf240528201048a 0x1c3c88061077e 0x6400a801a80a7)) (q (w 0x1bdc54a40a5801e 0x914029869514de 0xf241df82010ae2 0x262a029c00700c2) (w 0x14d409980cf8852 0x9ac3e487c71726 0x3d442e42018a96 0x89628c81af04e6)))) (q (q (q (w 0x52122c0dd10f9 0x18c227815d043a 0x2e405e806700d2 0x1acc06480cd0176) (w 0x2d141c085d10456 0x19dc1df869901c2 0xe4c01b82af048a 0x184349879106be)) (q (w 0x19dc06e8b2e843b 0xb8404d88370ba6 0x7ac05083a7042e 0x74c1e48553043a) (w 0xd7c1c98791006e 0x1a64003806100a6 0x9a65a68392843b 0x6d442f44d786be))) (q (q (w 0xd5c0348089019a 0x12ec11d870c8a0f 0xd1419282d9157e 0xe4c157843b165e) (w 0x15be1af83810522 0x2afc31c823b0be9 0x174413a8519065a 0xf0401b8699086a)) (q (w 0x9d61c083c70792 0x1b0407688af0d51 0x82c16c84bb0d0a 0xa44157805f0ade) (w 0x2afc11d83450702 0xe4c21d8325165e 0x135c13a835f0d32 0xdc1e383c90782))))) (q (q (q (q (w 0x14c1af83930f22 0x1c122821d00c2 0x89619682248adf 0xd1c59786090f0e) (w 0x1a3c2e985cf062a 0x15bc05083a70136 0x1e4401b83c90782 0x184029835f0726)) (q (w 0x1a8a2b7c699000e 0xb6455f84bb0476 0x10ec5978345064a 0x135c1c0829104ea) (w 0xf1c1e483c1055e 0x1e4401b856f00be 0x184029835f0726 0x87610e8699000e))) (q (q (w 0x18243c383250449 0x174c2e78315165e 0x2841d3809b0d1e 0x1841e48053043a) (w 0x1a643c88393006e 0x1192029c00706be 0x2e40be421d8202 0x89659086da82fb)) (q (w 0x219a11dc9db0159 0x84435986930836 0xefc11289db0476 0x202c4e842198432) (w 0x8644da42258d9e 0x108421486648433 0x1c02982188477 0x9d60118b348433)))) (q (q (q (w 0x2cd2130c1db04c2 0x6fc011858308c2 0x7640ee83810a42 0x1fc5b843a786be) (w 0x184c022816902c2 0x2d5412f8325065e 0x6ec54f81d70ba2 0x174c2f185fd168a)) (q (w 0xe9c045809b0b9e 0x1c840b4c35f046a 0x13a42ca425f806e 0x1084214822b0cca) (w 0x15c439080330ba2 0x1c2c10586bf0d52 0x9841bf4033877e 0xcc1c042618702))) (q (q (w 0x97c3b08b4506fe 0x1b6c1af8393006e 0x1c10c80530f22 0x149c2b686188067) (w 0xac4226898105da 0x75c10d8618865f 0x115c23081af0a4e 0x29941968b430a32)) (q (w 0x17640dd832f1542 0x40c0eb421b8c66 0xa4c10d83a78466 0x26c34781bb06be) (w 0x1084332421b8e42 0x121c0d8884a88af 0xc1c55085130a36 0x86c3128b2b05fe)))))) (q (q (q (q (q (w 0x26c0dd872106be 0x11344a0832e8437 0xcbe0dd835f074e 0x1196309822d0c31) (w 0x120c1e883ab0a4d 0x5ac28d85150602 0x119411981b103ae 0xb9c5508981065e)) (q (w 0x6ec1af821b06fa 0x1a3c326809b0bb2 0x6ec05082610e42 0xe4c01b825f0066) (w 0x1c1af87210f22 0x502019c21900a6 0x37a10dc3eb0f86 0x1a640b4407f80fe))) (q (q (w 0x106c10d40df806e 0x1acc37386930b7a 0x2a4412a885c82d3 0x2a240b4421b86d2) (w 0xd7c1c980df13b6 0x86401980070f22 0x545ca400780a6 0x14e00a8b788067)) (q (w 0x1abc0708a890dd1 0x6bc13e4007800e 0x237c0ae40df84aa 0x63407a416990be) (w 0x97e54789070433 0x7cc2cd825d09e9 0x64407a426183e2 0x100451586da865f)))) (q (q (q (w 0x18c415c43ab800e 0xe41e8c0f50c1a 0x29540fa84870322 0x95c203835f072e) (w 0x5f43494483800e 0x135e35987af077e 0x1a4c1be83bf02f9 0x1acc1af84d70042)) (q (w 0x13a64fe844e89af 0x2cec2ee801d09ae 0x1b6c07483f90da6 0x5f200ec0070802) (w 0x113c34980e907d6 0x135e4fe80ab00ae 0x7437380e90d66 0x1c20086db07f2))) (q (q (w 0x95c48384830146 0x7600383ab1016 0x121c0c8860f01e9 0x95c2d2889b168e) (w 0xf1c1e486e702de 0xe4c01b86d300c2 0x186003879106be 0xf421d5c80b1455)) (q (w 0x226c19684870322 0xe4c01b82570b4a 0xf46003879106be 0x7403086db0756) (w 0x18627b85a0803b 0x5f2000c0010139 0x58c567409d802e 0x76590801c82fb))))) (q (q (q (q (w 0x28321d5c44d1281 0x15a437e44838222 0x15b6158863509eb 0x153c363879b1569) (w 0x89600e82248adf 0x8941e884011261 0x76003801d0d9e 0x100402f89db0151)) (q (w 0x75a112c20b000e 0x143413b457d82d6 0x21dc587850d8b42 0x16b62b182350b06) (w 0x170c0d9857b1611 0xefc4dd84450cf6 0x1c2c34c83f90aa6 0x1c2c2cc80e906fa))) (q (q (w 0x1c200835f044a 0xefc43386928bc7 0x1acc36d80e906fa 0x10041fc835f0bc6) (w 0x82c51c45e3800e 0x17d60c582768bcb 0x101c20283050c69 0x17ee00384010502)) (q (w 0x221431b85ad0039 0x1c20284070ac6 0x1c2a2d6c5e30502 0x1c2008225124e) (w 0x5ac0118ba0844b 0x178e11a858303ba 0x1b9a2fec4f70a29 0x1b6c07485ad09ae)))) (q (q (q (w 0xfe420082250d66 0x174c5aa4225800e 0xe041be80990136 0x2d5430185e289af) (w 0xcb426b856306f6 0x1a641c9803712f6 0x26c55845ad86be 0xdfc52d8b510132)) (q (w 0xdc0ca85ad1072 0x1a643c8839312f6 0x1c1af85630f1e 0x1b0a2d6c225003a) (w 0xe4a07ec0fd1476 0x1a643c8838115c6 0x178e112801d06be 0x190c58b82e70571))) (q (q (w 0x8cc5878a8b0c62 0x24fc5a482590ba2 0xc14140801d000e 0xd7c1c98037085a) (w 0x178c2d682250f22 0x2c3c44385a485cf 0x187c11985d08c3f 0x187e18282810c6e)) (q (w 0x82c1e08b190d41 0xdc158861e8c43 0x4cc21d87588c3f 0x93c0ec81f904e2) (w 0xcb42cf85a50a42 0x188430f8abf064a 0xc141bd8281127e 0x1e441c980370416))))))) (q (q (q (q (q (q (w 0x89400e800706be 0x1742310c2e70bc6 0xcb421d85a504e2 0x187e30f8abf064a) (w 0x49e093860b0c71 0xb6c25b856d0e1d 0xd7c2168393055e 0xa442d68225000e)) (q (w 0x17c2f183050502 0x24fc30f456d8c42 0xdc1e083050502 0x1c2c3c883930503) (w 0x74003835f0ada 0x15b631085e3044a 0xdfc11282690f21 0x9a600e856d06be))) (q (q (w 0xb9c2b6cb4506fd 0xd7c1c98037003a 0x41a173c2250f22 0x59e0ed81d902ce) (w 0xe4c00382810bc5 0xb9c36d82250f22 0x15b4134801d06be 0xd7c1c98037003a)) (q (w 0xae2112c2250f22 0x166c3188527090a 0x9840f981f10c1a 0x9f2130c4070722) (w 0x95c487818f00fe 0x192c119846480ff 0x1fc07a83ab04d3 0x17fc2f08609008a)))) (q (q (q (w 0x173c2ec8301061a 0x26c31a85d30b96 0x21ac34c838109ae 0x1742140c1bb04ae) (w 0x1a6414085fb0c8a 0xe5c0508407080a 0x1c0dd8b8904c2 0x986112835f003a)) (q (w 0xa0642e832f0b49 0xf44003840104c1 0x1fc1344261844a 0xbfc34c81bb04ae) (w 0xbb402282930612 0x1c2008405080e 0x17fc2ec8b8b06fa 0x26c2e585e10ba6))) (q (q (w 0xdfc04c86991712 0x74112835f04c2 0x27a2003c22507a2 0x7600384c3098e) (w 0x167c2008a390eb5 0x81c37084c3098e 0x1c37d801d0e22 0x4cc2458770803b)) (q (w 0x11626284c30242 0x1dfc2a586e1146e 0x81c0e2801d00ff 0x89600386fb0e22) (w 0x9864a98a030ecd 0x840f2821d0c49 0x102c31f8640843b 0x144c0d9842f069e))))) (q (q (q (q (w 0xb9417484c1120a 0x8743d784c305d6 0x1ca417284c104c2 0x6e400e86fb0dc2) (w 0x131426385270386 0x8761af8225000e 0x13042c1826f1209 0x78a134c007098e)) (q (w 0x1df42b8882f109e 0xe43b881f504d2 0x8740518397056a 0x89400e877f0d8a) (w 0x131c29381b907f2 0x1c37d835f098a 0x1c37086fb0422 0xa542418766803b))) (q (q (w 0xa443b88aa1096e 0x7b41c982610916 0x28405185270372 0xba4263835f0f22) (w 0x84439484c50986 0x1b8437d8225003a 0x28e4370401d800e 0x1dfc2a58a3683db)) (q (w 0x7b43ad41f58802 0x1c44370804503ea 0x131c29381b90376 0x1c1af801d098a) (w 0x1142cf807e808b 0x6ec38881b90986 0x13141af84c70a4e 0x6ec4098007003a)))) (q (q (q (w 0x13141af84c70a4e 0xb62003c007003a 0x18ec018401d8522 0x298406a404588f6) (w 0x7b6086889880ff 0x274410682050dfd 0x10043c841f5800e 0x5742678900840b)) (q (w 0x5740db8086843b 0x89621086b8810f 0x234a130c1b30d11 0x91c0f4426989e2) (w 0xb66273815c852b 0x784471889902b9 0x52c0a78199109e 0x87611e821c83c3))) (q (q (w 0x11dc23a83170991 0xb9e11e81e885cb 0xba618d84eb0fb1 0xbae2d084ef0931) (w 0x786088881b03c1 0x285a184c0391541 0xad41cb430d8a82 0xbbc15687968637)) (q (w 0x126c0ce8a4312fe 0x13c09a8109058a 0x71c085815c8213 0x8f409ac1e303d2) (w 0xcbe0d88618855b 0x621a7c5c10f71 0x23121d5c3d907d2 0x36c21c43d181d2)))))) (q (q (q (q (q (w 0x102e1e484010162 0x1bd420587f90e05 0x1c37f805f07a2 0xd3c205cb210e02) (w 0xd3e0038b210dfe 0x251c37c89f70e05 0x1bac00386ff1022 0xd3c37a840b03ea)) (q (w 0x38405841f59642 0x2ce07780b2869f 0x1ae2205c1910b41 0x14142dc4465817a) (w 0x1c3eb81f48907 0x896214822483eb 0x762242c2590be9 0x135e4ca8a1906f6))) (q (q (w 0x17f20d4c1a90d55 0xabc1c9456d835e 0xb7c19982ca8b5b 0x13bc24d45d185b6) (w 0x178600381a88937 0x14922f1c2350e09 0xf442f045f58046 0x17ee29584768bc3)) (q (w 0x28622fec113054a 0x8d444981d708c2 0xc222ffc1bb0792 0xe5c3c881f30656) (w 0x17842e4430986be 0x187e0dd83088c17 0x1e822f0c5e10b89 0x4cc51d81f90b56)))) (q (q (q (w 0x182c3fc85e08c43 0x182e25a86208bc3 0x171209fc199027d 0xad45c741998ff2) (w 0x7d404c81bb0792 0x26c04c861e8c43 0x187e1e482351162 0xe5a312c12103e5)) (q (w 0x8d4458835f0c42 0x2e3a310c1f50792 0x6ec31086358146 0xf2411a88b10132) (w 0xc541be462183ea 0x18fe13288808c73 0x190600381a90ebd 0x82c35481550401))) (q (q (w 0x8d459187828403 0x17fe2ff81f48c87 0x187a322c649086d 0x2642ff86210c6a) (w 0x80438a81bb1162 0x178432083c90c86 0x1e0411a86c90e56 0x80a0fac1f5000e)) (q (w 0x17843dd420184ce 0x49455841f583ea 0x126e157849a84cf 0x14622f0c3c7110d) (w 0x8c1c045ff869a 0x1e8230fc1db166a 0x132e52281cb0996 0x27ea310cb190d55))))) (q (q (q (q (w 0x17dc30046358976 0x8b408383c1016e 0xc05080910466 0x187c0ec81db06fe) (w 0x1aaa048c35f0376 0x11922fbc007144a 0x17c364845b0a0e 0x21a22dc95d01c2)) (q (w 0xd4c03a863f0de6 0x28a4344845b0852 0x21e070805f0d92 0x220c2d284870501) (w 0x2b84083428190d6 0x119646a875e88b7 0x2da44c3840f0d71 0x1aac3af80e908ca))) (q (q (w 0x141e1f9850688cb 0x211a320c25116e5 0xf7c11286b909fe 0x229442f89ed07e6) (w 0x5061f581408c87 0x7722fec4bb0bf9 0x17da13ac52504ea 0x170424945258fe2)) (q (w 0x1aba249c5f703ea 0x10ac34b46478856 0x342292c5f70a4a 0x192610a8a290dee) (w 0x149412b84930bee 0x17dc0fa85bb0c8e 0x404148894a83eb 0x7d43dd85f68927)))) (q (q (q (w 0x24c05c899083eb 0x1abc25e88188a4b 0xc6e051831a8c8f 0x1c3a326c8110d49) (w 0xcfc465465193be 0x164a19fc5710b62 0xee450446599222 0x7440ae43b9881e)) (q (w 0x1de03b815c83a3 0x11cc01585890199 0x11da015c2a508ee 0x11da332c47316da) (w 0x1cb233cc2a50236 0x1a3c31941098212 0x18ce1af837f0c8a 0x206a322c4ab0ead))) (q (q (w 0x140424c468b80be 0xa94089894a8d8f 0x1fa422f881c8d97 0x1d92379c0070ddb) (w 0x124c3f446fb8952 0x222c3634493903a 0x216a363c54702ba 0x1b435c4729853a)) (q (w 0x257406480cd017a 0x15cc1ef859480db 0x126e090849a8e63 0xca3b4c2651731) (w 0x940bc47978ae6 0x6040624179819a 0x14fc17487d90a4a 0x249419f42e98ae2)))))))))) (q (w 0x1e861a98082867f 0x2442224c0e50891 0x149406347b986be 0x163c36a831f05e6) (w 0xf7f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1243022085866012679),(3,66527433515093),(5,127008694263955),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(14,1044949476047913029),(18,990895282853224581),(21,5213205735924504865724674262409349),(22,108313439240333),(25,119860593524904),(29,9187519004480523124904),(30,122060220399751),(32,9187550532977523703905),(34,76170886956403917052772485),(41,981897982156128310),(48,69827176153135),(53,1747451633954234372),(54,626472620880123856324564066424),(59,837764099563708551),(61,69827377741879),(63,8818579617206003564698),(66,62870636653085369849487502),(67,5213210694032223279775154113880126),(70,1031427681043259561),(72,2028481147030061226546586265485318),(73,100067639189659),(75,118209647976595),(78,999920074294010003),(82,119860593524892),(89,123707407442056),(97,8191336257911895769230),(101,7564052382712339865754),(103,633902378359595182180152098990),(104,12349415584),(111,3691372576),(121,139649319157814),(122,1324114368627269638),(123,222108194734179),(126,828762948092846182),(131,1315106069726666756),(132,345768095565633836532779969488676663099512),(142,810742502202318980),(143,8412544059460740776068),(147,2150158270771006118239628545024006),(148,2150158273189152981948456065581074),(154,6936804533563708219554),(158,609136625549358428175966994566),(159,1035927981732978822),(160,9408979012004332454045),(169,38085074311363111413989420),(172,138551150149807),(173,136905708339381),(174,102266259734690),(177,105015642783906),(179,10773348928149528936452),(180,76472675441738631538278557),(183,139099495645236),(188,66497856865316622377943197),(190,824253301151547554),(197,69827176046639),(199,30239925592079),(201,14765695181),(204,1157563659411259561),(207,1107986675685302434),(208,572025878663061559),(210,10256777048639016419346),(212,136354542723192),(232,619027450555899340452879679645),(240,76473118411300978417803400),(246,9335097462319832473769),(250,92915712581717),(252,104465954168998),(256,1107986125593895078),(258,572010484829167638),(268,1324114369768120326),(269,110621361574200783258705973),(270,9408654724793481052317),(273,1135011022027194523),(274,1148554259388268664),(275,1108009767241474203),(285,1148541065248735328),(286,851279847053607069),(290,6510329873),(303,10847144930335655092230),(304,136349106503729),(305,1148522920622260386),(307,17614360195764928077432756408097587204),(308,572024779621326918),(314,2028451434957260099604201764700166),(317,34088887255057),(320,48851704951304102679599776764592037894),(323,224307217989731),(324,887298196832829572),(325,896305396087570564),(326,950348591616016516),(327,124804368744580),(330,1139511872942538909),(331,1459212463857246212),(332,1459221259950268420),(342,6789217066326523396253),(347,1468220762757849127),(348,1468229558850871302),(357,1035945575865442438),(364,9335119980315284979874),(368,1376417),(370,9298203974172413362340),(371,6789217066326187851933),(372,23295503728188004418197587969435675405402150011037),(373,609136625549358410580089585726),(374,15053020595190753755202),(376,923326993851793540),(378,932334193106534532),(380,986377388634980484),(381,119860593524899),(388,2069021206831414924164520474722308),(390,136904701313193),(394,123314344747336099095494722),(396,9445872502353392214173),(397,463918595878346759),(398,1013430876867526816),(404,3837386691975785865248),(407,1819512527466668078),(415,633902378470275633975743758493),(417,1071978770998018193),(419,15053020599039849799746),(421,563003284902903825),(423,12349317256),(432,53332421550148),(436,13503584176538181550126),(443,981902380739747986),(462,14899929286),(465,15101255887),(467,55528894382125),(469,1013431426018943123),(473,14430150852),(474,1310865),(476,77380587633861180813623456),(487,262472305979671137239970709570),(488,16711950505),(517,572024227046481959),(524,1013430876397756576),(530,135254360342735),(533,16711491741),(537,76472675441733133845897361),(547,1153045214564835488),(548,1153045214430625949),(551,92368775725188),(553,15436906723),(555,9408848406517774909536),(556,4501496501875354517541),(557,32040223829836485148057604),(562,1153060609471742048),(563,468430992873914404),(568,981897982156251301),(577,77078245480477032680243375),(578,69827176136751),(582,468430992672219143),(585,571997515388409981337992601620),(586,136901480038575),(589,1044962114592628775),(591,125906229469331),(612,138554371571884),(613,5172588922931881048809895034667170),(614,127557309087877),(615,1148555905367113890),(619,309517654655852341339720425522),(625,13429788191944442740780),(628,92369715347588),(629,130307430383788),(630,105015844151461),(634,69825901346907),(638,136901815623861),(643,626459623562386836869090517128),(644,139654017433774),(646,572024230200721468),(655,4685909891720273322016),(658,41543364900655911449490469938332410011),(684,77380439978821254500040758),(690,68725584339004),(694,69826236973103),(695,9371986446864738533545),(702,490925348289396781),(726,109407715909714),(730,1153061708313116862),(731,131401304367238),(741,1751936540138848260),(742,1148555359906676919),(743,1769950938648330244),(744,8560325195776425787526),(745,1787965337157812228),(746,68727664771125),(747,1751958533056086060),(748,1823994134176776196),(749,3318039),(750,1842008532686258180),(751,115460868882579),(752,21103746035596512793178755023663218732),(753,68723168157716),(754,15100993705),(756,3252501),(757,1076486769678467232),(758,3318037),(760,32040223973969267557703701),(761,563007134804508708),(762,3136216737647807332357),(763,1116985623300464725),(764,3318043),(765,1112516666678870180),(766,135805055344773),(767,495453140125351953),(769,3252517),(770,9445881505701604638880),(773,77682892871240829503987881),(775,3350823),(776,1769972931565568044),(777,247607957346947703477347958790),(778,1783483730447679532),(779,14499618272979467206722),(780,1819512527466643500),(781,1842030525603495980),(782,1148557008301703388),(783,2028451434957260068077355105665030),(784,136351791259768),(785,1026940575633997924),(786,91812912316438),(787,3252549),(788,3318085),(791,3252551),(792,3318087),(793,2069045968353243100729199479398406),(794,1148544913941799047),(795,14942340130748496445506),(796,1010191112170141293344006373442),(797,16913375373),(798,15053110685878018850874),(799,1148539963320828061),(800,1819512527802261548),(801,348491518001470353120763901706715903795320),(802,1026943868463816800),(803,9335173998770660802686),(804,136900539850814),(805,247607957420766206619247853574),(806,136901546967142),(807,954843394345042004),(808,1153058406019153974),(809,1376272),(810,1143994578694602878),(811,963850593599782998),(812,77380587633840830854873108),(813,819735405523927094),(814,1035908187637710950),(815,307042076661112988414421516332),(818,626467786025566774630070681732),(820,810728206269186100),(821,657604719426961424),(822,1040435979876753580),(823,4612176960270029594628),(824,8523328114940160647304),(826,1139534415078375558),(828,1044961022799421573),(830,138548934582325),(835,6510313489),(837,127555698237603),(839,15089819494550180372486),(844,67),(845,8412544059460740776073),(852,9408668240540165546146),(856,1153045214430617760),(860,1117012568181407864),(861,8560329705973257527462),(867,631419546256495266526410383522),(869,127008962322565),(874,9445872513899271258316),(881,119989023840511190087385094),(886,31738029399046805682298900),(887,77380587575316034992365765),(888,495453140528291910),(889,36573732677505322381123604),(891,1318928),(893,1035953266741813348),(894,69827176489054),(898,32989040254996),(905,1121523316177813670),(910,1031425481885687955),(911,9408668240540568223906),(913,1035926878865449012),(914,4161011729),(915,1026919679208005684),(916,1139538264443338957),(918,1116972980930379896),(920,1139540462795194525),(921,1144039658134380649),(927,981901280825409620),(935,981902380337037398),(942,122060220809399),(948,140200551743650),(957,1026920778719633462),(963,463924093772251215),(964,1035927977974374454),(965,1139547059999383672),(966,846777897163497605),(967,69827377741886),(968,51682885672982),(969,563009333223923780),(970,69825297276990),(971,1139548708260118696),(972,8117414164280642871441),(973,139654017376430),(974,140202162667727),(975,936835043887792261),(976,7637672702180257267848),(977,4685968447862754295870),(978,1143993478645817377),(979,16846127317),(980,1153060608667254997),(981,34088551882774),(982,1153061709319864540),(983,50583374045204),(984,140202833797330),(985,846764701413171340),(986,15101001864),(987,495453140528439366),(988,121501874036756),(989,17181909161),(990,12950091770787864870978),(991,23386847581885306121844216247442506506665895133341),(992,12416622712),(993,1153061707238989984),(994,544996034964226096),(995,140200082071718),(996,140200082071730),(997,1062975421309026473),(998,1040457422433869993),(999,15503909074),(1000,135255031472338),(1001,572017632124526614),(1002,139102516822221),(1003,12416122932),(1005,14899929223),(1006,69827176415287),(1007,243207025671061508),(1009,12416417912),(1010,135802304004277),(1011,17614380564842425028692158333682303012),(1012,30240126828564),(1014,136905774579798),(1015,17114521798),(1016,16711606441),(1017,572023680042401840),(1018,262470492037476332793191841836),(1019,103366442524819),(1021,968383332164452484),(1023,14765711573),(1024,1148522370933645490),(1025,1153060607526084765),(1026,17114521810),(1027,1286280),(1028,139102516822173),(1029,12415582260),(1031,127557107761288),(1032,16711999672),(1033,12416016438),(1034,101716167950390),(1035,139100503318685),(1038,47834460618772),(1039,125909182636167),(1040,15100780680),(1041,15101255878),(1042,69825498669118),(1043,116010826260646),(1044,1139534415481462938),(1045,140754602959056),(1046,1013431976714674336),(1047,1148555359436914863),(1050,14295867549),(1051,12349341841),(1052,69827377725500),(1053,26296571794562482562048004),(1054,69825297080375),(1055,69822679760934),(1056,32989040255012),(1057,1044961022799683748),(1058,127008694296791),(1059,9445881522749001547998),(1060,262468981064678267941168398340),(1062,9298203974172413624516),(1063,1139514621721690274),(1064,1148557004005769313),(1065,563007134804443172),(1066,563000534983155748),(1067,572010484829143110),(1068,139102919516317),(1070,34088551882790),(1071,1139514621251829917),(1073,9224412492627606724791),(1074,71335183677961888196108370),(1076,51682885673030),(1077,69822679785510),(1078,1026920778988101686),(1079,12349218951),(1080,9408965512754617868478),(1081,68723033899040),(1082,8389607469),(1084,4686036011750017957937),(1085,16510574807),(1086,53332622442513),(1087,68727664844892),(1090,563017029469773901),(1091,314470321470415540720478142508),(1092,2435204417556077133828),(1094,67623992074260),(1095,9224480046622017282195),(1096,4612172464368527114300),(1097,563003285440069692),(1098,1148538865957093533),(1100,9335097462319832473764),(1101,572008833883758630),(1102,135254360244371),(1103,9224480046622621188243),(1104,118210789040275),(1105,1507473),(1106,1153061709319823535),(1107,30240126844950),(1108,14295908445),(1109,8560320698775009263749),(1110,68727664902197),(1112,563000534983155732),(1113,1144031964371361887),(1114,115460667580563),(1115,117110270566547),(1116,1148553160883421371),(1117,4612172464368527310884),(1118,16711983287),(1119,1507485),(1120,136904567349432),(1121,16711606432),(1123,6789217039384394301477),(1124,130307430383781),(1126,468430991934283783),(1127,8781695141208258961583),(1128,495453140394049613),(1130,1153060607928934560),(1131,12349341829),(1132,68727664844860),(1133,9076838540034976899143),(1134,14294949957),(1135,990895284665188509),(1136,9076843046387410083975),(1138,9408884439714383839398),(1139,124806919266468),(1140,140202833797318),(1142,495453140528439334),(1143,1040435979876753589),(1144,1044962121102721159),(1145,101167352037439),(1146,6789226047682892324958),(1147,572016533284118576),(1148,9408965512753543241791),(1149,139103322153170),(1150,8117414159882596360325),(1151,138005219827910),(1153,77380661402821424854696098),(1155,47832917008403),(1156,70126220825214540153864254),(1157,1148553159339819206),(1158,69825901404230),(1159,69822679752751),(1161,130299510718544),(1162,53332018831392),(1163,7181500496),(1165,16912310325),(1166,69827377799228),(1167,4612154448320481894436),(1168,8389484636),(1169,14430101702),(1171,1843369),(1172,127008492937429),(1173,3431436709216217350150),(1174,1153061709319749815),(1175,58830852235300),(1177,544994935452770340),(1178,262473817100029646078455365636),(1179,140202431144134),(1180,468429892825489444),(1181,9445872501803636400285),(1182,8523702366),(1183,8523595835),(1185,130857387729111),(1186,468430992873545735),(1187,140204713124024),(1188,108312969494662),(1189,1040457421158686884),(1190,15503909077),(1191,12683968544),(1192,14429184071),(1193,58830852235332),(1194,69826370846779),(1195,8043748802220791185540),(1196,69822209974304),(1197,50583642480708),(1198,9335169515514481582200),(1199,76473265944715673285705885),(1200,8744783632612264771741),(1201,119688342092277903713206338),(1202,563003286044188704),(1203,103366442524835),(1204,138001058799780),(1205,74357498236003469619675302),(1206,9297978721614351212598),(1207,8388976672),(1208,15503966423),(1209,8560316187477793636484),(1211,77380661420849021262217422),(1212,69826371084375),(1213,69827377872990),(1214,6493974569610130817159),(1216,56628540227631),(1217,463901001544548359),(1219,140752589545632),(1220,69827377815646),(1222,1139547611433017528),(1223,92368775749764),(1225,139103322153156),(1227,68726255484981),(1228,125355600846953),(1229,101166345330704),(1230,950348591616041092),(1232,69825901346878),(1233,14429511775),(1234,1031432079156879529),(1235,1121526065091354820),(1236,135254360367302),(1237,1121527164602982497),(1238,125908847075538),(1239,69827377872958),(1241,549493036112338997),(1243,14765695109),(1244,123709958094993),(1246,1148545463832297679),(1248,69825498636355),(1249,103366241173673),(1250,17114521813),(1251,1013431976714305617),(1252,1310853),(1253,136351657132192),(1254,15369674962),(1255,70126147096801536703266948),(1256,1507497),(1257,9335178530960543547549),(1258,69823015346224),(1259,17181712591),(1260,145),(1261,1319008),(1262,140754200355045),(1263,17181909223),(1264,14295908557),(1265,68723637919776),(1266,140204444549345),(1267,140754200477925),(1268,69827176546359),(1269,140754603155688),(1270,77380587534779238151618717),(1271,69825901346871),(1272,69822679785494),(1273,77380661420850670529659086),(1274,69827377815607),(1276,139102651064477),(1278,1310855),(1279,15101255815),(1282,15369732309),(1283,14765695123),(1285,15369674899),(1287,1153060607123661005),(1288,114362498449541),(1289,1013431975909367965),(1290,69827377815614),(1292,68726725247029),(1293,68723033915428),(1294,15503909011),(1295,1062977070777794597),(1296,4026794001),(1297,9076870068535266394247),(1299,135254830178519),(1300,6510067729),(1301,1843384),(1302,70126220762173494038659208),(1303,12349341831),(1304,15101001885),(1305,53330340872209),(1306,15053034108739421585474),(1308,15101001897),(1310,16712007863),(1311,11878776892),(1312,1286289),(1314,8523251547150365376678),(1315,47834460635158),(1316,9408911461862038323398),(1317,454892702778163205),(1318,119687567288493311217205314),(1319,71335183677961894102401192),(1320,69827377725493),(1321,123709689569415),(1322,572017629976780822),(1323,77380587633858430155210914),(1324,170161456337575601869779096912309474443270),(1326,15053110685878018891834),(1327,563000534513369133),(1330,1468229559052197894),(1332,116010826244260),(1333,9335097462319832539309),(1334,140754200363189),(1335,1139548151658323985),(1336,572025879535558743),(1337,563003285574426644),(1338,12148088977),(1339,15100977321),(1341,9076843046387410346119),(1342,1067480668794552456),(1343,8560320698774741164228),(1344,17181909175),(1345,15906668685),(1346,12282306720),(1347,1153061707440685216),(1348,1384608),(1349,32038674285319895036256262),(1350,77380587633867219133939732),(1351,47832447107091),(1354,12148088992),(1357,57179973738535),(1361,2576128491667288936085707345477676),(1363,9445872513898734256301),(1364,53332622811168),(1365,30830043577577798159613956),(1366,1135008822265348150),(1367,12876304794493026664514),(1369,16711999671),(1371,631424986976139917556459077794),(1372,572017631654699070),(1373,1071983716921057446),(1374,1067474069577007261),(1375,262474119257666047147430658054),(1376,1040435979809603750),(1377,1062977070778040357),(1378,549493036447842323),(1379,423386199232012307),(1380,69822679744544),(1381,67623992074276),(1382,9076798001592225161382),(1384,121501739794500),(1385,2251609936497372893390938420232236),(1386,1842030525804879918),(1387,2150175606465360032561456914800686),(1388,2535563670948496279326199804018734),(1389,309517049676330112222436499502),(1390,11878776864),(1391,101164197052464),(1394,1652879341253935148),(1395,2251609940426824538008949281472556),(1396,103915996913712),(1397,69827377856572),(1398,21104030009139818081447655068085469228),(1399,572010485164728400),(1400,50583374045252),(1401,98410451886118),(1402,269902968825080357342314709038),(1403,68723436593188),(1404,572024229798355023),(1405,1002768005627685544232784904196),(1406,8523726907),(1407,1819512527668027438),(1408,123315045764145496331927584),(1409,495453138984509485),(1410,108307734503444),(1411,32040297616812779986280454),(1413,12818284576),(1414,563017031013433421),(1415,1819524075560099884),(1416,752161617890566214),(1418,554003234286264358),(1419,572014334193680422),(1420,12349415581),(1421,119989097627488584571437060),(1422,14610298722576773791788),(1423,212945636320753039272520499204),(1425,572025878663045180),(1426,57180980633648),(1430,572025877991931983),(1432,76473265944723366846775390),(1433,3689691126247949647876),(1435,8389484597),(1438,77078245480481431733387424),(1439,74357498236005667501957255),(1440,7181320242),(1442,3136189716049103593478),(1445,69825297104943),(1447,891803995416363143),(1448,69825297096763),(1449,262474119626695511910847709250),(1450,119688268305299409180672066),(1451,15053110685878018875453),(1452,16912449552),(1454,68726725247027),(1455,77078245480477032680243360),(1456,8117490733721517818013),(1458,98967322140813),(1459,71335072983970160288530573),(1460,1153060607929073821),(1461,26297162090371741957390355),(1466,6789217039384125939804),(1469,12349513891),(1470,32040297805993102333558828),(1471,1035947774888738918),(1472,9408979013656687059101),(1473,77380587633867778487451857),(1474,1040445876421034153),(1475,109407246106646),(1476,391858251249393671),(1477,123615875171906914477318165),(1480,37782953708079374922121269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696690,get4 s2696690 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696690 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2354358840f0065 0x1a4c1f580e516d2 0xcfc01947d98db6 0x1acc1ef83f305d2) (w 0x15c429f87bf0a7e 0x1ba445989ee85d3 0xe3c1bc82e105d2 0x1b52174c6d10d26)) (q (w 0xfac46a86b10f2e 0x114c17486db01de 0x1a4c54089df0dbe 0xd7c5a2839485d3) (w 0x266a19fc857056a 0x20da229c20f048a 0x28a4329479781da 0x114c3dfc6d104ae))) (q (q (w 0x1b6c37488b30d26 0xe3c17485c10b76 0x114e2728a8c85d3 0xca16cc57505b1) (w 0x16ec4f547e18842 0xba437484b90fd7 0x1ff601b88568ff3 0x9d634c835f04ea)) (q (w 0x19661af822b0cb1 0xd7c32c82750729 0x19640ec42758802 0x155c2948275037e) (w 0xca13ac4b908aa 0x114c07489870772 0x1b6c4f385290a5a 0x1fe4174835f04ea)))) (q (q (q (w 0xd7c19f865084eb 0x22d4335433f8802 0x16c02b804d0ce6 0x155c055852d0a5e) (w 0xcfc12b8a290dee 0x1efa19fc4b9117a 0xcfc3ec43b9917a 0x9d63fc82e904ea)) (q (w 0x9d42e083b90db5 0x9d636782e90ff2 0x217c2c982d90b2d 0xba65c1858e85b3) (w 0x1462100c1370401 0xfac16c433f8b3a 0x114e28088ce8773 0x9262c58249149d))) (q (q (w 0x17322abc4f315cd 0xc822cec26b0bd6 0xa741f9835700d2 0x16f423245cd89ca) (w 0x8ac51944658ebe 0x13942e685950d12 0x15c4214822512ba 0xaf41a9801c8bd7)) (q (w 0x27f4012872c803b 0xb2012c0c90172 0x2ac0bc805b1132 0xae0158665019a) (w 0x8020bcc2750dc9 0xeec1bb42018a9e 0x218c1148095812a 0x15fc5ab43bb8396))))) (q (q (q (q (w 0x1946182892a8aff 0x212232cc05d0ce1 0x12a447b466b850a 0x19ce2a58ab68ce3) (w 0x2b323dfc54d12d5 0x1a6444447d98aa2 0x70e0e18b6a8ff3 0xab2305c20d0c15)) (q (w 0x259c09a42ad96f6 0x67e5bd819e826b 0x2bd2141c283157d 0x130c2ab480d8982) (w 0x97e002825e8aaf 0x1f9a02ec05d0a0d 0x1a641844507925e 0x1f9e12387f68613))) (q (q (w 0x70a18cc3191275 0x12ac5ba41c386ce 0x206e2e089de9033 0x251a3f2c2470fc9) (w 0x9d437488318426 0x82440b864c9067 0x157425188f48c9b 0x10042a282090c9a)) (q (w 0x13f424a884e8c9b 0x714326898d0d7e 0x20cc13a82090a8a 0x9143cb867a8413) (w 0x29b224ac4010d2e 0x1f9434944fd8972 0x19da2adc2130ab6 0x1b6c326ca291146)))) (q (q (q (w 0x5bc12b855b0b82 0x20cc13a81d30426 0x156e10a830c82df 0x191a3cbc21502dd) (w 0x10ae0b787970856 0x8543f88b190d2d 0x95c324464782de 0xb2c437835a8c93)) (q (w 0xb7c239833309ca 0xe043ab829105b6 0x1d6402f81f5094a 0x157c2ae85c10a56) (w 0xe3c3248215061a 0x10ac32384bd06be 0x17c0f0416f82de 0xc3605e852483eb))) (q (q (w 0x5e4105816f0c41 0x5e437685f68857 0x5bc37f842b0e2a 0x157e39580908a4b) (w 0x191e0b782050146 0x32e27280cb08e5 0x22e427f895d0191 0x1b1c12080cb044a)) (q (w 0x11442a381ed061a 0x32e2b880e10d92 0x8942f585cd04c1 0x7b403b872c84c3) (w 0x157a03bc52b0bfa 0x1e0c06587730636 0x1aac292876b0c8e 0x5e42fb84a30ebe)))))) (q (q (q (q (q (w 0x1c5437f8379071e 0x10ae1af816f0856 0x10ae215892702f1 0x5bc21588170d55) (w 0xeea292c16f0e2a 0x213c0b1815d0aea 0x714228820114d6 0x27b2100c4af02c7)) (q (w 0x1aac37b82470f72 0x10ac3af85c71452 0x14943c1845504ae 0x91c012455f82de) (w 0x1aac012c0e907d6 0x5bc2af842b0bd7 0xd541a8800e8abf 0x1e343fb81088bfb))) (q (q (w 0x741c04109848e 0x200c2e684af0d72 0xd7c4d086ab0ee6 0x28a4344805b0b8e) (w 0x10ac2af876b0802 0x1d7c3c1852504ae 0x5bc21585eb02de 0x10a427f8342803b)) (q (w 0xefc5c086aa8703 0x74215816f0f5e 0x9b4061452588aa 0x139c35c821d00f2) (w 0x18fc04e831f017a 0x98406680c90b2a 0xefc355824701c2 0x1dac3d785710d92)))) (q (q (q (w 0x5bc00e842b0a4a 0x760b7801d08ca 0xda203cc84f0269 0x71c363413595ca) (w 0xa544e1810b0a72 0x2f4069416f848e 0xda620b8446863f 0x1ba424a82570c99)) (q (w 0x12e416d442b8426 0x10ac36d4447854a 0x826372820904ea 0x826104883102f1) (w 0xeec0ae84af08a5 0x120a215c26308a2 0x1b92232c42904da 0x1d43d042098412))) (q (q (w 0x1ed2241c06d00ce 0x84c4c6852f0d36 0x170427e82750412 0x82213ac2750412) (w 0x1aac0bc8275004a 0xaf41c0402584ea 0x8262008b4a82f3 0x9d6012821513a1)) (q (w 0x784152804f0511 0x190a027c9a50e3a 0x1a220f0c5470d92 0x176364805d048a) (w 0x1b44ae84eb12bd 0x20bc2dc885f09fe 0x21c127805d044a 0x151c2b886c9004a))))) (q (q (q (q (w 0x9d435580e103c2 0x1b44b0895e80bb 0x1b6364885f12ba 0x16e4344824f1451) (w 0x1b427f82bd0686 0x38402e83f9105e 0x151c2b882750d56 0x17dc25183790196)) (q (w 0x9d4355838f004a 0x120c514868880bb 0x93c136885f02ba 0x384012805f0d92) (w 0x1da036c2750d56 0x34c06b8b3d0172 0x1dac130863f00da 0x15c402e8773094a))) (q (q (w 0x82c2fb84a30d92 0x1aac3af802501c2 0x15ac197405d84ea 0x82457f85a313aa) (w 0x28c2ec82570802 0x205402e8783040a 0x1d7c3bc80250e56 0x7437f809b0132)) (q (w 0x9d4012862104ea 0x140455d81e2803b 0xab41238109025e 0x1dcc35586c9009e) (w 0x1f04027876b094a 0x128c3648379003a 0x6a413a80250bee 0x21aa00ec275004a)))) (q (q (q (w 0x129c36f40259556 0x9c4446404f8dba 0x10ec2cf85a5168a 0x215c01b8325065a) (w 0x1761af8401072a 0x18cc1e383c10505 0x1741af8395006e 0x1761af840110ae)) (q (w 0x215c44d849b0b49 0x1cc4238406d8802 0x10ac273889908e6 0x114c2b8845110be) (w 0xde41c789bd0d26 0x128c22887290d66 0x1c25486df1332 0x24f402e4077803a))) (q (q (w 0x16b424e405d8802 0xee4222813707f2 0x7400384a306be 0x21e1f5854f08a2) (w 0x21c1f584a30055 0x1b6c228869301de 0x7ac36786e900ba 0x1b7c10380770d32)) (q (w 0x1c35989990952 0x3bc0438249003a 0x1ba402e86db0d26 0x7ac10386cf00ee) (w 0x114434c86b30946 0x1c4cc84a90dbe 0x16b4524402b803a 0x874417850107f2))))))) (q (q (q (q (q (q (w 0x85c53586b306be 0x1b7c22885530056 0x15c425189990952 0x1a4c00e80070dd2) (w 0x3344ec806e810f 0x1be074824707d6 0x32e1df858910c9 0x1a4a084c3510831)) (q (w 0x1b4037c6db00de 0x29ac368808704ae 0x1ca401582170cf2 0x266425486df08a2) (w 0x1c251855306be 0x95c036402b803a 0x14ac29c81fc810f 0xfe41df86328353))) (q (q (w 0x1acc452890305b2 0x12a436f85471332 0x78600e80070d26 0x784065858b0191) (w 0x2e2434c84a309ce 0x1b4418680e106be 0x11442a380770ae2 0x1a4c4cc84a90dbe)) (q (w 0xe3c00e80070d9e 0x5dc398407786f2 0x11cc23a8a4f08e2 0x26f4394869300ee) (w 0x12a436f84510946 0x1de00e80071332 0x1acc34988a50281 0x7400384a90dbe)))) (q (q (q (w 0x1de03b86db0b7a 0x128c1af808700b9 0x19b2064c699000e 0x1c25188cf034e) (w 0x32451886da8197 0x1b3c03b86e90d26 0x1c25486df0056 0xb141454077803a)) (q (w 0x8742808a490283 0xac35986930fce 0x2664228867914d6 0x12a436f86e90946) (w 0xae00e800700ee 0xe3c04382010da1 0x1acc251835f06f2 0x1c4cc84a90dbe))) (q (q (w 0x1bc00e802b00ee 0x1ca403b8a6b0cf2 0x266425486df08a2 0xae00e80070946) (w 0xa4c1be8a3508d1 0x16840ea82ed0a3a 0x27544bc85a51572 0x1a3c555890f0322)) (q (w 0x1bcc5c489070136 0x1d6c385825710d6 0x1a6423e835f0192 0x1bac04386f480df) (w 0x1d5c043870c80ef 0x128c1af807700de 0x15fc4d9406f800e 0x80623f839283c3))))) (q (q (q (q (w 0x95c0dd8b890c95 0x826251868a840b 0x5400c800f051d 0x92625586fa844b) (w 0x28b40a6817102f9 0x924099805f0946 0x5f6003820b0412 0x242130c02b003a)) (q (w 0x2461af86f31712 0x187c16d80a1170d 0x20743798b890522 0x6ec00384a306be) (w 0x1a64015805f0e4e 0x7400382610ef6 0x5bc25586a284eb 0x128c1af80870e66))) (q (q (w 0x824130877b0492 0x1c01582750422 0x28e4322416f803a 0x1c13a821102de) (w 0x1b1a0b7c02b003a 0x98c52285390396 0x12ac36042098266 0x74255800684c3)) (q (w 0x245406e868484eb 0x188c1488b330cb2 0xefc1ef83f306fa 0x5a43cc8684851f) (w 0x245441780dd10be 0xdf43198b3307f2 0x15c4130869908fa 0x26c351828f01c2)))) (q (q (q (w 0x1c124816f0132 0xa3e1af801d0056 0x15fc31e81510c25 0xa1c4d9828f0782) (w 0x1ccc5c48b8b04ea 0xd7c2bd864500de 0x26434c824908fa 0x5f43bd81bb02de)) (q (w 0x7400387270056 0x78a037c02b124e 0x6b40ce8abb15d2 0x84403c812f029a) (w 0x92402f826100de 0xac00e80070946 0x12a402e877680df 0x12a437c405d800e))) (q (q (w 0x15bc07e820880f3 0x11f400384a30196 0x1c251845103da 0xac105806f003a) (w 0x53c1278adc8197 0x7b408680db0352 0x17c10586a901a2 0x1c251868b00de)) (q (w 0x174015820b003a 0x32c03c869903d6 0x1d6202ec01d000e 0x32c02e80fd8952) (w 0x196a02ec01d000e 0x18d429e805306ea 0x1c642b88547137a 0x1fa40ed81b90192)))))) (q (q (q (q (q (w 0x252c089810108fa 0xa4423984e50056 0x1c2518451103a 0x8a2065c06f003a) (w 0x9941208669039e 0x151c3638635061a 0x1dc34a87030ae2 0x252c07c81130196)) (q (w 0xde41c7881d0522 0x11440f6805d06be 0x1c251806f0056 0xdd444740cb803a) (w 0x1b1c31a80530cb6 0x1c642b88547137a 0x1adc06486cb0e52 0xac22881ed08fa))) (q (q (w 0x7400384a300de 0x544116861280a7 0xf0414c895a8193 0x3240a8c63d05c6) (w 0x2e2c31582871366 0x14c04381bb1712 0xd7c2bd80990136 0x1bc22a80070946)) (q (w 0x11f400e805d0d32 0x227c00c40538196 0x26f431a8669039e 0x151c36386cb0e52) (w 0x1ad403b87030ae2 0x11440f6805d06be 0x1c251806f0056 0xbfc28b4077803a)))) (q (q (q (w 0xefc26882ed06fa 0x6bc2c985911572 0x942b4822b09ee 0x1d8c2e38257040a) (w 0x15845c4875b0aa6 0x1bc22a82871366 0x18fa012c35f003a 0x9436389bd08ae)) (q (w 0x26404d872913b6 0x1c2c35084931716 0x7b403b80530d7e 0x1c251847d08a2) (w 0x17434c806f0056 0x112c4d94025803a 0x40417184770c7a 0x8140eb82911666))) (q (q (w 0x260418a8aff06fa 0x1c251835f0f0e 0x176422a81bb0192 0x14e04880990136) (w 0x54412b84010501 0x182402982871366 0x2e2c06485cf0c56 0x115404880990136)) (q (w 0xd7c0dd8b411712 0x9403c878901fa 0x1c2bd805d0d32 0xac493806f003a) (w 0x128c10881f4804b 0x1bc015801d000e 0xea41c94025804a 0xae318863714ca))))) (q (q (q (q (w 0xca029c2a11325 0x199202ec3db07da 0x12bc150884311fa 0x2b4a037c45107e2) (w 0x1f4c1b28795065a 0x24fc55483950732 0x142c59840778802 0x1d406b407989a2)) (q (w 0x11442578842810f 0x3260cd815c8123 0xfc41ed83ed0149 0x35e0d88b0e8197) (w 0x3f622881131155 0x35e13c80d704fd 0x10141b285690761 0x5be0de81d882a3))) (q (q (w 0x1b6200879500d9 0x28c0f980390731 0x14c42b082ea82fb 0x1bbc3d4419b8a52) (w 0x6a61f88809071a 0xdbc1b682fb0515 0xaf416282a30536 0x12cc16e82df070e)) (q (w 0x238407d828c837b 0xb3c29b836f093a 0x6f41c3838d0052 0x2aaa014c5410966) (w 0x275443580a3035e 0xd941ca41bd93e2 0x172c2f3809e839f 0xd9c56341ed8d32)))) (q (q (q (w 0x38e071843283eb 0x7b43ef83670729 0x82646d8392840b 0x292114c1b30ced) (w 0x4ec25080430682 0x6c02682c50536 0x3bc4fe40438a9e 0x14dc4c98043089e)) (q (w 0x26dc47d836d06de 0x6a2021c5e507c6 0x171c35083f1140a 0x8242d240438086) (w 0x1c404140a58f2a 0x10c49382168107 0xcdc00a41a99456 0x7c0de4209861e))) (q (q (w 0x2840dd870503ae 0x11b41c541bd93e2 0x165c4f685330336 0xfc40de822b0b26) (w 0x171c09086a113b6 0x1a6423e886b04ae 0x6a437a870b0ec6 0x156c36d40438086)) (q (w 0x10e021881b0337 0xe120d4c3f113d9 0x12720dec3db06da 0xc5c1c642418c4a) (w 0x9962b887ad0daa 0x128213ac5330709 0x4e62818139058e 0x1102140c2e91055)))))))) (q (q (q (q (q (q (q (w 0xd54220428786a2 0xab617d828c851f 0x267215ec25b0c31 0x26dc1c380ab06de) (w 0xb1a167c0e1058f 0xfc416342d98d22 0x16d2175c6a305bb 0x6a434942fb8a0a)) (q (w 0xd742d682d68353 0xc5c17fc7d500b6 0x8a42b887ad0daa 0x10ec1a2827f0dd2) (w 0x18dc32086d0861b 0x1b542d982fd0a96 0x15c41fc83ff07f6 0x1b84374830d0362))) (q (q (w 0x9e4127827f0da6 0x1acc163430d8456 0xc3618680db062f 0x24b43fa82510da1) (w 0x1b8437481b10692 0x1a4a192c1890da6 0xc36186832d87e2 0x35c28789790c6d)) (q (w 0x10ec554851f04fe 0x35e200893d1382 0x36c35982dd0d25 0x8ac18680d7065f) (w 0x15c4196859281af 0xac1b287fc861b 0x57c03b8b0f0fea 0x1b44560813702ba)))) (q (q (q (w 0x1bf43ee824f0dbe 0x14d42b085750b46 0x1e428f85930ada 0x10e421d8aa9077e) (w 0x24fc37086b30da6 0xac06d81a88057 0xe3c18686e91166 0x7b203bc0d71332)) (q (w 0x9d42c9407983ea 0x10041508439077e 0x4e609c801481af 0x113c16b82bf0065) (w 0x26dc02d82ff037a 0xefc1a282a11416 0x1eb202dc4390876 0x1b7c1df84a91226))) (q (q (w 0xc942a384ef087a 0xffc1fd85b30b6a 0x9e4127805b07f2 0x1ba42b8827f0452) (w 0x8a20d4c22b00ee 0x8ac200827f00b6 0xb1a02dc0770352 0xb7434a41a98d9a)) (q (w 0xcbc02d42758d6a 0x1be18c806e80b7 0xb3a17fc30d0dd1 0x1b3435782cf87e2) (w 0xbfe02d82fe861b 0xae19784010055 0x35c06d806f0d25 0xbfc01584a90dbe))))) (q (q (q (q (w 0xae36d807700b6 0x9fc13c81b10c81 0x1acc07682c680b7 0x29bc33b869307e2) (w 0xac2a985c70ae2 0x1de4cc806f885a 0x24e406bcaaf07a5 0xfc44b089d285ff)) (q (w 0x13cc15887b68633 0xcbe49e877e864b 0xb7a16cc31905b1 0x16245024319895e) (w 0x1b7c150845108e6 0xd4c01943418946 0x12a41a0434386ae 0x1bc03b842d0056))) (q (q (w 0x184c4a9861880df 0x6240b082510bb2 0x9fc13c8651003e 0x1de0dd870503ae) (w 0x2a1435b82dd0d2d 0x1bdc3d382d88313 0x5f403b822b069a 0xefc21d86990376)) (q (w 0x1ad203bc1f50872 0x1bdc16380d10422 0x10ec0378077069a 0x19ea03bc439077e) (w 0x2ac057820b01ce 0x10ec03b834d00be 0x2a24037407780de 0xb7a03bc07701b6)))) (q (q (q (w 0xb66150805f0976 0x28141df8437068a 0x2c6a03bc07700de 0x94430843418142) (w 0xabc1c8824086bb 0xd9629b87288483 0x199c2e7860f04bd 0x11345c4821b0cc6)) (q (w 0xbfc23181050a46 0x86e06b83050616 0x144c10d86c105d5 0x35c537830b0dee) (w 0x1a64012857b122e 0x1dc1fd83ff0802 0xefc502843d0ae2 0x2bfc02d40d7887a))) (q (q (w 0xb74353421b8c6e 0x1bdc06f821b0d8a 0x35c34c8a6f0692 0x15c403b83fb07fe) (w 0x35c06d8a8881af 0x84413a40d780de 0x1bc53786f701a2 0x100418680d70ae2)) (q (w 0x1bdc0c440d180ee 0x1bc068857114de 0x1dc20080d101e6 0x18c4306407780de) (w 0xa840a082da81a3 0x35e07e805f1416 0x98425582cf0d45 0x3e406b40f380ee)))))) (q (q (q (q (q (w 0x3ce07980d78122 0x1f5207ec25700d9 0xccc165801506ca 0x17c16c81bd05b6) (w 0x12a435241418542 0x128c0a082488313 0x86e007828c837b 0x1dc037838f0379)) (q (w 0x1bc03b84a301e6 0xf8c2de826480df 0x1acc07482c680ef 0x3ce03786db07c6) (w 0x49a0dec36d1129 0x49e2898a9b09aa 0x1a8212fc39114a9 0x98603786bf059e))) (q (q (w 0x27c448683911341 0xf8c07481a904ae 0x243412f89a08353 0x95c53b870284bf) (w 0x3c4392868c84cb 0x3c63818a9501b6 0x3c453b872304bd 0x3cc03b81a904ca)) (q (w 0xe4424440f184c2 0x29542d085a50a3a 0x1dc3b784f104ae 0x1c62078c26101e2) (w 0x98407980770bca 0x584338407781e2 0xad440685071516 0x243419288ed12f2)))) (q (q (q (w 0x1794226871109e2 0x49a0d4c25304b2 0x25e415a83f9138e 0x268419280e911da) (w 0x179438884f1121a 0x1c32093c3e30352 0x19c2093c1270bca 0x49c03b41a98362)) (q (w 0x98434c80f301e2 0x12ec0a040778492 0x1de0798077071e 0x6c4119857d0ce1) (w 0x1b0c16786a481e3 0x103c5bf407780ee 0x15c42de828081e7 0x1dc1f1806f0086))) (q (q (w 0x12dc53d404384c2 0x79a037c5370a5a 0x213a093c5951192 0x49c35986750272) (w 0x14ec29b836d0536 0xe1c4c9852d0a66 0x98402183e300ee 0x19d41088b7a824f)) (q (w 0x10c09388fb00de 0x25f2021c26100ee 0x22c0f6406f808e 0x46c1558478824f) (w 0x28142c4802a8273 0x1144150847300a6 0x10c03b84af01ae 0x1ba412b86d08057))))) (q (q (q (q (w 0x184411681d68087 0x3d45558609020a 0x241c0f880a3074e 0xfd2029c1bb10ba) (w 0x182c2ac4077876e 0x1c4437084b5041a 0x1f3437040d78efe 0x1c443a687710ece)) (q (w 0xd141608b8481eb 0x254c1488771122e 0x50607a874d0dc2 0x1dc406b84ab0ef1) (w 0x2ba06bc14101ea 0x48424840f580ae 0x8361e485848283 0xe743ec82af0281))) (q (q (w 0x204c21384c50986 0x1d34388877f01ae 0x5061fc839e81af 0xcbc2a881fd0a76) (w 0x93c2d042538b32 0x204c26184c704a6 0x35e3a680d70e22 0x22b2129c2130d29)) (q (w 0x1144561425f89a2 0x236426886dd03ae 0x27d436f8563115a 0x1b9c36d85bf0dd2) (w 0x6ec33e8555042a 0x4040eb425384a6 0x83c129869684c3 0xba433c872c84a7)))) (q (q (q (w 0xba2132c9ff05a2 0x9d61eb8573135a 0x164c55382650495 0x304513839d0a56) (w 0x15cc1798829017e 0xf5c220844501ca 0x1d041b6827484cb 0x9413287508503)) (q (w 0x9961eb84410502 0x1a0438481b31591 0x279c2a185450fda 0xa062b983d705d2) (w 0x19fc3a2825704f5 0x14b42a282750e0e 0x277c4f982e913ce 0x164c1158281003a))) (q (q (w 0x36c2b982f704ca 0xf5c22280eb0882 0x6cc4a78592803b 0x15cc012802b0cfe) (w 0x46c17c426587ae 0xb4451385fb01f2 0x3e64ff839d059a 0x3e413aca210d01)) (q (w 0x36c00e826505d2 0x2fc115844101d6 0x111407280c10496 0xf5c2c9858f02fe) (w 0x20a413a40bf8ae6 0x15cc2c9822b017e 0x3ac06d801d04ca 0xe8200ec3d7088a))))))) (q (q (q (q (q (q (w 0x14dc1cd40bf8aa2 0x23fa060c4770bf6 0x92e2c780f98a52 0x171a0dec3dd0379) (w 0x9962cb85950ae2 0xbb203cc0790409 0x9438342058786 0x198427142758e12)) (q (w 0xd24468427b8c36 0xaae25684768503 0x11ea15ac23504ed 0x764080852104be) (w 0x1cda12fc23503ba 0x1272168c0250056 0x102207dc0fb01fe 0xefc2c340ff8f7a))) (q (q (w 0x12a400342dd871a 0xa4423082dc85d3 0xbae15d892285bb 0x2c8a17fc4e508f1) (w 0x34227430d846a 0x20b2192c0170026 0x26c58f432f87d2 0xc921b2c1bb0132)) (q (w 0x38400d43259512 0x4c0068017064a 0x4e04c86e2801b 0x122200dc36306fd) (w 0x2752192c48b056e 0xdd62b1825710f2 0x19521acc3590639 0x15442a4865b04ae)))) (q (q (q (w 0xe1626c85808703 0x1524146828b1215 0xa2c1d0438b801a 0x19721ccc00d051a) (w 0xfe41cc854d1342 0xe721c5c38b0caa 0xe2e1c5800d0516 0xa2c1c583810741)) (q (w 0x14221c0c00d051a 0xe2e24e84970346 0x3121ccc4b30279 0xa341c443a980ce) (w 0xb6a1d8c00d0512 0x1c25183b780be 0xe043a7828b0512 0x3417882f505f2))) (q (q (w 0xec61d8864f089e 0xec435c84bd076d 0xbe41458289089e 0xbc600682f105ea) (w 0x21fa17cc5410731 0x29fc42643998ac6 0x15432b43b185aa 0x3c17843b78096)) (q (w 0xd5452980190773 0xf1e2df8a868783 0x1e12024c0490105 0xf2c21e40838792) (w 0xbe017838c87a7 0xfb64e682a1139d 0x23621fac20f1455 0x59413f44098a42))))) (q (q (q (q (w 0x6ec50d416d82da 0x276070809c8833 0x88e06382230199 0xaaa215c40d144d) (w 0xf741c342ab88a2 0x15c18c82ca8867 0xaec00742cb8012 0x14ec3e8431992ae)) (q (w 0xe82220c24f03fa 0x150c160803b0a6e 0x185c4b184f48743 0x9f2225c62d0c5e) (w 0xc92229c5a50862 0xdc3fc43258896 0x112e1c987910042 0x289a03fc07f0b71))) (q (q (w 0x13c43d144578a86 0x118e246898288c3 0x4a202bc0571339 0x1b3a094c3ad011e) (w 0x201c34a43ad80be 0x2d4456c43ad875a 0x158c2d1897b032a 0x295c0d38846832b)) (q (w 0x1422234c5710b66 0x854373446d834e 0x8840b980c888e3 0x11fe1ab80488193) (w 0x80a241cb670641 0xe7429d82af1622 0x194190439d873e 0xb1459f4065854e)))) (q (q (q (w 0x11b424c42a78a9e 0xeec0f181f704c6 0x80a190c1c50a9e 0x153c09b88cf034e) (w 0xcec1108320834f 0x11442a786bb0406 0x14cc0ab8017038a 0x78a190c37306de)) (q (w 0x7de0e2822103ee 0x23bc11f81df05c9 0x14cc0ab84510776 0x12620abc37306de) (w 0x153c0ab81f70642 0x89c2ef415788a2 0x55e228854f02ae 0x45c23a817f03cd))) (q (q (w 0x45c0d3815c822f 0x714228801702ae 0x55e22882a6802f 0x213423a82a71291) (w 0x14f41bb82f30992 0x714228854f099e 0x45a0b1c163002e 0xe2a0efc1c508a2)) (q (w 0x153c0ab828b05ea 0x77c0b1801708a2 0x7140d384510cf2 0x22ac1444157801a) (w 0xa2c08d816388ee 0x114424c84970276 0x153c0ab800d002e 0x58c08d82f083ef)))))) (q (q (q (q (q (w 0x1e6c08b826282c7 0x4ec35d81a70406 0x5c0e2845102c6 0x7dc2a78157001a) (w 0x153c1648b3e8277 0x11d411f84c882af 0xa244a482a903ce 0x46c1c0416388a2)) (q (w 0x77c0ae816308ee 0x153c24e80fb026e 0x4ec0ab8017038a 0x5e09d82c108a2) (w 0x46c00782a905fd 0x5e257801681f7 0x4de36b80250db1 0x8d42b1850d1159))) (q (q (w 0xf541f080328277 0x58e0e584ec82af 0x86208ec2cb0239 0x7ca068c2b901a2) (w 0x160a0d3c1f10432 0x77e11b827702ca 0x8ea0fbc4a90dbd 0x107c22b42198836)) (q (w 0x89e1f0828e8443 0xd62101c5510405 0x130413d40eb81d6 0x34601c80d08477) (w 0xd9211fc00d0c09 0x24f40ca427b8d32 0x97e582825e832b 0xa0c2f480050001)))) (q (q (q (w 0xdf41e683c516aa 0xabc19583b10522 0xd7c0128a470f22 0x634c80070946) (w 0x1fe404e802115a1 0xc1c599409d8d26 0x106c03d86e88507 0x27f4178809d07f2)) (q (w 0xd7c00080a301d2 0x9437384a90dc2 0x1b4425184510cf2 0x7dc4cc86cf002e) (w 0xfe44344001800e 0xec4077832f055e 0x20741488693109a 0x114401284a30002))) (q (q (w 0x6003899903ee 0x1ee00384a304bd 0x286442a84d1143d 0x27611a829106f6) (w 0x2d9411181770199 0x18ec55e82228147 0xb6016822284bf 0xefc051825f08e9)) (q (w 0x3bc03d809d06fa 0x114400081d30d26 0xd7c4cc81f70dce 0x2a2401280070946) (w 0x24842f8400181d2 0x25ea03dc37d06fe 0x3413142018402 0xa3e442807a8513))))) (q (q (q (q (w 0x149a05ac0b502a1 0x21020a8cb4116a6 0xa9e11c8aeb02d6 0xa2c14680bf0cb5) (w 0x3340bb8030817f 0x5de188830f0446 0x314151829f00ed 0x18e0318031019a)) (q (w 0x1ac203bc06908fd 0x120418440c58b86 0x94015873a853f 0xaa62a8870e8547) (w 0xfac35880f30889 0x1d2c15187730b82 0xae61a88b7e81e7 0x283c079843f003a))) (q (q (w 0x1cec15187730b82 0x1704224874b004a 0x1d2c151877307d6 0x110a164c41501e7) (w 0xfac07288590572 0x10345bf42b981e6 0x3ce07982b90822 0xb2415cc0e5065d)) (q (w 0xc141c240f381e6 0x1b9c01586d68593 0x1084070831e8597 0xbce1e886e685cb) (w 0xef217ac5350f91 0x297217fc0bd07b2 0x43c04305843e 0x2c64356430785e6)))) (q (q (q (w 0xc3e373820b0613 0x226c3ba848110d1 0xc3c38b825701fa 0x1e1420080070946) (w 0x3f618387610f02 0x1fa440e845f0c3d 0xc3e0dd800706be 0x58413f80dd16b1)) (q (w 0x1cbc2e58601020e 0x2392190c70103aa 0x260442e87750242 0x21041198aff0c82) (w 0x1764255876d0642 0x7d4157830f0136 0x128c397877d0726 0xd7c5c480fd000e))) (q (q (w 0x6ec18387610f02 0xc3e55682110e02 0xa4c4d9898101ed 0xbb431e861506fa) (w 0x8cc2e985d9062a 0x26404d868f045a 0x1cbc3be87e91082 0xc841bf40f78376)) (q (w 0x1cbc3be85dd062a 0xc3c1ff83fb01ee 0x2ab410887011712 0xc1c3b080fd0b32) (w 0x8c40e429386be 0x120406843218136 0x2845478907148e 0x117c31c40a1800e))))))))) (q (q (q (q (q (q (q (q (w 0xc8405082930bba 0xc3c1ff83fb01ee 0x2ab410887011712 0x1d841af872f0efa) (w 0x16643c08007060e 0x346373830901fa 0x1fe2bb80bd00fd 0x1b9c3dd83070331)) (q (w 0x107c1d240bd81a2 0x9fa068c3710a9a 0xdcc3d840f781b6 0xbb41a383d281fb) (w 0x66658083ff07f6 0x279a149c5bf13bd 0xc4c23d43078b7e 0x24e049853c8613))) (q (q (w 0xec40bd83130239 0x47615589a7109a 0x24a155c3c915e1 0x5b45754093812a) (w 0xc3e2b885c8812b 0xf2c21b83030b01 0xcbe12a85d68643 0x12221a3c0210531)) (q (w 0x186c18243598656 0x85a10fc21f0b36 0xc1605580ad00b2 0x27c48382551639) (w 0x41c30386030bda 0x5f403c4365803e 0xcc403087f482fb 0x1bf2030c78f0b42)))) (q (q (q (w 0x2f43a1426984d2 0xf241bf43778ea6 0xbfe20782fe86f7 0x13ec091890f032d) (w 0x99a091c25d031e 0x6ec3d581f3031a 0x2ac02682f0831f 0x107451341979392)) (q (w 0xf840c942678a92 0x6fe0df8ac48327 0xe0634f80010d39 0x1544450842b0631) (w 0xa8e151874a870b 0x2bb2168c2d10e8d 0x108418f438b8796 0xe9629088ac863f))) (q (q (w 0xbc21d8c2f30ec1 0x1b421ddc9b7140e 0x186a1decab30ab6 0x9434f4237846e) (w 0xfcc39f43d38d3a 0x29cc05e440d87be 0x156c374440f804a 0x84c53483868823)) (q (w 0x73e1fd81ce883b 0x14a0ccc61b0331 0x24c06c4053830e 0x9ee01a827a8127) (w 0x95c4f8886b03b6 0x9ec0f7441f8376 0x1efa13dc1bb03e2 0x28a21fc86b0242))))) (q (q (q (q (w 0x277423a825301de 0xefc36e8451095a 0x22b42c2891d09a2 0x84c1d682350ac6) (w 0x66c40d88110762 0xa4c20840a38ab6 0x472051c19b0146 0x11442a084b302b6)) (q (w 0xef40f583a0823b 0x94e1b684328337 0x134c44882dd10a5 0x12607380488527) (w 0x24a16ec8e111e1 0x17142d485a70b56 0x10b41de81eb0122 0x277c05189ab08a2))) (q (q (w 0x9842a084ad02b6 0x6ec11a82dd0b6e 0xef42a0815b075a 0x26ac25684510af6) (w 0x156c36e40918146 0x2464ec809104c3 0x169c2d5803f0125 0x171438982f90b52)) (q (w 0x277c0ad82a1059a 0x12b44d58337023a 0x1504048826108a2 0x10b42ad83bd03d6) (w 0x247a01fc57b0146 0x2461e484d3118e 0x28c049c3c91431 0xca01fc03f09a6)))) (q (q (q (w 0x19dc1f783dd02f2 0x36c06e82c70fc6 0x194c11a8a20823b 0x28c2ad8553023a) (w 0x171410983ad001a 0x15ec051842d13be 0xeb42ad803f0dae 0x171201fc8110426)) (q (w 0xb044ef85371216 0xef40f585410076 0x15ec051842d0ab6 0x16ec234403b807e) (w 0x5419b8040807f 0xeec29b829b0052 0xfc4404838d04a6 0x156c34984b30146))) (q (q (w 0xa601d855b0dce 0xec2ad819b06ed 0xe8409b403b8052 0x156c1de81eb0052) (w 0x9b406a40298076 0x8f41d4403b80e6 0xee05c803b043a 0x1332020c0150771)) (q (w 0x294c10d40a38bfa 0xb6a06ac35506a2 0xab208ec2c511c2 0xbc534400f801e) (w 0xf64020402f870e 0x1020cdc3e90756 0xcc407f40198032 0x3e00a800e8083)))))) (q (q (q (q (q (w 0x561ef83f30031 0x16fc1e383690335 0x146c180855681ff 0x170400e419b8a2a) (w 0x134c20484d6803b 0x89c14380188427 0x762e083e3003a 0x86e36d89e50dd1)) (q (w 0x1b6c34980e101fd 0xf1c1b48156844f 0xcba130c0e90b7e 0x241f6428784a2) (w 0x14b402b815b0ba2 0xa8425c80290712 0x118c33540099416 0x160422e807a82b7))) (q (q (w 0x7ca03dc35f110a 0x8403d8521053e 0xaac20780a1148e 0x1f8203dc3c9000e) (w 0x78c1d640a18852 0x7ce2148b5e83c7 0x1b62043c429010d 0x2c3a14dc6d7000e)) (q (w 0x1c1654095812a 0x1b7c01486e4853f 0xcc1b589e0855b 0x1ffa162c36b0f3a) (w 0x13c44d786e7065a 0x10c2a686e90dbe 0xb12166c9a90aa2 0x1b7a162c2cd126e)))) (q (q (q (w 0x1ba42e184f10052 0x1b4417088c2859b 0xa436f89f505f3 0xb840cb43018dce) (w 0xc04374880506e6 0xcb641a86928603 0x19da197c0dd0ca5 0xf2405680e70d0e)) (q (w 0x1f5c19686d70dce 0xc6c00943558aa6 0xc6e1af8965149a 0xbe21b4c2e10159) (w 0xd5411a88b10636 0x1b7c17e86e10da6 0x1b5c37383c90052 0xcbc18086d9065a))) (q (q (w 0xc0611a88b085f3 0x88611082eb0065 0x21ec01983191245 0x13642c3431b8d66) (w 0x88617c822086ab 0x2b20e4c1c90759 0x11bc08f40ad8fae 0xe34296853b0aba)) (q (w 0x1f5c20e802f070e 0x10e2017c3ad0aa6 0x230c368411f8786 0x38405086e90342) (w 0x1b6417c86e70d26 0x129414943898442 0x1b7c1c682a10dba 0xf2436b83bf0052))))) (q (q (q (q (w 0x8d4017438d8dce 0xe341e486d7077e 0xb841da402f8dce 0x28a4127807e871b) (w 0x1b440d086e90a7e 0xa41c686771186 0xe3601986d905c2 0x154c1aa82350159)) (q (w 0x25bc320435585c2 0xd541fd863713c6 0x1b6437086d30872 0x2b446186d10646) (w 0xbe41c6855305c2 0x1b9c1c4802f065e 0x113a017c6930442 0x5fc042806500e2))) (q (q (w 0x2e405d824d02e6 0x1acc06380cd01c6 0x62c28c406580d2 0xcfc13e407189ee) (w 0x1df4015873c82ff 0x22b40b08aca8443 0x5b6119816d04fe 0xeb2121c2430759)) (q (w 0x42c1d64115822a 0x7960f283ac8217 0xeb20f3c1e70759 0x8441d641e983d2) (w 0x43e08783ac8423 0xeb2103c2070759 0x71c1d641c5838a 0x44608883ac838f)))) (q (q (q (w 0x85a08dc11b0759 0x91c1d6421783a6 0x67e0cf83ac848f 0xeb211ec23d0759) (w 0x25c1d6424d91ce 0x5660e98158812f 0xeb217cc49f0759 0x20641d6432394ea)) (q (w 0x87610e83ac867f 0xeb2046c08d0759 0xa541d642e785ce 0xd563f283ac852b) (w 0xeb21c4c7e70759 0x74c4e541398272 0x88e0e98222871b 0xb207dc0fb0759))) (q (q (w 0x45c1d6402d83a6 0xe860e98482822f 0xeb20bbc1d302ed 0x74c12f4017802e) (w 0xea64b483ac84bf 0xc121d5ca690759 0x2441d6430583a6 0xee01d83ac8123)) (q (w 0x1cea032c1d300c9 0x1e3a0e9c7410052 0x1062b185a10082 0x77604d85f503b9) (w 0xeb61ee83ef0031 0x151c2dc830f0b69 0x74c012874a861f 0x15e40e3853c83a7))))))) (q (q (q (q (q (q (w 0xd461a883c08763 0xed611e87990439 0x2fa11bc22f046d 0xe8c00c40bf801a) (w 0xee63ff83e107aa 0xeee1eb83e70631 0x158c3c781df1545 0xf062338738877b)) (q (w 0x79205ec0250179 0x22b40e243c38a5e 0x158c476812103fe 0x1aa1e3c4d309e2) (w 0x9ec420806b850e 0x27444943d58136 0x2761e48301046a 0x116a1ebc24703c5))) (q (q (w 0x297c2c3856709a6 0x163426443dd8b0a 0x195c02680ae87bf 0x7a40f1811b0392) (w 0xc8c340404d8456 0xedc0268adf0366 0x2ba026c6d905f2 0x6040184217842e)) (q (w 0x85a018c11908f2 0x264c2e141198ce6 0x294414f41818b8e 0x85e1df86d90dd2) (w 0x30c06c80bb07ed 0x1e0450a824f13ae 0x1dcc3c1878b05de 0x128c1b68181042e)))) (q (q (q (w 0xc408c8a05067a 0xafc19c828b0a6e 0xb7c25c84af0676 0x15c16c82a105ae) (w 0x34299836b1416 0x4e41ef81e68177 0x281401880bb0236 0x14ec17782bf0516)) (q (w 0x3402b82d70a6e 0x1a4a018c2a11416 0x3c16c8a0507de 0xc6505803106da) (w 0xb6c1898333001d 0x14dc15084bb0f96 0x282c006805706da 0xac34f40578062))) (q (q (w 0x30e01586d88177 0x1b6c21e8aef0f49 0x36636c83bf068a 0x3642d780c30b91) (w 0xcdc1a983350dca 0x28141888009001e 0xdac01880d500ae 0x34296853306da)) (q (w 0x3a004c9cd1416 0xe4a007c36f06da 0xffc27982b10de2 0x15e05e82ca8063) (w 0x31204ac09504f1 0x110a061c59901ca 0x1ba420b80ef06a2 0x154c34983e50186))))) (q (q (q (q (w 0xbdc1dc86d90056 0x64c00783868187 0xda2061c0c302ae 0xefc16340c59016) (w 0xb8435980dd0872 0xbea06ac0c30db6 0x9b419680190142 0x1ba434985c9037a)) (q (w 0x1b6c06280570342 0x36601580c30aa6 0xd143cf8049089d 0xefc1d6843700ea) (w 0x8f41da80670f66 0x35433b80d9043a 0x15c0d086e90d66 0x1b6c06282e10d26))) (q (q (w 0x48457940d58186 0x93c0b88b4f03ce 0x12404380810666 0x11e03a844f008e) (w 0x11c028811500c5 0xfe4170803b00ce 0x684374821d01aa 0x1acc11e80c500ae)) (q (w 0xac06186db0d26 0x95412881988077 0xeb2023ca2901ba 0x11c33b83b50076) (w 0x1acc370821d02be 0x15c0d086e90da6 0x1b6c06282e10d26 0x154c2e487c30186)))) (q (q (q (w 0xb8402b81a10dd2 0x30c36d80c50056 0x21201dc0d507f2 0x21c11f824f147e) (w 0x2841a9807501c2 0x15c11a86930032 0x1440bb40478cee 0x1bc227404980d2)) (q (w 0x5cc05c80650092 0x334063822302b2 0x19dc02383ef00d2 0x17240de80e10076) (w 0xac06185530d26 0x6cc06e8872808f 0x30c36d8057008e 0xefc18b40478076))) (q (q (w 0x11c37482351072 0x1a4c01d805701c2 0xec4e286d88077 0xff408f40478dd2) (w 0x1b641b588a88093 0x11c2b185d50076 0x1544103819e808f 0xf404b894880a3)) (q (w 0x8ac0f387dd07f2 0x152437485631072 0x1b4421282e10a5e 0xecc129803300a2) (w 0x1b641b589e11152 0xf634980470076 0x1b9c02e82bb0589 0x1ffc01d86d9007a)))))) (q (q (q (q (q (w 0x1b4201dc03b0db2 0x10c50a403d93ea 0xa401e86de808f 0x1b9201ec03b0dca) (w 0xf601e803b07ea 0xec37282610dd1 0x74179403d807a 0x7601d86e5007a)) (q (w 0xf634986b3059d 0x1b9400e86db005e 0x14fc01f401d8076 0x1ba4021878e807f) (w 0xf4373801d07f2 0xf40178a81044e 0x192a028c03b0dca 0xb344bd4057920e))) (q (q (w 0x1b6c02885bf0dd2 0x1b9c00e83f9005e 0x7601d86e5007a 0x80c54580f10389) (w 0x93c02182570072 0x9a4090818d0a42 0x2c5c49f86fd0b4a 0x13c42cc86e10952)) (q (w 0x75c0b585148073 0x1b9201dc2330362 0x8b40b7403d917a 0x83c02189a080a3) (w 0x1b6401c86e51182 0x7436b8989017a 0x290433b405d8b32 0xcbc21d8063869a)))) (q (q (q (w 0x104c15c40658d26 0x1ba403286db0d26 0x1ba42a4831b00ba 0x14fc183406f80ba) (w 0x1b6400086e500eb 0x1ba403286db00de 0x17600e86d700ba 0xdea032c1611081)) (q (w 0x1b6c04e82ab0896 0x1b6405e835f0002 0x7436b80290dca 0x4f414e838480df) (w 0x28c16e82d5089e 0x1144359884506a2 0x206160854d095e 0x153400888a10279))) (q (q (w 0x9c184835a8023 0x133416d8343066e 0x82416e4085854a 0x44042844f023a) (w 0x250c2a684af08a2 0x1bc008c0810582 0x34402e86df095e 0x1b7c257806f0582)) (q (w 0xb04068405d80ba 0x29bc33b40118022 0x93c1ce804280df 0x206278859908c2) (w 0x13c40388a9b1629 0x10c2a8839c80e3 0x285412783f9010b 0x1b7c02e859909e2))))) (q (q (q (q (w 0xabc04040a18022 0x165429485330736 0x18b415b8b148103 0x28e30885a108c2) (w 0x15b40d4826f064e 0x20426886710a26 0xe3c1fc86e115fa 0x28a040c4f10456)) (q (w 0x61c58a40a392aa 0x20402e40c38316 0x28437380110dbe 0x28c12780848103) (w 0x16641c783f90dc2 0x3ac114408589e2 0x2142018b250db6 0xc9c5818b24810b))) (q (q (w 0xdf41a3837e818b 0x258c19286270a46 0xc72063c4f1085e 0xd1406386db01ee) (w 0x1b8426e81650f8a 0x13c4062838f0da6 0x3160d4801d0dae 0x197c1d782590b41)) (q (w 0x30c19386710606 0x13c4062808500e2 0x17422a80810da6 0x7dc05080110dbe) (w 0x150c1cf40718022 0x1b9402e83f90a6e 0x50402e408180e2 0x21603886e50a86)))) (q (q (q (w 0x12e422380270181 0x9c53e40a1854a 0x11cc05084770632 0xdc44d1828d054a) (w 0x12e4040808506e6 0xfe435980710dca 0xbc10d402780ba 0xfe4359803f0972)) (q (w 0x9f2038c6e900ba 0x1b6c06e87c511f2 0xd0c1a886770452 0xe8407d4081868a) (w 0x284c349408589ca 0xc644bb80850b92 0x20415285370576 0xdc403886e50d66))) (q (q (w 0x9c37485490a66 0x1741fc80110dbe 0xfe415280811422 0x14cc374854900ba) (w 0x9c03886e506e2 0xa32008c0110dbe 0x1acc1b980110fb6 0x1ba4402805d07f2)) (q (w 0x12a414d4011804e 0x9045234027803a 0x1b44268883b16ba 0x11442a3801708e6) (w 0xa4401080270dbe 0xf24155840f013a 0x425186db1166 0x2f402e86d30536)))))))) (q (q (q (q (q (q (w 0x7436b80110db2 0xbc03a86da802f 0x4409b80170dca 0x27d405e4027803a) (w 0x1b9401486df0dae 0x9c374801d002e 0xf2008c0110db2 0x4600886d1002e)) (q (w 0x5e42e80350f55 0xc040dd8a5f07a9 0x25c2744027846a 0x10f201ac0e11392) (w 0xcbc00883bf00c6 0x1bf436f403d8d26 0x12e410d85630052 0xf436d80010dca))) (q (q (w 0x17600e86d7017a 0x115405e835f051d 0x2f42b18011077e 0x86c02e8407080a) (w 0x1b5c00086e50972 0x17601e86db003a 0x441f483d90065 0x1a4c1d1803d0db6)) (q (w 0xf436d805d0db2 0xf641d180328023 0xb4c18e403387d2 0xf607780ab1046) (w 0x1dc03740338066 0xc6c4e480f9089e 0x266450e82c10a9a 0x17601986db0022)))) (q (q (q (w 0x17437383c90731 0xcc36d80110dba 0x1ba202ec01d0dae 0xb04372805d0fde) (w 0xc94201803880bb 0x1b4c37084f10502 0x1b7c36e844d071e 0x1b6c008805d009e)) (q (w 0x25ca01cc6e50066 0x4400e889d131e 0x113c1b98804809f 0x15244e4804f0586) (w 0x4425f80390dd2 0x2e44449403980ba 0x1761e482351432 0xbc3598427007d))) (q (q (w 0x6ec13d81d8807f 0x162c54086d10086 0x7436b802f0456 0xe3c0088a83019a) (w 0xcc36d8039007e 0x113c2aa8a2e8087 0x13e2a1889d009e 0x4436e82af1219)) (q (w 0x18c027824a80c7 0xa436f80431392 0xe401f86e9005e 0x154c05680330db6) (w 0x1b9a019c2e10072 0xd41758015132e 0xcc1df80110dba 0x266425282ac8067))))) (q (q (q (q (w 0xf1a01ac0110dba 0x1ba4023820f0a8a 0x1b7c01a80ef01fe 0x1b7400086e50052) (w 0xcc36c80bd0022 0x1ea01ac01d0dae 0x103c41d879107fe 0x266414d4039817a)) (q (w 0xd436d802f0dca 0x740088033026e 0x104c30e40118d26 0xbe00b8b06803b) (w 0x1eac304825506b9 0x6ec002808b034e 0x974205885c800b 0x2bf412c8aa28067))) (q (q (w 0x13c450a8989161a 0x84a01ac56310ea 0x234008403f846a 0x11e12b813a8087) (w 0x13e12e82a70579 0x1d52031c96d0e0d 0x1c22037c745004a 0x638587070002)) (q (w 0x9633f80250d01 0x21c42dc84290e9d 0x8dc0c5895880e3 0x12431b82ed012a) (w 0x1262b180dd0696 0x78a03ac14f0021 0x44400840778a72 0x2060e481e480f7)))) (q (q (q (w 0x42042c2ab0179 0x24386404b8096 0x2361e880108117 0x217204ac14b0021) (w 0x7c093405380a6 0x2863d58017012f 0x2b6384802b04e9 0x882060c3f10819)) (q (w 0xa8c0e940c3817a 0x31e263821e818b 0x2f2066c42312e1 0x130c09a40d1910a) (w 0x366142812881ab 0x1fa075c029061d 0x158c242407f8842 0x3de25488f481e3))) (q (q (w 0x4207cc2150021 0x42c00840fb836e 0x42e25e801081ff 0x42088c4b10021) (w 0x12dc00841158976 0x46e0da80108233 0x4202cc0590021 0x154008405f80be)) (q (w 0x43e087801080ab 0x4208ec20b0021 0x4b4008411f8256 0x4a60978010824f) (w 0x42095c1330021 0x44c008410d821a 0x4b60a180108227 0x42097c1310021)))))) (q (q (q (q (q (w 0x51c00841318422 0x4d60a280108267 0x4209bc14d0021 0x130403040118292) (w 0x4e607c855c80c3 0x7b209ec3a51435 0x17c04a408f811e 0x14040754141823a)) (q (w 0xc08340eb84da 0x176c2eb80a70c02 0x76c57f822d0466 0x9ec0f8812503b2) (w 0x2ba001c1bb03de 0x50e08e80a780be 0x11608982a50089 0x7fc12785390149))) (q (q (w 0x2962a7812b03f2 0xe32089c01504c9 0x4ac41341458aa6 0x11820a3c11d0f9e) (w 0x7a20a4c9a112a2 0x43c0f4414b8262 0x536085855c821f 0x2520a7c3730ff5)) (q (w 0x4da09fc075027e 0x55e0fc81ff02c6 0x72c0fc811f02b9 0x28f20acc71f04c6) (w 0x3e405741638216 0x1c8401a40af80be 0xe3c16887610eb6 0x1d7c25480af0ebe)))) (q (q (q (w 0x23cc09d4035815e 0x5963ac812b023a 0x4742a781c503fd 0x59401a87590256) (w 0xe3c1688761006a 0x29620b2c0af0ebe 0x20f412d8231120e 0x1c2a0b7c1bb0ac6)) (q (w 0xb443b08165008e 0x5ce057875f071e 0x237a0bbc0090e6d 0x8ac1df86a113b6) (w 0x614078858102ba 0x70430d811700c2 0x10140a882ed0372 0x1c8412b87dd03be))) (q (q (w 0x114422a875b0d7e 0x158c06880350eb2 0xd7c59680070946 0x1d840b2870b02ee) (w 0xe3c057875f05a2 0x26cc0b78b7c80c3 0x18415380331712 0x11540bb835f165a)) (q (w 0xd42b1875b0e42 0xb443b081650e16 0xce057875f071e 0x52a01ac22f06e9) (w 0xb24255846b0202 0x13dc2b183bd09a6 0x27a401a83750456 0xcc3ab817304ae))))) (q (q (q (q (w 0x1c842b181650e16 0xe3c16887610eb6 0x872019c0af0ebe 0x1d8c35f814b01fe) (w 0xd635081850066 0x1afc01a823d0d41 0x14c3254035830a 0x5c13b89071302)) (q (w 0xbc2029c2550376 0x1f2409781cd11ae 0x9dc06d824f03f2 0x8d408e81af10e6) (w 0x346003817680c3 0x8d402980610e15 0x1d843ad8721006a 0x2bc3af838f05a2))) (q (q (w 0x1fa201ac0330ec6 0xe52011c0230042 0xbc2029c3970656 0x12c02a812d0102) (w 0x10640a982b480c3 0x20609e84db15ee 0x144405780d10ebd 0xcc3ad813d0102)) (q (w 0xe3c1688761006a 0x1d2040c0af0ebe 0x6b4385811d022a 0x1660d9868300b2) (w 0x1804143801700ad 0x6ec2f1801f020e 0x1d6c390816100b2 0xe3c1688761046a)))) (q (q (q (w 0x20408080af0ebe 0x45423d40578eae 0x21cc06d807d005a 0x86411f402d8ec2) (w 0x88c016868300d2 0x1a8412f806b02be 0x178c00f83dd077e 0xcc3b1875b0376)) (q (w 0x40411a85c9006a 0x36c15a87570102 0xb443b0805710e6 0xb61c780af0ebe) (w 0x14d409580cf0b65 0x56440081f902aa 0xb4385854b023a 0x1afc02b82b5049e))) (q (q (w 0x17243b080330ec6 0x2bc1c7875f05a2 0x7a412186a0805b 0x4ca01ac07b0262) (w 0x6740d1813500c2 0xd43b4815d0b62 0xf0c1d4824d0762 0x1afc03d81310756)) (q (w 0xb442e480330ec6 0xb4057838f0ebe 0xa4c39b402d8eae 0x1d8401684ab000e) (w 0x2bc3af838f05a2 0x67 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7896161326732369723446),(1,2150190463861488566461502144815150),(2,32040297603305829394718739),(3,66527433515093),(4,1876181),(5,127008694263955),(6,163),(7,117112150016204),(8,1044931881714614408),(9,14647097636781151133702),(10,139103053660317),(11,34088551882759),(12,14631420108),(13,50583239294995),(14,1148557008301686999),(17,37936842579973),(18,1139528367697166352),(19,309517050045328049590243876917),(20,2040039),(21,139102516093015),(22,123152013983831),(23,2150187976495581556580910224474151),(24,468430992605634639),(25,123151745474620),(28,2454411749613514542711185630199812),(29,495453137172578349),(30,123709823836317),(31,563007134804647989),(32,2576175536713659888931101622157374),(33,125906699345972),(34,1135034664815231109),(35,69827377422389),(36,38388006936217795735076881),(37,1122439),(38,1031441974760751156),(39,122106193817080500637327413),(40,3959857172),(41,47834259382294),(42,1122437),(45,1819512527600934944),(46,563005485268770869),(47,137),(49,9298113876332685008950),(50,270246217769164845),(53,32040223852359431087235076),(54,70126220505421030774784055),(55,1144053407936053374),(56,631424986976139913159822000214),(58,1044936280432214152),(59,124807187726388),(60,3468379745205874638852),(61,15369281588),(63,77078097834465198557364381),(65,9372080965826292457557),(66,53332153114692),(67,1148531717184946321),(69,117110202990646),(70,2040033),(71,378347999841009668),(72,55615199856721262518378548),(73,563009333559468085),(74,1044936279761125512),(75,378322711207911430),(78,8560320643241886785589),(80,3099332257800228478997),(81,21103725760616665366321801553984733228),(82,8523224524999086555223),(83,184),(86,1139528365683712054),(87,249),(89,123707407442056),(90,85233956170207278378991634),(93,1139528367764373625),(94,8322211925),(95,968354193227153462),(96,1139532215585316948),(97,68177841971287),(98,1139537163924963430),(99,4575346525265165926444),(100,105016045478050),(101,139103053717710),(102,140203236450511),(106,38085258954455229361668140),(107,7181353014),(108,262472003489934794403223273493),(111,3691372576),(113,9335043388883439165585),(117,1148544913606688943),(121,1139537164662710374),(122,1507461),(123,6789226047684033175646),(124,2039993),(125,11879686289),(126,140202833797267),(127,11611185204),(132,123709823770784),(133,2040041),(134,15369347237),(135,103366442131508),(136,15638257893),(137,76473708738658526425481373),(138,1908965),(140,1908967),(141,11879702673),(142,1515703),(143,12282355879),(145,572013781216280623),(147,11745419399),(148,15503581351),(149,15503646887),(151,12282290311),(152,1515572),(153,1044936280432230564),(155,1044936280432230536),(156,16712122600),(157,69827377479733),(159,70126183868684796527968390),(160,127555631104164),(161,183),(162,100066296537141),(163,15503909047),(164,968343745853186110),(165,12617809972),(166,16712122552),(167,968389931717378180),(171,74357498024312843367915656),(172,1148519072331563170),(173,144297005627753963531376748892962293170180),(174,102266259734690),(177,2039991),(179,10773348928149528936452),(180,76472675441738631538278557),(182,68723033874464),(188,140203236384913),(190,28412966872745219692077060),(191,4685941421315644063776),(196,126454307168361),(199,17614360195764928077464281604348329988),(201,15101239501),(202,314474552378742799696000467005),(203,1310866),(205,2190757759855823119718147621781548),(210,10256777048639016419346),(223,549493036447866899),(225,391843405895991315),(226,12282388532),(227,12550823988),(231,53332421566486),(232,619027450555899340452879679645),(238,46733271146501),(240,1010197156836168883433177014325),(246,378313914779222020),(249,9408965512752537256096),(250,51682885427219),(252,104465954168998),(256,38388006931717495716503634),(258,1010196854899879905402200621122),(259,12416639028),(262,563017030140862524),(265,4612154448319676383285),(270,9408623198495906701364),(274,124809201172684),(285,37480722248663321169739820),(286,851275997957562420),(290,6510329873),(291,139100905775156),(292,126459139006569),(307,17114554583),(314,1139528367697477686),(317,3173222820734921252885),(321,4021840605965778468868),(323,1751958533391704108),(324,140200551833772),(329,959335447086800956),(330,1139511871801630772),(331,1459212463857246212),(332,1459221259950268420),(337,1139537163924217958),(339,572025875844210733),(340,1112515566226948150),(359,139102516428957),(360,1139533865389334624),(370,140202430939293),(371,6789185535631103860788),(372,66527366406229),(373,1761487),(376,9798992004),(378,140204578373815),(383,1126023616599310493),(386,1116992773884616757),(390,572025878663045173),(394,123314344747336099095494722),(396,981902929958592674),(399,1148538314254712989),(400,563017030140936269),(404,3837386691975785865248),(415,6788964835605768536116),(416,14647106643980540108804),(421,563003284902903825),(423,12349317256),(424,15101280465),(426,1139546507760082996),(428,4058752127208774164559),(432,53332421550148),(434,262473514684102785441665949717),(443,138552828133500),(448,1013427578130890873),(452,1139511871331786804),(453,2576175538225075449395465035399212),(454,136351656968245),(467,55528894382125),(476,15101255893),(477,9335065932723656384674),(480,68916593605952107541200932),(487,262472305979671137239970709570),(489,139102583947420),(490,2150183031989975479446664110243861),(491,1139511872741154868),(519,53332153114644),(524,68723168157732),(527,4685860351023115575332),(533,135255031505111),(543,574474001885821943895132921909),(544,9076811512391107272767),(553,4685968444013792444464),(556,4501496501875354517541),(560,572014334193483838),(561,3837386691972967055367),(562,1148555360443424943),(568,138555176722556),(613,5172588922931881048809895034667170),(643,2109620692289712716714784967737380),(683,33551491928950896100589612),(690,68725584339004),(718,9408965503957450809504),(742,1139536613564719249),(743,1769950938648330244),(748,1823994134176776196),(749,3318039),(752,21103746035596512793178755023663218732),(753,68723168157716),(761,563007134804508708),(764,3318043),(765,1112516666678870180),(767,495453140125351953),(769,3252517),(778,1783483730447679532),(781,1842030525603495980),(788,3318085),(795,14942340130748496445506),(800,1819512527802261548),(823,4612176960270029594628),(830,138548934582325),(844,67),(891,1318928),(898,32989040254996),(916,1139538264443338957),(921,1144039658134380649),(927,981901280825409620),(942,122060220809399),(948,140200551743650),(957,1026920778719633462),(964,1035927977974374454),(967,69827377741886),(969,563009333223923780),(979,16846127317),(981,34088551882774),(995,140200082071718),(1002,139102516822221),(1012,30240126828564),(1013,140204713124072),(1015,17114521798),(1017,572023680042401840),(1018,262470492037476332793191841836),(1023,14765711573),(1024,1148522370933645490),(1026,17114521810),(1027,1286280),(1028,139102516822173),(1031,127557107761288),(1039,125909182636167),(1040,15100780680),(1041,15101255878),(1042,69825498669118),(1050,14295867549),(1052,69827377725500),(1053,26296571794562482562048004),(1054,69825297080375),(1055,69822679760934),(1056,32989040255012),(1064,1148557004005769313),(1068,139102919516317),(1070,34088551882790),(1071,1139514621251829917),(1077,69822679785510),(1078,1026920778988101686),(1085,16510574807),(1086,53332622442513),(1091,314470321470415540720478142508),(1097,563003285440069692),(1098,1148538865957093533),(1102,135254360244371),(1107,30240126844950),(1115,117110270566547),(1117,4612172464368527310884),(1119,1507485),(1126,468430991934283783),(1134,14294949957),(1140,140202833797318),(1156,70126220825214540153864254),(1162,53332018831392),(1165,16912310325),(1169,14430101702),(1172,127008492937429),(1177,544994935452770340),(1178,262473817100029646078455365636),(1179,140202431144134),(1183,8523595835),(1186,468430992873545735),(1190,15503909077),(1216,56628540227631),(1232,69825901346878),(1239,69827377872958),(1244,123709958094993),(1246,1148545463832297679),(1250,17114521813),(1258,69823015346224),(1261,1319008),(1268,69827176546359),(1272,69822679785494),(1274,69827377815607),(1276,139102651064477),(1278,1310855),(1292,68726725247029),(1297,9076870068535266394247),(1300,6510067729),(1301,1843384),(1306,15053034108739421585474),(1312,1286289),(1314,8523251547150365376678),(1317,454892702778163205),(1327,563000534513369133),(1335,1139548151658323985),(1336,572025879535558743),(1386,1842030525804879918),(1387,2150175606465360032561456914800686),(1389,309517049676330112222436499502),(1397,69827377856572),(1404,572024229798355023),(1405,1002768005627685544232784904196),(1407,1819512527668027438),(1413,12818284576),(1433,3689691126247949647876),(1435,8389484597),(1456,8117490733721517818013),(1476,391858251249393671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696690 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4042f988dd1175 0xcc11582350296 0x134c25580070e6e 0xe3c1688761005a) (w 0x252016c0af0ebe 0x4bc025803382ae 0x7ec0648132806b 0x741dd88e880af)) (q (w 0x3ec0c1401d801a 0x11d202cc10d00ce 0xbc2030c4e7021a 0x1d2025c04b00aa) (w 0x1d1a02ac17502f6 0x1c3844067805a 0xf2401340758e0e 0x3fc173402780ba))) (q (q (w 0x1a5c520867a80fb 0x9fc0b083d48103 0x2be00388410e0a 0x1ac064cafb031d) (w 0x5b413c82510c82 0x9e2035c419046a 0x36c077824f0cfa 0x47429d80b11002)) (q (w 0x12c20987170eba 0x47405840cf81fa 0x3c6109870c81a3 0x47420d82f50b39) (w 0x45e1598488820f 0x7f2026c1310099 0x34429d80db1616 0x41a096c11d0eba)))) (q (q (q (w 0x12c096410781d2 0x4b62a4841301fa 0x1f6098807d0439 0x4be2b88a6f0101) (w 0x286443681150139 0x1c2c09780630e2e 0x227417840638286 0x11ec14e82a50632)) (q (w 0x1541248549021a 0x47401a815904ce 0x3403184a30f12 0xe3201ac05f0a92) (w 0x3842a9803503d6 0x18e0f5814480ab 0x2144356410d81c2 0x15403186a7004e))) (q (q (w 0x51202ac035071e 0x154350806381c2 0x62202ac03503d6 0xd601a8055021a) (w 0x24d202ac1b30bfd 0x11342318329062a 0x43634c81bb02ce 0x11341b181e10035)) (q (w 0x2fa097c003034a 0x3c440f8115008a 0x33c11a812d00be 0xe3205fc0fd003a) (w 0x1c1433e80cf81de 0x3c600e81eb0aa6 0x7ac2a980cf0d59 0x36c1c640cf803a))))) (q (q (q (q (w 0x7ac34c855300d6 0x11602282f080d7 0x3bc3b289fd022a 0x33c03586a5007e) (w 0x246c07880990136 0x2fc07e805f003a 0x92440f8044807f 0x128c07e805f003a)) (q (w 0xe3200ec035007e 0x18c34e403581c2 0x176200ec01d0286 0x2bc02d844d08c6) (w 0xfe38280990376 0x1a6432080c907a9 0x11613d82510132 0xa441be852302b5))) (q (q (w 0x10d41a480710bf6 0x1d2428d81150b9a 0xe9c0b584ef09e6 0x9cc01280450076) (w 0x93c2b8803f01ba 0x9c13d810106ee 0x1a640dd87051082 0x774003874d0d3e)) (q (w 0xfe08e834e804b 0x1a7c02f80250e12 0x17c0684025800e 0xe0a02dc0e1008b) (w 0x8c11d83610336 0x1a643f4810d020a 0x6ec4c086150c06 0xd842ab4063922a)))) (q (q (q (w 0x49401b8299091e 0x26c009818f128a 0xa009c6990132 0x434031810504de) (w 0x1c48a80130fd2 0x2bfc3148ad5046a 0x6ec4c086150c06 0x4ba009c22d0466)) (q (w 0x176c009827104f6 0x6ec4c08aff15aa 0x1a7c2cc805b00ea 0x1d2c01280070e9a) (w 0x1dd2009c0070e8e 0x12a43ac80c5013a 0x7400984a30492 0x17c41083808027))) (q (q (w 0xde0778044804b 0x4e00e80250025 0x9ac03f81f30031 0x1d0c2b880ed0b9a) (w 0x29bc33f869d0a96 0xe5a022c7430ae2 0xec4538367090e 0x7c1b2809703da)) (q (w 0x23340dd87051082 0xb9404380188077 0x139c02c406381ce 0x1643b4806280b3) (w 0x342e6803b0456 0x1c1c34e87390e7a 0x1cec537867f008a 0xee3a187390ae2)))))) (q (q (q (q (q (w 0x11634e805b0e0d 0x1e40f680c7037d 0x1c14420801f0142 0x70c0e780b680b3) (w 0x6ec52585d90682 0x8414b40638bf2 0x75428383c105c6 0x2bfc30a862900c6)) (q (w 0x1c6c39e8059045a 0x2604018844d08aa 0x1140dd83a7119a 0x1cdc39d803b0e6e) (w 0x5b42188a5e8063 0x11626f8a188077 0xec3fa83650796 0x1e412881cf00a6))) (q (q (w 0x7c0508097011e 0x10642f18981119a 0x1a7401f87070376 0x1c6c39e805f0062) (w 0x1cdc00e87350e76 0x3a41c6401d8026 0x7600e8553020e 0x6ec1b2803b02f9)) (q (w 0xc62f18419003e 0x4c39d84a90039 0x201407a814e8027 0x3400981310fde) (w 0x13442328112803b 0x40407f8933043a 0xd5412385710aa6 0x1af434f8131052a)))) (q (q (q (w 0xee003804d0e92 0x1d2401d809106ed 0x1c3a38131009a 0x74003874b0026) (w 0xee0988a2a803b 0xe0200ec013003a 0xfe02f81310166 0x10c02b811f0479)) (q (w 0x81c0e2811500f6 0x254093813e8087 0x128c02f813105ce 0x136124807b001a) (w 0x34026854b0085 0x7400981890492 0x17c098834e803b 0x4e00e869d0026))) (q (q (w 0x147459984f3022d 0x161c2c284d90cde 0x761e488930aca 0x62021c11d0f8d) (w 0x17c49b80cd101e 0x13600982c10232 0x1da429d885f03a1 0x6444a842101d6)) (q (w 0x15c40308729002a 0x26f405e83770d3e 0x4640068451013a 0x14e02680670026) (w 0x140402a80e30d01 0x26f424c801509de 0x5a202ac1190a8e 0x1a4044811b01f6))))) (q (q (q (q (w 0x2254112805786ae 0x29bc3408179002a 0x3842b8805f0a6e 0x645b0816880b3) (w 0x217442f824f063e 0x15400a81210252 0xddc0708059137a 0x1d43a680270d3e)) (q (w 0x4c08c800d000e 0x26404d8282802b 0x103c04280931712 0x12ac3a480bd06be) (w 0x19c02980150ef6 0xa242654015809a 0x4740a0813702e2 0x54095811900be))) (q (q (w 0x23a200ac00d0026 0x5401280278582 0x140451140158026 0x71c07f82f102ba) (w 0xe2414a810f00ee 0x4c42a3824707ae 0x13441488792804b 0x114403d847508ee)) (q (w 0x9434f40538222 0x3405e83770232 0x15602680150026 0x291202cc77b00e9) (w 0x714103812b04d6 0x166029805880c3 0x8441d81cf0071 0x863a48085081e)))) (q (q (q (w 0x8409883c9067d 0x1a6402c83c900a6 0x4c02a83c900c2 0x134033804d002a) (w 0x8401380128043 0x9c00a803e804f 0xa1c2f340158042 0x8600f809f0142)) (q (w 0x9e009812b0085 0xe600680eb01c5 0xe421080570031 0x17c00680e10182) (w 0xe6009801502f2 0xffc06a8a350a2d 0x10f4128823315aa 0x28a406f827f0876))) (q (q (w 0x19fc06e81b3069a 0x9c383869d0072 0x1cf4009847d0b32 0x1cdc02687350e36) (w 0x140104039802a 0x1c14002c0310206 0x8d401387070832 0x13439a803906ee)) (q (w 0x1cdc39e801308fa 0x142f14021802a 0x17c05540058832 0x86010803981d2) (w 0x8400680250d39 0x960098119002a 0x9b4039811b0355 0x3403e85010252))))))) (q (q (q (q (q (q (w 0x5434e80210026 0xffc1fd8ada807f 0xd2c06f843b04fe 0x19fc06e81b3069a) (w 0x1cdc38d873d007e 0x943a1804d0e6a 0x5600a80270e0e 0x5600a80210075)) (q (w 0x6a010c0350d49 0x28420c401b8132 0x9e4e28014804b 0x1a82012c0250bc5) (w 0xee11a876113f2 0x131c26189e901ad 0x34c05c804a807f 0xe0c01185ce8087))) (q (q (w 0x5c0d2827b0bde 0x8e00d81bb0d32 0x150c026c10b0271 0x15637b80b080a7) (w 0x52202bc0f30eb1 0x14a417f405984ae 0x110c1a883710856 0x20c3a24061882a)) (q (w 0x1a643d801880c7 0x38a035c00d0631 0x341674071801a 0x3600683ba80e7) (w 0x201a00cc2ff0031 0x14e02986ab00be 0x292025c04b0151 0x22dc0254075823a)))) (q (q (q (w 0x1c2025c11d01c2 0xd4355407187e2 0x1dc02d86aa80ef 0x10e02180aa80b7) (w 0x53203bc11d1455 0x14fc08587eb08e2 0x13629f804c80f3 0x1abc200824500a9)) (q (w 0x1a7c03c805f01f2 0x1aba02ac05b00a6 0xa435289f5009a 0x1a5a014c05b00aa) (w 0x19c02d802902c6 0x23402d402980a6 0x3e445f40298052 0x1dd2014c05b0052))) (q (q (w 0x2ec356404d8546 0x1562a682a880a7 0x16e3bb80270e95 0x1e638480270e31) (w 0x1ee3c280270ea5 0x1f611c84e115d5 0x1fe3a380270ec5 0x9ea041c0ad0e2d)) (q (w 0x1944ea408584ae 0x21404b40658466 0x27c42f18841002e 0x1a92042c23504ae) (w 0x75a02bc77500ae 0xd340bf408788b2 0x21aa044c1b310fa 0x1d22017c257005e))))) (q (q (q (q (w 0x2422046c76f004e 0x21ac21f812107f2 0x30c3a6408f84ae 0x169428e83588123) (w 0x95c01f89e90146 0x25603284f10127 0x26635780270d3d 0x6204dc3cb0409)) (q (w 0x64c08487a7001e 0xee4383401987ca 0x39400c409f8e12 0x1ac49140198d46) (w 0x1ae3ff83db0196 0x23e08c82c1011d 0x802049c0650125 0x28605e800706be))) (q (q (w 0xca051c2350525 0x4ac2a7811d00be 0x3a40058196814b 0x2a60a280288017) (w 0x15a055c5510881 0x2ae08e80ab0276 0x2ac387808500ad 0x19a02bc02900b6)) (q (w 0x3bc054407780ee 0x1de03380770d3e 0x2e03b800b00ad 0x1dc0a3808f0e15) (w 0xa4005807f0eb2 0x47409581f88017 0x11c09d8709049e 0x1dec05140578e96)))) (q (q (q (w 0xa41c780830e1a 0x2c01c802c80ef 0x4640528708805b 0xe60048077129a) (w 0x474095854f0065 0x46402f80390067 0x16002802c8073 0x25e0eb809703b1)) (q (w 0xa402980710d01 0x3741fc89290ea6 0x61c0c8827d0b4a 0x25c116802f030a) (w 0x19441f8017007e 0xde423e802d0f56 0x11c01c82570376 0x26f400740718072))) (q (q (w 0x26441a88090a6e 0x25343aa81190052 0x8d42558292801f 0xa43a4800f0ea6) (w 0x1ab2007c94d0012 0x246c00280a5806a 0x11f42a9800f0056 0xe40f5802906f2)) (q (w 0x95c0368071001f 0xb401c8119001e 0x7c0be400f88fa 0x7e0dd81d903ae) (w 0x1d54003809d0e65 0x11c01480150e8a 0x6b40c88452800f 0x4040288011005e)))))) (q (q (q (q (q (w 0x1cd420f827b0046 0x19441f806d0242 0xddc048806f04ae 0xb402f8119000e) (w 0x6ec007801508fa 0xd435740078052 0x3c0f580150aa6 0x23c00340118052)) (q (w 0xc3438340078022 0x1004007800700ea 0x1c62008c47d005a 0x3c00380150066) (w 0x5608c805f0052 0x54007801106ed 0x3c23e837700ae 0xcc13a4011802a))) (q (q (w 0x1c02f81190022 0xbac034400f801e 0x17c08c82c1101e 0x11f4003800f00aa) (w 0x18dc04d8044800f 0x19041ff83fb0c36 0x8d4012801f04a2 0x1a644c08031074e)) (q (w 0xac48d80050376 0x12007c3790052 0x1600387750ee2 0x8d400482930031) (w 0x1c00780670492 0x292007c0290012 0xa40f580118aa6 0xa4015800f002b)))) (q (q (q (w 0x23425380a2801f 0x1c007805b0012 0x1cc02940198052 0xa400780190ea6) (w 0x50c0048077001f 0x640a187088033 0x10141e7400f801e 0x1e3c260830b080e)) (q (w 0x8d434c8aeb1072 0x17e405a401984ae 0x13c57c838b032a 0xa9c0fa801f107a) (w 0x168c5388699000a 0x20e2002c4010ac6 0x8d449f807d0716 0xc84002870f0116))) (q (q (w 0x1a64200891b14e2 0x158c0158379000e 0xde400c401f8052 0x2403b800f003e) (w 0xac00a80828033 0x560a180190052 0x137c043833101b1 0x2bac382878f135e)) (q (w 0x6ec12b80090e92 0x8d42b1874d06f2 0x1c24025869e8033 0x6600a800f0032) (w 0x6ec09184a70129 0x243a4874b001e 0x260038029002a 0x6400481430105))))) (q (q (q (q (w 0xba43bb40098052 0x1c00480130e8a 0x11c387400f8052 0x2840028706802b) (w 0x100459b8321002a 0x15ec0148009000e 0x2002c00f0ac6 0x24002802d13ea)) (q (w 0x1182000c029001e 0x95c4f889a10722 0x402680830952 0x60078029000e) (w 0x8d4106834f0d39 0x408e800900be 0x19a002c00f0ac6 0x408e80051456))) (q (q (w 0x47420080f6800b 0x1c026800f0002 0xb42007c029000a 0x141bb800f1456) (w 0x408e80090052 0xf341e280408003 0xc342b186990b0a 0x1d543a68257046a)) (q (w 0x1cd401480070026 0x1a7a002c0010012 0x1d1c0028709006e 0x158c39a8235041a) (w 0x1c00480130eaa 0x252002c0010052 0x1d543a581bb0246 0x401480070026)))) (q (q (q (w 0x129c001400f8012 0x1d3439a8123001e 0x1d5412b81bb0e96 0x1c00480130002) (w 0x22fc1e940018052 0x20c08e800906ee 0x601480050002 0x154c001c0350131)) (q (w 0x160148001071e 0x12407083050cf5 0x21400a8af90d2e 0xfc34c85530ac6) (w 0x41c78005000e 0x4401440098052 0x27e402c86a4801f 0x40028007001e))) (q (q (w 0x1f54035400f8012 0xdac004800f0e2e 0x27c38540098002 0x25c1dc803a801f) (w 0x6ec12b89f1002e 0x24007800106f2 0x141bc8001071e 0x24c02885e0800b)) (q (w 0x1dd413d80230246 0x6ec1c786990e86 0x412b882500ca 0xbf44434009800e) (w 0x216411682eb0e7e 0x3e34c869d012e 0x9ec0118ad70e09 0x48c04984f9001e)))))))) (q (q (q (q (w 0xe3c0dd803f0d32 0x209400b89f100ca 0x24010800104ae 0xa400380050aa6) (w 0x20406e80888013 0xe3c2a980030012 0x1c1a001c0290002 0x72004c30d010a)) (q (w 0x18c02e81dd0036 0x8d400487450eee 0x9c1c780030af6 0xa40028001000e) (w 0xc02c800a8007 0x1fca004c001071e 0x110c33d83450366 0x3a420a800d1372))) (q (q (w 0xe3c00580291046 0x2438b80010e16 0xfac01e40098006 0x2403d807f0132) (w 0x41c780030052 0x276c03086968013 0x8d43858839077e 0xc000838f010a)) (q (w 0x93c021400b8012 0x264077827b082a 0x1d1403c807f0bc6 0x1400180090016) (w 0xa40008027071e 0x8425480288003 0x401480070aa6 0x5381310286)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h20 h28 h32 h44 h56 h58 h59 h64 h74 h75 h76 h79 h100 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696690 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1392 u75 75),Z2388,Z3488⟩,⟨Z400,(R u37 (R u1 Z1666 1) 37),Z2604,Z3908⟩,⟨Z883,(R u37 Z1907 37),Z2850,Z4048⟩,⟨(R u85 Z1112 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4165⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1475 85),(R u79 Z2424 79),Z3612⟩,⟨Z528,(R u100 Z1752 100),Z2646,(R Z3952 u14 14)⟩,⟨Z936,Z1957,(R u57 Z2925 57),Z4085⟩,⟨(R u85 Z1167 85),(R (R Z2220 u75 75) u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1536,(R Z2482 u108 108),Z3689⟩,⟨(R u79 Z660 79),(R u100 Z1799 100),(R u37 (R u21 Z2710 21) 37),Z4002⟩,⟨Z1026,(R u101 Z2000 101),(R u121 Z3027 121),Z4121⟩,⟨(R u57 Z1248 57),Z2330,Z3302,(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u79 Z1591 79),Z2560,Z3817⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1873 37),Z2771,(R Z4028 u20 20)⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),Z3105,Z4139⟩,⟨(R Z1336 u122 122),Z2366,Z3351,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1424,(R Z2404 u15 15),Z3500⟩,⟨Z405,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u59 59) u179 179),Z3915⟩,⟨(R Z907 u20 20),(R u37 Z1912 37),(R Z2856 u120 120),Z4055⟩,⟨(R u21 Z1131 21),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3198,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1496,(R u79 Z2428 79),Z3639⟩,⟨(R u76 (R (R Z612 u74 74) u75 75) 76),Z1757,(R u56 Z2652 56),(R Z3956 u14 14)⟩,⟨(R Z959 u20 20),(R u37 Z1961 37),(R u121 Z2935 121),Z4091⟩,⟨(R u85 Z1171 85),(R u37 Z2281 37),Z3245,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1546,(R Z2487 u108 108),Z3746⟩,⟨(R Z720 u74 74),Z1811,(R u101 (R u85 Z2736 85) 101),Z4012⟩,⟨Z1038,(R u56 Z2025 56),(R u121 Z3037 121),Z4125⟩,⟨(R u121 Z1271 121),Z2341,(R (R Z3316 u96 96) u120 120),(R u121 Z1271 121)⟩⟩,⟨⟨Z288,Z1597,(R (R Z2566 u58 58) u178 178),Z3854⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1880 37),Z2799,(R Z4033 u20 20)⟩,⟨(R u21 Z1082 21),Z2086,(R u57 Z3117 57),Z4143⟩,⟨(R (R Z1340 u74 74) u122 122),Z2370,Z3415,(R (R Z1340 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u76 Z1434 76),Z2413,Z3517⟩,⟨(R Z429 u137 137),Z1712,(R (R Z2620 u59 59) u179 179),(R Z3942 u14 14)⟩,⟨Z924,(R u101 Z1933 101),(R u56 Z2872 56),Z4059⟩,⟨(R u21 Z1142 21),Z2188,(R Z3206 u122 122),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z87 u74 74),Z1507,Z2439,Z3649⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1782,Z2677,(R Z3981 u20 20)⟩,⟨Z970,(R u37 Z1972 37),(R u121 Z2939 121),Z4101⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2299 u173 173),Z3259,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1554 32),(R u121 Z2516 121),Z3752⟩,⟨(R u79 (R Z772 u75 75) 79),(R u100 Z1850 100),Z2753,(R Z4018 u20 20)⟩,⟨(R u21 Z1046 21),(R u100 Z2042 100),(R u121 Z3041 121),Z4130⟩,⟨Z1282,(R Z2353 u14 14),Z3320,Z1282⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1609 32),Z2586,Z3872⟩,⟨(R u76 Z821 76),(R u101 Z1890 101),(R u56 Z2811 56),Z4039⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),(R u121 Z3132 121),Z4148⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2374,Z3427,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1449 21),(R u79 Z2417 79),Z3524⟩,⟨Z469,(R Z1735 u36 36),Z2642,(R Z3947 u14 14)⟩,⟨Z928,(R u101 Z1938 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4064⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u79 Z645 79),(R Z1788 u36 36),(R u100 Z2687 100),Z3992⟩,⟨Z981,(R u101 Z1995 101),(R u121 Z2943 121),Z4116⟩,⟨Z1235,(R u101 Z2317 101),Z3263,Z1235⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1562 32),Z2548,Z3757⟩,⟨(R u79 (R Z776 u75 75) 79),(R u100 Z1867 100),(R u56 Z2767 56),(R Z4024 u20 20)⟩,⟨(R u85 Z1066 85),(R u100 Z2055 100),(R Z3100 u122 122),Z4134⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2359,Z3325,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2592 u122 122),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2823,Z4043⟩,⟨(R u85 Z1108 85),Z2117,(R u121 Z3144 121),Z4156⟩,⟨(R Z1388 u75 75),Z2382,Z3447,(R Z1388 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1393 u75 75),Z2390,Z3491⟩,⟨Z401,(R u37 (R u1 Z1672 1) 37),Z2606,Z3909⟩,⟨Z901,(R u37 Z1908 37),Z2851,Z4049⟩,⟨Z1128,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4166⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1481 85),Z2425,Z3613⟩,⟨Z532,(R u100 Z1753 100),Z2647,(R Z3953 u14 14)⟩,⟨Z954,Z1958,(R u57 Z2926 57),Z4086⟩,⟨(R u85 Z1168 85),(R (R Z2221 u75 75) u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1543,(R Z2483 u108 108),Z3703⟩,⟨(R Z669 u69 69),(R u100 Z1800 100),(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨Z1031,Z2009,(R u121 Z3028 121),Z4122⟩,⟨(R u57 Z1251 57),Z2332,(R (R Z3312 u96 96) u120 120),(R u57 Z1251 57)⟩⟩,⟨⟨Z284,Z1592,(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨(R u79 Z805 79),(R u37 Z1875 37),Z2778,(R Z4029 u20 20)⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R u57 Z3106 57),Z4140⟩,⟨(R (R Z1337 u74 74) u122 122),Z2367,Z3352,(R (R Z1337 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u76 Z1428 76),(R Z2406 u15 15),Z3501⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u59 59) u179 179),Z3916⟩,⟨Z920,(R u37 Z1913 37),(R u56 Z2862 56),Z4056⟩,⟨(R u21 Z1133 21),(R (R Z2168 u74 74) u122 122),Z3199,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1500,Z2429,Z3641⟩,⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u108 108),Z1758,(R u56 Z2658 56),(R Z3958 u14 14)⟩,⟨Z967,(R u37 Z1969 37),(R u121 Z2936 121),Z4097⟩,⟨Z1180,(R u37 Z2284 37),Z3246,Z1180⟩⟩,⟨⟨(R u76 Z175 76),(R Z1547 u96 96),Z2488,Z3747⟩,⟨Z721,Z1817,(R u101 (R u85 Z2742 85) 101),Z4014⟩,⟨Z1039,Z2026,(R u121 Z3038 121),Z4126⟩,⟨(R u121 Z1274 121),Z2343,Z3317,(R u121 Z1274 121)⟩⟩,⟨⟨Z290,(R u79 Z1598 79),(R (R Z2567 u58 58) u178 178),Z3866⟩,⟨(R u79 Z812 79),(R u37 Z1885 37),(R Z2802 u120 120),Z4034⟩,⟨(R u21 Z1083 21),(R u121 Z2093 121),(R u57 Z3118 57),Z4145⟩,⟨Z1341,Z2371,Z3417,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u76 Z1436 76),Z2414,Z3519⟩,⟨(R u65 Z449 65),Z1729,Z2630,(R (R Z3943 u14 14) u20 20)⟩,⟨Z925,(R u101 Z1934 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4060⟩,⟨(R u21 Z1143 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3207 u122 122),(R u21 Z1143 21)⟩⟩,⟨⟨Z88,(R u32 Z1511 32),Z2444,Z3651⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z1784,(R u100 Z2681 100),(R Z3982 u20 20)⟩,⟨Z971,(R u101 Z1985 101),(R u121 Z2940 121),Z4102⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u101 Z2304 101),Z3260,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1557 32),Z2537,Z3753⟩,⟨(R u79 (R Z773 u75 75) 79),(R u100 Z1851 100),(R u56 Z2764 56),(R Z4020 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2044 100),Z3052,Z4131⟩,⟨Z1288,(R Z2354 u14 14),Z3321,Z1288⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1614 32),(R Z2588 u122 122),(R Z3896 u14 14)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u56 Z2812 56),Z4040⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),(R u121 Z3137 121),Z4151⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2375,Z3428,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1456 21),(R u79 Z2418 79),Z3525⟩,⟨Z479,(R u100 Z1749 100),Z2643,(R Z3948 u14 14)⟩,⟨Z929,(R u101 Z1939 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4081⟩,⟨(R u85 Z1157 85),(R Z2217 u108 108),Z3227,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1525 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u79 Z647 79),(R u100 Z1796 100),(R u100 Z2689 100),Z3996⟩,⟨Z982,(R u101 Z1996 101),(R u121 Z2944 121),Z4117⟩,⟨(R u57 Z1239 57),(R u101 Z2320 101),Z3291,(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1566,Z2551,Z3773⟩,⟨Z777,(R (R u100 Z1868 100) u108 108),(R u56 Z2768 56),(R Z4025 u20 20)⟩,⟨(R u85 Z1068 85),(R Z2061 u120 120),(R (R Z3101 u108 108) u122 122),Z4135⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2361,Z3326,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R u32 Z1630 32) u64 64) u160 160),(R Z2593 u122 122),Z3902⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2824,Z4044⟩,⟨(R u85 Z1109 85),Z2135,Z3158,Z4157⟩,⟨Z1389,Z2383,Z3449,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1422,Z2394,Z3493⟩,⟨Z403,(R u37 (R u1 Z1677 1) 37),Z2610,Z3910⟩,⟨Z903,(R u37 Z1910 37),Z2852,Z4052⟩,⟨Z1129,(R (R Z2164 u108 108) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4167⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1490 85),(R u79 Z2426 79),Z3632⟩,⟨(R (R Z533 u12 12) u15 15),(R u100 Z1754 100),(R u56 Z2648 56),(R Z3954 u14 14)⟩,⟨Z956,(R u37 Z1959 37),(R u57 Z2928 57),Z4088⟩,⟨(R u85 Z1169 85),(R Z2222 u75 75),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1169 85)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z1544,(R Z2484 u108 108),Z3742⟩,⟨(R Z718 u74 74),(R u100 Z1801 100),(R u37 (R u21 Z2719 21) 37),Z4007⟩,⟨Z1036,Z2011,(R u121 Z3029 121),Z4123⟩,⟨(R u121 Z1265 121),Z2335,(R (R Z3314 u96 96) u120 120),(R u121 Z1265 121)⟩⟩,⟨⟨Z286,(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3823⟩,⟨(R u79 Z807 79),(R u37 Z1876 37),Z2796,(R Z4031 u20 20)⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),(R u57 Z3111 57),Z4141⟩,⟨(R (R Z1338 u74 74) u122 122),Z2368,Z3375,(R (R Z1338 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1429,Z2409,Z3505⟩,⟨(R u1 Z414 1),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u59 59) u179 179),Z3917⟩,⟨Z922,(R u37 Z1914 37),(R u56 Z2863 56),Z4057⟩,⟨(R u21 Z1140 21),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3204,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1501 32),Z2435,Z3644⟩,⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u108 108),Z1763,Z2675,(R Z3959 u14 14)⟩,⟨Z968,(R u37 Z1970 37),(R u121 Z2937 121),Z4098⟩,⟨Z1182,(R u37 Z2287 37),Z3247,Z1182⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1548 u96 96),(R u57 Z2490 57),Z3749⟩,⟨(R Z723 u74 74),(R u100 Z1845 100),(R u101 (R u85 Z2745 85) 101),Z4016⟩,⟨Z1040,(R u56 Z2031 56),(R u121 Z3039 121),Z4127⟩,⟨(R u121 Z1277 121),Z2346,Z3318,(R u121 Z1277 121)⟩⟩,⟨⟨Z293,(R u79 Z1599 79),Z2579,Z3868⟩,⟨(R u76 Z814 76),(R u37 (R Z1888 u5 5) 37),(R Z2803 u120 120),Z4036⟩,⟨(R u21 Z1085 21),(R u121 Z2096 121),(R u57 Z3124 57),Z4146⟩,⟨Z1355,Z2372,Z3418,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u76 Z1440 76),(R u79 Z2415 79),Z3521⟩,⟨(R u65 Z450 65),Z1732,Z2639,(R Z3944 u14 14)⟩,⟨Z926,(R u101 Z1936 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4062⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3209 u122 122),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1513 32),Z2450,Z3661⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1785,Z2682,Z3984⟩,⟨Z972,(R u101 Z1986 101),(R u121 Z2941 121),Z4114⟩,⟨Z1214,(R u101 Z2310 101),Z3261,Z1214⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1558 32),Z2541,Z3755⟩,⟨(R u79 Z774 79),(R (R u100 Z1865 100) u108 108),(R u56 Z2765 56),(R Z4021 u20 20)⟩,⟨(R u85 Z1060 85),(R u100 Z2048 100),Z3096,Z4132⟩,⟨Z1305,Z2356,Z3322,Z1305⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1620 32),(R Z2589 u122 122),Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R u56 Z2813 56),Z4041⟩,⟨(R u85 Z1106 85),(R u121 Z2109 121),(R u121 Z3138 121),Z4152⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2376,Z3430,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1461 21),Z2420,Z3604⟩,⟨(R (R Z480 u12 12) u14 14),(R u100 Z1750 100),Z2644,(R Z3950 u14 14)⟩,⟨Z930,(R u101 Z1940 101),(R u57 Z2923 57),Z4082⟩,⟨(R u85 Z1159 85),(R (R Z2218 u75 75) u108 108),Z3231,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1532,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u79 Z648 79),(R u100 Z1797 100),(R u100 Z2693 100),Z3998⟩,⟨Z983,(R u101 Z1997 101),(R (R u121 Z2945 121) u122 122),Z4118⟩,⟨(R u57 Z1242 57),Z2325,Z3293,(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z186 100),Z1571,Z2553,Z3774⟩,⟨(R u32 Z797 32),(R (R u100 Z1869 100) u108 108),(R u56 Z2769 56),(R Z4026 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2064,(R (R Z3102 u108 108) u122 122),Z4136⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2362,Z3327,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z353,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2594,Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,Z2832,Z4045⟩,⟨(R u85 Z1110 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3166,Z4158⟩,⟨(R Z1390 u75 75),Z2385,Z3470,(R Z1390 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u76 Z1423 76),Z2399,Z3495⟩,⟨Z404,(R u37 (R u1 Z1678 1) 37),Z2613,Z3913⟩,⟨(R Z906 u20 20),(R u37 Z1911 37),(R Z2855 u120 120),Z4054⟩,⟨(R u21 Z1130 21),(R (R (R Z2166 u74 74) u108 108) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1493 85),(R u79 Z2427 79),Z3635⟩,⟨(R (R Z534 u12 12) u15 15),Z1756,Z2649,(R Z3955 u14 14)⟩,⟨(R Z957 u20 20),(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4090⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3239,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1545,(R Z2486 u108 108),Z3745⟩,⟨(R Z719 u74 74),Z1810,(R u37 (R u21 Z2720 21) 37),Z4008⟩,⟨Z1037,(R u56 Z2019 56),(R u121 Z3036 121),Z4124⟩,⟨(R u121 Z1268 121),Z2340,(R (R Z3315 u96 96) u120 120),(R u121 Z1268 121)⟩⟩,⟨⟨Z287,(R u79 Z1596 79),(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1879 37),Z2797,(R Z4032 u20 20)⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),(R u57 Z3112 57),Z4142⟩,⟨(R (R Z1339 u74 74) u122 122),Z2369,Z3412,(R (R Z1339 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u76 Z1430 76),(R u79 Z2412 79),Z3506⟩,⟨(R u1 Z415 1),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u59 59) u179 179),(R Z3941 u14 14)⟩,⟨Z923,(R u101 Z1932 101),(R u56 Z2869 56),Z4058⟩,⟨(R u21 Z1141 21),Z2170,(R Z3205 u122 122),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1504 32),Z2437,Z3645⟩,⟨(R (R u76 (R (R Z615 u74 74) u75 75) 76) u108 108),Z1765,(R u100 Z2676 100),(R Z3960 u14 14)⟩,⟨Z969,(R u37 Z1971 37),(R u121 Z2938 121),Z4099⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u37 Z2290 37),Z3258,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u100 Z177 100),Z1553,Z2511,Z3750⟩,⟨(R u79 (R Z771 u75 75) 79),(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101),(R Z4017 u20 20)⟩,⟨Z1041,(R Z2033 u36 36),(R u121 Z3040 121),Z4128⟩,⟨(R u121 Z1280 121),(R Z2351 u14 14),Z3319,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1608 32),Z2583,Z3871⟩,⟨(R u76 Z816 76),(R u101 Z1889 101),Z2806,Z4037⟩,⟨(R Z1102 u150 150),(R u121 Z2100 121),Z3129,Z4147⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2373,Z3424,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1442 u96 96),Z2416,Z3522⟩,⟨(R (R Z455 u74 74) u75 75),(R Z1734 u36 36),Z2641,(R Z3945 u14 14)⟩,⟨Z927,(R u101 Z1937 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4063⟩,⟨(R Z1154 u151 151),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3210 u122 122),(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1515 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1787 u36 36),(R u100 Z2683 100),Z3986⟩,⟨Z980,(R u101 Z1987 101),(R u121 Z2942 121),Z4115⟩,⟨Z1220,(R u101 Z2311 101),Z3262,Z1220⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u32 Z1560 32),Z2547,Z3756⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R u100 Z1866 100) u108 108),(R u56 Z2766 56),(R Z4023 u20 20)⟩,⟨(R u85 Z1062 85),(R u100 Z2050 100),(R (R Z3099 u108 108) u122 122),Z4133⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2358,Z3323,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2591 u122 122),(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R u56 Z2815 56),Z4042⟩,⟨(R u85 Z1107 85),Z2112,(R u121 Z3143 121),Z4153⟩,⟨Z1372,Z2379,Z3441,Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1462 21),(R u79 Z2421 79),Z3610⟩,⟨(R (R Z481 u12 12) u14 14),(R u100 Z1751 100),Z2645,(R Z3951 u14 14)⟩,⟨Z932,(R u101 Z1941 101),(R u57 Z2924 57),Z4084⟩,⟨(R u85 Z1166 85),(R (R Z2219 u75 75) u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1533,Z2470,Z3670⟩,⟨(R u79 Z657 79),(R u100 Z1798 100),(R Z2695 u120 120),Z4000⟩,⟨Z988,(R u101 Z1998 101),(R u121 Z3026 121),Z4119⟩,⟨(R u57 Z1245 57),Z2329,Z3296,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z1579 u15 15),Z2557,Z3816⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R u100 Z1870 100) u108 108),Z2770,(R Z4027 u20 20)⟩,⟨Z1076,(R u57 Z2067 57),(R (R Z3104 u108 108) u122 122),Z4138⟩,⟨Z1325,Z2365,Z3328,Z1325⟩⟩,⟨⟨(R Z376 u136 136),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2600,Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2849,Z4047⟩,⟨(R u85 Z1111 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168,Z4160⟩,⟨(R Z1391 u75 75),Z2387,Z3471,(R Z1391 u75 75)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
